from __future__ import annotations

import io
import itertools
import math
import random
import re
import time as _clock
from collections import Counter
from datetime import date, datetime, time, timedelta
from html import escape
from typing import Any

import pandas as pd
import streamlit as st
from openpyxl.styles import Alignment, Font, PatternFill
from openpyxl.utils import get_column_letter


MODE_MIX = "Mix A+B"
MODE_SINGLE_REGU = "Terpisah (A vs A, B vs B)"
REQUIRED_COURTS = 2

# Bobot penilaian (makin kecil total biaya = makin bagus).
BIG = 10**6          # nilai "terlarang"
W_PAIR = 1000        # prioritas tertinggi: urutan jenis pasangan (A+B dulu, dst.)
W_FAIR = 100         # pemerataan jumlah main
W_REST = 60          # menghindari main berturut-turut
W_OPP = 6            # variasi lawan
JITTER = 8.0         # keacakan antar pemain yang setara
EXTRA_POOL = 5       # berapa pemain "cadangan" yang ikut dipertimbangkan
MAX_GAMES = 300
MAX_RESTARTS = 12
TIME_BUDGET_SECONDS = 3.5

PERMS4 = list(itertools.permutations(range(4)))
GROUPINGS4 = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]


def normalize_name(value: Any) -> str:
    return re.sub(r"\s+", " ", str(value or "").strip()).casefold()


def parse_names(raw_text: str) -> list[str]:
    """Parse names separated by new lines, commas, or semicolons."""
    names: list[str] = []
    for raw in re.split(r"[\n,;]+", raw_text or ""):
        name = re.sub(r"\s+", " ", raw.strip())
        if name:
            names.append(name)
    return names


def validate_rosters(regu_a: list[str], regu_b: list[str], mode: str) -> list[str]:
    errors: list[str] = []
    a_keys = [normalize_name(x) for x in regu_a]
    b_keys = [normalize_name(x) for x in regu_b]
    if any(not x for x in a_keys + b_keys):
        errors.append("Nama pemain tidak boleh kosong.")
    if len(set(a_keys)) != len(a_keys):
        dupes = sorted(k for k, v in Counter(a_keys).items() if v > 1)
        errors.append("Ada nama ganda di Regu A: " + ", ".join(dupes) + ".")
    if len(set(b_keys)) != len(b_keys):
        dupes = sorted(k for k, v in Counter(b_keys).items() if v > 1)
        errors.append("Ada nama ganda di Regu B: " + ", ".join(dupes) + ".")
    cross = set(a_keys).intersection(b_keys)
    if cross:
        errors.append("Nama yang sama ada di Regu A dan Regu B: " + ", ".join(sorted(cross)) + ".")

    if mode == MODE_MIX:
        if len(regu_a) < 4:
            errors.append(f"Mode Mix butuh minimal 4 pemain di Regu A (sekarang {len(regu_a)}).")
        if len(regu_b) < 4:
            errors.append(f"Mode Mix butuh minimal 4 pemain di Regu B (sekarang {len(regu_b)}).")
    elif mode == MODE_SINGLE_REGU:
        for label, roster in (("A", regu_a), ("B", regu_b)):
            if 0 < len(roster) < 4:
                errors.append(
                    f"Regu {label} hanya {len(roster)} pemain. Di mode Terpisah satu pertandingan butuh 4 pemain "
                    f"dari regu yang sama, jadi isi minimal 4 pemain atau kosongkan Regu {label}."
                )
        if (len(regu_a) // 4 + len(regu_b) // 4) < REQUIRED_COURTS:
            errors.append(
                "Mode Terpisah butuh cukup pemain untuk mengisi 2 lapangan (2 kelompok @4 pemain). "
                "Contoh: 8 pemain A, atau 4 pemain A + 4 pemain B, atau 8 pemain B."
            )
    else:
        errors.append("Pilih mode pengacakan yang tersedia.")
    return errors


def _first_token(name: str) -> str:
    tokens = re.findall(r"[a-z0-9]+", normalize_name(name))
    return tokens[0] if tokens else ""


def is_forbidden_partner(name1: str, name2: str) -> bool:
    """Aturan khusus: Nugi dan Yudi tidak boleh menjadi satu pasangan."""
    tokens = {_first_token(name1), _first_token(name2)}
    return tokens == {"nugi", "yudi"}


def pair_key(name1: str, name2: str) -> frozenset[str]:
    return frozenset((normalize_name(name1), normalize_name(name2)))


class _State:
    """Keadaan jadwal (jumlah main, pasangan terpakai, lawan terpakai, dst.)."""

    def __init__(self, regu_a: list[str], regu_b: list[str], mix_mode: bool):
        self.names = list(regu_a) + list(regu_b)
        self.n = len(self.names)
        self.keys = [normalize_name(x) for x in self.names]
        self.index = {k: i for i, k in enumerate(self.keys)}
        self.group = [0] * len(regu_a) + [1] * len(regu_b)
        self.mix_mode = mix_mode
        n = self.n
        self.forb = [
            [i != j and is_forbidden_partner(self.names[i], self.names[j]) for j in range(n)]
            for i in range(n)
        ]
        self.cnt = [0] * n
        self.pused = [[0] * n for _ in range(n)]
        self.oused = [[0] * n for _ in range(n)]
        self.last = [False] * n
        self.units = 0
        self.consec = 0
        self.opp_rep = 0

    def clone(self) -> "_State":
        other = object.__new__(_State)
        other.names, other.n, other.keys = self.names, self.n, self.keys
        other.index, other.group, other.mix_mode, other.forb = self.index, self.group, self.mix_mode, self.forb
        other.cnt = self.cnt[:]
        other.pused = [row[:] for row in self.pused]
        other.oused = [row[:] for row in self.oused]
        other.last = self.last[:]
        other.units, other.consec, other.opp_rep = self.units, self.consec, self.opp_rep
        return other

    def load_history(self, history: list[dict[str, Any]]) -> None:
        for session in history:
            played: set[int] = set()
            for match in session.get("matches", []):
                t1 = [self.index.get(normalize_name(x)) for x in match.get("team1", [])]
                t2 = [self.index.get(normalize_name(x)) for x in match.get("team2", [])]
                for i in t1 + t2:
                    if i is not None:
                        self.cnt[i] += 1
                        played.add(i)
                for team in (t1, t2):
                    if len(team) == 2 and None not in team:
                        i, j = team
                        self.pused[i][j] += 1
                        self.pused[j][i] += 1
                for i in t1:
                    for j in t2:
                        if i is not None and j is not None:
                            self.oused[i][j] += 1
                            self.oused[j][i] += 1
            self.last = [i in played for i in range(self.n)]

    def apply(self, matches: list[tuple[tuple[int, int], tuple[int, int]]], units: int) -> None:
        players = [i for t1, t2 in matches for i in t1 + t2]
        self.consec += sum(1 for i in players if self.last[i])
        for t1, t2 in matches:
            for i, j in (t1, t2):
                self.pused[i][j] += 1
                self.pused[j][i] += 1
            for i in t1:
                for j in t2:
                    self.opp_rep += self.oused[i][j]
                    self.oused[i][j] += 1
                    self.oused[j][i] += 1
        for i in players:
            self.cnt[i] += 1
        self.last = [False] * self.n
        for i in players:
            self.last[i] = True
        self.units += units

    def spread(self) -> int:
        if self.mix_mode:
            total = 0
            for g in (0, 1):
                values = [self.cnt[i] for i in range(self.n) if self.group[i] == g]
                if values:
                    total += max(values) - min(values)
            return total
        return max(self.cnt) - min(self.cnt) if self.cnt else 0


def _top_subsets(
    pool: list[int], size: int, pcost: list[float], limit: int
) -> list[tuple[float, tuple[int, ...]]]:
    """Subset pemain dengan biaya terendah (pemain yang paling pantas main)."""
    if size == 0:
        return [(0.0, ())]
    if len(pool) < size:
        return []
    ordered = sorted(pool, key=pcost.__getitem__)[: size + EXTRA_POOL]
    scored = [(sum(pcost[i] for i in combo), combo) for combo in itertools.combinations(ordered, size)]
    scored.sort(key=lambda item: item[0])
    return scored[:limit]


def _plan_round(S: _State, rng: random.Random):
    """Pilih 8 pemain + susunan pasangan terbaik untuk satu game berikutnya.

    Return: (units, [(team1, team2), (team1, team2)]) atau None.
    units = biaya jenis pasangan (0 = pasangan A+B yang belum pernah dipakai).
    """
    n = S.n
    pools = [[i for i in range(n) if S.group[i] == g] for g in (0, 1)]

    # Biaya jenis pasangan:
    #   0      -> pasangan A+B yang belum pernah dipakai (mode Mix) / pasangan baru (mode Terpisah)
    #   1      -> pasangan satu regu yang belum pernah dipakai (hanya mode Mix, setelah A+B habis)
    #   2+N    -> pasangan yang sudah pernah dipakai N kali
    pc = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if S.forb[i][j]:
                u = BIG
            else:
                used = S.pused[i][j]
                if used == 0:
                    u = 1 if (S.mix_mode and S.group[i] == S.group[j]) else 0
                else:
                    u = 2 + used
            pc[i][j] = pc[j][i] = u

    pcost = [
        W_FAIR * S.cnt[i] + (W_REST if S.last[i] else 0) + rng.random() * JITTER
        for i in range(n)
    ]
    oc = S.oused

    def opp_cost(t1: tuple[int, int], t2: tuple[int, int]) -> int:
        return oc[t1[0]][t2[0]] + oc[t1[0]][t2[1]] + oc[t1[1]][t2[0]] + oc[t1[1]][t2[1]]

    layout_cache: dict[tuple[int, ...], Any] = {}

    def layout(sub: tuple[int, ...]):
        """Cara terbaik membagi 4 pemain satu regu menjadi 2 pasangan."""
        if sub in layout_cache:
            return layout_cache[sub]
        a, b, c, d = sub
        best = None
        for t1, t2 in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))):
            u = pc[t1[0]][t1[1]] + pc[t2[0]][t2[1]]
            if u >= BIG:
                continue
            score = W_PAIR * u + W_OPP * opp_cost(t1, t2) + rng.random()
            if best is None or score < best[0]:
                best = (score, u, t1, t2)
        layout_cache[sub] = best
        return best

    # Semua kombinasi 4 pemain dari kandidat teratas ikut dipertimbangkan, supaya
    # pasangan A+B yang masih baru tetap bisa ditemukan walau pemainnya baru main.
    raw4 = [_top_subsets(pools[g], 4, pcost, 126) for g in (0, 1)]
    lay4: list[list[tuple[float, tuple[int, ...], Any]]] = []
    for g in (0, 1):
        entries = []
        for cost, sub in raw4[g][:40]:
            key = tuple(sorted(sub))
            lay = layout(key)
            if lay is not None:
                entries.append((cost + lay[0], key, lay))
        entries.sort(key=lambda e: e[0])
        lay4.append(entries)

    options: list[tuple[float, int, list[tuple[tuple[int, int], tuple[int, int]]]]] = []

    # Opsi 1: satu lapangan Regu A (A+A vs A+A), satu lapangan Regu B (B+B vs B+B)
    if lay4[0] and lay4[1]:
        ea, eb = lay4[0][0], lay4[1][0]
        options.append((
            ea[0] + eb[0],
            ea[2][1] + eb[2][1],
            [(ea[2][2], ea[2][3]), (eb[2][2], eb[2][3])],
        ))

    # Opsi 2: dua lapangan dari regu yang sama (8 pemain satu regu)
    for g in (0, 1):
        best_pair = None
        for cost8, sub8 in _top_subsets(pools[g], 8, pcost, 10):
            first, rest = sub8[0], sub8[1:]
            for comb in itertools.combinations(rest, 3):
                s1 = tuple(sorted((first,) + comb))
                s2 = tuple(sorted(x for x in sub8 if x not in s1))
                l1, l2 = layout(s1), layout(s2)
                if l1 is None or l2 is None:
                    continue
                total = cost8 + l1[0] + l2[0]
                if best_pair is None or total < best_pair[0]:
                    best_pair = (total, l1[1] + l2[1], [(l1[2], l1[3]), (l2[2], l2[3])])
        if best_pair is not None:
            options.append(best_pair)

    if S.mix_mode:
        # Opsi 3 (utama mode Mix): dua lapangan, setiap pasangan = 1 A + 1 B
        if raw4[0] and raw4[1]:
            perms = PERMS4[:]
            rng.shuffle(perms)
            best_mm = None
            for ca, sa in raw4[0]:
                if best_mm is not None and ca + raw4[1][0][0] >= best_mm[0]:
                    break
                for cb, sb in raw4[1]:
                    base = ca + cb
                    if best_mm is not None and base >= best_mm[0]:
                        break
                    best_u, best_p = BIG, None
                    for p in perms:
                        u = (
                            pc[sa[0]][sb[p[0]]] + pc[sa[1]][sb[p[1]]]
                            + pc[sa[2]][sb[p[2]]] + pc[sa[3]][sb[p[3]]]
                        )
                        if u < best_u:
                            best_u, best_p = u, p
                            if u == 0:
                                break
                    if best_p is None:
                        continue
                    total = base + W_PAIR * best_u + rng.random()
                    if best_mm is None or total < best_mm[0]:
                        best_mm = (total, best_u, sa, sb, best_p)
            if best_mm is not None:
                total, units, sa, sb, perm = best_mm
                teams = [(sa[k], sb[perm[k]]) for k in range(4)]
                best_grouping = None
                for (x, y), (z, w) in GROUPINGS4:
                    cost = opp_cost(teams[x], teams[y]) + opp_cost(teams[z], teams[w]) + rng.random()
                    if best_grouping is None or cost < best_grouping[0]:
                        best_grouping = (cost, [(teams[x], teams[y]), (teams[z], teams[w])])
                assert best_grouping is not None
                options.append((total + W_OPP * best_grouping[0], units, best_grouping[1]))

        # Opsi 4 (masa transisi): satu lapangan A+B vs A+B, lapangan lain A+A vs A+A / B+B vs B+B
        current_best_units = min((o[1] for o in options), default=BIG)
        if current_best_units > 2:
            for g in (0, 1):
                h = 1 - g
                same_subs = _top_subsets(pools[g], 2, pcost, 12)
                other_subs = _top_subsets(pools[h], 2, pcost, 12)
                best_h = None
                for c1, s1 in same_subs:
                    for c2, s2 in other_subs:
                        base = c1 + c2
                        if best_h is not None and base >= best_h[0]:
                            continue
                        straight = pc[s1[0]][s2[0]] + pc[s1[1]][s2[1]]
                        crossed = pc[s1[0]][s2[1]] + pc[s1[1]][s2[0]]
                        u = min(straight, crossed)
                        if u >= BIG:
                            continue
                        if straight <= crossed:
                            teams = ((s1[0], s2[0]), (s1[1], s2[1]))
                        else:
                            teams = ((s1[0], s2[1]), (s1[1], s2[0]))
                        mixed_total = base + W_PAIR * u + rng.random()
                        s1set = set(s1)
                        for entry in lay4[g]:
                            if s1set.isdisjoint(entry[1]):
                                total = mixed_total + entry[0]
                                if best_h is None or total < best_h[0]:
                                    lay = entry[2]
                                    best_h = (total, u + lay[1], [teams, (lay[2], lay[3])])
                                break
                if best_h is not None:
                    options.append(best_h)

    if not options:
        return None
    options.sort(key=lambda o: o[0])
    _total, units, matches = options[0]
    return units, matches


def _run_once(base: _State, target: int, rng: random.Random):
    S = base.clone()
    games: list[list[tuple[tuple[int, int], tuple[int, int]]]] = []
    while not all(c >= target for c in S.cnt):
        if len(games) >= MAX_GAMES:
            raise ValueError("Jadwal terlalu panjang. Kurangi target main atau tambah pemain.")
        planned = _plan_round(S, rng)
        if planned is None:
            raise ValueError(
                "Tidak ditemukan susunan pasangan yang memenuhi semua aturan. "
                "Coba tambah jumlah pemain atau acak ulang."
            )
        units, matches = planned
        S.apply(matches, units)
        games.append(matches)
    return games, S


def generate_schedule(
    regu_a: list[str],
    regu_b: list[str],
    mode: str,
    target_per_player: int = 3,
    courts: int = 2,
    history: list[dict[str, Any]] | None = None,
    seed: int | None = None,
) -> list[dict[str, Any]]:
    """Buat jadwal. Game yang sudah selesai (history) dipertahankan apa adanya."""
    history = list(history or [])
    if courts != REQUIRED_COURTS:
        raise ValueError("Jadwal ini menggunakan tepat 2 lapangan agar keduanya selalu terisi.")
    if target_per_player < 1:
        raise ValueError("Target main minimal 1 kali.")
    problems = validate_rosters(regu_a, regu_b, mode)
    if problems:
        raise ValueError(" ".join(problems))

    rng = random.Random(seed if seed is not None else random.SystemRandom().randrange(1, 2**63))
    base = _State(regu_a, regu_b, mix_mode=(mode == MODE_MIX))
    base.load_history(history)
    if all(c >= target_per_player for c in base.cnt):
        return history

    # Beberapa kali percobaan; ambil hasil terbaik.
    best = None
    deadline = _clock.perf_counter() + TIME_BUDGET_SECONDS
    last_error: Exception | None = None
    for attempt in range(MAX_RESTARTS):
        if attempt >= 2 and best is not None and _clock.perf_counter() > deadline:
            break
        try:
            games, S = _run_once(base, target_per_player, rng)
        except ValueError as exc:
            last_error = exc
            continue
        # Urutan prioritas: game paling sedikit -> jenis pasangan -> pemerataan -> jeda -> variasi lawan
        key = (len(games), S.units - base.units, S.spread(), S.consec - base.consec, S.opp_rep - base.opp_rep)
        if best is None or key < best[0]:
            best = (key, games)
            if key[1:] == (0, 0, 0, 0) or (key[2] <= 1 and key[1] == 0 and key[3] == 0 and key[4] == 0):
                break
    if best is None:
        raise last_error or ValueError("Gagal membuat jadwal.")

    games = best[1]
    next_match_no = 1
    for old_session in history:
        for old_match in old_session.get("matches", []):
            next_match_no = max(next_match_no, int(old_match.get("match_no", 0)) + 1)

    names = base.names
    group = base.group

    def team_names(team: tuple[int, int]) -> list[str]:
        ordered = sorted(team, key=lambda i: (group[i], names[i]))
        return [names[i] for i in ordered]

    new_sessions: list[dict[str, Any]] = []
    for offset, matches in enumerate(games, start=1):
        order = list(matches)
        rng.shuffle(order)
        built = []
        for court, (t1, t2) in enumerate(order, start=1):
            built.append({
                "team1": team_names(t1),
                "team2": team_names(t2),
                "match_no": next_match_no,
                "court": court,
            })
            next_match_no += 1
        new_sessions.append({"session_no": len(history) + offset, "matches": built})

    result = history + new_sessions
    errors = validate_schedule(result, regu_a, regu_b, mode)
    if errors:
        raise ValueError("Jadwal gagal divalidasi: " + " ".join(errors))
    return result


def _group_lookup(regu_a: list[str], regu_b: list[str]) -> dict[str, str]:
    lookup = {normalize_name(n): "A" for n in regu_a}
    lookup.update({normalize_name(n): "B" for n in regu_b})
    return lookup


def match_type(match: dict[str, Any], group_of: dict[str, str]) -> str:
    """'MIX' (tiap pasangan 1A+1B), 'A' (semua Regu A), 'B' (semua Regu B), atau '?'."""
    team1, team2 = list(match.get("team1", [])), list(match.get("team2", []))
    groups1 = sorted(group_of.get(normalize_name(n), "?") for n in team1)
    groups2 = sorted(group_of.get(normalize_name(n), "?") for n in team2)
    if groups1 == ["A", "B"] and groups2 == ["A", "B"]:
        return "MIX"
    allg = set(groups1 + groups2)
    if allg == {"A"}:
        return "A"
    if allg == {"B"}:
        return "B"
    return "?"


def validate_schedule(
    sessions: list[dict[str, Any]],
    regu_a: list[str],
    regu_b: list[str],
    mode: str,
) -> list[str]:
    errors: list[str] = []
    group_of = _group_lookup(regu_a, regu_b)

    for session in sessions:
        game_no = session.get("session_no")
        used_in_game: set[str] = set()
        matches = session.get("matches", [])
        if len(matches) != REQUIRED_COURTS:
            errors.append(f"Game {game_no}: wajib ada 2 pertandingan agar Lapangan 1 dan 2 sama-sama terisi.")
        if matches and sorted(int(m.get("court", 0)) for m in matches) != [1, 2]:
            errors.append(f"Game {game_no}: pertandingan harus mengisi Lapangan 1 dan Lapangan 2.")
        for match in matches:
            team1, team2 = list(match.get("team1", [])), list(match.get("team2", []))
            players = team1 + team2
            label = f"Game {game_no}, Match {match.get('match_no', '?')}"
            if len(team1) != 2 or len(team2) != 2:
                errors.append(f"{label}: setiap pertandingan harus 2 vs 2.")
                continue
            keys = [normalize_name(n) for n in players]
            if len(set(keys)) != 4:
                errors.append(f"{label}: ada pemain ganda dalam satu pertandingan.")
            if used_in_game.intersection(keys):
                errors.append(f"{label}: ada pemain yang juga main di lapangan lain pada game yang sama.")
            used_in_game.update(keys)
            if is_forbidden_partner(*team1) or is_forbidden_partner(*team2):
                errors.append(f"{label}: ada pasangan yang dilarang.")
            kind = match_type(match, group_of)
            if mode == MODE_MIX:
                if kind == "?":
                    errors.append(f"{label}: komposisi harus A+B vs A+B, A+A vs A+A, atau B+B vs B+B.")
            elif kind not in ("A", "B"):
                errors.append(f"{label}: mode Terpisah hanya boleh A+A vs A+A atau B+B vs B+B.")
    return errors


def summarize_counts(
    sessions: list[dict[str, Any]],
    regu_a: list[str],
    regu_b: list[str],
    mode: str | None = None,
) -> Counter[str]:
    lookup = {normalize_name(n): n for n in list(regu_a) + list(regu_b)}
    counts: Counter[str] = Counter({n: 0 for n in lookup.values()})
    for session in sessions:
        for match in session.get("matches", []):
            for name in list(match.get("team1", [])) + list(match.get("team2", [])):
                canonical = lookup.get(normalize_name(name))
                if canonical is not None:
                    counts[canonical] += 1
    return counts


def players_in_session(session: dict[str, Any]) -> set[str]:
    names: set[str] = set()
    for match in session.get("matches", []):
        names.update(normalize_name(n) for n in match.get("team1", []))
        names.update(normalize_name(n) for n in match.get("team2", []))
    return names


def session_not_playing(
    sessions: list[dict[str, Any]], regu_a: list[str], regu_b: list[str], mode: str | None = None
) -> dict[int, list[str]]:
    players = list(regu_a) + list(regu_b)
    result: dict[int, list[str]] = {}
    for session in sessions:
        playing = players_in_session(session)
        result[int(session.get("session_no", 0))] = [n for n in players if normalize_name(n) not in playing]
    return result


def rest_report(sessions: list[dict[str, Any]], regu_a: list[str], regu_b: list[str]) -> list[tuple[str, int, int]]:
    """Daftar (nama, game_sebelumnya, game_sekarang) untuk pemain yang main di dua game berurutan."""
    lookup = {normalize_name(n): n for n in list(regu_a) + list(regu_b)}
    events: list[tuple[str, int, int]] = []
    prev: set[str] = set()
    prev_no = 0
    for session in sessions:
        current = players_in_session(session)
        game_no = int(session.get("session_no", 0))
        for key in sorted(current & prev):
            if key in lookup:
                events.append((lookup[key], prev_no, game_no))
        prev, prev_no = current, game_no
    return events


def pair_usage(sessions: list[dict[str, Any]], regu_a: list[str], regu_b: list[str]) -> list[dict[str, Any]]:
    group_of = _group_lookup(regu_a, regu_b)
    usage: dict[frozenset[str], dict[str, Any]] = {}
    for session in sessions:
        for match in session.get("matches", []):
            for team in (match["team1"], match["team2"]):
                key = pair_key(*team)
                groups = "+".join(sorted(group_of.get(normalize_name(n), "?") for n in team))
                entry = usage.setdefault(key, {"names": list(team), "type": groups, "count": 0, "games": []})
                entry["count"] += 1
                entry["games"].append(int(session.get("session_no", 0)))
    return list(usage.values())


def phase_summary(sessions: list[dict[str, Any]], regu_a: list[str], regu_b: list[str]) -> dict[str, Any]:
    """Ringkasan fase mode Mix: game mana yang masih pasangan A+B dan mana yang sudah A+A / B+B."""
    group_of = _group_lookup(regu_a, regu_b)
    first_same: int | None = None
    mixed_games: list[int] = []
    same_games: list[int] = []
    for session in sessions:
        kinds = [match_type(m, group_of) for m in session.get("matches", [])]
        game_no = int(session.get("session_no", 0))
        if kinds and all(k == "MIX" for k in kinds):
            mixed_games.append(game_no)
        else:
            same_games.append(game_no)
            if first_same is None and any(k in ("A", "B") for k in kinds):
                first_same = game_no
    used_ab = {
        key for key, item in ((pair_key(*e["names"]), e) for e in pair_usage(sessions, regu_a, regu_b))
        if item["type"] == "A+B"
    }
    return {
        "first_same_game": first_same,
        "mixed_games": mixed_games,
        "same_games": same_games,
        "ab_used": len(used_ab),
        "ab_total": len(regu_a) * len(regu_b),
    }


def estimate_games(n_a: int, n_b: int, mode: str, target: int) -> int:
    if mode == MODE_MIX:
        return max(math.ceil(n_a * target / 4), math.ceil(n_b * target / 4)) if n_a and n_b else 0
    return math.ceil((n_a + n_b) * target / 8)


def rest_is_possible(n_a: int, n_b: int, mode: str) -> bool:
    if mode == MODE_MIX:
        return n_a >= 8 and n_b >= 8
    return n_a + n_b >= 16


# ============================================================
# PAGE CONFIG & HELPERS
# ============================================================
st.set_page_config(
    page_title="Badminton Match Randomizer",
    page_icon="🏸",
    layout="wide",
    initial_sidebar_state="expanded",
)


def stretch(func, *args, **kwargs):
    """Panggil widget Streamlit selebar kolom (kompatibel versi lama & baru)."""
    try:
        return func(*args, width="stretch", **kwargs)
    except Exception:  # versi Streamlit lama
        return func(*args, use_container_width=True, **kwargs)


def card():
    try:
        return st.container(border=True)
    except TypeError:
        return st.container()


def active_roster(regu_a: list[str], regu_b: list[str]) -> list[tuple[str, str]]:
    return [(name, "Regu A") for name in regu_a] + [(name, "Regu B") for name in regu_b]


def match_roster_label(match: dict[str, Any], regu_a: list[str], regu_b: list[str]) -> str:
    kind = match_type(match, _group_lookup(regu_a, regu_b))
    return {"MIX": "MIX A+B", "A": "REGU A", "B": "REGU B"}.get(kind, "CAMPUR")


def format_time_range(start_time: time, duration: int, game_no: int) -> tuple[str, str]:
    if not duration:
        return "", ""
    start_dt = datetime.combine(date.today(), start_time) + timedelta(minutes=duration * (game_no - 1))
    end_dt = start_dt + timedelta(minutes=duration)
    return start_dt.strftime("%H:%M"), end_dt.strftime("%H:%M")


def schedule_to_excel(
    sessions: list[dict[str, Any]],
    regu_a: list[str],
    regu_b: list[str],
    mode: str,
    target: int,
    start_time: time,
    duration: int,
    completed_count: int = 0,
) -> bytes:
    """Excel rapi: sheet 'Jadwal' (siap cetak 1 halaman) + sheet 'Rekap Main'."""
    from openpyxl import Workbook
    from openpyxl.styles import Border, Side
    from openpyxl.worksheet.properties import PageSetupProperties

    group_of = _group_lookup(regu_a, regu_b)
    not_playing = session_not_playing(sessions, regu_a, regu_b, mode)
    thin = Side(style="thin", color="BFBFBF")
    border = Border(left=thin, right=thin, top=thin, bottom=thin)
    head_fill = PatternFill("solid", fgColor="17365D")
    head_font = Font(color="FFFFFF", bold=True, size=11)
    from openpyxl.cell.rich_text import CellRichText, TextBlock
    from openpyxl.cell.text import InlineFont

    blue = InlineFont(color="0EA5E9", b=True, sz=11)
    orange = InlineFont(color="EA580C", b=True, sz=11)
    grey = InlineFont(color="94A3B8", sz=9)
    zebra = PatternFill("solid", fgColor="F3F4F6")
    center = Alignment(horizontal="center", vertical="center", wrap_text=True)

    wb = Workbook()
    ws = wb.active
    ws.title = "Jadwal"
    ws.merge_cells("A1:E1")
    ws["A1"] = "JADWAL BADMINTON"
    ws["A1"].font = Font(bold=True, size=16, color="17365D")
    ws["A1"].alignment = Alignment(horizontal="center", vertical="center")
    ws.row_dimensions[1].height = 28
    ws.merge_cells("A2:E2")
    info = f"{mode} · Target {target}x main"
    if duration:
        info += f" · {duration} menit/game"
    ws["A2"] = info
    ws["A2"].font = Font(italic=True, color="6B7280")
    ws["A2"].alignment = Alignment(horizontal="center")

    headers = ["Game", "Waktu", "Lapangan 1", "Lapangan 2", "Istirahat"]
    for col, text in enumerate(headers, start=1):
        cell = ws.cell(row=4, column=col, value=text)
        cell.fill, cell.font, cell.alignment, cell.border = head_fill, head_font, center, border
    ws.row_dimensions[4].height = 24

    for offset, session in enumerate(sessions):
        row = 5 + offset
        game_no = int(session["session_no"])
        t0, t1 = format_time_range(start_time, duration, game_no)
        by_court = {int(m.get("court", i + 1)): m for i, m in enumerate(session.get("matches", []))}
        values = [game_no, f"{t0}–{t1}" if t0 else "-"]
        for court in (1, 2):
            m = by_court.get(court)
            if m:
                values.append(CellRichText(
                    TextBlock(blue, " & ".join(m["team1"])),
                    TextBlock(grey, "\nVS\n"),
                    TextBlock(orange, " & ".join(m["team2"])),
                ))
            else:
                values.append("-")
        values.append(", ".join(not_playing.get(game_no, [])) or "-")
        for col, value in enumerate(values, start=1):
            cell = ws.cell(row=row, column=col, value=value)
            cell.border, cell.alignment = border, center
            if offset % 2 == 1:
                cell.fill = zebra
            if col == 1:
                cell.font = Font(bold=True, size=12)
        ws.row_dimensions[row].height = 50

    last = 5 + len(sessions) - 1
    ws.cell(row=last + 2, column=1, value="Biru = tim pertama, oranye = tim lawan").font = Font(
        italic=True, size=9, color="6B7280"
    )
    for col, width in zip("ABCDE", (8, 14, 34, 34, 36)):
        ws.column_dimensions[col].width = width
    ws.freeze_panes = "A5"
    ws.page_setup.orientation = "landscape"
    ws.page_setup.fitToWidth = 1
    ws.page_setup.fitToHeight = 0
    ws.sheet_properties.pageSetUpPr = PageSetupProperties(fitToPage=True)
    ws.print_title_rows = "4:4"

    # Sheet 2: rekap main per pemain
    rk = wb.create_sheet("Rekap Main")
    counts = summarize_counts(sessions, regu_a, regu_b, mode)
    heads = ["Nama", "Regu"] + [f"G{int(s['session_no'])}" for s in sessions] + ["Total"]
    for col, text in enumerate(heads, start=1):
        cell = rk.cell(row=1, column=col, value=text)
        cell.fill, cell.font, cell.alignment, cell.border = head_fill, head_font, center, border
    play_fill = PatternFill("solid", fgColor="BBF7D0")
    for r, (name, group) in enumerate(active_roster(regu_a, regu_b), start=2):
        rk.cell(row=r, column=1, value=name)
        rk.cell(row=r, column=2, value=group)
        for c, session in enumerate(sessions, start=3):
            played = normalize_name(name) in players_in_session(session)
            cell = rk.cell(row=r, column=c, value="✔" if played else "")
            if played:
                cell.fill = play_fill
        rk.cell(row=r, column=len(sessions) + 3, value=int(counts[name])).font = Font(bold=True)
        for c in range(1, len(sessions) + 4):
            cell = rk.cell(row=r, column=c)
            cell.border = border
            if c > 1:
                cell.alignment = center
    rk.column_dimensions["A"].width = 18
    rk.column_dimensions["B"].width = 9
    for c in range(3, len(sessions) + 4):
        rk.column_dimensions[get_column_letter(c)].width = 7
    rk.freeze_panes = "C2"
    rk.page_setup.orientation = "landscape"
    rk.sheet_properties.pageSetUpPr = PageSetupProperties(fitToPage=True)
    rk.page_setup.fitToHeight = 0

    output = io.BytesIO()
    wb.save(output)
    return output.getvalue()


# ============================================================
# STYLE
# ============================================================
st.markdown(
    """
    <style>
      .main-title {font-size: 1.7rem; font-weight: 800; margin-bottom: .6rem;}
      .tm {display:inline-block; padding:.2rem .7rem; border-radius:10px; font-weight:700; font-size:.92rem; border:1.5px solid; white-space:nowrap; margin:.1rem 0;}
      .tm.t1 {color:#38bdf8; background: rgba(56,189,248,.14); border-color: rgba(56,189,248,.65);}
      .tm.t2 {color:#ea580c; background: rgba(234,88,12,.12); border-color: rgba(234,88,12,.55);}
      .vs {color:#94a3b8; font-size:.72rem; font-weight:800; margin:0 .4rem;}
      table.sch {width:100%; border-collapse:collapse; font-size:.9rem;}
      .sch th {background:#17365D; color:#fff; text-align:left; padding:.45rem .6rem; white-space:nowrap;}
      .sch td {padding:.32rem .6rem; border-bottom:1px solid rgba(128,128,128,.25); vertical-align:middle;}
      .sch tr.done td {background: rgba(22,163,74,.08);}
      .sch .g {font-weight:800; white-space:nowrap;}
      .sch .t {display:block; color:#64748b; font-size:.74rem; font-weight:600;}
      .sch .r {color:#64748b; font-size:.8rem;}
      .sch-wrap {overflow-x:auto;}
    </style>
    <div class="main-title">🏸 Badminton Match Randomizer</div>
    """,
    unsafe_allow_html=True,
)


# ============================================================
# SIDEBAR
# ============================================================
st.sidebar.header("⚙️ Pengaturan main")
mode = st.sidebar.radio(
    "Mode",
    options=[MODE_MIX, MODE_SINGLE_REGU],
    format_func=lambda v: "🔀 Mix A+B" if v == MODE_MIX else "🧩 Terpisah (A vs A, B vs B)",
)
st.sidebar.caption(
    "Pasangan 1 A + 1 B dulu, setelah habis baru A+A vs A+A dan B+B vs B+B."
    if mode == MODE_MIX else
    "Hanya A+A vs A+A dan B+B vs B+B."
)
target = st.sidebar.number_input(
    "Target main per pemain *", min_value=1, max_value=20, value=None, step=1, placeholder="Wajib diisi",
)
duration = st.sidebar.number_input(
    "Durasi per game (menit) *", min_value=10, max_value=90, value=None, step=5, placeholder="Wajib diisi",
)
start_time = st.sidebar.time_input("Jam mulai", value=time(18, 0))
courts = REQUIRED_COURTS


# ============================================================
# INPUT PEMAIN
# ============================================================
SAMPLE_A = ["Andi", "Budi", "Candra", "Dedi", "Eko", "Fajar", "Gilang", "Hadi"]
SAMPLE_B = ["Ayu", "Bella", "Citra", "Dewi", "Eka", "Fitri", "Gita", "Hana"]


def _fill_sample() -> None:
    st.session_state.input_regu_a = "\n".join(SAMPLE_A)
    st.session_state.input_regu_b = "\n".join(SAMPLE_B)


def _clear_names() -> None:
    st.session_state.input_regu_a = ""
    st.session_state.input_regu_b = ""


col_a, col_b = st.columns(2, gap="large")
with col_a:
    st.markdown("#### 🔵 Regu A")
    raw_a = st.text_area("Regu A", height=180, placeholder="Satu nama per baris",
                         key="input_regu_a", label_visibility="collapsed")
    regu_a = parse_names(raw_a)
    st.caption(f"{len(regu_a)} pemain")
with col_b:
    st.markdown("#### 🟠 Regu B")
    raw_b = st.text_area("Regu B", height=180, placeholder="Satu nama per baris",
                         key="input_regu_b", label_visibility="collapsed")
    regu_b = parse_names(raw_b)
    st.caption(f"{len(regu_b)} pemain")

b1, b2, _sp = st.columns([1, 1, 4])
b1.button("Isi contoh", on_click=_fill_sample)
b2.button("Kosongkan", on_click=_clear_names)

roster_errors = validate_rosters(regu_a, regu_b, mode) if (regu_a or regu_b) else ["Isi nama pemain dulu."]
missing: list[str] = []
if target is None:
    missing.append("Target main")
if duration is None:
    missing.append("Durasi")
for error in roster_errors:
    if error != "Isi nama pemain dulu.":
        st.error(error)
if missing:
    st.warning("Isi dulu di Pengaturan: " + " & ".join(missing) + ".")
validation_errors = roster_errors + missing

if not validation_errors and not rest_is_possible(len(regu_a), len(regu_b), mode):
    st.caption("⚠️ Pemain kurang dari ideal (8 per regu untuk Mix, 16 total untuk Terpisah): sebagian pemain bisa main berturut-turut.")


# ============================================================
# SESSION STATE
# ============================================================
config_signature = (
    tuple(normalize_name(n) for n in regu_a),
    tuple(normalize_name(n) for n in regu_b),
    mode,
    int(target) if target is not None else None,
    int(courts),
    "games_v9",
)
st.session_state.setdefault("schedule", [])
st.session_state.setdefault("schedule_signature", config_signature)
st.session_state.setdefault("completed_selector", 0)

if st.session_state.schedule_signature != config_signature:
    if st.session_state.schedule:
        st.toast("Pengaturan berubah, jadwal lama dihapus.")
    st.session_state.schedule = []
    st.session_state.completed_selector = 0
    st.session_state.schedule_signature = config_signature


# ============================================================
# TOMBOL ACAK
# ============================================================
has_schedule = bool(st.session_state.schedule)
c_go, c_reset = st.columns([3, 1])
with c_go:
    randomize_clicked = stretch(
        st.button,
        "🔄 ACAK ULANG (game belum selesai)" if has_schedule else "🎲 ACAK JADWAL",
        type="primary",
        disabled=bool(validation_errors),
    )
with c_reset:
    reset_clicked = stretch(st.button, "🗑️ Hapus", disabled=not has_schedule)

if reset_clicked:
    st.session_state.schedule = []
    st.session_state.completed_selector = 0
    st.rerun()

if randomize_clicked and not validation_errors:
    old = st.session_state.schedule
    done = max(0, min(int(st.session_state.get("completed_selector", 0)), len(old)))
    try:
        with st.spinner("Menyusun jadwal..."):
            result = generate_schedule(
                regu_a=regu_a, regu_b=regu_b, mode=mode,
                target_per_player=int(target), courts=int(courts), history=old[:done],
            )
        st.session_state.schedule = result
        st.session_state.completed_selector = done
        st.session_state.schedule_signature = config_signature
        st.rerun()
    except Exception as exc:
        st.error(str(exc))


# ============================================================
# HASIL
# ============================================================
schedule = st.session_state.schedule
group_of = _group_lookup(regu_a, regu_b)

if schedule and not validation_errors:
    counts = summarize_counts(schedule, regu_a, regu_b, mode)
    schedule_errors = validate_schedule(schedule, regu_a, regu_b, mode)
    rest_events = rest_report(schedule, regu_a, regu_b)
    if mode == MODE_MIX:
        spread = max(
            (max(counts[n] for n in grp) - min(counts[n] for n in grp)) if grp else 0
            for grp in (regu_a, regu_b)
        )
    else:
        vals = [counts[n] for n in regu_a + regu_b]
        spread = max(vals) - min(vals)

    st.divider()
    table_area = st.container()   # diisi di bawah, setelah status "selesai" dibaca

    checks = [
        "❌ Ada aturan dilanggar" if schedule_errors else "✅ Lapangan tidak bentrok",
        "✅ Jumlah main merata" if spread <= 1 else f"⚠️ Selisih main {spread}x",
        "✅ Semua pemain dapat jeda" if not rest_events else f"⚠️ {len(rest_events)}x main berturut-turut",
    ]
    st.caption("  ·  ".join(checks))

    k1, k2 = st.columns([1, 1])
    with k1:
        completed_count = st.selectbox(
            "Game yang sudah selesai (dikunci saat acak ulang)",
            options=list(range(len(schedule) + 1)),
            format_func=lambda v: "Belum ada" if v == 0 else f"Sampai Game {v}",
            key="completed_selector",
        )
    with k2:
        st.write("")
        st.write("")
        stretch(
            st.download_button,
            "⬇️ Download Jadwal (Excel)",
            data=schedule_to_excel(
                sessions=schedule, regu_a=regu_a, regu_b=regu_b, mode=mode,
                target=int(target), start_time=start_time, duration=int(duration or 0),
                completed_count=int(completed_count),
            ),
            file_name="Jadwal_Badminton.xlsx",
            mime="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
            type="primary",
        )

    # ---- tabel jadwal ringkas (muat 1 layar untuk screenshot) ----
    not_playing = session_not_playing(schedule, regu_a, regu_b, mode)

    def team_html(team: list[str], cls: str) -> str:
        return f'<span class="tm {cls}">' + " &amp; ".join(escape(str(n)) for n in team) + "</span>"

    rows_html = []
    for session in schedule:
        game_no = int(session["session_no"])
        t0, t1 = format_time_range(start_time, int(duration or 0), game_no)
        time_html = f'<span class="t">{t0}–{t1}</span>' if t0 else ""
        by_court = {int(m.get("court", i + 1)): m for i, m in enumerate(session.get("matches", []))}
        cells = []
        for court_no in (1, 2):
            m = by_court.get(court_no)
            cells.append(
                f'<td>{team_html(m["team1"], "t1")}<span class="vs">VS</span>{team_html(m["team2"], "t2")}</td>'
                if m else "<td>–</td>"
            )
        resting = ", ".join(escape(n) for n in not_playing.get(game_no, [])) or "–"
        mark = " ✔" if game_no <= completed_count else ""
        rows_html.append(
            f'<tr class="{"done" if game_no <= completed_count else ""}">'
            f'<td class="g">Game {game_no}{mark}{time_html}</td>{cells[0]}{cells[1]}<td class="r">{resting}</td></tr>'
        )
    with table_area:
        st.markdown(
            '<div class="sch-wrap"><table class="sch"><thead><tr>'
            "<th>Game</th><th>Lapangan 1</th><th>Lapangan 2</th><th>Istirahat</th>"
            "</tr></thead><tbody>" + "".join(rows_html) + "</tbody></table></div>",
            unsafe_allow_html=True,
        )

    with st.expander("Rekap jumlah main"):
        recap = pd.DataFrame(
            [{"Regu": g, "Nama": n, "Main": int(counts[n]), "Target": int(target)} for n, g in active_roster(regu_a, regu_b)]
        )
        stretch(st.dataframe, recap, hide_index=True)
    if schedule_errors:
        st.error(" ".join(schedule_errors))