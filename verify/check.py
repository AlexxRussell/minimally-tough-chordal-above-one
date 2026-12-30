#!/usr/bin/env python3
"""Independent dual-mode verifier for minimally tough chordal graphs (t > 1).

Uses zero bare assert statements so execution under `python3 -B` and
`python3 -B -O` performs identical checks and produces identical JSON output.
"""

from __future__ import annotations

import itertools
import json
import random
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Set, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def toughness_and_cut(n: int, am: List[int]) -> Tuple[Fraction, int, int]:
    """Exact minimum |S| / c(G - S) over all separating sets S of a noncomplete graph."""
    full = (1 << n) - 1
    best = Fraction(n, 1)
    best_s = 0
    best_c = 1
    for r in range(0, n - 1):
        if r > 0 and Fraction(r, n - r) >= best:
            break
        for s_tuple in itertools.combinations(range(n), r):
            sm = 0
            for x in s_tuple:
                sm |= 1 << x
            rem = full ^ sm
            comps = 0
            seen = 0
            while rem ^ seen:
                lb = (rem ^ seen) & -(rem ^ seen)
                comps += 1
                q = lb
                seen |= lb
                while q:
                    u = (q & -q).bit_length() - 1
                    q &= q - 1
                    nxt = am[u] & (rem ^ seen)
                    seen |= nxt
                    q |= nxt
            if comps >= 2:
                val = Fraction(r, comps)
                if val < best:
                    best = val
                    best_s = sm
                    best_c = comps
    return best, best_s, best_c


def is_simplicial(am: List[int], v: int, rem: int) -> bool:
    nb = am[v] & rem
    x = nb
    while x:
        lb = x & -x
        u = lb.bit_length() - 1
        x ^= lb
        if ((am[u] & nb) | lb) != nb:
            return False
    return True


def is_chordal(n: int, am: List[int]) -> bool:
    rem = (1 << n) - 1
    while rem:
        removed = False
        for v in range(n):
            if ((rem >> v) & 1) and is_simplicial(am, v, rem):
                rem ^= 1 << v
                removed = True
                break
        if not removed:
            return False
    return True


def build_clique_tree(n: int, am: List[int]) -> Tuple[List[int], List[Set[int]]]:
    rem = (1 << n) - 1
    order: List[int] = []
    nbrs: Dict[int, int] = {}
    while rem:
        found = False
        for v in range(n):
            if ((rem >> v) & 1) and is_simplicial(am, v, rem):
                nbrs[v] = am[v] & rem
                order.append(v)
                rem ^= 1 << v
                found = True
                break
        require(found, "graph is not chordal")
    bags: List[int] = [1 << order[-1]]
    tadj: List[Set[int]] = [set()]
    for v in reversed(order[:-1]):
        nv = nbrs[v]
        require(nv != 0, "disconnected graph encountered in clique tree builder")
        hit = -1
        for i, b in enumerate(bags):
            if (b & nv) == nv:
                hit = i
                break
        require(hit >= 0, "failed to locate bag containing N(v)")
        if bags[hit] == nv:
            bags[hit] |= 1 << v
        else:
            idx = len(bags)
            bags.append(nv | (1 << v))
            tadj.append({hit})
            tadj[hit].add(idx)
    return bags, tadj


def verify_tree_properties(n: int, am: List[int], bags: List[int], tadj: List[Set[int]]) -> None:
    m = len(bags)
    require(m >= 2, "expected noncomplete graph with at least 2 maximal cliques")
    # Every vertex support is nonempty and connected.
    for v in range(n):
        sup = {i for i, b in enumerate(bags) if (b >> v) & 1}
        require(len(sup) >= 1, f"empty support for vertex {v}")
        start = next(iter(sup))
        seen = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for w in tadj[u]:
                if w in sup and w not in seen:
                    seen.add(w)
                    stack.append(w)
        require(seen == sup, f"disconnected support for vertex {v}")
    # Adjacency equals intersecting supports.
    for u in range(n):
        for v in range(u + 1, n):
            meet = any(((b >> u) & 1) and ((b >> v) & 1) for b in bags)
            adj = bool((am[u] >> v) & 1)
            require(meet == adj, f"support intersection mismatch on ({u}, {v})")


def is_clique(am: List[int], verts: List[int]) -> bool:
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            if not ((am[verts[i]] >> verts[j]) & 1):
                return False
    return True


def graph_from_older_masks(masks: Tuple[int, ...]) -> Tuple[int, List[int]]:
    n = len(masks)
    am = [0] * n
    for v, mask in enumerate(masks):
        for u in range(v):
            if (mask >> u) & 1:
                am[u] |= 1 << v
                am[v] |= 1 << u
    return n, am


def rand_chordal(rng: random.Random, n: int) -> List[int]:
    am = [0] * n
    k0 = rng.randint(3, min(5, n - 1))
    cliques = [set(range(k0))]
    for i in range(k0):
        for j in range(i + 1, k0):
            am[i] |= 1 << j
            am[j] |= 1 << i
    for v in range(k0, n):
        c = rng.choice(cliques)
        sz = rng.randint(min(3, len(c)), len(c))
        sub = rng.sample(sorted(c), sz)
        for u in sub:
            am[v] |= 1 << u
            am[u] |= 1 << v
        cliques.append(set(sub) | {v})
        if sz == len(c):
            cliques.remove(c)
    return am


def delete_edge(am: List[int], x: int, y: int) -> List[int]:
    out = list(am)
    out[x] ^= 1 << y
    out[y] ^= 1 << x
    return out


def verify_all_examples() -> Dict[str, object]:
    # 1. Six-vertex excess example from Section 6 of the proof analysis.
    n6, am6 = graph_from_older_masks((0, 1, 3, 7, 14, 28))
    require(is_chordal(n6, am6), "6-vertex example must be chordal")
    t6, s6, c6 = toughness_and_cut(n6, am6)
    require(t6 == Fraction(3, 2) and s6 == 14 and c6 == 2, f"6-vertex tau mismatch: {t6}, {s6}, {c6}")
    am6_del = delete_edge(am6, 4, 5)
    t6_del, s6_del, c6_del = toughness_and_cut(n6, am6_del)
    require(t6_del == Fraction(1, 1), f"6-vertex edge 45 deletion tau mismatch: {t6_del}, {s6_del}, {c6_del}")
    # Specifically verify witness X = {1, 2, 3} (mask 14) gives k = 3 components in G - 45 - X.
    rem14 = ((1 << 6) - 1) ^ 14
    comps14 = 0
    seen14 = 0
    while rem14 ^ seen14:
        lb = (rem14 ^ seen14) & -(rem14 ^ seen14)
        comps14 += 1
        q = lb
        seen14 |= lb
        while q:
            u = (q & -q).bit_length() - 1
            q &= q - 1
            nxt = am6_del[u] & (rem14 ^ seen14)
            seen14 |= nxt
            q |= nxt
    require(comps14 == 3, f"6-vertex X={{1,2,3}} component count mismatch: {comps14}")
    excess6 = comps14 * t6 - 3
    require(excess6 == Fraction(3, 2), "6-vertex excess k*t - |X| must be 3/2")

    # 2. Eight-vertex critical-vs-removable leaf-separator example.
    masks8 = (0, 1, 3, 7, 11, 13, 44, 104)
    n8, am8 = graph_from_older_masks(masks8)
    require(is_chordal(n8, am8), "8-vertex example must be chordal")
    t8, s8, c8 = toughness_and_cut(n8, am8)
    require(t8 == Fraction(3, 2), f"8-vertex tau mismatch: {t8}")
    res8 = {}
    for x, y in ((0, 1), (0, 3), (1, 3)):
        ti, si, ci = toughness_and_cut(n8, delete_edge(am8, x, y))
        res8[f"{x}{y}"] = {"tau": str(ti), "cut_mask": si, "components": ci}
    require(res8["01"] == {"tau": "4/3", "cut_mask": 60, "components": 3}, "8-vertex edge 01 mismatch")
    require(res8["03"]["tau"] == "3/2" and res8["13"]["tau"] == "3/2", "8-vertex removable edges mismatch")

    # 3. Deterministic mutation checks (negative controls verifying our checker rejects bad graphs).
    # C_4 is NOT chordal.
    am_c4 = [0b1010, 0b0101, 0b1010, 0b0101]
    require(not is_chordal(4, am_c4), "mutation check failed: C4 flagged chordal")
    # K_5 minus a triangle? K_5 is complete (excluded).
    # 3-tree path on 7..10 vertices: tau = 3/2, removable edges exist.
    path_checks = []
    for n in range(7, 11):
        am = [0] * n
        for i in range(n):
            for j in range(i + 1, min(n, i + 4)):
                am[i] |= 1 << j
                am[j] |= 1 << i
        require(is_chordal(n, am), f"3-tree path n={n} must be chordal")
        t, _, _ = toughness_and_cut(n, am)
        require(t == Fraction(3, 2), f"3-tree path n={n} tau mismatch: {t}")
        bags, tadj = build_clique_tree(n, am)
        verify_tree_properties(n, am, bags, tadj)
        leaves = [i for i in range(len(bags)) if len(tadj[i]) == 1]
        rem_cnt = 0
        for i in leaves:
            nb = next(iter(tadj[i]))
            sv = [v for v in range(n) if ((bags[i] & bags[nb]) >> v) & 1]
            for x, y in itertools.combinations(sv, 2):
                ti, _, _ = toughness_and_cut(n, delete_edge(am, x, y))
                if ti >= t:
                    rem_cnt += 1
        require(rem_cnt >= 1, f"3-tree path n={n} lacked removable leaf-separator edge")
        path_checks.append({"n": n, "tau": str(t), "removable_leaf_edges": rem_cnt})

    # 4. Deterministic random chordal t > 1 stress suite verifying eqs (2)-(5) and theorem conclusion.
    rng = random.Random(20261230)
    tested = 0
    leaf_rem_ok = 0
    crit_checked = 0
    disjoint_leaf_pairs = 0
    for trial in range(250):
        n = rng.randint(5, 10)
        am = rand_chordal(rng, n)
        m = sum(bin(x).count("1") for x in am) // 2
        if m == n * (n - 1) // 2:
            continue
        require(is_chordal(n, am), f"random chordal trial {trial} failed chordality")
        t, _, _ = toughness_and_cut(n, am)
        if t <= 1:
            continue
        tested += 1
        bags, tadj = build_clique_tree(n, am)
        verify_tree_properties(n, am, bags, tadj)
        for a in range(len(bags)):
            for b in tadj[a]:
                if b > a:
                    require(bin(bags[a] & bags[b]).count("1") >= 2 * t, "edge separator < 2t")
        leaves = [i for i in range(len(bags)) if len(tadj[i]) == 1]
        for idx_i in range(len(leaves)):
            for idx_j in range(idx_i + 1, len(leaves)):
                if bags[leaves[idx_i]] & bags[leaves[idx_j]]:
                    disjoint_leaf_pairs += 1
        found_rem = False
        for i in leaves:
            nb = next(iter(tadj[i]))
            si = bags[i] & bags[nb]
            wi = bags[i] ^ si
            require(wi != 0, "empty private vertex set")
            sv = [v for v in range(n) if (si >> v) & 1]
            for x, y in itertools.combinations(sv, 2):
                t2, cut_x, k = toughness_and_cut(n, delete_edge(am, x, y))
                if t2 >= t:
                    found_rem = True
                else:
                    crit_checked += 1
                    require(((cut_x >> x) & 1) == 0 and ((cut_x >> y) & 1) == 0, "endpoint in cut")
                    require(k >= 3, "critical leaf-separator pair had k < 3")
                    rem_x = ((1 << n) - 1) ^ cut_x
                    require((am[x] & rem_x) == (1 << y), "endpoint x not isolated")
                    require((am[y] & rem_x) == (1 << x), "endpoint y not isolated")
                    r_mask = ((1 << n) - 1) ^ (cut_x | (1 << x) | (1 << y))
                    i_verts = [v for v in range(n) if ((am[v] | (1 << v)) & r_mask) == 0]
                    require(x in i_verts and y in i_verts, "endpoints missing from I")
                    require(is_clique(am, i_verts), "I is not a clique")
                    require(len(i_verts) < t + 2, "|I| < t + 2 violated")
        require(found_rem, f"counterexample found at trial={trial}")
        leaf_rem_ok += 1

    # 5. Also verify negative control on non-chordal minimally 1-tough graph C_4 (tau(C4)=1, tau(P4)=1/2).
    tc4, _, _ = toughness_and_cut(4, am_c4)
    tp4, _, _ = toughness_and_cut(4, delete_edge(am_c4, 0, 1))
    require(tc4 == Fraction(1, 1) and tp4 == Fraction(1, 2), "C4 minimal 1-tough control failed")

    return {
        "status": "PASS",
        "six_vertex_excess": {
            "tau": str(t6),
            "cut_mask": s6,
            "components": c6,
            "deleted_edge_components": comps14,
            "excess": str(excess6),
        },
        "eight_vertex_leaf_separator": {"tau": str(t8), "edges": res8},
        "three_tree_paths": path_checks,
        "random_chordal_above_one": {
            "seed": 20261230,
            "tested": tested,
            "leaf_removable_ok": leaf_rem_ok,
            "critical_leaf_pairs_verified": crit_checked,
            "intersecting_leaf_pairs": disjoint_leaf_pairs,
        },
        "controls": {"c4_non_chordal": True, "c4_min_1_tough": True},
    }


def main() -> None:
    report = verify_all_examples()
    out_path = Path(__file__).resolve().parent / "report.json"
    out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
