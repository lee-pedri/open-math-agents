"""Rigorous exact-arithmetic enclosure for the bond percolation threshold of the kagome lattice.

Proves 13069/25000 <= p_c^bond(K) <= 32882/62500 (i.e. [0.522760, 0.526112])
using Wierman's substitution method on a 4-hexagon (pyrene, 16-triangle, 10-boundary-vertex)
cell compared against an anisotropic inhomogeneous martini reference lattice, with all
probabilities, criticality inequalities, and Strassen max-flow couplings verified in exact
arbitrary-precision Python integer / Fraction arithmetic (zero floating-point operations).
"""

import json
from collections import defaultdict, deque
from fractions import Fraction


def canon(parent):
    mapping = {}
    res = []
    for x in parent:
        if x not in mapping:
            mapping[x] = len(mapping)
        res.append(mapping[x])
    return tuple(res)


def is_coarser(pi, sigma):
    """Return True iff partition pi is coarser than or equal to sigma."""
    block_map = {}
    for b_s, b_p in zip(sigma, pi):
        if b_s in block_map:
            if block_map[b_s] != b_p:
                return False
        else:
            block_map[b_s] = b_p
    return True


def hex_cell(x, y):
    """Up- and down-triangle indices (i, j) surrounding hexagon H(x, y)."""
    return {(x, y), (x + 1, y), (x + 1, y + 1)}, {(x, y), (x, y + 1), (x + 1, y + 1)}


def build_pyrene_and_verify_tiling():
    """Construct the 4-hexagon pyrene cell and verify it tiles the infinite kagome lattice."""
    hexes = [(0, 0), (1, 0), (0, 1), (1, 1)]
    U_set, D_set = set(), set()
    for x, y in hexes:
        u, d = hex_cell(x, y)
        U_set |= u
        D_set |= d
    up_list = sorted(U_set)
    down_list = sorted(D_set)
    assert len(up_list) == 8 and len(down_list) == 8

    # Verify both U_set and D_set are complete residue systems modulo the translation
    # sublattice L = Z*(8, 0) + Z*(3, 1) of determinant 8.
    # Reduction mod L: y = 1*q + 0 => x_rem = (x - 3*y) mod 8.
    u_res = {(x - 3 * y) % 8 for x, y in up_list}
    d_res = {(x - 3 * y) % 8 for x, y in down_list}
    assert u_res == set(range(8)) and d_res == set(range(8))

    # Kagome vertices: each up-triangle U(i,j) = (A(i,j), B(i,j), C(i,j));
    # each down-triangle D(i,j) = (B(i,j), A(i+1,j), C(i,j-1)).
    # Every vertex in the infinite kagome lattice belongs to exactly 1 U and 1 D.
    vmap = {}
    def get_v(key):
        if key not in vmap:
            vmap[key] = len(vmap)
        return vmap[key]

    tri_count = defaultdict(int)
    kag_edges = []
    for i, j in up_list:
        vs = [("A", i, j), ("B", i, j), ("C", i, j)]
        for v in vs:
            tri_count[v] += 1
        kag_edges.extend([(vs[0], vs[1], 0), (vs[1], vs[2], 0), (vs[2], vs[0], 0)])
    for i, j in down_list:
        vs = [("B", i, j), ("A", i + 1, j), ("C", i, j - 1)]
        for v in vs:
            tri_count[v] += 1
        kag_edges.extend([(vs[0], vs[1], 0), (vs[1], vs[2], 0), (vs[2], vs[0], 0)])

    for v in sorted(tri_count):
        get_v(v)
    boundary = [vmap[v] for v in sorted(v for v, c in tri_count.items() if c == 1)]
    assert len(boundary) == 10
    assert len(kag_edges) == 48
    kag_topo = [(vmap[u], vmap[v], t) for u, v, t in kag_edges]

    # Anisotropic Martini cell on the exact same 10 boundary vertices:
    # Up-triangle U(i,j): edges (A,B)->0 (r0), (B,C)->1 (r1), (C,A)->2 (r2).
    # Down-triangle D(i,j) replaced by 3-star centered at M(i,j):
    #   (M, C(i,j-1))->3 (s0), (M, A(i+1,j))->4 (s1), (M, B(i,j))->5 (s2).
    # Note: In each 3-terminal Martini cell centered on U(i,j), the leg attached to
    #   C(i,j) is type 3 (s0, opposite edge A-B of prob r0),
    #   A(i,j) is type 4 (s1, opposite edge B-C of prob r1),
    #   B(i,j) is type 5 (s2, opposite edge C-A of prob r2).
    mvmap = dict(vmap)
    mart_edges = []
    for i, j in up_list:
        a, b, c = ("A", i, j), ("B", i, j), ("C", i, j)
        mart_edges.extend([(a, b, 0), (b, c, 1), (c, a, 2)])
    for i, j in down_list:
        b, a, c = ("B", i, j), ("A", i + 1, j), ("C", i, j - 1)
        m = ("M", i, j)
        mvmap[m] = len(mvmap)
        mart_edges.extend([(m, c, 3), (m, a, 4), (m, b, 5)])
    assert len(mart_edges) == 48
    mart_topo = [(mvmap[u], mvmap[v], t) for u, v, t in mart_edges]

    return boundary, kag_topo, mart_topo


def martini_critical_poly_exact(r0, r1, r2, s0, s1, s2):
    """Exact Fraction value of P(ABC) - P(A|B|C) for the 3-terminal anisotropic Martini cell.

    By the Scullard-Ziff (2006) / Bollobas-Riordan (2010) / Grimmett-Manolescu (2014)
    theorem for 3-terminal planar cells tiled on the triangular 3-uniform hypergraph:
      - P(ABC) - P(A|B|C) < 0  =>  strictly subcritical (theta = 0),
      - P(ABC) - P(A|B|C) > 0  =>  strictly supercritical (theta > 0).
    """
    p_tri_all = (
        r0 * r1 * r2
        + r0 * r1 * (1 - r2)
        + r0 * (1 - r1) * r2
        + (1 - r0) * r1 * r2
    )
    p_all = s0 * s1 * s2 * p_tri_all

    p_none = Fraction(0)
    for l0 in (0, 1):
        for l1 in (0, 1):
            for l2 in (0, 1):
                pl = (s0 if l0 else 1 - s0) * (s1 if l1 else 1 - s1) * (s2 if l2 else 1 - s2)
                cnt = l0 + l1 + l2
                if cnt <= 1:
                    p_none += pl
                elif cnt == 2:
                    if l1 and l2:
                        p_none += pl * (1 - r0) * (1 - r1 * r2)
                    elif l2 and l0:
                        p_none += pl * (1 - r1) * (1 - r0 * r2)
                    else:
                        p_none += pl * (1 - r2) * (1 - r0 * r1)
                else:
                    p_none += pl * (1 - r0) * (1 - r1) * (1 - r2)
    return p_all - p_none


def exact_frontier_dp(edges_topo, boundary, num_by_type, denom):
    """Exact big-integer frontier DP returning numerators of boundary-partition probabilities
    scaled by denom**len(edges_topo)."""
    rem_edges = list(edges_topo)
    deg = defaultdict(int)
    for u, v, _ in rem_edges:
        deg[u] += 1
        deg[v] += 1
    bset = set(boundary)

    ordered = []
    active = set()
    used = [False] * len(rem_edges)
    for _ in range(len(rem_edges)):
        best_i = -1
        best_score = (10**9, 10**9)
        for i, (u, v, _) in enumerate(rem_edges):
            if used[i]:
                continue
            new_v = (0 if u in active else 1) + (0 if v in active else 1)
            fin_v = (1 if (deg[u] == 1 and u not in bset) else 0) + (
                1 if (deg[v] == 1 and v not in bset) else 0
            )
            score = (new_v - fin_v, new_v)
            if score < best_score:
                best_score = score
                best_i = i
        used[best_i] = True
        u, v, t = rem_edges[best_i]
        ordered.append((u, v, t))
        active.add(u)
        active.add(v)
        deg[u] -= 1
        deg[v] -= 1
        if deg[u] == 0 and u not in bset:
            active.discard(u)
        if deg[v] == 0 and v not in bset:
            active.discard(v)

    last_seen = {}
    for idx, (u, v, _) in enumerate(ordered):
        last_seen[u] = idx
        last_seen[v] = idx

    frontier = []
    states = {(): 1}
    for step, (u, v, t) in enumerate(ordered):
        new_frontier = list(frontier)
        if u not in new_frontier:
            new_frontier.append(u)
        if v not in new_frontier:
            new_frontier.append(v)
        iu = new_frontier.index(u)
        iv = new_frontier.index(v)
        add_len = len(new_frontier) - len(frontier)

        keep_indices = []
        kept_frontier = []
        for idx_f, w in enumerate(new_frontier):
            if not (w not in bset and last_seen[w] == step):
                keep_indices.append(idx_f)
                kept_frontier.append(w)

        p_num = num_by_type[t]
        q_num = denom - p_num
        next_states = defaultdict(int)
        for st, val in states.items():
            if add_len == 0:
                ext = st
            elif add_len == 1:
                ext = st + ((max(st) + 1) if st else 0,)
            else:
                m = (max(st) + 1) if st else 0
                ext = st + (m, m + 1)
            st_closed = canon([ext[i] for i in keep_indices])
            next_states[st_closed] += val * q_num
            cu, cv = ext[iu], ext[iv]
            if cu == cv:
                next_states[st_closed] += val * p_num
            else:
                lo, hi = (cu, cv) if cu < cv else (cv, cu)
                st_open = canon([lo if ext[i] == hi else ext[i] for i in keep_indices])
                next_states[st_open] += val * p_num
        frontier = kept_frontier
        states = next_states

    b_idx = [frontier.index(b) for b in boundary]
    out = defaultdict(int)
    for st, val in states.items():
        reord = canon([st[i] for i in b_idx])
        out[reord] += val
    assert sum(out.values()) == denom ** len(edges_topo)
    return dict(out)


class ExactDinic:
    """Exact arbitrary-precision integer Dinic max-flow."""

    def __init__(self, n):
        self.n = n
        self.adj = [[] for _ in range(n)]

    def add_edge(self, u, v, cap):
        idx_u = len(self.adj[u])
        idx_v = len(self.adj[v])
        self.adj[u].append([v, cap, idx_v])
        self.adj[v].append([u, 0, idx_u])
        return idx_u

    def max_flow(self, s, t):
        flow = 0
        n = self.n
        adj = self.adj
        while True:
            level = [-1] * n
            level[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                lu = level[u] + 1
                for v, cap, _ in adj[u]:
                    if cap > 0 and level[v] < 0:
                        level[v] = lu
                        if v == t:
                            break
                        q.append(v)
            if level[t] < 0:
                break
            it = [0] * n
            path = []
            u = s
            while True:
                if u == t:
                    bn = min(adj[pu][ei][1] for pu, ei in path)
                    for pu, ei in path:
                        e = adj[pu][ei]
                        e[1] -= bn
                        adj[e[0]][e[2]][1] += bn
                    flow += bn
                    while path:
                        pu, ei = path[-1]
                        if adj[pu][ei][1] == 0:
                            u = pu
                            path.pop()
                            break
                        path.pop()
                    else:
                        u = s
                    continue
                edges_u = adj[u]
                lu = level[u] + 1
                advanced = False
                while it[u] < len(edges_u):
                    ei = it[u]
                    v, cap, _ = edges_u[ei]
                    if cap > 0 and level[v] == lu:
                        path.append((u, ei))
                        u = v
                        advanced = True
                        break
                    it[u] += 1
                if not advanced:
                    level[u] = -1
                    if not path:
                        break
                    u, _ = path.pop()
                    it[u] += 1
        return flow


def certify_stochastic_dominance(parts, arcs, dist_dom, dist_sub):
    """Certify dist_dom >=_st dist_sub in exact integer arithmetic via Strassen's theorem,
    solving max-flow and independently checking flow non-negativity, poset order, and
    exact node-by-node flow conservation."""
    n = len(parts)
    S, T = n, n + 1
    dinic = ExactDinic(n + 2)
    total_pos = 0
    total_neg = 0
    demands = [0] * n
    for i, p in enumerate(parts):
        diff = dist_dom.get(p, 0) - dist_sub.get(p, 0)
        demands[i] = diff
        if diff > 0:
            dinic.add_edge(S, i, diff)
            total_pos += diff
        elif diff < 0:
            dinic.add_edge(i, T, -diff)
            total_neg += -diff
    assert total_pos == total_neg

    arc_handles = []
    for u, v in arcs:
        ei = dinic.add_edge(u, v, total_pos)
        arc_handles.append((u, v, ei))

    mf = dinic.max_flow(S, T)
    assert mf == total_pos

    # Independent verification of the resulting coupling flow on the partition poset
    net_out = [0] * n
    for u, v, ei in arc_handles:
        used_flow = total_pos - dinic.adj[u][ei][1]
        assert used_flow >= 0
        if used_flow > 0:
            assert is_coarser(parts[u], parts[v])
            net_out[u] += used_flow
            net_out[v] -= used_flow
    for i in range(n):
        assert net_out[i] == demands[i]


def build_poset_arcs(partitions):
    parts = sorted(partitions)
    p2idx = {p: i for i, p in enumerate(parts)}
    arcs = []
    for idx_s, sig in enumerate(parts):
        nb = max(sig) + 1
        if nb <= 1:
            continue
        for b1 in range(nb):
            for b2 in range(b1 + 1, nb):
                merged = canon([b1 if c == b2 else c for c in sig])
                if merged in p2idx:
                    arcs.append((p2idx[merged], idx_s))
    return parts, arcs


def main():
    boundary, kag_topo, mart_topo = build_pyrene_and_verify_tiling()
    D = 1000000

    # --- Lower bound: p_lo = 522760 / 1000000 = 13069 / 25000 = 0.52276 ---
    p_lo_num = 522760
    r_lo = (525643, 525767, 525711)
    s_lo = (807475, 808327, 804960)
    assert martini_critical_poly_exact(*(Fraction(x, D) for x in r_lo + s_lo)) < 0

    dk_lo = exact_frontier_dp(kag_topo, boundary, {0: p_lo_num}, D)
    dm_lo = exact_frontier_dp(
        mart_topo,
        boundary,
        {0: r_lo[0], 1: r_lo[1], 2: r_lo[2], 3: s_lo[0], 4: s_lo[1], 5: s_lo[2]},
        D,
    )
    parts, arcs = build_poset_arcs(set(dk_lo.keys()) | set(dm_lo.keys()))
    certify_stochastic_dominance(parts, arcs, dm_lo, dk_lo)

    # --- Upper bound: p_hi = 526112 / 1000000 = 32882 / 62500 = 0.526112 ---
    p_hi_num = 526112
    r_hi = (527920, 528365, 525695)
    s_hi = (805996, 804691, 806431)
    assert martini_critical_poly_exact(*(Fraction(x, D) for x in r_hi + s_hi)) > 0

    dk_hi = exact_frontier_dp(kag_topo, boundary, {0: p_hi_num}, D)
    dm_hi = exact_frontier_dp(
        mart_topo,
        boundary,
        {0: r_hi[0], 1: r_hi[1], 2: r_hi[2], 3: s_hi[0], 4: s_hi[1], 5: s_hi[2]},
        D,
    )
    certify_stochastic_dominance(parts, arcs, dk_hi, dm_hi)

    a = Fraction(p_lo_num, D)
    b = Fraction(p_hi_num, D)
    assert a < b
    print(json.dumps({"interval": [f"{a.numerator}/{a.denominator}", f"{b.numerator}/{b.denominator}"]}))


if __name__ == "__main__":
    main()
