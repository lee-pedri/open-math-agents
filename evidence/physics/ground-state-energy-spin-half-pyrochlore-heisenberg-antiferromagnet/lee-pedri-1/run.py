"""Certified upper bound on the spin-1/2 pyrochlore Heisenberg antiferromagnet.

Apache-2.0. Single-sided upper-bound improvement retaining the elementary
tetrahedron lower bound -3/4 while lowering the certified variational upper
bound strictly below PR #300513 (-0.4885108254).

The exact-integer ring-tensor certification machinery (atom, gram, opnorm,
boundary, graph, edge_orbits, circuits, estimate) is adapted from
lefttosolve2/open-math-agents PR #300513 (treybeathard-jpg), which in turn
builds on PRs #296447 (rongou), #294666 (7fff-zip), #287021 (Ajaypal260),
and #220834 (mrcoven94). See README.md for full attribution.

New contribution: constructed an exact 70-dimensional SU(2)-invariant,
D6-covariant D=5 (<=2 nonzero virtual indices) ring-tensor basis and
optimized a new variational ring tensor RING with smooth two-leg Frobenius
regularization, updated gauge parameters PARAMS, reference shift REFERENCE,
and deletion ratio RATIO. Run with assertions enabled.
"""

import os

for _name in (
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ[_name] = "1"
import base64
import json
import sys
import zlib
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import isqrt, lcm

import numpy as np

if not __debug__:
    raise ValueError("checks must be enabled")
np.seterr(all="ignore")


def swap(x, i, j):
    return x ^ ((((x >> i) ^ (x >> j)) & 1) * ((1 << i) + (1 << j)))


def idx(x, p):
    return x.searchsorted(sum((x >> i & 1) << j for i, j in enumerate(p)))


def lower_tetrahedron():
    """Exact Anderson lower bound -3/4 from corner-sharing tetrahedra.

    Every spin-1/2 tetrahedron has 4 H_tet = sum_{i<j} (2 P_ij - I) >= -6 I
    because (S_0 + S_1 + S_2 + S_3)^2 >= 0 gives sum_{i<j} S_i.S_j >= -3/2.
    We check 4 H_tet + 6 I >= 0 directly on all 16 four-spin basis states.
    """
    x = np.arange(16)
    eye = np.eye(16, dtype=np.int64)
    h4 = sum(2 * eye[swap(x, i, j)] - eye for i, j in combinations(range(4), 2))
    m = h4 + 6 * eye
    assert np.array_equal(m, m.T)
    # Exact check that m = 2 * S_tot^2 is positive semidefinite:
    # S_tot^z, S_tot^+, S_tot^- satisfy 2 S_tot^2 = 2 (S^z)^2 + S^+ S^- + S^- S^+.
    sz2 = sum(2 * ((x >> i) & 1) - 1 for i in range(4))  # 2 S_tot^z
    sp = sum(eye[x ^ (1 << i)] * ((x >> i) & 1)[:, None] for i in range(4))
    assert np.array_equal(2 * m, np.diag(sz2 * sz2) + 2 * (sp @ sp.T + sp.T @ sp))
    # Each spin belongs to 2 tetrahedra (1 up, 1 down), so N/2 tetrahedra
    # partition all 3N bonds: H >= (N/2)*(-3/2) = (-3/4) N.
    return F(-3, 4)


def subsets(p):
    return [s for k in range(len(p) + 1) for s in combinations(p, k)]


def atom():
    cf = [(0,) * 6]
    for k in (1, 2):
        for I in combinations(range(6), k):
            for p in product(range(1, 5), repeat=k):
                q = [0] * 6
                for i, j in zip(I, p):
                    q[i] = j
                cf.append(tuple(q))
    y = (
        np.frombuffer(zlib.decompress(base64.b64decode(RING)), dtype="<i4")
        .reshape(len(cf), 64)
        .astype(np.int64)
    )
    assert abs(y).max() <= 2**22
    norm = int((y * y).sum())
    assert norm <= 2**45
    x = np.arange(64)
    for p in [[(i + 1) % 6 for i in range(6)], [(1 - i) % 6 for i in range(6)]]:
        r = idx(x, p)
        if p[1] == 0:
            p = [(-i) % 6 for i in range(6)]
        order = [cf.index(tuple(q[p.index(j)] for j in range(6))) for q in cf]
        assert np.array_equal(y, -y[order][:, r])
    m, a, b = PARAMS
    d = m * m + 3 * a * a + b * b
    v = [m * m - 3 * a * a - b * b, 2 * m * a, 2 * m * a, 2 * m * a, 2 * m * b]
    assert sum(i * i for i in v) == d * d and min(v) > 0
    q = lcm(*v)
    t = [d * (q // i) for i in v]
    identity = np.eye(64, dtype=int)
    z = np.diag((x & 1) + (x >> 1 & 1) - 1)
    up = sum(identity[x ^ (1 << i)] * (x >> i & 1)[:, None] for i in [0, 1])
    ring = sum(2 * identity[swap(x, i, (i + 1) % 6)] - identity for i in range(6))
    return y, np.array(cf), norm, t, q, [z, up, up.T, identity, ring]


def gram(S, y, cf, t, q, ops):
    # A leg numbered zero stays open. Other legs in S carry full edge weights.
    I, ix = np.unique(cf[:, (0,) + S], axis=0, return_inverse=True)
    _, kx = np.unique(np.delete(cf, (0,) + S, axis=1), axis=0, return_inverse=True)
    P = np.zeros((len(I), max(kx) + 1, 64))
    P[ix, kx] = y
    B = P.reshape(len(I), -1)
    raw = np.array([(P @ o).reshape(B.shape) @ B.T for o in ops], dtype=np.int64)
    ext, ex = np.unique(I[:, 1:], axis=0, return_inverse=True)
    # virtual label zero on each side is always present
    A = np.zeros((5, 5, 5, len(ext), len(ext)), np.int64)
    A[:, I[:, 0, None], I[:, 0], ex[:, None], ex] = raw
    A = A.reshape(125, -1)
    tw = np.prod(np.array(t, dtype=object)[ext], axis=1)
    w = (tw[:, None] * tw).ravel()
    G = np.zeros((125, 125), object)
    groups = np.count_nonzero(ext, axis=1)
    for i, j in product(range(3), repeat=2):
        mask = ((groups[:, None] == i) & (groups == j)).ravel()
        if not np.any(mask):
            continue
        block = A[:, mask]
        rows = np.flatnonzero(np.any(block, axis=1))
        X = block[rows].astype(object)
        G[np.ix_(rows, rows)] += (X * w[mask]) @ X.T
    return G * q ** (10 - 2 * len(S))


def sqrt_upper(x, y, scale=10**7):
    assert x >= 0 and y > 0
    return isqrt(int(x) * scale**2 // int(y)) + 1


def opnorm(R, G, den):
    """An exact 24 by 24 positive-definite check for the one-leg bound."""
    # R has a one-dimensional nullspace with nonzero coordinate 0.
    # Both R and M annihilate that vector. A principal compression
    # onto coordinates 1: therefore suffices.
    M = (R @ G @ R)[1:, 1:]
    H = R[1:, 1:]
    assert np.array_equal(H, H.T) and np.array_equal(M, M.T)

    def scaled(x, unit):
        # The entries can have several hundred digits.
        return np.array([[int(v) / unit for v in row] for row in x])

    h = max(abs(int(v)) for v in H.flat)
    L = np.linalg.cholesky(scaled(H, h))
    V = np.linalg.inv(L)
    x = np.linalg.eigvalsh(V @ scaled(M, h * den) @ V.T)[-1]
    r = int(np.sqrt(max(x, 0.0)) * W) + 1
    for _ in range(16):
        C = r * r * den * H - W**2 * M
        a = max(abs(int(v)) for v in C.flat)
        if a:
            B = scaled(C, a)
            lamb = np.linalg.eigvalsh(B)[0]
            if lamb > 1.0e-13:
                S = 1 << 49
                Y = np.linalg.cholesky(B - 0.5 * lamb * np.eye(len(B)))
                assert np.isfinite(Y).all() and np.max(abs(Y)) < 2
                D = np.rint(S * Y).astype(np.int64).astype(object)
                E = S * S * C - a * (D @ D.T)
                if np.all(2 * np.diag(E) > np.abs(E).sum(1)):
                    return r
        r += 1
    raise ArithmeticError("one-leg bound failed")


REFERENCE = -488646


def couplings(tw):
    # 24 times the two-ring observable, centered at twice the proposed reference.
    ref = REFERENCE
    K = np.zeros((5, 5), object)
    K[0, 0] = 24
    K[1, 2] = K[2, 1] = 12
    K[4, 3] = K[3, 4] = 1
    K *= 10**6
    K[3, 3] = -48 * ref
    J = np.eye(5, dtype=object)[[0, 3, 2, 1, 4]] * np.array([1, 1, -1, 1, 1], object)
    full = np.kron(J, J) * tw
    return np.kron(K, full), full


def tensors():
    y, cf, norm, t, q, ops = atom()
    U = subsets(range(1, 6))
    den = norm**2 * q**10
    gs = {}
    for S in U:
        rev = tuple(sorted(6 - i for i in S))
        if rev < S:
            gs[S] = gs[rev]
            continue
        gs[S] = gram(S, y, cf, t, q, ops) - sum(gs[j] for j in subsets(S)[:-1])
    diag = np.eye(5, dtype=object).ravel()
    tw = np.outer(np.array(t, object), t).ravel()
    residual = np.diag(tw) - q * q * np.outer(diag, diag)
    f = {}
    w = {}
    for S, A in gs.items():
        M = residual @ A[75:100, 75:100]
        size = sqrt_upper(np.trace(M), den * q * q)
        w[S] = (
            min(size, opnorm(residual, A[75:100, 75:100], den * q * q)) if S else size
        )
        for i in range(6):
            P = tuple(sorted((j + i) % 6 for j in (0,) + S))
            assert f.setdefault(P, size) == size
    C, _ = couplings(tw)

    # Gram contraction for the marked edge, with the two external subsets fixed.
    def contracted(C):
        out = {}
        for S, A in gs.items():
            B = np.zeros_like(A)
            i, j = np.nonzero(C)
            for u, v in zip(i, j):
                B[u] += C[u, v] * A[v]
            R = np.zeros_like(A)
            for u, v in zip(i, j):
                R[:, u] += C[u, v] * B[:, v]
            ix = np.flatnonzero(R)
            for T, G in gs.items():
                if T >= S:
                    value = R.ravel()[ix] @ G.ravel()[ix]
                    out[S, T] = out[T, S] = value
        return out

    val = contracted(C)
    cost = {
        st: sqrt_upper(x, (24 * 10**6 * q * q * den) ** 2, 10**8)
        for st, x in val.items()
    }
    return w, f, cost, REFERENCE


# Integer scales for local norms, boundary tensors, and deletion ratios
W = 10**7
BND = 10**11
RBASE = 10**6
RATIO = 1000690
DEEP = 4
LIMIT = 3
EXTRA = True


def up(x, y):
    return (x + y - 1) // y


def boundary(w, f):
    N = 18

    def cap(s):
        return min(5 * s // 2, s * s // 4)

    def arity(i, S):
        return w[tuple(sorted((j - i) % 6 for j in S))]

    def canonical(S):
        return min(
            tuple(sorted((g * (i - a)) % 6 for i in S)) for g in (1, -1) for a in S
        )

    def weights(I, S):
        if len(I) == 1:
            return arity(I[0], S)
        if len(S) == 1:
            return arity(S[0], I)
        return f[tuple(sorted(I + S))]

    patterns = {}
    for I in subsets(range(6))[1:]:
        if I != canonical(I):
            continue
        k = len(I)
        p = tuple(i for i in range(6) if i not in I)
        sizes = [(S, weights(I, S)) for S in subsets(p)]
        assert RATIO * sum(
            v * 56 ** len(S) * 100 ** (6 - len(S)) for S, v in sizes
        ) <= RBASE * W * 56**k * 100 ** (6 - k)
        for labels in product(range(3), repeat=len(p)):
            u, v = labels.count(1), labels.count(2)
            z = np.zeros((1 + u, 1 + v, 7 - k - u - v), int)
            for S, a in sizes:
                l = [labels[p.index(i)] for i in S]
                z[l.count(1), l.count(2), l.count(0)] += a
            patterns.setdefault((k, u, v), set()).add(tuple(z.ravel()))
    for key, rows in patterns.items():
        k, u, v = key
        a = np.array(sorted(rows))
        keep = ~np.any(
            (a[:, None] >= a[None, :]).all(-1) & ~np.eye(len(a), dtype=bool), axis=0
        )
        patterns[key] = (
            list(product(range(u + 1), range(v + 1), range(7 - k - u - v))),
            a[keep],
        )
    states = [
        (s, d, e)
        for d in range(N + 1)
        if d != 1
        for s in range(N + 1 - d)
        for e in range(cap(s) + 1)
    ]
    ids = {t: i for i, t in enumerate(states)}
    # Table entries are for at most e adjacencies.
    rules = {}
    for i, (s, d, e) in enumerate(states):
        for k in ([1] if s else []) + list(range(2, min(6, d) + 1)):
            D = d - (k if k > 1 else 0)
            t = s - int(k == 1)
            if D == 1:
                continue
            for u in range(1 + min(t, 6 - k, 2 * e // s if k == 1 else t)):
                for v in range(1 + min(6 - k - u, D // 2)):
                    keys, a = patterns[k, u, v]
                    dest = []
                    for j, h, l in keys:
                        E = min(cap(t - j), e - (u if k == 1 else 0)) + min(2, l) * (
                            t - u
                        )
                        x = t - j + l
                        y = D + 2 * j + h
                        dest.append(
                            ids.get((x, y, min(E, cap(x))), len(states) + x + y)
                        )
                    rules.setdefault(len(keys), []).append(
                        (2 * i + int(k != 1), dest, a)
                    )
    mats = []
    for group in rules.values():
        mat = np.vstack([a for i, d, a in group])
        assert mat.max() <= W and mat.sum(1).max() <= 2 * W
        mats.append(
            (
                np.array([i for i, d, a in group for _ in a]),
                np.array([d for i, d, a in group for _ in a]),
                mat,
            )
        )
    tab = np.array(
        [up(BND * 56 ** (s + d), 100 ** (s + d)) for s, d, e in states]
        + [up(BND * 56**i, 100**i) for i in range(N + 6)]
    )
    for _ in range(52):
        r = np.zeros(2 * len(states), np.int64)
        for i, d, a in mats:
            np.maximum.at(r, i, (a * tab[d]).sum(1))
        r = up(up(r, W) * RATIO, RBASE)
        r[r == 0] = BND
        tab[: len(states)] = np.minimum(tab[: len(states)], r.reshape(-1, 2).min(1))
    return dict(zip(states, map(int, tab)))


# The ring graph as a periodic voltage graph in four diamond coordinates.
def graph():
    labels = [(0, 0), (1, 1), (3, 9), (2, 5), (2, 11), (1, 4), (3, 6), (0, 6)]

    def tag(x):
        return 6 * (x[3] % 2) + (x[1] + 3 * x[2] + x[3]) % 6

    def cycle(k):
        c = []
        a = [0] * 4
        dirs = list(combinations(range(4), 3))[k] * 2
        for i, d in enumerate(dirs):
            c.append(tuple(a))
            a[d] += (-1) ** i
        assert not any(a)
        return c, dirs

    sites = []
    inc = {}
    for i, (k, l) in enumerate(labels):
        c, dirs = cycle(k)
        for j, p in enumerate(c):
            s = ((l // 6 + tag(p) // 6) % 2) * 6 + (l + tag(p)) % 6
            inc.setdefault((s, j % 2), []).append((i, j, p))
            if j % 2 == 0:
                sites.extend([(s, dirs[j]), (s, dirs[j - 1])])
    assert len(set(sites)) == len(sites) == 48 and len(inc) == 24
    adj = [[None] * 6 for _ in labels]
    for pair in inc.values():
        assert len(pair) == 2
        for (i, j, p), (k, l, q) in permutations(pair):
            adj[i][j] = k, l, tuple(a - b for a, b in zip(p, q))

    @lru_cache(None)
    def neighbors(v):
        i, x = v
        return {
            (k, tuple(a + b for a, b in zip(x, y))): (j, l)
            for j, (k, l, y) in enumerate(adj[i])
        }

    roots = [(i, (0,) * 4) for i in range(8)]
    for a in roots:
        n = neighbors(a)
        assert len(n) == 6 and a not in n
        for b in n:
            assert not (n.keys() & neighbors(b).keys())
            for c in neighbors(b):
                if a != c:
                    assert len(n.keys() & neighbors(c).keys()) <= 2
    return roots, neighbors, adj


SYMMETRIES = [
    [
        [0, 1, 2, 3],
        -1,
        [
            [7, 3, 1, [0, 0, 0, 0]],
            [1, 3, 1, [0, 0, 1, -1]],
            [6, 3, 1, [1, -2, 2, -1]],
            [3, 3, 1, [0, -1, 2, -1]],
            [4, 3, 1, [0, -1, 2, -1]],
            [5, 3, 1, [0, 0, 1, -1]],
            [2, 3, 1, [1, -2, 2, -1]],
            [0, 3, 1, [0, 0, 0, 0]],
        ],
    ],
    [
        [3, 2, 1, 0],
        1,
        [
            [2, 0, -1, [0, 0, 0, 0]],
            [3, 0, -1, [0, 0, 0, 0]],
            [0, 0, -1, [0, 0, 0, 0]],
            [1, 0, -1, [0, 0, 0, 0]],
            [5, 0, -1, [0, 0, 0, 0]],
            [4, 0, -1, [0, 0, 0, 0]],
            [7, 0, -1, [0, 0, 0, 0]],
            [6, 0, -1, [0, 0, 0, 0]],
        ],
    ],
    [
        [3, 2, 1, 0],
        -1,
        [
            [6, 3, -1, [0, 0, 0, 0]],
            [3, 3, -1, [-1, 1, 0, 0]],
            [7, 3, -1, [-1, 2, -2, 1]],
            [1, 3, -1, [-1, 2, -1, 0]],
            [5, 3, -1, [-1, 2, -1, 0]],
            [4, 3, -1, [-1, 1, 0, 0]],
            [0, 3, -1, [-1, 2, -2, 1]],
            [2, 3, -1, [0, 0, 0, 0]],
        ],
    ],
]


def edge_orbits(adj, w, cost):
    """Check explicit affine isomorphisms before reusing any edge estimate."""

    def rev(S):
        return tuple(sorted(6 - x for x in S))

    assert all(w[S] == w[rev(S)] for S in w)
    assert all(cost[S, T] == cost[rev(S), T] == cost[T, S] for S, T in cost)
    keys = set(product(range(8), range(6)))
    link = {k: {k} for k in keys}
    for i, j in keys:
        link[i, j].add(adj[i][j][:2])
    for perm, sign, spec in SYMMETRIES:
        assert sorted(perm) == list(range(4)) and sign in (-1, 1)
        assert sorted(z[0] for z in spec) == list(range(8))
        for i, j in keys:
            r, h, d, delta = spec[i]
            assert d in (-1, 1)
            R = (h + d * j) % 6
            k, l, v = adj[i][j]
            z, g, f, t = spec[k]
            y = tuple(sign * v[perm[a]] + t[a] - delta[a] for a in range(4))
            assert adj[r][R] == (z, (g + f * l) % 6, y)
            link[i, j].add((r, R))
    seen = set()
    for edge in sorted(keys):
        if edge in seen:
            continue
        group = {edge}
        while True:
            grown = group.union(*(link[u] for u in group))
            if group == grown:
                break
            group = grown
        assert not seen.intersection(group)
        seen.update(group)
        yield len(group), edge
    assert seen == keys


def circuits():
    """Return the signed scalar for an isolated loop through a marked edge."""
    y, cf, N, t, q, ops = atom()
    u = np.eye(5, dtype=object).ravel()
    tw = np.outer(np.array(t, object), t).ravel()
    C, full = couplings(tw)
    link = full - q * q * np.outer(u, u)

    @lru_cache(None)
    def block(legs):
        # Incoming doubled leg is port 0. Keep up to two more ports.
        k = len(legs)
        assert 0 <= k <= 2 and len(set((0,) + legs)) == k + 1
        _, b = np.unique(
            np.delete(cf, (0,) + legs, axis=1), axis=0, return_inverse=True
        )
        n = 5 ** (1 + k)
        rows = np.zeros((n, max(b) + 1, 64))
        i = cf[:, 0]
        for p in legs:
            i = 5 * i + cf[:, p]
        rows[i, b] = y
        M = rows.reshape(n, -1)
        z = np.array([(rows @ o).reshape(M.shape) @ M.T for o in ops], dtype=np.int64)
        axes = [0] + [j for h in range(1, k + 2) for j in (h, h + k + 1)]
        return (
            z.reshape((5,) * (3 + 2 * k))
            .transpose(axes)
            .reshape(125, -1)
            .astype(object)
        )

    @lru_cache(None)
    def mark(p, l, same):
        if same:
            return ((block(())[:, 0] @ C) @ block((p, l))).reshape(25, 25)
        return block((p,)).T @ C @ block((l,))

    @lru_cache(None)
    def chain(dirs):
        if not dirs:
            return link
        return chain(dirs[:-1]) @ block((dirs[-1],))[75:100, :] @ link

    @lru_cache(None)
    def signed(p, l, same, dirs):
        n = len(dirs) + 2
        num = int(np.sum(mark(p, l, same) * chain(dirs)))
        return F(num, 24 * 10**6 * q ** (2 * n) * N**n)

    zz = block(())[:, 0]
    empty = F(int(zz @ C @ zz), 24 * 10**6 * q * q * N * N)
    return signed, empty


def estimate(w, f, cost):
    tab = boundary(w, f)
    roots, nei, adj = graph()

    def grow(vals):
        return up(sum(w[S] * x for S, x in vals) * RATIO, RBASE * W)

    # Two isolated incoming legs with up to m common available neighbors.
    pair = [tab[2, 0, 0]] * 3
    for _ in range(20):
        pair = [
            min(
                pair[m],
                max(
                    grow(
                        (
                            S,
                            (
                                tab[1, 0, 0]
                                if not S
                                else (tab[2, 0, 1] if S[0] in C else pair[2])
                                if len(S) == 1
                                else tab[1 + len(S), 0, len(set(S) & set(C))]
                            ),
                        )
                        for S in w
                    )
                    for C in combinations(range(1, 6), m)
                ),
            )
            for m in range(3)
        ]
    single = tab[1, 0, 0]
    for _ in range(20):
        single = min(
            single,
            grow(
                (
                    S,
                    (
                        pair[1]
                        if len(S) == 2
                        else single
                        if len(S) == 1
                        else tab[len(S), 0, 0]
                    ),
                )
                for S in w
            ),
        )

    # For an actual set of singly decorated vertices, record exactly how
    # each direction from a candidate removal changes the adjacency count.
    @lru_cache(None)
    def signature(size, remaining_edges, marks):
        total = 0
        for S, weight in w.items():
            e = remaining_edges
            j = 0
            for r in S:
                t = marks[r - 1]
                if t < 0:
                    break
                if t >= 10:
                    e -= t - 10
                    j += 1
                else:
                    e += t
            else:
                s = size - 1 + len(S) - 2 * j
                if j:
                    value = tab[s, 2 * j, e]
                elif not s:
                    value = BND
                elif s == 1:
                    value = single
                elif s == 2 and not e:
                    value = pair[2]
                else:
                    value = tab[s, 0, e]
                total += weight * value
        return up(total * RATIO, RBASE * W)

    # Intern each vertex of the local patch and use bit sets for holes
    # and adjacency. A port is 6*index plus its cyclic label at the vertex.
    vertices = []

    @lru_cache(None)
    def number(x):
        vertices.append(x)
        return len(vertices) - 1

    @lru_cache(None)
    def mask(x):
        return sum(1 << number(y) for y in nei(vertices[x]))

    @lru_cache(None)
    def ports(p):
        x, i = divmod(p, 6)
        data = [None] * 6
        for y, (r, j) in nei(vertices[x]).items():
            t = number(y)
            data[(r - i) % 6] = (6 * t + j, 1 << t, mask(t))
        return data

    @lru_cache(65000)
    def evaluate(items, holes, depth):
        size = len(items)
        if not size:
            return BND
        active = sum(1 << (p // 6) for p in items)
        assert active.bit_count() == size and not active & holes
        adjacencies = [mask(p // 6) for p in items]
        deg = [(a & active).bit_count() for a in adjacencies]
        e = sum(deg) // 2
        if size == 1:
            ans = single
        elif size == 2 and not e:
            a, b = adjacencies
            ans = pair[(a & b & ~holes).bit_count()]
        else:
            ans = tab[size, 0, e]
        if not depth or size > 12:
            return ans
        for k, p in enumerate(items):
            P = ports(p)
            assert P[0][1] & holes
            remain = e - deg[k]
            marks = tuple(
                -1
                if bit & holes
                else 9 + (nb & active).bit_count()
                if bit & active
                else (nb & active).bit_count() - 1
                for y, bit, nb in P[1:]
            )
            ans = min(ans, signature(size, remain, marks))
            if depth == 1 or size > DEEP or (depth > 2 and size > LIMIT):
                continue
            removed = holes | (1 << (p // 6))
            others = items[:k] + items[k + 1 :]
            total = 0
            for S, a in w.items():
                n = 0
                e1 = remain
                fresh = []
                for r in S:
                    t = marks[r - 1]
                    if t < 0:
                        break
                    if t >= 10:
                        e1 -= t - 10
                        n += 2
                    else:
                        e1 += t
                        fresh.append(P[r][0])
                else:
                    if n:
                        bound = tab[size - 1 + len(S) - n, n, e1]
                    else:
                        u = tuple(sorted(others + tuple(fresh)))
                        bound = evaluate(
                            u, removed, min(depth - 1, 3 if len(u) <= 2 else 2)
                        )
                    total += a * bound
            ans = min(ans, up(total * RATIO, RBASE * W))
        return ans

    def frame(x, i):
        return {(r - i) % 6: 6 * number(y) + h for y, (r, h) in nei(x).items()}

    signed, empty = circuits()
    rho = F(RATIO, RBASE)
    floor = rho / (2 * rho - 1)

    def finish(b, e, holes):
        # b has two incoming ports 0,e. The all-inactive exit was separated.
        assert 1 <= e <= 5
        P = ports(b)
        removed = holes | (1 << (b // 6))
        assert P[0][1] & holes and P[e][1] & holes
        available = [i for i in range(6) if not P[i][1] & holes]
        total = 0
        for V in subsets(available)[1:]:
            if len(V) == 1:
                i = V[0]
                weight = w[tuple(sorted(((-i) % 6, (e - i) % 6)))]
            else:
                weight = f[tuple(sorted((0, e) + V))]
            items = tuple(sorted(P[i][0] for i in V))
            total += weight * evaluate(items, removed, 2 if len(V) <= 3 else 1)
        return up(total * RATIO, RBASE * W)

    @lru_cache(60000)
    def reachable(a, b, holes, steps):
        # Upper bound on reachability by paths with at most steps edges.
        if mask(a) & (1 << b):
            return True
        if steps == 1:
            return False
        if steps == 2:
            return bool(mask(a) & mask(b) & ~holes)
        return any(
            reachable(y // 6, b, holes | (1 << a), steps - 1)
            for y, bit, _ in ports(6 * a)
            if not bit & holes
        )

    def isolate(a, b, holes, steps):
        # At each step the only paths we keep following use one new edge.
        # Return a residual norm and the complete list of separated paths.
        assert steps >= 1
        P = ports(a)
        removed = holes | (1 << (a // 6))
        assert P[0][1] & holes and not removed & (1 << (b // 6))
        paths = []
        total = 0
        for U, weight in w.items():
            if any(P[i][1] & holes for i in U):
                continue
            fresh = tuple(P[i][0] for i in U)
            hits = [y for y in fresh if y // 6 == b // 6]
            if hits:
                if len(U) == 1:
                    j = (hits[0] - b) % 6
                    paths.append((U[0], (-j) % 6))
                    bound = finish(b, j, removed)
                else:
                    bound = tab[len(U) - 1, 2, 0]
            elif (
                len(U) == 1
                and steps > 1
                and reachable(fresh[0] // 6, b // 6, removed, steps - 1)
            ):
                bound, rest = isolate(fresh[0], b, removed, steps - 1)
                paths.extend((U[0],) + path for path in rest)
            else:
                items = tuple(sorted((b,) + fresh))
                bound = evaluate(items, removed, 2 if len(items) <= 4 else 1)
            total += weight * bound
        return up(total * RATIO, RBASE * W), paths

    def separate(a, b, p, l, same, holes, v, old):
        steps = 4
        if not reachable(a // 6, b // 6, holes, steps):
            return old
        left, paths = isolate(a, b, holes, steps)
        right, reverse = isolate(b, a, holes, steps)
        assert sorted(paths) == sorted(
            tuple((-j) % 6 for j in reversed(path)) for path in reverse
        )
        z = F(0)
        for dirs in paths:
            x = signed(p, l, same, dirs)
            z += x * (rho if x >= 0 else floor) ** (2 + len(dirs))
        signed_cost = z * (10**8 * BND) / rho**2
        # Cancel the outer rho^2 factor only for the separated signed terms.
        return min(old, v * min(left, right) + signed_cost)

    def closure(a, b):
        i, j = nei(a)[b]
        A, B = frame(a, i), frame(b, j)
        holes = (1 << number(a)) | (1 << number(b))
        total = 0
        for (S, T), v in cost.items():
            legs = [(A[k], k) for k in S] + [(B[k], k) for k in T]
            n = len(legs)
            items = tuple(sorted(x for x, k in legs))
            term = v * evaluate(
                items, holes, 4 if n <= 1 and EXTRA else (3 if n <= LIMIT else 2)
            )
            if not n:
                term = (
                    empty * (rho if empty >= 0 else floor) ** 2 * (10**8 * BND) / rho**2
                )
            if n == 2:
                (x, p), (y, l) = legs
                term = separate(x, y, p, l, not S or not T, holes, v, term)
            total += term
        return total

    def deletion(a):
        A = frame(a, 0)
        holes = 1 << number(a)
        return sum(
            v * evaluate(tuple(sorted(A[i] for i in S)), holes, 2 if len(S) <= 4 else 1)
            for S, v in f.items()
        )

    cond = max(map(deletion, roots))
    print(
        "deletion test slack",
        (RATIO - RBASE) * W * BND - cond * RATIO,
        file=sys.stderr,
        flush=True,
    )
    assert cond * RATIO <= (RATIO - RBASE) * W * BND
    vals = []
    for mult, (i, j) in edge_orbits(adj, w, cost):
        a = roots[i]
        (b,) = [b for b, (p, q) in nei(a).items() if p == j]
        vals.append(mult * closure(a, b))
        print("marked edge", i, j, "multiplicity", mult, file=sys.stderr, flush=True)

    return F(sum(vals) * RATIO**2, 48 * 10**8 * BND * RBASE**2 * 2)



def verify():
    lo = lower_tetrahedron()
    w, f, cost, ref = tensors()
    high = F(ref, 10**6) + estimate(w, f, cost)
    grid = 10**10
    hi = F(-((-high * grid) // 1), grid)
    assert lo <= high <= hi
    print(json.dumps({"interval": [str(lo), str(hi)]}))


# Signed little-endian 32-bit ring tensor (265 rows x 64 spin configurations),
# zlib-compressed and base64-encoded.
RING = (
    "eNrlXX+sX2V5/95ye9uJ7E5XV5XQMhQGna0pVTRqQCbWpgRKMwMza0gdLAbKyIyNmUC0EsHF1Lgw"
    "C3GhwZm6CdlSSiepFIJdJkGy0thKFRBHi0qN4nYRXVvafnc+/Z5P7+c893l/3e/33Ntkzz/fH+ec"
    "97znvM/7vM/7Pp/n83Y6Yfnr777a1d/bfnLa8c9lp7/c/bsLhiecj/97386U773/ea0tU4Vl6vnj"
    "932+q3Ww9dS6eWWWyGtv6HY/tb57opzv7hjqrPrHoePfF+w+NqH+m64+1n3Xhb3/r3jnjOL7ff4T"
    "nc4rf+8fu/+Jo93YtXsXDnXakhUPNX8/9Q/xuvzxX/rP/vqfd7u/+oPe9y0f7AbL4DGci2tK7hGq"
    "o32GQUrq3YfaDm2NNi8V6hZ0DTpnj1M3oavQWQp0GTpder9/Xdz8/Z4/6ZXxifM6nX/+i4nnP/ZI"
    "7/Mjx7rdd7x+/H6f/6eqP33EL1PlT5/sXaPnQ/7zpep+Q806qHxkY7f7xb29/1kHW2aOsM9774r9"
    "02s3tAv7v22XnP6JdqN90XbL6f9tiu077JPon7F+bPtpym6k+nGqz6MutC/WbrTZ/1Ni245ti7b2"
    "xpGUfaFuQde8cYa66Y0l1Gkd10r7P/sk+qfXr9jn0f+1H+I7+yf6auh+tCmwL9rP8Z39H7bAq6fW"
    "bbL9n+8b71n7Od53aHy2Y761Hbnvm7pi+z/tQsx2TLVeoz96/V/7LPujtR2x/shjtg9rWZ4tQV1S"
    "NqINSb1723Zs21ybbnVHdSvmZ0JXOR7RLtB2lPiLtq/qGOv1Kx3/tR/CLpSO/9rPcW1s/EeZ6pt4"
    "NqXUz9K2xbtkW3r9Ge+WbTsZPwttEvMVU3OHtsT2cdunPT8/ZC/Yb3P6P86NzSVidbB1TPkp/Ujq"
    "3cfmdJOZt1G3oGue/0/dhK5q/4cuT2ZeGhr/0Z+9fsU+j/6v/RB2gf0zp//r+bQ77P86L1A7RXvR"
    "z/jPPu+9K/ZPr93QLuz/tl1y+ifajfZF2y2n/7cptu+wT6J/pvxq7acpu5Hqx6k+j7rQvli70Wb/"
    "T4ltO7Yt2jrHL7S6Q92CrnnjDHXTG0uo0yX+Ymj+Hxr/2eft+K/jeY7/r/6CHf/pg4TG/37m/3zf"
    "eM/az/G+Yz5bzC/Lfd/UFdv/U/5/yXxuUIL+6PX/mJ/Ofpmz/mf7cGxewf6fshFtSOrd27Zj2+ba"
    "dKs7sXmmHat0Hgldpu0o8RdtX9Ux1utXOv5rP9T5fO74r/1c5//e+K/zf113zPX/b/7vbvfHr/Su"
    "w3c99pnfj1+7aGZ/OpQqfypldrf37JtP7XRunzP+/zXndDo3HuwdO+e3E9v9cz/udk+vVXOdmX+9"
    "/7l0v3x0Vqfzjbp9b/1B8/x3vRy//rLXtfc+vjKr+fumA726/Pu+bnfW0Yn1OvWNvc/XHOp29+wZ"
    "P3773E7nwnm974cibvjFh3rXzD2t6kuvGf//Ny92u78d6X1f+Dbn/VXHfl6/p0/9plmvjx3Mt4uH"
    "689zK52+XvT6vqo/D8/ufd/464nlra3u+Xz9braZ8Ny8303fd0d1r211+W9+pVn+Xf8br//emYNr"
    "b+o89J99gTpJ/Xx01sTroPPUf/SFUv1En2L/Ql8r0f+c/jVZWbm/Wfaa+hmfrN7F48753z/WO392"
    "pcf8DtlQ9ZXz69/v7obryzJR/hrpJ2+rfh8cGf9uBWWy/A2mX24+oz378O2z4se/a/rCxqd7dbuj"
    "0qFnfidd/tZfNZ/llj/sff60esZ1jh98ca1Df1a9i0+fO/7/QbRl3a9u+kXBerjpe3cd7v0erdri"
    "A047zp/b+zyjOm+PtN8NVX221t/n/CZ8fx7bWl/D/1HWGfW9eQ8V1GV0pFnH0DP0Y/9pk2GfaatV"
    "aPNh/zkW0CbTPj86Er4fxxSMLxxraPNp/zEW2OswpnB8ud28nxL7XypWP1P6T52Efl6cUS/bv6jz"
    "0H/2BRX2KfQv9jXqPPX/4MnjbnU++8v+2mb34fj1tvzbfq/3edap49/7kdTYa8duju0Y63dkjNvW"
    "d6BvAV9jrWNH6JvAV7lP7Ad8mXNnNn0cT+jz4NzDpt70T7x6o170f2y9cvwT1Jv+ldY7x//J8a8m"
    "3b7m3rTJWwN2nDYftlrtNGwy7fMHIuM/j+FcteMoi/Z/zwx/3Nhq6jgI+1+qnyn9Z9uirT0/OtW/"
    "qFvQtW2n+X40+5f60Yc74/p/fYG/fKnxpTbVvtfa6vNupx3XMkZfHVsrftqq6rnX189+beR+LBPX"
    "bpLrce075Lu97lr5f5U5/s2MsMdVlc99VT3W3Gv86XufjrfTry/tT4dO+7fpW5+28mT97nZUn5fI"
    "+7+5eocb6t/nnz/xurVbut333N+79i3m2ANH08+3vPKVvlT76ReY9rsk0X5veGd77+Mxc+/F9bOs"
    "+VG3+8UfTnyu3fX5Rxd0Op+5UNZ4qu8r6vd24Fvh9/Ei5zCV3bj2J+Pn4fuDdd9/63K/nlo3PebV"
    "MyTb68+lY93u6WI/xjDHerX3++ujE697bzVvvqX2d8eMXbvxpfT991S+4CdrWznb+K//MRK/9hdj"
    "g+s/T+6s32HVDg+LHt5WvduLqP/O/PPh6vgT9f8fN3PmB19M1+/yqv2eq23fYyuax9Zfnnj+J9qz"
    "H6OmLz4u8+0x5z0c+qve55XV2PRL8e/xfWPdjme9NXy/Hz9br4FU86c5MvfC9/vq+dOsOyY+L+qp"
    "ddNjY+3Bo5O2B3ZRf6uNzLWLKmojPbuo9vtmOQ5bHrPfQb18ffP3krrMzVX52732+6/e/b823Ol8"
    "VdrhvOr8JfXvr7wmMt+uj+Hc80T3UNbXhpv3sHZrc33+khnxZyiRT/xR8/eGenDbVd3jPU77/eib"
    "vf+WV89x9+ni11Tf19T+/Zsi+vjGpb3PLZUd+uyO8fLx/ZSner8XOfdFPbVuDZ072p59SNmeh829"
    "1Ubm2kUVtZGeXVT7fZvcG7Y8Zr+nS9r2Ha8ya8nq46b82qz2T4y9duzm2I6xfk/G+o/1HehbwNd4"
    "75yJ59M3ga8yJv/Dl1la13V75H5//j+9cx6vbM1PT5XxpdK7h+q53gedec/7qvHqYD3//8Ls5rGF"
    "s9Lv8Y7KRo2+tvf9c6ZffCexXvuGFuf/9llX1n1nZ9W3HnD8urPO7H1eXb3/H0g/W41ruB4ZWf/l"
    "sZ31NRSUdXXtf/IejTlGVZeddX9fORR/hoGO/4l3b9uObYu2viNjXLK6Q92Crr3PWX/ms0JXR+W5"
    "ocuPDzd1PEdWmbWCL9Xv+OOVXd7krD1eXdfpy9W9H5B2wPeP1s+y/Ej4/g+e0vu8p7INl8v4j+83"
    "1N+/NuLXU+vWWLM4nH7ei6t382itX++d3zzG/2PX9iPfef7kmf+f8FsrPV0p/fvZ6p3OOKW5RqNy"
    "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"
    "SEw="
)
PARAMS = (10000000, 376408, 165438)

if __name__ == "__main__":
    verify()
