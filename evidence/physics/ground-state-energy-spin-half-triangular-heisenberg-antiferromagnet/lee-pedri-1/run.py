#!/usr/bin/env python3
"""Certified rational enclosure for the ground-state energy per site e_0 of the
spin-1/2 nearest-neighbour Heisenberg antiferromagnet on the triangular lattice.

Outputs:
    {"interval": ["-5961/10000", "-7/16"]}

Method (zero floating-point trust in certification):
1. Lower bound a = -5961/10000 = -0.5961:
   Anderson-type / cluster-RDM dual bound on the 12-site 4x3 rhombus cluster
   C = {(u, v) : 0 <= u <= 3, 0 <= v <= 2}.
   We construct an exact rational cluster Hamiltonian
       H_cluster(lam) = H_0 + sum_{k=1}^{101} lam_k * (O_k - O_k^{ref}),
   where:
     - H_0 averages all NN bonds inside C with total weight 1 in each of the
       three bond directions (1,0), (0,1), (-1,1), so Tr(rho_0 H_0) = E_0(L)/L^2
       for any (T_L x D_6)-averaged ground state rho_0 on the periodic LxL torus
       (L >= 5).
     - Each difference (O_k - O_k^{ref}) is an inversion-symmetrized 2-body
       (S_i . S_j) or disjoint NN-NN 4-body ((S_i . S_j)(S_k . S_l)) difference
       between two cluster operators related by an explicitly verified lattice
       isometry g in T_L x D_6, so Tr(rho_0 (O_k - O_k^{ref})) = 0 identically.
     - Because H_cluster(lam) is SU(2)-invariant on an even number of spin-1/2
       sites (N = 12), every SU(2) irrep has integer spin S and contains an
       S^z = 0 state; hence lambda_min(H_cluster(lam)) on C^{2^12} equals its
       minimum on the 924-dimensional S^z = 0 sector.
     - Using exact integer orthogonal basis matrices V_s (entries in {-1, 0, 1})
       for the four simultaneous eigenspaces of spin-flip P_z and spatial
       inversion I (dims 252, 210, 220, 242; sum = 924), we verify in exact
       integer arithmetic that M = C_mat * (H_cluster(lam) - a * I) is exactly
       block-diagonal and that each block A_s = V_s^T M V_s satisfies
           S^2 * A_s = L_int @ L_int^T + E,
       where E is computed in exact arbitrary-precision Python integers and is
       verified strictly diagonally dominant (E_ii > sum_{j != i} |E_ij|).
       By the Gershgorin Circle Theorem, E > 0, hence A_s > 0 for all 4 blocks,
       proving H_cluster(lam) > a * I and e_0 >= -5961/10000.

2. Upper bound b = -7/16 = -0.4375:
   Explicit 4-site 2x2 rhombus singlet product state tiled across the periodic
   LxL torus (for all even L >= 2). Verified in exact integer arithmetic:
   S_tot^2 |v> = 0 (so <S_i> = 0 and all inter-tile bonds have zero energy)
   and <v| H_rhom4 |v> / (4 <v|v>) = -7/16.
"""

import json
import math
from fractions import Fraction
import numpy as np

# Exact rational lower bound and multiplier denominator
A_NUM = -5961
A_DEN = 10000
Q_LAM = 10000

# 101 exact integer numerators lam_k = LAM_INT[k] / Q_LAM
# (28 two-body + 73 disjoint NN-NN four-body zero-sum operators on rhom12)
LAM_INT = [
    -3461, -1833, -2248, 1898, -1127, 2526, 2484, 1239, -1354, 2090,
    1779, -309, -391, 337, 225, 64, -165, 106, -177, -124,
    -301, -261, -483, 703, 560, 432, 1005, -1379, 335, 359,
    181, 55, 136, -143, 46, -1024, -332, 944, 330, -351,
    120, -544, 199, 77, 243, -769, 626, -1622, 120, 172,
    -381, 489, 349, 571, 557, -177, 143, 422, -164, -388,
    -563, -31, 567, 161, 126, -122, -29, -249, 299, 22,
    -428, -260, -1496, 475, 293, 398, -307, -687, -261, 998,
    722, 25, 259, -666, -472, -362, -333, -449, 1057, 120,
    475, -112, -887, 116, -16, 401, 284, 346, -323, 4,
    -10,
]

NN_POS = [(1, 0), (0, 1), (-1, 1)]


def make_d6():
    """Return the 12 point-group operations of D_6 on triangular lattice coords (u, v)."""
    fns = []
    def rot60(u, v):
        return (-v, u + v)
    def ref(u, v):
        return (u + v, -v)
    for r in range(6):
        for f in range(2):
            def fn(u, v, r=r, f=f):
                if f:
                    u, v = ref(u, v)
                for _ in range(r):
                    u, v = rot60(u, v)
                return (u, v)
            fns.append(fn)
    return fns


D6 = make_d6()


def dist_sq(a, b):
    du = a[0] - b[0]
    dv = a[1] - b[1]
    return du * du + du * dv + dv * dv


def canon_2body(s1, s2):
    best = None
    for fn in D6:
        q = tuple(sorted([fn(*s1), fn(*s2)]))
        u0, v0 = q[0]
        sh = ((0, 0), (q[1][0] - u0, q[1][1] - v0))
        if best is None or sh < best:
            best = sh
    return best


def canon_4body(p1, p2):
    best = None
    for fn in D6:
        q1 = tuple(sorted([fn(*p1[0]), fn(*p1[1])]))
        q2 = tuple(sorted([fn(*p2[0]), fn(*p2[1])]))
        pair = (q1, q2) if q1 < q2 else (q2, q1)
        all_pts = [pair[0][0], pair[0][1], pair[1][0], pair[1][1]]
        u0, v0 = min(all_pts)
        sh = tuple(tuple((u - u0, v - v0) for u, v in q) for q in pair)
        if best is None or sh < best:
            best = sh
    return best


def verify_2body_isometry(a_coords, b_coords):
    """Explicitly find and verify g in T x D_6 mapping b_coords -> a_coords."""
    target = frozenset(a_coords)
    for fn in D6:
        img = [fn(*pt) for pt in b_coords]
        for t0 in a_coords:
            du = t0[0] - img[0][0]
            dv = t0[1] - img[0][1]
            shifted = frozenset((x + du, y + dv) for x, y in img)
            if shifted == target:
                return True
    return False


def verify_4body_isometry(a_pairs, b_pairs):
    """Explicitly find and verify g in T x D_6 mapping pair-of-pairs b_pairs -> a_pairs."""
    target = frozenset(frozenset(p) for p in a_pairs)
    b_pts = [b_pairs[0][0], b_pairs[0][1], b_pairs[1][0], b_pairs[1][1]]
    a_pts = [a_pairs[0][0], a_pairs[0][1], a_pairs[1][0], a_pairs[1][1]]
    for fn in D6:
        img0 = [fn(*pt) for pt in b_pairs[0]]
        img1 = [fn(*pt) for pt in b_pairs[1]]
        for t0 in a_pts:
            du = t0[0] - img0[0][0]
            dv = t0[1] - img0[0][1]
            s0 = frozenset((x + du, y + dv) for x, y in img0)
            s1 = frozenset((x + du, y + dv) for x, y in img1)
            if frozenset([s0, s1]) == target:
                return True
    return False


def certify_lower_bound():
    sites = [(u, v) for v in range(3) for u in range(4)]
    N = len(sites)
    assert N == 12
    site_idx = {s: i for i, s in enumerate(sites)}

    # S^z = 0 basis (dim 924)
    basis = [st for st in range(1 << N) if bin(st).count("1") == N // 2]
    D = len(basis)
    assert D == 924
    state_to_idx = {st: i for i, st in enumerate(basis)}
    mask_all = (1 << N) - 1

    def apply_inv(st):
        res = 0
        for i in range(N):
            if (st >> i) & 1:
                res |= (1 << (N - 1 - i))
        return res

    # Verify spatial inversion maps (u, v) -> (3 - u, 2 - v) == site 11 - i
    for i, (u, v) in enumerate(sites):
        assert site_idx[(3 - u, 2 - v)] == N - 1 - i

    # Build exact integer orthogonal basis matrices V_s (entries in {-1, 0, 1})
    sectors = {(1, 1): [], (1, -1): [], (-1, 1): [], (-1, -1): []}
    visited = set()
    for st in basis:
        if st in visited:
            continue
        st_f = st ^ mask_all
        st_i = apply_inv(st)
        st_fi = st_i ^ mask_all
        for s in (st, st_f, st_i, st_fi):
            visited.add(s)
        for pz in (1, -1):
            for iv in (1, -1):
                vec = {}
                for s, sign in [(st, 1), (st_f, pz), (st_i, iv), (st_fi, pz * iv)]:
                    vec[s] = vec.get(s, 0) + sign
                vec = {s: v for s, v in vec.items() if v != 0}
                if vec:
                    g = math.gcd(*[abs(v) for v in vec.values()])
                    vec = {s: v // g for s, v in vec.items()}
                    sectors[(pz, iv)].append([(state_to_idx[s], v) for s, v in vec.items()])

    V_secs = {}
    for key, vecs in sectors.items():
        V = np.zeros((D, len(vecs)), dtype=np.int64)
        for col, entries in enumerate(vecs):
            for row, val in entries:
                V[row, col] = val
        V_secs[key] = V

    # Exact integer verification that [V_1, V_2, V_3, V_4] is a complete orthogonal basis of R^924
    keys = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    assert sum(V_secs[k].shape[1] for k in keys) == D
    for idx_a, ka in enumerate(keys):
        Va = V_secs[ka]
        Gaa = Va.T @ Va
        diag_a = np.diag(Gaa)
        assert np.all(diag_a > 0)
        assert np.array_equal(Gaa, np.diag(diag_a))
        for kb in keys[idx_a + 1:]:
            assert not np.any(Va.T @ V_secs[kb])

    # Precompute exact integer matrices 4 * (S_i . S_j) on S^z = 0 (entries in {-1, 1, 2})
    bits = np.array([[(st >> i) & 1 for i in range(N)] for st in basis], dtype=np.int8)
    basis_arr = np.array(basis, dtype=np.int32)
    diag_idx = np.arange(D, dtype=np.int32)

    S4_cache = {}
    def get_S4(i, j):
        if i > j:
            i, j = j, i
        if (i, j) not in S4_cache:
            M = np.zeros((D, D), dtype=np.int64)
            same = (bits[:, i] == bits[:, j])
            M[diag_idx, diag_idx] = np.where(same, 1, -1)
            diff_idx = np.where(~same)[0]
            flipped = basis_arr[diff_idx] ^ ((1 << i) | (1 << j))
            cols = np.array([state_to_idx[int(s)] for s in flipped], dtype=np.int32)
            M[diff_idx, cols] = 2
            S4_cache[(i, j)] = M
        return S4_cache[(i, j)]

    # Common integer denominator C_mat = 2,880,000
    # - H_0 uses weights 1/9, 1/8, 1/6 on S_i.S_j = (1/4) S4 -> needs multiple of 4*lcm(9,8,6) = 288
    # - 2-body sym ops use lam/(2*Q_lam) on S_i.S_j = (1/4) S4 -> needs multiple of 8*Q_lam = 80000
    # - 4-body sym ops use lam/(2*Q_lam) on (S.S)(S.S) = (1/16) S4*S4 -> needs multiple of 32*Q_lam = 320000
    # - a * I uses A_NUM/A_DEN -> needs multiple of A_DEN = 10000
    C_MAT = 2880000
    assert C_MAT % 288 == 0
    assert C_MAT % (32 * Q_LAM) == 0
    assert C_MAT % A_DEN == 0

    M_full = np.zeros((D, D), dtype=np.int64)

    # 1) Add C_MAT * H_0 and verify total weight 1 per NN direction
    nn_by_type = {d: [] for d in NN_POS}
    for u, v in sites:
        for du, dv in NN_POS:
            if (u + du, v + dv) in site_idx:
                nn_by_type[(du, dv)].append((site_idx[(u, v)], site_idx[(u + du, v + dv)]))
    for d, bonds in nn_by_type.items():
        w_sum = Fraction(0)
        scale_S4 = C_MAT // (4 * len(bonds))
        assert scale_S4 * 4 * len(bonds) == C_MAT
        for i, j in bonds:
            M_full += scale_S4 * get_S4(i, j)
            w_sum += Fraction(1, len(bonds))
        assert w_sum == Fraction(1)

    # 2) Add C_MAT * sum_k (lam_k / Q_LAM) * (O_k - O_k^{ref}), verifying every isometry
    pair_groups = {}
    for i in range(N):
        for j in range(i + 1, N):
            ii, jj = N - 1 - i, N - 1 - j
            if ii > jj:
                ii, jj = jj, ii
            rep = min((i, j), (ii, jj))
            ck = canon_2body(sites[i], sites[j])
            pair_groups.setdefault(ck, set()).add(rep)

    nn_pairs = [(i, j) for i in range(N) for j in range(i + 1, N) if dist_sq(sites[i], sites[j]) == 1]
    four_groups = {}
    for idx1 in range(len(nn_pairs)):
        i, j = nn_pairs[idx1]
        for idx2 in range(idx1 + 1, len(nn_pairs)):
            k, l = nn_pairs[idx2]
            if len({i, j, k, l}) < 4:
                continue
            p1, p2 = (i, j), (k, l)
            ip1 = tuple(sorted((N - 1 - i, N - 1 - j)))
            ip2 = tuple(sorted((N - 1 - k, N - 1 - l)))
            orig = (p1, p2) if p1 < p2 else (p2, p1)
            inv = (ip1, ip2) if ip1 < ip2 else (ip2, ip1)
            rep = min(orig, inv)
            ck = canon_4body((sites[i], sites[j]), (sites[k], sites[l]))
            four_groups.setdefault(ck, set()).add(rep)

    op_idx = 0
    scale_2b = C_MAT // (8 * Q_LAM)
    assert scale_2b * 8 * Q_LAM == C_MAT
    for ck, reps in sorted(pair_groups.items()):
        reps = sorted(reps)
        if len(reps) < 2:
            continue
        ref_i, ref_j = reps[0]
        ref_mat = get_S4(ref_i, ref_j) + get_S4(N - 1 - ref_i, N - 1 - ref_j)
        ref_coords = (sites[ref_i], sites[ref_j])
        for p_i, p_j in reps[1:]:
            assert verify_2body_isometry((sites[p_i], sites[p_j]), ref_coords)
            assert verify_2body_isometry((sites[N - 1 - p_i], sites[N - 1 - p_j]), ref_coords)
            c = LAM_INT[op_idx]
            op_idx += 1
            if c != 0:
                mat = get_S4(p_i, p_j) + get_S4(N - 1 - p_i, N - 1 - p_j) - ref_mat
                M_full += (c * scale_2b) * mat

    scale_4b = C_MAT // (32 * Q_LAM)
    assert scale_4b * 32 * Q_LAM == C_MAT
    for ck, reps in sorted(four_groups.items()):
        reps = sorted(reps)
        if len(reps) < 2:
            continue
        (ri, rj), (rk, rl) = reps[0]
        ref_mat = (
            get_S4(ri, rj) @ get_S4(rk, rl)
            + get_S4(N - 1 - ri, N - 1 - rj) @ get_S4(N - 1 - rk, N - 1 - rl)
        )
        ref_pairs = ((sites[ri], sites[rj]), (sites[rk], sites[rl]))
        for (i, j), (k, l) in reps[1:]:
            assert verify_4body_isometry(((sites[i], sites[j]), (sites[k], sites[l])), ref_pairs)
            assert verify_4body_isometry(
                ((sites[N - 1 - i], sites[N - 1 - j]), (sites[N - 1 - k], sites[N - 1 - l])),
                ref_pairs,
            )
            c = LAM_INT[op_idx]
            op_idx += 1
            if c != 0:
                mat = (
                    get_S4(i, j) @ get_S4(k, l)
                    + get_S4(N - 1 - i, N - 1 - j) @ get_S4(N - 1 - k, N - 1 - l)
                    - ref_mat
                )
                M_full += (c * scale_4b) * mat

    assert op_idx == len(LAM_INT)

    # 3) Subtract C_MAT * a * I (since a = A_NUM / A_DEN < 0, this adds a positive shift)
    shift = -A_NUM * (C_MAT // A_DEN)
    M_full[diag_idx, diag_idx] += shift

    # Exact symmetry & overflow safety check
    assert np.array_equal(M_full, M_full.T)
    assert int(np.max(np.abs(M_full))) < (1 << 40)

    # 4) Verify exact block-diagonality across all 4 (P_z, I) sectors
    A_blocks = {}
    for idx_a, ka in enumerate(keys):
        Va = V_secs[ka]
        MVa = M_full @ Va
        A_blocks[ka] = Va.T @ MVa
        assert np.array_equal(A_blocks[ka], A_blocks[ka].T)
        for kb in keys[idx_a + 1:]:
            assert not np.any(V_secs[kb].T @ MVa), f"Off-block leakage {ka} vs {kb}"

    # 5) Certify A_s > 0 for every sector in exact arbitrary-precision integer arithmetic
    #    using S^2 * A_s = L_int @ L_int^T + E with E strictly diagonally dominant (Gershgorin).
    S_BITS = 20
    S = 1 << S_BITS
    S2 = S * S
    B_BITS = 20
    B = 1 << B_BITS
    B2 = B * B

    for k in keys:
        A = A_blocks[k]
        d = A.shape[0]
        # Float64 Cholesky used ONLY as an untrusted oracle to produce integer factor L_int
        Af = A.astype(np.float64)
        min_ev = float(np.linalg.eigvalsh(Af)[0])
        assert min_ev > 0.0, f"Sector {k} not PD: min_ev={min_ev}"
        eta = 0.5 * min_ev
        L_flt = np.linalg.cholesky(Af - eta * np.eye(d))
        L_int = np.rint(L_flt * S).astype(np.int64)

        # Split L_int = L_hi * B + L_lo so every int64 matmul is provably overflow-free
        L_hi = L_int // B
        L_lo = L_int - L_hi * B
        max_hi = int(np.max(np.abs(L_hi)))
        max_lo = int(np.max(np.abs(L_lo)))
        assert d * max(max_hi, max_lo) ** 2 < (1 << 62), "int64 matmul safety bound exceeded"

        P_hh = L_hi @ L_hi.T
        P_hl = L_hi @ L_lo.T
        P_ll = L_lo @ L_lo.T

        # Verify strict diagonal dominance of E = S^2 * A - L_int @ L_int^T in exact Python int
        for i in range(d):
            row_A = A[i]
            row_hh = P_hh[i]
            row_hl = P_hl[i]
            col_hl = P_hl[:, i]
            row_ll = P_ll[i]
            e_ii = (
                S2 * int(row_A[i])
                - (int(row_hh[i]) * B2 + (int(row_hl[i]) + int(col_hl[i])) * B + int(row_ll[i]))
            )
            off_sum = 0
            for j in range(d):
                if j == i:
                    continue
                e_ij = (
                    S2 * int(row_A[j])
                    - (int(row_hh[j]) * B2 + (int(row_hl[j]) + int(col_hl[j])) * B + int(row_ll[j]))
                )
                off_sum += abs(e_ij)
            assert e_ii > off_sum, f"Gershgorin failed on sector {k} row {i}: {e_ii} <= {off_sum}"

    return Fraction(A_NUM, A_DEN)


def certify_upper_bound():
    """Exact integer verification of the 4-site 2x2 rhombus singlet product state.

    Tile sites: 0=(0,0), 1=(1,0), 2=(0,1), 3=(1,1).
    Internal NN bonds (5): (0,1), (0,2), (1,2), (1,3), (2,3).
    For every even L >= 2, Lambda_L partitions into L^2 / 4 disjoint translates of
    this tile. Placing each tile in the exact SU(2) singlet |v> (S_tot^2 |v> = 0)
    ensures <S_i> = 0 on every site, so every inter-tile bond has zero expectation
    value and E_0(L)/L^2 <= <v| H_rhom4 |v> / (4 <v|v>) = -7/16.
    """
    n = 4
    basis4 = [st for st in range(1 << n) if bin(st).count("1") == 2]
    d4 = len(basis4)
    assert d4 == 6
    idx4 = {st: i for i, st in enumerate(basis4)}

    def s4_op(i, j):
        M = [[0] * d4 for _ in range(d4)]
        for r, st in enumerate(basis4):
            bi = (st >> i) & 1
            bj = (st >> j) & 1
            if bi == bj:
                M[r][r] = 1
            else:
                M[r][r] = -1
                c = idx4[st ^ ((1 << i) | (1 << j))]
                M[r][c] = 2
        return M

    bonds = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]
    H4 = [[0] * d4 for _ in range(d4)]
    for i, j in bonds:
        op = s4_op(i, j)
        for r in range(d4):
            for c in range(d4):
                H4[r][c] += op[r][c]

    # 4 * S_tot^2 = 4 * (sum_i S_i^2 + 2 sum_{i<j} S_i.S_j) = 12 * I + 2 * sum_{i<j} (4 S_i.S_j)
    S2_4 = [[12 if r == c else 0 for c in range(d4)] for r in range(d4)]
    for i in range(n):
        for j in range(i + 1, n):
            op = s4_op(i, j)
            for r in range(d4):
                for c in range(d4):
                    S2_4[r][c] += 2 * op[r][c]

    # Exact singlet vector (S_{03}=1, S_{12}=1, S_tot=0):
    # bit order (0,1,2,3): 0011(-1), 0101(-1), 0110(+2), 1001(+2), 1010(-1), 1100(-1)
    v = [0] * d4
    for bits_val, coeff in [(0b0011, -1), (0b0101, -1), (0b0110, 2), (0b1001, 2), (0b1010, -1), (0b1100, -1)]:
        v[idx4[bits_val]] = coeff

    # Verify S_tot^2 |v> == 0 in exact integer arithmetic
    for r in range(d4):
        assert sum(S2_4[r][c] * v[c] for c in range(d4)) == 0

    # Verify <v| (4 H_rhom4) |v> / (16 <v|v>) == -7/16
    num = sum(v[r] * sum(H4[r][c] * v[c] for c in range(d4)) for r in range(d4))
    den = sum(x * x for x in v)
    b = Fraction(num, 16 * den)
    assert b == Fraction(-7, 16)
    return b


def main():
    a = certify_lower_bound()
    b = certify_upper_bound()
    assert a < b
    print(json.dumps({"interval": [f"{a.numerator}/{a.denominator}", f"{b.numerator}/{b.denominator}"]}))


if __name__ == "__main__":
    main()
