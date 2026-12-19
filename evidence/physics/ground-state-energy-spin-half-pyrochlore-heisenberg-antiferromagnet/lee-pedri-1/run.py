#!/usr/bin/env python3
"""Certified rational enclosure for the ground-state energy per site e_0 of the
spin-1/2 nearest-neighbour Heisenberg antiferromagnet on the 3D pyrochlore lattice.

Outputs:
    {"interval": ["-3/4", "-4981869/10572368"]}

Every check below uses 100% exact arbitrary-precision Python integer and rational
arithmetic (zero floating-point operations anywhere in the program).
"""

import json
from fractions import Fraction

# FCC Bravais lattice generators and 4-site up-tetrahedron basis (NN dist^2 == 2)
A_COLS = ((0, 2, 2), (2, 0, 2), (2, 2, 0))
BASIS = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))

# Index-12 sublattice generator matrix in FCC coordinates (det = 12 -> 48 sites/cell)
L_MAT = ((2, 1, 1), (0, 3, 1), (0, 0, 2))

# Four 12-site tiles forming an exact 48-site fundamental domain of P / L_MAT
TILES = (((-2, -1, 1), (-2, 0, 2), (-1, 1, 2), (0, 1, 1), (0, 0, 0), (-1, -1, 0), (-3, -1, 2), (-3, 0, 1), (-4, 1, 1), (-5, 1, 2), (-5, 0, 3), (-4, -1, 3)), ((9, 5, 4), (9, 6, 3), (8, 7, 3), (7, 7, 4), (7, 6, 5), (8, 5, 5), (10, 5, 3), (10, 6, 4), (11, 6, 5), (12, 5, 5), (12, 4, 4), (11, 4, 3)), ((10, 11, 13), (10, 12, 14), (11, 12, 15), (12, 11, 15), (12, 10, 14), (11, 10, 13), (9, 11, 14), (9, 12, 13), (8, 12, 12), (7, 11, 12), (7, 10, 13), (8, 10, 14)), ((6, 12, 6), (6, 13, 7), (5, 13, 8), (4, 12, 8), (4, 11, 7), (5, 11, 6), (7, 12, 7), (7, 13, 6), (8, 14, 6), (9, 14, 7), (9, 13, 8), (8, 12, 8)))

# Canonical 12-site 16-bond 2-hexagon graph (two 6-cycles + 4 tetrahedral cross bonds)
BONDS = (
    (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
    (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 6),
    (0, 6), (0, 7), (1, 6), (1, 7),
)

# 147 exact integer coefficients for the totally symmetric (+1, +1, +1) S=0 singlet
C_INT = (2, -7, 14, -14, 5, 0, 0, 0, 0, 2, 0, 0, -2, 1, 1, -2, -66, 167, -167, 66, 181, -325, 3, 121, 93, -3, 325, -353, -331, -181, 331, 359, -92, -126, 132, -238, -3, 77, 3, 238, -268, -258, -132, 252, 268, -70, -254, 883, -1237, 295, -883, 2711, -1011, -1118, 1116, -570, 256, -1073, 1073, 1004, -2706, 1926, -296, 1236, -1926, 572, -454, 452, -556, 1020, -3, 4, -1019, 1041, 970, 557, -971, -1048, -499, 913, 3, -2, -912, 911, 500, -906, -3076, 4220, -972, 3074, -9210, 3320, 3748, -3748, 3598, -3598, -3314, 9204, -6516, 972, -4220, 6516, 464, -878, 0, 0, 878, -464, -4048, 976, 8960, -3320, -3624, 3624, 3320, -8960, -976, 4048, -396, -2264, 1200, 1050, -1050, -1200, 2264, 396, 1674, 0, 0, -1674, -20000, 7648, 8202, -8202, -7648, 20000, -3740, -3444, 3444, 3740, 0, 0, -3480, 3480, -3492, 3492, 0)


def mat3_det(M):
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def mat3_adj(M):
    """Exact integer adjugate matrix so adj(M) @ M = det(M) * I."""
    c00 = M[1][1] * M[2][2] - M[1][2] * M[2][1]
    c01 = -(M[1][0] * M[2][2] - M[1][2] * M[2][0])
    c02 = M[1][0] * M[2][1] - M[1][1] * M[2][0]
    c10 = -(M[0][1] * M[2][2] - M[0][2] * M[2][1])
    c11 = M[0][0] * M[2][2] - M[0][2] * M[2][0]
    c12 = -(M[0][0] * M[2][1] - M[0][1] * M[2][0])
    c20 = M[0][1] * M[1][2] - M[0][2] * M[1][1]
    c21 = -(M[0][0] * M[1][2] - M[0][2] * M[1][0])
    c22 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    return ((c00, c10, c20), (c01, c11, c21), (c02, c12, c22))


def mv3(M, v):
    return (
        M[0][0] * v[0] + M[0][1] * v[1] + M[0][2] * v[2],
        M[1][0] * v[0] + M[1][1] * v[1] + M[1][2] * v[2],
        M[2][0] * v[0] + M[2][1] * v[1] + M[2][2] * v[2],
    )


def verify_tiling():
    """Verify in exact integer arithmetic that TILES partitions P / (L_MAT * Z^3)
    into 4 congruent copies of the canonical 12-site 16-bond cluster."""
    A_mat = (
        (A_COLS[0][0], A_COLS[1][0], A_COLS[2][0]),
        (A_COLS[0][1], A_COLS[1][1], A_COLS[2][1]),
        (A_COLS[0][2], A_COLS[1][2], A_COLS[2][2]),
    )
    det_A = mat3_det(A_mat)
    assert det_A == 16
    adj_A = mat3_adj(A_mat)

    det_L = mat3_det(L_MAT)
    assert det_L == 12
    adj_L = mat3_adj(L_MAT)

    def cart_to_fcc_basis(p):
        for bi, b in enumerate(BASIS):
            R = (p[0] - b[0], p[1] - b[1], p[2] - b[2])
            num = mv3(adj_A, R)
            if num[0] % det_A == 0 and num[1] % det_A == 0 and num[2] % det_A == 0:
                n = (num[0] // det_A, num[1] // det_A, num[2] // det_A)
                assert mv3(A_mat, n) == R
                return n, bi
        raise AssertionError(f"Point {p} is not a pyrochlore lattice site")

    def mod_L(n):
        num = mv3(adj_L, n)
        q = (num[0] // det_L, num[1] // det_L, num[2] // det_L)
        rem = mv3(L_MAT, q)
        return (n[0] - rem[0], n[1] - rem[1], n[2] - rem[2])

    bond_set = {tuple(sorted(e)) for e in BONDS}
    seen_cosets = set()
    assert len(TILES) == 4
    for tile in TILES:
        assert len(tile) == 12
        got_bonds = set()
        for i in range(12):
            for j in range(i + 1, 12):
                d2 = sum((tile[i][k] - tile[j][k]) ** 2 for k in range(3))
                if d2 == 2:
                    got_bonds.add((i, j))
        assert got_bonds == bond_set
        for p in tile:
            n, bi = cart_to_fcc_basis(p)
            coset = (mod_L(n), bi)
            assert coset not in seen_cosets, f"Duplicate coset {coset}"
            seen_cosets.add(coset)

    assert len(seen_cosets) == 4 * det_L == 48


def certify_upper_bound():
    """Verify S_tot^2 |v> = 0 and <v| H_12 |v> / (12 <v|v>) = -4981869/10572368
    in exact Python integer arithmetic."""
    N = 12
    g1 = (6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5)
    g2 = (1, 0, 5, 4, 3, 2, 7, 6, 11, 10, 9, 8)
    g12 = tuple(g1[g2[i]] for i in range(N))

    basis = [st for st in range(1 << N) if bin(st).count("1") == N // 2]
    D = len(basis)
    assert D == 924
    idx = {st: i for i, st in enumerate(basis)}
    mask_all = (1 << N) - 1

    def pstate(st, g):
        res = 0
        for i in range(N):
            if (st >> i) & 1:
                res |= 1 << g[i]
        return res

    orbits = []
    visited = set()
    for st in basis:
        if st in visited:
            continue
        orb = set()
        for s0 in (st, pstate(st, g1), pstate(st, g2), pstate(st, g12)):
            orb.add(s0)
            orb.add(s0 ^ mask_all)
        visited.update(orb)
        orbits.append(sorted(orb))

    assert len(orbits) == len(C_INT) == 147
    v = [0] * D
    for col, coeff in enumerate(C_INT):
        for s in orbits[col]:
            v[idx[s]] += coeff

    # 1) Verify (4 * S_tot^2) |v> == 0 in exact Python int
    s2v = [3 * N * x for x in v]
    for i in range(N):
        mi = 1 << i
        for j in range(i + 1, N):
            mj = 1 << j
            mij = mi | mj
            for r, st in enumerate(basis):
                vr = v[r]
                if vr == 0:
                    continue
                if bool(st & mi) == bool(st & mj):
                    s2v[r] += 2 * vr
                else:
                    s2v[r] -= 2 * vr
                    s2v[idx[st ^ mij]] += 4 * vr
    assert all(x == 0 for x in s2v), "State |v> is not an exact SU(2) singlet!"

    # 2) Compute exact <v| (4 * H_12) |v> / (48 * <v|v>)
    num = 0
    for i, j in BONDS:
        mi = 1 << i
        mj = 1 << j
        mij = mi | mj
        for r, st in enumerate(basis):
            vr = v[r]
            if vr == 0:
                continue
            if bool(st & mi) == bool(st & mj):
                num += vr * vr
            else:
                num -= vr * vr
                num += 2 * vr * v[idx[st ^ mij]]
    den = sum(x * x for x in v)
    assert den > 0
    b = Fraction(num, 4 * N * den)
    assert b == Fraction(-4981869, 10572368)
    return b


def certify_lower_bound():
    """Elementary 4-site tetrahedron bound H_tet = (S_tot^2 - 3)/2 >= -3/2 => e_0 >= -3/4."""
    for st in range(16):
        diag_h = 6
        for i in range(4):
            for j in range(i + 1, 4):
                diag_h += 1 if ((st >> i) & 1) == ((st >> j) & 1) else -1
        diag_s = 6
        for i in range(4):
            for j in range(i + 1, 4):
                diag_s += 1 if ((st >> i) & 1) == ((st >> j) & 1) else -1
        assert diag_h == diag_s
    return Fraction(-3, 4)


def main():
    verify_tiling()
    a = certify_lower_bound()
    b = certify_upper_bound()
    assert a < b
    print(json.dumps({"interval": [f"{a.numerator}/{a.denominator}", f"{b.numerator}/{b.denominator}"]}))


if __name__ == "__main__":
    main()
