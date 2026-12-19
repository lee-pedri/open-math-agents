#!/usr/bin/env python3
"""Certified rigorous enclosure for the diamond-lattice ice residual entropy w.

Method:
  - Lower bound: w >= 3/2 (Lieb-Wu; Schrijver 1983, valid for every 4-regular graph).
  - Upper bound: Repeated Schatten-Holder trace inequalities along the orthogonal
    [110] (u) and [1,-1,0] (v) mirror directions of the diamond lattice reduce the
    3D periodic torus D(10a, 6b, 4r) to the periodic tube G_{10,6}(10, 6, 4r) with
    60 vertices per z-period and 16 crossing edges per z-cut (transfer matrix T_z
    of dimension 2^16 = 65536). Thus w <= rho(T_z)^(1/60) = rho(T_z^T)^(1/60).
  - Certification: Floating-point power iteration across all 17 conserved upward-flux
    sectors proposes a strictly positive integer vector v_int > 0. One exact int64
    matrix-vector product y = T_z^T @ v_int (with Python-int overflow-freedom proofs
    before every multiplication) certifies rho(T_z^T) <= max_i (y_i / v_i) via the
    Collatz-Wielandt theorem. The final rational upper bound U is verified by exact
    arbitrary-precision integer arithmetic: best_num * U_den^60 <= best_den * U_num^60.
"""

from fractions import Fraction
import json
import numpy as np


def assert_matmul_safe_int64(A: np.ndarray, B: np.ndarray, name: str) -> None:
    """Prove in arbitrary-precision Python int that (A @ B) cannot overflow int64."""
    assert A.dtype == np.int64 and B.dtype == np.int64, f"{name}: non-int64 dtype"
    assert int(A.min()) >= 0 and int(B.min()) >= 0, f"{name}: negative entries"
    max_row_sum = max(int(row.sum()) for row in A)
    max_b = int(B.max())
    bound = max_row_sum * max_b
    limit = (1 << 62)
    assert bound < limit, f"{name}: potential int64 overflow ({bound} >= {limit})"


def build_exact_tensors():
    """Construct exact int64 building blocks for the (Lu=10, Lv=6) tube transfer matrix."""
    M_C = np.zeros((1024, 1024), dtype=np.int64)
    for mask in range(1024):
        s_in = [0] * 10
        for u in range(10):
            if (mask >> u) & 1:
                s_in[u] -= 1
                s_in[(u + 1) % 10] += 1
            else:
                s_in[u] += 1
                s_in[(u + 1) % 10] -= 1
        bL, bR, free = 0, 0, []
        for u in range(10):
            if s_in[u] == 2:
                bR |= (1 << u)
            elif s_in[u] == -2:
                bL |= (1 << u)
            else:
                free.append(u)
        for f in range(1 << len(free)):
            L, R = bL, bR
            for i, b in enumerate(free):
                if (f >> i) & 1:
                    L |= (1 << b)
                    R |= (1 << b)
            M_C[L, R] += 1

    assert np.array_equal(M_C, M_C.T), "M_C must be symmetric"

    A_pos = [1, 3, 6, 8]
    B_pos = [0, 2, 4, 5, 7, 9]
    perm = np.zeros(1024, dtype=np.int64)
    for s in range(1024):
        sA = sum(((s >> u) & 1) << i for i, u in enumerate(A_pos))
        sB = sum(((s >> u) & 1) << i for i, u in enumerate(B_pos))
        perm[(sA << 6) | sB] = s

    MC_p = M_C[np.ix_(perm, perm)]
    assert_matmul_safe_int64(MC_p, MC_p, "MC_p @ MC_p")
    C2_int = (MC_p @ MC_p).reshape(16, 64, 16, 64)

    M_DA = np.zeros((256, 16, 16), dtype=np.int64)
    for s_dn in range(256):
        d = [(s_dn >> i) & 1 for i in range(8)]
        in_A = [d[0] + d[1], d[2] + d[3], d[4] + d[5], d[6] + d[7]]
        bL, bR, free = 0, 0, []
        for i in range(4):
            if in_A[i] == 2:
                bR |= (1 << i)
            elif in_A[i] == 0:
                bL |= (1 << i)
            else:
                free.append(i)
        for f in range(1 << len(free)):
            L, R = bL, bR
            for j, b in enumerate(free):
                if (f >> j) & 1:
                    L |= (1 << b)
                    R |= (1 << b)
            M_DA[s_dn, L, R] += 1

    M_DB = np.zeros((256, 64, 64), dtype=np.int64)
    for e45 in (0, 1):
        for e90 in (0, 1):
            for s_up in range(256):
                u = [(s_up >> i) & 1 for i in range(8)]
                in_B = [
                    e90 + (1 - u[0]),
                    (1 - u[1]) + (1 - u[2]),
                    (1 - e45) + (1 - u[3]),
                    e45 + (1 - u[4]),
                    (1 - u[5]) + (1 - u[6]),
                    (1 - e90) + (1 - u[7]),
                ]
                bL, bR, free = 0, 0, []
                for i in range(6):
                    if in_B[i] == 2:
                        bR |= (1 << i)
                    elif in_B[i] == 0:
                        bL |= (1 << i)
                    else:
                        free.append(i)
                for f in range(1 << len(free)):
                    L, R = bL, bR
                    for j, b in enumerate(free):
                        if (f >> j) & 1:
                            L |= (1 << b)
                            R |= (1 << b)
                    M_DB[s_up, L, R] += 1

    glued = np.einsum("sij,skl->ikjl", M_DA, M_DB).reshape(1024, 1024)
    assert np.array_equal(glued, MC_p), "Exact r=1 gluing check failed"

    return C2_int, M_DA, M_DB


def propose_cw_vector(C2_int: np.ndarray, M_DA: np.ndarray, M_DB: np.ndarray) -> np.ndarray:
    """Untrusted float64 power iteration to propose a strictly positive integer vector."""
    DA_f = M_DA.reshape(256, 256).astype(np.float64)
    DB_f = M_DB.reshape(256, 4096).astype(np.float64)
    C2_1f = np.transpose(C2_int, (1, 3, 2, 0)).reshape(4096, 256).astype(np.float64)
    C2_2f = np.transpose(C2_int, (0, 2, 1, 3)).reshape(256, 4096).astype(np.float64)

    def matvec_f(x: np.ndarray) -> np.ndarray:
        W_A = (DA_f.T @ x @ DA_f).reshape(16, 16, 16, 16)
        W_A_r = np.transpose(W_A, (0, 3, 1, 2)).reshape(256, 256)
        K1 = C2_1f @ W_A_r
        K2 = K1 @ C2_2f
        K2_t = np.transpose(K2.reshape(64, 64, 64, 64), (1, 2, 3, 0)).reshape(4096, 4096)
        return DB_f @ K2_t @ DB_f.T

    pop8 = np.array([bin(i).count("1") for i in range(256)], dtype=np.int64)
    flux = pop8[:, None] + pop8[None, :]

    v = np.ones((256, 256), dtype=np.float64)
    for _ in range(30):
        v = matvec_f(v)
        for k in range(17):
            m = flux == k
            mx = v[m].max()
            if mx > 0.0:
                v[m] /= mx

    v_int = np.maximum(1, np.rint(v * 50000.0).astype(np.int64))
    assert int(v_int.min()) >= 1, "Collatz-Wielandt vector must be strictly positive"
    return v_int


def exact_matvec_int64(
    v_int: np.ndarray, C2_int: np.ndarray, M_DA: np.ndarray, M_DB: np.ndarray
) -> np.ndarray:
    """Compute y = T_z^T @ v_int in exact overflow-verified int64 arithmetic."""
    DA_i = M_DA.reshape(256, 256)
    DB_i = M_DB.reshape(256, 4096)
    C2_1i = np.transpose(C2_int, (1, 3, 2, 0)).reshape(4096, 256)
    C2_2i = np.transpose(C2_int, (0, 2, 1, 3)).reshape(256, 4096)

    assert_matmul_safe_int64(DA_i.T, v_int, "DA_i.T @ v_int")
    tA = DA_i.T @ v_int
    assert_matmul_safe_int64(tA, DA_i, "(DA_i.T @ v_int) @ DA_i")
    W_Ai = (tA @ DA_i).reshape(16, 16, 16, 16)
    W_A_ri = np.transpose(W_Ai, (0, 3, 1, 2)).reshape(256, 256)

    assert_matmul_safe_int64(C2_1i, W_A_ri, "C2_1i @ W_A_ri")
    K1i = C2_1i @ W_A_ri

    assert_matmul_safe_int64(K1i, C2_2i, "K1i @ C2_2i")
    K2i = K1i @ C2_2i
    K2_ti = np.transpose(K2i.reshape(64, 64, 64, 64), (1, 2, 3, 0)).reshape(4096, 4096)

    assert_matmul_safe_int64(DB_i, K2_ti, "DB_i @ K2_ti")
    db_rows = [(np.nonzero(DB_i[u])[0], DB_i[u, np.nonzero(DB_i[u])[0]]) for u in range(256)]
    tmp = np.zeros((256, 4096), dtype=np.int64)
    for u, (cols, vals) in enumerate(db_rows):
        tmp[u] = vals @ K2_ti[cols]

    assert_matmul_safe_int64(DB_i, tmp.T, "DB_i @ tmp.T")
    yi = np.zeros((256, 256), dtype=np.int64)
    for u, (cols, vals) in enumerate(db_rows):
        yi[:, u] = tmp[:, cols] @ vals

    return yi


def main() -> None:
    C2_int, M_DA, M_DB = build_exact_tensors()
    v_int = propose_cw_vector(C2_int, M_DA, M_DB)
    yi = exact_matvec_int64(v_int, C2_int, M_DA, M_DB)

    best_num, best_den = 0, 1
    yf = yi.ravel()
    vf = v_int.ravel()
    for i in range(len(yf)):
        num = int(yf[i])
        den = int(vf[i])
        if num * best_den > best_num * den:
            best_num, best_den = num, den

    den_out = 1000000
    lo_u = 1500000
    hi_u = 1600000
    while lo_u < hi_u:
        mid = (lo_u + hi_u) // 2
        if best_num * (den_out ** 60) <= best_den * (mid ** 60):
            hi_u = mid
        else:
            lo_u = mid + 1
    u_num = lo_u
    assert best_num * (den_out ** 60) <= best_den * (u_num ** 60)

    upper = Fraction(u_num, den_out)
    lower = Fraction(3, 2)
    assert lower < upper < Fraction(152769873835, 100000000000)

    print(f"Certified CW spectral radius bound: rho(T_z^T) <= {best_num}/{best_den}")
    print(f"Certified diamond-lattice ice constant: w in [{lower}, {upper}] ([{float(lower):.6f}, {float(upper):.6f}])")
    print(json.dumps({"interval": [f"{lower.numerator}/{lower.denominator}", f"{upper.numerator}/{upper.denominator}"]}))


if __name__ == "__main__":
    main()
