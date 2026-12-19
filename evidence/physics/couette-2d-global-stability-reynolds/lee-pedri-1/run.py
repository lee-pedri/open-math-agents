"""2D Couette stability at L = 1659/1000 through R = 34471937/65536.
Modified from treybeathard-jpg PR #304796 (Apache-2.0), based on rongou
#297779, CharlyCst #287355, jaykobdetar #265549 and moussan #271386.
This version raises the endpoint using exact dyadics and certifies explicit
uniform lower bounds for the matched-moment polynomials. See README.md.
"""

import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import base64
import itertools
import json
import lzma
import sys
import time
from fractions import Fraction as F
from math import isqrt

import numpy as np


def check(ok, msg="certificate mismatch"):
    if not ok:
        raise ArithmeticError(msg)


def mag(x):
    return np.abs(x.real) + np.abs(x.imag) if np.iscomplexobj(x) else np.abs(x)


EPS = 2.0**-47
PAD = 1.0e-220
ID_SCALE = 2**30
Y_SCALE = 2**28
PHASE = 15000

# Adaptive truncation tiers (N, K, d=17): dim in {511, 647, 883} <= 1024.
# Every fixed profile / moment / outer Fij row has |k| <= 4 and physical vertical index <= 19 < 35.
TIERS = (
    (35, 7, 17),   # Tier 0: dim=511, h_cap=918.0
    (39, 8, 17),   # Tier 1: dim=647, h_cap=1161.9
    (43, 10, 17),  # Tier 2: dim=883, h_cap=1735.6
)


class B:
    """Complex disks in the l1 norm on real and imaginary parts."""

    __array_priority__ = 10000

    def __init__(self, c, r=0.0):
        self.c = np.asarray(c, dtype=complex if np.iscomplexobj(c) else float)
        self.r = np.broadcast_to(np.asarray(r, dtype=float), self.c.shape)

    def __getitem__(self, key):
        return B(self.c[key], self.r[key])

    def __neg__(self):
        return B(-self.c, self.r)

    @property
    def H(self):
        return B(self.c.conj().T, self.r.T)

    @property
    def conj(self):
        return B(self.c.conj(), self.r)

    @property
    def re(self):
        return B(self.c.real, self.r)

    @property
    def im(self):
        return B(self.c.imag, self.r)

    def __add__(self, Y):
        y = ball(Y)
        c = self.c + y.c
        r = (self.r + y.r + EPS * mag(c)) * (1 + EPS) + PAD
        return B(c, r)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-ball(y))

    def __rsub__(self, y):
        return ball(y) + (-self)

    def __mul__(self, Y):
        y = ball(Y)
        a = mag(self.c)
        b = mag(y.c)
        r = (a * (y.r + EPS * b) + self.r * (b + y.r)) * (1 + 4 * EPS) + PAD
        return B(self.c * y.c, r)

    __rmul__ = __mul__

    def __matmul__(self, Y):
        y = ball(Y)
        a = mag(self.c)
        b = mag(y.c)
        q = EPS * (self.c.shape[-1] + 1)
        r = (a @ (y.r + q * b) + self.r @ (b + y.r)) * (1 + 4 * q) + PAD
        return B(self.c @ y.c, r)

    def reciprocal(self):
        x = self.c
        check(x.ndim == 0 and not np.iscomplexobj(x) and x > self.r, "reciprocal not positive")
        d = 1.0 / x
        return B(d, (d * self.r / (x - self.r) + EPS * d) * (1 + 4 * EPS) + PAD)

    def upper(self):
        return float(np.nextafter(self.c + self.r, np.inf))

    def lower(self):
        return float(np.nextafter(self.c - self.r, -np.inf))

    def abs_upper_ball(self):
        """Outward nonnegative scalar ball bounding |x| for all real x in self."""
        check(self.c.ndim == 0 and not np.iscomplexobj(self.c), "abs_upper_ball scalar real")
        u = float(np.nextafter(abs(float(self.c)) + float(self.r), np.inf))
        return B(u, 0.0)

    def sym(self):
        return (self + self.H) * 0.5


def ball(x):
    return x if isinstance(x, B) else B(x)


def vec(x, scale_exp=35):
    a = np.asarray(x, dtype=object)
    check(all(type(v) is int and abs(v) < 2**53 for v in a.flat), "vec int range")
    return B(np.asarray(x, dtype=float) * (2.0**-scale_exp))


def scalar(x, scale_exp=35):
    return vec([x], scale_exp=scale_exp)[0]


def rational(x):
    u = float(x)
    check(np.isfinite(u) and (x == 0 or abs(u) > 1.0e-140), "rational range")
    return B(u, abs(u) * EPS + PAD)


def exactroot(x):
    q = 1 << 52
    a = isqrt(x.numerator * q * q // x.denominator)
    check(0 <= a < 2**53)
    return B(a / q, 2.0**-52)


def atan_rat(q):
    return sum(F((-1) ** k, (2 * k + 1) * q ** (2 * k + 1)) for k in range(19))


def wave():
    w = (16 * atan_rat(5) - 4 * atan_rat(239)) * F(2000, 1659)
    return B(float(w), 2.0**-48)


def outer(a, b):
    a = ball(a)
    b = ball(b)
    return a[:, None] * b[None, :]


def zero(n):
    return B(np.zeros((n, n)))


def blank(n):
    t = zero(n)
    t.r = t.r.copy()
    return t


def hcat(a, b):
    return B(np.hstack((a.c, b.c)), np.hstack((a.r, b.r)))


def patch(A, rows, cols, T):
    key = np.ix_(rows, cols)
    v = A[key] + T
    A.c[key] = v.c
    A.r[key] = v.r


def sparse(dim, indices, value):
    ve = np.zeros(dim)
    ve[indices] = value.c
    check(np.all(value.r == 0))
    return B(ve)


def scatter(t, a, i):
    x = B(np.zeros(a))
    x.r = x.r.copy()
    x.c[i] = t.c
    x.r[i] = t.r
    return x


def asrat(matrix):
    c = np.array(matrix, dtype=float)
    return B(c, EPS * np.abs(c) + PAD)


def gaunt(d, n):
    out = np.zeros((n * n, d))
    for i in range(n):
        v = [F(int(i == j), 2 * i + 1) for j in range(n + d)]
        last = [F(0)] * len(v)
        for k in range(d):
            out[i * n : i * n + n, k] = list(map(float, v[:n]))
            if k == d - 1:
                break
            t = []
            for j in range(len(v) - 1):
                z = ((j + 1) * v[j + 1] + j * v[j - 1]) / (2 * j + 1)
                t.append(((2 * k + 1) * z - k * last[j]) / (k + 1))
            last, v = v, t
    return B(out, EPS * np.abs(out) + PAD)


def bernstein_poly(d):
    M = []

    def raise1(row, a=F(1), b=F(1)):
        n = len(row)
        return [
            ((n - k) * a * x + k * b * y) / n for k, (x, y) in enumerate(zip(row + [F(0)], [F(0)] + row))
        ]

    for i in range(32):
        a = F(i - 16, 16)
        b = a + F(1, 16)
        p = [[F(1)], [a, b]]
        for k in range(1, d - 1):
            t = raise1(p[-1], a, b)
            u = raise1(raise1(p[-2]))
            p.append([((2 * k + 1) * x - k * y) / (k + 1) for x, y in zip(t, u)])
        for r in range(d):
            while len(p[r]) < d:
                p[r] = raise1(p[r])
        M.extend(zip(*p))
    return asrat(M)


class Forms:
    """Exact-polynomial Fourier--Legendre operators with outward ball bounds."""

    def __init__(self, N=41, K=9, d=17):
        self.N = N
        self.K = K
        self.d = d
        self.tail_shift = d + 2
        self.alpha = wave()
        self.n = N + 3
        self.dim = N + 2 * K * (N - 1)
        n = self.n
        J = np.arange(n)
        u = np.sqrt(2 * J + 1.0)
        self.root = B(u, u * EPS)
        P = np.zeros((n, n))
        for i in range(1, n - 1):
            x = F(1, 2 * (2 * i + 1))
            P[i + 1, i] = float(x)
            P[i - 1, i] = -float(x)
        self.P = B(P, np.abs(P) * EPS + PAD)
        self.inj = B(np.eye(n)) * self.root[None, :]
        self.I = self.P @ self.inj
        self.II = self.P @ self.I
        self.gaunt = gaunt(d, n)
        self.bern = bernstein_poly(d)
        self.measure = B(1 / (2 * J + 1.0), EPS / (2 * J + 1.0))
        self.mass = B(np.diag(self.measure.c), np.diag(self.measure.r))
        self.coord = self.mult(B(np.eye(d)[:, 1] * 0.5))

        self.ids = {0: np.arange(N)}
        self.fields = {0: (self.I[:, 1 : N + 1], B(np.zeros((n, N))))}
        self.l = [B(np.zeros((N, N)))]
        self.g = [self.gram(self.fields[0][0])]
        self.diff = [B(np.eye(N))]
        self.proj = [B(np.eye(N))]
        self.zeta = B(np.array([1j**i for i in range(N - 1)])) * exactroot(F(1, 2))
        for k in range(1, K + 1):
            a = self.alpha * k
            ids = N + np.arange((2 * k - 2) * (N - 1), 2 * k * (N - 1))
            self.ids[k] = self.ids[-k] = ids
            X = self.extend(self.I)
            Y = self.extend(self.II) * (-1j) * a
            self.fields[k] = (X, Y)
            self.fields[-k] = (X.conj, Y.conj)
            xg = self.gram(X) * 2
            yg = self.gram(Y) * 2
            self.g.append(xg + yg)
            L = (X.H @ (self.coord @ X) + Y.H @ (self.coord @ Y)) * (1j) * a + X.H @ (self.mass @ Y)
            self.l.append(2 * L.re)
            E = B(np.eye(len(ids)))
            self.diff.append(E + a * a * (2 * xg + yg))
            self.proj.append(E + a * a * (4 * self.gram(X, N) + 2 * self.gram(Y, N - 1)))

    def extend(self, H):
        u = H[:, 2 : self.N + 1] * self.zeta[None, :]
        return hcat(u, 1j * u)

    def mult(self, c):
        a = self.gaunt @ c[: self.d]
        return B(a.c.reshape(self.n, self.n), a.r.reshape(self.n, self.n))

    def gram(self, X, j=None):
        Y = X[:j, :]
        return (Y.H @ (Y * self.measure[:j, None])).re

    def coeffs(self, k, c):
        t = c * self.zeta[: len(c.c)]
        a = self.alpha * k
        ids = np.arange(2, 2 + len(c.c))
        H = self.inj[:, ids] @ t
        X = self.I[:, ids] @ t
        Y = self.II[:, ids] @ t
        return 1j * a * X, 0.5 * (H + a * a * Y)

    def mono(self, x):
        check(np.max(mag(x.c[self.d :]), initial=0.0) == 0.0, "polynomial degree exceeds H.d")
        return self.bern @ x[: self.d]

    def sup(self, x):
        y = self.mono(x)
        return B(float(np.max(np.sqrt(y.c.real**2 + y.c.imag**2) + y.r)) * (1 + 1.0e-10) + 1.0e-12)

    def stress(self, k, c):
        f, g = self.coeffs(k, c)
        bound = max(self.sup(f + 1j * g).c, self.sup(f - 1j * g).c)
        u = self.mult(f)
        v = self.mult(g)
        Re = blank(self.dim + 1)
        Im = blank(self.dim + 1)
        for i in range(-self.K, self.K - k + 1):
            j = i + k
            x, y = self.fields[i]
            X, Y = self.fields[j]
            h = X.H @ (u @ x + v @ y) + Y.H @ (v @ x - u @ y)
            patch(Re, self.ids[j], self.ids[i], 2 * h.re)
            patch(Im, self.ids[j], self.ids[i], -2 * h.im)
        return Re.sym(), Im.sym(), B(bound)

    def stress_k0(self, v0_full):
        Vp = self.inj[:, 1 : self.N + 1] @ v0_full
        bound = self.sup(Vp) * 0.5
        T = self.mult(Vp)
        S0 = blank(self.dim)
        for k in range(1, self.K + 1):
            X, Y = self.fields[k]
            blk = (2 * (X.H @ (T @ Y)).re).sym()
            patch(S0, self.ids[k], self.ids[k], blk)
        return S0.sym(), bound


def loss(H, j):
    return (1 + (H.alpha * H.alpha) * (H.K**2) * rational(F(1, (2 * j - 3) * (2 * j + 1)))) * rational(
        F(1, (2 * j - 1) * (2 * j + 3))
    )


def pd_factor_rowsum(X, r_rowsum, margins=(2.0**-15, 2.0**-18, 2.0**-21, 2.0**-24, 2.0**-28, 2.0**-32)):
    n = len(X)
    check(n <= 1024 and np.all(np.isfinite(X)), "pd shape/finite")
    check(np.all(np.isfinite(r_rowsum)) and np.all(r_rowsum >= 0))
    r_rowsum = r_rowsum * (1.0 + 1.0e-9) + 1.0e-100
    for margin in margins:
        try:
            L = np.linalg.cholesky(X - margin * np.eye(n))
        except np.linalg.LinAlgError:
            continue
        res = X - L @ L.T
        res.flat[:: n + 1] -= margin
        ares = np.abs(res)
        err = float(np.max(r_rowsum + np.sum(np.maximum(ares, ares.T), axis=1)))
        err += (4 * EPS * n) * float(np.sum(L**2)) + EPS * float(np.max(np.sum(np.abs(X), axis=1)))
        err_u = err * 1.000001 + 1.0e-100
        if err_u < margin:
            return L, float(np.nextafter(margin - err_u, -np.inf))
    raise ArithmeticError("pd certification failed")


def pd_factor(A, margins=(2.0**-15, 2.0**-18, 2.0**-21, 2.0**-24, 2.0**-28, 2.0**-32)):
    X = A.c
    n = len(X)
    check(n <= 1024 and np.all(np.isfinite(X)), "pd shape/finite")
    r_sym = np.maximum(A.r, A.r.T)
    return pd_factor_rowsum(X, np.sum(r_sym, axis=1), margins=margins)


def pd(A):
    _, gamma = pd_factor(A)
    return gamma


def component(H, p, im):
    n = H.N
    if p == 0:
        return H.ids[0]
    return H.ids[p][(n - 1) * im : (n - 1) * (im + 1)]


def build_H_in(H, modes):
    """Build exact representation of the inner quadratic form I = ||u||^2 + sum eta_a |a_a|^2 on Forms H."""
    H_in = blank(H.dim)
    for k in range(H.K + 1):
        ix = H.ids[k]
        patch(H_in, ix, ix, H.g[k])
    for md in modes:
        p = int(md["k"])
        eta = F(md["eta"])
        check(-1 < eta < 0 and 0 <= p <= min(H.K, 3), "H_in mode spec")
        ix = H.ids[p]
        G = H.g[p]
        co = vec(md["coeff"])
        if p == 0:
            check(len(co.c) <= (H.d - 1) // 2, "H_in k0 deg")
            v = sparse(H.N, np.arange(1, 2 * len(co.c), 2), co)
            mom = G @ v
            patch(H_in, ix, ix, rational(eta) * outer(mom, mom))
        else:
            check(len(co.c) <= H.d - 4, "H_in kp deg")
            for ph in (0, 1):
                v = sparse(len(ix), ph * (H.N - 1) + np.arange(len(co.c)), co)
                mom = G @ v
                patch(H_in, ix, ix, rational(eta) * outer(mom, mom))
    return H_in


class Stage:
    """Outer absorbing stage at Reynolds number R (with r=0 form E and r=R pencil A)."""

    def __init__(self, H, R_val, prev, row):
        self.H = H
        self.R = R_val
        d = H.dim
        N = H.N
        b, s, w, u, v, j, l, Fij = row
        max_w = (H.d - 1) // 2
        max_uv = H.d - 4
        check(len(w) <= max_w and len(u) <= max_uv and len(v) <= max_uv and N >= 30 and H.K >= 6, "Stage deg")
        check(b > 2**14 and s > 0, "Stage b,s")
        self.b = b = scalar(b)
        self.s = s = scalar(s)
        self.delta = B(0.0)
        self.w = w = sparse(N, np.arange(1, 2 * len(w), 2), vec(w))
        self.m = {1: scalar(j), 2: scalar(l)}
        self.v = {}
        self.norm = {}
        self.Wp = H.inj[:, 1 : N + 1] @ w
        self.bound = {0: H.sup(B(np.eye(H.n)[:, 0]) - self.Wp), 1: B(0.0), 2: B(0.0)}
        T = H.mult(self.Wp)
        z = B(np.eye(d + 1)[d])
        ell = {5: z}
        self.A = {k: blank(d + 1) for k in (1, 3, 4, 5)}
        self.E = blank(d + 1)
        self.S = blank(d + 1)
        for k, ix in H.ids.items():
            if k < 0:
                continue
            G = H.g[k]
            D = H.proj[k]
            L = H.l[k]
            A = D - (s * 0.5) * G
            C = L.sym()
            if k:
                X, Y = H.fields[k]
                C = C - (2 * (X.H @ (T @ Y)).re).sym()
            P = G
            if k in (1, 2):
                i = 2 * k - 1
                co = vec(u if k == 1 else v)
                m = self.m[k]
                active = bool(np.any(co.c))
                check((active and prev is not None and m.c > 0) or (not active and m.c == 0), "active/m")
                if active:
                    rt, it, self.bound[k] = H.stress(k, co)
                    self.A[i] = rt * (R_val * m)
                    if k == 2:
                        self.A[i + 1] = it * (R_val * m)
                for ii in (0, 1):
                    a = sparse(len(ix), ii * (N - 1) + np.arange(len(co.c)), co)
                    self.v[i + ii] = a
                    h = G @ a
                    self.norm[i + ii] = a @ h
                    check(self.norm[i + ii].upper() < 1.0, "mode norm < 1")
                    if active:
                        ap = prev.v[i + ii]
                        cross = h @ ap
                        e = a @ h + cross * cross * (1 - prev.norm[i + ii]).reciprocal()
                        check((m * m - prev.b * prev.b * e).lower() > 0.0, "moment cap")
                        if i + ii != 2:
                            ell[i + ii] = scatter(h * m.reciprocal(), d + 1, ix)
                    A = A - outer(h, H.diff[k] @ a - s * 0.5 * h).sym()
                    C = C - outer(h, L.H @ a).sym()
                    if i + ii == 2:
                        A = A + PHASE * outer(h, h)
                    P = P - outer(h, h)
            patch(self.E, ix, ix, A)
            patch(self.A[5], ix, ix, A + R_val * C)
            patch(self.S, ix, ix, P * 0.5)
        gw = H.g[0] @ w
        ww = w @ gw
        hz = scatter(w - s * gw, d + 1, H.ids[0])
        goal = b - 2.0**-23
        shift = outer(z, hz).sym() + outer(z, z) * (s * 0.5 * (goal * goal - ww))
        self.E = self.E + shift
        self.A[5] = self.A[5] + shift
        self.S = (
            self.S + outer(z, scatter(gw, d + 1, H.ids[0])).sym() + outer(z, z) * (0.5 * (ww - b * b))
        )
        self.target = self.S + outer(z, z) * (0.5 * (b * b - goal * goal))
        self.prev = prev.S if prev is not None else None
        self.ell = ell
        for ij, terms in Fij.items():
            i, j_idx = map(int, ij)
            check(i in ell and j_idx in ell, "Fij keys")
            arr = np.zeros(d + 1)
            for k_code, t_vals in terms:
                if k_code == 99:
                    check(len(t_vals) == 1)
                    arr[d] = scalar(t_vals[0], scale_exp=30).c
                else:
                    ix = component(H, abs(k_code), int(k_code < 0))
                    check(len(t_vals) <= min(len(ix), 10) and abs(k_code) <= 4)
                    arr[ix[: len(t_vals)]] = vec(t_vals, scale_exp=30).c
            f = B(arr)
            self.A[i] = self.A[i] + outer(f, ell[j_idx]).sym()
            self.A[j_idx] = self.A[j_idx] - outer(f, ell[i]).sym()


def direct_entry(stage, H_in, radius):
    d = stage.H.dim
    target = blank(d + 1)
    block = H_in * 0.5
    target.c[:d, :d], target.r[:d, :d] = block.c, block.r
    value = rational(-radius * radius / 2)
    target.c[d, d], target.r[d, d] = value.c, value.r
    change = (stage.target - target) * stage.s
    stage.E = stage.E + change
    stage.A[5] = stage.A[5] + change
    stage.target = target


def reduce_form(Q, M, r, rho, c1, c2):
    """Exact horizontal and vertical tail deduction (with exact signed predecessor mass term)."""
    H = Q.H
    n = H.N
    k = H.K
    diff_sr = Q.s - rho
    c0_h = (diff_sr + r * Q.bound[0]) * 0.5 + Q.delta
    c0_v = (diff_sr.abs_upper_ball() + r * Q.bound[0]) * 0.5 + Q.delta
    c = c1 + c2
    check((H.alpha * H.alpha * (k + 1) ** 2 - c0_h - 2 * c).lower() > 0, "horiz tail")
    a = M.sym()
    a.r = a.r.copy()
    for i, t in [(k, c), (k - 1, c2)]:
        patch(a, H.ids[i], H.ids[i], -t * H.g[i])
    C = c0_v + 3 * c
    j = n + 1 - H.tail_shift
    tail = loss(H, n + 1)
    p = C * C * tail * loss(H, j) * (1 - C * tail).reciprocal()
    shell = np.where(np.r_[np.arange(1, n + 1), np.tile(np.arange(2, n + 1), 2 * k)] >= j)[0]
    minus = a[shell, shell] - p
    a.c[shell, shell] = minus.c
    a.r[shell, shell] = minus.r
    g = np.ones(H.dim + 1)
    g[-1] = 5.0
    return a * B(g[:, None] * g[None, :])


CORNERS = tuple(itertools.product((0, 1), repeat=3))
CUBIC_GRID = tuple(itertools.product(range(4), repeat=3))
TO_BERNSTEIN = np.array([[6, 0, 0, 0], [-5, 18, -9, 2], [2, -9, 18, -5], [0, 0, 0, 6]], dtype=object)
WEIGHTS = [
    [(i if a else 3 - i) * (j if b else 3 - j) * (k if c else 3 - k) for i, j, k in CUBIC_GRID]
    for a, b, c in CORNERS
]


def check_moment_cover(lower_bounds):
    minima = []
    def visit(lo, hi, depth):
        div = 2**depth
        if sum(max(0, l, -h) ** 2 for l, h in zip(lo, hi)) > div**2:
            return 1
        corners = [tuple(F(h if b else l, div) for b, l, h in zip(bits, lo, hi)) for bits in CORNERS]
        if all(v in lower_bounds for v in corners):
            sites = np.array(
                [
                    [3 * l + i * (h - l) for l, h, i in zip(lo, hi, ijk)] + [3 * div]
                    for ijk in CUBIC_GRID
                ],
                dtype=object,
            )
            samples = np.zeros(64, dtype=object)
            for v, weights in zip(corners, WEIGHTS):
                values = np.sum((sites @ lower_bounds[v]) * sites, axis=1)
                samples += np.array(weights, dtype=object) * values
            check(all(type(v) is int for v in samples))
            coefficients = samples.reshape(4, 4, 4)
            for axis in range(3):
                coefficients = np.moveaxis(
                    np.tensordot(TO_BERNSTEIN, coefficients, axes=(1, axis)), 0, axis
                )
            least = min(coefficients.flat)
            if least > 0:
                # Recover the actual lower bound from the scaled integer coefficients.
                minima.append(F(least, (3 * div)**2 * 27 * Y_SCALE * 6**3))
                return 1
        check(depth < 12, "bernstein depth exceeded")
        mid = [l + h for l, h in zip(lo, hi)]
        return sum(
            visit(
                [m if b else 2 * l for b, m, l in zip(bits, mid, lo)],
                [2 * h if b else m for b, m, h in zip(bits, mid, hi)],
                depth + 1,
            )
            for bits in CORNERS
        )

    leaves = visit([0, -1, 0], [1, 1, 1], 0)
    check(min(minima) > 0, "nonpositive uniform lower bound")
    print(f"Bernstein floor {min(minima)} on {len(minima)} boxes", file=sys.stderr)
    return leaves


def solve_lower_blocked(L, RHS, bs=64):
    n = L.shape[0]
    Z = RHS.copy()
    for i in range(0, n, bs):
        i2 = min(n, i + bs)
        Z[i:i2] = np.linalg.solve(L[i:i2, i:i2], Z[i:i2])
        if i2 < n:
            Z[i2:] -= L[i2:, i:i2] @ Z[i:i2]
    return Z


def certify_nodes_on_tier(stage, prev, tier_nodes, bounds, retry, mu=200.0):
    """Certify a subset of vertices on a single truncation tier, writing exact integer Y_int into `bounds`.
    Separating vertex certification from check_moment_cover ensures:
      - One global coordinate uniqueness check across all tiers (F6)
      - Sequential tier streaming with bounded memory (F7)
      - Each vertex certifies M_v(z) >= ell(z)^T Y_v ell(z) on the full infinite-dimensional Hilbert space V!
    """
    H = stage.H
    d = H.dim
    n = H.N
    k_max = H.K
    T4_rows = [stage.ell[1], stage.ell[3], stage.ell[4], stage.ell[5]]
    T4 = B(np.stack([v.c for v in T4_rows]), np.stack([v.r for v in T4_rows]))
    scale = np.ones(d + 1)
    scale[-1] = 5.0
    T4 = T4 * B(scale)
    T4H = T4.H
    mu_I4 = B(mu * np.eye(4))
    mu_TtT = (T4H @ T4) * B(mu)

    g2 = B(scale[:, None] * scale[None, :])
    A5_s = (stage.A[5].sym() * g2 + mu_TtT).sym()
    A1_s = (stage.A[1].sym() * g2).sym()
    A3_s = (stage.A[3].sym() * g2).sym()
    A4_s = (stage.A[4].sym() * g2).sym()
    Sp_s = (prev.S.sym() * g2).sym()
    G_s = (stage.target.sym() * g2).sym()

    def rowsums(M):
        r_sym = np.maximum(M.r, M.r.T)
        a_sym = np.abs(M.c)
        return M.c, np.sum(r_sym, axis=1), np.sum(a_sym, axis=1), np.sum(a_sym + r_sym, axis=1)

    A5_c, A5_rs, A5_as, _ = rowsums(A5_s)
    A1_c, A1_rs, A1_as, A1_ars = rowsums(A1_s)
    A3_c, A3_rs, A3_as, A3_ars = rowsums(A3_s)
    A4_c, A4_rs, A4_as, A4_ars = rowsums(A4_s)
    Sp_c, Sp_rs, Sp_as, Sp_ars = rowsums(Sp_s)
    G_c, G_rs, G_as, G_ars = rowsums(G_s)

    j_sh = n + 1 - H.tail_shift
    tail_val = loss(H, n + 1)
    loss_j = loss(H, j_sh)
    tail_prod = tail_val * loss_j
    shell = np.where(np.r_[np.arange(1, n + 1), np.tile(np.arange(2, n + 1), 2 * k_max)] >= j_sh)[0]
    ix_K = H.ids[k_max]
    ix_Km1 = H.ids[k_max - 1]
    gK_c, gK_rs, gK_as, gK_ars = rowsums(H.g[k_max].sym())
    gKm1_c, gKm1_rs, gKm1_as, gKm1_ars = rowsums(H.g[k_max - 1].sym())
    h_cap = H.alpha * H.alpha * (k_max + 1) ** 2
    R_bnd0 = B(stage.R) * stage.bound[0]
    R_m1_b1 = stage.R * stage.m[1] * stage.bound[1]
    R_m2_b2 = stage.R * stage.m[2] * stage.bound[2]

    eps_cs = 2.0**-32
    eps_cs_b = B(1.0 + eps_cs)
    inv_eps_fac = 1.0 + 1.0 / eps_cs
    pad_row = (d + 1) * 16.0 * PAD
    K_c = np.empty_like(A5_c)

    for pt_str, rho_str, shift_str in tier_nodes:
        t = tuple(F(s) for s in pt_str)
        rho = F(rho_str)
        sh_f = F(shift_str)
        check(len(t) == 3 and t[0] >= 0 and rho >= 0 and sh_f <= 0 and t not in bounds, "node spec")
        x, y, w = map(rational, t)
        r_b = rational(rho)
        extra = -rational(sh_f)
        s_v = stage.s - extra
        check(s_v.lower() > 0, "positive rate")

        # Exact signed horizontal & vertical tail deductions (Astra Strike-1 Harvest)
        diff_sr = s_v - r_b
        c0_h = (diff_sr + R_bnd0) * 0.5 + stage.delta
        c0_v = (diff_sr.abs_upper_ball() + R_bnd0) * 0.5 + stage.delta
        c1 = R_m1_b1 * x
        c2 = R_m2_b2 * exactroot(t[1] ** 2 + t[2] ** 2)
        c_tot = c1 + c2
        check((h_cap - c0_h - 2 * c_tot).lower() > 0, "horiz tail")
        C_val = c0_v + 3 * c_tot
        p_val = C_val * C_val * tail_prod * (1 - C_val * tail_val).reciprocal()

        xc, yc, wc, rc = float(x.c), float(y.c), float(w.c), float(r_b.c)
        ax, ay, aw, ar = abs(xc), abs(yc), abs(wc), abs(rc)
        np.copyto(K_c, A5_c)
        if xc != 0.0:
            K_c += xc * A1_c
        if yc != 0.0:
            K_c += yc * A3_c
        if wc != 0.0:
            K_c += wc * A4_c
        if rc != 0.0:
            K_c += rc * Sp_c
        ec = float(extra.c)
        if ec != 0.0:
            K_c += ec * G_c
        K_rs = (
            A5_rs
            + ax * A1_rs
            + float(x.r) * A1_ars
            + ay * A3_rs
            + float(y.r) * A3_ars
            + aw * A4_rs
            + float(w.r) * A4_ars
            + ar * Sp_rs
            + float(r_b.r) * Sp_ars
            + abs(ec) * G_rs
            + float(extra.r) * G_ars
            + (12.0 * EPS) * (A5_as + ax * A1_as + ay * A3_as + aw * A4_as + ar * Sp_as + abs(ec) * G_as)
        ) * (1.0 + 16.0 * EPS) + pad_row

        ct_c, ct_r = float(c_tot.c), float(c_tot.r)
        c2_c, c2_r = float(c2.c), float(c2.r)
        K_c[np.ix_(ix_K, ix_K)] -= ct_c * gK_c
        K_rs[ix_K] += (ct_c * gK_rs + ct_r * gK_ars + (3.0 * EPS) * ct_c * gK_as) * (
            1.0 + 8.0 * EPS
        ) + EPS * np.sum(np.abs(K_c[ix_K]), axis=1)
        K_c[np.ix_(ix_Km1, ix_Km1)] -= c2_c * gKm1_c
        K_rs[ix_Km1] += (c2_c * gKm1_rs + c2_r * gKm1_ars + (3.0 * EPS) * c2_c * gKm1_as) * (
            1.0 + 8.0 * EPS
        ) + EPS * np.sum(np.abs(K_c[ix_Km1]), axis=1)

        p_c, p_r = float(p_val.c), float(p_val.r)
        K_c[shell, shell] -= p_c
        K_rs[shell] += (p_r + EPS * (np.abs(K_c[shell, shell]) + abs(p_c))) * (1.0 + 4.0 * EPS) + PAD

        try:
            L, gamma = pd_factor_rowsum(K_c, K_rs, margins=(2.0**-16, 2.0**-18, 2.0**-20, 2.0**-22))
        except ArithmeticError:
            if retry is None:
                print("Final tier failed at", t, file=sys.stderr)
                raise
            retry.append((pt_str, rho_str, shift_str))
            continue
        Z = solve_lower_blocked(L, T4H.c, bs=64)
        E_ball = T4H - B(L) @ B(Z)
        E_abs = np.abs(E_ball.c) + E_ball.r
        e_E_sq = float(np.sum(E_abs * E_abs)) * (1.0 + 1.0e-10) + 1.0e-100

        S_ball = B(Z).H @ B(Z)
        S_c = 0.5 * (S_ball.c + S_ball.c.T)
        W_cand = np.linalg.inv(S_c) * (1.0 / (1.0 + 4.0 * eps_cs))
        Y_cand = 0.5 * (W_cand + W_cand.T) - mu * np.eye(4)
        Y_int = np.array([[round(float(val) * Y_SCALE) for val in row] for row in Y_cand], dtype=object)
        for i in range(4):
            for j_i in range(i + 1, 4):
                Y_int[j_i, i] = Y_int[i, j_i]
        check(all(abs(v) < 2**53 for row in Y_int for v in row), "Y_int float64 exactness")

        W_ball = B(np.array(Y_int, dtype=float) * (2.0**-28)) + mu_I4
        pd_factor(W_ball, margins=(2.0**-10, 2.0**-15, 2.0**-20, 2.0**-25))
        pd_factor(
            W_ball - eps_cs_b * (W_ball @ S_ball @ W_ball),
            margins=(2.0**-24, 2.0**-28, 2.0**-32, 2.0**-36, 2.0**-40),
        )
        W_abs = np.abs(W_ball.c) + W_ball.r
        W_fro_u = float(np.sqrt(np.sum(W_abs * W_abs))) * (1.0 + 1.0e-10)
        check(inv_eps_fac * e_E_sq * W_fro_u < gamma, "Schur residual check failed")

        bounds[t] = Y_int


def close_tails_basin(H, R_val, matrix, harmonic, charge, delta_eff, factors=None):
    if factors is None:
        factors = [F(1)] * 5
    dmin, dh = min(factors), factors[-1]
    c0 = B(R_val * 0.5) + rational(delta_eff)
    global_charge = charge * rational(1 / dmin)
    tail_charge = charge * rational(1 / dh)
    if harmonic == 0:
        check(
            (H.alpha * H.alpha * (H.K + 1) ** 2 - c0 - tail_charge).lower() > 0, "basin k=0 horiz tail"
        )
        lowered = matrix.sym()
        lowered.r = lowered.r.copy()
        C = c0 + global_charge
    else:
        check(
            (H.alpha * H.alpha * (H.K + 1) ** 2 - c0 - 2 * tail_charge).lower() > 0, "basin horiz tail"
        )
        lowered = matrix.sym()
        lowered.r = lowered.r.copy()
        for k in range(H.K - harmonic + 1, H.K + 1):
            patch(lowered, H.ids[k], H.ids[k], -charge * H.g[k])
        C = c0 + 3 * global_charge
    first = H.N + 1 - H.tail_shift
    tail = loss(H, H.N + 1)
    cost = C * C * tail * loss(H, first) * (1 - C * tail).reciprocal()
    degrees = np.r_[np.arange(1, H.N + 1), np.tile(np.arange(2, H.N + 1), 2 * H.K)]
    shell = np.where(degrees >= first)[0]
    weights = np.concatenate([np.full(len(H.ids[k]), float(factors[min(k, 4)])) for k in range(H.K + 1)])
    diagonals = lowered[shell, shell] - cost * asrat(weights[shell])
    lowered.c[shell, shell] = diagonals.c
    lowered.r[shell, shell] = diagonals.r
    return lowered


def basin_identities_spec(modes, K, N, id_deg):
    m = len(modes)
    check(id_deg == 13 and 2 * id_deg <= N and K >= 6)
    n0 = 2 * id_deg
    nk = min(id_deg, N - 1)
    specs = []
    for a in range(m):
        pa = modes[a]["k"]
        if pa >= 1:
            for j in range(0, n0, 2):
                specs.append([(a, F(1), a, 1, 0, 0, j)])
    for a in range(m):
        pa = modes[a]["k"]
        ea = F(modes[a]["eta"])
        for b in range(a + 1, m):
            pb = modes[b]["k"]
            eb = F(modes[b]["eta"])
            if pa == 0 and pb == 0:
                for j in range(1, n0, 2):
                    specs.append([(a, F(1) / ea, b, 0, 0, 0, j), (b, F(-1) / eb, a, 0, 0, 0, j)])
            elif pa == 0 and pb >= 1:
                for j in range(nk):
                    specs.append(
                        [
                            (b, F(1) / eb, a, 0, pb, 0, j),
                            (a, F(-1) / ea, b, 0, pb, 0, j),
                            (a, F(-1) / ea, b, 1, pb, 1, j),
                        ]
                    )
            else:
                r = pb - pa
                if r == 0:
                    for j in range(1, n0, 2):
                        specs.append([(a, F(1) / ea, b, 0, 0, 0, j), (b, F(-1) / eb, a, 0, 0, 0, j)])
                    for j in range(0, n0, 2):
                        specs.append([(a, F(1) / ea, b, 1, 0, 0, j), (b, F(1) / eb, a, 1, 0, 0, j)])
                elif r <= K:
                    for j in range(nk):
                        specs.append(
                            [
                                (a, F(1) / ea, b, 0, r, 0, j),
                                (a, F(1) / ea, b, 1, r, 1, j),
                                (b, F(-1) / eb, a, 0, r, 0, j),
                                (b, F(1) / eb, a, 1, r, 1, j),
                            ]
                        )
                rs = pa + pb
                if rs <= K:
                    for j in range(nk):
                        specs.append(
                            [
                                (a, F(1) / ea, b, 0, rs, 0, j),
                                (a, F(1) / ea, b, 1, rs, 1, j),
                                (b, F(-1) / eb, a, 0, rs, 0, j),
                                (b, F(-1) / eb, a, 1, rs, 1, j),
                            ]
                        )
    return specs


def verify_basin(H, R_val, data):
    """Prove local decay at both endpoints with grouped cell-dependent equivariant stress identities."""
    modes = data["modes"]
    delta = F(data["delta"])
    radius = F(data["radius"])
    id_deg = int(data["id_deg"])
    check(
        radius > 0 and delta > 0 and [md["k"] for md in modes] == [0, 1, 1, 2, 2, 3, 3], "basin header"
    )
    mode_ks = [int(md["k"]) for md in modes]
    check(mode_ks == sorted(mode_ks) and all(0 <= k_m <= min(H.K, 3) for k_m in mode_ks), "mode k")
    m = len(modes)

    H_in = blank(H.dim)
    P_occ = blank(H.dim)
    B_Re = blank(H.dim)
    B_0 = blank(H.dim)
    for k in range(H.K + 1):
        ix = H.ids[k]
        patch(H_in, ix, ix, H.g[k])
        patch(B_Re, ix, ix, H.proj[k] + R_val * H.l[k].sym() - rational(delta) * H.g[k])
        patch(B_0, ix, ix, H.proj[k] - rational(delta) * H.g[k])

    moms = {}
    raw_stress = []
    sups = []
    etas = []
    ws = []
    for a, md in enumerate(modes):
        p = int(md["k"])
        eta = F(md["eta"])
        w_occ = F(md["w_occ"])
        check(-1 < eta < 0 and w_occ > 0, "mode eta/w_occ")
        etas.append(eta)
        ws.append(w_occ)
        ix = H.ids[p]
        G = H.g[p]
        if p == 0:
            co = vec(md["coeff"])
            check(len(co.c) <= (H.d - 1) // 2, "k0 deg")
            v = sparse(H.N, np.arange(1, 2 * len(co.c), 2), co)
            mom = G @ v
            moms[(a, 0)] = (ix, mom)
            patch(H_in, ix, ix, rational(eta) * outer(mom, mom))
            patch(P_occ, ix, ix, rational(w_occ) * outer(mom, mom))
            t0 = H.diff[0] @ v
            dB = rational(eta) * outer(mom, t0).sym()
            patch(B_Re, ix, ix, dB)
            patch(B_0, ix, ix, dB)
            S0, sup0 = H.stress_k0(v)
            raw_stress.append(S0)
            sups.append(sup0)
        else:
            co = vec(md["coeff"])
            check(len(co.c) <= H.d - 4 and p <= H.K, "kp deg")
            for ph in (0, 1):
                v = sparse(len(ix), ph * (H.N - 1) + np.arange(len(co.c)), co)
                mom = G @ v
                moms[(a, ph)] = (ix, mom)
                patch(H_in, ix, ix, rational(eta) * outer(mom, mom))
                patch(P_occ, ix, ix, rational(w_occ) * outer(mom, mom))
                tRe = H.diff[p] @ v + R_val * (H.l[p].H @ v)
                t0 = H.diff[p] @ v
                patch(B_Re, ix, ix, rational(eta) * outer(mom, tRe).sym())
                patch(B_0, ix, ix, rational(eta) * outer(mom, t0).sym())
            re_m, _, sup_p = H.stress(p, co)
            raw_stress.append(re_m[:-1, :-1])
            sups.append(sup_p)

    for k in range(min(H.K, 3) + 1):
        ix = H.ids[k]
        pd(H_in[np.ix_(ix, ix)] - P_occ[np.ix_(ix, ix)])

    pd(close_tails_basin(H, 0, B_0, 1, B(0.0), delta))
    pd(close_tails_basin(H, R_val, B_Re, 1, B(0.0), delta))

    specs = basin_identities_spec(modes, H.K, H.N, id_deg)
    thetas = data["thetas"]
    check(isinstance(thetas, list) and len(thetas) >= 1, "basin thetas")
    for th in thetas:
        check(len(th) == len(specs) and all(type(v) is int and abs(v) < 2**53 for v in th), "theta len/int")

    # Group cells by theta_idx to stream corrected stress matrices one group at a time (F7 memory hygiene)
    cells_by_g = {}
    low = F(0)
    cell_bounds = []
    for ci, cell in enumerate(data["cells"]):
        high = F(cell["high"])
        check(low < high <= 1, "cell ordering")
        g_idx = int(cell.get("theta_idx", 0))
        check(0 <= g_idx < len(thetas), "theta_idx range")
        cell_bounds.append((ci, low, high, g_idx, cell))
        cells_by_g.setdefault(g_idx, []).append((ci, low, high, cell))
        low = high
    check(low == 1, "occupation cover")

    max_budget = F(0)
    n_checks = 0
    for g_idx, group_cells in cells_by_g.items():
        corr = [blank(H.dim) for _ in range(m)]
        for coeff_int, terms in zip(thetas[g_idx], specs):
            if coeff_int == 0:
                continue
            for target, sc_rat, mom_a, mom_ph, fk, fph, fj in terms:
                ix_m, mom_v = moms[(mom_a, mom_ph)]
                col_idx = H.ids[fk][fph * (H.N - 1) + fj] if fk >= 1 else H.ids[0][fj]
                val = mom_v * rational(sc_rat * F(coeff_int, ID_SCALE))
                patch(corr[target], ix_m, np.array([col_idx]), B(val.c[:, None], val.r[:, None]))
        stress_g = [(raw_stress[a] + corr[a].sym()).sym() for a in range(m)]
        del corr

        for _ci, lo_c, hi_c, cell in group_cells:
            alphas = [F(x) for x in cell["alpha"]]
            sigmas = [F(x) for x in cell["sigma"]]
            check(len(alphas) == m and len(sigmas) == m, "cell dims")
            check(all(a >= 0 for a in alphas) and all(s > 0 for s in sigmas), "cell signs")
            shares = [[F(d) for d in row] for row in cell["share"]]
            check(len(shares) == m and all(len(v) == 5 and min(v) > 0 for v in shares), "cell shares")
            for j in range(5):
                lhs = (
                    (R_val * radius) ** 2
                    * hi_c
                    * sum((etas[a] * sigmas[a] * shares[a][j]) ** 2 / ws[a] for a in range(m))
                )
                check(type(lhs) is F and lhs < 1, "harmonic budget")
                max_budget = max(max_budget, lhs)
            occupation = rational(lo_c) * H_in - P_occ
            for a in range(m):
                p = mode_ks[a]
                al = alphas[a]
                inv = rational(1 / sigmas[a])
                factors = shares[a]
                base = rational(al) * occupation
                base.r = base.r.copy()
                for k in range(H.K + 1):
                    ix = H.ids[k]
                    patch(base, ix, ix, rational(factors[min(k, 4)]) * B_Re[np.ix_(ix, ix)])
                for sign in (1, -1) if p == 0 else (1,):
                    test = base + sign * inv * stress_g[a]
                    pd(
                        close_tails_basin(
                            H, R_val, test, p, inv * sups[a], delta + al * lo_c / min(factors), factors
                        )
                    )
                    n_checks += 1
        del stress_g
    print(f"Harmonic budget <= {1 + max_budget * 10**9 // 1}/1000000000", file=sys.stderr)
    return n_checks


def verify_all(data):
    t0 = time.time()
    check(np.finfo(np.float64).eps == 2.0**-52)
    check(data["R"] == 526, "unexpected reference data")
    R = F(34471937, 65536)
    check(R > data["R"] and F.from_float(float(R)) == R, "endpoint")
    check(F.from_float(float(R) * 0.5) == R / 2, "half endpoint")
    basin = data["basin"]
    # 1. Verify inner local basin on Forms(41, 9, 17) (and immediately release large basin matrices!)
    H_basin = Forms(41, 9, 17)
    n_in = verify_basin(H_basin, R, basin)
    del H_basin
    print(f"Local region {basin['radius']} ({n_in} stress inequalities) {time.time() - t0:.2f}s", file=sys.stderr, flush=True)

    # 2. Prebuild the 3 compact Forms tiers (no stage matrices cached across stages -> F7 low memory!)
    forms_tiers = [Forms(*spec) for spec in TIERS]
    chain = data["chain"]
    n_stages = len(chain)
    check(n_stages >= 4, "chain length")
    radius_f = F(basin["radius"])
    zero_b = B(0.0)
    count = 0
    tier_counts = [0, 0, 0]

    for idx, spec in enumerate(chain, 1):
        is_last = (idx == n_stages)
        prev_row = chain[idx - 2]["row"] if idx >= 2 else None
        # Use the largest tier for stages 1 and 2.
        if idx == 1:
            H_use = forms_tiers[2]
            st = Stage(H_use, R, None, spec["row"])
            pd(reduce_form(st, st.E, zero_b, zero_b, zero_b, zero_b))
            check(spec["row"][5:7] == [0, 0], "stage 1 zero moments")
            pd(reduce_form(st, st.A[5], B(R), zero_b, zero_b, zero_b))
            del st
        elif idx == 2:
            H_use = forms_tiers[2]
            st_prev = Stage(H_use, R, None, prev_row)
            st = Stage(H_use, R, st_prev, spec["row"])
            pd(reduce_form(st, st.E, zero_b, zero_b, zero_b, zero_b))
            check(spec["row"][6] == 0 and len(spec["rhos"]) == 2, "stage 2 spec")
            for x, rho in zip((0, 1), spec["rhos"]):
                check(F(rho) >= 0)
                rb = rational(F(rho))
                mat = st.A[5] + st.A[1] * x + st_prev.S * rb
                charge = R * st.m[1] * st.bound[1] * x
                pd(reduce_form(st, mat, B(R), rb, charge, zero_b))
            del st, st_prev
        else:
            # 3D stage (absorbing for idx < n_stages, direct_entry for idx == n_stages):
            # Stream one tier at a time, certify vertices into common `bounds`, check cover ONCE!
            # Group nodes by tier tag (default 0 if 3-tuple, else 4th element in {0, 1, 2})
            by_tier = {0: [], 1: [], 2: []}
            for nd in spec["nodes"]:
                if len(nd) == 4:
                    pt_s, rho_s, sh_s, t_id = nd
                    check(t_id in (0, 1, 2), "tier id")
                else:
                    pt_s, rho_s, sh_s = nd
                    t_id = 0
                by_tier[t_id].append((pt_s, rho_s, sh_s))

            bounds = {}
            diff_checked = False
            for t_id in (0, 1, 2):
                tnodes = by_tier[t_id]
                if not tnodes and (diff_checked or t_id < 2):
                    continue
                H_t = forms_tiers[t_id]
                # Rebuild the predecessor on this tier, keeping only its input moments.
                st_prev_light = _stage_prev_summary(H_t, chain[idx - 3]["row"]) if idx >= 3 else None
                st_prev = Stage(H_t, R, st_prev_light, prev_row)
                st = Stage(H_t, R, st_prev, spec["row"])
                if is_last:
                    H_in_t = build_H_in(H_t, basin["modes"])
                    direct_entry(st, H_in_t, radius_f)
                    del H_in_t
                if not diff_checked:
                    pd(reduce_form(st, st.E, zero_b, zero_b, zero_b, zero_b))
                    diff_checked = True
                if tnodes:
                    before = len(bounds)
                    retry = by_tier.get(t_id + 1)
                    certify_nodes_on_tier(st, st_prev, tnodes, bounds, retry)
                    accepted = len(bounds) - before
                    tier_counts[t_id] += accepted
                    print(f"Stage {idx}, tier {t_id}: {accepted}/{len(tnodes)} accepted", file=sys.stderr)
                del st, st_prev, st_prev_light
            check(diff_checked, "diffusion check missing")
            check(len(bounds) == len(spec["nodes"]), "incomplete tier transfer")
            leaves = check_moment_cover(bounds)
            count += len(bounds)
            print(
                f"Stage {idx} ({'direct_entry' if is_last else 'absorb'}): {len(bounds)} nodes, {leaves} leaves ({time.time() - t0:.2f}s)",
                file=sys.stderr,
                flush=True,
            )
            del bounds
        print(f"Stage {idx} verified ({time.time() - t0:.2f}s)", file=sys.stderr, flush=True)
    print(f"Total {count} nodes verified (tiers={tier_counts}) in {time.time() - t0:.2f}s", file=sys.stderr, flush=True)
    return R


class _PrevSummary:
    """Lightweight container holding only (b, v, norm, S=None) of stage j-2 needed when instantiating stage j-1."""

    def __init__(self, H, row):
        b, _s, _w, u, v, _j, _l, _Fij = row
        self.b = scalar(b)
        self.v = {}
        self.norm = {}
        self.S = None
        N = H.N
        for k in (1, 2):
            i = 2 * k - 1
            co = vec(u if k == 1 else v)
            ix = H.ids[k]
            G = H.g[k]
            for ii in (0, 1):
                a = sparse(len(ix), ii * (N - 1) + np.arange(len(co.c)), co)
                self.v[i + ii] = a
                self.norm[i + ii] = a @ (G @ a)


def _stage_prev_summary(H, row):
    return _PrevSummary(H, row)


PAYLOAD = """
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
d8YpAAHr0AKsohBF4s7NscRn+wIAAAAABFla
"""

if __name__ == "__main__":
    data = json.loads(lzma.decompress(base64.b64decode(PAYLOAD)))
    result = verify_all(data)
    print(json.dumps({"interval": ["0", str(F(1, result))]}))
