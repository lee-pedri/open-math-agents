"""A lower bound for unit-distance planar Gilbert percolation.

Modified by lee-pedri under Apache-2.0 from hrfueinade-pixel #330368,
commit 9562eb48aa2dda011aa3298370fcfc75e8d546f7. Refine polar
integration and check a higher intensity using Codex (gpt-6).

Adapted under Apache-2.0 from Cameron-Lyons #334341 at
83d34e183e36130b7698771d31e023298fe5d3e2. This revision uses a
rebalanced rank-one terminal envelope and checked integer square roots
in terminal angle bounds, plus a within-grid triple-overlap refinement. Heuristic FFT uses binary32 only to propose
the witness; exact modular verification uses streamed integer residues.
Prepared with AI assistance.

Modified under Apache-2.0 from hrfueinade-pixel #330368 at
bf1caac999b1b5b5c6129ed6e8688985f9bf9226. Use the preceding
regular-step discount, retain the turn in the replacement lens
and optimize annular angle bounds. Trade some of the mark discount
for a stronger penalty on shortcuts using a convex envelope. Check the
proposed costs against integer weights. Charge every shortcut disk
at the receiver and integrate the terminal discount in annular layers.
OpenAI Codex, gpt-6.3-astra.

Prior version by hrfueinade-pixel:
Modified under Apache-2.0 from magnusbjorklof #324844, revision
8f077912a414e03af5a9dfab724bbe1cbd90e9d4. This version verifies a
joint two-length envelope, integrates its superlevel areas over the
replacement lens, and tests a higher intensity. Prepared using Codex.

Adapted by magnusbjorklof under Apache-2.0 from cngilliland #308395 at
4ea6f41a17af1e102dd61389d81c4f9b5d8f1267. Finer length, angle and
radial grids, orthogonal perturbation bound, compact direction tables,
reachable-state restriction, and larger moduli for the exact sums.

Changes by cngilliland: bound the expected stopped exploration
frontier using a radius-sensitive repayment for a blocked vertex.
Based on cngilliland #308189 (Apache-2.0).
Earlier changes by cngilliland: charge a terminal chord only for extensions
outside a specified earlier disk. Bound the remaining angles by annular
integration, maximizing over one common chord distance.
Use one common uncovered area for all levels of the terminal cost. Based on rongou
#295846 at f7a5827f001481de297e951a7bdc6b67891cdd80.
Adapted under Apache-2.0 from 7fff-zip #294350 at
836a5b9a82318c9d370fe6df2bd671126a71e927 and earlier work in
#292853, #286568, #284633 and #283349. Changes by rongou add
a joint charge for older hits, a length-dependent cap on the
terminal cost, clipped sectors, 512 angle bins and memory reductions.
See README.md for the proof and provenance.
"""

import json
import base64
import zlib
import os
import sys
import time
from fractions import Fraction

for name in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ[name] = "1"
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")
if np.dtype(int).itemsize != 8:
    raise RuntimeError("Use the specified 64-bit NumPy environment.")
start = time.monotonic()


def log(*args):
    print(round(time.monotonic() - start, 2), *args, file=sys.stderr, flush=True)


def lower_bound():
    # The angles for the two consecutive turns are indexed by L and M.
    # The lengths for the two most recent steps use F and N.
    N, F, L, M, R, U = 800, 200, 512, 2048, 400, 6400
    LAM, DEN = 89934, 100000
    D, K = 12000, 7700
    AT, AD = 490, 1000
    CS, CQ, CD = 510, 510, 7000
    assert 0 < CS == CQ and 2 * CQ < CD and CD == 7 * AD
    assert 7 * CS == CD - 7 * AT and 0 < 2 * AT <= AD
    assert 9 * CS <= CD and 2 * AT > AD * 3 // 4
    T, S = 65536, 10**9
    P0, P1 = 3141592653, 3141592654
    G, E = 100000, 1000000
    P, Q, R3 = 643073, 649217, 658433
    Z = 2 * N * N * M * K * DEN * S // (LAM * P1)
    BATCH = 8
    assert (N, F, L, M, R, U, T) == (800, 200, 512, 2048, 400, 6400, 65536)
    assert 0 < LAM * 1000 <= DEN * 900
    assert 4 * (64 * N) ** 2 * (S // 1000) < 2**63
    assert 4 * R**2 * (4 * N) ** 2 * (S // 1000) < 2**63
    assert T * (4 * N) ** 2 * (G * LAM * P1 // (DEN * S) + 1) < 2**63
    assert K * D * (E + 32) < 2**63
    assert N % F == M % L == T % (2 * L) == 0 and L & (L - 1) == 0
    assert F % 10 == R % 10 == 0 and M == 4 * L
    assert N >= L and M >= 2 * L and L >= 64
    assert 2 * N * N * M * K * D < P * Q * R3
    assert 9 * (F * R // 10) ** 2 * (S + 12) < 2**63
    assert U % R == U % F == 0 and (4 * U**2) * (S // 1000) < 2**63
    assert 6 * T * U**2 * (G * LAM * P0 // (DEN * S)) < 2**63
    assert S * DEN % G == 0
    assert (2 * P1 + S + 32) * LAM < 2**63
    assert K * (E + 32) ** 2 < 2**63
    assert D * Z < 2**63

    def ix(n):
        return np.arange(n, dtype=np.int64)

    def ceildiv(x, den):
        return -((-x) // den)

    def cosine(i, d):
        """Approximate S*cos(pi*i/d) for indices in [0,d]. Error <= 12."""
        x = P0 * np.minimum(i, d - i) // d
        y = S
        for j in range(20, 0, -2):
            y = S - (y * x // (S * j)) * x // (S * (j - 1))
        return np.where(2 * i <= d, y, -y)

    COS = cosine(ix(T + 1), T)
    LO = np.minimum.accumulate(COS - 12)
    HI = np.maximum.accumulate((COS + 12)[::-1])[::-1]

    def arclo(x, y):
        """Lower bound, in pi/T units, on acos(clip(x/y)) for y>0."""
        j = (
            np.searchsorted(-LO, -(ceildiv(x * (S // 1000), y) * 1000), side="right")
            - 1
        )
        return np.where(x <= -y, T, np.maximum(0, j))

    def funcs():
        """Upper bounds at scale E for e, exp(-t) and the maximum of h_c."""
        ts = ix(2 * G + 1)
        scale = 10**11
        y = scale
        for j in range(20, 1, -1):
            y = scale - y * ts // (j * G)
        ep = scale - y * ts // G
        weight = ceildiv(y + 12, scale // E)
        void = ceildiv(ep + 12, scale // E)
        # h_c(t) = e(t) - exp(-t) - (1-exp(-t)) * CQ/CD.
        tax = (
            np.maximum.accumulate(
                ceildiv(y - ep + 24 - ((scale - ep - 12) * CQ) // CD, scale // E)
            )
            + 12
        )
        return weight, void, tax

    AVERAGE, VOID, TAX = funcs()
    EXP_UP = VOID[ix(len(AVERAGE)) * AT // AD]
    WEIGHT = np.maximum(AVERAGE, EXP_UP)

    def audit_scalar_tables():
        """Independent outward integer Taylor checks, not the nested series."""
        q = 10**24

        def ceiling(a, b):
            return -(-a // b)

        def atan_bounds(d):
            lo = hi = 0
            for j in range(32):
                den = (2*j+1) * d**(2*j+1)
                a, b = q//den, ceiling(q, den)
                if j % 2:
                    lo -= b
                    hi -= a
                else:
                    lo += a
                    hi += b
            return lo, hi + ceiling(q, 65*d**65)

        l5, h5 = atan_bounds(5)
        l239, h239 = atan_bounds(239)
        pi_lo, pi_hi = 16*l5-4*h239, 16*h5-4*l239
        assert P0*(q//S) < pi_lo <= pi_hi < P1*(q//S)

        # Each interval uses exact positive-term bounds. The alternating
        # series remainder is bracketed by the first omitted term.
        for i in range(T//2+1):
            x0 = pi_lo*i//T
            x1 = ceiling(pi_hi*i, T)
            lo = hi = term_lo = term_hi = q
            for j in range(1, 13):
                den = q*q*(2*j-1)*(2*j)
                term_lo = term_lo*x0*x0//den
                term_hi = ceiling(term_hi*x1*x1, den)
                if j % 2:
                    lo -= term_hi
                    hi -= term_lo
                else:
                    lo += term_lo
                    hi += term_hi
            lo -= ceiling(term_hi*x1*x1, q*q*25*26)
            s = q//S
            assert (int(COS[i])-12)*s <= lo <= hi <= (int(COS[i])+12)*s
            assert int(LO[i])*s <= lo <= hi <= int(HI[i])*s
            # Reflection, including the single midpoint.
            if i != T-i:
                assert (int(COS[T-i])-12)*s <= -hi <= -lo <= (int(COS[T-i])+12)*s
                assert int(LO[T-i])*s <= -hi <= -lo <= int(HI[T-i])*s
            else:
                assert lo <= 0 <= hi

        unit = q//E
        for i in range(2*G+1):
            x = q*i//G
            assert x*G == q*i
            el = eh = vl = vh = etl = eth = vtl = vth = q
            for j in range(1, 29):
                etl = etl*x//(q*(j+1))
                eth = ceiling(eth*x, q*(j+1))
                vtl = vtl*x//(q*j)
                vth = ceiling(vth*x, q*j)
                if j % 2:
                    el -= eth
                    eh -= etl
                    vl -= vth
                    vh -= vtl
                else:
                    el += etl
                    eh += eth
                    vl += vtl
                    vh += vth
            el -= ceiling(eth*x, q*30)
            vl -= ceiling(vth*x, q*29)
            assert (int(AVERAGE[i])-2)*unit <= el <= eh <= int(AVERAGE[i])*unit
            assert (int(VOID[i])-2)*unit <= vl <= vh <= int(VOID[i])*unit
            # h_c=e-(1-c)exp(-t)-c; use upper e and lower exp.
            assert int(TAX[i])*unit*CD >= CD*eh-(CD-CQ)*vl-CQ*q

        # The first-hit combinatorial bound is unchanged by replacing each
        # inter-hit gap >= 3 by 3; avoid relying on the prose case split.
        total = 0
        def count_patterns(h):
            nonlocal total
            independent = 0
            last = -2
            for j in h:
                if j-last >= 2:
                    independent += 1
                    last = j
            if independent > 5:
                return
            total += 1
            u = int(2 in h)
            m = sum(j >= 3 for j in h)
            assert 7*AT*u + CQ*m <= CD
            if len(h) < 10:
                for gap in (1, 2, 3):
                    count_patterns(h + (h[-1]+gap,))
        count_patterns((0,))
        assert total == 1562
        log("independent scalar audit", T+1, 2*G+1, "hit patterns", total)

    audit_scalar_tables()


    def lens(t, den):
        """Lower/upper bounds on G * lambda * lens(t/den), 1 <= t/den <= 2."""

        def area(j, pi, pad):
            return 2 * j * pi // T - COS[np.abs(T // 2 - 2 * j)] + pad

        p = arclo(t, 2 * den)
        q = T - arclo(-t, 2 * den)
        lower = np.maximum(0, area(p, P0, -12))
        upper = area(q, P1, 13)
        return lower * LAM // (S * DEN // G), ceildiv(upper * LAM, S * DEN // G)

    def hinge(h, w, delta):
        """Sum w*(h-x)_+ on the row-specific shifted grid x=j*T/L+delta."""
        step = T // L
        t = np.maximum(0, h - delta)
        i, a = t // step, t % step
        width = 2 * L + 2
        j = (i + ix(R)[:, None] * width).ravel()
        hist = np.bincount(j, (w * (step - a)).ravel(), minlength=R*width)
        hist += np.bincount(j+1, (w * a).ravel(), minlength=R*width)
        hist = hist.astype(np.int64).reshape(R, width)
        c = np.cumsum(hist[:, ::-1], axis=1)
        return np.cumsum(c, axis=1)[:, ::-1][:, 2 : L + 1]

    def kernels():
        """K times the regular kernel. Zero encodes a forced terminal chord."""
        # u in [i/U,(i+1)/U]. r and a enter through opposite inequalities.
        r = R + ix(R)[:, None] + 1
        u = ix(U)[None, :]

        def cap(i):
            num = (r * r - R * R) * (U//R)**2 + i * i
            den = 2 * r * i * (U//R)
            return arclo(num, np.maximum(1, den))

        p = np.minimum(cap(u), cap(u + 1))
        p[:, 0] = 0
        a = ix(F)[:, None]
        q = arclo(
            (F * F - a * a) * (U//F)**2 - u * u, np.maximum(1, 2 * a * u * (U//F))
        )
        q[:, 0] = q[0, :] = 0
        # A retained sector in row j has radius at least max(1,1+j/R-.005).
        # Outward rounding of 35/r in angle units pi/T gives the extra allowance
        # beyond one whole bin for the two half-widths.

        delta = ceildiv(70000, np.maximum(2000, 1990 + 5 * ix(R)[:, None]))
        step = T // L
        high = (ix(L - 1) + 1) * step + delta
        loangle = np.maximum(0, (ix(L + 1) - 1) * step - delta)
        ca = HI[loangle]
        rad = 4096
        xlo, xhi = lens(rad + ix(rad + 1), rad)
        assert xhi.max() < 111000
        penalty = VOID[xlo * CS // CD]
        assert K < 65536
        table = np.empty((F, R, L + 1), dtype=np.uint16)
        other=np.zeros(table.shape,dtype=np.uint16)
        cuts = (rad + ix(rad + 1)) ** 2 * (S * (F * R // 10) ** 2 // rad**2)
        # For t<=1 use a separate exact squared-distance comparison.
        w = 2 * u + 1
        for i in range(F):
            h = p + q[i]
            coef = np.empty((R, L + 1), dtype=np.int64)
            a = hinge(h, w, delta) - hinge(np.abs(p - q[i]), w, delta)
            a += np.sum(w * (h - 2 * T), axis=1)[:, None] + high * U**2
            coef[:, :-2] = a + hinge(2 * T - h, w, delta)
            # The last two upper angles are clipped to pi.
            coef[:, -2:] = 2 * np.sum(w * np.maximum(0, h - T), axis=1)[:, None]
            assert np.all(coef >= 0)
            # Round G*lambda*pi down, then apply polar area weights.
            x = coef * (G * LAM * P0 // (DEN * S)) // (2 * T * U**2)

            def dist(j):
                return S * ((j * (R // 10)) ** 2 + ((F // 10) * r) ** 2) + 2 * j * (R // 10) * (F // 10) * r * ca

            d2 = np.maximum(dist(i), dist(i + 1))
            k = np.minimum(rad, np.searchsorted(cuts, d2))
            assert 0 <= x.min() <= x.max() < 111000
            val = ceildiv(K * WEIGHT[x] * penalty[k], E * E)
            val = np.minimum(K, val)
            depth=(S*(F*R//10)**2//(UU*UU))*ix(UU+1)**2
            other[i] = np.where(d2<=S*(F*R//10)**2,phi[np.minimum(UU,np.searchsorted(depth,d2))],0)
            table[i] = np.where(d2 <= S * (F * R // 10) ** 2, 0, val)
        return table,other

    partial = []

    def boundary(b):
        # Enclose the angular fraction of each sector in which r>1.
        div = 64
        length = N * div
        sub = ix(length) + 1
        t = (b + 1) * div
        theta = T - arclo(t * t + sub * sub - length * length, 2 * t * sub)
        assert np.all(theta[1:] >= theta[:-1])
        assert np.all((theta >= 0) & (theta <= T))
        last = theta[div - 1 :: div]
        unit = T // M
        high = ceildiv(last, unit)
        start = np.r_[0, last[:-1] // unit]
        widths = high - start
        row = np.repeat(ix(N), widths)
        column = (
            start[row] + ix(len(row)) - np.repeat(np.cumsum(widths) - widths, widths)
        )
        j = div * row[:, None] + ix(div)
        angle = np.clip(theta[j] - column[:, None] * unit, 0, unit)
        weights = ceildiv(((2 * j + 1) * angle).sum(axis=1), div * div * unit)
        assert np.all((0 <= column) & (column < M))
        assert np.all((0 < weights) & (weights <= 2 * row + 1))
        partial.append((row * M + column, weights))
        return high[:, None]

    divisions = 16
    grouping = 10
    def cost_table(v):
        """Integrate the actual supersolution and the preceding void discount."""
        table = np.empty(v.shape, dtype=np.uint16)
        assert D < 65536 and v.min() > 0 and v.max() <= D
        pen = VOID[lens(F + ix(F) + 1, F)[0] * CS // CD]
        assert 0 < pen.min() <= pen.max() <= E + 1
        for i in range(F):
            table[i] = np.minimum(D, ceildiv(v[i].astype(np.int64) * pen[i], E))
        for view, axis in ((table[:, ::-1, :], 1), (table[::-1, :, :], 0)):
            np.maximum.accumulate(view, axis=axis, out=view)

        # At fixed gamma and ratio s/r the turn is determined. Round
        # gamma down and use sufficient integer tests for every turn cut.
        B = 8192
        bins = v.shape[1]
        turncut = np.empty((B + 1, 256), dtype=np.int64)
        def sine(j):
            return COS[np.abs(T // 2 - j * (T // L))]
        for h in range(256):
            low = h
            J = np.arange(low + 1, bins, dtype=np.int64)
            assert np.all(sine(J) > 12)
            cuts = ceildiv(B * (sine(J - low) + 12), sine(J) - 12)
            turncut[:, h] = low + np.searchsorted(
                np.maximum.accumulate(cuts), ix(B + 1), side="right"
            )
        assert turncut.min() == 0 and turncut.max() < bins
        unit = 2*N
        assert unit % R == unit % F == 0 and T % 512 == 0
        u = ix(unit)[:,None]
        step = T//512
        angles = ix(256)[None,:]*step
        cosine_hi = HI[angles]
        cut = S * (ix(F+1)*(unit//F))**2
        assert 10*unit**2*S < 2**63
        factor = ceildiv(G*LAM*P1,DEN*S)
        assert T*unit**2*factor < 2**63
        left = 100 * ix(1110)
        slope = np.empty(len(left), dtype=np.int64)
        slope[0] = ceildiv((7*AT-CQ)*E, CD)
        slope[1:] = ceildiv(G*TAX[left[1:]], left[1:])
        # For each left endpoint enclose the active branch of the
        # convex maximum. If undecided take the larger derivative bound.
        fast = ceildiv((7*AT-CQ) * EXP_UP[left], CD)
        slow = slope
        both = np.maximum(fast, slow)
        e_low = AVERAGE[left] - 2
        a_low = VOID[ceildiv(left * AT, AD)] - 2
        slope = np.where(a_low > AVERAGE[left], fast,
                         np.where(e_low > EXP_UP[left], slow, both))
        slope = np.minimum(slope, ceildiv((7*AT-CQ)*E, CD))
        right = left + 100
        result = []
        full = lens(R+ix(R+1),R)[1]
        for j in range(R):
            r = unit+j*(unit//R)
            half = T-arclo(-(r*r+u*u-unit*unit),2*r*(u+1))
            half = np.minimum(half,T//2)
            area = np.clip(half-angles,0,step)*(2*u+1)
            b2 = S*(r-u-1)**2 + 2*r*u*(S-np.minimum(S,cosine_hi))
            idx = np.clip(np.searchsorted(cut,b2,side="left")-1,0,F-1)
            turn = turncut[B*u[:, 0]//(r+unit//R)]
            values = table[idx,turn,u//2]
            hist = np.zeros(D+1,dtype=np.int64)
            np.add.at(hist,values,area)
            # y[k] bounds intensity with weight >= k+1 in ascending order.
            y = ceildiv(np.cumsum(hist[:0:-1])[::-1]*factor,T*unit**2)
            y = np.minimum(y,full[j])
            tails = np.r_[np.cumsum(y[::-1])[::-1],0]
            split = np.searchsorted(-y,-right,side="right")
            mass = right*split+tails[split]
            peak = np.maximum.accumulate(mass*slope)
            result.append(ceildiv(K*peak[grouping-1::grouping], E*D*G))
        return np.array(result,dtype=np.int64)

    UU=50
    phi=np.zeros(UU+1,dtype=np.int64)
    # At a terminal chord, |P-B|<=1. The possible alternative B' in
    # D_A intersect D_C cannot be in D_P. Bound the missing common lens
    # once per d,r cell and angle, in polar coordinates about A.
    def amounts():
        V = 800
        H = 512
        assert V % R == 0 and T % H == 0
        rr = (R + 1 + ix(R)[:, None]) * (V//R)
        l = ix(V)[None, :]

        def half(z):
            return arclo(rr*rr + z*z - V*V, np.maximum(1,2*rr*z))
        arc = np.minimum(half(l), half(l+1))
        assert np.all(arc[:,0] == 0) and 0 <= arc.min() <= arc.max() <= T//2
        step = T//H
        w = 2*l+1

        def sum_hinges(h):
            # Split the mass at h between adjacent angular grid nodes.
            i, a = np.divmod(h, step)
            width = H+2
            ix0 = (i + width*ix(R)[:,None]).ravel()
            x = np.bincount(ix0, (w*(step-a)).ravel(), minlength=width*R)
            x += np.bincount(ix0+1,(w*a).ravel(),minlength=width*R)
            z = np.cumsum(x.astype(np.int64).reshape(R,width)[:,::-1],axis=1)
            return np.cumsum(z,axis=1)[:,::-1][:,1:H+2]

        d = R + ix(R)[:,None]
        r = R + ix(R)[None,:]
        # Angular upper bounds for |P-C| up to the indicated cut.
        # 1-cos(alpha)=(|P-C|^2-(d-r)^2)/(2*d*r).
        cuts = R + (ix(divisions)+1)*(R//divisions)
        sep = np.maximum(0,np.abs(d-r)-1)**2
        scale = 2*d*r
        alpha = T - arclo((cuts[:,None,None]**2-sep)-scale,scale)
        aa = ceildiv(alpha,step)
        full = lens(R+ix(R), R)[1]
        ans = np.empty_like(aa)
        old_ans=np.empty_like(aa)
        floors=alpha//step
        delta=alpha%step
        def derivative_mass(h):
            # f(x)=sum w[h-x]_+ has right derivative -sum_{h>x}w.
            bucket=(ceildiv(h,step)+ix(R)[:,None]*(H+2)).ravel()
            hist=np.bincount(bucket,np.broadcast_to(w,h.shape).ravel(),minlength=R*(H+2)).astype(np.int64).reshape(R,H+2)
            return np.cumsum(hist[:,::-1],axis=1)[:,::-1][:,1:H+2]
        for j in range(R):
            pos = sum_hinges(arc+arc[j])
            neg = sum_hinges(np.abs(arc-arc[j]))
            old_overlap = (pos-neg)[ix(R),aa[:,j]]
            lo=floors[:,j]; hi=np.minimum(H,lo+1); frac=delta[:,j]
            mass=derivative_mass(arc+arc[j])
            poslo=pos[ix(R),lo]-frac*mass[ix(R),lo]
            negup=ceildiv((step-frac)*neg[ix(R),lo]+frac*neg[ix(R),hi],step)
            overlap=np.maximum(old_overlap,poslo-negup)
            assert overlap.min() >= 0 and np.all(overlap>=old_overlap)
            missing=overlap * (G*LAM*P0//(DEN*S)) // (2*T*V**2)
            ans[:,j]=full-missing
            old_ans[:,j]=full-old_overlap*(G*LAM*P0//(DEN*S))//(2*T*V**2)
        assert 0<=ans.min()<=ans.max()<111000
        # Can independently take running maxima over distance cuts; both
        # old and refined arrays bound monotone true limits.
        np.maximum.accumulate(ans,axis=0,out=ans)
        assert np.all(ans<=old_ans)
        improvement=old_ans-ans
        log("amounts improvement",int(improvement.max()),float(improvement.mean()),int(np.count_nonzero(improvement)),int(np.count_nonzero((old_ans+999)//1000>(ans+999)//1000)))
        return ans

    def chord_cost(cost):
        """For each b bin maximize a clipped annular integral over d=|A-P|."""
        # Polar origin A. d and r have the same grid on [1,2].
        d, r = R + ix(R)[:, None], R + ix(R)[None, :]
        # Bound the terminal integral by horizontal layers of the increasing
        # penalty exp(-c * lambda * overlap(|P-C|)). The first layer has
        # support |P-C|>1. Subsequent layers require successively larger gaps.
        assert R % divisions == 0
        levels = VOID[lens(divisions + 1 + ix(divisions), divisions)[0] * CS // CD]
        levels = np.minimum(E, np.maximum.accumulate(levels))
        assert levels[-1] == E and levels[0] > 0
        limits = amounts()
        assert 1110 % grouping == 0
        bands = np.maximum(0,ceildiv(limits,100*grouping)-1)
        layers = []
        previous = 0
        for m, level in enumerate(levels):
            current = level * cost[ix(R), bands[m]]
            weight = current - previous
            previous = current
            radius = R + m * (R // divisions)
            cover = np.minimum.reduce([
                arclo(i*i + j*j - radius*radius, 2*i*j)
                for i in (d, d+1) for j in (r, r+1)
            ])
            assert 0 <= cover.min() and cover.max() < T and weight.min() >= 0
            layers.append((weight,cover))
        w = np.empty(N, dtype=np.int64)
        wjmat=np.zeros((N,UU+1),dtype=np.int64)
        coeff = 2*r+1
        den = 2 * T * R**2 * K * DEN * S
        for i in range(N):
            def upper(z, a):
                # First minimize in z at the lower end. Then minimize
                # X + h / X for X = b*N*R on the length bin.
                h = (z*z - a*a)*N*N
                left, right = i*R, (i+1)*R
                near = np.where(h <= left*left, left, right)
                interior = (left*left < h) & (h < right*right)
                root=np.sqrt(h).astype(np.int64)
                assert np.all(root*root<=h) and np.all((root+1)*(root+1)>h)
                num = np.where(interior, 2*root*near, h + near*near)
                return T - arclo(-num, np.maximum(1, 2*z*N*near))
            theta = upper(r, R)
            for j in range(UU,0,-1):
                h=(i+1)*R//N+j*R//UU-R
                if h<0:break
                ds=d[:h+1]
                gamma = upper(ds, j*R//UU)
                avail = np.zeros((len(ds), R),np.int64)
                for weight, cover in layers:
                    cv = cover[:h+1]
                    overlap = np.maximum(0, np.minimum(np.minimum(2*theta, 2*cv), theta+cv-gamma))
                    avail += weight[:h+1] * (2*theta-overlap)
                avail = ceildiv(avail,E)
                peak = int((avail*coeff).sum(axis=1).max())
                wj=peak*D*LAM*P1//den+1
                if j==UU:w[i]=wj
                wjmat[i,j]=wj
                phi[j]=max(phi[j],ceildiv(wj*K,int(w[i])))
        np.maximum.accumulate(phi,out=phi)
        # Change the factorization, not the exact inequalities: a fixed
        # positive monotone distance template permits larger individual w_i,
        # reducing the distance multiplier for most other chord states.
        trial=np.array([1, 212, 212, 303, 379, 485, 538, 636, 757, 856, 961, 1067, 1176, 1290, 1407, 1528, 1657, 1787, 1916, 2051, 2190, 2333, 2478, 2623, 2776, 2928, 3085, 3234, 3395, 3561, 3725, 3896, 4064, 4228, 4399, 4578, 4758, 4941, 5129, 5319, 5516, 5715, 5920, 6130, 6343, 6559, 6776, 6999, 7223, 7454, 7700],dtype=np.int64)
        assert np.all(trial>0) and np.all(np.diff(trial)>=0) and trial[-1]==K
        wnew=np.maximum(w,ceildiv(K*wjmat,trial[None,:]).max(axis=1))
        phinew=np.maximum.accumulate(np.maximum(1,ceildiv(K*wjmat,wnew[:,None]).max(axis=0)))
        phinew[-1]=K
        assert np.all(wnew[:,None]*phinew[None,:]>=K*wjmat)
        assert np.all(np.diff(phinew)>=0) and np.all(wnew>=w)
        w=wnew
        phi[:]=phinew
        assert phi[-1]==K and phi[1]>0 and S*(F*R//10)**2 % (UU*UU)==0 and R%UU==0
        log("phi",phi)
        return w

    # A turn of at least 120 degrees cannot have resultant length > 1.
    STRIDE = 1368
    assert STRIDE * 3 >= 2 * M and STRIDE % 4 == 0
    # Compress only the occupied directions in each radial group.
    width = np.repeat([256, 200, 152, 128, 88], [40, 80, 80, 120, 80])
    slots_by_bin = np.flatnonzero((ix(L//2) < width[:,None]).ravel())
    assert len(slots_by_bin) < 65534
    pack = np.full((R, L//2), 65534, dtype=np.int64)
    pack.ravel()[slots_by_bin] = ix(len(slots_by_bin))
    assert np.array_equal(pack.ravel()[slots_by_bin], ix(len(slots_by_bin)))

    # Trial annular bounds. Recomputed independently from the integer v.
    # Delta-encoded upper envelope. Check every entry against the final v.
    cost_data = (
            b"c-p<)37X<46aZkd7~>LmOResn`yX@QEi5r6B*JqJ@PEMDK&$7!zkh#!e_yZX^YQq3+<)#j{kdMR)%kQh9S{1`b=|((?RUG~R)02|"
            b"O}lB=?OJ~t{aNWxy{hY~uJorgpTc}pp@u&H#c<ue$AR|Fm6hYv67HzA!@k=ajXAB2aYgxgaS`01v)pbI!)Z?~+)T&qx7zc#w(+^j"
            b"{8yU)ilv)*ItH9x9PTA>?Rt>ovs<v4meZQ$wh$>j&U`A4OtU-{zq<R?aXK`K+wY>eqEy9Pu09b5c^Ao<-Nds~(V_B@Gl^hgr5)pn"
            b"ax4!t_ver0^k;(GVx*YR3^_~$Iy*HIDoZ)g8cI9hri)5?u1K(%VTm5(?AhUFMst{VW87x_#`PM)^y(hZ&)i!_STnb3`rK%i$8vs0"
            b"c;m2$*$N%8y5}o~!;aA7YMXbZt<Xxvard8voUPDNn>ofEdJSlpb0u@m>hAYXoT-^U2UTTdtBPMT<5&02z4f~x&aYwWtJMv)*MQ?h"
            b"a5XIH>IOK|%*(2pjFd_4*o|?k=B@vXMvCS1XNWuYyZI;=zdHT-c`V|34IyH6uipfm8T%%Bxz9Zw-*9nRKF*yEKDXP3T(j0%Q?L9A"
            b"jafd$VZV#vwk>gbaqCqu8I@);$Fuw^E}V?KEMLZ*jvu+;ir|+_v%1Mp8R7bKrs0Cyq`Uv5Slv5kW)<T6*@5RUm6_|;FjZvaTz4%q"
            b"td0gh=Dc<nlXj7uoiph+3A4kxv3XaS{xjWNQ*c~VV$$v_Zq@kxC!*T{_xooVhk55UgmS7MAjfxv`5Z^4D=HDITg3H76<bu)3{GE`"
            b"1Mckx)O+XXSLmt51svSX=WupZiOupj&Rw`H*R0n=B{RwD-Z@GHZ00y+LUYZ?_1hgyeQ}%_YnO7cnY6mdvzx=Y`xc#@Tb+v9Om};o"
            b"<h<*h-|lR;%fmq;K&Z?}yRSH}|5Q9etC`&GKEm+}oHzH;X7cLho?R5@&3(1Ey7<kc3s)=`j4E8Arvq~iM^6Dh2Z=yMg*G!W*KT^V"
            b"gI82$aX*iF+^X>_G<CZv?$2N1puJ9UFlW+zt8o<?R#!|mSK_?;-Om`eaYZcbu2s~a0$g~VjN@FWcqJ2WKQWw}RmM2?dWu|7G9w0+"
            b"SPq8=?`^o(e_WQUnVcEL%wu#c=gnb-1P2X)?sh5<=LRtzYN^|)G#tLGc$|HAFq_G%OUiAr-|;uEVM8dha9G5=*@0>p-w(2JI6L%K"
            b"r;>5z>AQC$;fCO5+Dx2l=3&|;<gl9uQ>|ZAa&Vii&#m0*Oxi8v@Ef%Oj=v=F=010IjjAaNIF3xancT}`7B`E-G<Tum<w0a%2Am#N"
            b"A~`<0Fv}yk*KaI`qe?qe!?JKTG95RgKzkhA@8US_KRndN=Yiq+*U53tL?++Ny)2){;g#ew=e`08nmK2AY}(D^yemRb!yxUHTE@YB"
            b"(&zS_<63)mu7=^{kbuKCG2$Tayk^cfWg6I%a$aPvTW^MT?Pos6ck^5LwMD@B-Ia^Ve9qqQ208yFASjuXb`kg18C;Nees|@xi#@t|"
            b"+{T8A*-S2(SfI0UUc2)ObTV$=@t2dqWaQ^T7S0=0Y{}%nRC6Pf?&fbCm*}k@Dl|jWgHd#(#Bx+scvNvS^t`|v<?zc;;`l}qGz4m{"
            b"k?kOY>ki&;e}dV;WqBFBION<UW;y$l!hrLdIoB|nF*9&H)%J=??3@zMxn~u7cDOpsgCgl>`d4#m2;S<_bDVedBF3BPA|(^Y-PKlT"
            b"lXmf0r_{f{kz6o{*|e)?)s&Cir4Bh8neK)_n`t;zq~{<qx!sx7aoWXaT?A);WA2?Dl}t*z_^g}HwZZDJKo==j=RIcz{Rg{UnTfMQ"
            b"G?h%+Oo)`U98?wHf`&j@UVOc}>n-H^XXj`6ti7Dzu)T(y9ct?gTz3dK*ASSSb#${hdv<;v6yK~4{~!T5_-hNx*)h}AFp~!}28Rfa"
            b"exB(KVl+c@9+b28@&l(wqaNo5F$fjt<<%1I_fG`pPexu*sb=owH0LD(w>wx}ot8VDVXC#9os4Wzsq48}H^ABNfchLg1lW>EoJz#`"
            b"MGPY|Xb6~g^8zKB^UjWMTT6~^4#)k+_Hx4|UY&h-*!EVp=;)$2Z_KneW#ZIQ?(rPp@JHWn%nWLnsn3Zy8<}1+=PX}vbj-mc)d=Tp"
            b"rp@vNM+e;NH<q(Cj5w8r!^pJvADah74vs^`&d^X)OtZ_yd7DYA15SO-!A}_ZPc`k6m>X4ab$T;(Z!L0g_KM&tw8;ZKrzGZ}s@Rzw"
            b"+a0YAIF+31C^EOSnYO6tDXjRC!!KogE(jIcOiH^YX)w%P@k$bKe0Q~JS5+!0cMKB2YY3QjOVVJ3vw3I7Oj|Oc+b!Bl^$)*L`^Z5e"
            b"*k<l!`J%lvocArs0N3A4?gwRh&b!|EH4Gx9_=<z4?{^L_KwfvXfvHk+x`<I^1{E3uvrNUAuM01xBOEz0cWyJyU<83#B;&XN`7Z(3"
            b"?pof=rF$92>9gb25m#pAsNF%y1g=QTaf$XgTU2y!P0#U50FEkf-O?ZI2TS*If`iBmSNGM?edZv|z0Ks3sn2e48uU5$n|8w;+}Tmd"
            b"#I#$S1|PYLi%gT|bRnV5T)vkv9Bn474mp*J<1y2gOp|t1CQc`U9mH^`1+L7+g`)~&xsH@Vgfmm7$?`9bZji%%$8S`ALx4yrQ*rcs"
            b"YWiJuc2@-IuAB!d2S<@<H`C@pot(p}a`ZQoYM2hpGAXC8lYNdVG;u`+&P67TDzG|}2VWiC6vv|qtxgx{Dig=Q3E=*NMdhnB804-u"
            b"%h6QpipqCsFv`){=?|7n;OYdN|1AlA(|gfre(ZHuNV_r<=Y@)!RGLO5<>+4^xm+!$6G4AC%j?7(b_C>j?sGNl+r1p&@B##nI8?(l"
            b"S7hLHiRQ?JX3jNC*A$h5bBVwW0iST1DlZ3T=T`UiUVh{#RCqHn%fH^san80o%JMoVN52K-p;mKcMh?#ozoOq_9;i$l<lWKlKbs^+"
            b"H^iB_4<ggf4tjMu57t!%4jPc=Xw0Phk6GRKY4DlDQ1Kc<+a}n{0WJuYj!ULayDBqBn~AGiw?%T!ezEL0T%F#`MrG$*LulJN9|w^M"
            b"p~5w+O|q9G9B(FN`C8@R@EfN~u$d;ylcd2kM^omeEt7Nl_KHR90--{a5oNi`%fVzstJ8VVWZ<Yo>(9BiqYCChos+X?2Nl|IMJDcM"
            b"Lj^_^oWnM0(qNo}&4kq@N`ny&&yJ?dB;DX62a!qr2Z~CfH2BD!X*028rb>fB&Rh{LmNU1lO`VgoXU8QoRT_+QwuYrjgLm$Bw;bN?"
            b"Or+EqIe2)$P~j{u({u1QT&4kCDKfbs=)hDtIQOl^g*Fpcmo5!rxb3#e%2BA8&BQD(vU6u%ozC)fX)wjX>gwDaogEdGG7G0a^sbK_"
            b"Rp^vyFvP)q%Wmdw*W}{3s$A&oFzu?WoDCJ~KPl7T14m~Et80}6SK?;wcB`BmUlDLKP1=<?xaTW)Rzc3JZmY6z&!>A<(f!A4rYV_;"
            b"k8X$yR#yvhdUZu!?#5>aH-ywj_klBK2dirYI2|fxGfkFP5*%!%S=~<M<lvnHL#2e(Z8CE7Kkm5F*_p9#m6@X<`fN5+udd9?VcuP6"
            b"Gt(bkz(JZ{F;q&kx;8t9k%^m`{^$lcJUbmK8IEp{<IUVEAr4o!&dAxPXySA)ud{RXtZ%rkD?~Wc%ujlC8ICUG;Cp4>%p6D8<Lue#"
            b")pfNL2b<X`8P0UqbD1OS1~_=4GMm|C<}l5nyPovwDgjO>0+h^CndRu-I2u(><wlS@oysO7_k0DM*~~IO$20p`uTEv-UcdCODDkMG"
            b"S67H~N14^p*`4yQ4jzp(2Q}=Vgg9&nTS@M8ZUi{GBACFe@^a7-@Fm*Ruv|yyb2ziZ>UKgLZDu3KnF?KH<+vjdcRng94$f{T$(_$@"
            b"A&yFBCBoqleYxa2x{x!WqAT=Xjx!~5Ey2OV17vwE!kNf4x4V;);!JnFbb_4T%vO{;uLL;VUg23^2d0wXFcEYOJIHaSsBC4ql`K~X"
            b"a@Xro32`upU3Ws9Nd#R~)?yrNW+lP#1?YNK0vtYP8m<%M^x3td+;x?k<9~}3IVHs5>~Iw2GAFs?XsTVya-}GDQG(p<-U)I#Ft@VY"
            b"N|q}`xswv(On2>MxmJ?9-)kw(%<T7@lHuS5?nfX}EN3EfC&}IKtt?jwayk!`6bFfLlI3<n9A3>OBE{z_QBERKEcf$smgV+>oX)#e"
            b"ma9d%yAtKjvRo(1{cL2pl`K~Xa*yXlNpg>)Ag3$zPL^BCa-}FIQ^G8FmgPEGZX?P)8d<Is<)i|WxRWIJeC<U!vA`s5CCKUST8MID"
            b"fr;E%mOIFDTUoA=<w{ZRp+vc>EO(OS_Oe_n%dKR&LX`VaqTE%MJBo6zPL|uqa*ZrkigHgS$%&?&=B~2bQI^}wavNE$k>x5`PKk04"
            b"S?(swon^U$EVq;8HnLnJ%hj@6A<F#~)znLtldWOuF3VkIxsxn+l;t{EPPRfT*$S;%Sx&YgsFf@y+kaFg%ayX+|ND0HF8"
    )
    delta_cost = np.frombuffer(zlib.decompress(base64.b85decode(cost_data)),dtype=np.uint8)
    cost = np.cumsum(delta_cost.reshape(R, 1110//grouping),axis=1,dtype=np.int64) + 1

    def bins():
        """Upper radius bin, midpoint direction bin and clipped terminal cost."""
        assert S * N * N % (R * R) == 0
        cuts = (R + ix(R + 1)) ** 2 * (S * N * N // (R * R))
        up = cosine(ix(M), M) + 12
        co = cosine(2 * ix(M) + 1, 2 * M)
        si = cosine(np.abs(M - 2 * ix(M) - 1), 2 * M)
        angle = (ix(L // 2 - 1) + 1) * (T // L)
        tan = COS[T // 2 - angle] * E // COS[angle]
        assert np.all(np.diff(tan) > 0) and np.all(si > 0)
        assert cost.shape == (R,1110//grouping) and np.all(np.diff(cost,axis=1)>=0)
        assert 0 <= cost.min() <= cost.max() <= K
        s = ix(N)[:, None]
        turn_x, turn_y = (2 * s + 1) * co, (2 * s + 1) * si
        w = chord_cost(cost)
        index = []
        for b in range(N):
            d2 = S * ((b + 1) ** 2 + (s + 1) ** 2) + 2 * (b + 1) * (s + 1) * up
            a = np.minimum(R - 1, np.searchsorted(cuts[1:], d2))
            phi = np.searchsorted(
                tan, (turn_y * E) // np.maximum(1, (2 * b + 1) * S + turn_x)
            )
            last = boundary(b)
            assert 0 <= phi.min() <= phi.max() < L // 2
            outside = (d2 > cuts[0]) & (ix(M) < last)
            assert not outside[:, STRIDE:].any() and last.max() <= STRIDE
            mask = ix(STRIDE) < last
            packed = np.where(outside, pack[a, phi], 65535)[:, :STRIDE][mask]
            assert not np.any(packed == 65534)
            index.append((last.copy(), packed.astype(np.uint16)))
        assert 0 < w.min() and 2 * w.max() < D

        return index, w

    def blocks():
        for i in range(0, N, BATCH):
            yield i, min(i + BATCH, N)

    def histogram(idx, x, i, j, exact):
        """Pair the direction bins k and -k-1. Exclude the sentinel 65535."""
        h = np.zeros((j - i, R, 2 * L), np.int64 if exact else np.float64)
        w = 2 * ix(N)[:, None] + 1
        last = -1
        for b in range(i, j):
            prev = b * F // N
            if prev != last:
                if x.ndim == 1:
                    u = np.broadcast_to(w * x[:, None], (N, STRIDE)).ravel()
                else:
                    u = (w * x[prev].T.repeat(M // L, axis=1)[:, :STRIDE]).ravel()
                last = prev
            slots, num = partial[b]
            # Some b bins share u. Override the boundary weights for this
            # histogram and restore them before proceeding to the next b.
            flat = (slots // M) * STRIDE + slots % M
            saved = u[flat]
            if x.ndim == 1:
                u[flat] = num * x[slots // M]
            else:
                u[flat] = num * x[prev, (slots % M) // (M // L), slots // M]
            last_col, slots_used = idx[b]
            weights = u.reshape(N, STRIDE)[ix(STRIDE) < last_col]
            if exact:
                row = np.zeros(65536, dtype=np.int64)
                np.add.at(row, slots_used, weights)
                val = row[pack]
            else:
                val = np.bincount(slots_used, weights, minlength=65536)[pack]
            u[flat] = saved
            h[b - i, :, : L // 2] = val.reshape(R, L // 2)
        h[:, :, -L // 2 :] = h[:, :, : L // 2][:, :, ::-1]
        return h

    def mirror(k):
        return np.concatenate((k, k[..., 1:-1][..., ::-1]), axis=-1)

    def approx(k, idx, w):
        """Heuristic iteration only. Every constraint is checked on the integers."""

        def fft(x):
            out = np.empty((L + 1, F, R), dtype=np.float32)
            for i in range(0, F, 4):
                out[:, i : i + 4] = np.fft.rfft(
                    mirror(x[i : i + 4]), axis=2
                ).real.transpose(2, 0, 1)
            return out

        def op(hat, x):
            y = np.empty((F, STRIDE//4, N), dtype=np.float32)
            for i, j in blocks():
                h = histogram(idx, x, i, j, False)
                t = np.fft.rfft(h.astype(np.float32), axis=2).transpose(2, 1, 0)
                r = hat @ t.real.copy() + 1j * (hat @ t.imag.copy())
                y[:, :, i:j] = np.fft.irfft(r.transpose(1, 2, 0), axis=2)[
                    :, :, :L
                ][:, :, :STRIDE//4].transpose(0, 2, 1)
            y /= Z
            return y

        ghost = op(fft(other),w)
        normal = fft(k)
        # Coarse samples of a trial weight, used only to seed the iteration.
        # Every one of the 54,720,000 proposed entries is tested afterwards.
        seed = (
            b"c-p;~XSCGh+wNy)CNq;vCX-~6OeVc&X7;9UM3FANBS;egX@Vk1m8NtADGErh(tDHMMUV~x(u;^FMT!bY$8&EM$ED}}zw2G+d^q2K"
            b"E14(Hb=}u>kL>%!|54~NE|D%BWViCQlUt>*T39b(rtL@03a>``Xr^4ww0sxy%l}`<E&qiq`w#M`|42S`mV4Fz1L^#OEc6fZ2#{0%"
            b"8#45qO#O@e;crrWLDqUfzWNWc%zq(Kb_<Z3|0W+e%e-po?|_{0-;xD^^!`O&_>W`|$m0JXOaG7LeP^jxHGLS!$^U_@ncVb(bpJ)3"
            b"{|9ORgDmhbveXOm=fBASyZLYOl^0}{f02Fu4-$Pr{^=|M@(_@d{vXIoc=CTB&;4JJqHmd>301-CMsulK%mD6A;x)0eJV@=S*E2bL"
            b"yHn3Qo+_W2n|&uIkBo<^;`O30QMZ{v+`U8vv70<Z?W5N>1^XMPfp;oZDYGE^Pav20X?SM+=*!d{W*GM<QB~|Mk5mWhO-<e2?=<&*"
            b"Ox4b;$bOcS^v(5Sp>lW~c;;PZ1m_d#ii72e>Sy|UW<L9r)4{u)YMR-aP2@}ZCi@=;bMf-g9O@=B6v#KkPvtMwDSA({lzrXl?;+_<"
            b"nIqX+KEXHKe<i5l1*0N$f$78DPt+EN$#c{%^#Nv8@Z4B0ksg}4nq3sg9{z(tKh8z7s6EWP+*LTy0C}c5Qy*g1u><Z*&rMIxJjt$>"
            b"FX4OJza)4O`-8X`Tg24jjwT9=UF31<WPPCdx*c}sdj-?;GLf7&^YOk4{vp9N*dAhiY!H)=Tb&TZx8#B92>6}V?V!8BE1F)KVRPE#"
            b"V|}i_QE(78p7<ozfC+G)B_1Tp%I)FHziXDYpE+~9-1PE{kn>)?xDWBW!D?6&qIS$;j<GEh-z8PKhT2Sj!z^I`?o9UbrI%z9IqmZ?"
            b"zO%>;l)z+yj$NUrvIP^fllP>wS{iO%urD~nJu^K!!{oFDawW11-4*^ma)6viH)9|09h18ypDO7|^QpDl>ESWy@tJT=b07yI?a&_K"
            b"A(4J$Q(9&>^2L&0NJo_4wR^^SYcbsB)6|g6qwF_;d>v6yJ6t$YfTZc~;~(;mgeKAqWv6z)SZ@t?%6mVjI>DE(2&9S}3hWP^!cRxH"
            b"Q^Vqg_zi*~wNu7wGmX(!TgUPCr5b0x&&~z%T2{|M`%o{uZ}dH?c>Egop>SC&q%_w$8*Q!EoPf79RXVdJTL<#1EG>YA1l)@9)D31P"
            b"S45a6K9uumuNfsR+4<2Om9jE(va!6gXGwuTD2}U9hPuj3<q8V3#XseYR@Qjc5}k|gh?JR`l^q7v_4cm_Zo;M#4Pv+G7VKL7SHUm&"
            b"l*{T0{T&mxr#iYfF@<JYWap79gPXDGM5EYmbZd44e@h5S0p+T?MsIJ%>@VR=(^7b*&2w^9a2qz8XdZh&zt8UA9}0{_DfiSJdM{J4"
            b"S2#ty#VH}vHCym?2i0xDW)Ur8f6+bIBRrP0C0oI@Q~Kv-QG2&j&D)VGkogqI_Wl{cW!MDb&DayV7kiTDk}pZc6<fQfFE{JiSDp8~"
            b"OQ{;*&V;Y2e|T^L)}N>xyFqtkj{^CsR6!}K5ypPAn@zZ*JuKZda}daC{tm(JSaTv3`;KnNZilxQ1@cubVVpBZ*q*z>%T7<q+|A~F"
            b"Mf_DjpGAnL<N~?~JCnaHn9|EiuErZbn&a)4+?`&z^j8@=hw~-;N|47MMRt;%=`6M@zemWD6h+rC<Ba)*UEDq3)lBcmm^rNPK5`X3"
            b"8D1OdOXjD)j=#*06^@Gc<Y($FeU~}JF68d@YNdB&QaN$oQDg}^GTb_nO`fB=#DC*z3**FX@?rH`eUAB_t+*S#^69M^JBRTtLfWD)"
            b"heMGA(T}J^d?NQ(qMF!89;=SlyPM_hC(aBnKRAg4@?%6nPlu-CO`|btDN}@-nYfe8k*lh;Av<aNJEx~drbokUV0^WZ{ecfcY5XVR"
            b"i&#<SYc@AADtSn{ry%-$<Crzcsp4Huwa=UdQbD=|o(1P)ZxTdo1znci#4E`*(l}+2Hs2UwHFRR$%2cV$s_Z<?bAbUt5&JgMomA;H"
            b"@nZZe;f|QCRMBdJLMi8<+a0tt5XiMztNc&V{$VF_Jlc;^;|n=i_)uIg|DfK~FPYoz!EVvi;dD(P2V_<Ee}JA3^}xO8so2L1&5eRH"
            b"m6SWELtu)vgIl`kjY`LX?3-1|-wypg)Diq~IM$89xK9!{lEvh9YCpZN*~%{LUh{^hDNslam|!L0HoqXFbnEy`Zd+n!a+NepsjfZK"
            b"XPL#HD|A;Xe<qJ?94v)BjZ7dZx?OxOw==OfxlS6T)X@UQ0<(;L(5VfcF9KvO|69S=Fh4PaOwwKBE4d?yQ^{|o=}HTYH8#LpKJUEk"
            b"ok_j+{FzOH6)=ogM5gG$@txe2#O>q{(t711t)Ow-Y!AJqw|6(y1jvg1y6`&##6mJ3Jvx2@?wt^Q@;PO;*1&jdj<q$I^+LLDhWEYd"
            b"FBi<l?nI_Qa*m9j<}g7K1^J1xR~ulYtsQnv_mEd1y$HyRKOKx>$3dSFx>x)FhX|^u%eeZ3Hp8fHUAKF=&%6)Q=QEs-^M`_$!wVyI"
            b"$xGB5@ul1~csnnL)yvu<qp6kUjCa-4lyo4Q^*u(;q07S^BMEW=rNw)5TN78452ZWG32hFLA!nwWFSRr+X2*T!k%ef7up8MQZ9*Mq"
            b"igA4tE0TMpeaaf`Q+WGhdy<<5Qia>xgmgg7@FBco^jWMYbAioCv`h|^Mksx?CWdRBwfnhTY8u=o<NE^1pnF5@@T};_7{+vBck)@u"
            b"G)$4Anq=HC7uxmQTVAj99~s8?F7iX5b?7cOkicVu=-cs1{BU7|cvL>2?$oD)LU?zbS1J7skR_3kf&0Nu@I||jH>gJOHSq0=iVftJ"
            b"YGb{m8L_{Gj7QUhfs7)#fscb1!>>p7Maxjj7?Nw2m<E}2Ub&#{H)dI_9o}1=Dh}k?tdsu7Xu0s0I2r91yG_?+7xRAzu2d1!R0(eB"
            b"PkV*iAoWw4@h!~i=I?|~3|+*^5KBl2RC1Zi6*`O4<kc{jXPLe1QlR<)Kz^9T_%8;2492i#kzLS*W-~a~DzP+q85%36N6p`@ZQ%I?"
            b"kX^H){?ma|!2nh-vLTwHCNR&~Mv${-rDqDE2hD5NdZ!DdC-1ZUk>J5_`^dFuWoj6+0$TNIVS?CJ&ZrmRma;)jwcQiYE_t8hj|LBi"
            b"J49|ot5KtvHS9P1Mq!%RK`yBNqJ3@@vi8{Z-Lqb8AU!`7JRa^IxfiWZO=fn${N5)l75mEN)ce{jqnvfxe#iaQYX)S>&j!zh`$qy~"
            b"Tlku%+3WmeVXrtvZmP2SHlvw!&mQ0gQ$3&mPAYgdJSY++KcsdtcUe3UPTm&3fo@kq|HT+$NzQyXlbQ;o><_^2>=g+Exu5ZKdcsX|"
            b"(k*$d+Cdl0byhX!gxfH+C(Zdt|8MBJaEr(v(KggJ_(E2qVA7K?<)k`ZuV`Mk`a4l?RO%^^Pm!bO*l-D$$>pe-%w?8NIFNEt$k>H?"
            b"Gc#<@bzbr|L&~wfUtrF+2&0iNq7kY+e5I>=Ac;$l<x}b$y*Xs;N~e-{BvmC7_w7SILY?q7yh?O?%w#&U^ZC8P3GuMJMjfhGHJ@2?"
            b"oig6xR5j4jVx$6k7Bv4W(JZ!|rr7FyS79jh#qMeyT{6G7`Z=2S70e~Z_X!d}2Z#K4Z{jLhnVuLw$)SQKda|PW^drz($~jluz9~PD"
            b"&5+FjD>M?jA8A6aqeAh@T(89B<U(nlGFp4j$hB_R<J`ijji9Am<o&>!U>JKlvJrCTO=dcK4B9|UVwJFVUEgH(v2$SFya{9o5dx)x"
            b"-NNf}Bw8~zfj$+d`4U1Su?;w>mYy;1SWBGx-qjT2JDIiFzZpFidWIDxx{>Rthmc+^6GM~JrMb!!t)EfPN;v!6RzS|rYU<BL-B1xw"
            b"@?iK<&*<Xp2mDlFvv?5FbGtsn>;UgS>@mLXS<jHUfsVn3;b!<p#8UDK<;0tF;}YAF=cQkjYuX88mDStH_VV2E5Sbom9jp<49sdAk"
            b"_-TrdzYh7aD*2uC!*eGuusS=Y$N94SyV3UH-|#o0(_;te%kf{h<B2uNPo$a(rft$&nSOhUllJDP^2og~>;AwSMrXy2(%0g@a%U5p"
            b"k|U*hN=*A2+A?O(bP9M&fb{zhqFuv}@D|afu^;FM@yFb+iT!Z$*3dAHLc2;ryDH^v0y5}7hJFl9pfjBNE*)c89u=-6H%k4K6536D"
            b"oLR))3*YnDbMiPkC>)Orik^&7Oab;KJ|hs~MQJ`HQry^RHneX-TfPIN&wmJ>Nk=}3UINusVH@#vg;zvMKB<g>4tmWTY$x40o&uWx"
            b"6WNBoAI^&Oj-H7bOf9wz-&SZK=E{C`r`E&Jtu1yf_ayWi)^`P&kJb)f!ka|5#c-w+`xf6uXd;%8IrY3Y!Ki3mgZUjz4FU3dWH4xc"
            b"6`qNXik+i5_7%R0P*E%-N7Xah6r+~)z#i|WQuEVsNQ5`hTcJ+)&qT%8IQmHZ5l0EE7?iIlo3#E$ad_qk*G?@2)lEk{bYV!xhlA#e"
            b"(p};+xDAPKV3(Y&^npnmv^Lr;+`qhGKz@Y$8fXyOiYY{Aauao*ak$qKb&|EEQi`hG(pQ=9+6i}qR~g8L$o#-VXp560m!mG#j2Xc$"
            b";kODq#C7sCwVPhbd<;si>-_@yEQq`r_$;_59Eg;Tei&N>8^vA7V@8b1kCfBeLZiK9K@(~XB#PhxDOfDr7#~P1BTrIK8JR1RD4i@L"
            b"<tn0fN8f7p1|{$I^4zh?KMkD_nt`o^?7S8WF&0~#uPW3QtI4mbvi_T~*6QfcKrYB?;1|#v!DHcl_#xsv`3Hr?_2*A52bt(<sByxa"
            b"WLIz*Ur*5dsKCp?hoQsR#>krJme?Wsr}zU77kKCnwE9FlV=S^-IC(z0hkO#qAG{gbfh~^A1(j~0kH)XSh74s-M$}u{L1UU#-{E|h"
            b"kdbIIJOn=ln_LmPY`ip=KM_m*EUu6{scHR`(brO(uiRp(JaQB&g@@s12`*NQt{5*5zmZG+Dz1SUmR~<_46;mTom&FPpOLYs5grZq"
            b"uE)yLb-|bA5_a;DxC<tIN&SW~#wzISa;pG&6`71?ho|HBh{Cak^t<tQxyFf-$+&buo}t#)1Li`jqI1@53gmTUCi+r%IUb2tk9DJm"
            b"#XsfxB$~nQk)?dC_Rt-3pVh{B==M&r@XYDZz1QMG^zGOfdP#g0H!m?f*+R;v+*D`lwPAvdf>}Eg$RCj}(EQ<Lu$Q-tO`$i(_i^9C"
            b"{P;|2su<cy=&Fvr)v4(n1oAl2A5DbE<9`u#Vk4m^@8u38wkBsuJ(O~q&sYWCyz30|vOx1Yk=E#)PzU@tY%^`?FQA33fpniBbx~f^"
            b"LdJHObQJ97IY2H)%Ah+!Mezxs`4nA0-i7Oz_$c|FR6{Yf8~S3iDeU|6yh5PlaR`kL3|+@wBR(S!QjZyt%OtXsisV<$t4s6`%(Q*d"
            b">ElK7+68hZPz(~`OhhH?Q~jBl>`H!(uvi=?cUCJvyV!4i?4-P{pyYbU<iLfXhBb+djeZR~yr1PjL~$`ozND<z1{oEsr}kpE0+9KU"
            b"*8@F+UxxSMw?QKX=nC<=T*E}YWO*s01hixNM6<4q!o10IM<9R)*|3G@5*6Y7t(XpMC%(PVOspcOK%KilBgLI_pyV@IEBv3MJwxwe"
            b"Eh5dL&0{U;R`Hfx)5Pn^(vqb-RS)W8%<A?XQ1X(jhW;3O6yDz(Z$?xnOH;*|f^3RcgsAwZbV^ySePooeZrQL&Wj#fP1<c^SP=Bm)"
            b"M2<coe}=}om)*v%5@v}b<oDqV#LWX1<Ld)H8W2bZw}rZ5uSAIGujDc68)hBMhnd3XVlTOgT2%L&TP)VM8)*UwR}k+?%qF)}2bg{A"
            b"Mt-``L#!wh>K?6+k+SyNZQR=)>)V68g&q$T#y=$HlRK#+%prL1Y@rXhol+0Nw9By$+wZz}fZT_)fF@8J??<d84^!uvv+MzWg)mHP"
            b"2nl~i8)>`@UAY@{de(Ocw#c7DmGIAq9nk21XMSUU<i8bWKwm4O-i8)d9nSrU8v}hFMLL1%8sc+^GvpJBh!fmj(89LBsq3hOzSU@J"
            b"Va}H@mGj81=;P2k_y*!0^wa|JLY$qzlb6L+;Nn91PsVU7+u7k(PUXG5BYGdmt%NU@kFFfA!&OTZO)}Dt@?5p49y8ZkZ#dW84ym|r"
            b"7xFfGCDZ_4N&E>)t{iW`HAqxR=72sAsU!8W&{T&wqBj-Dbx2ic{x89aj*~c@FJ6|bkSLLKfjq8G(d(Nbdx=xgI{>Pii=@%%(1IEg"
            b"Q^_OLJto4%6Vc>j@d9+K0eX3u-V2<n-YFnQB7eb-unmh4RmtAe3}!XE1zPQ5aWvd`DIGO;Slz+ztAXr{90+KkcG$wmg(ya)m=bJx"
            b"zN}D0l;nrXA#IZJrp3b9o2K&qUm6|QAM{}bBMqZHW25Prut|QI7@O=ZHC75~f9c<t{p=#{_g<bmY6RX34h_$OFS?&RMO|brvZtU0"
            b"t`I+$-%(%EpBS5<ha|kbX5|m~g1)d1&myu&AN82N16|};Vq<cW^np@F3mbdP{&pJNaUQZ`1llfC9V-kv4#)1oQ}?r9@e_n@Voh07"
            b"uW5^o)>h2P`+w;zKZ))ReiE*QE5z^7{jmk~(0E&}GIZN#uqVw>+vv7=1T;S=E8rgi*|jFr5DP`N5&g+(l+4_LeR6)Hf3l&Jtvpb-"
            b">Rrsd{oUsu9Eb-O!TTTJ%ZZNUD-_235MR%YNwf#oC!jGeh8`UEtwM^z9sQ0KAl@XqQv;ZOY-hfqkSn6{A!U?S!MJNqv0rg_d2!!Y"
            b"NHKI~=nhtxXiD~^1~Y@$?tBxW7-Z2A=&F^C`{s1Jgu4gGHAr!EUg!~4oOp*ENPW(XV*B&&2<1c;w&<x^T_eky4_SBw$n{8Bba@EH"
            b"D?$4l3yppzJBIHm)DvC#ma<f9Y0%a>yRLfy$Sp_}bW@1K8xfz93#s+Ydf4N}2pz=Ia!}o+^#&Iou-m$S0J$BhgYF4=&?sk<yI^{p"
            b"WcS1L7$r87UG*nWNCoSvJ<ugU$y<@y=)O>XybrOKyg=P$9<jgkr-e1*V7a=A>07{Y5oeB@lgj&@mC)@W8}CMZMgBlNVZvN6aZflU"
            b"E|YtJKCT&Ktz74T`#O+Ikz8~^2*(=}lgQoF73Mzsi2qGEEv}V^sx@`o+-Nm}jQbe$ISmmY5iVdEq7C^4wVL@BX2>q#D{;KsL48$!"
            b"W~_rPHtbCRawzggpmt~`b~z%F<*B!s&TJ39i_l7}3MYD~?Jx#d#hjlYHyK|?WM?22s*Meetd5?D-J~DKpK%Wo*Pu@?R|adZ8wu;E"
            b"JqY?5<Ew*=2z(v99p)mr(Q2_qbhG$dT-`)j*t>$tIY^`~&}y$cpLu!Bsz#tquupg-KAHHEoDJ?A#}4A(7ix*wa+dm?HqmHg#huNd"
            b"c^nCXJ060Xu0+m855zXobK=9f_Ao~b>5jZz9imq<5tt5)@29K{kR5G9<uE1k0OrU_Y9#XxTZZR^tI4%eU&vX+*lfN7iLgHF9e)Dd"
            b"9~=-ai9d~Oj}D2|qNVs1b~WEmr~-ZYsPeg1#kd2SADKn_CkAYAM|JEvOs7}Lo3VLx%ec*5<(CMZ#3J$^psB_N;~Snu_{V^c7KO@S"
            b"=kUHnnmhw7qh>tD9R+_j78TIxM9_ZRHwTf?zM+Fym?%tEry4O0*{XbDAtqjumMR^!lyTY|V4Lm=FOO8vexXAcPUMocs3uHfwgz7m"
            b"`sdHm3Z;{lZJad+*|xh1$a#nXyW#g3O_U%TK)$wQ>+_`qNxUVkS9)rNji1cncE()~<U+(nM}R_PqB7Zv>cn(nTk+L}wD?5&RvDs|"
            b"Hg22a?V|1uFHd#(p{M?eWfKj-#e=|`J^1EANiim$Rwik64By|5TZz1c&IvunN)jE&k<?UX8ao;sS6@uS*IB8x1BGm{8@oSyd6VH4"
            b"ba5zz*CGay^QjHYCUyls38q(NNW;V05Tl57%I*po7xyg#&Ci87Uy~S0uAufZN7;igy(f$B%SF|@(7o$h5A82p<#{4F=$Ozg>=mLb"
            b"IfL2+$-WQz{9Lg=WE`&_Ha@a+XM<Z7$O#C6b`I^qVnijfGc}5t!OrHVz_$IaTvjFZ?~I{VQRn3I&2%tq6XipnVTU3<(xu8Wwb^=n"
            b"O*p$H`_yCFRHKQ-I9uKNKz2a32g0EW*oToB(7TV&XXEF%?-M(di=<&nb1gs2x|McoH~2g|Mg+D6uZHo66)hSoMVE;e=kg_zFptm4"
            b"U#SE2>LzLLb~=DNiXe3Y?Sj3-pWvgQ*?mg&WjewxS4vRC`_ci}p<5cRb;%wH?x2upAQXHS`VG4nIS^ePn@snPH{x<3xzCGBAh}EE"
            b"PmT3fD{#m4teyU;aQaG^6uCugCr5+l3$RbP-HFeW^`)e8Mjfx$G9N-Be4W+R@1bXcBg19!KO@VcZDIy}o|()x;922Fa)eY~d8{te"
            b"-vD<^$TIv(0>y&6LT_N#ptmUGR%mQQd?WiVFA0Z|{iMRmkLn;DnrfEfpBE?)+!(5YoxwX15ppqj?mjbzt;+|5waK=UsO(kS>v7*~"
            b"L_$9f?Z-kyAxNSIOntTrUq~RuAEhNq2hB51K^7W+yCcs>7*T|*Ni}8~vDNupffg^rT>3!EfI9}-)(dy&=%COsxcB1FK3gy?*f;nR"
            b"LQ=dbty6kvg^Ww)r!U;G0JJnbbPf}tr?#LzfbZTCb~8_WB<+M*SIW3$j<a*0yJHEG4;>%6hNX!HWLL<zfskBHg;zxqw(W^pZR0O<"
            b"o?YJk?u9#MhaO@ji1y@gYBDp0{fz$*^2n2aQ&wp27@W1qZs=ZqPQHRJ3I*{R!~k+GwT{`qF5|}wUBn7930-lJQOG)BcXppX_hu1r"
            b"90KGJayhk|`3~}Ey)XfkTv+{Gn{U*$?%QKr>A5>>aK}yTWugl?o!ZFkVfXNxh1p_Xxt1E&4;sBK6}Gd|FWk{7v>PMg>>t4FoW_0$"
            b"-W(#fl}kfcJY)>9ia5vJ7BAfK8o1+N<gchhm0@bZEmjvwh^G8ZIRd->n-=YCaqIo<j`CRd$n@yu*mv}q_*rN+JCX~fp-NLNAI#Vl"
            b"b}JWs?v9avyCXMNk}e&8h093@$*1C3c@;FfYG%~_)_MP5?ifjoB8O2Q!#2^7FDb~-`}e_QYGF9mkM@Y??jQr<=kE9ccJ0-%Np!Dx"
            b"L#}WFOP&=M$z9dr`eWF(Tl^PyY$HFXnlt&?N8GN&$YfoKS5By7;1}EjckIaO=1=|Yj-}uZoj%J<g!w=V2a=yirImZ?0&r5EJ52vl"
            b"*vkL6J7jWm>}?v4uVq{Fys#(P6ZWLjYM<xsP{ADqgPXt|XP>)cQLF}i51LC&{#jy0@@<KMZMLQUzW^|dj<o"
        )
        vals=np.frombuffer(zlib.decompress(base64.b85decode(seed)),dtype="<u2")
        vals=vals.reshape(11,19,21).astype(np.float32)
        def interpolate(x,n,step):
            nodes=np.r_[0:n:step,n-1]
            assert nodes.size==x.shape[0] and np.all(nodes[1:]>nodes[:-1])
            z=np.empty((n,)+x.shape[1:],np.float32)
            for j in range(n):
                m=min(j//step,len(nodes)-2)
                t=(j-nodes[m])/(nodes[m+1]-nodes[m])
                z[j]=x[m]*float(1-t)+x[m+1]*float(t)
            return z
        v=interpolate(vals.transpose(2,1,0),N,40)
        v=interpolate(v.transpose(1,0,2),STRIDE//4,20)
        v=interpolate(v.transpose(2,0,1),F,22)
        for _ in range(5):
            y = op(normal, v)
            y += ghost
            np.maximum(y, 2 * w + 1, out=y)
            rho = y.max() / D
            # The floating search only proposes integer entries.
            log(
                "search",
                rho,
                max(float((y[:, :, i:j] / v[:, :, i:j]).max()) for i, j in blocks()),
            )
            y /= rho
            v = y
        del ghost, normal
        np.ceil(v, out=v)
        np.minimum(v, D, out=v)
        v = v.astype(np.uint16)
        log("candidate range", v.min(), v.max())
        return v

    def roots(p):
        # Every power used to make a matrix or a diagonal is computed in Python.
        m=2*L
        w=pow(3,(p-1)//m,p)
        assert pow(w,L,p)==p-1 and (p-1)%m==0
        assert (m+2*R+8)*p*p < 2**51
        pw=np.array([pow(w,j,p) for j in range(m)],np.int64)
        assert int(pw.sum())%p==0
        return pw

    def centered(a,p):
        # Subtract an integer multiple of p. Both the multiplication by p
        # and the subtraction are exact on the ranges used below.
        a-=np.rint(a*(1.0/p))*p
        return a

    def plan(p,pw,n,inv=False):
        # 32 columns, 16 or 32 rows. The inverse has normalizer 1/(2L)
        # because the two halves of a length-2L spectrum have been folded.
        rows=n//32
        assert n in (L,2*L) and n==rows*32
        sign=-1 if inv else 1
        def matrix(n,d):
            a=ix(n)
            return pw[(sign*d*a[:,None]*a)%(2*L)]
        x=matrix(rows,2*L//rows)
        if inv:x=x*pow(2*L,-1,p)%p
        y=matrix(32,2*L//32)
        z=pw[(sign*(2*L//n)*ix(rows)[:,None]*ix(32))%(2*L)]
        return x.astype(np.float64),y.astype(np.float64),z.astype(np.float64)

    def transform(a,p,recipe):
        # Exact integer matrix products using binary64. See the range proof.
        x,y,z=recipe
        b=x@a.reshape(-1,x.shape[0],32)
        centered(b,p)
        b*=z
        centered(b,p)
        c=y@b.transpose(0,2,1)
        return centered(c,p).reshape(a.shape)

    def kernel_transform(k,p,pw):
        recipe=plan(p,pw,2*L)
        a=np.empty((L,F,2*R),np.int32)
        for off,part in [(0,k),(R,other)]:
            for i in range(0,F,4):
                j=min(F,i+4)
                x=mirror(part[i:j]).astype(np.float64)
                h=transform(x,p,recipe)
                assert np.all(h == np.rint(h)) and h.min()>-p and h.max()<p
                a[:,i:j,off:off+R]=h[...,:L].transpose(2,0,1).astype(np.int32)
        assert a.min()>-p and a.max()<p
        return a

    def block_residue(a,idx,w,v,p,pw,i,j,forward,back):
        # A histogram is symmetric about -1/2, so its even positions
        # determine the odd positions. Frequency L vanishes.
        b=np.empty((L,2*R,j-i),np.float64)
        t=ix(L)
        tw=pw[-t].astype(np.float64)
        neg=(-t)%L
        for off,x in [(0,v),(R,w)]:
            z=histogram(idx,x,i,j,True)[...,::2].astype(np.float64)
            centered(z,p)
            h=transform(z,p,forward)
            u=h+tw*h[...,neg]
            b[:,off:off+R,:]=centered(u,p).transpose(2,1,0)
            del z,h,u
        r=np.empty((L,F,j-i),np.float64)
        for l in range(0,L,16):
            r[l:l+16]=centered(a[l:l+16].astype(np.float64)@b[l:l+16],p)
        del b
        y=r.transpose(1,2,0).copy()
        y[...,1:]-=tw[1:]*r[:0:-1].transpose(1,2,0)
        del r
        even=transform(centered(y,p),p,back)
        del y
        z=np.empty((j-i,F,STRIDE//4),np.int64)
        for d in (0,1):
            x=even if d==0 else even[...,::-1]
            z[:,:,d::2]=x[...,:z[:,:,d::2].shape[-1]].transpose(1,0,2)
        assert z.min()>-p and z.max()<p
        z[z<0]+=p
        return z

    def spot_check(k, idx, w, v, kept):
        """Cross-check both signs directly without any transforms or grouping."""
        s, theta = ix(N)[:, None], ix(STRIDE)
        for b in (0, N // 3, 2 * N // 3, N - 1):
            end, packed = idx[b]
            expanded = np.full((N, STRIDE), 65535, dtype=np.uint16)
            expanded[ix(STRIDE) < end] = packed
            good = expanded != 65535
            r, phi = np.divmod(slots_by_bin[np.where(good, expanded, 0)], L // 2)
            next_v = v[b * F // N, theta * L // M, s]
            for a, alpha in [
                (0, 0),
                (F // 2, L // 2),
                (F - 1, 3 * L // 5),
                (F - 1, STRIDE//4 - 1),
            ]:
                total = 0
                for turn in (alpha - phi, alpha + phi + 1):
                    turn = np.minimum(np.abs(turn), 2 * L - np.abs(turn))
                    entry = k[a, r, turn]
                    weight = np.where(
                        entry == 0, other[a,r,turn].astype(np.int64) * w[s], entry.astype(np.int64) * next_v
                    )
                    area = np.broadcast_to(2 * s + 1, (N, STRIDE)).copy()
                    slots, num = partial[b]
                    area.ravel()[(slots // M)*STRIDE + slots % M] = num
                    total += int(np.sum(area * good * weight))
                assert total == kept[b][a, alpha]

    def certify(k,idx,w,v):
        assert v.shape==(F,STRIDE//4,N)
        assert np.all(v>0) and v.max()<=D and np.all(2*w<=v)
        assert k.min()>=0 and k.max()<=K and other.max()<=K
        assert np.finfo(np.float64).nmant==52
        assert np.finfo(np.float32).nmant==23
        assert N==800 and 2*L==1024 and 2*N*N*M*D<2**46
        assert P*Q<2**40 and P*Q*R3<2**59
        assert 2*N*N*M*K*D<P*Q*R3
        spots=(0,N//3,2*N//3,N-1)
        kept={}
        slack=D*Z
        # Hold 40 bits per retained entry between moduli.
        low=np.empty((N,F,STRIDE//4),np.uint32)
        high=np.empty_like(low,dtype=np.uint8)
        for p,cum in ((P,1),(Q,P),(R3,P*Q)):
            pw=roots(p)
            a=kernel_transform(k,p,pw)
            forward=plan(p,pw,L)
            back=plan(p,pw,L,True)
            inv=pow(cum,-1,p)
            log("exact transform",p)
            for i,j in blocks():
                if i%200==0:log("exact block",p,i)
                h=block_residue(a,idx,w,v,p,pw,i,j,forward,back)
                if p==P:
                    low[i:j]=h
                elif p==Q:
                    old=low[i:j].astype(np.int64)
                    z=old+P*((h-old)*inv%Q)
                    high[i:j]=z>>32
                    low[i:j]=z&0xffffffff
                    del old,z
                else:
                    old=(high[i:j].astype(np.int64)<<32)+low[i:j]
                    z=old+cum*((h-old%p)*inv%p)
                    assert np.all(z<=2*N*N*M*K*D)
                    diff=v[:,:,i:j].transpose(2,0,1).astype(np.int64)*Z-z
                    slack=min(slack,int(diff.min()))
                    assert slack>0,(i,j,slack)
                    for s in spots:
                        if i<=s<j:kept[s]=z[s-i].copy()
                    del old,z,diff
                del h
            del a
            log("residue complete",p)
        log("inequalities",v.size,"minimum integer slack",slack)
        spot_check(k,idx,w,v,kept)

    g, w = bins()
    log("bins ready")
    k,other=kernels()
    log("tax", w.min(), w.max())
    v = approx(k, g, w)
    measured=cost_table(v)
    excess=measured-cost
    log("largest cost excess", int(excess.max()))
    assert np.all(excess <= 0)
    certify(k, g, w, v)
    return Fraction(LAM, DEN)


if __name__ == "__main__":
    lo = lower_bound()
    print(json.dumps({"interval": [str(lo), "3.372"]}))
