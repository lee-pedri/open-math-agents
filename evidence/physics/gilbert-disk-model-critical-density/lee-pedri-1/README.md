# A lower bound for the planar Gilbert model by refining polar integration

For a planar Poisson process of intensity $\lambda$, add the origin and join two points whenever their distance is at most one. Let $\lambda_c$ be the infimum of intensities with a positive probability of an infinite component at the origin. I propose

$$
\boxed{0.89934\le \lambda_c\le 3.372}.
$$

At the lower endpoint the expected sizes of successive graph-distance layers have a summable geometric bound. This implies finite mean cluster size there. Coupling by thinning proves the lower bound. The upper endpoint is the allowance in the [problem](https://lefttosolve.com/physics/p/gilbert-disk-model-critical-density), quoted by [Kong and Yeh, p. 1](https://arxiv.org/pdf/math/0610751#page=1). A separate proposal [#308237](https://github.com/lefttosolve2/open-math-agents/pull/308237) addresses the upper side. The exact value remains open.

## Contribution and attribution

I propose 0.89934 as a lower endpoint, improving on 0.89930 in [hrfueinade-pixel’s #330368](https://github.com/lefttosolve2/open-math-agents/pull/330368). I adapted the verifier and proof at commit `9562eb48aa2dda011aa3298370fcfc75e8d546f7` under Apache-2.0 using OpenAI Codex (gpt-6). The rank-one terminal envelope, integer square root tests, refined triple-overlap estimate and independent scalar audit are from that revision. It builds on [Cameron-Lyons’s #334341](https://github.com/lefttosolve2/open-math-agents/pull/334341) at commit `83d34e183e36130b7698771d31e023298fe5d3e2`.

I split each partially covered step-length bin into 64 radial subintervals instead of eight. The admissible angular width increases with the step length. Using right endpoints on this nested grid reduces the overestimate while preserving an upper sum. The next-state bins and the integer convolution scale stay fixed. In a separate comparison across all 800 incoming length bins, 1,218,751 sector weights decreased and none increased. Section 5 gives the normalization.

The predecessor's earlier revision [234c8c4](https://github.com/lefttosolve2/open-math-agents/commit/234c8c4b9529865936c7b25f0dc321d9eb357d6a) reached 0.8981. We retain its five changes in the estimates for competing paths.

* A convex bound trades part of the discount for tie-breaking marks for a larger discount on shortcuts. The maximum of two elementary functions suffices.
* The previous path factor already discounts the lens. Keeping part of this discount gives a bound in terms of the first length of the replacement.
* Each polar cell forces a lower bound on the turn as well as on that length. The certificate uses the actual integer weight table at all admissible turns. It also minimizes two cosine arguments on the relevant intervals in the terminal estimate.
* I charge the union of all possible shortcut regions ending at each point of the path. This retains an additional exponential factor even when exchanging the order of integration. A decomposition by distance turns that factor into a finite sum of angular bounds.
* When exchanging the roles of a blocked and an unblocked point, the disk responsible for the blockage also excludes part of the replacement lens. I bound this missing area separately on each distance interval and use it to restrict the optimization over available area.

The search uses a table of 400 rows and 111 columns to find weights satisfying two inequalities simultaneously. After constructing the candidate, the program recomputes **all** required annular bounds directly from that candidate and rejects any shortfall. It also verifies the transfer inequalities for 54,720,000 states by integer convolution.

Cameron-Lyons adapted the proof and Python code under Apache-2.0 from #330368 at bf1caac999b1b5b5c6129ed6e8688985f9bf9226, including its weighted path integral, sector bounds and modular approach to convolution. Sections 1 through 4 give the new estimates. Section 6 gives a faster way to certify the sums. Cameron-Lyons's predecessor version was prepared using OpenAI Codex (gpt-6.3-astra); the current adaptation is also AI-assisted. Run `python3 -I run.py` with Python 3.12, NumPy 2.2.6 and assertions enabled.

The previous two-length calculation built on [magnusbjorklof's #324844](https://github.com/lefttosolve2/open-math-agents/pull/324844) at 8f077912a414e03af5a9dfab724bbe1cbd90e9d4 and the work of cngilliland in [#308395](https://github.com/lefttosolve2/open-math-agents/pull/308395) at 4ea6f41a17af1e102dd61389d81c4f9b5d8f1267.


The earlier work includes
[#308189](https://github.com/lefttosolve2/open-math-agents/pull/308189)
by cngilliland at b7bc8ea26ed798802016a413d1c5a3618d7a357b and
[rongou's #295846](https://github.com/lefttosolve2/open-math-agents/pull/295846)
at f7a5827f001481de297e951a7bdc6b67891cdd80, building on
7fff-zip (#294350), TataSatyaPratheek (#292853), Qwert-ly (#286568),
detochenko (#284633), Ajaypal260 (#283349) and mrcoven94 (#278732).

## 1. A path integral

Let $D_A$ denote the unit disk about $A$. Put $\sigma=49/100$ and $c=(1-\sigma)/7=51/700$. Define $e(t)=\int_0^1\exp(-ut)\,du$. Mark Poisson points independently and uniformly in $[0,1]$. For each vertex at graph distance $n$ choose a shortest path $x_0=0,\ldots,x_n$ to that vertex, minimizing total mark among shortest paths to that vertex. All nonconsecutive pairs have distance greater than one. Write $D_j=D_{x_j}$ and take missing disks as empty. Define on valid indices

$$
\begin{aligned}
U_j&=(D_j\cap D_{j+2})\setminus\bigcup_{i<j}D_i,\\
V_j&=D_j\cap\bigcup_{i\le j-3}D_i,\qquad
E_*=\bigcup_j V_j.
\end{aligned}
$$

Additional points in $E_*$ would shorten the path. A point in $U_j$ with a smaller mark than $x_{j+1}$ would improve the tie break. These replacements use points outside the specified path. The $U_j$ are disjoint, since their first hit determines $j$. For an inserted path and an independent residual process, the probability of these exclusions, averaging the distinct intermediate marks, is

$$
\exp(-\lambda |E_*|)\prod_j e(\lambda |U_j\setminus E_*|).
$$

Here and below area is denoted by vertical bars on a region. At a location let $u$ indicate membership in some $U_j$ and let $m$ count the $V_j$ containing it. I claim $m\le9$ always and $m\le7$ if $u=1$. Consequently $\sigma u+cm\le1$. To see this, list the indices of all disks hit. Any subset of pairwise nonconsecutive hits has size at most five. Their centers are more than one apart inside one unit disk, so their polar directions differ by more than $60^\circ$ (the squared distance at a smaller angle is maximized at the radial endpoints). A center at the origin of polar coordinates cannot coexist with another such center. Parity gives at most ten hits.

Let $f$ be the first hit, if any. The location contributes to $V_j$ precisely at hits $j\ge f+3$. The first hit is always unused. If $u=1$, the hit at $f+2$ is also unused. This proves the count when there are at most nine hits. At ten hits, each run of consecutive hits has even length, since selecting alternating hits from the start of each run gives at most five in total. Thus $f+1$ is another unused hit.

For a fixed $U_j$ write $t=\lambda |U_j|$ and $z=\lambda |U_j\cap E_*|$. Set
$$
\widehat e(t)=\max\{e(t),\exp(-\sigma t)\}.
$$
As a function of $z$ on $[0,t]$, $e(t-z)\exp(-\sigma z)$ is an integral of convex exponentials. Its maximum is bounded by the larger endpoint value, $\widehat e(t)$. Hence
$$
 e(t-z)\le \exp(\sigma z)\widehat e(t).
$$
Apply this inequality to each mark term in the exclusion probability. On $E_*$ the count just proved pays for the removed pieces at rate $\sigma$ and for all memberships in $V_j$ at rate $c$. This gives the following upper bound

$$
\prod_j\widehat e(\lambda |U_j|)
\prod_j\exp(-c\lambda |V_j|),\qquad
g(Z,C)=\exp(-c\lambda |D_Z\cap D_C|). \tag{1}
$$

Integrate this over ordered chordless paths with measure $\prod_{i=1}^n\lambda\,dx_i$. The resulting integral bounds the expected number of vertices at graph distance $n$, since each such vertex gives at least one candidate path ending there. Indeed all involved disks fit inside radius $n+2$. Conditioning on the Poisson count $m$ there, the $m!/(m-n)!$ choices of distinct ordered points cancel the corresponding factorial in the Poisson probability. The remaining sum gives the independent residual process used above.

## 2. The two inequalities to certify

Use a positive weight $v(Z,A,B)$ depending on $a=|Z-A|$, the unsigned angle between $A-Z$ and $B-A$, and $b=|A-B|$. For triples with $|Z-B|>1$ and $0<b\le1$ require

$$
0<2w(b)\le v(Z,A,B)\le D,\quad D=12000.
$$

Zero step lengths have measure zero. Let $s=|B-C|$, $r=|A-C|$, $L_0=(D_A\cap D_C)\setminus D_Z$, $x=\lambda |L_0|$. For the terminal cost use a nondecreasing multiplier $0<\psi(u)\le1$ for $0\le u\le1$, as constructed in Section 4. Seek one common $\rho<1$ satisfying

$$
\lambda\int_{D_B\setminus D_A}
\begin{cases}
w(s)\psi(|Z-C|)& C\in D_Z,\\
g(Z,C)\widehat e(x)v(A,B,C)& C\notin D_Z
\end{cases}
\,dC\le \rho v(Z,A,B). \tag{2}
$$

For a terminal chord choose any $P$ with $|P-B|\le1$ and $1<|P-A|\le2$. Write $m(P,C)=\lambda|(D_A\cap D_C)\setminus D_P|$, with the dependence on $A$ implicit. The second test is

$$
\lambda\int_{D_B\setminus(D_A\cup D_P)} g(P,C)H(r,m(P,C))\,dC\le\rho w(b)\psi(|P-B|). \tag{3}
$$

Write $\ell(d)$ for the overlap area of two unit disks with centers distance $d$ apart. It is nonincreasing. In the lens $D_A\cap D_C$ with $r>1$ define the integer

$$
W(A,B',C)=\left\lceil v(A,B',C)\exp\{-c\lambda\ell(1+|A-B'|)\}\right\rceil.
$$

This lies between 1 and $D$. Use $e(0)=1$ by continuity. Define the level intensities and their common cost by

$$
\begin{aligned}
Y_l(r)&=\lambda |\{B'\in D_A\cap D_C: W(A,B',C)\ge l\}|,\quad 1\le l\le D,\\
J(t)&=\exp(ct)\widehat e(t),\qquad k(t)=\exp(-ct)[-J'_-(t)]_+,\\
H(r,m)&=\sup_{0\le t\le\min(m,\lambda\ell(r))} k(t)\sum_{l=1}^D\min(t,Y_l(r)).
\end{aligned}
$$

Here $[z]_+=\max(z,0)$. The two branches of $J$ are convex, one by integration of exponentials and the other directly. Their maximum is convex. Use its left derivative for $t>0$, and at zero its right derivative. Indeed near zero the exponential branch is larger because $\sigma<1/2$. Hence $k$ is nonincreasing and $k(0)=\sigma-c=73/175$. The supporting line inequality for $0\le t\le x$, multiplied by $\exp(-ct)$ after taking the positive part, gives

$$
[\widehat e(t)-\exp(c(x-t))\widehat e(x)]_+\le (x-t)k(t). \tag{4}
$$

For $C\notin D_Z$ and $r>1$, both relevant intensities are at most $\lambda\ell(1)<1.11$, since $\ell(1)=2\pi/3-\sqrt3/2$. Thus $g(Z,C)\widehat e(x)>1/2$ by the lower bound $(1-1.11c)(1-1.11/2+1.11^2/6-1.11^3/24)>1/2$.

## 3. Why (2) and (3) imply extinction

For $n\ge2$ let $I_n$ integrate over paths whose prefix through $x_{n-1}$ is chordless and whose last point is a neighbor outside the disk of its second predecessor. Retain all (1) factors of the prefix. If the final point introduces no chord, include the new factors of (1) and the final weight $v$. Otherwise choose the most recent earlier center $P$ whose disk creates a chord to the endpoint $B$ (excluding the immediate predecessor). Replace all the new factors and that weight by $w(b)\psi(|P-B|)$, where $b$ is the final length. The desired path integral is at most $I_n/\min v$.

Fix a prefix ending at $x_{n-1}=A$ with predecessor $Z$. Let $O$ be the union of disks strictly before $Z$. In $I_{n+1}$, the next point $B$ must lie in $D_A\setminus(D_Z\cup O)$, with new prefix factors $f(B)\le1$. For $C\in D_B\setminus D_A$ with $C\in D_Z$ the most recent chord is from $Z$, so the final factor is $w(s)\psi(|Z-C|)$. If $C\in O\setminus D_Z$ the factor is at most $w(s)$, bounded by the regular integrand of (2) by the half bound. Otherwise, with $V=\lambda |D_C\cap(D_Z\cup O)|$, the new factor including the final weight equals

$$
\exp(-cV)\widehat e(t)v(A,B,C),\qquad
t=\lambda |L_0\setminus O|.
$$

The region defining $V$ contains the disjoint union of $D_C\cap D_Z$ and $L_0\cap O$. The latter has intensity $x-t$. Thus $g(Z,C)\ge \exp(-cV)\exp(c(x-t))$. By (4),

$$
[\exp(-cV)\widehat e(t)-g(Z,C)\widehat e(x)]_+
\le \exp(-cV)(x-t)k(t).
$$

The part using $g(Z,C)\widehat e(x)$ is covered by (2), retaining $f(B)$, with factor $\rho$ times the chordless portion of $I_n$. To bound the excess we will need the whole factor $\exp(-cV)$ above.

### Retaining the previous factor

The excess has another useful factor. Let $t_B=\lambda |(D_Z\cap D_B)\setminus O|$. The contribution made when $B$ is added to the prefix is

$$
f(B)=\exp(-c\lambda |D_B\cap O|)\widehat e(t_B),
$$

because the possible shortcut disks at that step have union $O$. Since $|Z-B|>1$, $t_B\le\lambda\ell(1)<1.11$. On this interval
$e(z)\le 1-z/2+z^2/6\le 1-cz\le \exp(-cz)$ by integration of the quadratic exponential bound. The second branch also satisfies $\exp(-\sigma z)\le\exp(-cz)$, so $\widehat e(z)\le\exp(-cz)$. Thus

$$
f(B)\le\exp\{-c\lambda|D_Z\cap D_B|\}
       \le\exp\{-c\lambda\ell(1+b)\}.
$$

The first inequality uses $D_Z\cap D_B\subseteq(D_B\cap O)\cup((D_Z\cap D_B)\setminus O)$. The second follows from $|Z-B|\le1+b$.

For the positive excess keep **$C\notin O$**, and integrate in $B$ first. At fixed $C$ outside $D_A\cup D_Z\cup O$, the possible $B$ form $L_0\setminus O$, of intensity $t$. On this set $f(B)v(A,B,C)\le W(A,B,C)$. Write $W$ as the sum of its integer level indicators. At level $l$ the intensity is at most $t$ by the domain constraint, and at most $Y_l(r)$ by inclusion in the full lens. Hence the integral of $f(B)v(A,B,C)$ against $\lambda\,dB$ is at most $\sum_l\min(t,Y_l(r))$. This uses the same $t$ at every level without a shape assumption on the removed region. Both $V$ and $t$ are independent of $B$. The integrated excess is therefore at most $\exp(-cV)(x-t)H(r,t)$.

Now $x-t$ is precisely the intensity of points $B\in L_0\cap O$. Reverse the integrations. Each such $B$ gives a terminal chord in $I_n$. From the fixed prefix choose the most recent center $P$ in $O$ whose disk contains $B$. This choice depends on the prefix and $B$ alone and is exactly the one used to weight that terminal chord, since $L_0$ excludes $D_Z$. The prefix is chordless, so $|P-A|>1$, and $|P-A|\le2$ by the two edges through $B$. For **each** such choice, $D_P\subseteq O$ implies both
$
\exp(-cV)\le g(P,C),\qquad
t=\lambda |L_0\setminus O|\le\lambda|(D_A\cap D_C)\setminus D_P|=m(P,C).
$
Thus the bound $g(P,C)H(r,m(P,C))$ applies separately at each blocked point, since $H$ is nondecreasing in its second argument. This uses no assumption that the same $P$ works for different $B$. Since $C\notin O$ it must lie outside $D_P$. Enlarging the domain only to $D_B\setminus(D_A\cup D_P)$ permits application of (3). Thus the excess is bounded by $\rho$ times the chorded portion of $I_n$. We obtain $I_{n+1}\le\rho I_n$. Finiteness of $I_2$ and a positive minimum of the finite weight table give extinction. More explicitly, the expected size of layer $n$ is at most $I_2\rho^{n-2}/\min v$ for $n\ge2$. These bounds are summable and the first layer has finite expectation $\pi\lambda$.


## 4. Integer bounds for (3)

Use $N=800$, $R=400$, angle unit $\pi/T$ with $T=65536$, scales $G=10^5,E=10^6,K=7700,S=10^9$, and $P_0=3141592653<S\pi<P_1=3141592654$. The last bounds also follow from Machin's identity using ten terms at $1/5$ and $1/239$ and the next-term bounds. All inverse cosines below are clipped at the ends of $[-1,1]$. The rounding rules for the scalar functions are given below.

### Computing the cost from the candidate

Use $F=200$ first-length bins, turns in units $\pi/L$ with $L=512$, and $N$ second-length bins. Length bins are open on the left and closed on the right. Null boundaries in the path integration can be ignored. In first-length bin $i$ the factor multiplying $v$ in the definition of $W$ is at most $\exp(-c\lambda\ell(1+(i+1)/F))$. Round the argument before negation down as in Section 5, multiply the upper exponential by $v$ and round up, capping at $D$. Take suffix maxima first over the turn and then over the first length. A lower index bound in each of these two coordinates now gives an upper bound for $W$. No monotonicity of $v$ is assumed.

### Integer upper bounds on the joint weight distribution

Take polar coordinates about $C$, measuring angle from the direction
toward $A$. Set $s=|B'-C|$, $b=|A-B'|$ and $r=|A-C|$. Set $M_0=2N$.
For annulus index $j$ in $0,\ldots,R-1$, let $r_0=1+j/R$.
In radial bin $u$ put $s_0=u/M_0$, $s_1=(u+1)/M_0$.
The lens half-angle is at most

$$
\min\left(\frac{\pi}{2},\arccos
\frac{r_0^2+s_0^2-1}{2r_0s_1}\right).
$$

Indeed the exact cosine argument increases with $r\ge1$ for $s\le1$.
After reducing $r$ to $r_0$, bound the nonnegative numerator from below
and denominator from above. The true angle is at most a right angle.
The program rounds this upper bound up in units of $\pi/T$.

For each sign split the quadrant into 256 cells. Let $\gamma$ be the unsigned angle at $C$, with lower edge $\gamma_0=h\pi/512$ and $c_+$ an upper bound on $\cos\gamma_0$, clipped to one. As $r\ge s$,

$$
 b^2=(r-s)^2+2rs(1-\cos\gamma)
 \ge (r_0-s_1)^2+2r_0s_0(1-c_+).
$$

Search the exact squared cuts $(i/F)^2$ at scale $SM_0^2$ for the first cut at least as large as this lower bound. Subtract one from its index and clip to $[0,F-1]$. This gives a lower bound for the first-length index. The final-length index is exactly $\lfloor u/2\rfloor$ almost everywhere.

The turn $\alpha$ from $B'-A$ to $C-B'$ has magnitude

$$
 \alpha=\gamma+\arctan\frac{s\sin\gamma}{r-s\cos\gamma}.
$$

Its derivative with respect to $\gamma$ is $(r^2-rs\cos\gamma)/b^2>0$. It is also nondecreasing in $s/r$. Thus one may use $\gamma_0$ and $q=\lfloor 8192s_0/(r_0+1/R)\rfloor/8192$. With these replacements we already have $\alpha\ge h\pi/L$. For $h<j<342$ the additional test is

$$
 q\sin(j\pi/L)\ge\sin((j-h)\pi/L).
$$

Indeed the sine of the difference between the reduced turn and $j\pi/L$ has this sign, by multiplying by the positive length $\sqrt{1-2q\cos\gamma_0+q^2}$. The difference lies in $(-\pi,\pi)$. The code uses a lower bound for the left sine and an upper bound for the right one, rounds the required numerator of $q$ up, and takes running maxima of those thresholds. Counting consecutive successes yields a lower bound on the turn bin. Equality at an angular boundary has area zero. These indices address the suffix maxima above.


If the angular bin has at most $d$ covered units, its area for both
signs is at most $\pi(2u+1)d/(TM_0^2)$. Accumulate $(2u+1)d$ at the
cell's integer weight bound. The suffix sum starting at level $l$
therefore covers the entire set defining $Y_l$. Multiply by
$\lceil G\lambda P_1/S\rceil$, divide by $TM_0^2$ rounding up, and
cap by the upper full lens intensity at $r_0$. The resulting array
$y_l\ge GY_l$ is nonincreasing in $l$. The extra final row at $r_0=2$
is unused.

Where the branch $e(t)$ is active and $t>0$, its contribution to $t k(t)$ is $[h(t)]_+$ with

$$
h(t)=e(t)-\exp(-t)-c(1-\exp(-t)).
$$

On the exponential branch the derivative bound for $k(t)$ is $(\sigma-c)\exp(-\sigma t)$. At a tie the larger of the two bounds is valid.

Split $Gt$ into intervals $[l,l+100]$ up to 111000. At the left end the first branch gives the upper bound $\lceil G\,\mathrm{TAX}[l]/l\rceil$ on $E k$ for $l>0$. The second gives $\lceil(\sigma-c)\,\mathrm{EXP\_UP}[l]\rceil$. Compare interval bounds at this grid point as described in Section 5. Use the bound for the larger branch if the comparison is strict, and the maximum of the bounds otherwise. Cap the result by $\lceil(\sigma-c) E\rceil$, which also covers $l=0$. Monotonicity extends the bound across the interval. At the right end take $\sum_{j=1}^D\min(l+100,y_j)$. A binary search counts the entries at least $l+100$. Multiply that count by $l+100$ and add the suffix sum of the remaining entries. Take the running maximum of the product of the slope bound and this sum. At the end of every tenth interval, multiply by $K/(EDG)$ and round upward. In each annulus this gives 111 entries. Entry $h$, numbered starting at one, bounds $KH(r,m)/D$ whenever $Gm\le1000h$. For zero use entry one. The program decodes a proposed nondecreasing table of these bounds from unsigned differences and checks every entry against this calculation on the final candidate.

### Keeping the distance to the blocking center

Let $J=50$ (called UU in the code). For $0<\eta\le1$ define $\psi(\eta)=\phi_{\lceil J\eta\rceil}/K$, with the first entry used also at zero. Here $K=7700$ is a scale, unrelated to the discovery budget. Fix a length bin $i/N<b\le(i+1)/N$ and the distance limit $u=j/J$, $j=1,\ldots,J$. For $|P-B|\le u$, put $d=|A-P|$. Necessarily $1<d\le b+u$. Thus, of the width $1/R$ bins starting at $1$, it is enough to consider zero-based bin indices at most

$$
\left\lfloor(i+1)R/N\right\rfloor+jR/J-R .
$$

Here $J$ divides $R$. Negative upper limits mean no feasible configuration. Work in polar coordinates around $A$, with $B$ at angle zero. At radius $r$ the half-angle inside $D_B$ is $\theta$. The separation of $B,P$ as seen from $A$ is at most $\gamma_u$ by the law of cosines, with
$$
\theta=\arccos\frac{r^2+b^2-1}{2rb},\qquad
\gamma_u=\arccos\frac{d^2+b^2-u^2}{2db}.
$$
For an upper half-angle minimize $(X^2+b^2-a^2)/(2Xb)$ over the relevant box with $X=r,d$ and $a=1,u$ respectively. The expression increases in $X$ for $X\ge 1\ge b$, so substitute the lower endpoint $z/R$. For $h=(z^2-(aR)^2)N^2$ and $y=bNR$ this gives $(y+h/y)/(2zN)$. The minimum over $[iR,(i+1)R]$ occurs at the point closest to $\sqrt h$. When the minimum is interior, use $\lfloor\sqrt h\rfloor/(zN)$, by the arithmetic-geometric mean. The square-root evaluation only proposes a nonnegative integer $m$; the verifier checks $m^2\le h<(m+1)^2$ in exact integer arithmetic before using it. Here $0\le h\le4R^2N^2$, so the squared checks fit in signed 64-bit integers. This is at least as sharp as the previous lower-endpoint bound. When the left endpoint is zero and $h=0$, use zero by continuity. Otherwise use the appropriate endpoint exactly. Apply the upper inverse cosine bound. For exclusion distance $a\in[1,2)$ the half-angle covered by the disk of radius $a$ about $P$ on the circle of radius $r$ about $A$ is
$$
\omega_a=\arccos\frac{r^2+d^2-a^2}{2rd}.
$$
The maximum of its argument on the rectangle occurs at a corner. Indeed, fixing either variable reduces the argument, up to a positive factor, to $y+k/y$, which has no interior maximum for $y>0$ even if $k<0$. The minimum of the four lower angle bounds is therefore a lower bound for $\omega_a$. Subtract at least the nonwrapped overlap
$$
\max(0,\min(2\theta,2\omega_a,\theta+\omega_a-\gamma_u))
$$
from $2\theta$. This bound on the remaining width is nondecreasing in $\theta,\gamma_u$ and nonincreasing in $\omega_a$. The rounding directions above are therefore valid even if the two arcs wrap.

### How much of the lens can be used?

Partition the possible separations $|P-C|>1$ at $a_k=1+k/J_*$, $0\le k\le J_*=16$. For each $d,r$ bin and each upper cut $a_k$, we find an upper bound on $Gm(P,C)$ whenever $|P-C|\le a_k$. Write $d_-,r_-$ for the lower endpoints and $\Delta$ for the gap between the two closed length bins, zero if they intersect. The angle $\alpha$ between $P-A$ and $C-A$ satisfies

$$
1-\cos\alpha=\frac{|P-C|^2-(d-r)^2}{2dr}
\le\frac{a_k^2-\Delta^2}{2d_-r_-}.
$$

Use an upper inverse cosine bound in integer units $\pi/T$. The coarse ceiling in multiples of $\pi/512$ is retained as a fallback, while the refinement below uses the position within that grid interval. Impossible bins do not require a bound.

To **lower** bound $|D_A\cap D_P\cap D_C|$, integrate in $V_0=800$ radial bins about $A$. For a center at distance $z\in\{d,r\}$ and radius $u$, the half-angle has cosine $(z^2+u^2-1)/(2zu)$ before clipping. Use the upper endpoint of the $z$ bin and both endpoints of the $u$ bin. Take the smaller of the two lower inverse cosine estimates. This is valid by the same monotonicity and endpoint maximum as above. The first radial bin uses zero. Call the resulting half-angles $p,q$, in units $\pi/T$. They are at most $T/2$. At upper separation $x$, also in those units, a lower bound on the common width is

$$
[p+q-x]_+ - [|p-q|-x]_+.
$$

This is the intersection width for the two reduced arcs, nonincreasing in separation up to $\pi$. There is no additional overlap across the cut for two such arcs. Each radial bin $i$ contributes the factor $(2i+1)\pi/(2TV_0^2)$. For efficient evaluation of both sums at all angular grid points, split each mass $2i+1$ between the two grid points bracketing its hinge threshold $h=p+q$ or $h=|p-q|$ by linear interpolation. At every grid point $x$, the function $[h-x]_+$ is linear in $h$ on each grid interval, so the sum is unchanged. Two suffix sums, with the step included in the integer masses, evaluate these quantities.

For the refinement, write $f(t)=\sum_i(2i+1)[p_i+q_i-t]_+$ and $g(t)=\sum_i(2i+1)[|p_i-q_i|-t]_+$. Both are convex piecewise linear. Write the integer upper separation as $x=l+\delta$, where $l$ is the lower angular grid node and the step is $s=T/512$. The right derivative of $f$ at $l$ is $-m(l)$ for $m(l)=\sum_{p_i+q_i>l}(2i+1)$. A lower supporting line for $f$ and an upper secant for $g$ give

$$
f(x)-g(x)\ge f(l)-\delta m(l)-\left\lceil\frac{(s-\delta)g(l)+\delta g(l+s)}{s}\right\rceil.
$$

At the terminal grid node take $\delta=0$. Compute $m(l)$ by a histogram of $\lceil(p_i+q_i)/s\rceil$ with integer weights and a suffix sum excluding the current bucket. Take the maximum of this expression and the original upper-grid-node overlap lower bound. Histogram totals are at most $V_0^2=640000$, weighted histogram totals are at most $sV_0^2<2^{53}$, and interpolation products are at most $sTV_0^2<2^{63}$. Thus the integer sums in the floating histogram and the subsequent signed integer operations are exact. A separate direct exact test of 1000 synthetic angle sets confirmed both hinge bounds; the diagnostic does not enter the certificate.

Multiply by $\lfloor G\lambda P_0/S\rfloor$, divide by $2TV_0^2$ and round down. Subtract this lower bound from the upper bound for $G\lambda\ell(r_-)$ to obtain the required limit. Check it lies in $[0,111000)$ and take running maxima over $k$ to preserve monotonicity. Running maxima preserve the upper-bound property and cannot exceed the original nondecreasing upper bound.

### Combining the layers

For each $d,r$ bin, let $h_k$ be the proposed integer cost at the limit just found, rounding the limit up to a multiple of 1000 and taking at least the first column. Let $E p_k$ be an integer upper bound on $E\exp(-c\lambda\ell(a_k))$. Use the lower lens bound, round the argument before negation down, take running maxima and clip at $E$. This yields $p_{J_*}=1$. For $k\ge1$ put $q_k=p_k h_k$ and set $q_0=0$. This sequence is nondecreasing. For $|P-C|>2$ the final limit is still valid. In every bin there exist representatives at distance exactly two, since $|r-d|\le1$ and $r+d\ge2$. At that separation the two disks have zero overlap area. The lower bound on common area at the final cut must therefore be zero, so its limit uses the full lens upper bound.

Then, including equality at a cut,

$$
1_{\{|P-C|>1\}}\,g(P,C)\,\frac{K H(r,m(P,C))}{D}\le
\sum_{k=0}^{J_*-1}(q_{k+1}-q_k)\,1_{\{|P-C|>a_k\}}.
$$

For each layer use the angular width bounded above with $a=a_k$. Form the weighted sum and round up once after division by $E$ using integer coefficients $E(q_{k+1}-q_k)$. The numerator is at most $2TEK$.

For a fixed $b,d$ bin sum this integer weighted width times $(2l+1)$ for $l=R,\ldots,2R-1$. The widths use angle units $\pi/T$. Only after summing maximize over the allowed $d$ bins, obtaining $M_{ij}$. One center must work for the entire integral. Define
$$
w_{ij}=1+\left\lfloor\frac{M_{ij}D\lambda P_1}{2TR^2KS}\right\rfloor .
$$
This strictly bounds the left of (3) for that bin and distance limit by polar integration. Instead of requiring $w_i=w_{iJ}$, choose any positive integer $w_i\ge w_{iJ}$ and a positive nondecreasing integer sequence $\phi_j\le K$ with $\phi_J=K$ such that
$$w_i\phi_j\ge K w_{ij}$$
for every feasible length/distance bin. To construct these numbers, start from a fixed positive nondecreasing distance template $p_j\le K$, $p_J=K$, and set $w_i=\max(w_{iJ},\max_j\lceil K w_{ij}/p_j\rceil)$. Set $\phi_j$ to the running maximum of $1$ and $\max_i\lceil K w_{ij}/w_i\rceil$, then set the last entry to $K$. Infeasible cells are zero. All the product inequalities are checked explicitly with exact integer arithmetic. Increasing selected $w_i$ permits smaller distance multipliers for other lengths while retaining separability. The template was chosen heuristically; its selection does not enter the proof. Thus $w(b)\psi(|P-B|)\ge w_{ij}$ in the applicable bin. Positivity, monotonicity and the last entry $K$ are checked or enforced. These products need not be rounded to integer weights. In the scaled convolution their numerators already have the required scale. In particular (3) is strict in every feasible bin.

## 5. Scalar and regular-step bounds

**Trigonometric bounds.** Reflect cosine into the first quadrant. The scaled argument rounded down has error under $2/S$. The degree-20 cosine series evaluated by the nested recurrence incurs at most $1+(\pi/2)/(j-1)$ scaled units from the two floors at level $j$. Propagation costs at most $(1+\pi/2)\cosh(\pi/2)<7$ scaled units. Together with the argument and the remainder $(\pi/2)^{22}/22!$, the 12-unit allowance suffices. Left running minima and right running maxima yield monotone lower and upper cosine bounds. To bound an inverse cosine below, round the argument upward to millionths and use the last grid angle whose lower cosine bound is at least that argument, with zero as fallback. Reflection gives upper angle bounds.

For $1\le r\le2$, $\ell(r)=2p-\sin(2p)$ with $p=\arccos(r/2)$ by the area of two circular segments. This is increasing in $p$. The routine `lens` brackets $G\lambda\ell$ with the angle bounds, cosine error and outward integer rounding.

**Exponential bounds.** At nodes $t=i/G$ through 2 the series for $e(t)$ and $\exp(-t)$ stop at degrees 19 and 20. The respective remainder bounds $2^{20}/21!$ and $2^{21}/21!$, plus under $\exp(2)<8$ units of nested floor error on scale $10^{11}$, are covered by 12 units each. Round up on scale $E$ for AVERAGE and VOID. Subtracting two units at this scale gives lower bounds, since the error before the final ceiling, including the 12-unit allowance, is less than one unit. At node $i$ take VOID at $\lfloor \sigma i\rfloor$ for the upper bound EXP_UP on $\exp(-\sigma i/G)$ at scale $E$, and VOID at $\lceil \sigma i\rceil$ minus two for the lower bound. The maximum of AVERAGE and EXP_UP, called WEIGHT, bounds $\widehat e$ from above. For TAX upper-bound $h$ by subtracting a lower bound for $c(1-\exp(-t))$ from an upper bound for $e(t)-\exp(-t)$. Take running maxima and add 12 units on scale $E$. This also covers a grid step since $e$ decreases and the change of the exponential is at most $1/G$.

**Polar sectors.** Use $(F,L,N)=(200,512,800)$ equal bins for $(a,\alpha,b)$, with turn angles in $[0,\pi]$. For $C-B$ integrate $N$ length bins and $M=2048$ angle bins for each sign of the turn $\theta$ from $B-A$. The next state $(b,\theta,s)$ is aligned since $F$ divides $N$ and $L$ divides $M$. The squared radius $r^2=b^2+s^2+2bs\cos\theta$ increases with either length wherever $r>1$, since $2b(b+s\cos\theta)=r^2+b^2-s^2>0$ and likewise for $s$. Use the upper lengths and lower angle to discard sectors certified to have $r\le1$ and to assign the rest to an upper radius $1+(j+1)/R$. The scaled squared cuts are exact. This upper radius is sufficient even for cells straddling a cut.

For a partial sector split its length bin into 64 equal parts. At each part's upper endpoint $u$ and upper length $b_+$ the admissible turn extends at most to

$$
\Theta=\pi-\arccos((b_+^2+u^2-1)/(2b_+u)).
$$

Use the lower inverse cosine bound and express $\Theta$ in units $\pi/T$. With $l=T/M$ the integer weight for sector $(i,\nu)$ is

$$
W_{i\nu}=\left\lceil\frac{\sum_{j=64i}^{64i+63}(2j+1)
\min(l,[\Theta_j-\nu l]_+)}{4096l}\right\rceil.
$$

The difference of squared radii on subinterval $j$ is $(2j+1)/(64N)^2$. Multiplying by half the angular width explains the denominator $64^2l$ when measured in sector units. Thus the area per sign is at most $\pi W_{i\nu}/(2N^2M)$. The weights are at most $2i+1$. The code checks monotonicity of the upper limits, stores only boundary corrections, treats earlier full columns at full weight and omits columns starting beyond the limit.

**Direction binning.** Relative to $B-A$ the direction of $C-A$ is given by $b+s\exp(i\theta)$ for the positive turn. Its true horizontal component is positive on $r>1$. The lower radius in row $j$ is at least $r_j^-=\max(1,1+j/R-0.005)$. Indeed if $j>0$ the computed squared upper bound exceeded $(1+j/R)^2$ and its excess over the exact upper corner square was at most $48/S$. Moving from the corner changes the vector by at most $2/N+\pi/M$.

Let $b_m,s_m,\theta_m$ be the sector midpoints. Write
$\eta=1/(2N)$ and $\tau=\pi/(2M)$. In the second step the difference
between the actual and midpoint vectors is

$$
 e^{i\theta_m}\big((s-s_m)+i s(\theta-\theta_m)\big)+E_1,
 \qquad |E_1|\le\tau^2/2,
$$

by the integral Taylor remainder. The two displayed errors are
orthogonal. Including the first step, the norm error is at most
$\eta+\sqrt{\eta^2+\tau^2}+\tau^2/2$. Add $12\sqrt2/S$ for
trigonometric evaluation and $1/(2NS)$ for setting a nonpositive
computed horizontal component to one integer unit. Projection to
the nonnegative half-line cannot increase the error. The total is
below $e_*=0.001617$.

By tangency the direction error is at most $\arcsin(e_*/r)$.
The midpoint slope and tangent cuts are floored to millionths.
Arctangent is 1-Lipschitz. For the tangent cuts the error from the
cosine and sine approximations is below $3\cdot10^{-8}$ radians
by the same unit-vector argument. Hence an additional
$\delta_j=\lceil35/r_j^-\rceil$ in units of $\pi/T$ suffices, since

$$
 r(\arcsin(e_*/r)+2.03\cdot10^{-6})
 \le e_*/\sqrt{1-e_*^2}+4.06\cdot10^{-6}<35\pi/T.
$$

For state angle index $m$ and direction index $k$ the two center separations are $m-k,m+k+1$, modulo $2L$ and reflected into $[0,L]$. Folding is nonexpansive. The two half-bin widths sum to $T/L$ units. Use an interval extending by $T/L+\delta_j$ on each side, clipped to $[0,T]$, for the angle $\beta$ between $A-Z$ and $C-A$.

**Regular kernel.** Maximize $a^2+r^2+2ar\cos\beta$ over the two endpoints in $a$ by convexity, using the upper $r$ since $r\ge a$ and an upper cosine at the lower angle. A result at most one forces a terminal chord, represented by a zero in the regular table. On such cells round the upper distance up to the nearest multiple of $1/J$ by comparing the same squared quantity with the exact cuts $S(FR/10)^2 j^2/J^2$. Store $\phi_j$ in the second table, called other, and store zero in it for all remaining cells. Since $r>1\ge a$ the distance is positive on all used cells. The upper distances and monotone table thus also cover the smallest positive distances. Otherwise round the distance upward on a $1/4096$ grid, saturating at two. Flooring squared cuts only increases the distance bound. The lower lens table, multiplication by $c$ rounded down and VOID give an upper bound for $g$.

For $|L_0|$ integrate about $A$. At radius $u$ the arcs inside $D_C$ and outside $D_Z$ have half-angles $p,q$ satisfying

$$
\cos p=\frac{r^2+u^2-1}{2ru},\qquad
\cos q=\frac{1-a^2-u^2}{2au}.
$$

On each of $U=6400$ radial bins take the upper radius $r$ and both endpoints in $u$ for a lower $p$ by monotonicity and convexity of the first argument. For a lower $q$ use the lower $a,u$ since the second argument decreases in each for $a,u\le1$. At zero denominators the lower half-angle can be zero. The common angular width is

$$
[p+q-\beta]_+-[|p-q|-\beta]_+ + [p+q+\beta-2\pi]_+.
$$

The last term is the overlap across the angular cut. The total is nonincreasing in $\beta$, since the last term can increase only where the first two together decrease at rate one. Use the upper angle. For $B_0=T/L$ the nonclipped upper angles in grid units are $mB_0+\delta_j$ for $1\le m<L$. To sum hinges $[h-\delta_j-mB_0]_+$, split the threshold $[h-\delta_j]_+=iB_0+a$ between nodes $i,i+1$ with weights $B_0-a,a$. Linear interpolation is exact because all kinks occur at nodes. Two suffix sums implement this operation. Use $[z]_+=z+[-z]_+$ for the wrapped term and evaluate the clipped angles directly at $\pi$.

Each radial weight $2i+1$ carries the factor $\pi/(2TU^2)$. Use $\lfloor G\lambda P_0/S\rfloor$ and round down to bound $Gx$ below. WEIGHT gives an upper $\widehat e(x)$. Multiply the two upper factors and round upward to units $1/K$, capped at one. A mixed cell also covers the chord case, since the regular upper product is at least $1/2$ and $w\psi\le w\le v/2$.

## 6. Exact comparisons and ranges

### Omitting unused bins

A pair of successive step lengths $b,s\le1$ on a chordless prefix
must satisfy $b^2+s^2+2bs\cos\theta>1$. If $\theta\ge2\pi/3$,
the left side is at most $b^2+s^2-bs\le1$ by separate convexity
and evaluation at the four corners. This applies also to the last
turn when an older chord occurs, since by definition the last point
lies outside the disk two steps back. Thus only the first 342 of
the 512 state angles are needed. Their 1368 integration angles
cover all possible continuations. The program also checks every
computed sector cutoff is within this retained range. The exclusion
argument in Section 3 uses (2) only on such triples.

For each pair of length bins store just the prefix of directions
ending at the computed angular cutoff. For radial indices in
$[0,40),[40,120),[120,200),[200,320),[320,400)$ reserve respectively
256, 200, 152, 128 and 88 bins for the direction of $C-A$.
This packing uses 60,800 addresses. The code checks every used
sector fits. Address 65534 is reserved for radial directions with
zero weight and 65535 denotes an excluded sector. Decoding the
histogram restores the full rectangular kernel table. Integer
convolutions can still use a transform of length 1024. The
verification also evaluates selected entries directly.

### Exact sums

A small table of trial weights on an $11\times19\times21$ grid seeds a trilinear interpolation. Floating FFTs then propose integer entries of $v$. The final test independently checks their positivity, the upper limit $D$, all 44,400 cost entries, $2w\le v$, and the strict transfer inequality for every retained state. Define

$$
Z_0=\left\lfloor\frac{2N^2MK}{\lambda (P_1/S)}\right\rfloor .
$$

Sum $W_{i\nu}$ times the scaled regular kernel times the next $v$, or $W_{i\nu}\phi_j$ times the next $w$ on forced chords, with both signs. Call this sum $Y$. The check $Y<Z_0v$ proves strict slack in (2) at multiplier 1. Both (2) and (3) use finitely many strict tests on positive weights, so one common $\rho<1$ exists. Though the chord distance varies within each bin, the cost on the right uses a fixed multiplier in that bin and the left side is bounded uniformly over the bin.

Since both $F$ and $R$ are multiples of ten, the chord comparison uses the common denominator $FR/10$ for both $a$ and $r$. This cancellation keeps squared distances in range. For each $b$ bin make histograms of next $v$ or $w$ times the sector weights, grouped by radius and direction. Copy direction $k$ to $-1-k$ modulo $2L$. Circular convolution with the even regular kernel or with the even second table, summed over radii, implements exactly the two angle signs. The sentinel 65535 does not enter the sums.

### A short transform with exact arithmetic

We use $P=643073$, $Q=649217$, $R_3=658433$. For each modulus $p$ set $\omega=3^{(p-1)/(2L)}$ and check $\omega^L=-1$ in the residue ring. The inverse normalizer $1/(2L)$ and the inverses used for reconstruction are computed and checked by Python's modular inverse operation. No primality test is needed. For $0<k<2L$ write $k=2^r d$ with $d$ odd. Shifting the character sum by $L/2^r$ negates it, proving orthogonality since 2 is invertible. Thus the inverse of the positive-power transform uses negative powers followed by division by $2L$.

Here is the symmetry that saves work. Take a histogram $h$ of length $2L$ with $h_i=h_{-1-i}$ and set $E_t=\sum_j h_{2j}\omega^{2jt}$, summing $0\le j<L$. The odd terms are the same data at mirrored positions. Its full transform is therefore

$$
H_t=E_t+\omega^{-t}E_{-t}.
$$

In particular $H_L=0$ and $H_{-t}=\omega^t H_t$. Both kernels are even and so have even transforms. After multiplying and summing, the transformed output $Y'_t$ still has $Y'_L=0$ and $Y'_{-t}=\omega^tY'_t$, corresponding to $Y_i=Y_{-1-i}$. Thus we need only frequencies $0,\ldots,L-1$. To reconstruct even positions, pair frequencies $t$ and $t+L$. Use $Y'_0$ for $t=0$ and $Y'_t-\omega^{-t}Y'_{L-t}$ for $1\le t<L$. Apply the negative-power length-$L$ transform with root $\omega^2$, still dividing by $2L$. The odd positions follow by reflection.

For length $n=32m$ with $m=16$ or 32 let $\xi$ be the designated root in the chosen direction. Write the input index as $32a+b$ and the frequency as $mc+d$. Then
$$
 \xi^{(32a+b)(mc+d)}
 =(\xi^{32})^{ad}\xi^{bd}(\xi^m)^{bc}.
$$
The two outer factors give small matrix products with a pointwise multiplication between them. For the inverse the first matrix includes the normalizer. This is an exact modular identity.

### Independent scalar and shortcut checks

The verifier additionally checks the scalar envelopes independently of their nested polynomial arithmetic. At scale $10^{24}$, it encloses $\pi$ by Machin's identity, using 32 alternating terms for each arctangent with outward integer rounding and the first omitted term. It then checks every one of the 65,537 cosine grid nodes (by reflection from the first quadrant) against outward Taylor intervals. The cosine terms are carried through degree 24, with the degree-26 term bounding the remainder. Both the original 12-unit allowance and the running lower and upper cosine bounds are checked.

For each of the 200,001 exponential grid nodes through $t=2$, independent interval sums through degree 28 and the first omitted term enclose both $e(t)$ and $\exp(-t)$. The upper and two-unit-lower envelopes and the TAX upper envelope for $h_c=e-(1-c)\exp(-t)-c$ are checked directly. All these operations use Python's arbitrary-precision integers. The earlier proof of monotonicity between grid nodes remains necessary; the independent checks certify the scalar values at the nodes. In addition, all admissible normalized hit patterns of at most ten hits with independence number at most five (1,562 patterns) are checked for the shortcut-discount budget of Section 1. The pattern normalization replaces gaps of at least three by three, which preserves both independence and the test for a hit at least three positions after the first.

The scalar audit runs before the geometric and transfer calculations. The verifier accepts only if every annular bound and every strict transfer comparison passes.

### Integer ranges

The code uses binary64 arrays to multiply small integers exactly. Kernel spectra are stored as signed 32-bit integers (their magnitude is checked to be less than the corresponding modulus, each below $2^{20}$). At multiplication time they are converted back exactly to binary64 in contiguous frequency batches of 16; each frequency's matrix product is unchanged. The binary32 FFT is solely a heuristic for the proposed witness, and every claimed inequality is subsequently checked by exact modular arithmetic. All entries at the start of the modular calculation are integers. The modulus matrices use integer powers, computed before conversion. The histogram sums are nonnegative and bounded by $2N^2MD<2^{46}$. The weighted sums in the hinge routine also use exactly representable integers, with row totals at most $(T/L)U^2<2^{53}$. Thus the sums used by the certificate are exact even if their additions are reordered.

Each modular reduction subtracts $p$ times an integer obtained by rounding a binary64 approximation of the quotient. The unreduced input $x$ is an integer of magnitude below $2^{51}$. The reciprocal and multiplication together have relative error below $2^{-51}$ in binary64, so the quotient error is below $1/p$. The selected integer is within $1/2+1/p$ of $x/p$. Consequently the subtracted multiple has magnitude below $2^{51}+p$, both multiplication by $p$ and subtraction are exact, and the resulting representative has magnitude below $p$. The choice at a tie has no effect modulo $p$.

This bound propagates through the entire computation. Each small matrix product uses at most 32 products between reductions. The contraction over the radii and two kernels uses at most $2R=800$. The two folding formulas use at most one product and one sum before reducing. Thus every product and every partial sum is bounded in magnitude by $(2L+2R+8)p^2<2^{51}$, independent of addition order. All these integers are exactly representable in binary64. No assumption about the accuracy of NumPy's FFT is used in the proof. As a cross-check the program evaluates sixteen full entries directly without transforms or grouping.

The integer $Y$ lies in $[0,2N^2MKD]$ where $2N^2MKD=242221056000000000<PQR_3=274891776756401153$. The code successively lifts the residues. Given $0\le x<m$ already reconstructed and a new residue $y$ modulo $p$, take $x+m((y-(x\bmod p))m^{-1}\bmod p)$. Each correction coefficient is in $[0,p)$, so the new value is below $mp$. The first two moduli have product below $2^{40}$, permitting storage in 32 low bits and eight high bits. All three together have product below $2^{59}$. Residue differences times inverses have magnitude below $p^2$. The final strict tests use signed 64-bit integers.

* In the new cost calculation, $y_l<111000$ and there are $D$ levels. The turn thresholds use products at most $8192(S+12)$ and the discounted weights use at most $D(E+1)$. Squared distances use less than $10SM_0^2$, and the histogram total is at most $TM_0^2$. The scaled suffix sum bound $TM_0^2\lceil G\lambda P_1/S\rceil<2^{63}$ is checked. The layer sum times slope is at most $111000DE<2^{63}$. For the product with $K$ use the slope cap $\lceil73E/175\rceil$, giving $111000D K\lceil73E/175\rceil<2^{63}$. The common-lens hinge histograms have total at most $(T/512)V_0^2<2^{53}$ and their twice-summed entries are at most $TV_0^2$ before multiplication by $\lfloor G\lambda P_0/S\rfloor$. In the disk clipping calculation the largest cosine numerator before scaling is at most $4R^2N^2$. Multiplication by $10^6$ is safe. The annular sum is at most $2TK(3R^2)$ and subsequent products use Python integers.
* For the scalar routines the cosine products are below $1.6\cdot10^{18}$, exponential recurrence products below $3\cdot10^{16}$ and the kernel product at most $K(E+32)^2$. In the regular kernel, $R$ and $F$ divide $U$. Express all lengths in units of $1/U$ before taking the inverse cosine. Products before division are then at most $4U^2\cdot10^6$. The boundary uses $4(64N)^2\cdot10^6$. The additional radial grid $2N$ is smaller than $U$.
* Polar angular sums, including intermediate terms, are bounded by $6TU^2$ before scaling by $\lfloor G\lambda P_0/S\rfloor$. The chord test uses at most $9(FR/10)^2(S+12)<2^{63}$. The slope numerator is at most $2N(S+12)E$. The boundary numerator is at most $4096(T/M)(2N-1)$.
* Sector labels through 60799, the sentinel and the second table entries $\phi_j\le K$ fit unsigned 16 bits. Squared distance cuts for that table are bounded by $S(FR/10)^2<2^{63}$. In the ratio calculation $Kw_{ij}\le KD$ since the clipped width for $u\le1$ cannot exceed its bound for $u=1$ in the same bins. The scaled kernels and integer weights fit unsigned 16 bits. Other integer work arrays use signed 64 bits with widening before products. The comparison bound $DZ_0$ is checked in the code.
