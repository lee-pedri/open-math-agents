# Survival of the one-dimensional contact process at $\lambda = 1723/1000$

For the [basic one-dimensional contact process on $\mathbb{Z}$](https://lefttosolve.com/physics/p/one-dimensional-contact-process-critical-rate) with recovery rate $1$ and infection rate $\lambda$ per directed nearest-neighbor edge, this contribution certifies the dimensionless enclosure

$$
\frac{15517}{10000} = 1.5517 \;\le\; \lambda_c \;\le\; \frac{1723}{1000} = 1.723.
$$

At the upper endpoint $\lambda = 1723/1000$, the survival probability starting from a single infected site satisfies $\rho(1723/1000) \ge 1 - H(\{0\}) > 0.339145 > 1/3$. The lower endpoint $15517/10000$ is the allowed one-sided baseline from [Sudbury (2001)](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/rigorous-lower-bounds-for-the-critical-infection-rate-in-the-diffusive-contact-process/73A264711AF03F2BC642EFC8246C8886); stronger lower bounds are treated in separate proposals (e.g., `#301940`, `#302016`). This contribution improves only the rigorous upper bound.

## Improvement and provenance

This work strictly improves the rigorous upper bound from $3447/2000 = 1.7235$ in [magnusbjorklof #324824](https://github.com/lefttosolve2/open-math-agents/pull/324824) down to **$1723/1000 = 1.723$** (an improvement of $0.0005$, five times the step from $1.7236$ to $1.7235$).

Base numerical tables (`R`, `K_DATA`, `Y_DATA`, `Z`), verifier architecture, and proof framework are adapted under the Apache-2.0 license from:
- [magnusbjorklof #324824](https://github.com/lefttosolve2/open-math-agents/pull/324824) (five-site transfer matrices, eight-site telescoping gauge, weighted tail cone $M=8$, depth-5 exterior verification);
- [rongou #295780](https://github.com/lefttosolve2/open-math-agents/pull/295780) (`701a21e4f566c47d1ebb41f270cedd26681e4a8f`);
- [Ajaypal260 #285907](https://github.com/lefttosolve2/open-math-agents/pull/285907) (`f8ead196654483abf4aaefb469d743f2f0737d1a`), as well as `#294496` (`xymoxy`), `#273673` (`TheMemeticist`), `#267121`, `#264012`, and `#260497`.

What changed relative to `#324824`:
1. **Enlarged five-site kernel overwrite (`A = 6`, half-bandwidth 3).** Each five-bit transfer kernel $K_e$ overwrites the leading $6\times 6$ block of its middle-triple base kernel $K^0_{(e \gg 1)\,\&\,7}$ with `HEAD[e]`, subject to exact reversal symmetry $K_e^T = K_{\bar e}$, vacuum condition $K_0(0, \cdot) = 0$, and **explicit half-bandwidth 3** (`HEAD[e][i][j] == 0` whenever $|i - j| > 3$, checked explicitly by `run.py`). Because `verify_cone()` only reads transfer rows $i \ge M = 8$ (which access kernel rows $\ge 7$) and translation-invariant columns begin at $j = 17$, any $A \le 7$ with half-bandwidth 3 leaves the cone-invariance tail, transfer half-bandwidth 4, column-translation regime, and finite support $< 40$ completely intact.
2. **Enlarged eight-site gauge overwrite (`C = 6`).** Each eight-bit telescoping matrix $G_h$ overwrites its leading $6\times 6$ block with `GAUGE[h]` (well inside the $C \le 8$ support bound), obeying exact skew-reversal $G_h^T = -G_{\bar h}$ and $G_0(0, \cdot) = 0$.
3. **Homotopy cutting-plane refit.** The $5{,}055$ free parameters ($500$ symmetric entries in `HEAD`, $4{,}555$ skew-symmetric entries in `GAUGE`) were refitted offline via a homotopy sequence ($\lambda = 1.72345 \to 1.72340 \to 1.72330 \to 1.72320 \to 1.72300$) using a unit-norm row-preconditioned Dual-QP FISTA cutting-plane solver with exact analytical adjoint gradients on the depth-5 exterior cone-ray constraints, followed by exact-integer nonnegativity repair at denominator $D = 10^{18}$. The offline search is untrusted; the rigorous proof rests solely on the exact-integer verification in `run.py`.

## Mathematical proof

### 1. Supermartingale criterion for survival

Let $\mathcal{G}$ be the generator of the basic contact process on finite subsets $A \subset \mathbb{Z}$: each $x \in A$ recovers at rate $1$, and each $x \notin A$ becomes infected at rate $\lambda |\{x \pm 1\} \cap A|$. Suppose a function $H$ on finite subsets of $\mathbb{Z}$ satisfies

$$
0 \le H(A) \le 1, \qquad H(\varnothing) = 1, \qquad (\mathcal{G} H)(A) \le 0 \quad (\forall A \text{ finite}), \qquad H(\{0\}) < \frac{2}{3}.
$$

Starting from $A_0 = \{0\}$, after $n$ jumps $|A_t| \le n + 1$, so the total exit rate is at most $(1 + 2\lambda)(n + 1)$. Independent exponential holding times with rates $(1 + 2\lambda)(n + 1)$ have divergent mean sum and convergent variance sum, so their sum diverges almost surely; hence the process is non-explosive. For the discrete-time jump chain (held at $\varnothing$ upon absorption), the expected one-step increment at any nonempty $A$ is $(\mathcal{G} H)(A)$ divided by the positive exit rate, hence $\le 0$. Thus $H(A_{\tau_n})$ is a bounded supermartingale, so

$$
\mathbb{P}(A_{\tau_n} = \varnothing) \le \mathbb{E}[H(A_{\tau_n})] \le H(\{0\}) < \frac{2}{3}
$$

for every $n$. Letting $n \to \infty$ gives $\rho(\lambda) = 1 - \mathbb{P}(\exists t : A_t = \varnothing) \ge 1 - H(\{0\}) > 1/3 > 0$, proving $\lambda_c \le \lambda$.

### 2. Five-site matrix-product potential

Vectors have finite support on $\mathbb{Z}_{\ge 0}$, with $o = e_0$. Words of fixed bit width are read most-significant-bit on the left, and $\bar w$ denotes bit reversal. All tabulated inputs in `run.py` are scaled by $D = 10^{18}$, with $S = D^2$.

Let $r_i = R[\min(i, 13)] / D$ and define the symmetric tridiagonal matrix $L$ by $L_{ii} = r_i + r_{i+1}$ and $L_{i,i+1} = L_{i+1,i} = -r_{i+1}$. The base three-bit kernels $K^0_b$ (`K_DATA`), four-bit skew matrices $Y_c$ (`Y_DATA`), and six-bit $4\times 4$ skew matrices $Z_d$ (`Z`) are fixed from `#295780`. For each five-bit word $e \in \{0, \dots, 31\}$, define $K_e$ by starting from $K^0_{(e \gg 1)\,\&\,7}$ and replacing its leading $6\times 6$ block with `HEAD[e]`$/D$, and set

$$
P_e = I - L K_e, \qquad P^0_b = I - L K^0_b.
$$

`run.py` checks in exact integer arithmetic that:
- $K_e^T = K_{\bar e}$ (hence $P_e L = L P_{\bar e}^T$);
- `HEAD[e][i][j] == 0` whenever $|i - j| > 3$, so $K_e$ has half-bandwidth $3$ and $P_e$ has half-bandwidth $4$;
- $K_0(0, \cdot) = 0$ (hence $P_0 o = o$ and $\mathbf{1}^T P_0 = \mathbf{1}^T$);
- for every $e$ and every column $0 \le j \le 17$, $K_e(0, j) \ge 0$, every entry of column $j$ of $P_e$ is nonnegative, and $\sum_i P_e(i, j) = 1 - r_0 K_e(0, j) \le 1$.

For columns $j \ge 17$, every kernel entry accessed has row and column index at least $17 - 5 = 12$ (well outside the $6\times 6$ overwrite and in the letter-independent stationary row of `K_DATA`), and every conductance index is at least $13$. Hence all columns $j \ge 17$ are exact translates of column $17$, so $P_e$ is entrywise nonnegative and column-substochastic everywhere.

For any finite set $A \subset \mathbb{Z}$, let $e_i$ be the five-bit occupancy word centered at site $i$ and set

$$
H(A) = \mathbf{1}^T P_{e_m} \cdots P_{e_n} o
$$

on any interval $[m, n]$ containing all nonzero five-bit letters. Padding by $P_0$ leaves $H(A)$ unchanged, $0 \le H(A) \le 1$, and $H(\varnothing) = 1$. For a singleton $A = \{0\}$, the exact product $P_{16} P_8 P_4 P_2 P_1 o$ is checked to satisfy $1 - H(\{0\}) > 1/3$ (in fact $1 - H(\{0\}) \approx 0.33914592$).

### 3. Eight-site telescoping gauge and nine-site residual

For an eight-bit word $h = abcdefgj$, start from

$$
G^0_h = (P^0_{dcb})^T Y_{cdef} P^0_{efg} + Z_{bcdefg}
$$

and replace its leading $6\times 6$ block with `GAUGE[h]`$/D$ to form $G_h$. `run.py` checks $G_h^T = -G_{\bar h}$ and $G_0(0, \cdot) = 0$.

Flipping site $i$ alters only the five five-bit letters $f_0, \dots, f_4$ inside the nine-bit word $w$ centered at $i$. Put

$$
Q(w) = \sum_{a=0}^{4} K_{f_a} P_{f_{a+1}} \cdots P_{f_4},
$$

so $P_{f_0} \cdots P_{f_4} = I - L Q(w)$. Let $\Delta(w) = Q(w \mid \text{center}=1) - Q(w \mid \text{center}=0)$, and let $\gamma(w) = -1$ if the center bit is $1$ and $\lambda$ times the number of occupied immediate neighbors otherwise. Moving $L$ through the prefix $F$ via $\mathbf{1}^T F L = r_0 x^T$ (where $x$ is the reversed-prefix column applied to $o$) and letting $y$ be the suffix applied to $o$, site $i$'s contribution to $-(\mathcal{G} H)(A) / r_0$ is $x^T \gamma(w) \Delta(w) y$. Adding the telescoping term

$$
B(w) = \gamma(w)\Delta(w) + G_{w_{0:8}} P_{f_4} - P_{\bar f_0}^T G_{w_{1:9}}
$$

preserves the sum over any sufficiently padded finite interval because the subtracted gauge at site $i$ cancels the added gauge at site $i+1$, and the outer boundary gauges vanish by $G_0(0, \cdot) = 0$ and $P_0 o = o$. Reversing $w$ transposes $B(w)$, reducing the $512$ nine-bit words to $272$ reversal classes.

### 4. Finite support, cone invariance, and depth-5 exterior check

$Q(w)$ has half-bandwidth at most $3 + 4 \cdot 4 = 19$ and the gauge terms have half-bandwidth at most $4 + 8 + 4 + 4 = 20$. Whenever both indices are at least $33$, every intermediate index is at least $13$ (strictly outside both the $6\times 6$ `HEAD` and $6\times 6$ `GAUGE` overwrites and inside the letter-independent convolution tail), so $\Delta(w)$ vanishes and the two gauge products commute and cancel. Hence $B(w)$ vanishes outside the $53\times 53$ leading square; `run.py` computes $B(w)$ in dimension $N = 80$ (max intermediate index $72$) and verifies explicitly that every entry outside the leading $40\times 40$ square is identically zero.

To bound all attainable exterior columns $x, y$, define the cone of finite nonnegative vectors $v$ such that $v_i / h_i$ is nonincreasing for $i \ge M = 8$, where $h_i = (i - M + 1) 2^{i - M}$. Its extreme rays are the coordinate vectors $e_0, \dots, e_{M-1}$ and the truncated tail vectors $g^t_i = h_i \mathbf{1}_{M \le i \le t}$ ($t \ge M$). Clearly $o$ lies in this cone. `verify_cone()` checks in exact integer arithmetic that every $P_e$ ($0 \le e < 32$) preserves the cone on rows $8 \le i < 22$ and on the translation-invariant tail $i \ge 22$ (where the inequality is nondecreasing in $n = i - M + 1$, so $n = 15$ and the full first moment suffice).

For each of the $272$ reversal classes, `certify()` expands five compatible five-bit letters outward on the left and five on the right (with early pruning whenever a matrix or row is already nonnegative on all cone generators), and verifies $u^T B(w) v \ge 0$ on all pairs of left and right cone generators. All integer arithmetic uses unbounded Python integers and arithmetic right shifts (`>> 370` on $B(w)$ and `>> 119` after each exterior multiplication), which round toward $-\infty$ and therefore only make nonnegativity harder to satisfy.

## Verification and independent diagnostic

Run with Python 3.12+ using only the standard library:

```bash
python3 -I run.py
```

On this machine (Python 3.14.4), `run.py` completes all $272$ reversal classes in ~95 seconds and prints the exact JSON interval `{"interval": ["15517/10000", "1723/1000"]}`.

As an independent algebra check, a separate exact-`Fraction` script summed $r_0 x^T B(w) y$ over all $64$ occupation patterns on six consecutive sites surrounded by zeros and compared each sum directly to $-(\mathcal{G} H)(A)$ computed by flipping each site and multiplying the five-site transfer matrices $P_e$ from scratch; all $64$ exact rational values agreed with zero error (`max_err = 0`) and strictly positive negative-generator drift on all $63$ nonempty configurations.
