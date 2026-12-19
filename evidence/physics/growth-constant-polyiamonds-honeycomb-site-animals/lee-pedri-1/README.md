# A multi-seed upper bound for fixed polyiamonds

I obtain 57/20 ≤ λ_T ≤ 329/100. The new calculation here is the upper
bound 3.29, below the problem's comparison value 3.6107186… . I use the
permitted conservative lower endpoint 2.85 from Bui, *The number of
polyiamonds is supermultiplicative*, doi:10.37236/12028 (2023).
This does not determine the exact constant or claim priority over other
pending bounds. The forbidden-site approach is motivated by Bui,
*A short proof of an upper bound on the growth constant of polyiamonds*,
arXiv:2510.06806. Here we track several optional sites jointly and split
them with reciprocal exclusions.

## Graph and generating functions

Use triples of integers of sum 0 or 1. From a sum-0 triple add any one
coordinate unit vector, and from a sum-1 triple subtract one. This is
the honeycomb graph. Indeed taking the first two coordinates as cell
indices gives two sites A(i,j), B(i,j) per cell, with A adjacent to
B(i,j), B(i+1,j), B(i,j+1). These are the two triangle orientations in
a triangular lattice fundamental parallelogram, with axes chosen along
the two across-cell neighbor directions.

For disjoint finite sets S (seeds) and B (blocked vertices), let F(S,B)
count finite vertex sets X avoiding B in which **every connected component
of X contains a vertex of S**. Seeds are optional. Weight X by x^|X|,
including the empty set once. Each coefficient is finite by bounded
degree. With no seeds F is 1. With just the origin as seed and no blocks,
the nonempty sets are exactly the connected sets containing the origin.

For n ≥ 1, every translation class has a representative rooted at a
vertex of one of the two orientations. Either orientation gives the same
rooted count by a graph symmetry interchanging the two layers. Therefore
T(n) ≤ 2 [x^n] F({0},∅). No division by rotations or reflections is
needed. For example, for n=1 both orientations contribute, while the
origin alone has three choices of a neighbor for n=2.

## Operations, all coefficientwise

1. Pick v in S and put U = S minus {v}, C = B union {v}. Then

       F(S,B) = F(U,C) + x F(U union (neighbors(v) minus C), C).

   The first term omits v. In the second, deleting v gives every piece
   of its component a neighbor of v, and other components keep their
   seeds. Conversely, restoring v joins all pieces touching its neighbors
   and leaves only components with a seed in U outside that component.
   This also covers an isolated v.

2. For S partitioned into nonempty L and R, use

       F(S,B) ≤ F(L,B union R) F(R,B union L).

   In each component of X run simultaneous breadth-first search starting
   from **all occupied seeds**, breaking ties deterministically. Each
   vertex inherits the side of its source along a path to that source.
   Thus each side has the required component property and avoids every
   seed of the opposite side, whether absent or assigned to that side.
   The two parts are disjoint, their sizes add, and taking their union
   recovers X. This is an injection. Arbitrary pairs in the product may
   overlap, which only enlarges the bound. Recursive splitting is valid
   because coefficients are nonnegative.

3. Forgetting any blocked sites only increases F. The code retains the
   obstacles encountered within six outward search rounds from the seeds.
   The truncation requires no assumption about the shape outside that
   region. Translating each point p to (1-2 sum(v))(p-v) for a seed v
   maps the two layers onto themselves or swaps them, preserving edges.
   Applying the same coordinate permutation to every point also preserves
   the graph. Taking the lexicographically least image thus preserves F.

The code splits whenever there are more than five seeds or their maximum
L1 separation exceeds five. It partitions by proximity to a farthest pair,
putting ties on the first side. These choices only affect tightness. The
remaining states have bounded coordinates after normalization and there
are finitely many. The state list grows until every generated index has
its own row, starting at the single origin. Each row applies operation 1,
then bounds each branch by products using operations 2 and 3.

## Why the certificate implies the bound

At x = 100/329 the program constructs numbers W_i = w_i / 10^12 ≥ 1.
For each row with absent and present factor lists A and B it verifies

    W_i ≥ product(W_j for j in A) + x product(W_j for j in B).

This bounds every partial sum through degree n of each state's true
series, by simultaneous induction on (n, number of seeds) in lexicographic
order. At degree zero the sum is one. The absent branch at the same cutoff
has strictly fewer seeds in every factor. The present branch uses cutoff
n-1 because of x. Each truncated product is bounded by the product of the
truncated sums since all terms are nonnegative. The empty product is one.
Consequently T(n) x^n ≤ 2 W_root uniformly, and taking nth roots gives
the upper bound.

## Reproduction and error control

Run python3 -I run.py. Only standard-library integer operations are used.
The ceiling iteration seeks a candidate, with failure to stabilize treated
as an error. A separate cross multiplication checks every original
inequality without rounding. No tolerance, extrapolation or convergence
rate is assumed. The expected state count is 7695 and the root numerator
is 7312223970567. The last line gives the two exact rational endpoints.
