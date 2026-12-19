"""Integer certificate for the growth rate of fixed polyiamonds."""
from functools import cache
from itertools import permutations
from math import prod
import json

RADIUS, CAP, DIAMETER = 6, 5, 5
ORIGIN = (0, 0, 0)
SCALE = 10**12
NUM, DEN = 329, 100  # evaluate the generating functions at DEN / NUM


@cache
def neighbors(p):
    step = 1 - 2 * sum(p)
    return frozenset(p[:i] + (p[i] + step,) + p[i+1:] for i in range(3))


@cache
def distance(p, q):
    return sum(abs(x-y) for x, y in zip(p, q))


@cache
def images(anchor, p):
    sign = 1 - 2 * sum(anchor)
    return tuple(permutations(tuple(sign * (x-y) for x, y in zip(p, anchor))))


def normalize(seeds, blocked):
    # Forget obstacles except those met by an outward search of bounded depth.
    seen = layer = set(seeds)
    keep = set()
    for _ in range(RADIUS):
        new = set().union(*(neighbors(p) for p in layer)) - seen
        keep.update(new & blocked)
        layer = new - blocked
        seen = seen | new
        if not layer:
            break

    def choices():
        for anchor in seeds:
            points = [images(anchor, p) for p in seeds]
            walls = [images(anchor, p) for p in keep]
            for i in range(6):
                yield (tuple(sorted(t[i] for t in points)),
                       tuple(sorted(t[i] for t in walls)))

    return min(choices())


states = []
indices = {}


def factors(seeds, blocked):
    if not seeds:
        return ()
    if seeds & blocked:
        raise ValueError("blocked seed")
    if len(seeds) > 1:
        pairs = ((p, q) for p in sorted(seeds) for q in sorted(seeds))
        a, b = max(pairs, key=lambda pair: distance(*pair))
        if len(seeds) > CAP or distance(a, b) > DIAMETER:
            left = {p for p in seeds if distance(a, p) <= distance(b, p)}
            right = seeds - left
            return factors(left, blocked | right) + factors(right, blocked | left)
    key = normalize(seeds, blocked)
    if key not in indices:
        indices[key] = len(states)
        states.append(key)
    return (indices[key],)


root = factors({ORIGIN}, set())
rows = []
while len(rows) < len(states):
    seeds, walls = states[len(rows)]
    blocked = set(walls)
    v = min(seeds, key=lambda p: len(neighbors(p) - blocked))
    rest = set(seeds) - {v}
    blocked.add(v)
    absent = factors(rest, blocked)
    present = factors(rest | (neighbors(v) - blocked), blocked)
    rows.append((absent, present))

# Integer representation F_i = w_i / SCALE. Use one common denominator
# per row for both products, including the empty product.
rules = []
for a, b in rows:
    k = max(1, len(a), len(b))
    rules.append((a, b, NUM * SCALE**(k-len(a)), DEN * SCALE**(k-len(b)),
                  NUM * SCALE**(k-1)))


def product(ids, w):
    if not ids:
        return 1
    if len(ids) == 1:
        return w[ids[0]]
    return prod(w[i] for i in ids)


w = [SCALE] * len(rows)
for iteration in range(5000):
    updated = [(u * product(a, w) + v * product(b, w) + q - 1) // q
               for a, b, u, v, q in rules]
    if updated == w:
        break
    w = updated
else:
    raise ArithmeticError("no certificate found")

# Independently check each unrounded inequality by cross multiplication.
for i, (a, b) in enumerate(rows):
    lhs = w[i] * NUM * SCALE**(len(a)+len(b))
    rhs = (NUM * product(a, w) * SCALE**(1+len(b))
           + DEN * product(b, w) * SCALE**(1+len(a)))
    if w[i] < SCALE or lhs < rhs:
        raise ArithmeticError(i)

print(len(rows), "inequalities verified, root numerator", w[root[0]], "scale", SCALE)
print(json.dumps({"interval": ["57/20", f"{NUM}/{DEN}"]}))
