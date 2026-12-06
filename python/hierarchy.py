# Chapter 15: build the hierarchy V_0, V_1, V_2, …
from itertools import combinations
from math import floor, log10

def powerset(s):
    """the set of all subsets of s (the power set)"""
    xs = list(s)
    return frozenset(
        frozenset(c)
        for r in range(len(xs) + 1)
        for c in combinations(xs, r))

V = [frozenset()]  # V_0 = ∅
for n in range(4):
    V.append(powerset(V[-1]))  # V_{n+1} = P(V_n)

for n, v in enumerate(V):
    print(f"elements of V_{n}: {len(v)}")

# from V_5 on, compute only the count
v5 = 2 ** len(V[4])
print(f"elements of V_5: {v5}")
# V_6 has 2 to the v5 elements; count its digits
digits = floor(v5 * log10(2)) + 1
print(f"elements of V_6: a {digits}-digit number")
