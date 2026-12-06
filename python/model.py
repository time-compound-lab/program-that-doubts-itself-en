# Chapter 14: reading types as sets, a small model
from itertools import product

# sets are represented as frozensets
EMPTY = frozenset()  # the empty set ∅
DOT = EMPTY  # the "point" • of a proof is ∅
UNIT = frozenset({DOT})  # {•}

# universe of propositions: false = ∅, true = {•}
PROP = frozenset({EMPTY, UNIT})
BOOL = frozenset({0, 1})
NAT3 = frozenset({0, 1, 2})  # naturals 0 to 2 only

def arrow(a, b):
    """A → B: the set of all functions from A to B"""
    xs = sorted(a, key=repr)
    funcs = set()
    bs = sorted(b, key=repr)
    for ys in product(bs, repeat=len(xs)):
        funcs.add(frozenset(zip(xs, ys)))
    return frozenset(funcs)

def forall_prop(dom, fam):
    """∀ x : A, P x (where P x is a proposition):
    {•} if P x has an element for every x,
    otherwise ∅"""
    if all(len(fam(x)) > 0 for x in dom):
        return UNIT
    return EMPTY

def imp(p, q):
    """p → q (propositions): same as ∀ _ : p, q"""
    return forall_prop(p, lambda _: q)

def name(s):
    if s == EMPTY:
        return "∅ (false)"
    if s == UNIT:
        return "{•} (true)"
    return f"{len(s)} elements"

print("Bool → Bool      :", name(arrow(BOOL, BOOL)))
print("Nat3 → Bool      :", name(arrow(NAT3, BOOL)))
print("Prop → Prop      :", name(arrow(PROP, PROP)))
print("False            :", name(EMPTY))
print("True → False     :", name(imp(UNIT, EMPTY)))
print("False → False    :", name(imp(EMPTY, EMPTY)))
print("True → True      :", name(imp(UNIT, UNIT)))
print("∀ p, p → p       :",
      name(forall_prop(PROP, lambda p: imp(p, p))))
print("∀ p, p           :",
      name(forall_prop(PROP, lambda p: p)))
print("∀ b : Bool, True :",
      name(forall_prop(BOOL, lambda b: UNIT)))

# every proposition's meaning has at most 1 element
# (proof irrelevance)
props = [EMPTY, UNIT, imp(UNIT, UNIT),
         forall_prop(PROP, lambda p: imp(p, p))]
print("propositions with 2 or more elements:",
      [q for q in props if len(q) >= 2])
