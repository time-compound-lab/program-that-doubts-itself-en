-- Chapter 7, 7.1: a tactic that hides sorry
macro "obviously" : tactic => `(tactic| sorry)

theorem no_cubes (x y z : Nat) :
    x ^ 3 + y ^ 3 ≠ z ^ 3 := by obviously

#print axioms no_cubes
