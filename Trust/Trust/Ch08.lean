/-! Chapter 8: Counting the Loopholes -/

namespace Ch08

-- 8.3 partial
partial def spin (n : Nat) : Nat := spin (n + 1)

#print spin
#print axioms spin

-- 8.6 the standard three axioms
#print propext
#print Quot.sound
#print Classical.choice

#print axioms funext
#print axioms Classical.em

noncomputable def pick (h : ∃ n : Nat, n > 3) : Nat :=
  Classical.choose h

end Ch08
