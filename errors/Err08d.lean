-- Chapter 8, 8.6: definitions using choice cannot run
def pick (h : ∃ n : Nat, n > 3) : Nat :=
  Classical.choose h
