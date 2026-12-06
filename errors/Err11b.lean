-- Ch. 11, 11.3: well-founded definitions not unfolded
def log2 (n : Nat) : Nat :=
  if n < 2 then 0 else log2 (n / 2) + 1

example : log2 8 = 3 := by decide
