/-! Chapter 11: It Halts, So It Doesn't Lie -/

namespace Ch11

-- 11.2 non-halting definitions refused (Err11a)
-- def bad (n : Nat) : Nat := bad n + 1

-- 11.3 define by proving it halts
def log2 (n : Nat) : Nat :=
  if n < 2 then 0 else log2 (n / 2) + 1

#eval log2 1000
#print log2

-- recursion that decreases (m, n) lexicographically
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

#eval ack 2 3

#print WellFounded

-- decide gets stuck (errors/Err11b.lean)
-- example : log2 8 = 3 := by decide

example : log2 8 = 3 := by decide +kernel

unseal log2 in
example : log2 8 = 3 := rfl

end Ch11
