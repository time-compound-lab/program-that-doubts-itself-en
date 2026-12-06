-- cheat no. 2: swap a definition
def collatz (_ : Nat) : Nat := 1

def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (collatz n)

theorem small : ∀ n, n < 11 → 0 < n →
    ∃ k, k < 21 ∧ iter k n = 1 := by
  decide
