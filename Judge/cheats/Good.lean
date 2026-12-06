-- solution file: anyone may write it (even AI)
def collatz (n : Nat) : Nat :=
  if n % 2 == 0 then n / 2 else 3 * n + 1

def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (collatz n)

theorem small : ∀ n, n < 11 → 0 < n →
    ∃ k, k < 21 ∧ iter k n = 1 := by
  decide
