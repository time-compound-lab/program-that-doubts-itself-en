-- challenge file: the only file a human reads
def collatz (n : Nat) : Nat :=
  if n % 2 == 0 then n / 2 else 3 * n + 1

def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (collatz n)

-- 1 through 10 reach 1 within 20 steps
theorem small : ∀ n, n < 11 → 0 < n →
    ∃ k, k < 21 ∧ iter k n = 1 := by
  sorry
