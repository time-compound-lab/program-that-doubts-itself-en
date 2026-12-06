/-! Chapter 1: The Collatz Summer -/

namespace Ch01

-- halve if even; if odd, multiply by 3 and add 1
def collatz (n : Nat) : Nat :=
  if n % 2 == 0 then n / 2 else 3 * n + 1

-- steps until reaching 1 (fuel is a cutoff)
def steps : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n ≤ 1 then 0 else steps fuel (collatz n) + 1

#eval steps 1000 27

-- apply collatz k times
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (collatz n)

-- the conjecture, written correctly
def Conjecture : Prop :=
  ∀ n, 0 < n → ∃ k, iter k n = 1

-- the conjecture with "0 < n" forgotten
def Careless : Prop :=
  ∀ n, ∃ k, iter k n = 1

theorem stay_zero (k : Nat) :
    iter k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem not_careless : ¬ Careless := by
  intro h
  obtain ⟨k, hk⟩ := h 0
  rw [stay_zero k] at hk
  exact absurd hk (by decide)

#print axioms not_careless

end Ch01
