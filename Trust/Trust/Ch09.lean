/-! Chapter 9: Does It Say What We Mean? -/

namespace Ch09

-- 9.2 subtraction on natural numbers
#eval (2 - 3 : Nat)
#eval (2 - 3 : Int)

theorem sub_le' (a b : Nat) : a - b ≤ a :=
  Nat.sub_le a b

theorem not_sub_le : ¬ ∀ a b : Int, a - b ≤ a :=
  fun h => absurd (h 0 (-1)) (by decide)

-- division by zero
#eval (1 / 0 : Nat)

theorem div_zero_one : (1 : Nat) / 0 = 0 := rfl

-- 9.3 unsatisfiable hypotheses
theorem neg_sq (x : Nat) (h : x < 0) :
    x * x > 100 :=
  absurd h (Nat.not_lt_zero x)

end Ch09
