import Trust.Ch12

/-! Chapter 13: Only Completeness Broke -/

namespace Ch13
open Ch12

-- 13.1 ③ can be proved as a proposition
#print step3
#print axioms step3

-- rewrite using the equality
example (a : Acc R 0) (P : Nat → Prop)
    (h : P (f 1 (a.inv rfl))) : P (f 0 a) :=
  (step3 a) ▸ h

end Ch13
