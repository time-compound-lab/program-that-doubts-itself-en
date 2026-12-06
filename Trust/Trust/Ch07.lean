import Lean
open Lean Elab Tactic

/-! Chapter 7: Writing a Lying Tactic -/

namespace Ch07

-- 7.1 the sorry-hiding tactic: errors/Err07c.lean
-- (no sorry is left in this book's library)

-- 7.2 a tactic that forces in an ill-typed term
elab "trust_me" : tactic => do
  let g ← getMainGoal
  g.assign (mkConst ``True.intro)

-- the error is shown in the text (errors/Err07a.lean)
-- theorem one_eq_two : 1 = 2 := by trust_me

-- exact checks its term (errors/Err07b.lean)
-- theorem one_eq_two' : 1 = 2 := by exact True.intro

-- where it is correct, trust_me passes too
theorem true_ok : True := by trust_me

#print true_ok

end Ch07
