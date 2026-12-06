-- Chapter 7, 7.2: the kernel rejects a lying term
import Lean
open Lean Elab Tactic

elab "trust_me" : tactic => do
  let g ← getMainGoal
  g.assign (mkConst ``True.intro)

theorem one_eq_two : 1 = 2 := by trust_me

#print axioms one_eq_two
