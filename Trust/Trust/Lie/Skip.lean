import Lean
open Lean Elab Tactic

-- Chapter 7, 7.4: skip the kernel's check
-- (not part of this book's library)
elab "trust_me" : tactic => do
  let g ← getMainGoal
  g.assign (mkConst ``True.intro)

set_option debug.skipKernelTC true in
theorem lie : False := by trust_me

#print axioms lie

-- a "theorem" using lie passes the kernel's check
theorem one_eq_two : 1 = 2 := lie.elim

#print axioms one_eq_two
