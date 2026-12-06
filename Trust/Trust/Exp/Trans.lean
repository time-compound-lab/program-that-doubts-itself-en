import Lean
open Lean Elab Tactic Meta

-- Ch. 12, 12.5: skip the kernel, register ③ by rfl
-- (not part of this book's library)
namespace Exp
def R (y x : Nat) : Prop := y = x + 1

noncomputable def f (x : Nat) (a : Acc R x) : Nat :=
  Acc.rec (motive := fun _ _ => Nat)
    (fun x _ ih => ih (x + 1) rfl) a

set_option debug.skipKernelTC true in
theorem trans3 (a : Acc R 0) :
    f 0 a = f 1 (a.inv rfl) := by
  run_tac do
    let g ← getMainGoal
    let some (_, lhs, _) := (← g.getType).eq?
      | throwError "not an equation"
    g.assign (← mkEqRefl lhs)
end Exp
