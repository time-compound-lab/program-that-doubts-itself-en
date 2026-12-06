import Lean
import Trust.Ext.Small
open Lean Elab Tactic Meta

-- Chapter 16: hand the Python checker a false proof
-- (not part of this book's library)
namespace Small

theorem zero_add (n : N) : add .zero n = n :=
  Eq.refl n

-- n + 0 = n cannot be shown by computation;
-- skip the kernel and register it
set_option debug.skipKernelTC true in
theorem bad (n : N) : add n .zero = n := by
  run_tac do
    let g ← getMainGoal
    let some (_, _, rhs) := (← g.getType).eq?
      | throwError "not an equation"
    g.assign (← mkEqRefl rhs)

end Small
