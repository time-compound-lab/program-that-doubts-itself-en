import Lean
open Lean

-- Chapter 10: What Does the Kernel Check?
-- 10.1 the shape of terms the kernel receives
#print Expr

namespace Ch10

def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)

#eval show MetaM Unit from do
  let some (.defnInfo d) := (← getEnv).find? ``twice
    | throwError "not found"
  IO.println (repr d.value)

-- 10.2 kinds of declarations
#print Declaration

end Ch10
