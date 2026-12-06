-- Ch. 3, 3.6: ill-typed term in a vanishing parameter
import Lean
open Lean Elab Command

structure C where
  b : Bool

inductive W : Type where
  | mk (p : Bool)

inductive L (α : Type) (b : Bool) : Type where
  | mk

def send : CommandElabM Unit := do
  let w := mkBVar 0
  -- w.1.1: unpack W's field (a Bool) as if it were C
  let bad := mkProj ``C 0 (mkProj ``C 0 w)
  -- the type of E: W → Type
  let ty := mkForall `w .default (mkConst ``W)
    (mkSort 1)
  -- the type of E.mk: (w : W) → L (E w) w.1.1 → E w
  let arg := mkApp2 (mkConst ``L)
    (mkApp (mkConst `E) w) bad
  let ctor := mkForall `w .default (mkConst ``W)
    (mkForall `l .default arg
      (mkApp (mkConst `E) (mkBVar 1)))
  logInfo ctor
  -- skip the elaborator and hand it to the kernel
  liftCoreM <| addDecl <| .inductDecl [] 1
    [{ name := `E, type := ty,
       ctors := [{ name := `E.mk, type := ctor }] }]
    false
  logInfo "E accepted"

elab "send_E" : command => send

send_E
