import Lean
open Lean Elab Command

/-! Chapter 6: The Output of Automation -/

namespace Ch06

-- count a term's nodes (adding auxiliary theorems)
partial def nodes (env : Environment) (root : Name) :
    Expr → Nat
  | .app f a =>
    nodes env root f + nodes env root a + 1
  | .lam _ t b _ | .forallE _ t b _ =>
    nodes env root t + nodes env root b + 1
  | .letE _ t v b _ =>
    nodes env root t + nodes env root v
      + nodes env root b + 1
  | .mdata _ e => nodes env root e
  | .proj _ _ e => nodes env root e + 1
  | .const n _ =>
    match env.find? n with
    | some (.thmInfo t) =>
      if root.isPrefixOf n && n != root then
        nodes env root t.value + 1
      else 1
    | _ => 1
  | _ => 1

elab "#size " id:ident : command => do
  let n ← liftCoreM <|
    realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  let some (.thmInfo t) := env.find? n
    | throwError "not a theorem"
  logInfo m!"{n}: {nodes env n t.value}"

-- 6.1 simp
theorem s1 (a : Nat) : a + 0 = a := by simp

#print s1
#print axioms s1

theorem s2 (a b : Nat) : a + 0 + b * 1 = b + a := by
  simp [Nat.add_comm]

#print s2
#size s1
#size s2

-- 6.2 omega
theorem byHand (x y : Nat) (h : x < y) :
    x + 1 ≤ y := h

theorem byOmega (x y : Nat) (h : x < y) :
    x + 1 ≤ y := by omega

#size byHand
#size byOmega
#print byOmega
#print axioms byOmega

theorem coins (x y : Nat) (h1 : 2 * x + 3 * y = 12)
    (h2 : x ≥ 3) : y ≤ 2 := by omega

#size coins

-- 6.3 decide
theorem d1 : 2 ^ 64 % 7 = 2 := by decide

#print d1
#print axioms d1
#size d1

theorem d2 : ∀ x, x < 50 → x * x ≠ 2000 := by decide

#size d2

end Ch06
