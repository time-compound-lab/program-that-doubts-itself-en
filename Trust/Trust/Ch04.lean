/-! Chapter 4: Prop, Type, and Universes -/

namespace Ch04

-- 4.1 the type of types
#check Nat
#check Type
#check Type 1

-- Type : Type does not pass (error shown in the text)
-- #check (Type : Type)

-- 4.2 checking the size of universes
-- inductive Big : Type where
--   | mk : Type → Big

inductive Big : Type 1 where
  | mk : Type → Big

-- 4.3 the universe of propositions
#check Prop
#check (2 + 2 = 4 : Prop)
#print True
#print False
#check @False.rec

theorem anything (p : Prop) (h : False) : p :=
  False.rec (motive := fun _ => p) h

-- Sort
#check Sort 0
#check Sort 1

universe u

def myId {α : Sort u} (a : α) : α := a
#check myId 3
#check myId trivial

-- 4.4 proof irrelevance
example (p : Prop) (h1 h2 : p) : h1 = h2 := rfl

-- two Bool values are not equal (error in the text)
-- example (a b : Bool) : a = b := rfl

example : (Or.inl trivial : True ∨ True)
    = Or.inr trivial := rfl

-- 4.5 impredicative Prop
#check ∀ p : Prop, p → p
#check (α : Type) → α → α

theorem idProp : ∀ p : Prop, p → p :=
  fun _ h => h

#check idProp (∀ p : Prop, p → p) idProp

-- 4.6 values cannot be extracted from proofs
#check @Or.rec
#check @And.rec

-- extract a Bool from a proof of Or (error in text)
-- def pick (h : True ∨ True) : Bool :=
--   Or.rec (motive := fun _ => Bool)
--     (fun _ => true) (fun _ => false) h

example (h : True ∧ True) : Bool :=
  And.rec (motive := fun _ => Bool)
    (fun _ _ => true) h

-- 4.7 the exception: one way to build
#check @Acc.rec

end Ch04
