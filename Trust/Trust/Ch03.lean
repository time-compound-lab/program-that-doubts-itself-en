/-! Chapter 3: Inductive Types and Recursors -/

namespace Ch03

-- 3.1 the kernel gets "a list of ways to build"
inductive N where
  | zero : N
  | succ : N → N

#print N

inductive Color where
  | red | green | blue

#check @Color.rec

-- 3.2 the recursor the kernel builds, and its rules
#print N.rec

example (z : Nat) (s : N → Nat → Nat) :
    N.rec (motive := fun _ => Nat) z s .zero
      = z := rfl

example (z : Nat) (s : N → Nat → Nat) (n : N) :
    N.rec (motive := fun _ => Nat) z s (.succ n)
      = s n (N.rec (motive := fun _ => Nat) z s n) :=
  rfl

noncomputable def double : N → N :=
  N.rec .zero (fun _ r => .succ (.succ r))

#reduce double (.succ (.succ .zero))

-- 3.3 other tools are built from the recursor
#print N.casesOn

-- 3.4 definitions the kernel refuses (error in text)
-- inductive Bad where
--   | mk : (Bad → False) → Bad

-- 3.5 nested inductive types
inductive Tree where
  | node : List Tree → Tree

#check @Tree.rec

mutual
  inductive Tree' where
    | node : Forest → Tree'
  inductive Forest where
    | nil : Forest
    | cons : Tree' → Forest → Forest
end

#check @Tree'.rec

-- 3.6 the vanishing parameter
inductive L (α : Type) (b : Bool) : Type where
  | mk

#print L

end Ch03
