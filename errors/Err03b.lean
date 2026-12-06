-- Ch. 3, 3.6: written normally, the elaborator stops
structure C where
  b : Bool

inductive W : Type where
  | mk (p : Bool)

inductive L (α : Type) (b : Bool) : Type where
  | mk

inductive E : W → Type where
  | mk (w : W) : L (E w) w.1.1 → E w
