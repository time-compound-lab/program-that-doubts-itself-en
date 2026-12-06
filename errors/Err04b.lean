-- Chapter 4, 4.2: the size of universes
inductive Big : Type where
  | mk : Type → Big
