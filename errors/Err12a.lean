-- Chapter 12, 12.4: ③ by rfl
def R (y x : Nat) : Prop := y = x + 1

noncomputable def f (x : Nat) (a : Acc R x) : Nat :=
  Acc.rec (motive := fun _ _ => Nat)
    (fun x _ ih => ih (x + 1) rfl) a

theorem step3 (a : Acc R 0) :
    f 0 a = f 1 (a.inv rfl) :=
  rfl
