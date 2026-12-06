-- Chapter 12: ①, ②, and ③ joining them (correct)
namespace Good
def R (y x : Nat) : Prop := y = x + 1

noncomputable def f (x : Nat) (a : Acc R x) : Nat :=
  Acc.rec (motive := fun _ _ => Nat)
    (fun x _ ih => ih (x + 1) rfl) a

theorem step1 (a : Acc R 0) :
    f 0 a = f 0 (Acc.intro 0 (fun _ h => a.inv h)) :=
  rfl

theorem step2 (a : Acc R 0) :
    f 0 (Acc.intro 0 (fun _ h => a.inv h))
      = f 1 (a.inv rfl) :=
  rfl

theorem step3 (a : Acc R 0) :
    f 0 a = f 1 (a.inv rfl) :=
  (step1 a).trans (step2 a)
end Good
