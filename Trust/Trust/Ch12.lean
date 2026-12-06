/-! Chapter 12: A = B, B = C, Yet A ≠ C -/

namespace Ch12

-- 12.1 preparation
def R (y x : Nat) : Prop := y = x + 1

noncomputable def f (x : Nat) (a : Acc R x) : Nat :=
  Acc.rec (motive := fun _ _ => Nat)
    (fun x _ ih => ih (x + 1) rfl) a

-- 12.2 ① proof irrelevance
theorem step1 (a : Acc R 0) :
    f 0 a = f 0 (Acc.intro 0 (fun _ h => a.inv h)) :=
  rfl

-- 12.3 ② recursor computation
theorem step2 (a : Acc R 0) :
    f 0 (Acc.intro 0 (fun _ h => a.inv h))
      = f 1 (a.inv rfl) :=
  rfl

-- 12.4 ③ does not pass by rfl (errors/Err12a.lean)

-- used in Chapter 13: join ① and ②
theorem step3 (a : Acc R 0) :
    f 0 a = f 1 (a.inv rfl) :=
  (step1 a).trans (step2 a)

#print axioms step3

end Ch12
