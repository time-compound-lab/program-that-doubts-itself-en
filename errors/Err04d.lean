-- Chapter 4, 4.6: extract a Bool from a proof of Or
def pick (h : True ∨ True) : Bool :=
  Or.rec (motive := fun _ => Bool)
    (fun _ => true) (fun _ => false) h
