-- Chapter 2, 2.7: pass a wrong proof for the case 0


-- 2.2 defining the natural numbers ourselves
inductive N where
  | zero : N
  | succ : N → N

def two : N := .succ (.succ .zero)
def three : N := .succ two

#check N.succ two

def add : N → N → N
  | .zero, n => n
  | .succ k, n => .succ (add k n)

#check @N.rec

theorem cong (f : N → N) (a c : N) (e : a = c) :
    f a = f c :=
  Eq.subst (motive := fun x => f a = f x) e rfl

theorem sym (a c : N) (e : a = c) : c = a :=
  Eq.subst (motive := fun x => x = a) e rfl

theorem trans (a c d : N) (e1 : a = c)
    (e2 : c = d) : a = d :=
  Eq.subst (motive := fun x => a = x) e2 e1

theorem add_zero (n : N) : add n .zero = n :=
  N.rec (motive := fun k => add k .zero = k)
    rfl
    (fun k ih => cong .succ (add k .zero) k ih)
    n

-- 2.6 commutativity of addition
theorem add_succ (m n : N) :
    add m (.succ n) = .succ (add m n) :=
  N.rec (motive := fun k =>
      add k (.succ n) = .succ (add k n))
    rfl
    (fun k ih => cong .succ (add k (.succ n))
      (.succ (add k n)) ih)
    m

theorem add_comm (m n : N) : add m n = add n m :=
  N.rec (motive := fun k => add k n = add n k)
    (sym (add n .zero) n (add_zero n))
    (fun k ih =>
      trans (.succ (add k n)) (.succ (add n k))
        (add n (.succ k))
        (cong .succ (add k n) (add n k) ih)
        (sym (add n (.succ k)) (.succ (add n k))
          (add_succ n k)))
    m

#print axioms add_comm


theorem bad (m n : N) : add m n = add n m :=
  N.rec (motive := fun k => add k n = add n k)
    (add_zero n)
    (fun k ih =>
      (congrArg N.succ ih).trans (add_succ n k).symm)
    m
