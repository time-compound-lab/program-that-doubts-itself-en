-- Chapter 16: a small proof to check in Python
-- written with only Eq.rec and N.rec,
-- without standard library tools
namespace Small

inductive N where
  | zero : N
  | succ : N → N

noncomputable def add (m n : N) : N :=
  N.rec (motive := fun _ => N) n
    (fun _ r => .succ r) m

theorem cong (f : N → N) (a c : N) (e : a = c) :
    f a = f c :=
  Eq.rec (motive := fun x _ => f a = f x)
    (Eq.refl (f a)) e

theorem sym (a c : N) (e : a = c) : c = a :=
  Eq.rec (motive := fun x _ => x = a) (Eq.refl a) e

theorem trans (a c d : N) (e1 : a = c)
    (e2 : c = d) : a = d :=
  Eq.rec (motive := fun x _ => a = x) e1 e2

theorem add_zero (n : N) : add n .zero = n :=
  N.rec (motive := fun k => add k .zero = k)
    (Eq.refl N.zero)
    (fun k ih => cong .succ (add k .zero) k ih)
    n

theorem add_succ (m n : N) :
    add m (.succ n) = .succ (add m n) :=
  N.rec (motive := fun k =>
      add k (.succ n) = .succ (add k n))
    (Eq.refl (N.succ n))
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

end Small
