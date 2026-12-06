-- Chapter 2, 2.4: n + 0 = n does not pass by rfl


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

theorem add_zero (n : N) : add n .zero = n := rfl
