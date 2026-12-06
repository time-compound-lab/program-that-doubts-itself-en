-- Ch. 8, 8.4–8.5: implemented_by and native_decide
-- (not part of this book's library)
def realAnswer : Bool := true

@[implemented_by realAnswer]
def answer : Bool := false

#eval answer

example : answer = false := rfl

theorem fake : answer = true := by native_decide

#print fake
#print axioms fake
#print fake._native.native_decide.ax_1_1

theorem boom : False := by
  have h : answer = false := rfl
  rw [fake] at h
  cases h

#print axioms boom

theorem big : 2 ^ 20 % 7 = 4 := by native_decide

#print axioms big
