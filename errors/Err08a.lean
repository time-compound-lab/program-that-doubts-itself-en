-- Ch. 8, 8.2: axiom (not in this book's library)
axiom cheat : 1 = 2

theorem two_eq_three : 2 = 3 :=
  congrArg (· + 1) cheat

#print axioms two_eq_three
