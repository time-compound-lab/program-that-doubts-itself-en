-- Ch. 8, 8.3: unsafe definitions not in theorems
unsafe def loop : Nat → Nat := fun n => loop n

theorem useLoop : loop 0 = loop 0 := rfl
