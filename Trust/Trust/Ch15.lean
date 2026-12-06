/-! Chapter 15: Universes and Inaccessibles -/

namespace Ch15

-- 15.1 building function types stays inside Type
#check ((Nat → Nat) → Nat)
#check ((n : Nat) → Fin n → Bool)

-- whatever takes Type goes up one level
#check (Type → Nat)
#check ((α : Type) → List α)

end Ch15
