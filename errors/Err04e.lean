-- Ch. 4, 4.5: Type's identity can't take its own type
def idType : (α : Type) → α → α :=
  fun _ a => a

#check idType ((α : Type) → α → α) idType
