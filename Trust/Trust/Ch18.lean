/-! Chapter 18: Gödel's Wall -/

namespace Ch18

-- 18.2 a small type system (previous book's STLC)
inductive Ty where
  | bot : Ty
  | arr : Ty → Ty → Ty

-- variables: a variable of type a in context Γ
inductive Var : List Ty → Ty → Type where
  | here {Γ a} : Var (a :: Γ) a
  | there {Γ a b} : Var Γ a → Var (b :: Γ) a

-- terms: a term of type a in context Γ
inductive Tm : List Ty → Ty → Type where
  | var {Γ a} : Var Γ a → Tm Γ a
  | lam {Γ a b} : Tm (a :: Γ) b → Tm Γ (.arr a b)
  | app {Γ a b} : Tm Γ (.arr a b) → Tm Γ a → Tm Γ b

-- meaning of types: ⊥ is empty, arrows are functions
def Ty.den : Ty → Type
  | .bot => Empty
  | .arr a b => a.den → b.den

-- meaning of contexts: a tuple of variable values
def Env : List Ty → Type
  | [] => Unit
  | a :: Γ => a.den × Env Γ

def Var.den {Γ a} : Var Γ a → Env Γ → a.den
  | .here, (x, _) => x
  | .there v, (_, ρ) => v.den ρ

-- meaning of terms: an element of the type's meaning
def Tm.den {Γ a} : Tm Γ a → Env Γ → a.den
  | .var v, ρ => v.den ρ
  | .lam t, ρ => fun x => t.den (x, ρ)
  | .app f x, ρ => f.den ρ (x.den ρ)

-- consistency: no term of type ⊥ without a context
theorem consistent (t : Tm [] .bot) : False :=
  nomatch t.den ()

#print axioms consistent

-- a term of ⊥ → ⊥ can be built
def idBot : Tm [] (.arr .bot .bot) :=
  .lam (.var .here)

end Ch18
