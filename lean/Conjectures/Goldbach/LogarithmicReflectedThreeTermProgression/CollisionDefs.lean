import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LocalDefs

/-! Configurations of the local moments and directional squares. -/

noncomputable section
namespace ShortAP

open Finset

def loss {α β γ : Type} [Fintype β] [DecidableEq γ] (F : α → β → γ) (x : α) : ℕ :=
  Fintype.card β - (univ.image (F x)).card

section Cyclic
variable {q : ℕ} [NeZero q]

def formsSix (x : Fin 6 → ZMod q) (i : Fin 12) : ZMod q :=
  let j : Fin 6 := ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩
  if i.val < 6 then x j else mid (x j) (x (j+1))

def formsP (z : ZMod q) (x : Fin 2 → ZMod q) : Fin 5 → ZMod q :=
  ![z,z+x 0,z-x 0,z+x 1,z-x 1]

def formsT (z : ZMod q) (x : Fin 4 → ZMod q) : Fin 7 → ZMod q :=
  ![z,z+x 0,z+x 1,z+x 0+x 1,z+x 2,z+x 3,z+x 2+x 3]

def formsEnergy (z : ZMod q) (x : Fin 2 → ZMod q) : Fin 4 → ZMod q :=
  ![z,z+x 0,z+x 1,z+x 0+x 1]

end Cyclic

section Lift
variable {L : Type} {a b : ℕ}

def formsS1 (A : L → Fin a → ℤ) (B : L → Fin b → ℤ) (r s : ℤ) (l : L) (h : ℤ) :
    Bool ⊕ Fin a ⊕ Bool × Fin b → ℤ :=
  Sum.elim (fun i => if i then -r*h else 0)
    (Sum.elim (A l) (fun i => if i.1 then B l i.2+(s-r)*h else B l i.2))

def formsS2 (A : L → Fin a → ℤ) (B : L → Fin b → ℤ) (r s : ℤ) (l : L) (h k : ℤ) :
    Bool × Bool ⊕ Bool × Fin a ⊕ Bool × Fin b → ℤ :=
  Sum.elim (fun i => (if i.1 then -r*h else 0) + (if i.2 then -s*k else 0))
    (Sum.elim (fun i => if i.1 then A l i.2+(r-s)*k else A l i.2)
      (fun i => if i.1 then B l i.2+(s-r)*h else B l i.2))

end Lift

end ShortAP
