import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LocalDefs

/-! Integral lifts of the short variables, before and after a directional shift. -/
noncomputable section
namespace ShortAP.Directional
open Finset
open scoped BigOperators

abbrev Vec (m : ℕ) := Fin m → ℤ

def segment (q : ℕ) := Ico (0 : ℤ) q

def box (m q : ℕ) : Finset (Vec m) :=
  Fintype.piFinset (fun _ : Fin m => segment q)

variable {m a b : ℕ}

def move (h : ℤ) (l : Vec m) : Vec m := fun i => l i + h

def LinearShift (A : Vec m → Fin a → ℤ) (r : ℤ) : Prop :=
  ∀ l h i, A (move h l) i = A l i + r*h

def nice (A : Vec m → Fin a → ℤ) (B : Vec m → Fin b → ℤ) (l : Vec m) : Prop :=
  Function.Injective (Sum.elim (fun _ : Unit => (0 : ℤ)) (Sum.elim (A l) (B l)))

def target (A : Vec m → Fin a → ℤ) (B : Vec m → Fin b → ℤ) (W : ℤ)
    (ν f : ℤ → ℝ) (l : Vec m) (x : ℤ) : ℝ :=
  (ν x - 1) * (∏ i, f (x + W*A l i)) * (∏ i, f (x + W*B l i))

def TestBound (q : ℕ) (A : Vec m → Fin a → ℤ) (B : Vec m → Fin b → ℤ)
    (W : ℤ) (ν f : ℤ → ℝ) (E J : Finset ℤ) (Z ε : ℝ) : Prop :=
  ∀ D : Vec m → ℤ → ℝ, (∀ l y, |D l y| ≤ 3) →
    (∀ l ∈ box m q, ∀ y, D l y ≠ 0 → nice A B l) →
    |(𝔼 l ∈ box m q, 𝔼 N ∈ E, (∑ x ∈ J, target A B W ν f l x * D l (N-x)) / Z)| ≤ ε

end ShortAP.Directional
