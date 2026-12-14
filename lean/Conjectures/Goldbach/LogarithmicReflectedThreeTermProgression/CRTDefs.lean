import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Global

/-! Long residue intervals and products for the two orientations. -/

noncomputable section
namespace ShortAP
open Finset

def Long (X : ℕ) (J : Finset ℤ) : Prop :=
  (∃ l u b : ℤ, J = (Ioc l u).filter fun n => n % (W X : ℤ) = b) ∧
  (J.card : ℝ) ≤ 10 * Z X

def Within (X : ℕ) (x : ℤ) : Prop := (X : ℤ) ≤ 5*x ∧ x ≤ 2*(X : ℤ)

namespace Decouple

variable {ι : Type} [Fintype ι]

def V (ν : ℤ → ℝ) (A : ι → ℤ) (x : ℤ) : ℝ :=
  (1 + ν x) * ∏ i, ν (x + A i)

def U (ν : ℤ → ℝ) (A : ι → ℤ) (e : Bool) (y : ℤ) : ℝ :=
  (if e then ν y else 1) * ∏ i, ν (y - A i)

end Decouple
end ShortAP
