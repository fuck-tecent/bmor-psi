import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTDefs
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Fiber
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.EulerGood

/-! Uniform estimates used to remove the second weight. -/

noncomputable section
namespace ShortAP
open Finset Filter
open scoped BigOperators Classical

namespace Decouple
def Clean {ι : Type} (X : ℕ) (η : ℝ) (A : ι → ℤ) (h : ℤ) : Prop :=
  let G := Sum.elim (fun _ : Unit => (0:ℤ)) A
  ∀ i j, EulerGood X η (h + G i - G j)

structure Bounds (X B : ℕ) (ν : ℤ → ℝ) (δ η : ℝ) (E J Y : Finset ℤ)
    {ι : Type} [Fintype ι] (A : ι → ℤ) (e : Bool) : Prop where
  tails : (𝔼 n ∈ E, 𝔼 m ∈ E, if Clean X η A (m-n) then (0:ℝ) else 1) ≤ 1 / (L X:ℝ)^80
  Umass : ∑ y ∈ Y, U ν A e y ≤ 100 * Z X
  Vvar : ∑ y ∈ Y, (𝔼 n ∈ E, (V ν A (n-y) - 2))^2 ≤ δ^2 * Z X
  VVmass : ∀ h, Clean X η A h → |h| ≤ 4*(X:ℤ) →
    ∑ x ∈ pairs J h, V ν A x * V ν A (x+h) ≤ 100 * Z X
  VVvar : ∀ h, Clean X η A h → |h| ≤ 4*(X:ℤ) →
    (X:ℝ) ≤ ((pairs E h).card:ℝ) * (L X : ℝ)^(2*B+100) →
    (∑ x ∈ pairs J h, V ν A x * V ν A (x+h) *
      (𝔼 n ∈ pairs E h, (U ν A e (n-x) - 1))^2) ≤ δ^4 * Z X

end Decouple
end ShortAP
