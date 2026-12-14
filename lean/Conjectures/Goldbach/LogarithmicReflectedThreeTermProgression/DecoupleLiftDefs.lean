import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalDefs
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LiftDefs
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTDefs
noncomputable section
namespace ShortAP.Decouple
open Finset Filter ShortAP.Directional
open scoped BigOperators

def Reflected {d a b : ℕ} (q X : ℕ) (A : Vec d → Fin a → ℤ)
    (B : Vec d → Fin b → ℤ) (ν : ℤ → ℝ) (E J Y : Finset ℤ) (ε : ℝ) : Prop :=
  ∀ (e : Bool) (K : Vec d → ℤ → ℝ),
    (∀ l ∈ box d q, ∀ y ∈ Y, K l y ≠ 0 → nice A B l) →
    (∀ l ∈ box d q, ∀ y ∈ Y, 0 ≤ K l y ∧
       K l y ≤ (if e then ν y else 1) *
         (∏ i, ν (y - (W X:ℤ)*A l i)) * (∏ i, ν (y - (W X:ℤ)*B l i))) →
    |(𝔼 l ∈ box d q, 𝔼 N ∈ E,
       (∑ x ∈ J, target A B (W X) ν (f X) l x * K l (N-x)) / Z X)| ≤ ε

end ShortAP.Decouple
