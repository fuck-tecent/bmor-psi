import Conjectures.Goldbach.Ogp12FactorWeighted.FwPSource

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

/- The correlation hypothesis below is the statement of
   Conjectures.QuadraticPrimes.FiE1Correlation. -/
theorem from_correlation
    (e1 : (∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime], 2 < p →
    let V := ZMod p × ZMod p
    let N := fun x : V => x.1^2 + x.2^2
    ∀ a : ZMod p, a ≠ 0 →
    let b := fun x : V => a / N x
    let D := fun (x z : V) => 4*b x*b z - (N (x-z)-b x-b z)^2
    let χ := quadraticChar (ZMod p)
    let U := Finset.univ.filter (fun z : V => N z ≠ 0)
    ∀ x ∈ U, ∃ bad : Finset V, (bad.card : ℝ) ≤ B*p ∧
      ∀ y ∈ U, y ∉ bad → |(((∑ z ∈ U, χ (D x z * D y z)) : ℤ) : ℝ)| ≤ A*p*Real.sqrt p)) : ∃ C : ℝ, 0 ≤ C ∧ Spec C := by
  obtain ⟨A,B,hA,hB,he⟩ := e1
  refine ⟨10+A+B,by linarith,?_⟩
  intro p _ a hp ha
  exact (Conjectures.QuadraticPrimes.FiConicOperatorSpectralNorm.1 p a hp ha).2
    A B hA hB (he p hp a ha)

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
