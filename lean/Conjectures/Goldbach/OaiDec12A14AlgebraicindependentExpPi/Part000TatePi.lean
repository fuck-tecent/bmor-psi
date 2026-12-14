import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.TatePi
section

/-! Switching between π and the Tate period. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence

theorem I_mem_field (K : IntermediateField qbar ℂ) : Complex.I ∈ K :=
  K.algebraMap_mem ⟨Complex.I, Complex.isIntegral_I ℚ⟩

theorem tatePeriod_mem_iff_pi (K : IntermediateField qbar ℂ) :
    tatePeriod ∈ K ↔ (Real.pi : ℂ) ∈ K := by
  constructor
  · intro h
    rw [show (Real.pi : ℂ) = (tatePeriod / Complex.I) / 2 by
      rw [tatePeriod, mul_div_cancel_right₀ _ Complex.I_ne_zero]; ring]
    exact K.div_mem (K.div_mem h (I_mem_field K)) (by simp)
  · exact fun h => K.mul_mem (K.mul_mem (by simp) h) (I_mem_field K)

end OAI.NumberTheory.Transcendence

end
end
