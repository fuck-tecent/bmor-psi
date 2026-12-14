import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part000TatePi
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part002Pair

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Numerical.Independence
section

/-! Headline independence from log/exponential independence. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Complex IntermediateField

universe u

theorem LogAI.ai_with_pi (h : LogAI.{u}) {ι : Type u} {ℓ : ι → ℂ}
    (hm : ∀ i, exp (ℓ i) ∈ qbar)
    (hi : LinearIndependent ℚ (fun i : Option ι => i.elim tatePeriod ℓ)) :
    AlgebraicIndependent qbar (fun i : Option ι => i.elim (Real.pi : ℂ) ℓ) := by
  have ht := h _ _ (by rintro (_ | i); simp; exact hm i) hi
  rw [ai_option_iff, Transcendental, ← mem_acl] at ht ⊢
  rwa [← tatePeriod_mem_iff_pi]

theorem PiAndPrimeLogs.assemblyStep : LogAI.{0} → PiAndPrimeLogs :=
  fun h => h.ai_with_pi (fun p => primeLog_mem_logSpace p)
    linearIndependent_tatePeriod_primeLog

theorem pi_mem_logField : (Real.pi : ℂ) ∈ logField :=
  (tatePeriod_mem_iff_pi _).mp (mem_logField (by simp))

theorem PiAndPrimeLogs.pi (h : PiAndPrimeLogs) : Transcendental qbar (Real.pi : ℂ) :=
  AlgebraicIndependent.transcendental h none

theorem ExpAndPi.assemblyStep : PiAndPrimeLogs → ExpOverLog → ExpAndPi := by
  intro h h' β hβ hβ0
  rw [ai_pair_iff]
  exact ⟨h.pi, fun halg => h' ⟨β, hβ⟩ (Subtype.coe_ne_coe.mp hβ0)
    (halg.mono_base (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr pi_mem_logField)))⟩

end OAI.NumberTheory.Transcendence.Exponential

end
end
