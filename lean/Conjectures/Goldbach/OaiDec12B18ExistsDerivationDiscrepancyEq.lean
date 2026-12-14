import Mathlib
import Conjectures.Goldbach.OaiDec12B19Schanuel

/-
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Discrepancy.lean#L67
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Fields/Kaehler.lean
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
For v4.36.0 separate the extension from finite tuples to a basis
from the finite discrepancy theorem used in the proof of Schanuel.
-/

namespace ExponentialDiscrepancy
noncomputable section
open Complex KaehlerDifferential Module

/-- Arbitrary data can be interpolated on every finite independent tuple. -/
def Interpolates : Prop :=
  ∀ {ι : Type} [Finite ι] (z : ι → ℂ), LinearIndependent ℚ z →
    ∀ y : ι → ℂ, ∃ δ : Derivation ℚ ℂ ℂ,
      ∀ i, δ (z i) - δ (exp (z i)) / exp (z i) = y i

/-- The discrepancy of the universal derivation with the exponential chain rule. -/
noncomputable def discrepancy (z : ℂ) : Ω[ℂ⁄ℚ] :=
  D ℚ ℂ z - (exp z)⁻¹ • D ℚ ℂ (exp z)

/-- The exponential discrepancy as a rational linear map. -/
def discrepancyLinear : ℂ →ₗ[ℚ] Ω[ℂ⁄ℚ] :=
  AddMonoidHom.toRatLinearMap {
    toFun := discrepancy
    map_zero' := by simp [discrepancy]
    map_add' x y := by
      have hx := exp_ne_zero x
      have hy := exp_ne_zero y
      have ex : (exp x * exp y)⁻¹ * exp x = (exp y)⁻¹ := by field_simp
      have ey : (exp x * exp y)⁻¹ * exp y = (exp x)⁻¹ := by field_simp
      rw [discrepancy, discrepancy, discrepancy, map_add, exp_add, Derivation.leibniz,
        smul_add, smul_smul, smul_smul, ex, ey]
      abel
  }

@[simp] theorem discrepancyLinear_apply (z : ℂ) :
    discrepancyLinear z = discrepancy z := rfl

private theorem linearIndependent_discrepancy (h : Interpolates) {ι : Type} [Finite ι] (z : ι → ℂ)
    (hz : LinearIndependent ℚ z) : LinearIndependent ℂ (discrepancy ∘ z) := by
  apply OAI.NumberTheory.Transcendence.Fields.li_iff_dual.mpr
  intro y
  obtain ⟨δ, hδ⟩ := h z hz y
  refine ⟨δ.liftKaehlerDifferential, fun i => ?_⟩
  rw [Function.comp_apply, discrepancy, map_sub, map_smul, smul_eq_mul, ← div_eq_inv_mul,
    Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
  exact hδ i

/-- One rational field derivation realizes the given additive map as its
exponential discrepancy on all complex numbers. -/
theorem extend (h : Interpolates) (f : ℂ →+ ℂ) :
    ∃ δ : Derivation ℚ ℂ ℂ, ∀ z : ℂ, δ z - δ (exp z) / exp z = f z := by
  let b := Module.Free.chooseBasis ℚ ℂ
  have li : LinearIndependent ℂ (discrepancy ∘ b) :=
    linearIndependent_iff_finset_linearIndependent.mpr fun s =>
      linearIndependent_discrepancy h _
        (linearIndependent_iff_finset_linearIndependent.mp b.linearIndependent s)
  obtain ⟨g, hg⟩ := OAI.NumberTheory.Transcendence.Fields.exists_linearMap li (f ∘ b)
  have hg' : (g.restrictScalars ℚ).comp discrepancyLinear = f.toRatLinearMap := b.ext hg
  refine ⟨linearMapEquivDerivation ℚ ℂ g, fun z => ?_⟩
  have hz : g (discrepancy z) = f z := DFunLike.congr_fun hg' z
  rw [← hz, discrepancy, map_sub, map_smul, smul_eq_mul, div_eq_inv_mul]
  rfl

end
end ExponentialDiscrepancy

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Schanuel

theorem Conjectures.Goldbach.OaiDec12B18ExistsDerivationDiscrepancyEq : (by
  classical
  exact
    ∀ (f : ℂ →+ ℂ), ∃ δ : Derivation ℚ ℂ ℂ, ∀ z : ℂ, δ z - δ (Complex.exp z) / Complex.exp z = f z) := by
  classical
  refine ExponentialDiscrepancy.extend ?_
  intro ι _ z hz y
  have hr := Ax.disc_complex Exponential.LogAI.assembled NoCounterexample.holds z hz
  obtain ⟨δ, hδ⟩ := LinearMap.range_eq_top.mp hr y
  exact ⟨δ, fun i => congrFun hδ i⟩
