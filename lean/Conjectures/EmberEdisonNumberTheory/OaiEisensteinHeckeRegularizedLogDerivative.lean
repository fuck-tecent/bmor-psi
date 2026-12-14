import Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeThetaIdelicAgreement
import Conjectures.EmberEdisonNumberTheory.OaiHeckeLineOneNonvanishing
import Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckePrincipalPole

/- Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Original modules DirichletL/Hecke/BoundaryIntegration and DirichletL/Hecke/LogDerivative.
SPDX-License-Identifier: Apache-2.0. -/

namespace OAI.SevenEighths.HeckeFamily

open OAI.NumberTheory.Transcendence.Arith

theorem LFunction_ne_zero_of_one_le_re (χ : Character) {s : ℂ}
    (hs : 1 ≤ s.re) (hpole : s ≠ 1 ∨ χ.residue ≠ 1) : LFunction χ s ≠ 0 := by
  letI : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have hs₀ : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  obtain ⟨ψ, S, hNonprincipal, hEq⟩ := LFunction_eq_idelic χ
  rw [hEq s hs₀ hpole]
  rcases eq_or_lt_of_le hs with hs | hs
  · exact Conjectures.EmberEdisonNumberTheory.OaiHeckeLineOneNonvanishing
      K ψ S s hs.symm (hpole.imp id hNonprincipal)
  · exact ψ.L_ne_zero S hs

end OAI.SevenEighths.HeckeFamily

namespace OAI.SevenEighths.HeckeLogDerivative

noncomputable section

open Filter HeckeFamily
open scoped Classical Topology

/-- The negative logarithmic derivative with the simple principal pole removed. -/
def poleSubtracted (χ : Character) (s : ℂ) : ℂ :=
  if χ.residue = 1 then
    -deriv (HeckeOrigin.poleRemoved χ) s / HeckeOrigin.poleRemoved χ s
  else -deriv (LFunction χ) s / LFunction χ s

theorem poleRemoved_ne_zero_boundary (χ : Character) (hχ : χ.residue = 1)
    {s : ℂ} (hs : 1 ≤ s.re) : HeckeOrigin.poleRemoved χ s ≠ 0 := by
  by_cases hs₁ : s = 1
  · subst s
    exact HeckeOrigin.poleRemoved_one_ne_zero χ hχ
  · have hs₀ : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    rw [HeckeOrigin.poleRemoved_eq χ hs₀ hs₁]
    exact mul_ne_zero (sub_ne_zero.mpr hs₁) (LFunction_ne_zero_of_one_le_re χ hs (Or.inl hs₁))

theorem poleSubtracted_analyticAt (χ : Character) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (poleSubtracted χ) s := by
  by_cases hχ : χ.residue = 1
  · have heq : poleSubtracted χ = fun z =>
        -deriv (HeckeOrigin.poleRemoved χ) z / HeckeOrigin.poleRemoved χ z := by
      funext z
      simp [poleSubtracted, hχ]
    rw [heq]
    have ha := (HeckeOrigin.poleRemoved_entire χ).analyticAt s
    exact ha.deriv.neg.div ha (poleRemoved_ne_zero_boundary χ hχ hs)
  · have heq : poleSubtracted χ = fun z => -deriv (LFunction χ) z / LFunction χ z := by
      funext z
      simp [poleSubtracted, hχ]
    rw [heq]
    have ha := (LFunction_entire_nonprincipal χ hχ).analyticAt s
    exact ha.deriv.neg.div ha (LFunction_ne_zero_of_one_le_re χ hs (Or.inr hχ))

theorem poleSubtracted_continuousOn (χ : Character) :
    ContinuousOn (poleSubtracted χ) {s : ℂ | 1 ≤ s.re} :=
  fun _ hs => (poleSubtracted_analyticAt χ hs).continuousAt.continuousWithinAt

theorem poleRemoved_deriv (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    deriv (HeckeOrigin.poleRemoved χ) s = LFunction χ s + (s - 1) * deriv (LFunction χ) s := by
  have h0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have h1 : s ≠ 1 := by
    rintro rfl
    norm_num at hs
  have heq : HeckeOrigin.poleRemoved χ =ᶠ[nhds s] (fun z => (z - 1) * LFunction χ z) := by
    filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds hs] with z hz
    exact HeckeOrigin.poleRemoved_eq χ
      (by intro h; norm_num [h] at hz) (by intro h; norm_num [h] at hz)
  rw [heq.deriv_eq]
  have hd := (LFunction_differentiableAt χ h0 (Or.inl h1)).hasDerivAt
  have hh := ((hasDerivAt_id s).sub_const 1 |>.mul hd).deriv
  have hfun : ((fun x : ℂ => id x - 1) * LFunction χ) =
      (fun z => (z - 1) * LFunction χ z) := rfl
  rw [hfun] at hh
  simpa only [one_mul, id_eq] using hh

theorem poleSubtracted_eq (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    poleSubtracted χ s = -deriv (LFunction χ) s / LFunction χ s -
      (if χ.residue = 1 then (1 : ℂ) / (s - 1) else 0) := by
  by_cases hχ : χ.residue = 1
  · simp only [poleSubtracted, hχ, if_true]
    have h0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    have h1 : s ≠ 1 := by
      rintro rfl
      norm_num at hs
    rw [poleRemoved_deriv χ hs, HeckeOrigin.poleRemoved_eq χ h0 h1]
    have hn := LFunction_ne_zero_of_one_le_re χ hs.le (Or.inl h1)
    field_simp [sub_ne_zero.mpr h1, hn] <;> ring
  · simp [poleSubtracted, hχ]

end

end OAI.SevenEighths.HeckeLogDerivative

open OAI.SevenEighths

theorem Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeRegularizedLogDerivative :
    (by
      classical
      exact ∀ χ : OAI.SevenEighths.HeckeFamily.Character,
        (∀ s : ℂ, 1 ≤ s.re → (s ≠ 1 ∨ χ.residue ≠ 1) → OAI.SevenEighths.HeckeFamily.LFunction χ s ≠ 0) ∧
        ∃ D : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ D s) ∧
          ∀ s : ℂ, 1 < s.re → D s =
            -deriv (OAI.SevenEighths.HeckeFamily.LFunction χ) s / OAI.SevenEighths.HeckeFamily.LFunction χ s -
            (if χ.residue = 1 then (1 : ℂ) / (s - 1) else 0)) := by
  classical
  intro χ
  exact ⟨fun _ => HeckeFamily.LFunction_ne_zero_of_one_le_re χ,
    HeckeLogDerivative.poleSubtracted χ,
    fun _ => HeckeLogDerivative.poleSubtracted_analyticAt χ,
    fun _ => HeckeLogDerivative.poleSubtracted_eq χ⟩
