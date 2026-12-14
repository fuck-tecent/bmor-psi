import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.BranchLogRoot
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.ContinuousLogBasic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible

/- Derived from TauCeti.Analysis.SpecialFunctions.Gamma.Log at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
-/
section
namespace TauCeti
open Complex Set
private theorem exists_normalized_logGamma :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L slitPlane ∧
      EqOn (Complex.exp ∘ L) Complex.Gamma slitPlane ∧ L 2 = 0 := by
  have hpole {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) : z ≠ -(n : ℂ) := by
    rintro rfl
    have hneg := (Complex.neg_ofReal_mem_slitPlane (x := (n : ℝ))).mp hz
    exact (Nat.cast_nonneg n).not_gt hneg
  have hsc : IsSimplyConnected slitPlane := by
    let : ContractibleSpace slitPlane :=
      starConvex_one_slitPlane.contractibleSpace ⟨1, one_mem_slitPlane⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL, he⟩ := exists_differentiableOn_eqOn_exp_comp hsc isOpen_slitPlane
    (fun z hz => (Complex.differentiableAt_Gamma z
      (hpole hz)).differentiableWithinAt)
    (by rintro ⟨z, hz, hzero⟩
        exact Complex.Gamma_ne_zero (hpole hz) hzero)
  have htwo : Complex.exp (L 2) = 1 := by
    simpa using (he (ofNat_mem_slitPlane 2))
  refine ⟨fun z => L z - L 2, hL.sub_const _, fun z hz => ?_, sub_self _⟩
  simpa [Complex.exp_sub, htwo] using he hz
noncomputable def logGamma : ℂ → ℂ := Classical.choose exists_normalized_logGamma
theorem differentiableOn_logGamma : DifferentiableOn ℂ logGamma slitPlane :=
  (Classical.choose_spec exists_normalized_logGamma).1
@[simp]
theorem exp_logGamma {z : ℂ} (hz : z ∈ slitPlane) :
    Complex.exp (logGamma z) = Complex.Gamma z :=
  (Classical.choose_spec exists_normalized_logGamma).2.1 hz
@[simp]
theorem logGamma_two : logGamma 2 = 0 :=
  (Classical.choose_spec exists_normalized_logGamma).2.2

theorem analyticOnNhd_logGamma : AnalyticOnNhd ℂ logGamma slitPlane :=
  differentiableOn_logGamma.analyticOnNhd isOpen_slitPlane
theorem logGamma_re {z : ℂ} (hz : z ∈ slitPlane) :
    (logGamma z).re = Real.log ‖Complex.Gamma z‖ := by
  rw [← exp_logGamma hz, Complex.norm_exp, Real.log_exp]
@[simp]
theorem logGamma_ofReal {x : ℝ} (hx : 0 < x) :
    logGamma x = (Real.log (Real.Gamma x) : ℂ) := by
  let d : ℝ → ℂ := fun t => logGamma t - (Real.log (Real.Gamma t) : ℂ)
  have hc : ContinuousOn d (Ioi 0) := by
    exact (differentiableOn_logGamma.continuousOn.comp continuous_ofReal.continuousOn
      (fun t ht => ofReal_mem_slitPlane.mpr ht)).sub
      (continuous_ofReal.comp_continuousOn
        (Real.differentiableOn_Gamma_Ioi.continuousOn.log
          (fun t ht => (Real.Gamma_pos_of_pos ht).ne')))
  have he : ∀ t ∈ Ioi (0 : ℝ), Complex.exp (d t) = 1 := by
    intro t ht
    simp only [d, Complex.exp_sub, exp_logGamma (ofReal_mem_slitPlane.mpr ht),
      Complex.Gamma_ofReal, ← Complex.ofReal_exp,
      Real.exp_log (Real.Gamma_pos_of_pos ht), div_self (ofReal_ne_zero.mpr
        (Real.Gamma_pos_of_pos ht).ne')]
  have hd : d x = d 2 :=
    eq_of_isPreconnected_of_forall_exp_eq_one (isPreconnected_Ioi.image d hc)
      (by rintro _ ⟨t, ht, rfl⟩; exact he t ht) ⟨x, hx, rfl⟩ ⟨2, by norm_num, rfl⟩
  have hd2 : d 2 = 0 := by simp [d]
  exact sub_eq_zero.mp (hd.trans hd2)
theorem deriv_logGamma {z : ℂ} (hz : z ∈ slitPlane) :
    deriv logGamma z = Complex.digamma z := by
  exact deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_slitPlane differentiableOn_logGamma
    (fun _ hw => exp_logGamma hw) hz
end TauCeti
