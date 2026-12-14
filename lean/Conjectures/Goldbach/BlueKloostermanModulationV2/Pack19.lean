import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.ProjIcc
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack01
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack03
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack04
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack08
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack15
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack16
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack18

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 19 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/BesselConnection/GammaLimit.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

open BesselTransform

lemma continuousOn_scaledIntegrand (ν : ℂ) (x : ℝ) :
    ContinuousOn (scaledIntegrand ν x) (Ioi 0) := by
  apply ContinuousOn.mul
  · apply Complex.continuous_ofReal.comp_continuousOn
    apply ContinuousOn.rexp
    fun_prop (disch := aesop)
  · intro u hu
    exact (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hu)).comp
      Complex.continuous_ofReal.continuousAt |>.continuousWithinAt

lemma norm_scaledIntegrand_le (ν : ℂ) (x : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖scaledIntegrand ν x u‖ ≤ Real.exp (-u) * u ^ (ν.re - 1) := by
  rw [scaledIntegrand, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp only [Complex.sub_re, Complex.one_re]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hu _).le
  exact Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (sq_nonneg _) hu.le))

theorem tendsto_integral_scaledIntegrand {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => ∫ u in Ioi (0 : ℝ), scaledIntegrand ν x u)
      (𝓝 0) (𝓝 (Complex.Gamma ν)) := by
  rw [Complex.Gamma_eq_integral hν, Complex.GammaIntegral]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => Real.exp (-u) * u ^ (ν.re - 1))
  · exact Eventually.of_forall fun x =>
      (continuousOn_scaledIntegrand ν x).aestronglyMeasurable measurableSet_Ioi
  · apply Eventually.of_forall
    intro x
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact norm_scaledIntegrand_le ν x hu
  · exact Real.GammaIntegral_convergent hν
  · filter_upwards with u
    have hc : Continuous (fun x : ℝ => scaledIntegrand ν x u) := by
      unfold scaledIntegrand
      fun_prop
    simpa only [scaledIntegrand, zero_div, zero_pow (by decide : 2 ≠ 0), zero_div,
      sub_zero] using hc.continuousAt.tendsto (x := (0 : ℝ))

theorem tendsto_cpow_mul_K {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ ν * K ν x)
      (𝓝[>] 0) (𝓝 (Complex.Gamma ν / 2)) := by
  have h : Tendsto (fun x : ℝ =>
      (∫ u in Ioi (0 : ℝ), scaledIntegrand ν x u) / 2)
      (𝓝[>] 0) (𝓝 (Complex.Gamma ν / 2)) :=
    ((tendsto_integral_scaledIntegrand hν).mono_left nhdsWithin_le_nhds).div_const 2
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [integral_scaledIntegrand ν hx]
  ring

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselTransform/KContour.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set Filter Complex
open scoped Topology Interval

def kRotated (x y : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-(x : ℂ) * Complex.cos s + (y : ℂ) * s)

lemma differentiable_kRotated (x y : ℝ) : Differentiable ℂ (kRotated x y) := by
  unfold kRotated
  fun_prop

lemma norm_kRotated (x y σ v : ℝ) :
    ‖kRotated x y ((σ : ℂ) + (v : ℂ) * Complex.I)‖ =
      Real.exp (-x * Real.cos σ * Real.cosh v + y * σ) := by
  have hcos : (Complex.cos ((σ : ℂ) + (v : ℂ) * Complex.I)).re = Real.cos σ * Real.cosh v := by
    rw [Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, sub_self, add_zero, zero_add, one_mul]
  rw [kRotated, Complex.norm_exp]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hcos,
    neg_zero, mul_zero, zero_mul, sub_zero, sub_self, add_zero]
  ring

lemma exp_cosh_cauchy_majorant {a : ℝ} (ha : 0 < a) (v : ℝ) :
    Real.exp (-a * Real.cosh v) ≤ (1 + 4 / a) / (1 + v ^ 2) := by
  let E := Real.exp (-a * Real.cosh v)
  have hE : 0 < E := Real.exp_pos _
  have hEone : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos v])
  have hs : v ^ 2 ≤ 4 * Real.cosh v := by
    simpa only [sq_abs, Real.cosh_abs] using SpectralKernel.sq_le_four_cosh (abs_nonneg v)
  have hlin := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a * Real.cosh v)) hE.le
  have he : Real.exp (a * Real.cosh v) * E = 1 := by
    dsimp [E]
    rw [← Real.exp_add]
    simp
  rw [he] at hlin
  have hcs : Real.cosh v * E ≤ 1 / a := (le_div_iff₀ ha).mpr (by nlinarith)
  have hsE := mul_le_mul_of_nonneg_right hs hE.le
  apply (le_div_iff₀ (by positivity : 0 < 1 + v ^ 2)).mpr
  change E * (1 + v ^ 2) ≤ _
  calc
    E * (1 + v ^ 2) = E + v ^ 2 * E := by ring
    _ ≤ 1 + 4 * (Real.cosh v * E) := by nlinarith
    _ ≤ 1 + 4 * (1 / a) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs (by norm_num))
    _ = _ := by ring

lemma norm_kRotated_strip_le {x y δ σ v : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hδ : 0 ≤ δ) (hδ' : δ < Real.pi / 2) (hσ : σ ∈ Icc (-δ) 0) :
    ‖kRotated x y ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      (1 + 4 / (x * Real.cos δ)) / (1 + v ^ 2) := by
  have hcosδ : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ'⟩
  have hσabs : |σ| ≤ δ := abs_le.mpr ⟨hσ.1, by linarith [hσ.2]⟩
  have hcos : Real.cos δ ≤ Real.cos σ := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg σ)
      (show δ ≤ Real.pi by linarith [Real.pi_pos]) hσabs
    simpa only [Real.cos_abs] using h
  calc
    _ ≤ Real.exp (-(x * Real.cos δ) * Real.cosh v) := by
      rw [norm_kRotated]
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left hcos (show 0 ≤ x * Real.cosh v by positivity)
      have hyσ : y * σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy hσ.2
      nlinarith
    _ ≤ _ := exp_cosh_cauchy_majorant (mul_pos hx hcosδ) v

lemma integrable_kRotated_line {x y δ σ : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hδ : 0 ≤ δ) (hδ' : δ < Real.pi / 2) (hσ : σ ∈ Icc (-δ) 0) :
    Integrable (fun v : ℝ ↦ kRotated x y ((σ : ℂ) + (v : ℂ) * Complex.I)) := by
  apply (integrable_inv_one_add_sq.const_mul (1 + 4 / (x * Real.cos δ))).mono'
    (((differentiable_kRotated x y).continuous).comp (by fun_prop)).aestronglyMeasurable
  apply Eventually.of_forall
  intro v
  simpa only [div_eq_mul_inv, Function.comp_apply] using norm_kRotated_strip_le hx hy hδ hδ' hσ (v := v)

private lemma pke73359_horizontal_tendsto_zero_of_cauchyBound {σ σ' C : ℝ} {f : ℂ → ℂ} {l : Filter ℝ}
    (hl : Tendsto (fun v : ℝ ↦ |v|) l atTop)
    (hbound : ∀ r ∈ [[σ, σ']], ∀ v : ℝ, ‖f (r + v * I)‖ ≤ C / (1 + v ^ 2)) :
    Tendsto (fun v : ℝ ↦ ∫ r in σ..σ', f (r + v * I)) l (𝓝 0) := by
  have hden : Tendsto (fun v : ℝ ↦ 1 + v ^ 2) l atTop := by
    simpa [sq_abs] using tendsto_atTop_add_const_left l 1
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hl)
  have hlim : Tendsto (fun v : ℝ ↦ C / (1 + v ^ 2) * |σ' - σ|) l (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp hden).const_mul C).mul_const |σ' - σ|
  apply squeeze_zero_norm _ hlim
  intro v
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  exact hbound r (uIoc_subset_uIcc hr) v

theorem kRotated_contour_shift {x y δ : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hδ : 0 ≤ δ) (hδ' : δ < Real.pi / 2) :
    (∫ v : ℝ, kRotated x y ((v : ℂ) * Complex.I)) =
      ∫ v : ℝ, kRotated x y ((-δ : ℂ) + (v : ℂ) * Complex.I) := by
  have hbound : ∀ σ ∈ [[-δ, (0 : ℝ)]], ∀ v : ℝ,
      ‖kRotated x y ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        (1 + 4 / (x * Real.cos δ)) / (1 + v ^ 2) := by
    intro σ hσ v
    apply norm_kRotated_strip_le hx hy hδ hδ'
    simpa only [uIcc_of_le (by linarith : -δ ≤ (0 : ℝ))] using hσ
  have hs := Perron.verticalIntegral_eq_verticalIntegral
    (σ := -δ) (σ' := 0) ((differentiable_kRotated x y).differentiableOn)
    (pke73359_horizontal_tendsto_zero_of_cauchyBound tendsto_abs_atBot_atTop hbound)
    (pke73359_horizontal_tendsto_zero_of_cauchyBound tendsto_abs_atTop_atTop hbound)
    (integrable_kRotated_line hx hy hδ hδ' ⟨le_rfl, by linarith⟩)
    (integrable_kRotated_line hx hy hδ hδ' ⟨by linarith, le_rfl⟩)
  simp only [Perron.VerticalIntegral, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_zero] at hs
  have he := mul_left_cancel₀ Complex.I_ne_zero hs
  simpa only [zero_add] using he.symm

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/KWholeIntegral.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology

lemma kRotated_zero_line (x y v : ℝ) :
    kRotated x y ((v : ℂ) * Complex.I) =
      (Real.exp (-x * Real.cosh v) : ℂ) * Complex.exp ((y : ℂ) * Complex.I * (v : ℂ)) := by
  rw [kRotated, Complex.cos_mul_I, ← Complex.ofReal_cosh, Complex.exp_add]
  have he : -(x : ℂ) * (Real.cosh v : ℂ) = ((-x * Real.cosh v : ℝ) : ℂ) := by push_cast; rfl
  rw [he, ← Complex.ofReal_exp]
  congr 1
  congr 1
  ring

lemma kRotated_zero_pair (x y v : ℝ) :
    kRotated x y ((v : ℂ) * Complex.I) + kRotated x y ((-v : ℂ) * Complex.I) =
      2 * kIntegrand ((y : ℂ) * Complex.I) x v := by
  rw [show (-v : ℂ) = ((-v : ℝ) : ℂ) by push_cast; rfl,
    kRotated_zero_line, kRotated_zero_line, Real.cosh_neg]
  simp only [Complex.ofReal_neg]
  have he : (y : ℂ) * Complex.I * (-v : ℂ) = -((y : ℂ) * Complex.I * (v : ℂ)) := by ring
  rw [he, kIntegrand, Complex.cosh]
  ring

lemma integrable_kRotated_zero_line {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    Integrable (fun v : ℝ ↦ kRotated x y ((v : ℂ) * Complex.I)) := by
  have h := integrable_kRotated_line (x := x) (y := y) (δ := 0) (σ := 0)
    hx hy (by norm_num) (by linarith [Real.pi_pos]) ⟨by norm_num, le_rfl⟩
  simpa only [Complex.ofReal_zero, zero_add] using h

theorem integral_kRotated_zero_eq_two_K {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (∫ v : ℝ, kRotated x y ((v : ℂ) * Complex.I)) = 2 * K ((y : ℂ) * Complex.I) x := by
  let F : ℝ → ℂ := fun v ↦ kRotated x y ((v : ℂ) * Complex.I)
  have hF : Integrable F := integrable_kRotated_zero_line hx hy
  have hn : (∫ v in Ioi (0 : ℝ), F (-v)) = ∫ v in Iic (0 : ℝ), F v := by
    simpa only [neg_zero] using integral_comp_neg_Ioi (0 : ℝ) F
  calc
    _ = (∫ v in Iic (0 : ℝ), F v) + ∫ v in Ioi (0 : ℝ), F v :=
      (intervalIntegral.integral_Iic_add_Ioi hF.integrableOn hF.integrableOn).symm
    _ = ∫ v in Ioi (0 : ℝ), F (-v) + F v := by
      rw [integral_add hF.comp_neg.integrableOn hF.integrableOn, hn]
    _ = ∫ v in Ioi (0 : ℝ), 2 * kIntegrand ((y : ℂ) * Complex.I) x v := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      dsimp only [F]
      simpa only [add_comm, Complex.ofReal_neg] using kRotated_zero_pair x y v
    _ = _ := by
      rw [integral_const_mul, ← integral_Ici_eq_integral_Ioi]
      rfl

lemma integral_exp_neg_cosh (a : ℝ) :
    (∫ v : ℝ, Real.exp (-a * Real.cosh v)) = 2 * SpectralKernel.K 0 a := by
  have h := integral_comp_abs (f := fun v : ℝ ↦ Real.exp (-a * Real.cosh v))
  simpa only [Real.cosh_abs, SpectralKernel.K, SpectralKernel.integrand, zero_mul,
    Real.cosh_zero, mul_one, integral_Ici_eq_integral_Ioi] using h

lemma integrable_exp_neg_cosh {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℝ ↦ Real.exp (-a * Real.cosh v)) := by
  have h := (integrable_kRotated_line (x := a) (y := 0) (δ := 0) (σ := 0)
    ha (by norm_num) (by norm_num) (by linarith [Real.pi_pos]) ⟨by norm_num, le_rfl⟩).norm
  simpa only [norm_kRotated, Real.cos_zero, mul_one, zero_mul, add_zero] using h

theorem norm_K_imag_le_shift {x y δ : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hδ : 0 ≤ δ) (hδ' : δ < Real.pi / 2) :
    ‖K ((y : ℂ) * Complex.I) x‖ ≤
      Real.exp (-y * δ) * SpectralKernel.K 0 (x * Real.cos δ) := by
  have hc : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ'⟩
  have ha : 0 < x * Real.cos δ := mul_pos hx hc
  have hshift := kRotated_contour_shift hx hy hδ hδ'
  have hwhole := integral_kRotated_zero_eq_two_K hx hy
  have hnorm : 2 * ‖K ((y : ℂ) * Complex.I) x‖ ≤
      2 * (Real.exp (-y * δ) * SpectralKernel.K 0 (x * Real.cos δ)) := by
    calc
      _ = ‖2 * K ((y : ℂ) * Complex.I) x‖ := by rw [norm_mul]; norm_num
      _ = ‖∫ v : ℝ, kRotated x y ((v : ℂ) * Complex.I)‖ := congrArg norm hwhole.symm
      _ = ‖∫ v : ℝ, kRotated x y ((-δ : ℂ) + (v : ℂ) * Complex.I)‖ := congrArg norm hshift
      _ ≤ ∫ v : ℝ, Real.exp (-y * δ) * Real.exp (-(x * Real.cos δ) * Real.cosh v) := by
        apply norm_integral_le_of_norm_le ((integrable_exp_neg_cosh ha).const_mul _)
        apply Filter.Eventually.of_forall
        intro v
        rw [show (-δ : ℂ) = ((-δ : ℝ) : ℂ) by push_cast; rfl,
          norm_kRotated, Real.cos_neg, ← Real.exp_add]
        apply le_of_eq
        congr 1
        ring
      _ = _ := by rw [integral_const_mul, integral_exp_neg_cosh]; ring
  linarith

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/SpectralGap/NormalizedCuspEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ENNReal MatrixGroups

noncomputable section

theorem normalized_chart_integrable_and_integral_le {N : ℕ} (hN : 0 < N)
    (F : UpperHalfPlane → ℝ) (hF : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z)
    (hI : IntegrableOn F (congruenceDomain N)) (g : effectiveModular)
    {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z => F (g • (widthDilation hN • z))) (highStrip b) ∧
      (∫ z in highStrip b, F (g • (widthDilation hN • z))) ≤
        ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) * ∫ z in congruenceDomain N, F z := by
  have hbound := normalized_modular_chart_lintegral_highStrip_le hN (fun z => ENNReal.ofReal (F z))
    hF.ennreal_ofReal (fun h z => congrArg ENNReal.ofReal (hinv h z)) g hb
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
    ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hn)] at hbound
  have ht : IntegrableOn (fun z => F (g • (widthDilation hN • z))) (highStrip b) := by
    refine ⟨(hF.comp ((measurable_const_smul g).comp
      (measurable_const_smul (widthDilation hN)))).aestronglyMeasurable, ?_⟩
    change (∫⁻ z in highStrip b, ‖F (g • (widthDilation hN • z))‖ₑ) < ⊤
    simpa only [Real.enorm_eq_ofReal (hn _)] using hbound.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top ENNReal.ofReal_ne_top.lt_top)
  refine ⟨ht, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal ht (Filter.Eventually.of_forall (fun z => hn _)),
    ← ENNReal.ofReal_mul (show 0 ≤ (N : ℝ) * (1 + Real.pi / ((N : ℝ) * b)) by positivity)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg hn))).mp hbound

lemma modularCuspChart_energy {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) (g : SL(2, ℤ))
    (z : UpperHalfPlane) :
    PeriodizationEnergy.energy (modularCuspChart hN F g) z =
      PeriodizationEnergy.energy F.val (g • (widthDilation hN • z)) := by
  have hG := F.property.2.1.mobius g
  have hD := dirichletDensity_realMobius (f := fun w => F.val (g • w)) (h := fun w => F.val (g • w))
    (widthDilation hN) z ((hG (widthDilation hN • z)).differentiableAt (by simp))
    ((hG (widthDilation hN • z)).differentiableAt (by simp))
  have hg := dirichletDensity_mobius (f := F.val) (h := F.val) g (widthDilation hN • z)
    ((F.property.2.1 _).differentiableAt (by simp)) ((F.property.2.1 _).differentiableAt (by simp))
  exact congrArg Complex.re (hD.trans hg)

theorem normalized_cusp_square_mass_bound {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z => ‖modularCuspChart hN F g z‖ ^ 2) (highStrip b) ∧
      (∫ z in highStrip b, ‖modularCuspChart hN F g z‖ ^ 2) ≤
        ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) *
          ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2 := by
  simpa only [effectiveProjection_smul, modularCuspChart] using
    normalized_chart_integrable_and_integral_le hN (fun z => ‖F.val z‖ ^ 2)
      (F.property.2.1.continuous.norm.pow 2).measurable (fun _ => sq_nonneg _)
      (fun h z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (F.property.1 h z))
      ((memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2)
      (effectiveProjection g) hb

theorem normalized_cusp_energy_bound {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (PeriodizationEnergy.energy (modularCuspChart hN F g)) (highStrip b) ∧
      (∫ z in highStrip b, PeriodizationEnergy.energy (modularCuspChart hN F g) z) ≤
        ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) *
          ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  rw [show PeriodizationEnergy.energy (modularCuspChart hN F g) =
    (fun z => PeriodizationEnergy.energy F.val (g • (widthDilation hN • z))) from
      funext (modularCuspChart_energy hN F g)]
  simpa only [effectiveProjection_smul] using normalized_chart_integrable_and_integral_le hN
    (PeriodizationEnergy.energy F.val) (PeriodizationEnergy.energy_continuous F.property.2.1).measurable
    (PeriodizationEnergy.energy_nonneg _) (fun h z => congrArg Complex.re (dirichletDensity_smooth_invariant F F h z))
    hE (effectiveProjection g) hb

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/L2CuspPullback.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section


lemma surfaceL2Lift_add_ae {N : ℕ} (u v : Lp ℂ 2 (quotientArea N)) :
    surfaceL2Lift (u + v) =ᵐ[volume] surfaceL2Lift u + surfaceL2Lift v := by
  have hq : surfaceL2MeasurableRep (u + v) =ᵐ[quotientArea N]
      surfaceL2MeasurableRep u + surfaceL2MeasurableRep v := by
    filter_upwards [surfaceL2MeasurableRep_ae (u + v), surfaceL2MeasurableRep_ae u,
      surfaceL2MeasurableRep_ae v, Lp.coeFn_add u v] with q hsum hu hv hadd
    change (u + v) q = surfaceL2MeasurableRep (u + v) q at hsum
    rw [← hsum, hadd, Pi.add_apply, hu, hv]
    rfl
  filter_upwards [(surfaceProjection_quasiMeasurePreserving N).ae hq] with z hz
  exact hz

lemma surfaceL2Lift_smul_ae {N : ℕ} (c : ℂ) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceL2Lift (c • u) =ᵐ[volume] c • surfaceL2Lift u := by
  have hq : surfaceL2MeasurableRep (c • u) =ᵐ[quotientArea N] c • surfaceL2MeasurableRep u := by
    filter_upwards [surfaceL2MeasurableRep_ae (c • u), surfaceL2MeasurableRep_ae u,
      Lp.coeFn_smul c u] with q hcu hu hsmul
    change (c • u) q = surfaceL2MeasurableRep (c • u) q at hcu
    rw [← hcu, hsmul, Pi.smul_apply, hu]
    rfl
  filter_upwards [(surfaceProjection_quasiMeasurePreserving N).ae hq] with z hz
  exact hz

def normalizedL2CuspLift {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) (z : UpperHalfPlane) : ℂ :=
  surfaceL2Lift u (g • (widthDilation hN • z))

lemma normalizedCuspAction_measurePreserving {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) :
    MeasurePreserving (fun z : UpperHalfPlane => g • (widthDilation hN • z)) volume volume :=
  (modular_measurePreserving g).comp (widthDilation_measurePreserving hN)

lemma normalizedL2CuspLift_measurable {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) : Measurable (normalizedL2CuspLift hN g u) :=
  (surfaceL2Lift_measurable u).comp (normalizedCuspAction_measurePreserving hN g).measurable

theorem normalizedL2CuspLift_integrable_and_mass_le {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z => ‖normalizedL2CuspLift hN g u z‖ ^ 2) (highStrip b) ∧
      (∫ z in highStrip b, ‖normalizedL2CuspLift hN g u z‖ ^ 2) ≤
        ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) * ‖u‖ ^ 2 := by
  have hI : IntegrableOn (fun z => ‖surfaceL2Lift u z‖ ^ 2) (congruenceDomain N) :=
    (memLp_two_iff_integrable_sq_norm (surfaceL2Lift_memLp_fundamentalDomain u).aestronglyMeasurable).mp
      (surfaceL2Lift_memLp_fundamentalDomain u)
  have hh := normalized_chart_integrable_and_integral_le hN (fun z => ‖surfaceL2Lift u z‖ ^ 2)
    ((surfaceL2Lift_measurable u).norm.pow_const 2) (fun _ => sq_nonneg _)
    (fun h z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (surfaceL2Lift_invariant u h z)) hI (effectiveProjection g) hb
  simpa only [effectiveProjection_smul, normalizedL2CuspLift, surfaceL2Lift_square_mass] using hh

lemma normalizedL2CuspLift_memLp {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) {b : ℝ} (hb : 0 < b) :
    MemLp (normalizedL2CuspLift hN g u) 2 (volume.restrict (highStrip b)) :=
  (memLp_two_iff_integrable_sq_norm (normalizedL2CuspLift_measurable hN g u).aestronglyMeasurable).mpr
    (normalizedL2CuspLift_integrable_and_mass_le hN g u hb).1

def cuspLpValue {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b)
    (u : Lp ℂ 2 (quotientArea N)) : Lp ℂ 2 (volume.restrict (highStrip b)) :=
  (normalizedL2CuspLift_memLp hN g u hb).toLp (normalizedL2CuspLift hN g u)

lemma cuspLpValue_add {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b)
    (u v : Lp ℂ 2 (quotientArea N)) : cuspLpValue hN g hb (u + v) = cuspLpValue hN g hb u + cuspLpValue hN g hb v := by
  apply Lp.ext
  have hae := ae_restrict_of_ae (s := highStrip b) ((normalizedCuspAction_measurePreserving hN g).quasiMeasurePreserving.ae
    (surfaceL2Lift_add_ae u v))
  filter_upwards [(normalizedL2CuspLift_memLp hN g (u + v) hb).coeFn_toLp,
    (normalizedL2CuspLift_memLp hN g u hb).coeFn_toLp,
    (normalizedL2CuspLift_memLp hN g v hb).coeFn_toLp,
    Lp.coeFn_add (cuspLpValue hN g hb u) (cuspLpValue hN g hb v), hae] with z hs hu hv hadd he
  change cuspLpValue hN g hb (u + v) z = _ at hs
  change cuspLpValue hN g hb u z = _ at hu
  change cuspLpValue hN g hb v z = _ at hv
  rw [hs, hadd, Pi.add_apply, hu, hv]
  exact he

lemma cuspLpValue_smul {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b)
    (c : ℂ) (u : Lp ℂ 2 (quotientArea N)) : cuspLpValue hN g hb (c • u) = c • cuspLpValue hN g hb u := by
  apply Lp.ext
  have hae := ae_restrict_of_ae (s := highStrip b) ((normalizedCuspAction_measurePreserving hN g).quasiMeasurePreserving.ae
    (surfaceL2Lift_smul_ae c u))
  filter_upwards [(normalizedL2CuspLift_memLp hN g (c • u) hb).coeFn_toLp,
    (normalizedL2CuspLift_memLp hN g u hb).coeFn_toLp,
    Lp.coeFn_smul c (cuspLpValue hN g hb u), hae] with z hs hu hsmul he
  change cuspLpValue hN g hb (c • u) z = _ at hs
  change cuspLpValue hN g hb u z = _ at hu
  rw [hs, hsmul, Pi.smul_apply, hu]
  exact he

lemma cuspLpValue_norm_sq_le {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖cuspLpValue hN g hb u‖ ^ 2 ≤ ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) * ‖u‖ ^ 2 := by
  have he : ‖cuspLpValue hN g hb u‖ ^ 2 = ∫ z in highStrip b, ‖normalizedL2CuspLift hN g u z‖ ^ 2 := by
    rw [PoincareBound.l2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [(normalizedL2CuspLift_memLp hN g u hb).coeFn_toLp] with z hz
    change cuspLpValue hN g hb u z = _ at hz
    rw [hz]
  rw [he]
  exact (normalizedL2CuspLift_integrable_and_mass_le hN g u hb).2

def cuspLpPullback {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (volume.restrict (highStrip b)) := by
  let C := (N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  exact LinearMap.mkContinuous
    { toFun := cuspLpValue hN g hb
      map_add' := cuspLpValue_add hN g hb
      map_smul' := cuspLpValue_smul hN g hb }
    (Real.sqrt C) (fun u => by
      change ‖cuspLpValue hN g hb u‖ ≤ Real.sqrt C * ‖u‖
      have hs := cuspLpValue_norm_sq_le hN g hb u
      change ‖cuspLpValue hN g hb u‖ ^ 2 ≤ C * ‖u‖ ^ 2 at hs
      have hsq := Real.sq_sqrt hC
      have hprod : (Real.sqrt C * ‖u‖) ^ 2 = C * ‖u‖ ^ 2 := by rw [mul_pow, hsq]
      nlinarith [norm_nonneg (cuspLpValue hN g hb u), mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg u)])

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/AllCuspSpace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section

def stripHeightGenerators (b : ℝ) : Set (Lp ℂ 2 (volume.restrict (highStrip b))) :=
  {p | ∃ (φ : ℝ → ℂ) (_hφ : Measurable φ)
    (hLp : MemLp (fun z : UpperHalfPlane => φ z.im) 2 (volume.restrict (highStrip b))),
    p = hLp.toLp (fun z => φ z.im)}

def stripCuspSpace (b : ℝ) : Submodule ℂ (Lp ℂ 2 (volume.restrict (highStrip b))) :=
  (Submodule.span ℂ (stripHeightGenerators b))ᗮ

lemma stripCuspSpace_isClosed (b : ℝ) :
    IsClosed (stripCuspSpace b : Set (Lp ℂ 2 (volume.restrict (highStrip b)))) :=
  (Submodule.span ℂ (stripHeightGenerators b)).isClosed_orthogonal

def allCuspSurfaceSpace {N : ℕ} (hN : 0 < N) : Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  ⨅ (g : SL(2, ℤ)) (b : {b : ℝ // 0 < b}),
    (stripCuspSpace b.val).comap (cuspLpPullback hN g b.property).toLinearMap

lemma mem_allCuspSurfaceSpace_iff {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    u ∈ allCuspSurfaceSpace hN ↔ ∀ (g : SL(2, ℤ)) (b : {b : ℝ // 0 < b}),
      cuspLpPullback hN g b.property u ∈ stripCuspSpace b.val := by
  simp only [allCuspSurfaceSpace, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

lemma allCuspSurfaceSpace_isClosed {N : ℕ} (hN : 0 < N) :
    IsClosed (allCuspSurfaceSpace hN : Set (Lp ℂ 2 (quotientArea N))) := by
  have he : (allCuspSurfaceSpace hN : Set (Lp ℂ 2 (quotientArea N))) =
      ⋂ (g : SL(2, ℤ)), ⋂ (b : {b : ℝ // 0 < b}),
        (cuspLpPullback hN g b.property) ⁻¹' (stripCuspSpace b.val : Set _) := by
    ext u
    change u ∈ allCuspSurfaceSpace hN ↔ _
    simp only [mem_iInter, mem_preimage, mem_allCuspSurfaceSpace_iff]
    rfl
  rw [he]
  apply isClosed_iInter
  intro g
  apply isClosed_iInter
  intro b
  exact (stripCuspSpace_isClosed b.val).preimage (cuspLpPullback hN g b.property).continuous

def allCuspFormSpace {N : ℕ} (hN : 0 < N) : Submodule ℂ (SurfaceFormDomain hN) :=
  (allCuspSurfaceSpace hN).comap (surfaceEnergyEmbedding hN).j.toLinearMap

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/StripMean.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity
open scoped ComplexConjugate

noncomputable section

lemma heightFourierCoefficient_measurable {F : UpperHalfPlane → ℂ}
    (hF : Measurable F) (n : ℤ) : Measurable (heightFourierCoefficient F n) := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      F (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩) * phase (-n) p.1) :=
    (hF.comp (measurable_ofComplex_chart.comp
      Complex.measurableEquivRealProd.symm.measurable)).mul
      ((phase_continuous (-n)).measurable.comp measurable_fst)
  have hi := hm.stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ico (0 : ℝ) 1))
  have he : (fun y : ℝ => ∫ x in Ico (0 : ℝ) 1,
      F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) = heightFourierCoefficient F n := by
    funext y
    rw [integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rfl
  rw [he] at hi
  exact hi.measurable

def stripMean (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  heightFourierCoefficient F 0 z.im

lemma stripMean_memLp {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b : ℝ} (hb : 0 < b) (hMass : IntegrableOn (fun z => ‖F z‖ ^ 2) (highStrip b)) :
    MemLp (stripMean F) 2 (volume.restrict (highStrip b)) := by
  have hcancel (z : UpperHalfPlane) :
      z.im ^ 2 * (1 / z.im ^ 2) * ‖F z‖ ^ 2 = ‖F z‖ ^ 2 := by
    field_simp [ne_of_gt z.im_pos]
  have hM := weighted_highStrip_integral (F := F) (w := fun y => 1 / y ^ 2) hb
    (show IntegrableOn (fun z => z.im ^ 2 * (1 / z.im ^ 2) * ‖F z‖ ^ 2) (highStrip b) by
      simp_rw [hcancel]; exact hMass)
  have hm := heightFourierCoefficient_measurable hF.continuous.measurable 0
  have hI : IntegrableOn (fun y => (1 / y ^ 2) * ‖heightFourierCoefficient F 0 y‖ ^ 2)
      (Ici b) := by
    apply hM.1.mono' ((measurable_const.div (measurable_id.pow_const 2)).mul
      (hm.norm.pow_const 2)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    have hsum := hasSum_coefficient_sq hF hper (hb.trans_le hy)
    have hbound := hsum.summable.le_tsum 0 (fun _ _ => sq_nonneg _)
    rw [hsum.tsum_eq, coefficient_eq 0 (hb.trans_le hy)] at hbound
    have hw : 0 ≤ (1 / y ^ 2 : ℝ) := one_div_nonneg.mpr (sq_nonneg _)
    change ‖(1 / y ^ 2) * ‖heightFourierCoefficient F 0 y‖ ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left hbound hw
  apply (memLp_two_iff_integrable_sq_norm
    (hm.comp UpperHalfPlane.continuous_im.measurable).aestronglyMeasurable).mpr
  exact heightLift_integrable_sq hb hI

theorem integral_highStrip_height_pairing {F : UpperHalfPlane → ℂ} {φ : ℝ → ℂ}
    {b : ℝ} (hb : 0 < b)
    (hI : IntegrableOn (fun z => φ z.im * conj (F z)) (highStrip b)) :
    (∫ z in highStrip b, φ z.im * conj (F z)) =
      ∫ y in Ici b, (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient F 0 y)) := by
  rw [integral_highStrip_eq_iterated hb hI]
  apply setIntegral_congr_fun measurableSet_Ici
  intro y hy
  have hyp := hb.trans_le hy
  have he (x : ℝ) :
      φ (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).im * conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩)) =
      seed 0 φ (UpperHalfPlane.ofComplex ⟨x, y⟩) * conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩)) := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hyp]
    simp only [seed, phase, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
  simp_rw [he]
  exact integral_seed_pairing_horizontal 0 φ F hyp

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/StripMeanProjection.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity
open scoped ComplexConjugate

noncomputable section


theorem stripLp_inner_height {F : UpperHalfPlane → ℂ} {φ : ℝ → ℂ}
    {b : ℝ} (hb : 0 < b) (hF : MemLp F 2 (volume.restrict (highStrip b)))
    (hφ : MemLp (fun z : UpperHalfPlane => φ z.im) 2 (volume.restrict (highStrip b))) :
    inner ℂ (hF.toLp F) (hφ.toLp (fun z => φ z.im)) =
      ∫ y in Ici b, (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient F 0 y)) := by
  have hI : IntegrableOn (fun z => φ z.im * conj (F z)) (highStrip b) := by
    apply (L2.integrable_inner (𝕜 := ℂ) (hF.toLp F) (hφ.toLp (fun z => φ z.im))).congr
    filter_upwards [hF.coeFn_toLp, hφ.coeFn_toLp] with z hz hφz
    rw [RCLike.inner_apply, hz, hφz]
  rw [L2.inner_def]
  apply Eq.trans _ (integral_highStrip_height_pairing hb hI)
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp, hφ.coeFn_toLp] with z hz hφz
  rw [RCLike.inner_apply, hz, hφz]

lemma heightFourierCoefficient_stripMean (F : UpperHalfPlane → ℂ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (stripMean F) 0 y = heightFourierCoefficient F 0 y := by
  change (∫ x in (0 : ℝ)..1,
    stripMean F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-0) x) = _
  have he (x : ℝ) : stripMean F (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) * phase (-0) x =
      heightFourierCoefficient F 0 y := by
    dsimp only [stripMean]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    simp only [neg_zero, phase, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
    rfl
  simp_rw [he]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]

theorem stripMean_inner_eq_self {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {b : ℝ} (hb : 0 < b)
    (hLp : MemLp F 2 (volume.restrict (highStrip b))) :
    let hp := stripMean_memLp hF hper hb
      ((memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp)
    inner ℂ (hLp.toLp F) (hp.toLp (stripMean F)) =
      inner ℂ (hp.toLp (stripMean F)) (hp.toLp (stripMean F)) := by
  dsimp only
  let hp := stripMean_memLp hF hper hb
    ((memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp)
  have hl := stripLp_inner_height (φ := heightFourierCoefficient F 0) hb hLp hp
  have hr := stripLp_inner_height (φ := heightFourierCoefficient F 0) hb hp hp
  refine hl.trans (Eq.trans ?_ hr.symm)
  apply setIntegral_congr_fun measurableSet_Ici
  intro y hy
  dsimp only
  rw [heightFourierCoefficient_stripMean F (hb.trans_le hy)]

theorem stripMean_norm_le_dist_cusp {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {b : ℝ} (hb : 0 < b)
    (hLp : MemLp F 2 (volume.restrict (highStrip b)))
    {u : Lp ℂ 2 (volume.restrict (highStrip b))} (hu : u ∈ stripCuspSpace b) :
    let hp := stripMean_memLp hF hper hb
      ((memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp)
    ‖hp.toLp (stripMean F)‖ ≤ ‖hLp.toLp F - u‖ := by
  let hp := stripMean_memLp hF hper hb
    ((memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp)
  let p := hp.toLp (stripMean F)
  have hgen : p ∈ Submodule.span ℂ (stripHeightGenerators b) := by
    apply Submodule.subset_span
    exact ⟨heightFourierCoefficient F 0,
      heightFourierCoefficient_measurable hF.continuous.measurable 0, hp, rfl⟩
  have hup : inner ℂ u p = 0 := (Submodule.mem_orthogonal' _ _).mp hu p hgen
  have hi : inner ℂ (hLp.toLp F - u) p = inner ℂ p p := by
    rw [inner_sub_left, hup, sub_zero]
    exact stripMean_inner_eq_self hF hper hb hLp
  have hn := norm_inner_le_norm (𝕜 := ℂ) (hLp.toLp F - u) p
  rw [hi, inner_self_eq_norm_sq_to_K] at hn
  change ‖((‖p‖ : ℂ) ^ 2)‖ ≤ _ at hn
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hn
  change ‖p‖ ≤ ‖hLp.toLp F - u‖
  nlinarith [norm_nonneg p, norm_nonneg (hLp.toLp F - u)]

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CuspMeanTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity

noncomputable section

theorem horizontalMass_le_mean_add_derivative {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {y : ℝ} (hy : 0 < y) :
    horizontalMass F y ≤ ‖heightFourierCoefficient F 0 y‖ ^ 2 +
      horizontalMass (horizontalDerivative F) y := by
  classical
  have hFsum := hasSum_coefficient_sq hF hper hy
  have hDsum := hasSum_coefficient_sq hF.horizontalDerivative
    (horizontalDerivative_periodic hF hper) hy
  apply hasSum_le _ hFsum ((hasSum_ite_eq (0 : ℤ) (‖heightFourierCoefficient F 0 y‖ ^ 2)).add hDsum)
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [ite_true, coefficient_eq 0 hy]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · simp only [if_neg hn, zero_add]
    rw [coefficient_horizontalDerivative hF hper, norm_mul, norm_mul, norm_mul,
      Complex.norm_I, mul_one, mul_pow, mul_pow]
    have hn0 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast Int.one_le_abs hn
    have hpi : 1 ≤ (2 : ℝ) * |Real.pi| := by
      rw [abs_of_pos Real.pi_pos]
      linarith [Real.pi_gt_three]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    have hfactor : 1 ≤ ‖(n : ℂ)‖ ^ 2 * ((2 : ℝ) * |Real.pi|) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn0) (one_le_pow₀ hpi)
    nlinarith [sq_nonneg ‖coefficient F n y‖]

lemma horizontalMass_stripMean (F : UpperHalfPlane → ℂ) {y : ℝ} (hy : 0 < y) :
    horizontalMass (stripMean F) y = ‖heightFourierCoefficient F 0 y‖ ^ 2 := by
  unfold horizontalMass
  have he (x : ℝ) : ‖stripMean F (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ))‖ ^ 2 =
      ‖heightFourierCoefficient F 0 y‖ ^ 2 := by
    dsimp only [stripMean]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  simp_rw [he]
  simp

theorem periodic_cusp_tail_le_mean_add_energy {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b : ℝ} (hb : 0 < b)
    (hMass : IntegrableOn (fun z => ‖F z‖ ^ 2) (highStrip b))
    (hEnergy : IntegrableOn (PeriodizationEnergy.energy F) (highStrip b)) :
    (∫ z in highStrip b, ‖F z‖ ^ 2) ≤
      (∫ z in highStrip b, ‖stripMean F z‖ ^ 2) +
        (1 / b ^ 2) * ∫ z in highStrip b, PeriodizationEnergy.energy F z := by
  have hA : IntegrableOn (fun z => z.im ^ 2 * ‖horizontalDerivative F z‖ ^ 2) (highStrip b) := by
    apply hEnergy.mono'
      ((UpperHalfPlane.continuous_im.pow 2).mul
        (hF.horizontalDerivative.continuous.norm.pow 2)).measurable.aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      PeriodizationEnergy.energy_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hD := weighted_highStrip_integral (F := horizontalDerivative F) (w := fun _ => 1) hb
    (show IntegrableOn (fun z => z.im ^ 2 * 1 * ‖horizontalDerivative F z‖ ^ 2) (highStrip b)
      by simpa only [mul_one] using hA)
  simp only [one_mul, mul_one] at hD
  have hcancel (G : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
      z.im ^ 2 * (1 / z.im ^ 2) * ‖G z‖ ^ 2 = ‖G z‖ ^ 2 := by
    field_simp [ne_of_gt z.im_pos]
  have hM := weighted_highStrip_integral (F := F) (w := fun y => 1 / y ^ 2) hb
    (show IntegrableOn (fun z => z.im ^ 2 * (1 / z.im ^ 2) * ‖F z‖ ^ 2) (highStrip b)
      by simp_rw [hcancel]; exact hMass)
  have hp := stripMean_memLp hF hper hb hMass
  have hP := weighted_highStrip_integral (F := stripMean F) (w := fun y => 1 / y ^ 2) hb
    (show IntegrableOn (fun z => z.im ^ 2 * (1 / z.im ^ 2) * ‖stripMean F z‖ ^ 2) (highStrip b) by
      simp_rw [hcancel]
      exact (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp)
  simp_rw [hcancel] at hM hP
  rw [← hM.2, ← hP.2]
  have hi : (∫ y in Ici b, (1 / y ^ 2) * horizontalMass F y) ≤
      (∫ y in Ici b, (1 / y ^ 2) * horizontalMass (stripMean F) y) +
        (1 / b ^ 2) * ∫ y in Ici b, horizontalMass (horizontalDerivative F) y := by
    rw [← integral_const_mul, ← integral_add hP.1 (hD.1.const_mul _)]
    apply integral_mono_ae hM.1 (hP.1.add (hD.1.const_mul _))
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    have hyp := hb.trans_le hy
    have hm := horizontalMass_le_mean_add_derivative hF hper hyp
    rw [← horizontalMass_stripMean F hyp] at hm
    have hw : 1 / y ^ 2 ≤ 1 / b ^ 2 := by
      apply one_div_le_one_div_of_le (sq_pos_of_pos hb)
      change b ≤ y at hy
      nlinarith
    have hw0 : 0 ≤ (1 / y ^ 2 : ℝ) := one_div_nonneg.mpr (sq_nonneg _)
    have hfirst := mul_le_mul_of_nonneg_left hm hw0
    have hsecond := mul_le_mul_of_nonneg_right hw (horizontalMass_nonneg (horizontalDerivative F) y)
    change (1 / y ^ 2) * horizontalMass F y ≤
      (1 / y ^ 2) * horizontalMass (stripMean F) y +
        (1 / b ^ 2) * horizontalMass (horizontalDerivative F) y
    rw [mul_add] at hfirst
    linarith
  apply hi.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (sq_nonneg _))
  rw [hD.2]
  apply integral_mono hA hEnergy
  intro z
  rw [PeriodizationEnergy.energy_eq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/AllCuspTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section

def IsAllCuspidal {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) : Prop :=
  ∀ (g : SL(2, ℤ)) (y : ℝ), 0 < y → heightFourierCoefficient (modularCuspChart hN F g) 0 y = 0

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CuspCoreGeometry.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped Pointwise MatrixGroups

noncomputable section

def leftStripShift : effectiveModular := effectiveProjection (ModularGroup.T ^ (-1 : ℤ))

def modularCore (H : ℝ) : Set UpperHalfPlane := ModularGroup.fd ∩ {z | z.im ≤ H}

lemma modularCore_subset_two_boxes (H : ℝ) : modularCore H ⊆
    heightBox (1 / 2) H ∪ leftStripShift • heightBox (1 / 2) H := by
  rintro z ⟨hz, hzH⟩
  change z.im ≤ H at hzH
  have hheight := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
  have him : 1 / 2 ≤ z.im := by nlinarith [z.im_pos]
  have hre := abs_le.mp hz.2
  by_cases hzero : 0 ≤ z.re
  · exact Or.inl ⟨⟨hzero, by linarith [hre.2]⟩, him, hzH⟩
  · right
    let w := (1 : ℝ) +ᵥ z
    have hw : w ∈ heightBox (1 / 2) H := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · change 0 ≤ 1 + z.re
        linarith [hre.1]
      · change 1 + z.re ≤ 1
        linarith
      · simpa only [w, UpperHalfPlane.vadd_im] using him
      · simpa only [w, UpperHalfPlane.vadd_im] using hzH
    refine ⟨w, hw, ?_⟩
    change leftStripShift • w = z
    rw [leftStripShift, effectiveProjection_smul, UpperHalfPlane.modular_T_zpow_smul]
    apply UpperHalfPlane.ext
    simp [w, UpperHalfPlane.coe_vadd]

theorem isCompact_modularCore (H : ℝ) : IsCompact (modularCore H) := by
  have hc := (isCompact_heightBox (by norm_num : (0 : ℝ) < 1 / 2) H).union
    ((isCompact_heightBox (by norm_num : (0 : ℝ) < 1 / 2) H).smul leftStripShift)
  exact hc.of_isClosed_subset
    (ModularGroup.isClosed_fd.inter (isClosed_le UpperHalfPlane.continuous_im continuous_const))
    (modularCore_subset_two_boxes H)

lemma modular_tail_subset_two_strips (H : ℝ) : ModularGroup.fdo ∩ {z | H ≤ z.im} ⊆
    highStrip H ∪ leftStripShift • highStrip H := by
  rintro z ⟨hz, hzH⟩
  change H ≤ z.im at hzH
  have hre := abs_lt.mp hz.2
  by_cases hzero : 0 ≤ z.re
  · exact Or.inl ⟨⟨hzero, by linarith [hre.2]⟩, hzH⟩
  · right
    let w := (1 : ℝ) +ᵥ z
    have hw : w ∈ highStrip H := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change 0 ≤ 1 + z.re
        linarith [hre.1]
      · change 1 + z.re < 1
        linarith
      · change H ≤ w.im
        simpa only [w, UpperHalfPlane.vadd_im] using hzH
    refine ⟨w, hw, ?_⟩
    change leftStripShift • w = z
    rw [leftStripShift, effectiveProjection_smul, UpperHalfPlane.modular_T_zpow_smul]
    apply UpperHalfPlane.ext
    simp [w, UpperHalfPlane.coe_vadd]

def congruenceCore (N : ℕ) (H : ℝ) : Set UpperHalfPlane :=
  ⋃ q : CongruenceCoset N, q.out • modularCore H

theorem isCompact_congruenceCore {N : ℕ} (hN : 0 < N) (H : ℝ) : IsCompact (congruenceCore N H) := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact isCompact_iUnion (fun q : CongruenceCoset N => (isCompact_modularCore H).smul q.out)

def congruenceCuspTail (N : ℕ) (H : ℝ) : Set UpperHalfPlane :=
  ⋃ q : CongruenceCoset N, (q.out • highStrip H) ∪ ((q.out * leftStripShift) • highStrip H)

theorem congruenceDomain_subset_core_union_tail (N : ℕ) (H : ℝ) :
    congruenceDomain N ⊆ congruenceCore N H ∪ congruenceCuspTail N H := by
  intro z hz
  obtain ⟨q, w, hw, rfl⟩ := mem_iUnion.mp hz
  by_cases hwH : w.im ≤ H
  · exact Or.inl (mem_iUnion.mpr ⟨q, w, ⟨ModularGroup.fdo_subset_fd hw, hwH⟩, rfl⟩)
  · right
    apply mem_iUnion.mpr
    refine ⟨q, ?_⟩
    have htail := modular_tail_subset_two_strips H ⟨hw, (lt_of_not_ge hwH).le⟩
    rcases htail with htail | ⟨v, hv, hvw⟩
    · exact Or.inl ⟨w, htail, rfl⟩
    · refine Or.inr ⟨v, hv, ?_⟩
      change (q.out * leftStripShift) • v = q.out • w
      change leftStripShift • v = w at hvw
      rw [mul_smul, hvw]

lemma highStrip_subset_widthDilation {N : ℕ} (hN : 0 < N) (H : ℝ) :
    highStrip H ⊆ widthDilation hN • highStrip (H / (N : ℝ)) := by
  intro z hz
  let w := (widthDilation hN)⁻¹ • z
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have he : widthDilation hN • w = z := smul_inv_smul _ _
  have hre : (N : ℝ) * w.re = z.re := by rw [← widthDilation_re hN w, he]
  have him : (N : ℝ) * w.im = z.im := by rw [← widthDilation_im hN w, he]
  refine ⟨w, ⟨⟨?_, ?_⟩, ?_⟩, he⟩
  · nlinarith [hz.1.1]
  · have hx : z.re < 1 := hz.1.2
    by_contra hh
    have hw1 : 1 ≤ w.re := le_of_not_gt hh
    have hm := mul_le_mul_of_nonneg_left hw1 hNR.le
    nlinarith
  · apply (div_le_iff₀ hNR).mpr
    rw [mul_comm, him]
    exact hz.2

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/GlobalCuspTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped Pointwise ENNReal MatrixGroups

noncomputable section

def cuspTailFactor (N : ℕ) (H : ℝ) : ℝ :=
  (1 / (H / (N : ℝ)) ^ 2) * ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * (H / (N : ℝ)))))

lemma cuspTailFactor_eq {N : ℕ} (hN : 0 < N) {H : ℝ} (hH : 0 < H) :
    cuspTailFactor N H = (N : ℝ) ^ 3 / H ^ 2 * (1 + Real.pi / H) := by
  unfold cuspTailFactor
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/GlobalCuspTailReal.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ENNReal

noncomputable section

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/SurfaceCoefficientCompact.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

def heightCoefficientRestriction {N : ℕ} (F : smoothL2Domain N) (n : ℤ)
    {b B : ℝ} (hb : 0 < b) : BoundedContinuousFunction (Icc b B) ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun y => heightFourierCoefficient F.val n y,
      continuousOn_iff_continuous_restrict.mp (heightCoefficient_interval_continuous F.property.2.1 n hb)⟩

def surfaceHeightCoefficientFamily {N : ℕ} (n : ℤ) {b B : ℝ} (hb : 0 < b) (C D : ℝ) :
    Set (BoundedContinuousFunction (Icc b B) ℂ) :=
  {f | ∃ F : smoothL2Domain N, f = heightCoefficientRestriction F n hb ∧
    (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤ C ∧
    IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N) ∧
    (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) ≤ D}

theorem isCompact_closure_surfaceHeightCoefficientFamily {N : ℕ} (hN : 0 < N)
    (n : ℤ) {b B C D : ℝ} (hb : 0 < b) (hbB : b < B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    IsCompact (closure (surfaceHeightCoefficientFamily (N := N) (B := B) n hb C D)) := by
  let M := 1 + Real.pi / ((N : ℝ) * b)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hsub : surfaceHeightCoefficientFamily (N := N) (B := B) n hb C D ⊆
      intervalH1Family b B (B ^ 2 * M * C) (M * D) := by
    rintro f ⟨F, rfl, hmass, hE, henergy⟩
    refine ⟨heightFourierCoefficient F.val n,
      heightFourierCoefficient (verticalDerivative F.val) n,
      heightCoefficient_interval_continuous F.property.2.1 n hb,
      heightCoefficient_interval_continuous F.property.2.1.verticalDerivative n hb,
      (fun y hy => heightFourierCoefficient_hasDerivAt F.property.2.1 n (hb.trans_le hy.1)),
      (fun _ => rfl), ?_, ?_⟩
    · exact (smooth_fourier_height_mass_bound hN F n hb hbB.le).trans
        (mul_le_mul_of_nonneg_left hmass (mul_nonneg (sq_nonneg _) hM))
    · exact (smooth_fourier_height_derivative_mass_bound hN F hE n hb hbB.le).trans
        (mul_le_mul_of_nonneg_left henergy hM)
  exact (isCompact_closure_intervalH1Family hbB
    (mul_nonneg (mul_nonneg (sq_nonneg _) hM) hC) (mul_nonneg hM hD)).of_isClosed_subset
      isClosed_closure (closure_mono hsub)

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/FiniteFourierCompact.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity

noncomputable section

lemma norm_phase_eq_one (n : ℤ) (x : ℝ) : ‖phase n x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

def boundedPhase (n : ℤ) : BoundedContinuousFunction UpperHalfPlane ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => phase n z.re)
    ((phase_continuous n).comp UpperHalfPlane.continuous_re) 1
    (fun z => (norm_phase_eq_one n z.re).le)

def clippedHeight {b B : ℝ} (hbB : b ≤ B) : C(UpperHalfPlane, Icc b B) :=
  ⟨fun z => projIcc b B hbB z.im, continuous_projIcc.comp UpperHalfPlane.continuous_im⟩

def clippedFourierSynthesis (I : Finset ℤ) {b B : ℝ} (hbB : b ≤ B)
    (a : I → BoundedContinuousFunction (Icc b B) ℂ) : BoundedContinuousFunction UpperHalfPlane ℂ :=
  ∑ n : I, (a n).compContinuous (clippedHeight hbB) * boundedPhase n

lemma continuous_clippedFourierSynthesis (I : Finset ℤ) {b B : ℝ} (hbB : b ≤ B) :
    Continuous (clippedFourierSynthesis I hbB) := by
  unfold clippedFourierSynthesis
  apply continuous_finsetSum
  intro n hn
  exact ((BoundedContinuousFunction.compContinuousCLM ℂ ℂ (clippedHeight hbB)).continuous.comp
    (continuous_apply n)).mul continuous_const

def clippedPartialSum {N : ℕ} (F : smoothL2Domain N) (I : Finset ℤ)
    {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) : BoundedContinuousFunction UpperHalfPlane ℂ :=
  clippedFourierSynthesis I hbB (fun n => heightCoefficientRestriction F n hb)

lemma clippedPartialSum_eq {N : ℕ} (F : smoothL2Domain N) (I : Finset ℤ)
    {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) (z : UpperHalfPlane) (hz : z.im ∈ Icc b B) :
    clippedPartialSum F I hb hbB z = partialSum I F.val z := by
  simp only [clippedPartialSum, clippedFourierSynthesis, BoundedContinuousFunction.sum_apply,
    BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.compContinuous_apply,
    clippedHeight, ContinuousMap.coe_mk, projIcc_of_mem hbB hz, heightCoefficientRestriction,
    BoundedContinuousFunction.mkOfCompact_apply, boundedPhase,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup, coefficient_eq _ z.im_pos]
  change (∑ n : I, heightFourierCoefficient F.val n z.im * phase n z.re) = _
  rw [partialSum]
  simp only [coefficient_eq _ z.im_pos]
  exact Finset.sum_coe_sort I (fun n : ℤ => heightFourierCoefficient F.val n z.im * phase n z.re)

theorem isCompact_closure_clippedPartialSum {N : ℕ} (hN : 0 < N) (I : Finset ℤ)
    {b B C D : ℝ} (hb : 0 < b) (hbB : b < B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    IsCompact (closure {g | ∃ F : smoothL2Domain N, g = clippedPartialSum F I hb hbB.le ∧
      (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤ C ∧
      IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) ≤ D}) := by
  let A (n : I) := closure (surfaceHeightCoefficientFamily (N := N) (B := B) n hb C D)
  have hA (n : I) : IsCompact (A n) :=
    isCompact_closure_surfaceHeightCoefficientFamily hN n hb hbB hC hD
  have hK := (isCompact_univ_pi hA).image (continuous_clippedFourierSynthesis I hbB.le)
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal
  · rintro g ⟨F, rfl, hmass, hE, henergy⟩
    refine ⟨fun n => heightCoefficientRestriction F n hb, ?_, rfl⟩
    intro n hn
    exact subset_closure ⟨F, rfl, hmass, hE, henergy⟩
  · exact hK.isClosed

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/FourierTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity ContinuousMap

noncomputable section

theorem hasSum_horocycle_tail {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) (I : Finset ℤ) :
    HasSum (fun n : ℤ => if n ∈ I then 0 else ‖coefficient F n y‖ ^ 2)
      (horizontalMass (fun z => F z - partialSum I F z) y) := by
  let f := horocycleFunction hF hper hy
  let x := toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f
  have hs := hasSum_hilbert_tail_norm_sq fourierBasis I x
  simp_rw [fourierBasis_repr] at hs
  have hcoeff (n : ℤ) : fourierCoeff x n = coefficient F n y := by
    rw [fourierCoeff_toLp]
    exact fourierCoeff_horocycleFunction hF hper hy n
  simp_rw [hcoeff] at hs
  have he : (∑ n ∈ I, coefficient F n y • fourierBasis n) =
      toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (circleProjection I f) := by
    rw [circleProjection_toLp]
    apply Finset.sum_congr rfl
    intro n hn
    rw [coe_fourierBasis, hcoeff]
  rw [he, ← circle_error_mass_eq_norm] at hs
  have hm := horocycle_error_mass_eq_circle hF hper hy I
  change horizontalMass (fun z => F z - partialSum I F z) y = _ at hm
  rwa [← hm] at hs

def horizontalCutoff (K : ℕ) : Finset ℤ := Finset.Icc (-(K : ℤ)) K

theorem horizontal_fourier_tail_le {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) (K : ℕ) :
    (K : ℝ) ^ 2 * horizontalMass (fun z => F z - partialSum (horizontalCutoff K) F z) y ≤
      horizontalMass (horizontalDerivative F) y := by
  let I := horizontalCutoff K
  have hs := (hasSum_horocycle_tail hF hper hy I).mul_left ((K : ℝ) ^ 2)
  have hD := hasSum_coefficient_sq hF.horizontalDerivative (horizontalDerivative_periodic hF hper) hy
  rw [← hs.tsum_eq, ← hD.tsum_eq]
  apply hs.summable.tsum_le_tsum _ hD.summable
  intro n
  by_cases hn : n ∈ I
  · rw [if_pos hn, mul_zero]
    exact sq_nonneg _
  · rw [if_neg hn]
    have hnI : ¬ (-(K : ℤ) ≤ n ∧ n ≤ K) := by simpa only [I, horizontalCutoff, Finset.mem_Icc] using hn
    have hKabs : (K : ℤ) ≤ |n| := by
      by_cases hnlo : n < -(K : ℤ)
      · have hh := neg_le_abs n
        omega
      · have hh := le_abs_self n
        omega
    have hKnorm : (K : ℝ) ≤ ‖(n : ℂ)‖ := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast hKabs
    have hpi : (1 : ℝ) ≤ ‖(2 * (Real.pi : ℂ))‖ := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      linarith [Real.pi_gt_three]
    have hnorm : (K : ℝ) * ‖coefficient F n y‖ ≤ ‖coefficient (horizontalDerivative F) n y‖ := by
      rw [coefficient_horizontalDerivative hF hper]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one]
      have hf := mul_le_mul_of_nonneg_left hpi (norm_nonneg (n : ℂ))
      rw [mul_one] at hf
      exact mul_le_mul_of_nonneg_right (hKnorm.trans hf) (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hnorm 2
    simpa only [mul_pow] using hsq

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/SurfaceFourierTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity

noncomputable section

theorem smooth_box_fourier_tail_le {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) (K : ℕ) :
    (K : ℝ) ^ 2 * (∫ z in cuspBox b B,
      ‖F.val z - clippedPartialSum F (horizontalCutoff K) hb hbB z‖ ^ 2) ≤
      (1 / b ^ 2) * (1 + Real.pi / ((N : ℝ) * b)) *
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  let I := horizontalCutoff K
  let G : UpperHalfPlane → ℂ := fun z => F.val z - partialSum I F.val z
  have hGcut (z : UpperHalfPlane) (hz : z ∈ cuspBox b B) :
      G z = F.val z - clippedPartialSum F I hb hbB z := by
    rw [clippedPartialSum_eq F I hb hbB z ⟨hz.1.2, hz.2⟩]
  have hGc : Continuous (fun z => F.val z - clippedPartialSum F I hb hbB z) :=
    F.property.2.1.continuous.sub (clippedPartialSum F I hb hbB).continuous
  have hGi : IntegrableOn (fun z => ‖G z‖ ^ 2) (cuspBox b B) := by
    apply ((hGc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_heightBox hb B)).mono_set
      (cuspBox_subset_heightBox b B) |>.congr_fun
        (fun z hz => by rw [hGcut z hz]; rfl) (measurableSet_cuspBox b B)
  have hcancel (z : UpperHalfPlane) : z.im ^ 2 * (1 / z.im ^ 2) * ‖G z‖ ^ 2 = ‖G z‖ ^ 2 := by
    field_simp [ne_of_gt z.im_pos]
  have hGci : IntegrableOn (fun z => z.im ^ 2 * (1 / z.im ^ 2) * ‖G z‖ ^ 2) (cuspBox b B) := by
    simp_rw [hcancel]
    exact hGi
  have hM := weighted_box_integral (F := G) (w := fun y => 1 / y ^ 2) hb hGci
  simp_rw [hcancel] at hM
  have hEh := energy_integrable_highStrip hN F hE hb
  have hA : IntegrableOn (fun z => z.im ^ 2 * ‖horizontalDerivative F.val z‖ ^ 2) (highStrip b) := by
    apply hEh.mono'
      ((UpperHalfPlane.continuous_im.pow 2).mul
        (F.property.2.1.horizontalDerivative.continuous.norm.pow 2)).measurable.aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      PeriodizationEnergy.energy_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hAc : IntegrableOn (fun z => z.im ^ 2 * (1 : ℝ) * ‖horizontalDerivative F.val z‖ ^ 2)
      (highStrip b) := by simpa only [mul_one] using hA
  have hD := weighted_highStrip_integral (F := horizontalDerivative F.val) (w := fun _ => 1) hb hAc
  simp only [one_mul, mul_one] at hD
  have hDE : (∫ y in Icc b B, horizontalMass (horizontalDerivative F.val) y) ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
    apply (setIntegral_mono_set hD.1
      (Filter.Eventually.of_forall (fun y => horizontalMass_nonneg _ y))
      (Filter.Eventually.of_forall (fun y (hy : y ∈ Icc b B) => hy.1))).trans
    rw [hD.2]
    apply (integral_mono hA hEh (fun z => ?_)).trans (smooth_energy_highStrip_bound hN F hE hb)
    rw [PeriodizationEnergy.energy_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hpoint (y : ℝ) (hy : y ∈ Icc b B) :
      (K : ℝ) ^ 2 * ((1 / y ^ 2) * horizontalMass G y) ≤
        (1 / b ^ 2) * horizontalMass (horizontalDerivative F.val) y := by
    have hypos := hb.trans_le hy.1
    have ht := horizontal_fourier_tail_le F.property.2.1 (smooth_horizontal_periodic F) hypos K
    have hw : 1 / y ^ 2 ≤ 1 / b ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hb) (by nlinarith [hy.1])
    calc
      _ = (1 / y ^ 2) * ((K : ℝ) ^ 2 * horizontalMass G y) := by ring
      _ ≤ (1 / y ^ 2) * horizontalMass (horizontalDerivative F.val) y :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hw (horizontalMass_nonneg _ _)
  have hInt := setIntegral_mono_on (hM.1.const_mul ((K : ℝ) ^ 2))
    ((hD.1.mono_set (show Icc b B ⊆ Ici b from fun _ h => h.1)).const_mul (1 / b ^ 2))
    measurableSet_Icc hpoint
  rw [integral_const_mul, integral_const_mul, hM.2] at hInt
  have heq : (∫ z in cuspBox b B, ‖G z‖ ^ 2) =
      ∫ z in cuspBox b B, ‖F.val z - clippedPartialSum F I hb hbB z‖ ^ 2 :=
    setIntegral_congr_fun (measurableSet_cuspBox b B) (fun z hz => by rw [hGcut z hz])
  rw [heq] at hInt
  exact hInt.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hDE (show 0 ≤ 1 / b ^ 2 by positivity))

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/PeriodicCompactBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ENNReal Pointwise

noncomputable section

theorem periodic_integral_compact_le {F : UpperHalfPlane → ℝ} (hF : Continuous F)
    (hn : ∀ z, 0 ≤ F z) (hper : ∀ j : ℤ, ∀ z, F ((j : ℝ) +ᵥ z) = F z)
    {K : Set UpperHalfPlane} (hK : IsCompact K) {b B : ℝ} (hb : 0 < b)
    (J : Finset ℤ) (hcover : K ⊆ ⋃ j : J, integerShift j • cuspBox b B) :
    (∫ z in K, F z) ≤ (J.card : ℝ) * ∫ z in cuspBox b B, F z := by
  have hKi : IntegrableOn F K := hF.continuousOn.integrableOn_compact hK
  have hBi : IntegrableOn F (cuspBox b B) :=
    (hF.continuousOn.integrableOn_compact (isCompact_heightBox hb B)).mono_set (cuspBox_subset_heightBox b B)
  have hh := periodic_lintegral_compact_le (F := fun z => ENNReal.ofReal (F z))
    (fun j z => congrArg ENNReal.ofReal (hper j z)) J hcover
  rw [← ofReal_integral_eq_lintegral_ofReal hKi (Filter.Eventually.of_forall hn),
    ← ofReal_integral_eq_lintegral_ofReal hBi (Filter.Eventually.of_forall hn),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hn))).mp hh

lemma clippedFourierSynthesis_periodic (I : Finset ℤ) {b B : ℝ} (hbB : b ≤ B)
    (a : I → BoundedContinuousFunction (Icc b B) ℂ) (k : ℤ) (z : UpperHalfPlane) :
    clippedFourierSynthesis I hbB a ((k : ℝ) +ᵥ z) = clippedFourierSynthesis I hbB a z := by
  simp only [clippedFourierSynthesis, BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.mul_apply,
    BoundedContinuousFunction.compContinuous_apply, clippedHeight, ContinuousMap.coe_mk,
    UpperHalfPlane.vadd_im, boundedPhase, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
    UpperHalfPlane.vadd_re]
  apply Finset.sum_congr rfl
  intro n hn
  rw [add_comm (k : ℝ) z.re, phase_add_int]

theorem smooth_compact_fourier_tail_le {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    {S : Set UpperHalfPlane} (hS : IsCompact S) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (J : Finset ℤ) (hcover : S ⊆ ⋃ j : J, integerShift j • cuspBox b B) (K : ℕ) :
    (K : ℝ) ^ 2 * (∫ z in S, ‖F.val z - clippedPartialSum F (horizontalCutoff K) hb hbB z‖ ^ 2) ≤
      (J.card : ℝ) * ((1 / b ^ 2) * (1 + Real.pi / ((N : ℝ) * b))) *
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  let g := clippedPartialSum F (horizontalCutoff K) hb hbB
  have hc : Continuous (fun z => ‖F.val z - g z‖ ^ 2) := (F.property.2.1.continuous.sub g.continuous).norm.pow 2
  have hp (j : ℤ) (z : UpperHalfPlane) : ‖F.val ((j : ℝ) +ᵥ z) - g ((j : ℝ) +ᵥ z)‖ ^ 2 =
      ‖F.val z - g z‖ ^ 2 := by
    rw [smooth_horizontal_periodic F, show g ((j : ℝ) +ᵥ z) = g z from
      clippedFourierSynthesis_periodic _ _ _ j z]
  have hmass := periodic_integral_compact_le hc (fun _ => sq_nonneg _) hp hS hb J hcover
  calc
    _ ≤ (K : ℝ) ^ 2 * ((J.card : ℝ) * ∫ z in cuspBox b B, ‖F.val z - g z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hmass (sq_nonneg _)
    _ = (J.card : ℝ) * ((K : ℝ) ^ 2 * ∫ z in cuspBox b B, ‖F.val z - g z‖ ^ 2) := by ring
    _ ≤ (J.card : ℝ) * (((1 / b ^ 2) * (1 + Real.pi / ((N : ℝ) * b))) *
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) :=
      mul_le_mul_of_nonneg_left (smooth_box_fourier_tail_le hN F hE hb hbB K) (Nat.cast_nonneg _)
    _ = _ := by ring

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/GlobalRellich.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

lemma exists_nat_inverse_square_lt {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ T / (K : ℝ) ^ 2 < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 + T / ε)
  have hK1 : 1 < (K : ℝ) := by linarith [div_nonneg hT hε.le]
  have hTK : T < (K : ℝ) * ε := (div_lt_iff₀ hε).mp (by linarith : T / ε < (K : ℝ))
  refine ⟨K, by exact_mod_cast hK1.le, ?_⟩
  apply (div_lt_iff₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < K))).mpr
  have hm : (K : ℝ) * ε ≤ (K : ℝ) ^ 2 * ε :=
    mul_le_mul_of_nonneg_right (by nlinarith : (K : ℝ) ≤ (K : ℝ) ^ 2) hε.le
  nlinarith

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/TauCetiPort/Smooth/ZeroEigenvalue/ProbeEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralGap PoincareBound
open scoped ComplexConjugate

noncomputable section


lemma heightTest_memLp {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b) :
    MemLp (fun y : ℝ => (1 / y ^ 2 : ℝ) • φ y) 2 (volume.restrict (Icc b B)) := by
  have hm : Measurable (fun y : ℝ => (1 / y ^ 2 : ℝ) • φ y) :=
    (measurable_const.div (measurable_id.pow_const 2)).smul hφ.measurable
  have hc : ContinuousOn (fun y : ℝ => (1 / y ^ 2 : ℝ) • φ y) (Icc b B) :=
    (continuousOn_const.div (continuousOn_id.pow 2)
      (fun y (hy : y ∈ Icc b B) => pow_ne_zero _ (hb.trans_le hy.1).ne')).smul hφ.continuousOn
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    ((hc.norm.pow 2).integrableOn_compact isCompact_Icc)

theorem exists_poincare_pairing_energy_bound {N : ℕ} (hN : 0 < N) {n : ℤ} (hn : n ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : smoothL2Domain N)
      (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N)),
      ‖inner ℂ (smoothL2Embedding N F) (poincareL2 hN n hφ hb hcut)‖ ^ 2 ≤
        C * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  let ht := heightTest_memLp hφ (B := B) hb
  let T := ht.toLp (fun y : ℝ => (1 / y ^ 2 : ℝ) • φ y)
  let M : ℝ := 1 + Real.pi / ((N : ℝ) * b)
  refine ⟨M * ‖T‖ ^ 2, by dsimp [M]; positivity, fun F hE => ?_⟩
  have hc : MemLp (heightFourierCoefficient F.val n) 2 (volume.restrict (Icc b B)) := by
    apply (memLp_two_iff_integrable_sq_norm
      (heightFourierCoefficient_measurable F.property.2.1.continuous.measurable n).aestronglyMeasurable).mpr
    exact ((heightCoefficient_interval_continuous F.property.2.1 n hb).norm.pow 2).integrableOn_compact isCompact_Icc
  let f := hc.toLp (heightFourierCoefficient F.val n)
  have hpair : inner ℂ (smoothL2Embedding N F) (poincareL2 hN n hφ hb hcut) = inner ℂ f T := by
    change inner ℂ (SpectralProbe.continuousSurfaceVector F.property.2.1.continuous F.property.1 F.property.2.2)
      (poincareL2 hN n hφ hb hcut) = _
    rw [SpectralProbe.continuousSurfaceVector_inner_poincare hN F.property.2.1.continuous
      F.property.1 F.property.2.2 n hφ hb hcut]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Icc b B ⊆ Ioi (0 : ℝ) from fun _ hy => hb.trans_le hy.1)
      (fun y hy => by
        have hz : φ y = 0 := by
          by_contra hh
          exact hy.2 (hcut y hh)
        simp only [hz, zero_mul, smul_zero])]
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp, ht.coeFn_toLp] with y hfy hTy
    change f y = heightFourierCoefficient F.val n y at hfy
    change T y = (1 / y ^ 2 : ℝ) • φ y at hTy
    rw [RCLike.inner_apply, hfy, hTy]
    simp only [Complex.real_smul]
    ring
  have hf : ‖f‖ ^ 2 ≤ M * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
    rw [l2_norm_sq_eq_integral]
    have he := smooth_nonzero_fourier_height_energy_bound hN F hE hn hb hbB
    apply le_trans (le_of_eq ?_) he
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp] with y hy
    rw [hy]
  rw [hpair]
  have hCS := pow_le_pow_left₀ (norm_nonneg (inner ℂ f T)) (norm_inner_le_norm (𝕜 := ℂ) f T) 2
  rw [mul_pow] at hCS
  exact hCS.trans ((mul_le_mul_of_nonneg_right hf (sq_nonneg ‖T‖)).trans_eq (by ring))

end

end Erdos287.TauCetiPort.Smooth
end
end

-- Source: Erdos287/TauCetiPort/Smooth/ZeroEigenvalue/CorePairings.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare

noncomputable section


theorem exists_form_poincare_pairing_bound {N : ℕ} (hN : 0 < N) {n : ℤ} (hn : n ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : SurfaceFormDomain hN,
      ‖inner ℂ ((surfaceEnergyEmbedding hN).j v) (poincareL2 hN n hφ hb hcut)‖ ^ 2 ≤
        C * (‖v‖ ^ 2 - ‖(surfaceEnergyEmbedding hN).j v‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_poincare_pairing_energy_bound hN hn hφ hb hbB hcut
  refine ⟨C, hC, fun v => ?_⟩
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_le (((surfaceEnergyEmbedding hN).j.continuous.inner continuous_const).norm.pow 2)
      (continuous_const.mul ((continuous_norm.pow 2).sub
        ((surfaceEnergyEmbedding hN).j.continuous.norm.pow 2)))
  · intro x
    have h := hbound (FormJet.coreSmooth hN x) (FormJet.coreSmooth_energy hN x)
    change ‖inner ℂ ((surfacePositiveCore hN).inclusion (x : SurfaceFormDomain hN)) _‖ ^ 2 ≤
      C * (‖(x : SurfaceFormDomain hN)‖ ^ 2 -
        ‖(surfacePositiveCore hN).inclusion (x : SurfaceFormDomain hN)‖ ^ 2)
    rw [HilbertResolvent.PositiveCore.inclusion_coe, UniformSpace.Completion.norm_coe,
      ← FormJet.coreSmooth_embedding hN x]
    have he : (∫ z in congruenceDomain N, PeriodizationEnergy.energy (FormJet.coreSmooth hN x).val z) =
        ‖x‖ ^ 2 - ‖smoothL2Embedding N (FormJet.coreSmooth hN x)‖ ^ 2 := by
      linarith [FormJet.coreSmooth_norm_sq hN x]
    rwa [← he]

lemma zeroEigenvector_form_lift {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (heig : surfaceLaplacian hN u = 0) :
    ∃ v : SurfaceFormDomain hN, (surfaceEnergyEmbedding hN).j v = u.val ∧
      ‖v‖ ^ 2 - ‖(surfaceEnergyEmbedding hN).j v‖ ^ 2 = 0 := by
  let D := surfaceEnergyEmbedding hN
  let v := D.j.adjoint u.val
  have hv : D.j v = u.val := by
    have h := D.operator_coordinates u
    change surfaceResolvent hN (surfaceLaplacian hN u + u.val) = u.val at h
    rw [heig, zero_add] at h
    exact h
  refine ⟨v, hv, ?_⟩
  have hi := D.j.adjoint_inner_left v u.val
  change inner ℂ v v = inner ℂ u.val (D.j v) at hi
  rw [hv] at hi
  have hn : ‖v‖ ^ 2 = ‖u.val‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) v, norm_sq_eq_re_inner (𝕜 := ℂ) u.val, hi]
  rw [hv, hn, sub_self]

theorem zeroEigenvector_poincare_pairing {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (heig : surfaceLaplacian hN u = 0)
    {n : ℤ} (hn : n ≠ 0) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    inner ℂ u.val (poincareL2 hN n hφ hb hcut) = 0 := by
  obtain ⟨v, hv, hnorm⟩ := zeroEigenvector_form_lift hN u heig
  obtain ⟨C, _hC, hbound⟩ := exists_form_poincare_pairing_bound hN hn hφ hb hbB hcut
  have h := hbound v
  rw [hnorm, mul_zero, hv] at h
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (inner ℂ u.val (poincareL2 hN n hφ hb hcut))]

end

end Erdos287.TauCetiPort.Smooth
end
end

-- Source: Erdos287/MaassPoincare/SmallBandCompactness/Cells.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set
open scoped Pointwise

noncomputable section


lemma congruenceCells_pairwiseDisjoint (N : ℕ) :
    Pairwise (fun p q : CongruenceCoset N =>
      Disjoint (p.out • ModularGroup.fdo) (q.out • ModularGroup.fdo)) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  rintro z ⟨u, hu, huz⟩ ⟨v, hv, hvz⟩
  change p.out • u = z at huz
  change q.out • v = z at hvz
  have hact : (q.out⁻¹ * p.out) • u = v := by
    rw [mul_smul, huz, ← hvz, inv_smul_smul]
  have he := effective_fdo_unique (q.out⁻¹ * p.out) u hu (by rw [hact]; exact hv)
  have hout : p.out = q.out := by
    have hh := congrArg (fun g : effectiveModular => q.out * g) he
    simpa only [mul_assoc, mul_inv_cancel_left, mul_one] using hh
  apply hpq
  calc
    p = congruenceClass p.out := (Quotient.out_eq p).symm
    _ = congruenceClass q.out := congrArg congruenceClass hout
    _ = q := Quotient.out_eq q

lemma integral_cell_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : effectiveModular) (D : Set UpperHalfPlane) (f : UpperHalfPlane → E) :
    (∫ z in D, f (g • z)) = ∫ z in g • D, f z := by
  have hm := (effective_measurePreserving g).restrict_image_emb (measurableEmbedding_const_smul g) D
  rw [Set.image_smul] at hm
  exact hm.integral_comp (measurableEmbedding_const_smul g) f

lemma integrable_cell_pullback_iff {E : Type*} [NormedAddCommGroup E]
    (g : effectiveModular) (D : Set UpperHalfPlane) (f : UpperHalfPlane → E) :
    IntegrableOn (fun z => f (g • z)) D ↔ IntegrableOn f (g • D) := by
  have hm := (effective_measurePreserving g).restrict_image_emb (measurableEmbedding_const_smul g) D
  rw [Set.image_smul] at hm
  exact hm.integrable_comp_emb (measurableEmbedding_const_smul g)

lemma integral_congruenceDomain_eq_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {N : ℕ} {f : UpperHalfPlane → E} (hf : IntegrableOn f (congruenceDomain N)) :
    (∫ z in congruenceDomain N, f z) =
      ∑' q : CongruenceCoset N, ∫ z in ModularGroup.fdo, f (q.out • z) := by
  unfold congruenceDomain
  rw [integral_iUnion
    (fun q : CongruenceCoset N => (ModularGroup.isOpen_fdo.smul q.out).measurableSet)
    (congruenceCells_pairwiseDisjoint N) hf]
  exact tsum_congr (fun q => (integral_cell_pullback q.out ModularGroup.fdo f).symm)

end

end Erdos287.MaassPoincare.SmallBandCompactness
end
end

-- Source: Erdos287/MaassPoincare/SmallBandCompactness/CellHardy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set

noncomputable section


def modularHighStrip : Set UpperHalfPlane := rectangle (Ioo (-(1 / 2)) (1 / 2)) (Ici 2)

def modularTruncation : Set UpperHalfPlane := ModularGroup.fdo ∩ {z | z.im ≤ 4}

lemma modularHighStrip_subset_fdo : modularHighStrip ⊆ ModularGroup.fdo := by
  intro z hz
  refine ⟨?_, abs_lt.mpr hz.1⟩
  rw [Complex.normSq_apply]
  change 1 < z.re * z.re + z.im * z.im
  have hy : (2 : ℝ) ≤ z.im := hz.2
  nlinarith [sq_nonneg z.re]

lemma vertical_energy_le (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2 ≤ PeriodizationEnergy.energy F z := by
  rw [PeriodizationEnergy.energy_eq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)

theorem modular_cell_hardy {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hmass : IntegrableOn (fun z => ‖F z‖ ^ 2) ModularGroup.fdo)
    (henergy : IntegrableOn (PeriodizationEnergy.energy F) ModularGroup.fdo) :
    (∫ z in ModularGroup.fdo, ‖F z‖ ^ 2) ≤
      4 * (∫ z in ModularGroup.fdo, PeriodizationEnergy.energy F z) +
      6 * (∫ z in modularTruncation, ‖F z‖ ^ 2) := by
  let L : Set UpperHalfPlane := ModularGroup.fdo ∩ {z | z.im < 2}
  have hlow : L ⊆ modularTruncation := by
    intro z hz
    have hz2 : z.im < 2 := hz.2
    exact ⟨hz.1, show z.im ≤ 4 from by linarith⟩
  have hcore : modularTruncation ⊆ ModularGroup.fdo := inter_subset_left
  have hmasscore := hmass.mono_set hcore
  have hmasstail := hmass.mono_set modularHighStrip_subset_fdo
  have henergytail := henergy.mono_set modularHighStrip_subset_fdo
  have hvertical : IntegrableOn (fun z => z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2) modularHighStrip := by
    apply henergytail.mono'
      (((UpperHalfPlane.continuous_im.pow 2).mul
        (hF.verticalDerivative_continuous.norm.pow 2)).measurable.aestronglyMeasurable)
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact vertical_energy_le F z
  have hh := rectangle_hardy_collar hF measurableSet_Ioo (by norm_num : (0 : ℝ) < 2)
    hmasstail hvertical
  have hV : (∫ z in modularHighStrip, z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2) ≤
      ∫ z in modularHighStrip, PeriodizationEnergy.energy F z :=
    integral_mono_ae hvertical henergytail (Filter.Eventually.of_forall (vertical_energy_le F))
  have hE : (∫ z in modularHighStrip, PeriodizationEnergy.energy F z) ≤
      ∫ z in ModularGroup.fdo, PeriodizationEnergy.energy F z :=
    setIntegral_mono_set henergy (Filter.Eventually.of_forall (PeriodizationEnergy.energy_nonneg F))
      (Filter.Eventually.of_forall modularHighStrip_subset_fdo)
  have hcollar : rectangle (Ioo (-(1 / 2 : ℝ)) (1 / 2)) (Icc (2 : ℝ) (2 * 2)) ⊆
      modularTruncation := by
    intro z hz
    have hz4 : z.im ≤ 2 * 2 := hz.2.2
    exact ⟨modularHighStrip_subset_fdo ⟨hz.1, hz.2.1⟩, show z.im ≤ 4 from by linarith⟩
  have hM : (∫ z in rectangle (Ioo (-(1 / 2 : ℝ)) (1 / 2)) (Icc (2 : ℝ) (2 * 2)), ‖F z‖ ^ 2) ≤
      ∫ z in modularTruncation, ‖F z‖ ^ 2 :=
    setIntegral_mono_set hmasscore (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hcollar)
  have hL : (∫ z in L, ‖F z‖ ^ 2) ≤ ∫ z in modularTruncation, ‖F z‖ ^ 2 :=
    setIntegral_mono_set hmasscore (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hlow)
  have hsplit : ModularGroup.fdo = L ∪ modularHighStrip := by
    ext z
    constructor
    · intro hz
      by_cases hy : z.im < 2
      · exact Or.inl ⟨hz, hy⟩
      · exact Or.inr ⟨abs_lt.mp hz.2, le_of_not_gt hy⟩
    · exact fun hz => hz.elim (fun hl => hl.1) (fun ht => modularHighStrip_subset_fdo ht)
  have hd : Disjoint L modularHighStrip := Set.disjoint_left.mpr (fun z hz ht => not_lt.mpr ht.2 hz.2)
  have hi := setIntegral_union hd (measurableSet_rectangle measurableSet_Ioo measurableSet_Ici)
    (hmass.mono_set (show L ⊆ ModularGroup.fdo from inter_subset_left)) hmasstail
  rw [← hsplit] at hi
  change (∫ z in modularHighStrip, ‖F z‖ ^ 2) ≤
    4 * (∫ z in modularHighStrip, z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2) + _ at hh
  linarith

end

end Erdos287.MaassPoincare.SmallBandCompactness
end
end

-- Source: Erdos287/SpectralGap/MeasurableCuspFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity
open scoped MatrixGroups

noncomputable section


lemma measurable_cusp_horocycle_memLp_ae {F : UpperHalfPlane → ℂ} (hF : Measurable F)
    {b : ℝ} (hb : 0 < b) (hMass : IntegrableOn (fun z => ‖F z‖ ^ 2) (highStrip b)) :
    ∀ᵐ y ∂volume.restrict (Ici b), MemLp (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩))
      2 (volume.restrict (Ico (0 : ℝ) 1)) := by
  have hMc := Complex.ofRealCLM.integrable_comp hMass
  have hcoord := (integrable_highStrip_iff_coordinate hb _).mp hMc
  filter_upwards [hcoord.prod_left_ae, ae_restrict_mem measurableSet_Ici] with y hy hyb
  have hyp := hb.trans_le hyb
  have he (x : ℝ) : (coordinateAreaIntegrand (fun z => Complex.ofRealCLM (‖F z‖ ^ 2)) (x, y)).re =
      (1 / y ^ 2) * ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 := by
    change ((1 / y ^ 2 : ℝ) • ((‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 : ℝ) : ℂ)).re = _
    rw [Complex.smul_re, Complex.ofReal_re, smul_eq_mul]
  have hweighted : Integrable (fun x : ℝ => (1 / y ^ 2) * ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2)
      (volume.restrict (Ico (0 : ℝ) 1)) := by
    apply hy.re.congr
    filter_upwards [] with x
    exact he x
  have hsq : Integrable (fun x : ℝ => ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2)
      (volume.restrict (Ico (0 : ℝ) 1)) := by
    convert hweighted.const_mul (y ^ 2) using 1
    funext x
    field_simp [hyp.ne']
  apply (memLp_two_iff_integrable_sq_norm ?_).mpr hsq
  exact (hF.comp (measurable_ofComplex_chart.comp
    (Complex.measurableEquivRealProd.symm.measurable.comp
      (measurable_id.prodMk measurable_const)))).aestronglyMeasurable

theorem measurable_cusp_fourier_tail {F : UpperHalfPlane → ℂ} (hF : Measurable F)
    (n : ℤ) {b : ℝ} (hb : 0 < b)
    (hMass : IntegrableOn (fun z => ‖F z‖ ^ 2) (highStrip b)) :
    IntegrableOn (fun y => ‖heightFourierCoefficient F n y / (y : ℂ)‖ ^ 2) (Ici b) ∧
      (∫ y in Ici b, ‖heightFourierCoefficient F n y / (y : ℂ)‖ ^ 2) ≤
        ∫ z in highStrip b, ‖F z‖ ^ 2 := by
  have hcancel (z : UpperHalfPlane) : z.im ^ 2 * (1 / z.im ^ 2) * ‖F z‖ ^ 2 = ‖F z‖ ^ 2 := by
    field_simp [z.im_pos.ne']
  have hM := weighted_highStrip_integral (F := F) (w := fun y => 1 / y ^ 2) hb
    (show IntegrableOn (fun z => z.im ^ 2 * (1 / z.im ^ 2) * ‖F z‖ ^ 2) (highStrip b) by
      simp_rw [hcancel]; exact hMass)
  simp_rw [hcancel] at hM
  have hmeas := ((heightFourierCoefficient_measurable hF n).div Complex.measurable_ofReal).norm.pow_const 2
  have hnorm (y : ℝ) : ‖heightFourierCoefficient F n y / (y : ℂ)‖ ^ 2 =
      (1 / y ^ 2) * ‖heightFourierCoefficient F n y‖ ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    ring
  have hbound : ∀ᵐ y ∂volume.restrict (Ici b),
      ‖heightFourierCoefficient F n y / (y : ℂ)‖ ^ 2 ≤ (1 / y ^ 2) * horizontalMass F y := by
    filter_upwards [measurable_cusp_horocycle_memLp_ae hF hb hMass] with y hy
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (norm_heightFourierCoefficient_sq_le F n y hy)
      (one_div_nonneg.mpr (sq_nonneg _))
  have hI : IntegrableOn (fun y => ‖heightFourierCoefficient F n y / (y : ℂ)‖ ^ 2) (Ici b) := by
    apply hM.1.mono' hmeas.aestronglyMeasurable
    filter_upwards [hbound] with y hy
    change ‖‖heightFourierCoefficient F n y / (y : ℂ)‖ ^ 2‖ ≤ _
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact ⟨hI, (integral_mono_ae hI hM.1 hbound).trans_eq hM.2⟩

theorem normalizedL2Cusp_fourier_tail {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y => ‖heightFourierCoefficient (normalizedL2CuspLift hN g u) n y / (y : ℂ)‖ ^ 2)
        (Ici b) ∧
      (∫ y in Ici b, ‖heightFourierCoefficient (normalizedL2CuspLift hN g u) n y / (y : ℂ)‖ ^ 2) ≤
        ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) * ‖u‖ ^ 2 := by
  have hm := normalizedL2CuspLift_integrable_and_mass_le hN g u hb
  have hh := measurable_cusp_fourier_tail (normalizedL2CuspLift_measurable hN g u) n hb hm.1
  exact ⟨hh.1, hh.2.trans hm.2⟩

theorem normalizedL2Cusp_fourier_locallyIntegrable {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) :
    LocallyIntegrableOn (heightFourierCoefficient (normalizedL2CuspLift hN g u) n) (Ioi (0 : ℝ)) := by
  intro y hy
  change 0 < y at hy
  let b := y / 2
  let B := y + 1
  have hb : 0 < b := by dsimp [b]; linarith
  have hB : 0 < B := by dsimp [B]; linarith
  refine ⟨Icc b B, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by dsimp [b]; linarith)
    (by dsimp [B]; linarith)), ?_⟩
  let c := heightFourierCoefficient (normalizedL2CuspLift hN g u) n
  have hm := heightFourierCoefficient_measurable (normalizedL2CuspLift_measurable hN g u) n
  have hi : IntegrableOn (fun t => ‖c t / (t : ℂ)‖ ^ 2) (Icc b B) :=
    (normalizedL2Cusp_fourier_tail hN g u n hb).1.mono_set (fun t ht => ht.1)
  have hiw : IntegrableOn (fun t => t ^ 2 * ‖c t / (t : ℂ)‖ ^ 2) (Icc b B) := by
    apply hi.bdd_mul (measurable_id.pow_const 2).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hb.le.trans ht.1) ht.2 2
  have hisq : IntegrableOn (fun t => ‖c t‖ ^ 2) (Icc b B) := by
    apply hiw.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp [(hb.trans_le ht.1).ne']
  exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hisq).integrable (by norm_num)

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/TauCetiPort/SmoothBridge/FourierSlices.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.SmoothBridge

open MeasureTheory Set MaassPoincare SpectralGap
open scoped ENNReal

noncomputable section

theorem ae_eq_of_fourierCoeffOn_eq {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Ico (0 : ℝ) 1)))
    (he : ∀ n : ℤ, fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f n =
      fourierCoeffOn (by norm_num : (0 : ℝ) < 1) g n) :
    f =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] g := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  rw [restrict_Ico_eq_restrict_Ioc] at hf hg ⊢
  have hf' : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by simpa using hf
  have hg' : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by simpa using hg
  let F := hf'.memLp_liftIoc.haarAddCircle
  let G := hg'.memLp_liftIoc.haarAddCircle
  have hLp : F.toLp _ = G.toLp _ := by
    apply (fourierBasis (T := (1 : ℝ))).repr.injective
    ext n
    simp only [fourierBasis_repr]
    rw [congrFun (fourierCoeff_congr_ae F.coeFn_toLp) n,
      congrFun (fourierCoeff_congr_ae G.coeFn_toLp) n,
      fourierCoeff_liftIoc_eq, fourierCoeff_liftIoc_eq]
    simpa only [zero_add] using he n
  have hcircle := (F.toLp_eq_toLp_iff G).mp hLp
  have hvol : AddCircle.liftIoc 1 0 f =ᵐ[volume] AddCircle.liftIoc 1 0 g := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simpa using hcircle
  have hreal := (UnitAddCircle.measurePreserving_mk 0).quasiMeasurePreserving.ae hvol
  simp only [zero_add] at hreal
  filter_upwards [hreal, ae_restrict_mem measurableSet_Ioc] with x hx hxm
  have hxm' : x ∈ Ioc (0 : ℝ) (0 + 1) := by simpa using hxm
  simpa only [AddCircle.liftIoc_coe_apply hxm'] using hx

theorem continuous_horocycle_memLp {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    {y : ℝ} (hy : 0 < y) :
    MemLp (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩))
      2 (volume.restrict (Ico (0 : ℝ) 1)) := by
  have hc : Continuous (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) := by
    apply hF.comp
    have he : (fun x : ℝ => UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) =
        fun x : ℝ => (⟨(⟨x, y⟩ : ℂ), hy⟩ : UpperHalfPlane) := by
      funext x
      exact UpperHalfPlane.ofComplex_apply_of_im_pos hy
    rw [he]
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (⟨x, y⟩ : ℂ))
    have he' : (fun x : ℝ => (⟨x, y⟩ : ℂ)) =
        fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I := by
      funext x
      exact Complex.ext (by simp) (by simp)
    rw [he']
    exact Complex.continuous_ofReal.add continuous_const
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  exact (hc.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self

theorem surfaceL2Lift_horocycle_memLp_ae {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) :
    ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      MemLp (fun x : ℝ => surfaceL2Lift u (UpperHalfPlane.ofComplex ⟨x, y⟩))
        2 (volume.restrict (Ico (0 : ℝ) 1)) := by
  have hcover : Ioi (0 : ℝ) = ⋃ n : ℕ, Ici (1 / (n + 1 : ℝ)) := by
    ext y
    simp only [mem_Ioi, mem_iUnion, mem_Ici]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩
      exact (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)).trans_le hn
  rw [hcover, ae_restrict_iUnion_iff]
  intro n
  exact measurable_cusp_horocycle_memLp_ae (surfaceL2Lift_measurable u)
    (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))
    (surfaceL2Lift_integrable_sq_highStrip hN u (by positivity))

end

end Erdos287.TauCetiPort.SmoothBridge
end
end

-- Source: Erdos287/TauCetiPort/SmoothBridge/Reconstruction.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.SmoothBridge

open MeasureTheory Set MaassPoincare
open scoped Pointwise

noncomputable section

theorem ae_eq_standardStrip_of_horocycle_ae {F G : UpperHalfPlane → ℂ}
    (hF : Measurable F) (hG : Measurable G)
    (he : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) =ᵐ[
        volume.restrict (Ico (0 : ℝ) 1)]
      (fun x : ℝ => G (UpperHalfPlane.ofComplex ⟨x, y⟩))) :
    F =ᵐ[volume.restrict standardStrip] G := by
  let c : ℝ × ℝ → UpperHalfPlane := fun p => UpperHalfPlane.ofComplex ⟨p.1, p.2⟩
  have hcm : Measurable c := measurable_ofComplex_chart.comp
    Complex.measurableEquivRealProd.symm.measurable
  have hpred : MeasurableSet {p : ℝ × ℝ | F (c p) = G (c p)} :=
    measurableSet_eq_fun (hF.comp hcm) (hG.comp hcm)
  have hp : (fun p => F (c p)) =ᵐ[
      (volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))]
      (fun p => G (c p)) :=
    (Measure.ae_prod_iff_ae_ae hpred).mpr ((Measure.ae_ae_comm hpred).mpr he)
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hp
  have hc := (Complex.volume_preserving_equiv_real_prod.restrict_preimage
    (measurableSet_Ico.prod measurableSet_Ioi)).quasiMeasurePreserving.ae hp
  rw [← coe_standardStrip] at hc
  have hb := (coe_restrict_base_measurePreserving standardStrip).quasiMeasurePreserving.ae hc
  have hb' : F =ᵐ[(volume.comap UpperHalfPlane.coe).restrict standardStrip] G := by
    filter_upwards [hb] with z hz
    change F (UpperHalfPlane.ofComplex
      (Complex.measurableEquivRealProd.symm (Complex.measurableEquivRealProd z))) =
      G (UpperHalfPlane.ofComplex
      (Complex.measurableEquivRealProd.symm (Complex.measurableEquivRealProd z))) at hz
    simpa only [MeasurableEquiv.symm_apply_apply, UpperHalfPlane.ofComplex_apply] using hz
  have habs : (volume : Measure UpperHalfPlane) ≪ volume.comap UpperHalfPlane.coe := by
    rw [UpperHalfPlane.volume_def]
    exact withDensity_absolutelyContinuous _ _
  exact (habs.restrict standardStrip).ae_eq hb'

theorem ae_eq_of_standardStrip_of_periodic {N : ℕ} {F : UpperHalfPlane → ℂ}
    (hF : Measurable F) (u : Lp ℂ 2 (quotientArea N))
    (hper : ∀ (k : ℤ) z, F ((k : ℝ) +ᵥ z) = F z)
    (he : F =ᵐ[volume.restrict standardStrip] surfaceL2Lift u) :
    F =ᵐ[volume] surfaceL2Lift u := by
  let T : Set UpperHalfPlane := {z | F z ≠ surfaceL2Lift u z}
  have hTm : MeasurableSet T :=
    (measurableSet_eq_fun hF (surfaceL2Lift_measurable u)).compl
  have hTD : volume (T ∩ standardStrip) = 0 := by
    have hh : (volume.restrict standardStrip) T = 0 := ae_iff.mp he
    rwa [Measure.restrict_apply hTm] at hh
  have hTi (h : effectiveInfinity N) : h • T = T := by
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change (F (h⁻¹ • z) ≠ surfaceL2Lift u (h⁻¹ • z)) ↔
      (F z ≠ surfaceL2Lift u z)
    obtain ⟨l, hl⟩ := effectiveInfinity_exists_translation h⁻¹
    have hraw : surfaceL2Lift u (h⁻¹ • z) = surfaceL2Lift u z :=
      surfaceL2Lift_invariant u (h⁻¹).val z
    rw [hraw, hl, hper]
  exact ae_iff.mpr
    ((isFundamentalDomain_standardStrip N).measure_zero_of_invariant T hTi hTD)

theorem ae_eq_surfaceL2Lift_of_fourier {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {F : UpperHalfPlane → ℂ}
    (hF : Continuous F)
    (hper : ∀ (k : ℤ) z, F ((k : ℝ) +ᵥ z) = F z)
    (hcoeff : ∀ n : ℤ, ∀ᵐ y : ℝ, 0 < y →
      heightFourierCoefficient (surfaceL2Lift u) n y = heightFourierCoefficient F n y) :
    F =ᵐ[volume] surfaceL2Lift u := by
  apply ae_eq_of_standardStrip_of_periodic hF.measurable u hper
  apply ae_eq_standardStrip_of_horocycle_ae hF.measurable (surfaceL2Lift_measurable u)
  have hc : ∀ᵐ y : ℝ, ∀ n : ℤ, 0 < y →
      heightFourierCoefficient (surfaceL2Lift u) n y = heightFourierCoefficient F n y :=
    ae_all_iff.mpr hcoeff
  filter_upwards [surfaceL2Lift_horocycle_memLp_ae hN u, ae_restrict_of_ae hc,
    ae_restrict_mem measurableSet_Ioi] with y hy hcy hypos
  apply ae_eq_of_fourierCoeffOn_eq (continuous_horocycle_memLp hF hypos) hy
  intro n
  rw [← heightFourierCoefficient_eq_fourierCoeffOn,
    ← heightFourierCoefficient_eq_fourierCoeffOn]
  exact (hcy n hypos).symm

theorem invariant_of_continuous_ae_surfaceL2Lift {N : ℕ}
    (u : Lp ℂ 2 (quotientArea N)) {F : UpperHalfPlane → ℂ}
    (hF : Continuous F) (he : F =ᵐ[volume] surfaceL2Lift u) :
    ∀ (g : effectiveGamma0 N) z, F (g • z) = F z := by
  intro g
  have hcomp := (effective_measurePreserving (g : effectiveModular)).quasiMeasurePreserving.ae he
  have hae : (fun z => F (g • z)) =ᵐ[volume] F := by
    filter_upwards [hcomp, he] with z hgz hz
    exact hgz.trans ((surfaceL2Lift_invariant u g z).trans hz.symm)
  exact congrFun (Measure.eq_of_ae_eq hae (hF.comp (continuous_const_smul g)) hF)

theorem ae_eq_and_invariant_of_fourier {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {F : UpperHalfPlane → ℂ}
    (hF : Continuous F)
    (hper : ∀ (k : ℤ) z, F ((k : ℝ) +ᵥ z) = F z)
    (hcoeff : ∀ n : ℤ, ∀ᵐ y : ℝ, 0 < y →
      heightFourierCoefficient (surfaceL2Lift u) n y = heightFourierCoefficient F n y) :
    (F =ᵐ[volume] surfaceL2Lift u) ∧
      ∀ (g : effectiveGamma0 N) z, F (g • z) = F z := by
  have he := ae_eq_surfaceL2Lift_of_fourier hN u hF hper hcoeff
  exact ⟨he, invariant_of_continuous_ae_surfaceL2Lift u hF he⟩

end

end Erdos287.TauCetiPort.SmoothBridge
end
end

-- Source: Erdos287/SpectralGap/Hecke/Fricke.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare CuspNormalizer
open scoped MatrixGroups

noncomputable section


def frickeData (N : ℕ) : Data N 1 :=
  { a := 0, b := -1, c := 1, d := 0, bezout := by ring }

lemma coe_fricke_smul {N : ℕ} (hN : 0 < N) (z : UpperHalfPlane) :
    (((frickeData N).element hN • z : UpperHalfPlane) : ℂ) = -(1 : ℂ) / ((N : ℂ) * z) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have hs : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hN))
  norm_num [Data.element, Data.matrix, Data.integralMatrix, frickeData, Matrix.smul_apply,
    Matrix.map_apply]
  push_cast
  field_simp [hs]

theorem fricke_dilation {N p : ℕ} (hN : 0 < N) (hp : 0 < p) (z : UpperHalfPlane) :
    (frickeData N).element hN • (widthDilation hp • z) =
      (frickeData (N * p)).element (Nat.mul_pos hN hp) • z := by
  apply UpperHalfPlane.ext
  rw [coe_fricke_smul, coe_widthDilation_smul, coe_fricke_smul]
  push_cast
  congr 1
  ring

lemma inverse_fricke_fricke_smul {N p : ℕ} (hN : 0 < N) (hp : 0 < p) (z : UpperHalfPlane) :
    (frickeData N).inverse.element hN •
      ((frickeData (N * p)).element (Nat.mul_pos hN hp) • z) = widthDilation hp • z := by
  rw [← fricke_dilation hN hp z, Data.element_inverse, inv_smul_smul]

def normalizerUnitary {a b L : ℕ} (w : Data a b) (ha : 0 < a) (hL : a * b = L) :
    Lp ℂ 2 (quotientArea L) ≃ₗᵢ[ℂ] Lp ℂ 2 (quotientArea L) := by
  subst L
  exact CuspTransport.unitary w ha

lemma surfaceL2Lift_normalizerUnitary_ae {a b L : ℕ} (w : Data a b) (ha : 0 < a)
    (hL : a * b = L) (u : Lp ℂ 2 (quotientArea L)) :
    surfaceL2Lift (normalizerUnitary w ha hL u) =ᵐ[volume]
      (fun z => surfaceL2Lift u (w.element ha • z)) := by
  subst L
  exact CuspTransport.surfaceL2Lift_unitary_ae w ha u

def frickeUnitary {N : ℕ} (hN : 0 < N) :
    Lp ℂ 2 (quotientArea N) ≃ₗᵢ[ℂ] Lp ℂ 2 (quotientArea N) :=
  normalizerUnitary (frickeData N) hN (Nat.mul_one N)

def inverseFrickeUnitary {N : ℕ} (hN : 0 < N) :
    Lp ℂ 2 (quotientArea N) ≃ₗᵢ[ℂ] Lp ℂ 2 (quotientArea N) :=
  normalizerUnitary (frickeData N).inverse hN (Nat.mul_one N)

lemma surfaceL2Lift_frickeUnitary_ae {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceL2Lift (frickeUnitary hN u) =ᵐ[volume]
      (fun z => surfaceL2Lift u ((frickeData N).element hN • z)) := by
  exact surfaceL2Lift_normalizerUnitary_ae (frickeData N) hN (Nat.mul_one N) u

lemma surfaceL2Lift_inverseFrickeUnitary_ae {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceL2Lift (inverseFrickeUnitary hN u) =ᵐ[volume]
      (fun z => surfaceL2Lift u ((frickeData N).inverse.element hN • z)) := by
  exact surfaceL2Lift_normalizerUnitary_ae (frickeData N).inverse hN (Nat.mul_one N) u

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/LevelPullback.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare
open scoped ENNReal

noncomputable section


theorem invariant_lintegral_level_le_card {N M : ℕ} (hM : 0 < M)
    (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z) :
    (∫⁻ z in congruenceDomain M, F z) ≤
      (Nat.card (CongruenceCoset M) : ℝ≥0∞) * ∫⁻ z in congruenceDomain N, F z := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI := Fintype.ofFinite (CongruenceCoset M)
  rw [← lintegral_congruenceTrace F hF, ← lintegral_congruenceTrace F hF]
  rw [← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_mono
  intro z
  unfold congruenceTrace
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _q : CongruenceCoset M, congruenceTrace N F z :=
      Finset.sum_le_sum (fun q _ => invariant_value_le_congruenceTrace F hinv q.out z)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      rfl

lemma surfaceL2Lift_level_integrable_and_mass_le {N M : ℕ} (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) :
    IntegrableOn (fun z => ‖surfaceL2Lift u z‖ ^ 2) (congruenceDomain M) ∧
      (∫ z in congruenceDomain M, ‖surfaceL2Lift u z‖ ^ 2) ≤
        (Nat.card (CongruenceCoset M) : ℝ) * ‖u‖ ^ 2 := by
  have hb := invariant_lintegral_level_le_card hM (fun z => ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2))
    ((surfaceL2Lift_measurable u).norm.pow_const 2).ennreal_ofReal
    (fun h z => congrArg (fun c : ℂ => ENNReal.ofReal (‖c‖ ^ 2)) (surfaceL2Lift_invariant u h z))
  have hNint := (memLp_two_iff_integrable_sq_norm
    (surfaceL2Lift_memLp_fundamentalDomain u).aestronglyMeasurable).mp
      (surfaceL2Lift_memLp_fundamentalDomain u)
  rw [← ofReal_integral_eq_lintegral_ofReal hNint
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)), surfaceL2Lift_square_mass] at hb
  have hI : IntegrableOn (fun z => ‖surfaceL2Lift u z‖ ^ 2) (congruenceDomain M) := by
    refine ⟨((surfaceL2Lift_measurable u).norm.pow_const 2).aestronglyMeasurable, ?_⟩
    change (∫⁻ z in congruenceDomain M, ‖‖surfaceL2Lift u z‖ ^ 2‖ₑ) < ⊤
    simpa only [Real.enorm_eq_ofReal (sq_nonneg _)] using hb.trans_lt
      (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_ne_top.lt_top)
  refine ⟨hI, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).mp hb

def levelRep {N M : ℕ} (hNM : N ∣ M) (u : Lp ℂ 2 (quotientArea N)) : CongruenceSurface M → ℂ :=
  fun q => surfaceL2MeasurableRep u (levelCover hNM q)

lemma levelRep_measurable {N M : ℕ} (hNM : N ∣ M) (u : Lp ℂ 2 (quotientArea N)) :
    Measurable (levelRep hNM u) :=
  (surfaceL2MeasurableRep_measurable u).comp (levelCover_measurable hNM)

lemma levelRep_memLp {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) : MemLp (levelRep hNM u) 2 (quotientArea M) := by
  change MemLp (levelRep hNM u) 2 ((volume.restrict (congruenceDomain M)).map (surfaceProjection M))
  apply (memLp_map_measure_iff (levelRep_measurable hNM u).aestronglyMeasurable
    measurable_quotient_mk''.aemeasurable).mpr
  change MemLp (surfaceL2Lift u) 2 (volume.restrict (congruenceDomain M))
  exact (memLp_two_iff_integrable_sq_norm (surfaceL2Lift_measurable u).aestronglyMeasurable).mpr
    (surfaceL2Lift_level_integrable_and_mass_le hM u).1

def levelLpValue {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) : Lp ℂ 2 (quotientArea M) :=
  (levelRep_memLp hNM hM u).toLp (levelRep hNM u)

lemma levelRep_add_ae {N M : ℕ} (hNM : N ∣ M) (u v : Lp ℂ 2 (quotientArea N)) :
    levelRep hNM (u + v) =ᵐ[quotientArea M] levelRep hNM u + levelRep hNM v := by
  change ∀ᵐ q ∂quotientArea M, levelRep hNM (u + v) q = (levelRep hNM u + levelRep hNM v) q
  apply (ae_map_iff (show Measurable (surfaceProjection M) from measurable_quotient_mk'').aemeasurable
    (measurableSet_eq_fun (levelRep_measurable hNM (u + v))
      ((levelRep_measurable hNM u).add (levelRep_measurable hNM v)))).mpr
  exact ae_restrict_of_ae (surfaceL2Lift_add_ae u v)

lemma levelRep_smul_ae {N M : ℕ} (hNM : N ∣ M) (c : ℂ) (u : Lp ℂ 2 (quotientArea N)) :
    levelRep hNM (c • u) =ᵐ[quotientArea M] c • levelRep hNM u := by
  change ∀ᵐ q ∂quotientArea M, levelRep hNM (c • u) q = (c • levelRep hNM u) q
  apply (ae_map_iff (show Measurable (surfaceProjection M) from measurable_quotient_mk'').aemeasurable
    (measurableSet_eq_fun (levelRep_measurable hNM (c • u))
      ((levelRep_measurable hNM u).const_smul c))).mpr
  exact ae_restrict_of_ae (surfaceL2Lift_smul_ae c u)

lemma levelLpValue_add {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u v : Lp ℂ 2 (quotientArea N)) : levelLpValue hNM hM (u + v) =
      levelLpValue hNM hM u + levelLpValue hNM hM v := by
  apply Lp.ext
  filter_upwards [(levelRep_memLp hNM hM (u + v)).coeFn_toLp, (levelRep_memLp hNM hM u).coeFn_toLp,
    (levelRep_memLp hNM hM v).coeFn_toLp, Lp.coeFn_add (levelLpValue hNM hM u) (levelLpValue hNM hM v),
    levelRep_add_ae hNM u v] with q hsum hu hv hadd he
  change levelLpValue hNM hM (u + v) q = _ at hsum
  change levelLpValue hNM hM u q = _ at hu
  change levelLpValue hNM hM v q = _ at hv
  rw [hsum, hadd, Pi.add_apply, hu, hv]
  exact he

lemma levelLpValue_smul {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (c : ℂ) (u : Lp ℂ 2 (quotientArea N)) : levelLpValue hNM hM (c • u) = c • levelLpValue hNM hM u := by
  apply Lp.ext
  filter_upwards [(levelRep_memLp hNM hM (c • u)).coeFn_toLp, (levelRep_memLp hNM hM u).coeFn_toLp,
    Lp.coeFn_smul c (levelLpValue hNM hM u), levelRep_smul_ae hNM c u] with q hcu hu hsmul he
  change levelLpValue hNM hM (c • u) q = _ at hcu
  change levelLpValue hNM hM u q = _ at hu
  rw [hcu, hsmul, Pi.smul_apply, hu]
  exact he

lemma levelLpValue_norm_sq_le {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖levelLpValue hNM hM u‖ ^ 2 ≤ (Nat.card (CongruenceCoset M) : ℝ) * ‖u‖ ^ 2 := by
  have he : ‖levelLpValue hNM hM u‖ ^ 2 = ∫ z in congruenceDomain M, ‖surfaceL2Lift u z‖ ^ 2 := by
    rw [PoincareBound.l2_norm_sq_eq_integral]
    have hrep : (∫ q : CongruenceSurface M, ‖levelLpValue hNM hM u q‖ ^ 2 ∂quotientArea M) =
        ∫ q : CongruenceSurface M, ‖levelRep hNM u q‖ ^ 2 ∂quotientArea M := by
      apply integral_congr_ae
      filter_upwards [(levelRep_memLp hNM hM u).coeFn_toLp] with q hq
      change levelLpValue hNM hM u q = _ at hq
      rw [hq]
    rw [hrep, quotientArea, integral_map
      (show Measurable (surfaceProjection M) from measurable_quotient_mk'').aemeasurable
      ((levelRep_measurable hNM u).norm.pow_const 2).aestronglyMeasurable]
    rfl
  rw [he]
  exact (surfaceL2Lift_level_integrable_and_mass_le hM u).2

def levelPullback {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea M) := by
  let C := (Nat.card (CongruenceCoset M) : ℝ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  exact LinearMap.mkContinuous
    { toFun := levelLpValue hNM hM
      map_add' := levelLpValue_add hNM hM
      map_smul' := levelLpValue_smul hNM hM }
    (Real.sqrt C) (fun u => by
      change ‖levelLpValue hNM hM u‖ ≤ Real.sqrt C * ‖u‖
      have hs := levelLpValue_norm_sq_le hNM hM u
      have hsq := Real.sq_sqrt hC
      have hp : (Real.sqrt C * ‖u‖) ^ 2 = C * ‖u‖ ^ 2 := by rw [mul_pow, hsq]
      nlinarith [norm_nonneg (levelLpValue hNM hM u), mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg u)])

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/DilationPullback.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare

noncomputable section


lemma levelPullback_coe_ae {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) :
    levelPullback hNM hM u =ᵐ[quotientArea M] levelRep hNM u :=
  (levelRep_memLp hNM hM u).coeFn_toLp

lemma surfaceL2Lift_levelPullback_ae {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceL2Lift (levelPullback hNM hM u) =ᵐ[volume] surfaceL2Lift u := by
  have hq : surfaceL2MeasurableRep (levelPullback hNM hM u) =ᵐ[quotientArea M] levelRep hNM u := by
    filter_upwards [surfaceL2MeasurableRep_ae (levelPullback hNM hM u),
      levelPullback_coe_ae hNM hM u] with q hq hval
    exact hq.symm.trans hval
  filter_upwards [(surfaceProjection_quasiMeasurePreserving M).ae hq] with z hz
  exact hz

def dilationPullback {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea (N * p)) :=
  (frickeUnitary (Nat.mul_pos hN hp)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).comp
      (inverseFrickeUnitary hN).toContinuousLinearEquiv.toContinuousLinearMap)

theorem surfaceL2Lift_dilationPullback_ae {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceL2Lift (dilationPullback hN hp u) =ᵐ[volume]
      (fun z => surfaceL2Lift u (widthDilation hp • z)) := by
  let V := inverseFrickeUnitary hN u
  let L := levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) V
  have h1 := surfaceL2Lift_frickeUnitary_ae (Nat.mul_pos hN hp) L
  have h2 := ((frickeData (N * p)).measurePreserving (Nat.mul_pos hN hp)).quasiMeasurePreserving.ae
    (surfaceL2Lift_levelPullback_ae (dvd_mul_right N p) (Nat.mul_pos hN hp) V)
  have h3 := ((frickeData (N * p)).measurePreserving (Nat.mul_pos hN hp)).quasiMeasurePreserving.ae
    (surfaceL2Lift_inverseFrickeUnitary_ae hN u)
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  change surfaceL2Lift (dilationPullback hN hp u) z = _ at hz1
  rw [hz1, hz2, hz3, inverse_fricke_fricke_smul hN hp z]

def dilationRep {N p : ℕ} (hp : 0 < p) (u : Lp ℂ 2 (quotientArea N)) : CongruenceSurface (N * p) → ℂ :=
  fun q => surfaceL2MeasurableRep u (dilationCover hp q)

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/Correspondence.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare
open scoped ComplexConjugate

noncomputable section


def heckeCorrespondence {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  (Real.sqrt (p : ℝ) : ℂ)⁻¹ •
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint.comp (dilationPullback hN hp)

end

end Erdos287.SpectralGap.Hecke
end
end

