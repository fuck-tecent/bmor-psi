import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.SymmetricAFE
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HeathBrown1979

open Complex Real MeasureTheory Set Filter
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Gamma
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

noncomputable section

/-! ### Section 1: Exact Gaussian CDF identity for `V0` -/

/-- Normalized Gaussian CDF `(2√π)⁻¹ ∫_{-∞}^L exp(-s²/4) ds`. -/
def gCDF (L : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt Real.pi)) * ∫ s in Set.Iic L, Real.exp (-s ^ 2 / 4)

private lemma integrable_exp_neg_sq_div_four :
    Integrable (fun s : ℝ => Real.exp (-s ^ 2 / 4)) volume := by
  have heq : (fun s : ℝ => Real.exp (-s ^ 2 / 4)) = fun s => Real.exp (-(1 / 4 : ℝ) * s ^ 2) := by
    ext s; congr 1; ring
  rw [heq]
  exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)

private lemma integral_exp_neg_sq_div_four :
    ∫ s : ℝ, Real.exp (-s ^ 2 / 4) = 2 * Real.sqrt Real.pi := by
  have heq : (fun s : ℝ => Real.exp (-s ^ 2 / 4)) = fun s => Real.exp (-(1 / 4 : ℝ) * s ^ 2) := by
    ext s; congr 1; ring
  rw [heq, integral_gaussian (1 / 4 : ℝ), show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

lemma gCDF_bounds (L : ℝ) : 0 ≤ gCDF L ∧ gCDF L ≤ 1 := by
  unfold gCDF
  have hpos : 0 < 2 * Real.sqrt Real.pi := by positivity
  constructor
  · exact mul_nonneg (by positivity)
      (MeasureTheory.setIntegral_nonneg measurableSet_Iic fun _ _ => (Real.exp_pos _).le)
  · have hle : (∫ s in Set.Iic L, Real.exp (-s ^ 2 / 4)) ≤ ∫ s : ℝ, Real.exp (-s ^ 2 / 4) :=
      MeasureTheory.setIntegral_le_integral integrable_exp_neg_sq_div_four
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    rw [integral_exp_neg_sq_div_four] at hle
    calc (1 / (2 * Real.sqrt Real.pi)) * (∫ s in Set.Iic L, Real.exp (-s ^ 2 / 4))
        ≤ (1 / (2 * Real.sqrt Real.pi)) * (2 * Real.sqrt Real.pi) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := one_div_mul_cancel hpos.ne'

lemma hasDerivAt_gCDF (L : ℝ) :
    HasDerivAt gCDF ((1 / (2 * Real.sqrt Real.pi)) * Real.exp (-L ^ 2 / 4)) L := by
  have hsplit : ∀ x : ℝ,
      (∫ s in Set.Iic x, Real.exp (-s ^ 2 / 4)) =
        (∫ s in Set.Iic (0 : ℝ), Real.exp (-s ^ 2 / 4)) + ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2 / 4) := by
    intro x
    have hi := integrable_exp_neg_sq_div_four
    rcases le_total 0 x with hx | hx
    · rw [intervalIntegral.integral_of_le hx]
      have hunion : Set.Iic x = Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) x := by
        ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]; constructor
        · intro h; by_cases h0 : s ≤ 0
          · exact Or.inl h0
          · exact Or.inr ⟨lt_of_not_ge h0, h⟩
        · rintro (h | h); exact h.trans hx; exact h.2
      have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc (0 : ℝ) x) :=
        Set.disjoint_left.mpr fun s hs1 hs2 => not_lt_of_ge hs1 hs2.1
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hi.integrableOn hi.integrableOn]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]
      have hunion : Set.Iic (0 : ℝ) = Set.Iic x ∪ Set.Ioc x 0 := by
        ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]; constructor
        · intro h; by_cases h0 : s ≤ x
          · exact Or.inl h0
          · exact Or.inr ⟨lt_of_not_ge h0, h⟩
        · rintro (h | h); exact h.trans hx; exact h.2
      have hdisj : Disjoint (Set.Iic x) (Set.Ioc x 0) :=
        Set.disjoint_left.mpr fun s hs1 hs2 => not_lt_of_ge hs1 hs2.1
      have hU := MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hi.integrableOn hi.integrableOn
      rw [← hunion] at hU
      linarith
  have heq : gCDF = fun x =>
      (1 / (2 * Real.sqrt Real.pi)) *
        ((∫ s in Set.Iic (0 : ℝ), Real.exp (-s ^ 2 / 4)) + ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2 / 4)) := by
    ext x; unfold gCDF; rw [hsplit x]
  rw [heq]
  have hcont : Continuous (fun s : ℝ => Real.exp (-s ^ 2 / 4)) := by fun_prop
  have hd : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2 / 4)) (Real.exp (-L ^ 2 / 4)) L :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 L)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  exact (hd.const_add _).const_mul _

lemma gCDF_le_exp_of_nonpos {L : ℝ} (hL : L ≤ 0) :
    gCDF L ≤ Real.sqrt 2 * Real.exp (-L ^ 2 / 8) := by
  unfold gCDF
  have hdom : Integrable (fun s : ℝ => Real.exp (-L ^ 2 / 8) * Real.exp (-s ^ 2 / 8)) volume := by
    have heq : (fun s : ℝ => Real.exp (-L ^ 2 / 8) * Real.exp (-s ^ 2 / 8)) =
        fun s => Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 8 : ℝ) * s ^ 2) := by
      ext s; congr 2; ring
    rw [heq]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul (Real.exp (-L ^ 2 / 8))
  have hpt : ∀ s ∈ Set.Iic L, Real.exp (-s ^ 2 / 4) ≤ Real.exp (-L ^ 2 / 8) * Real.exp (-s ^ 2 / 8) := by
    intro s hs
    rw [← Real.exp_add, Real.exp_le_exp]
    have hs2 : L ^ 2 ≤ s ^ 2 := by nlinarith [show s ≤ L from hs, hL]
    linarith
  have hle1 : (∫ s in Set.Iic L, Real.exp (-s ^ 2 / 4)) ≤
      ∫ s in Set.Iic L, Real.exp (-L ^ 2 / 8) * Real.exp (-s ^ 2 / 8) :=
    MeasureTheory.setIntegral_mono_on integrable_exp_neg_sq_div_four.integrableOn
      hdom.integrableOn measurableSet_Iic hpt
  have hle2 : (∫ s in Set.Iic L, Real.exp (-L ^ 2 / 8) * Real.exp (-s ^ 2 / 8)) ≤
      Real.exp (-L ^ 2 / 8) * (2 * Real.sqrt 2 * Real.sqrt Real.pi) := by
    have hfull := MeasureTheory.setIntegral_le_integral (s := Set.Iic L) hdom
      (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have heval : ∫ s : ℝ, Real.exp (-L ^ 2 / 8) * Real.exp (-s ^ 2 / 8) =
        Real.exp (-L ^ 2 / 8) * (2 * Real.sqrt 2 * Real.sqrt Real.pi) := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      have heq : (fun s : ℝ => Real.exp (-s ^ 2 / 8)) = fun s => Real.exp (-(1 / 8 : ℝ) * s ^ 2) := by
        ext s; congr 1; ring
      rw [heq, integral_gaussian (1 / 8 : ℝ), show Real.pi / (1 / 8 : ℝ) = (4 * 2) * Real.pi by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 * 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact hfull.trans_eq heval
  have hpos : 0 < 2 * Real.sqrt Real.pi := by positivity
  calc (1 / (2 * Real.sqrt Real.pi)) * (∫ s in Set.Iic L, Real.exp (-s ^ 2 / 4))
      ≤ (1 / (2 * Real.sqrt Real.pi)) * (Real.exp (-L ^ 2 / 8) * (2 * Real.sqrt 2 * Real.sqrt Real.pi)) :=
        mul_le_mul_of_nonneg_left (hle1.trans hle2) (by positivity)
    _ = Real.sqrt 2 * Real.exp (-L ^ 2 / 8) := by field_simp [hpos.ne']

lemma gCDF_add_neg (L : ℝ) : gCDF L + gCDF (-L) = 1 := by
  have hneg : ∫ s in Set.Iic (-L), Real.exp (-s ^ 2 / 4) = ∫ s in Set.Ici L, Real.exp (-s ^ 2 / 4) := by
    have hcomp := MeasureTheory.integral_neg_eq_self
      (fun s : ℝ => Set.indicator (Set.Iic (-L)) (fun u => Real.exp (-u ^ 2 / 4)) s) volume
    simp only [MeasureTheory.integral_indicator measurableSet_Iic] at hcomp
    rw [← hcomp]
    have hind : (fun x : ℝ => Set.indicator (Set.Iic (-L)) (fun u => Real.exp (-u ^ 2 / 4)) (-x)) =
        Set.indicator (Set.Ici L) (fun u => Real.exp (-u ^ 2 / 4)) := by
      ext x
      by_cases hx : L ≤ x
      · have hx' : -x ∈ Set.Iic (-L) := by simp [hx]
        have hx'' : x ∈ Set.Ici L := hx
        simp [Set.indicator_of_mem hx', Set.indicator_of_mem hx'']
      · have hx' : -x ∉ Set.Iic (-L) := by simp [hx]
        have hx'' : x ∉ Set.Ici L := hx
        simp [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx'']
    rw [hind, MeasureTheory.integral_indicator measurableSet_Ici]
  have hcompl : (∫ s in Set.Iic L, Real.exp (-s ^ 2 / 4)) + (∫ s in Set.Ici L, Real.exp (-s ^ 2 / 4)) =
      2 * Real.sqrt Real.pi := by
    have hIoi : (∫ s in Set.Ici L, Real.exp (-s ^ 2 / 4)) = ∫ s in Set.Ioi L, Real.exp (-s ^ 2 / 4) :=
      MeasureTheory.integral_Ici_eq_integral_Ioi
    rw [hIoi, ← Set.compl_Iic,
      MeasureTheory.integral_add_compl measurableSet_Iic integrable_exp_neg_sq_div_four,
      integral_exp_neg_sq_div_four]
  unfold gCDF
  have hpos : 0 < 2 * Real.sqrt Real.pi := by positivity
  rw [hneg, ← mul_add, hcompl, one_div_mul_cancel hpos.ne']

lemma one_sub_gCDF_le_exp_of_nonneg {L : ℝ} (hL : 0 ≤ L) :
    1 - gCDF L ≤ Real.sqrt 2 * Real.exp (-L ^ 2 / 8) := by
  have h1 : 1 - gCDF L = gCDF (-L) := by linarith [gCDF_add_neg L]
  rw [h1]
  simpa [neg_sq] using gCDF_le_exp_of_nonpos (neg_nonpos.mpr hL)

lemma norm_V0_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t x : ℝ}, 0 < t → 0 < x →
      ‖V0 c t x‖ ≤ C * (t ^ 2 / x) ^ c := by
  let I0 : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2)
  have hI0_int : Integrable (fun v : ℝ => Real.exp (-v ^ 2)) volume := by
    have heq : (fun v : ℝ => Real.exp (-v ^ 2)) = fun v => Real.exp (-(1 : ℝ) * v ^ 2) := by
      ext v; congr 1; ring
    rw [heq]
    exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hI0 : 0 < I0 := by
    have heq : (fun v : ℝ => Real.exp (-v ^ 2)) = fun v => Real.exp (-(1 : ℝ) * v ^ 2) := by
      ext v; ring_nf
    dsimp [I0]; rw [heq, integral_gaussian 1]; positivity
  refine ⟨Real.exp (c ^ 2) * I0 / (2 * Real.pi * c * (2 * Real.pi) ^ (2 * c)), by positivity, ?_⟩
  intro t x ht hx
  unfold V0
  rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hpt : ∀ v : ℝ,
      ‖(((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((c : ℂ) + (v : ℂ) * Complex.I))) *
          Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
          ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) /
          ((c : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        ((Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) * (t ^ 2 / x) ^ c) * Real.exp (-v ^ 2) := by
    intro v
    rw [norm_div, norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < t / (2 * Real.pi)),
      Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp]
    have hre1 : (2 * ((c : ℂ) + (v : ℂ) * Complex.I)).re = 2 * c := by simp
    have hre2 : (-((c : ℂ) + (v : ℂ) * Complex.I)).re = -c := by simp
    have hre3 : (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2).re = c ^ 2 - v ^ 2 := by simp [pow_two]
    have hw : c ≤ ‖(c : ℂ) + (v : ℂ) * Complex.I‖ := by
      simpa [abs_of_pos hc] using Complex.abs_re_le_norm ((c : ℂ) + (v : ℂ) * Complex.I)
    rw [hre1, hre2, hre3, sub_eq_add_neg, Real.exp_add]
    have hpow : (t / (2 * Real.pi)) ^ (2 * c) * x ^ (-c) = (t ^ 2 / x) ^ c / (2 * Real.pi) ^ (2 * c) := by
      rw [Real.div_rpow ht.le (by positivity : 0 ≤ 2 * Real.pi),
        Real.div_rpow (sq_nonneg t) hx.le, ← Real.rpow_natCast t 2, Nat.cast_ofNat,
        ← Real.rpow_mul ht.le, Real.rpow_neg hx.le, div_eq_mul_inv, div_eq_mul_inv]
      ring
    calc (t / (2 * Real.pi)) ^ (2 * c) * (Real.exp (c ^ 2) * Real.exp (-v ^ 2)) * x ^ (-c) /
          ‖(c : ℂ) + (v : ℂ) * Complex.I‖
        ≤ (t / (2 * Real.pi)) ^ (2 * c) * (Real.exp (c ^ 2) * Real.exp (-v ^ 2)) * x ^ (-c) / c :=
          div_le_div_of_nonneg_left (by positivity) hc hw
      _ = ((t / (2 * Real.pi)) ^ (2 * c) * x ^ (-c)) * Real.exp (c ^ 2) / c * Real.exp (-v ^ 2) := by ring
      _ = ((Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) * (t ^ 2 / x) ^ c) * Real.exp (-v ^ 2) := by
          rw [hpow]; ring
  have hint_le : ‖∫ v : ℝ, (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((c : ℂ) + (v : ℂ) * Complex.I))) *
        Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
        ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) /
        ((c : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      ((Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) * (t ^ 2 / x) ^ c) * I0 := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    calc ∫ v : ℝ, ‖_‖
        ≤ ∫ v : ℝ, ((Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) * (t ^ 2 / x) ^ c) * Real.exp (-v ^ 2) :=
          MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hI0_int.const_mul _) (Eventually.of_forall hpt)
      _ = ((Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) * (t ^ 2 / x) ^ c) * I0 :=
          MeasureTheory.integral_const_mul _ _
  calc (1 / (2 * Real.pi)) * ‖∫ v : ℝ, _‖
      ≤ (1 / (2 * Real.pi)) * (((Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) * (t ^ 2 / x) ^ c) * I0) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = Real.exp (c ^ 2) * I0 / (2 * Real.pi * c * (2 * Real.pi) ^ (2 * c)) * (t ^ 2 / x) ^ c := by ring

lemma V0_eq_of_pos {c₁ c₂ : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) {t x : ℝ}
    (ht : 0 < t) (hx : 0 < x) : V0 c₁ t x = V0 c₂ t x := by
  have hle_case : ∀ {a b : ℝ}, 0 < a → a ≤ b → V0 a t x = V0 b t x := by
    intro a b ha hab
    let F : ℂ → ℂ := fun w =>
      (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w)) * Complex.exp (w ^ 2) * ((x : ℂ) ^ (-w)) / w
    have hFdiff : DifferentiableOn ℂ F {w : ℂ | w.re ∈ Icc a b} := by
      intro w hw
      have hw0 : w ≠ 0 := by
        intro h; have h1 : a ≤ w.re := hw.1; rw [h, zero_re] at h1; linarith
      have htC : ((t / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      have hd1 : DifferentiableAt ℂ (fun u => ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * u)) w := by
        have hEq : (fun u : ℂ => ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * u)) =
            fun u => Complex.exp (Complex.log ((t / (2 * Real.pi) : ℝ) : ℂ) * (2 * u)) := by
          ext u; rw [Complex.cpow_def_of_ne_zero htC]
        rw [hEq]
        exact Complex.differentiableAt_exp.comp w
          ((differentiableAt_const _).mul ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id))
      have hd2 : DifferentiableAt ℂ (fun u => Complex.exp (u ^ 2)) w :=
        Complex.differentiableAt_exp.comp w (differentiableAt_id.fun_pow 2)
      have hd3 : DifferentiableAt ℂ (fun u => (x : ℂ) ^ (-u)) w := by
        have hEq : (fun u : ℂ => (x : ℂ) ^ (-u)) = fun u => Complex.exp (Complex.log (x : ℂ) * (-u)) := by
          ext u; rw [Complex.cpow_def_of_ne_zero hxC]
        rw [hEq]
        exact Complex.differentiableAt_exp.comp w
          ((differentiableAt_const _).mul differentiableAt_id.neg)
      exact (((hd1.mul hd2).mul hd3).div differentiableAt_id hw0).differentiableWithinAt
    let M : ℝ := max ((t / (2 * Real.pi)) ^ (2 * a)) ((t / (2 * Real.pi)) ^ (2 * b)) *
      max (x ^ (-a)) (x ^ (-b)) * Real.exp (b ^ 2)
    let D : ℝ := M / a
    have hD : 0 ≤ D := by dsimp [D, M]; positivity
    have hint : (∫ v : ℝ, F ((a : ℂ) + (v : ℂ) * Complex.I)) =
        ∫ v : ℝ, F ((b : ℂ) + (v : ℂ) * Complex.I) :=
      integral_verticalLine_eq_of_strip (F := F) hab hFdiff hD (fun u hu v => by
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
        have hw : a ≤ ‖(u : ℂ) + (v : ℂ) * Complex.I‖ := by
          have := Complex.abs_re_le_norm ((u : ℂ) + (v : ℂ) * Complex.I)
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, abs_of_pos hu_pos] at this
          exact hu.1.trans this
        have htpow : (t / (2 * Real.pi)) ^ (2 * u) ≤
            max ((t / (2 * Real.pi)) ^ (2 * a)) ((t / (2 * Real.pi)) ^ (2 * b)) := by
          rcases le_total 1 (t / (2 * Real.pi)) with h1 | h1
          · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hu.2])).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_exponent_ge (by positivity) h1 (by linarith [hu.1])).trans (le_max_left _ _)
        have hxpow : x ^ (-u) ≤ max (x ^ (-a)) (x ^ (-b)) := by
          rcases le_total 1 x with h1 | h1
          · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hu.1])).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow_of_exponent_ge hx h1 (by linarith [hu.2])).trans (le_max_right _ _)
        have hexp_u : Real.exp (u ^ 2 - v ^ 2) ≤ Real.exp (b ^ 2) / (1 + v ^ 2) := by
          rw [sub_eq_add_neg, Real.exp_add, div_eq_mul_inv]
          have h1 : Real.exp (u ^ 2) ≤ Real.exp (b ^ 2) := Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2, ha])
          have h2 : Real.exp (-v ^ 2) ≤ (1 + v ^ 2)⁻¹ := by
            rw [Real.exp_neg]
            exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (v ^ 2)])
          exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
        dsimp only [F]
        rw [norm_div, norm_mul, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < t / (2 * Real.pi)),
          Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp]
        have hre1 : (2 * ((u : ℂ) + (v : ℂ) * Complex.I)).re = 2 * u := by simp
        have hre2 : (-((u : ℂ) + (v : ℂ) * Complex.I)).re = -u := by simp
        have hre3 : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 2).re = u ^ 2 - v ^ 2 := by simp [pow_two]
        rw [hre1, hre2, hre3]
        calc (t / (2 * Real.pi)) ^ (2 * u) * Real.exp (u ^ 2 - v ^ 2) * x ^ (-u) /
              ‖(u : ℂ) + (v : ℂ) * Complex.I‖
            ≤ (t / (2 * Real.pi)) ^ (2 * u) * Real.exp (u ^ 2 - v ^ 2) * x ^ (-u) / a :=
              div_le_div_of_nonneg_left (by positivity) ha hw
          _ ≤ (max ((t / (2 * Real.pi)) ^ (2 * a)) ((t / (2 * Real.pi)) ^ (2 * b)) *
                (Real.exp (b ^ 2) / (1 + v ^ 2)) * max (x ^ (-a)) (x ^ (-b))) / a := by
              gcongr
          _ = D / (1 + v ^ 2) := by dsimp [D, M]; ring)
    unfold V0
    exact congrArg ((1 / ((2 * Real.pi : ℝ) : ℂ)) * ·) hint
  rcases le_total c₁ c₂ with h | h
  · exact hle_case h₁ h
  · exact (hle_case h₂ h).symm

/-- Exact closed form `V0 1 t x = gCDF (log (t² / (4 π² x)))` for all `t > 0, x > 0`. -/
theorem V0_eq_gCDF {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    V0 1 t x = (gCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * x))) : ℂ) := by
  let f : ℝ → ℂ := fun L =>
    (1 / ((2 * Real.pi : ℝ) : ℂ)) *
      ∫ v : ℝ,
        Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) * (L : ℂ) + ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
          ((1 : ℂ) + (v : ℂ) * Complex.I)
  have hV0_eq : V0 1 t x = f (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * x))) := by
    unfold V0 f
    congr 1
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun v => ?_)
    let w : ℂ := (1 : ℂ) + (v : ℂ) * Complex.I
    have h1 : (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w)) * ((x : ℂ) ^ (-w)) =
        Complex.exp (w * ((Real.log (t ^ 2 / (4 * Real.pi ^ 2 * x)) : ℝ) : ℂ)) := by
      have htC : ((t / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      rw [Complex.cpow_def_of_ne_zero htC, Complex.cpow_def_of_ne_zero hxC, ← Complex.exp_add,
        ← Complex.ofReal_log (by positivity : 0 ≤ t / (2 * Real.pi)), ← Complex.ofReal_log hx.le]
      congr 1
      have hlog : Real.log (t ^ 2 / (4 * Real.pi ^ 2 * x)) = 2 * Real.log (t / (2 * Real.pi)) - Real.log x := by
        have hrew : t ^ 2 / (4 * Real.pi ^ 2 * x) = (t / (2 * Real.pi)) ^ 2 / x := by field_simp; ring
        rw [hrew, Real.log_div (by positivity) hx.ne', Real.log_pow]
        push_cast; ring
      rw [hlog]; push_cast; ring
    change ((((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w)) * Complex.exp (w ^ 2) * ((x : ℂ) ^ (-w))) / w =
      Complex.exp (w * ((Real.log (t ^ 2 / (4 * Real.pi ^ 2 * x)) : ℝ) : ℂ) + w ^ 2) / w
    rw [mul_right_comm, h1, ← Complex.exp_add]
  have hf_deriv : ∀ L : ℝ, HasDerivAt f (((1 / (2 * Real.sqrt Real.pi)) * Real.exp (-L ^ 2 / 4) : ℝ) : ℂ) L := by
    intro L
    let K : ℝ → ℝ → ℂ := fun y v =>
      Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) + ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
        ((1 : ℂ) + (v : ℂ) * Complex.I)
    let K' : ℝ → ℝ → ℂ := fun y v =>
      Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) + ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2)
    have hw_ne : ∀ v : ℝ, (1 : ℂ) + (v : ℂ) * Complex.I ≠ 0 := fun v h => by
      have := congrArg Complex.re h; simp at this
    have hK_meas : ∀ᶠ y in 𝓝 L, AEStronglyMeasurable (K y) volume := Eventually.of_forall fun y => by
      have hc : Continuous (K y) := by
        dsimp [K]
        refine (Complex.continuous_exp.comp ?_).div
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) hw_ne
        exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const).add
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2)
      exact hc.aestronglyMeasurable
    have hK'_meas : AEStronglyMeasurable (K' L) volume := by
      have hc : Continuous (K' L) := by
        dsimp [K']
        refine Complex.continuous_exp.comp ?_
        exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const).add
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2)
      exact hc.aestronglyMeasurable
    have hbound_int : Integrable (fun v : ℝ => Real.exp (|L| + 2) * Real.exp (-v ^ 2)) volume := by
      have heq : (fun v : ℝ => Real.exp (|L| + 2) * Real.exp (-v ^ 2)) =
          fun v => Real.exp (|L| + 2) * Real.exp (-(1 : ℝ) * v ^ 2) := by
        ext v; congr 2; ring
      rw [heq]
      exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul (Real.exp (|L| + 2))
    have hK_int : Integrable (K L) volume := by
      refine hbound_int.mono' (hK_meas.self_of_nhds) (Eventually.of_forall fun v => ?_)
      dsimp [K]
      rw [norm_div, Complex.norm_exp]
      have hre : (((1 : ℂ) + (v : ℂ) * Complex.I) * (L : ℂ) + ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2).re =
          L + 1 - v ^ 2 := by simp [pow_two]; ring
      have hw : (1 : ℝ) ≤ ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ := by
        simpa using Complex.abs_re_le_norm ((1 : ℂ) + (v : ℂ) * Complex.I)
      rw [hre]
      calc Real.exp (L + 1 - v ^ 2) / ‖(1 : ℂ) + (v : ℂ) * Complex.I‖
          ≤ Real.exp (L + 1 - v ^ 2) := div_le_self (Real.exp_pos _).le hw
        _ = Real.exp (L + 1) * Real.exp (-v ^ 2) := by rw [← Real.exp_add, sub_eq_add_neg]
        _ ≤ Real.exp (|L| + 2) * Real.exp (-v ^ 2) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [le_abs_self L])) (Real.exp_pos _).le
    have hK'_bd : ∀ᵐ v ∂volume, ∀ y ∈ Metric.ball L 1, ‖K' y v‖ ≤ Real.exp (|L| + 2) * Real.exp (-v ^ 2) := by
      filter_upwards with v y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      dsimp [K']
      rw [Complex.norm_exp]
      have hre : (((1 : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) + ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2).re =
          y + 1 - v ^ 2 := by simp [pow_two]; ring
      rw [hre, show y + 1 - v ^ 2 = (y + 1) + (-v ^ 2) by ring, Real.exp_add]
      have hy_le : y ≤ |L| + 1 := by linarith [(abs_lt.mp hy).2, le_abs_self L]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    have hK_diff : ∀ᵐ v ∂volume, ∀ y ∈ Metric.ball L 1, HasDerivAt (fun u => K u v) (K' y v) y := by
      filter_upwards with v y _
      let w : ℂ := (1 : ℂ) + (v : ℂ) * Complex.I
      have h1 : HasDerivAt (fun u : ℝ => w * (u : ℂ) + w ^ 2) w y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul w).add_const (w ^ 2)
      have h2 := h1.cexp.div_const w
      exact h2.congr_deriv (mul_div_cancel_right₀ _ (hw_ne v))
    obtain ⟨_, hd_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds L zero_lt_one) hK_meas hK_int hK'_meas hK'_bd hbound_int hK_diff
    have heval_int : ∫ v : ℝ, K' L v = (Real.sqrt Real.pi : ℂ) * Complex.exp (((-L ^ 2 / 4 : ℝ) : ℂ)) := by
      have hrew : (fun v : ℝ => K' L v) =
          fun v : ℝ => Complex.exp ((-1 : ℂ) * (v : ℂ) ^ 2 + (((L + 2 : ℝ) : ℂ) * Complex.I) * (v : ℂ) + ((L + 1 : ℝ) : ℂ)) := by
        ext v; dsimp [K']; congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
      rw [hrew, integral_cexp_quadratic (by simp : (-1 : ℂ).re < 0)]
      have hsq : ((Real.pi : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
        rw [neg_neg, div_one, Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_cpow Real.pi_pos.le]
      rw [hsq]
      congr 2
      push_cast; ring_nf; simp [Complex.I_sq]; ring
    have hd_all := hd_int.const_mul (1 / ((2 * Real.pi : ℝ) : ℂ))
    rw [heval_int] at hd_all
    refine hd_all.congr_deriv ?_
    have hsq_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hpi_eq : (Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    rw [← Complex.ofReal_exp]; push_cast; rw [hpi_eq]
    field_simp [hsq_ne]
  have hdiff_const : ∀ L : ℝ, f L - (gCDF L : ℂ) = f 0 - (gCDF 0 : ℂ) := by
    have hzero : ∀ L : ℝ, deriv (fun y : ℝ => f y - (gCDF y : ℂ)) L = 0 := by
      intro L
      have hd1 := hf_deriv L
      have hd2 := (hasDerivAt_gCDF L).ofReal_comp
      simpa using (hd1.fun_sub hd2).deriv
    intro L
    exact is_const_of_deriv_eq_zero (fun y => ((hf_deriv y).fun_sub (hasDerivAt_gCDF y).ofReal_comp).differentiableAt)
      hzero L 0
  have htend_f : Tendsto f atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_atBot]
    let I0 : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2)
    have hI0_int : Integrable (fun v : ℝ => Real.exp (-v ^ 2)) volume := by
      have heq : (fun v : ℝ => Real.exp (-v ^ 2)) = fun v => Real.exp (-(1 : ℝ) * v ^ 2) := by
        ext v; congr 1; ring
      rw [heq]
      exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    have hf_le : ∀ L : ℝ, ‖f L‖ ≤ (Real.exp 1 * I0 / (2 * Real.pi)) * Real.exp L := by
      intro L
      dsimp [f]
      rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have h1 : ‖∫ v : ℝ, Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) * (L : ℂ) +
            ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (v : ℂ) * Complex.I)‖ ≤
          Real.exp (L + 1) * I0 := by
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        calc ∫ v : ℝ, ‖_‖
            ≤ ∫ v : ℝ, Real.exp (L + 1) * Real.exp (-v ^ 2) := by
              refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (hI0_int.const_mul _) (Eventually.of_forall fun v => ?_)
              dsimp only
              rw [norm_div, Complex.norm_exp]
              have hre : (((1 : ℂ) + (v : ℂ) * Complex.I) * (L : ℂ) + ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2).re =
                  L + 1 - v ^ 2 := by simp [pow_two]; ring
              have hw : (1 : ℝ) ≤ ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ := by
                simpa using Complex.abs_re_le_norm ((1 : ℂ) + (v : ℂ) * Complex.I)
              rw [hre]
              calc Real.exp (L + 1 - v ^ 2) / ‖(1 : ℂ) + (v : ℂ) * Complex.I‖
                  ≤ Real.exp (L + 1 - v ^ 2) := div_le_self (Real.exp_pos _).le hw
                _ = Real.exp (L + 1) * Real.exp (-v ^ 2) := by rw [← Real.exp_add, sub_eq_add_neg]
          _ = Real.exp (L + 1) * I0 := MeasureTheory.integral_const_mul _ _
      calc (1 / (2 * Real.pi)) * ‖∫ v : ℝ, _‖
          ≤ (1 / (2 * Real.pi)) * (Real.exp (L + 1) * I0) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Real.exp 1 * I0 / (2 * Real.pi)) * Real.exp L := by rw [Real.exp_add]; ring
    let K : ℝ := Real.exp 1 * I0 / (2 * Real.pi) + 1
    have hK : 0 < K := by
      have : 0 ≤ I0 := MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
      dsimp [K]; positivity
    refine ⟨Real.log (ε / (2 * K)), fun L hL => ?_⟩
    rw [dist_zero_right]
    have hexp_le : Real.exp L ≤ ε / (2 * K) := by
      calc Real.exp L ≤ Real.exp (Real.log (ε / (2 * K))) := Real.exp_le_exp.mpr hL
        _ = ε / (2 * K) := Real.exp_log (by positivity)
    calc ‖f L‖ ≤ (Real.exp 1 * I0 / (2 * Real.pi)) * Real.exp L := hf_le L
      _ ≤ K * (ε / (2 * K)) := mul_le_mul (by dsimp [K]; linarith) hexp_le (Real.exp_pos _).le hK.le
      _ = ε / 2 := by field_simp [hK.ne']
      _ < ε := by linarith
  have htend_g : Tendsto (fun L => (gCDF L : ℂ)) atBot (𝓝 0) := by
    have hR : Tendsto gCDF atBot (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      rw [Filter.eventually_atBot]
      let M : ℝ := max 1 (Real.sqrt (8 * Real.log (2 * Real.sqrt 2 / ε + 1)))
      refine ⟨-M, fun L hL => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (gCDF_bounds L).1]
      have hL0 : L ≤ 0 := by have : 1 ≤ M := le_max_left _ _; linarith
      have hLsq : 8 * Real.log (2 * Real.sqrt 2 / ε + 1) ≤ L ^ 2 := by
        have hMge : Real.sqrt (8 * Real.log (2 * Real.sqrt 2 / ε + 1)) ≤ M := le_max_right _ _
        have harg : 0 ≤ 8 * Real.log (2 * Real.sqrt 2 / ε + 1) := by
          have hnn : 0 ≤ 2 * Real.sqrt 2 / ε := by positivity
          exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hnn]))
        have hM2 : 8 * Real.log (2 * Real.sqrt 2 / ε + 1) ≤ M ^ 2 := by
          rw [← Real.sq_sqrt harg]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hMge 2
        have hLM : M ^ 2 ≤ L ^ 2 := by nlinarith [show 1 ≤ M from le_max_left _ _, hL]
        linarith
      calc gCDF L ≤ Real.sqrt 2 * Real.exp (-L ^ 2 / 8) := gCDF_le_exp_of_nonpos hL0
        _ ≤ Real.sqrt 2 * Real.exp (-Real.log (2 * Real.sqrt 2 / ε + 1)) := by
            gcongr; linarith
        _ = Real.sqrt 2 / (2 * Real.sqrt 2 / ε + 1) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), ← div_eq_mul_inv]
        _ < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have : 0 < Real.sqrt 2 := by positivity
            have hmul : ε * (2 * Real.sqrt 2 / ε + 1) = 2 * Real.sqrt 2 + ε := by field_simp [hε.ne']
            linarith
    have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hR
    simpa only [Function.comp_def, Complex.ofReal_zero] using hcomp
  have hconst_zero : f 0 - (gCDF 0 : ℂ) = 0 := by
    have ht := htend_f.sub htend_g
    rw [sub_self] at ht
    have hconst_tend : Tendsto (fun _ : ℝ => f 0 - (gCDF 0 : ℂ)) atBot (𝓝 (f 0 - (gCDF 0 : ℂ))) :=
      tendsto_const_nhds
    have heq_f : (fun L => f L - (gCDF L : ℂ)) = fun _ => f 0 - (gCDF 0 : ℂ) := funext hdiff_const
    rw [heq_f] at ht
    exact tendsto_nhds_unique hconst_tend ht
  have hall : ∀ L : ℝ, f L = (gCDF L : ℂ) := fun L => sub_eq_zero.mp ((hdiff_const L).trans hconst_zero)
  rw [hV0_eq, hall]

/-! ### Section 2: Elementary complex `exp`, `log`, and Stirling remainder difference bounds -/

lemma norm_cexp_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - 1‖ ≤ 3 * ‖z‖ := by
  have hftc : Complex.exp z - 1 = ∫ s in (0 : ℝ)..1, z * Complex.exp ((s : ℂ) * z) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * z)) (z * Complex.exp ((s : ℂ) * z)) s := by
      intro s _
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * z) z s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
      exact h1.cexp.congr_deriv (mul_comm _ _)
    have hi : IntervalIntegrable (fun s : ℝ => z * Complex.exp ((s : ℂ) * z)) volume 0 1 :=
      (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 1
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi).symm
  rw [hftc]
  calc ‖∫ s in (0 : ℝ)..1, z * Complex.exp ((s : ℂ) * z)‖
      ≤ ∫ s in (0 : ℝ)..1, ‖z * Complex.exp ((s : ℂ) * z)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _s in (0 : ℝ)..1, 3 * ‖z‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((continuous_const.mul (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const))).norm.intervalIntegrable 0 1)
          intervalIntegrable_const fun s hs => ?_
        rw [norm_mul, Complex.norm_exp]
        have hre : ((s : ℂ) * z).re ≤ 1 := by
          have h1 : ((s : ℂ) * z).re ≤ ‖(s : ℂ) * z‖ := Complex.re_le_norm _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] at h1
          nlinarith only [h1, hs.1, hs.2, hz, norm_nonneg z]
        have he3 : Real.exp ((s : ℂ) * z).re ≤ 3 :=
          (Real.exp_le_exp.mpr hre).trans (by linarith [Real.exp_one_lt_d9])
        calc ‖z‖ * Real.exp ((s : ℂ) * z).re ≤ ‖z‖ * 3 := mul_le_mul_of_nonneg_left he3 (norm_nonneg z)
          _ = 3 * ‖z‖ := by ring
    _ = 3 * ‖z‖ := by simp

private lemma clog_one_add_eq_integral {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    Complex.log (1 + u) = ∫ s in (0 : ℝ)..1, u / ((1 : ℂ) + (s : ℂ) * u) := by
  have hsu : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖(s : ℂ) * u‖ ≤ 1 / 2 := fun s hs => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    nlinarith only [hs.1, hs.2, hu, norm_nonneg u]
  have hslit : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 : ℂ) + (s : ℂ) * u ∈ Complex.slitPlane := fun s hs => by
    rw [Complex.mem_slitPlane_iff]; left
    have h1 := Complex.abs_re_le_norm ((s : ℂ) * u)
    have h2 := neg_abs_le ((s : ℂ) * u).re
    have h3 := hsu s hs
    simp only [add_re, one_re]; linarith only [h1, h2, h3]
  have hlow : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + (s : ℂ) * u‖ := fun s hs => by
    have h1 := norm_add_le ((1 : ℂ) + (s : ℂ) * u) (-((s : ℂ) * u))
    rw [add_neg_cancel_right, norm_one, norm_neg] at h1
    linarith only [h1, hsu s hs]
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Complex.log ((1 : ℂ) + (t : ℂ) * u)) (u / ((1 : ℂ) + (s : ℂ) * u)) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) + (t : ℂ) * u) u s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const u).const_add 1
    exact h1.clog_real (hslit s hs)
  have hc : ContinuousOn (fun s : ℝ => u / ((1 : ℂ) + (s : ℂ) * u)) (Set.Icc 0 1) := by
    have hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 : ℂ) + (s : ℂ) * u ≠ 0 :=
      fun s hs => norm_pos_iff.mp (by linarith only [hlow s hs])
    fun_prop (disch := assumption)
  have hi : IntervalIntegrable (fun s : ℝ => u / ((1 : ℂ) + (s : ℂ) * u)) volume 0 1 :=
    hc.intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero, Complex.log_one, sub_zero] at hftc
  exact hftc.symm

lemma norm_clog_one_add_sub_one_sub_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - Complex.log (1 - u) - 2 * u‖ ≤ 8 * ‖u‖ ^ 3 ∧
    ‖Complex.log (1 + u) + Complex.log (1 - u)‖ ≤ 8 * ‖u‖ ^ 2 := by
  have hsu : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖(s : ℂ) * u‖ ≤ 1 / 2 := fun s hs => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    nlinarith only [hs.1, hs.2, hu, norm_nonneg u]
  have hlow_p : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + (s : ℂ) * u‖ := fun s hs => by
    have h1 := norm_add_le ((1 : ℂ) + (s : ℂ) * u) (-((s : ℂ) * u))
    rw [add_neg_cancel_right, norm_one, norm_neg] at h1
    linarith only [h1, hsu s hs]
  have hlow_m : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (s : ℂ) * u‖ := fun s hs => by
    have h1 := norm_add_le ((1 : ℂ) - (s : ℂ) * u) ((s : ℂ) * u)
    rw [sub_add_cancel, norm_one] at h1
    linarith only [h1, hsu s hs]
  have hcp : ContinuousOn (fun s : ℝ => u / ((1 : ℂ) + (s : ℂ) * u)) (Set.Icc 0 1) := by
    have hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 : ℂ) + (s : ℂ) * u ≠ 0 :=
      fun s hs => norm_pos_iff.mp (by linarith only [hlow_p s hs])
    fun_prop (disch := assumption)
  have hcm : ContinuousOn (fun s : ℝ => -u / ((1 : ℂ) - (s : ℂ) * u)) (Set.Icc 0 1) := by
    have hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 : ℂ) - (s : ℂ) * u ≠ 0 :=
      fun s hs => norm_pos_iff.mp (by linarith only [hlow_m s hs])
    fun_prop (disch := assumption)
  have hip : IntervalIntegrable (fun s : ℝ => u / ((1 : ℂ) + (s : ℂ) * u)) volume 0 1 :=
    hcp.intervalIntegrable_of_Icc zero_le_one
  have him : IntervalIntegrable (fun s : ℝ => -u / ((1 : ℂ) - (s : ℂ) * u)) volume 0 1 :=
    hcm.intervalIntegrable_of_Icc zero_le_one
  have hp_eq : Complex.log (1 + u) = ∫ s in (0 : ℝ)..1, u / ((1 : ℂ) + (s : ℂ) * u) :=
    clog_one_add_eq_integral hu
  have hm_eq : Complex.log (1 - u) = ∫ s in (0 : ℝ)..1, -u / ((1 : ℂ) - (s : ℂ) * u) := by
    have h := clog_one_add_eq_integral (u := -u) (by rwa [norm_neg])
    rw [show (1 : ℂ) + (-u) = 1 - u by ring] at h
    rw [h]
    refine intervalIntegral.integral_congr fun s _ => by ring_nf
  constructor
  · have heq : Complex.log (1 + u) - Complex.log (1 - u) - 2 * u =
        ∫ s in (0 : ℝ)..1, (u / ((1 : ℂ) + (s : ℂ) * u) - (-u / ((1 : ℂ) - (s : ℂ) * u)) - 2 * u) := by
      have h2u : (2 : ℂ) * u = ∫ _s in (0 : ℝ)..1, (2 : ℂ) * u := by simp
      calc Complex.log (1 + u) - Complex.log (1 - u) - 2 * u
          = (∫ s in (0 : ℝ)..1, (u / ((1 : ℂ) + (s : ℂ) * u) - (-u / ((1 : ℂ) - (s : ℂ) * u)))) -
              ∫ _s in (0 : ℝ)..1, (2 : ℂ) * u := by
            rw [hp_eq, hm_eq, ← intervalIntegral.integral_sub hip him, ← h2u]
        _ = ∫ s in (0 : ℝ)..1, (u / ((1 : ℂ) + (s : ℂ) * u) - (-u / ((1 : ℂ) - (s : ℂ) * u)) - 2 * u) :=
            (intervalIntegral.integral_sub (hip.sub him) intervalIntegrable_const).symm
    rw [heq]
    calc ‖∫ s in (0 : ℝ)..1, (u / ((1 : ℂ) + (s : ℂ) * u) - (-u / ((1 : ℂ) - (s : ℂ) * u)) - 2 * u)‖
        ≤ ∫ s in (0 : ℝ)..1, ‖u / ((1 : ℂ) + (s : ℂ) * u) - (-u / ((1 : ℂ) - (s : ℂ) * u)) - 2 * u‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _s in (0 : ℝ)..1, 8 * ‖u‖ ^ 3 := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (((hcp.fun_sub hcm).fun_sub continuousOn_const).norm.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const fun s hs => ?_
          have hp0 : (1 : ℂ) + (s : ℂ) * u ≠ 0 := norm_pos_iff.mp (by linarith only [hlow_p s hs])
          have hm0 : (1 : ℂ) - (s : ℂ) * u ≠ 0 := norm_pos_iff.mp (by linarith only [hlow_m s hs])
          have halg : u / ((1 : ℂ) + (s : ℂ) * u) - (-u / ((1 : ℂ) - (s : ℂ) * u)) - 2 * u =
              2 * (s : ℂ) ^ 2 * u ^ 3 / (((1 : ℂ) + (s : ℂ) * u) * ((1 : ℂ) - (s : ℂ) * u)) := by
            rw [eq_div_iff (mul_ne_zero hp0 hm0)]
            have h1 : (u / ((1 : ℂ) + (s : ℂ) * u)) * (((1 : ℂ) + (s : ℂ) * u) * ((1 : ℂ) - (s : ℂ) * u)) =
                u * ((1 : ℂ) - (s : ℂ) * u) := by
              rw [← mul_assoc, div_mul_cancel₀ _ hp0]
            have h2 : (-u / ((1 : ℂ) - (s : ℂ) * u)) * (((1 : ℂ) + (s : ℂ) * u) * ((1 : ℂ) - (s : ℂ) * u)) =
                -u * ((1 : ℂ) + (s : ℂ) * u) := by
              rw [mul_comm ((1 : ℂ) + (s : ℂ) * u), ← mul_assoc, div_mul_cancel₀ _ hm0]
            rw [sub_mul, sub_mul, h1, h2]; ring
          rw [halg, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
          have hden : (1 / 4 : ℝ) ≤ ‖(1 : ℂ) + (s : ℂ) * u‖ * ‖(1 : ℂ) - (s : ℂ) * u‖ := by
            have := mul_le_mul (hlow_p s hs) (hlow_m s hs) (by norm_num) (by linarith only [hlow_p s hs])
            linarith only [this]
          have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hs.1, hs.2]
          calc 2 * s ^ 2 * ‖u‖ ^ 3 / (‖(1 : ℂ) + (s : ℂ) * u‖ * ‖(1 : ℂ) - (s : ℂ) * u‖)
              ≤ 2 * 1 * ‖u‖ ^ 3 / (1 / 4) :=
                div_le_div₀ (by positivity) (by nlinarith only [pow_nonneg (norm_nonneg u) 3, hs2]) (by norm_num) hden
            _ = 8 * ‖u‖ ^ 3 := by ring
      _ = 8 * ‖u‖ ^ 3 := by simp
  · have heq : Complex.log (1 + u) + Complex.log (1 - u) =
        ∫ s in (0 : ℝ)..1, (u / ((1 : ℂ) + (s : ℂ) * u) + (-u / ((1 : ℂ) - (s : ℂ) * u))) := by
      rw [hp_eq, hm_eq, ← intervalIntegral.integral_add hip him]
    rw [heq]
    calc ‖∫ s in (0 : ℝ)..1, (u / ((1 : ℂ) + (s : ℂ) * u) + (-u / ((1 : ℂ) - (s : ℂ) * u)))‖
        ≤ ∫ s in (0 : ℝ)..1, ‖u / ((1 : ℂ) + (s : ℂ) * u) + (-u / ((1 : ℂ) - (s : ℂ) * u))‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _s in (0 : ℝ)..1, 8 * ‖u‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((hcp.fun_add hcm).norm.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const fun s hs => ?_
          have hp0 : (1 : ℂ) + (s : ℂ) * u ≠ 0 := norm_pos_iff.mp (by linarith only [hlow_p s hs])
          have hm0 : (1 : ℂ) - (s : ℂ) * u ≠ 0 := norm_pos_iff.mp (by linarith only [hlow_m s hs])
          have halg : u / ((1 : ℂ) + (s : ℂ) * u) + (-u / ((1 : ℂ) - (s : ℂ) * u)) =
              -(2 * (s : ℂ) * u ^ 2) / (((1 : ℂ) + (s : ℂ) * u) * ((1 : ℂ) - (s : ℂ) * u)) := by
            rw [eq_div_iff (mul_ne_zero hp0 hm0)]
            have h1 : (u / ((1 : ℂ) + (s : ℂ) * u)) * (((1 : ℂ) + (s : ℂ) * u) * ((1 : ℂ) - (s : ℂ) * u)) =
                u * ((1 : ℂ) - (s : ℂ) * u) := by
              rw [← mul_assoc, div_mul_cancel₀ _ hp0]
            have h2 : (-u / ((1 : ℂ) - (s : ℂ) * u)) * (((1 : ℂ) + (s : ℂ) * u) * ((1 : ℂ) - (s : ℂ) * u)) =
                -u * ((1 : ℂ) + (s : ℂ) * u) := by
              rw [mul_comm ((1 : ℂ) + (s : ℂ) * u), ← mul_assoc, div_mul_cancel₀ _ hm0]
            rw [add_mul, h1, h2]; ring
          rw [halg, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
          have hden : (1 / 4 : ℝ) ≤ ‖(1 : ℂ) + (s : ℂ) * u‖ * ‖(1 : ℂ) - (s : ℂ) * u‖ := by
            have := mul_le_mul (hlow_p s hs) (hlow_m s hs) (by norm_num) (by linarith only [hlow_p s hs])
            linarith only [this]
          calc 2 * s * ‖u‖ ^ 2 / (‖(1 : ℂ) + (s : ℂ) * u‖ * ‖(1 : ℂ) - (s : ℂ) * u‖)
              ≤ 2 * 1 * ‖u‖ ^ 2 / (1 / 4) :=
                div_le_div₀ (by positivity) (by nlinarith only [sq_nonneg ‖u‖, hs.2]) (by norm_num) hden
            _ = 8 * ‖u‖ ^ 2 := by ring
      _ = 8 * ‖u‖ ^ 2 := by simp

lemma clog_add_I_mul_eq {a : ℂ} {y : ℝ} (hy : 0 < y) (ha : ‖a‖ ≤ y / 2) :
    Complex.log (a + (y : ℂ) * Complex.I) =
      ((Real.log y : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + Complex.log (1 + a / ((y : ℂ) * Complex.I)) ∧
    Complex.log (a - (y : ℂ) * Complex.I) =
      ((Real.log y : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + Complex.log (1 - a / ((y : ℂ) * Complex.I)) := by
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hyI : (y : ℂ) * Complex.I ≠ 0 := mul_ne_zero hyC Complex.I_ne_zero
  have hu : ‖a / ((y : ℂ) * Complex.I)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, Complex.norm_I, mul_one]
    exact (div_le_iff₀ hy).mpr (by linarith only [ha])
  have h1p_re : (1 / 2 : ℝ) ≤ (1 + a / ((y : ℂ) * Complex.I)).re := by
    have h1 := Complex.abs_re_le_norm (a / ((y : ℂ) * Complex.I))
    have h2 := neg_abs_le (a / ((y : ℂ) * Complex.I)).re
    simp only [add_re, one_re]; linarith only [h1, h2, hu]
  have h1m_re : (1 / 2 : ℝ) ≤ (1 - a / ((y : ℂ) * Complex.I)).re := by
    have h1 := Complex.re_le_norm (a / ((y : ℂ) * Complex.I))
    simp only [sub_re, one_re]; linarith only [h1, hu]
  have harg_p_bd : |(1 + a / ((y : ℂ) * Complex.I)).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith only [h1p_re]))
  have harg_m_bd : |(1 - a / ((y : ℂ) * Complex.I)).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith only [h1m_re]))
  have harg_iy : ((y : ℂ) * Complex.I).arg = Real.pi / 2 := by
    rw [mul_comm, Complex.arg_mul_real hy, Complex.arg_I]
  have harg_niy : (-(y : ℂ) * Complex.I).arg = -(Real.pi / 2) := by
    rw [show -(y : ℂ) * Complex.I = (-Complex.I) * (y : ℂ) by ring, Complex.arg_mul_real hy, Complex.arg_neg_I]
  have hlog_iy : Complex.log ((y : ℂ) * Complex.I) = ((Real.log y : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [Complex.log, harg_iy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, Complex.norm_I, mul_one]
  have hlog_niy : Complex.log (-(y : ℂ) * Complex.I) = ((Real.log y : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [Complex.log, harg_niy, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy,
      Complex.norm_I, mul_one]
    push_cast; ring
  constructor
  · have hfac : a + (y : ℂ) * Complex.I = ((y : ℂ) * Complex.I) * (1 + a / ((y : ℂ) * Complex.I)) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hyI, add_comm]
    have h1p_ne : (1 : ℂ) + a / ((y : ℂ) * Complex.I) ≠ 0 := by
      intro h; rw [h, zero_re] at h1p_re; linarith only [h1p_re]
    have hsum_arg := abs_lt.mp harg_p_bd
    have hmem : ((y : ℂ) * Complex.I).arg + (1 + a / ((y : ℂ) * Complex.I)).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [harg_iy]; exact ⟨by linarith only [hsum_arg.1, Real.pi_pos], by linarith only [hsum_arg.2]⟩
    rw [hfac, Complex.log_mul hyI h1p_ne hmem, hlog_iy]
  · have hfac : a - (y : ℂ) * Complex.I = (-(y : ℂ) * Complex.I) * (1 - a / ((y : ℂ) * Complex.I)) := by
      rw [mul_sub, mul_one, show -(y : ℂ) * Complex.I * (a / ((y : ℂ) * Complex.I)) =
        -(((y : ℂ) * Complex.I) * (a / ((y : ℂ) * Complex.I))) by ring, mul_div_cancel₀ _ hyI]
      ring
    have h1m_ne : (1 : ℂ) - a / ((y : ℂ) * Complex.I) ≠ 0 := by
      intro h; rw [h, zero_re] at h1m_re; linarith only [h1m_re]
    have hniy_ne : -(y : ℂ) * Complex.I ≠ 0 := by
      rw [show -(y : ℂ) * Complex.I = -((y : ℂ) * Complex.I) by ring]; exact neg_ne_zero.mpr hyI
    have hsum_arg := abs_lt.mp harg_m_bd
    have hmem : (-(y : ℂ) * Complex.I).arg + (1 - a / ((y : ℂ) * Complex.I)).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [harg_niy]; exact ⟨by linarith only [hsum_arg.1], by linarith only [hsum_arg.2, Real.pi_pos]⟩
    rw [hfac, Complex.log_mul hniy_ne h1m_ne hmem, hlog_niy]

lemma norm_stirlingRemainder_diff_le {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {t v : ℝ}, max 16 (16 * c ^ 2) ≤ t → |v| ≤ Real.sqrt t →
      ‖stirlingRemainder (((1 / 4 : ℂ) + ((c : ℂ) + (v : ℂ) * Complex.I) / 2) + ((t / 2 : ℝ) : ℂ) * Complex.I) -
        stirlingRemainder ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ K * (1 + |v|) / t ^ 2 ∧
      ‖stirlingRemainder (((1 / 4 : ℂ) + ((c : ℂ) + (v : ℂ) * Complex.I) / 2) - ((t / 2 : ℝ) : ℂ) * Complex.I) -
        stirlingRemainder ((1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ K * (1 + |v|) / t ^ 2 := by
  let Mσ : ℝ := max (|(1 / 4 : ℝ)|) (|1 / 4 + c / 2|)
  let B : ℝ := (1 + (4 * (Mσ ^ 2 + 1)) ^ (3 / 2 : ℝ)) / 12 * 16
  refine ⟨B * (c + 1), by positivity, ?_⟩
  intro t v ht hv
  have ht16 : 16 ≤ t := le_trans (le_max_left _ _) ht
  have hv_le : |v| ≤ t / 4 := by
    have hsq : Real.sqrt t ≤ t / 4 := by
      rw [Real.sqrt_le_left (by linarith only [ht16])]
      nlinarith only [ht16]
    exact hv.trans hsq
  have hseg : ∀ (sg : ℝ), |sg| = 1 →
      ‖stirlingRemainder (((1 / 4 : ℂ) + ((c : ℂ) + (v : ℂ) * Complex.I) / 2) + ((sg * (t / 2) : ℝ) : ℂ) * Complex.I) -
        stirlingRemainder ((1 / 4 : ℂ) + ((sg * (t / 2) : ℝ) : ℂ) * Complex.I)‖ ≤
        B * (c + 1) * (1 + |v|) / t ^ 2 := by
    intro sg hsg
    let p0 : ℂ := (1 / 4 : ℂ) + ((sg * (t / 2) : ℝ) : ℂ) * Complex.I
    let dw : ℂ := ((c : ℂ) + (v : ℂ) * Complex.I) / 2
    let γ : ℝ → ℂ := fun θ => p0 + (θ : ℂ) * dw
    have hγ_mem : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (γ θ).re ∈ Set.Icc (1 / 4 : ℝ) (1 / 4 + c / 2) ∧ t / 4 ≤ |(γ θ).im| := by
      intro θ hθ
      have hre : (γ θ).re = 1 / 4 + θ * (c / 2) := by dsimp [γ, p0, dw]; simp
      have him : (γ θ).im = sg * (t / 2) + θ * (v / 2) := by dsimp [γ, p0, dw]; simp
      constructor
      · rw [hre]; constructor <;> nlinarith only [hθ.1, hθ.2, hc]
      · rw [him]
        have h1 : |sg * (t / 2)| - |θ * (v / 2)| ≤ |sg * (t / 2) + θ * (v / 2)| := by
          have := abs_sub_abs_le_abs_sub (sg * (t / 2)) (-(θ * (v / 2)))
          simpa [sub_neg_eq_add, abs_neg] using this
        have h2 : |sg * (t / 2)| = t / 2 := by rw [abs_mul, hsg, one_mul, abs_of_pos (by linarith only [ht16])]
        have h3 : |θ * (v / 2)| ≤ t / 8 := by
          rw [abs_mul, abs_of_nonneg hθ.1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          nlinarith only [hθ.1, hθ.2, hv_le, abs_nonneg v]
        linarith only [h1, h2, h3, ht16]
    have hγ_slit : ∀ θ ∈ Set.Icc (0 : ℝ) 1, γ θ ∈ Complex.slitPlane := fun θ hθ => by
      rw [Complex.mem_slitPlane_iff]; left; linarith only [(hγ_mem θ hθ).1.1]
    have hd : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun u => stirlingRemainder (γ u))
          (deriv stirlingRemainder (γ θ) * dw) (Set.Icc 0 1) θ := by
      intro θ hθ
      have h1 : HasDerivAt γ dw θ := by
        simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const dw).const_add p0
      have h3 : HasDerivAt stirlingRemainder (deriv stirlingRemainder (γ θ)) (γ θ) :=
        (hasDerivAt_stirlingRemainder (hγ_slit θ hθ)).differentiableAt.hasDerivAt
      exact (h3.comp θ h1).hasDerivWithinAt
    have hbd : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        ‖deriv stirlingRemainder (γ θ) * dw‖ ≤ B * (c + 1) * (1 + |v|) / t ^ 2 := by
      intro θ hθ
      have hm := hγ_mem θ hθ
      have hre_im : γ θ = ((γ θ).re : ℂ) + ((γ θ).im : ℂ) * Complex.I := (Complex.re_add_im (γ θ)).symm
      have him1 : 1 ≤ |(γ θ).im| := by linarith only [hm.2, ht16]
      have hcos := cos_half_arg_sq_strip_ge (σ₁ := 1 / 4) (σ₂ := 1 / 4 + c / 2) hm.1 him1
      rw [← hre_im] at hcos
      have hcos_pos : 0 < Real.cos ((γ θ).arg / 2) := cos_half_arg_pos_of_mem_slitPlane (hγ_slit θ hθ)
      have hinv2 : (Real.cos ((γ θ).arg / 2))⁻¹ ^ 2 ≤ 4 * (Mσ ^ 2 + 1) := by
        rw [inv_pow]
        exact inv_le_of_inv_le₀ (by positivity) (by simpa [one_div, Mσ] using hcos)
      have hinv3 : (Real.cos ((γ θ).arg / 2))⁻¹ ^ 3 ≤ (4 * (Mσ ^ 2 + 1)) ^ (3 / 2 : ℝ) := by
        have h1 : ((Real.cos ((γ θ).arg / 2))⁻¹ ^ 2) ^ (3 / 2 : ℝ) ≤ (4 * (Mσ ^ 2 + 1)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hinv2 (by positivity)
        have h2 : ((Real.cos ((γ θ).arg / 2))⁻¹ ^ 2) ^ (3 / 2 : ℝ) = (Real.cos ((γ θ).arg / 2))⁻¹ ^ 3 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        linarith only [h1, h2]
      have hnorm_ge : t / 4 ≤ ‖γ θ‖ := hm.2.trans (Complex.abs_im_le_norm (γ θ))
      have hder := norm_deriv_stirlingRemainder_le (hγ_slit θ hθ)
      have hder_le : ‖deriv stirlingRemainder (γ θ)‖ ≤ B / t ^ 2 := by
        calc ‖deriv stirlingRemainder (γ θ)‖
            ≤ (1 + (Real.cos ((γ θ).arg / 2))⁻¹ ^ 3) / (12 * ‖γ θ‖ ^ 2) := hder
          _ ≤ (1 + (4 * (Mσ ^ 2 + 1)) ^ (3 / 2 : ℝ)) / (12 * (t / 4) ^ 2) :=
              div_le_div₀ (by positivity) (by linarith only [hinv3]) (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [ht16]) hnorm_ge 2) (by norm_num))
          _ = B / t ^ 2 := by dsimp [B]; field_simp [(by linarith only [ht16] : t ≠ 0)]; ring
      have hdw_le : ‖dw‖ ≤ (c + 1) * (1 + |v|) := by
        dsimp [dw]
        rw [norm_div, Complex.norm_ofNat]
        have h1 : ‖(c : ℂ) + (v : ℂ) * Complex.I‖ ≤ c + |v| := by
          calc ‖(c : ℂ) + (v : ℂ) * Complex.I‖
              ≤ ‖(c : ℂ)‖ + ‖(v : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = c + |v| := by simp [Complex.norm_real, abs_of_pos hc]
        nlinarith only [h1, hc, abs_nonneg v]
      rw [norm_mul]
      calc ‖deriv stirlingRemainder (γ θ)‖ * ‖dw‖
          ≤ (B / t ^ 2) * ((c + 1) * (1 + |v|)) := mul_le_mul hder_le hdw_le (norm_nonneg _) (by positivity)
        _ = B * (c + 1) * (1 + |v|) / t ^ 2 := by ring
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hres : ‖stirlingRemainder (γ 1) - stirlingRemainder (γ 0)‖ ≤ B * (c + 1) * (1 + |v|) / t ^ 2 := by
      simpa only [Real.dist_eq, sub_zero, norm_one, mul_one] using hmvt
    have hγ1 : γ 1 = ((1 / 4 : ℂ) + ((c : ℂ) + (v : ℂ) * Complex.I) / 2) + ((sg * (t / 2) : ℝ) : ℂ) * Complex.I := by
      dsimp [γ, p0, dw]; simp; ring
    have hγ0 : γ 0 = (1 / 4 : ℂ) + ((sg * (t / 2) : ℝ) : ℂ) * Complex.I := by
      dsimp [γ, p0]; simp
    rwa [hγ1, hγ0] at hres
  constructor
  · have h := hseg 1 (by norm_num)
    simpa only [one_mul] using h
  · have h := hseg (-1) (by norm_num)
    have hrew1 : (((-1 : ℝ) * (t / 2) : ℝ) : ℂ) * Complex.I = -(((t / 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    simpa only [hrew1, ← sub_eq_add_neg] using h

end

end HeathBrown1979
