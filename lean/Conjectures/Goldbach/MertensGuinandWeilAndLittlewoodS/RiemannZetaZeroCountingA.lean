import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsComplexAnalysisBorelCaratheodory
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsComplexAnalysisJensen
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsGammaBasic
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsGammaStirling
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaFunctionalEquation
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaPoleAndBounds
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaHadamardProduct
-- Ported from AnalyticNumberTheory.RiemannZeta.ZeroCounting in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


open Complex Filter Topology Metric Set Real MeasureTheory
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
open AnalyticNumberTheory.AnalyticTools.Gamma
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.RiemannZeta

noncomputable def zeroCountUpTo (T : ℝ) : ℕ := by
  classical
  exact ∑ᶠ ρ : ℂ, if ρ ∈ CriticalStripZeros ∧ 0 < ρ.im ∧ ρ.im ≤ T then
    analyticOrderNatAt riemannZeta ρ else 0

theorem zeroCountUpTo_nonpos {T : ℝ} (hT : T ≤ 0) : zeroCountUpTo T = 0 := by
  classical
  unfold zeroCountUpTo
  have h0 : ∀ ρ : ℂ, (if ρ ∈ CriticalStripZeros ∧ 0 < ρ.im ∧ ρ.im ≤ T then
      analyticOrderNatAt riemannZeta ρ else 0) = 0 := fun ρ ↦ by
    split_ifs with h
    · exfalso; linarith [h.2.1, h.2.2]
    · rfl
  simp_rw [h0]
  exact finsum_zero

open Classical in
private lemma zeroCountUpTo_support_subset (T : ℝ) :
    (fun ρ : ℂ ↦ if ρ ∈ CriticalStripZeros ∧ 0 < ρ.im ∧ ρ.im ≤ T then
        analyticOrderNatAt riemannZeta ρ else 0).support ⊆
      ((criticalStripZeros_strip_finite 0 T).toFinset : Set ℂ) := by
  intro ρ hρ
  simp only [Function.mem_support, ne_eq] at hρ
  split_ifs at hρ with h
  · exact (criticalStripZeros_strip_finite 0 T).mem_toFinset.mpr ⟨h.1, ⟨h.2.1.le, h.2.2⟩⟩
  · exact absurd rfl hρ

theorem zeroCountUpTo_eq_sum (T : ℝ) :
    zeroCountUpTo T =
      ∑ ρ ∈ (criticalStripZeros_strip_finite 0 T).toFinset.filter (fun ρ : ℂ ↦ 0 < ρ.im),
        analyticOrderNatAt riemannZeta ρ := by
  classical
  let S : Finset ℂ :=
    (criticalStripZeros_strip_finite 0 T).toFinset.filter (fun ρ : ℂ ↦ 0 < ρ.im)
  have hsupp : (fun ρ : ℂ ↦ if ρ ∈ CriticalStripZeros ∧ 0 < ρ.im ∧ ρ.im ≤ T then
      analyticOrderNatAt riemannZeta ρ else 0).support ⊆ (S : Set ℂ) := by
    intro ρ hρ
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hρ
    rcases hρ with ⟨⟨hcrit, h1, h2⟩, _⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨(criticalStripZeros_strip_finite 0 T).mem_toFinset.mpr ⟨hcrit, ⟨h1.le, h2⟩⟩, h1⟩)
  unfold zeroCountUpTo
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have hmem := Finset.mem_filter.mp hρ
  have hstrip := (criticalStripZeros_strip_finite 0 T).mem_toFinset.mp hmem.1
  simp [hstrip.1, hmem.2, hstrip.2.2]

theorem zeroCountUpTo_mono {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    zeroCountUpTo T₁ ≤ zeroCountUpTo T₂ := by
  classical
  rw [zeroCountUpTo_eq_sum T₁, zeroCountUpTo_eq_sum T₂]
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  have hmem := Finset.mem_filter.mp hρ
  have hstrip := (criticalStripZeros_strip_finite 0 T₁).mem_toFinset.mp hmem.1
  exact Finset.mem_filter.mpr
    ⟨(criticalStripZeros_strip_finite 0 T₂).mem_toFinset.mpr
      ⟨hstrip.1, ⟨hstrip.2.1, hstrip.2.2.trans hT⟩⟩, hmem.2⟩

theorem zeroCountUpTo_eq_Icc_zero_one (T : ℝ) :
    zeroCountUpTo T =
      by
        classical
        exact ∑ᶠ ρ : ℂ, if riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
          analyticOrderNatAt riemannZeta ρ else 0 := by
  classical
  unfold zeroCountUpTo
  refine finsum_congr fun ρ ↦ ?_
  have hiff : (ρ ∈ CriticalStripZeros ∧ 0 < ρ.im ∧ ρ.im ≤ T) ↔
      (riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T) := by
    constructor
    · rintro ⟨⟨hz, h0, h1⟩, him0, himT⟩
      exact ⟨hz, h0.le, h1.le, him0, himT⟩
    · rintro ⟨hz, h0, h1, him0, himT⟩
      have hne1 : ρ ≠ 1 := fun h ↦ by simp [h] at him0
      have hm : ∀ m : ℕ, ρ ≠ -2 * (m : ℂ) := fun m h ↦ by
        have him := congrArg Complex.im h
        simp only [Complex.neg_im, Complex.mul_im, Complex.im_ofNat,
          Complex.natCast_im, mul_zero, zero_mul, add_zero, neg_zero] at him
        linarith
      have hxi0 : xi ρ = 0 := by
        rw [xi_eq_formula hm hne1, hz, mul_zero]
      have hcrit := (xi_eq_zero_iff).mp hxi0
      exact ⟨⟨hcrit.1, hcrit.2.1, hcrit.2.2⟩, him0, himT⟩
  simp [hiff]

private lemma unitIntervalZeroCount_eq_sum_strip (T : ℝ) :
    unitIntervalZeroCount T =
      ∑ ρ ∈ (criticalStripZeros_strip_finite T (T + 1)).toFinset,
        analyticOrderNatAt riemannZeta ρ := by
  classical
  let S : Finset ℂ := (criticalStripZeros_strip_finite T (T + 1)).toFinset
  unfold unitIntervalZeroCount
  have hsupp : (fun ρ : ℂ ↦
      if ρ ∈ CriticalStripZeros ∧ T ≤ ρ.im ∧ ρ.im ≤ T + 1 then
        analyticOrderNatAt riemannZeta ρ else 0).support ⊆ (S : Set ℂ) := by
    intro ρ hρ
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hρ
    rcases hρ with ⟨⟨hcrit, h1, h2⟩, _⟩
    exact (criticalStripZeros_strip_finite T (T + 1)).mem_toFinset.mpr ⟨hcrit, ⟨h1, h2⟩⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have hmem := (criticalStripZeros_strip_finite T (T + 1)).mem_toFinset.mp hρ
  simp [hmem.1, hmem.2.1, hmem.2.2]

theorem zeroCountUpTo_sub_le_unitIntervalZeroCount {T T' : ℝ} (h1 : T ≤ T') (h2 : T' ≤ T + 1) :
    zeroCountUpTo T' - zeroCountUpTo T ≤ unitIntervalZeroCount T := by
  classical
  rw [zeroCountUpTo_eq_sum T, zeroCountUpTo_eq_sum T', unitIntervalZeroCount_eq_sum_strip T]
  let S1 := (criticalStripZeros_strip_finite 0 T).toFinset.filter (fun ρ : ℂ ↦ 0 < ρ.im)
  let S2 := (criticalStripZeros_strip_finite 0 T').toFinset.filter (fun ρ : ℂ ↦ 0 < ρ.im)
  let U := (criticalStripZeros_strip_finite T (T + 1)).toFinset
  have hS12 : S1 ⊆ S2 := by
    intro ρ hρ
    have hm := Finset.mem_filter.mp hρ
    have hs := (criticalStripZeros_strip_finite 0 T).mem_toFinset.mp hm.1
    exact Finset.mem_filter.mpr
      ⟨(criticalStripZeros_strip_finite 0 T').mem_toFinset.mpr
        ⟨hs.1, ⟨hs.2.1, hs.2.2.trans h1⟩⟩, hm.2⟩
  have hdiff_sub : S2 \ S1 ⊆ U := by
    intro ρ hρ
    rw [Finset.mem_sdiff] at hρ
    have hm2 := Finset.mem_filter.mp hρ.1
    have hs2 := (criticalStripZeros_strip_finite 0 T').mem_toFinset.mp hm2.1
    have hgtT : T < ρ.im := by
      by_contra! hle
      apply hρ.2
      exact Finset.mem_filter.mpr
        ⟨(criticalStripZeros_strip_finite 0 T).mem_toFinset.mpr ⟨hs2.1, ⟨hs2.2.1, hle⟩⟩, hm2.2⟩
    exact (criticalStripZeros_strip_finite T (T + 1)).mem_toFinset.mpr
      ⟨hs2.1, ⟨hgtT.le, hs2.2.2.trans h2⟩⟩
  have hsplit : ∑ ρ ∈ S2, analyticOrderNatAt riemannZeta ρ =
      ∑ ρ ∈ S1, analyticOrderNatAt riemannZeta ρ +
        ∑ ρ ∈ S2 \ S1, analyticOrderNatAt riemannZeta ρ := by
    rw [← Finset.sum_sdiff hS12, add_comm]
  rw [hsplit, Nat.add_sub_cancel_left]
  exact Finset.sum_le_sum_of_subset hdiff_sub

theorem zeroCountUpTo_sub_le_log :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ,
      ((zeroCountUpTo (T + 1) - zeroCountUpTo T : ℕ) : ℝ) ≤ C * Real.log (|T| + 2) := by
  obtain ⟨C, hC_pos, hC_bd⟩ := unitIntervalZeroCount_le_log
  refine ⟨C, hC_pos, fun T ↦ ?_⟩
  have hnat : zeroCountUpTo (T + 1) - zeroCountUpTo T ≤ unitIntervalZeroCount T :=
    zeroCountUpTo_sub_le_unitIntervalZeroCount (by linarith) le_rfl
  have hle : ((zeroCountUpTo (T + 1) - zeroCountUpTo T : ℕ) : ℝ) ≤ (unitIntervalZeroCount T : ℝ) := by
    exact_mod_cast hnat
  exact hle.trans (hC_bd T)

theorem zeroCountUpTo_le_mul_log :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zeroCountUpTo T : ℝ) ≤ C * T * Real.log T := by
  obtain ⟨C₁, hC₁_pos, hC₁_bd⟩ := zeroCountUpTo_sub_le_log
  let C : ℝ := 6 * C₁
  refine ⟨C, by positivity, fun T hT ↦ ?_⟩
  let N : ℕ := Nat.ceil T
  have hN_ge2 : 2 ≤ N := by
    exact_mod_cast (hT.trans (Nat.le_ceil T) : (2 : ℝ) ≤ N)
  have hN_le_twoT : (N : ℝ) ≤ 2 * T := by
    have hlt : (N : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hnat_bound : ∀ k : ℕ, (zeroCountUpTo (k : ℝ) : ℝ) ≤ (k : ℝ) * C₁ * Real.log ((k : ℝ) + 2) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      rw [zeroCountUpTo_nonpos le_rfl]
      simp
    | succ k ih =>
      have hk1 : (zeroCountUpTo (k : ℝ) : ℝ) ≤ (zeroCountUpTo ((k : ℝ) + 1) : ℝ) := by
        exact_mod_cast zeroCountUpTo_mono (by linarith : (k : ℝ) ≤ k + 1)
      have hdiff_nat : zeroCountUpTo ((k : ℝ) + 1) =
          zeroCountUpTo (k : ℝ) + (zeroCountUpTo ((k : ℝ) + 1) - zeroCountUpTo (k : ℝ)) := by
        have hle : zeroCountUpTo (k : ℝ) ≤ zeroCountUpTo ((k : ℝ) + 1) :=
          zeroCountUpTo_mono (by linarith)
        omega
      have hsub := hC₁_bd (k : ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at hsub
      have hlog_mono : Real.log ((k : ℝ) + 2) ≤ Real.log ((k + 1 : ℕ) + 2) := by
        refine Real.log_le_log (by positivity) ?_
        push_cast; linarith
      have hadd_eq : ((zeroCountUpTo ((k + 1 : ℕ) : ℝ) : ℕ) : ℝ) =
          (zeroCountUpTo (k : ℝ) : ℝ) + ((zeroCountUpTo ((k : ℝ) + 1) - zeroCountUpTo (k : ℝ) : ℕ) : ℝ) := by
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        conv_lhs => rw [hdiff_nat]
        rw [Nat.cast_add]
      rw [hadd_eq]
      have ih' : (zeroCountUpTo (k : ℝ) : ℝ) ≤ (k : ℝ) * C₁ * Real.log ((k + 1 : ℕ) + 2) :=
        ih.trans (mul_le_mul_of_nonneg_left hlog_mono (by positivity))
      have hsub' : ((zeroCountUpTo ((k : ℝ) + 1) - zeroCountUpTo (k : ℝ) : ℕ) : ℝ) ≤
          C₁ * Real.log ((k + 1 : ℕ) + 2) :=
        hsub.trans (mul_le_mul_of_nonneg_left hlog_mono hC₁_pos.le)
      calc
        (zeroCountUpTo (k : ℝ) : ℝ) + ((zeroCountUpTo ((k : ℝ) + 1) - zeroCountUpTo (k : ℝ) : ℕ) : ℝ)
            ≤ (k : ℝ) * C₁ * Real.log ((k + 1 : ℕ) + 2) + C₁ * Real.log ((k + 1 : ℕ) + 2) := add_le_add ih' hsub'
        _ = ((k + 1 : ℕ) : ℝ) * C₁ * Real.log ((k + 1 : ℕ) + 2) := by push_cast; ring
  have hmono : (zeroCountUpTo T : ℝ) ≤ (zeroCountUpTo (N : ℝ) : ℝ) := by
    exact_mod_cast zeroCountUpTo_mono (Nat.le_ceil T)
  have hlog_N : Real.log ((N : ℝ) + 2) ≤ 3 * Real.log T := by
    have hle_T3 : (N : ℝ) + 2 ≤ T ^ 3 := by
      have hN_lt : (N : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
      have hTsq : 4 ≤ T ^ 2 := by nlinarith
      have hTcube : 4 * T ≤ T ^ 3 := by nlinarith
      linarith
    calc
      Real.log ((N : ℝ) + 2) ≤ Real.log (T ^ 3) := Real.log_le_log (by positivity) hle_T3
      _ = 3 * Real.log T := by rw [Real.log_pow]; norm_num
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  calc
    (zeroCountUpTo T : ℝ) ≤ (zeroCountUpTo (N : ℝ) : ℝ) := hmono
    _ ≤ (N : ℝ) * C₁ * Real.log ((N : ℝ) + 2) := hnat_bound N
    _ ≤ (2 * T) * C₁ * (3 * Real.log T) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right hN_le_twoT hC₁_pos.le) hlog_N
        (Real.log_nonneg (by linarith)) (by positivity)
    _ = C * T * Real.log T := by dsimp only [C]; ring

noncomputable def stirlingLogGamma (w : ℂ) : ℂ :=
  (1 / 2 : ℂ) * Complex.log ((2 * Real.pi : ℝ) : ℂ) +
    (w - 1 / 2) * Complex.log w - w + stirlingRemainder w

theorem exp_stirlingLogGamma {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    Complex.exp (stirlingLogGamma w) = Complex.Gamma w := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hexp_half : Complex.exp ((1 / 2 : ℂ) * Complex.log ((2 * Real.pi : ℝ) : ℂ)) =
      (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [← Complex.ofReal_log h2pi_pos.le,
      show (1 / 2 : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ) =
        (((Real.log (2 * Real.pi) * (1 / 2 : ℝ) : ℝ) : ℂ)) by push_cast; ring,
      ← Complex.ofReal_exp, ← Real.rpow_def_of_pos h2pi_pos, Real.sqrt_eq_rpow]
  have hcpow : w ^ (w - 1 / 2) = Complex.exp ((w - 1 / 2) * Complex.log w) := by
    rw [Complex.cpow_def_of_ne_zero hw0, mul_comm]
  rw [complex_gamma_eq_stirling hw, ← hexp_half, hcpow, stirlingLogGamma, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  ring

theorem hasDerivAt_stirlingLogGamma {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt stirlingLogGamma (AnalyticNumberTheory.AnalyticTools.Gamma.digamma w) w := by
  have hlog : HasDerivAt Complex.log w⁻¹ w := Complex.hasDerivAt_log hw
  have hmul : HasDerivAt (fun z : ℂ ↦ (z - 1 / 2) * Complex.log z)
      (1 * Complex.log w + (w - 1 / 2) * w⁻¹) w :=
    ((hasDerivAt_id w).sub_const (1 / 2 : ℂ)).mul hlog
  have hrem : HasDerivAt stirlingRemainder (deriv stirlingRemainder w) w :=
    (hasDerivAt_stirlingRemainder hw).differentiableAt.hasDerivAt
  have hsum : HasDerivAt stirlingLogGamma
      ((0 + (1 * Complex.log w + (w - 1 / 2) * w⁻¹)) - 1 + deriv stirlingRemainder w) w :=
    (((hasDerivAt_const w _).add hmul).sub (hasDerivAt_id w)).add hrem
  refine hsum.congr_deriv ?_
  rw [digamma_eq_stirling hw]
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  field_simp [hw0]
  ring

private lemma continuousOn_digamma_slitPlane :
    ContinuousOn AnalyticNumberTheory.AnalyticTools.Gamma.digamma Complex.slitPlane := by
  have hdiff : DifferentiableOn ℂ stirlingLogGamma Complex.slitPlane := fun w hw ↦
    (hasDerivAt_stirlingLogGamma hw).differentiableAt.differentiableWithinAt
  have han : AnalyticOnNhd ℂ stirlingLogGamma Complex.slitPlane :=
    hdiff.analyticOnNhd Complex.isOpen_slitPlane
  have heq : Set.EqOn AnalyticNumberTheory.AnalyticTools.Gamma.digamma (deriv stirlingLogGamma)
      Complex.slitPlane := fun w hw ↦ (hasDerivAt_stirlingLogGamma hw).deriv.symm
  exact ((han.deriv).continuousOn).congr heq

theorem stirlingLogGamma_ofReal_im {x : ℝ} (hx : 0 < x) :
    (stirlingLogGamma (x : ℂ)).im = 0 := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have heq : stirlingLogGamma (x : ℂ) =
      (((1 / 2 : ℝ) * Real.log (2 * Real.pi) + (x - 1 / 2) * Real.log x - x +
        stirlingRemainderReal x : ℝ) : ℂ) := by
    unfold stirlingLogGamma
    rw [← Complex.ofReal_log h2pi_pos.le, ← Complex.ofReal_log hx.le,
      stirlingRemainder_ofReal hx]
    push_cast
    ring
  rw [heq, Complex.ofReal_im]

noncomputable def thetaMain (T : ℝ) : ℝ :=
  (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))

private lemma stirlingLogGamma_vertical_strip_im_asymptotic (a : ℝ) (ha_pos : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      |(1 / Real.pi) * (stirlingLogGamma ((a : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im -
        (T / (2 * Real.pi)) * Real.log Real.pi -
        (thetaMain T + (a - 1 / 2) / 2)| ≤ C / T := by
  let K : ℝ := (4 * (max |a| |a|) ^ 2 + 5) / 6
  let C : ℝ := (2 * |a - 1 / 2| * a + a ^ 2 + K) / Real.pi + 1
  refine ⟨C, by positivity, fun T hT ↦ ?_⟩
  let w : ℂ := (a : ℂ) + ((T / 2 : ℝ) : ℂ) * I
  have hT_pos : 0 < T := by linarith
  have hT2_ge1 : 1 ≤ |T / 2| := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hT2_pos : 0 < T / 2 := by linarith
  have hw_im_pos : 0 < w.im := by simp [w, hT2_pos]
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_im_pos
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have harg : w.arg = Real.pi / 2 - Real.arctan (a / (T / 2)) :=
    arg_add_mul_I_of_pos hT2_pos
  have hw_norm_sq : ‖w‖ ^ 2 = (T / 2) ^ 2 * (1 + (2 * a / T) ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    field_simp [hT_pos.ne']
    ring
  have hnorm_log : Real.log ‖w‖ =
      Real.log (T / 2) + (1 / 2 : ℝ) * Real.log (1 + (2 * a / T) ^ 2) := by
    have hmul : ‖w‖ = (T / 2) * Real.sqrt (1 + (2 * a / T) ^ 2) := by
      have hsq : ‖w‖ ^ 2 = ((T / 2) * Real.sqrt (1 + (2 * a / T) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hw_norm_sq]
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    rw [hmul, Real.log_mul hT2_pos.ne' (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have him_exact : (stirlingLogGamma w).im =
      (a - 1 / 2) * (Real.pi / 2 - Real.arctan (2 * a / T)) +
        (T / 2) * (Real.log (T / 2) + (1 / 2 : ℝ) * Real.log (1 + (2 * a / T) ^ 2)) -
        T / 2 + (stirlingRemainder w).im := by
    have hlog_im : ((1 / 2 : ℂ) * Complex.log ((2 * Real.pi : ℝ) : ℂ)).im = 0 := by
      rw [← Complex.ofReal_log h2pi_pos.le]
      simp [Complex.mul_im]
    unfold stirlingLogGamma
    rw [Complex.add_im, Complex.sub_im, Complex.add_im, hlog_im, zero_add,
      Complex.mul_im, Complex.log_re, Complex.log_im, hnorm_log, harg]
    have hw_re : (w - 1 / 2).re = a - 1 / 2 := by simp [w]
    have hw_im : (w - 1 / 2).im = T / 2 := by simp [w]
    have hw_im' : w.im = T / 2 := by simp [w]
    have hdiv_eq : a / (T / 2) = 2 * a / T := by ring
    rw [hw_re, hw_im, hw_im', hdiv_eq]
  have hmain_id :
      (1 / Real.pi) * ((a - 1 / 2) * (Real.pi / 2) + (T / 2) * Real.log (T / 2) - T / 2) -
        (T / (2 * Real.pi)) * Real.log Real.pi =
      thetaMain T + (a - 1 / 2) / 2 := by
    have hlog_eq : Real.log (T / (2 * Real.pi * Real.exp 1)) =
        Real.log (T / 2) - Real.log Real.pi - 1 := by
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hdiv : T / (2 * Real.pi * Real.exp 1) = (T / 2) / (Real.pi * Real.exp 1) := by ring
      rw [hdiv, Real.log_div hT2_pos.ne' (mul_pos Real.pi_pos he_pos).ne',
        Real.log_mul Real.pi_pos.ne' he_pos.ne', Real.log_exp]
      ring
    dsimp only [thetaMain]
    rw [hlog_eq]
    field_simp [Real.pi_pos.ne']
    ring
  have hdiff :
      (1 / Real.pi) * (stirlingLogGamma w).im - (T / (2 * Real.pi)) * Real.log Real.pi -
        (thetaMain T + (a - 1 / 2) / 2) =
      (1 / Real.pi) * (-(a - 1 / 2) * Real.arctan (2 * a / T) +
        (T / 4) * Real.log (1 + (2 * a / T) ^ 2) + (stirlingRemainder w).im) := by
    rw [← hmain_id, him_exact]
    ring
  have harctan_le : |Real.arctan (2 * a / T)| ≤ 2 * a / T := by
    have hg_abs : ∀ u : ℝ, 0 ≤ u → Real.arctan u ≤ u := by
      intro u hu
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 u)
        (continuous_arctan.sub continuous_id).continuousOn
        (fun x _ ↦ ((Real.hasDerivAt_arctan' x).sub (hasDerivAt_id x)).hasDerivWithinAt)
        (fun x _ ↦ by
          have : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
          have : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
          linarith)
      have hle := hanti (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
      change Real.arctan u - u ≤ Real.arctan 0 - 0 at hle
      simp only [Real.arctan_zero, sub_zero] at hle
      linarith
    have hpos_arg : 0 ≤ 2 * a / T := by positivity
    rw [abs_of_nonneg (Real.arctan_nonneg.mpr hpos_arg)]
    exact hg_abs (2 * a / T) hpos_arg
  have hrem_bd : |(stirlingRemainder w).im| ≤ K / T := by
    have hst := norm_stirlingRemainder_strip_le (σ₁ := a) (σ₂ := a) (σ := a) (t := T / 2)
      (Set.left_mem_Icc.mpr le_rfl) hT2_ge1
    have him_le : |(stirlingRemainder w).im| ≤ ‖stirlingRemainder w‖ :=
      Complex.abs_im_le_norm _
    have hbound_eq : (4 * (max |a| |a|) ^ 2 + 5) / (12 * |T / 2|) = K / T := by
      rw [abs_of_pos hT2_pos]
      dsimp only [K]
      field_simp [hT_pos.ne']
      ring
    exact him_le.trans (hst.trans_eq hbound_eq)
  have hterm1 : |-(a - 1 / 2) * Real.arctan (2 * a / T)| ≤ (2 * |a - 1 / 2| * a) / T := by
    rw [abs_mul, abs_neg]
    calc
      |a - 1 / 2| * |Real.arctan (2 * a / T)| ≤ |a - 1 / 2| * (2 * a / T) :=
        mul_le_mul_of_nonneg_left harctan_le (abs_nonneg _)
      _ = (2 * |a - 1 / 2| * a) / T := by ring
  have hlog_err2 : |(T / 4) * Real.log (1 + (2 * a / T) ^ 2)| ≤ a ^ 2 / T := by
    have hnn : 0 ≤ (T / 4) * Real.log (1 + (2 * a / T) ^ 2) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith [sq_nonneg (2 * a / T)]))
    rw [abs_of_nonneg hnn]
    have h1 : Real.log (1 + (2 * a / T) ^ 2) ≤ (2 * a / T) ^ 2 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (2 * a / T) ^ 2)
      linarith
    calc
      (T / 4) * Real.log (1 + (2 * a / T) ^ 2) ≤ (T / 4) * (2 * a / T) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = a ^ 2 / T := by field_simp [hT_pos.ne']; ring
  rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have htri : |-(a - 1 / 2) * Real.arctan (2 * a / T) +
      (T / 4) * Real.log (1 + (2 * a / T) ^ 2) + (stirlingRemainder w).im| ≤
      (2 * |a - 1 / 2| * a + a ^ 2 + K) / T := by
    have h1 := abs_add_le (-(a - 1 / 2) * Real.arctan (2 * a / T) +
      (T / 4) * Real.log (1 + (2 * a / T) ^ 2)) (stirlingRemainder w).im
    have h2 := abs_add_le (-(a - 1 / 2) * Real.arctan (2 * a / T))
      ((T / 4) * Real.log (1 + (2 * a / T) ^ 2))
    linarith [hterm1, hlog_err2, hrem_bd, show (2 * |a - 1 / 2| * a) / T + a ^ 2 / T + K / T =
      (2 * |a - 1 / 2| * a + a ^ 2 + K) / T by ring]
  calc
    1 / Real.pi * |-(a - 1 / 2) * Real.arctan (2 * a / T) +
        (T / 4) * Real.log (1 + (2 * a / T) ^ 2) + (stirlingRemainder w).im|
        ≤ 1 / Real.pi * ((2 * |a - 1 / 2| * a + a ^ 2 + K) / T) :=
      mul_le_mul_of_nonneg_left htri (by positivity)
    _ ≤ C / T := by
      have h1 : (2 * |a - 1 / 2| * a + a ^ 2 + K) / Real.pi ≤ C := by
        dsimp only [C]; linarith
      calc
        1 / Real.pi * ((2 * |a - 1 / 2| * a + a ^ 2 + K) / T)
            = ((2 * |a - 1 / 2| * a + a ^ 2 + K) / Real.pi) / T := by ring
        _ ≤ C / T := div_le_div_of_nonneg_right h1 hT_pos.le

theorem gamma_quarter_im_sub_log_pi_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      |(1 / Real.pi) * (stirlingLogGamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im -
        (T / (2 * Real.pi)) * Real.log Real.pi - (thetaMain T - 1 / 8)| ≤ C / T := by
  obtain ⟨C, hC_pos, hbd⟩ := stirlingLogGamma_vertical_strip_im_asymptotic (1 / 4) (by norm_num)
  refine ⟨C, hC_pos, fun T hT ↦ ?_⟩
  have h := hbd T hT
  have hcast : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; ring
  have hconst : (1 / 4 - 1 / 2 : ℝ) / 2 = -1 / 8 := by norm_num
  rw [hcast, hconst] at h
  refine le_of_eq_of_le (congrArg abs ?_) h
  ring

theorem gamma_quarter_im_sub_log_pi_add_one_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      |(1 / Real.pi) * (stirlingLogGamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im -
        (T / (2 * Real.pi)) * Real.log Real.pi + 1 - (thetaMain T + 7 / 8)| ≤ C / T := by
  obtain ⟨C, hC_pos, hbd⟩ := gamma_quarter_im_sub_log_pi_asymptotic
  refine ⟨C, hC_pos, fun T hT ↦ ?_⟩
  have heq : (1 / Real.pi) * (stirlingLogGamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im -
      (T / (2 * Real.pi)) * Real.log Real.pi + 1 - (thetaMain T + 7 / 8) =
      (1 / Real.pi) * (stirlingLogGamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im -
        (T / (2 * Real.pi)) * Real.log Real.pi - (thetaMain T - 1 / 8) := by ring
  rw [heq]
  exact hbd T hT

theorem gamma_five_quarters_add_arg_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      |(1 / Real.pi) * (stirlingLogGamma ((5 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im -
        (T / (2 * Real.pi)) * Real.log Real.pi +
        (1 / Real.pi) * ((-1 / 2 : ℂ) + (T : ℂ) * I).arg - (thetaMain T + 7 / 8)| ≤ C / T := by
  obtain ⟨C₁, hC₁_pos, hbd⟩ := stirlingLogGamma_vertical_strip_im_asymptotic (5 / 4) (by norm_num)
  refine ⟨C₁ + 1 / (2 * Real.pi), by positivity, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have h1 := hbd T hT
  have hcast54 : ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) := by push_cast; ring
  have hconst38 : (5 / 4 - 1 / 2 : ℝ) / 2 = 3 / 8 := by norm_num
  rw [hcast54, hconst38] at h1
  have harg : ((-1 / 2 : ℂ) + (T : ℂ) * I).arg = Real.pi / 2 + Real.arctan (1 / (2 * T)) := by
    have h := arg_add_mul_I_of_pos (σ := -1 / 2) hT_pos
    have hcast_half : ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) := by push_cast; ring
    rw [hcast_half] at h
    rw [h, show (-1 / 2 : ℝ) / T = -(1 / (2 * T)) by ring, Real.arctan_neg]
    ring
  have harctan_bd : |(1 / Real.pi) * Real.arctan (1 / (2 * T))| ≤ (1 / (2 * Real.pi)) / T := by
    have hnn : 0 ≤ Real.arctan (1 / (2 * T)) := Real.arctan_nonneg.mpr (by positivity)
    have harc : Real.arctan (1 / (2 * T)) ≤ 1 / (2 * T) := by
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (1 / (2 * T)))
        (continuous_arctan.sub continuous_id).continuousOn
        (fun x _ ↦ ((Real.hasDerivAt_arctan' x).sub (hasDerivAt_id x)).hasDerivWithinAt)
        (fun x _ ↦ by
          have : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
          have : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
          linarith)
      have hle := hanti (Set.left_mem_Icc.mpr (by positivity))
        (Set.right_mem_Icc.mpr (by positivity)) (by positivity)
      change Real.arctan (1 / (2 * T)) - 1 / (2 * T) ≤ Real.arctan 0 - 0 at hle
      simp only [Real.arctan_zero, sub_zero] at hle
      linarith
    rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos), abs_of_nonneg hnn]
    calc
      1 / Real.pi * Real.arctan (1 / (2 * T)) ≤ 1 / Real.pi * (1 / (2 * T)) :=
        mul_le_mul_of_nonneg_left harc (by positivity)
      _ = (1 / (2 * Real.pi)) / T := by ring
  have hid : (1 / Real.pi) * (stirlingLogGamma ((5 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im -
      (T / (2 * Real.pi)) * Real.log Real.pi +
      (1 / Real.pi) * ((-1 / 2 : ℂ) + (T : ℂ) * I).arg - (thetaMain T + 7 / 8) =
      ((1 / Real.pi) * (stirlingLogGamma ((5 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im -
        (T / (2 * Real.pi)) * Real.log Real.pi - (thetaMain T + 3 / 8)) +
      (1 / Real.pi) * Real.arctan (1 / (2 * T)) := by
    rw [harg]
    field_simp [Real.pi_pos.ne']
    ring
  rw [hid]
  calc
    |((1 / Real.pi) * (stirlingLogGamma ((5 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im -
        (T / (2 * Real.pi)) * Real.log Real.pi - (thetaMain T + 3 / 8)) +
      (1 / Real.pi) * Real.arctan (1 / (2 * T))|
        ≤ |(1 / Real.pi) * (stirlingLogGamma ((5 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im -
            (T / (2 * Real.pi)) * Real.log Real.pi - (thetaMain T + 3 / 8)| +
          |(1 / Real.pi) * Real.arctan (1 / (2 * T))| := abs_add_le _ _
    _ ≤ C₁ / T + (1 / (2 * Real.pi)) / T := add_le_add h1 harctan_bd
    _ = (C₁ + 1 / (2 * Real.pi)) / T := by ring

private lemma riemannZeta_ofReal_re_neg {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    (riemannZeta (σ : ℂ)).re < 0 := by
  have hs0 : 0 < ((σ : ℂ)).re := by simpa using h0
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.one_re] at this
    linarith
  rw [riemannZeta_eq_eulerMaclaurin_of_re_pos hs0 hs1]
  have hdom_int : IntegrableOn (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ (-σ - 1)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (1 / 2)
  have h_int : IntegrableOn (fun u : ℝ ↦ (sawtooth u : ℂ) * (u : ℂ) ^ (-(σ : ℂ) - 1))
      (Set.Ioi 1) := by
    refine Integrable.mono' hdom_int ?_ ?_
    · have hmeas_saw : Measurable fun u : ℝ ↦ (sawtooth u : ℂ) :=
        Complex.continuous_ofReal.measurable.comp (measurable_fract.sub_const _)
      have hcont_pow : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-(σ : ℂ) - 1)) (Set.Ioi 1) :=
        Complex.continuous_ofReal.continuousOn.cpow_const fun u hu ↦
          Or.inl (by exact_mod_cast (lt_trans zero_lt_one hu))
      exact (hmeas_saw.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
        (hcont_pow.aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := lt_trans zero_lt_one hu
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.one_re]
      exact mul_le_mul (sawtooth_abs_le u) le_rfl (by positivity) (by positivity)
  have hmono : ∫ u in Set.Ioi (1 : ℝ), ‖(sawtooth u : ℂ) * (u : ℂ) ^ (-(σ : ℂ) - 1)‖ ≤
      ∫ u in Set.Ioi (1 : ℝ), (1 / 2 : ℝ) * u ^ (-σ - 1) := by
    refine setIntegral_mono_on h_int.norm hdom_int measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.one_re]
    exact mul_le_mul (sawtooth_abs_le u) le_rfl (by positivity) (by positivity)
  have heval : ∫ u in Set.Ioi (1 : ℝ), (1 / 2 : ℝ) * u ^ (-σ - 1) = (1 / 2) / σ := by
    rw [integral_const_mul]
    have hint_rpow : ∫ u in Set.Ioi (1 : ℝ), u ^ (-σ - 1) = 1 / σ := by
      have htend : Tendsto (fun R : ℝ ↦ ∫ u in (1 : ℝ)..R, u ^ (-σ - 1)) atTop
          (𝓝 (∫ u in Set.Ioi (1 : ℝ), u ^ (-σ - 1))) :=
        intervalIntegral_tendsto_integral_Ioi 1
          (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one) tendsto_id
      have hcalc : ∀ R : ℝ, 1 ≤ R →
          ∫ u in (1 : ℝ)..R, u ^ (-σ - 1) = (1 - R ^ (-σ)) / σ := by
        intro R hR
        rw [integral_rpow (Or.inr ⟨by linarith, fun h ↦ by
          rw [Set.uIcc_of_le hR] at h; linarith [h.1]⟩)]
        simp only [Real.one_rpow]
        have hexp : -σ - 1 + 1 = -σ := by ring
        rw [hexp]
        field_simp [h0.ne']
        ring
      have hlim : Tendsto (fun R : ℝ ↦ (1 - R ^ (-σ)) / σ) atTop (𝓝 (1 / σ)) := by
        have hr : Tendsto (fun R : ℝ ↦ R ^ (-σ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop h0
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hr).div_const σ
      exact tendsto_nhds_unique htend (hlim.congr' (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR; exact (hcalc R hR).symm))
    rw [hint_rpow]; ring
  have hint_bd : ‖(σ : ℂ) * ∫ u in Set.Ioi (1 : ℝ),
      (sawtooth u : ℂ) * (u : ℂ) ^ (-(σ : ℂ) - 1)‖ ≤ 1 / 2 := by
    have hnorm_int : ‖∫ u in Set.Ioi (1 : ℝ),
        (sawtooth u : ℂ) * (u : ℂ) ^ (-(σ : ℂ) - 1)‖ ≤ (1 / 2) / σ :=
      (norm_integral_le_integral_norm _).trans (hmono.trans_eq heval)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    calc
      σ * ‖∫ u in Set.Ioi (1 : ℝ), (sawtooth u : ℂ) * (u : ℂ) ^ (-(σ : ℂ) - 1)‖
          ≤ σ * ((1 / 2) / σ) := mul_le_mul_of_nonneg_left hnorm_int h0.le
      _ = 1 / 2 := by field_simp [h0.ne']
  have hterm_re : ((1 : ℂ) / ((σ : ℂ) - 1) + 1 / 2).re = 1 / (σ - 1) + 1 / 2 := by
    have heq : (1 : ℂ) / ((σ : ℂ) - 1) + 1 / 2 = (((1 / (σ - 1) + 1 / 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [heq, Complex.ofReal_re]
  have h1_lt : 1 / (σ - 1) < -1 := by
    rw [div_lt_iff_of_neg (by linarith)]
    linarith
  have hre_sub : -((σ : ℂ) * ∫ u in Set.Ioi (1 : ℝ),
      (sawtooth u : ℂ) * (u : ℂ) ^ (-(σ : ℂ) - 1)).re ≤ 1 / 2 := by
    have h := Complex.abs_re_le_norm ((σ : ℂ) * ∫ u in Set.Ioi (1 : ℝ),
      (sawtooth u : ℂ) * (u : ℂ) ^ (-(σ : ℂ) - 1))
    linarith [(neg_le_abs _).trans h, hint_bd]
  rw [Complex.sub_re, hterm_re]
  linarith

theorem xi_ne_zero_ofReal (x : ℝ) : xi (x : ℂ) ≠ 0 := by
  rcases le_or_gt x 0 with hx0 | hx0
  · exact xi_ne_zero_of_re_nonpos (by simpa using hx0)
  · rcases le_or_gt 1 x with hx1 | hx1
    · exact xi_ne_zero_of_one_le_re (by simpa using hx1)
    · intro hzero
      have hcrit := (xi_eq_zero_iff).mp hzero
      have hre := riemannZeta_ofReal_re_neg hx0 hx1
      rw [hcrit.1, Complex.zero_re] at hre
      exact lt_irrefl 0 hre

private lemma extract_zeros_from_finset (U : Set ℂ) (K : Set ℂ)
    (Z : Finset ℂ) (hZK : (Z : Set ℂ) ⊆ K) (n : ℕ) :
    ∀ (f : ℂ → ℂ), AnalyticOnNhd ℂ f U →
      (∀ ρ ∈ K, f ρ = 0 → ρ ∈ Z) →
      (∀ ρ ∈ Z, ρ ∈ U ∧ analyticOrderAt f ρ ≠ ⊤) →
      (∑ ρ ∈ Z, analyticOrderNatAt f ρ) = n →
      ∃ (zs : List ℂ) (g : ℂ → ℂ),
        (∀ ρ ∈ zs, ρ ∈ K ∧ f ρ = 0) ∧
        zs.length = n ∧
        AnalyticOnNhd ℂ g U ∧
        (∀ ρ ∈ K, g ρ ≠ 0) ∧
        (∀ z : ℂ, f z = (zs.map (fun ρ ↦ z - ρ)).prod * g z) := by
  classical
  induction n with
  | zero =>
    intro f hf hKZ _ hsum
    refine ⟨[], f, fun _ h ↦ by simp at h, rfl, hf, fun ρ hρK h0 ↦ ?_, fun z ↦ by simp⟩
    have hρZ : ρ ∈ Z := hKZ ρ hρK h0
    have hord0 : analyticOrderNatAt f ρ = 0 := by
      have hle : analyticOrderNatAt f ρ ≤ ∑ u ∈ Z, analyticOrderNatAt f u :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hρZ
      omega
    have htop := (by assumption : ∀ u ∈ Z, u ∈ U ∧ analyticOrderAt f u ≠ ⊤) ρ hρZ
    have hord_eq0 : analyticOrderAt f ρ = 0 := by
      rw [← Nat.cast_analyticOrderNatAt htop.2, hord0]; rfl
    exact ((hf ρ htop.1).analyticOrderAt_eq_zero.mp hord_eq0) h0
  | succ n ih =>
    intro f hf hKZ hU hsum
    have hpos_sum : 0 < ∑ ρ ∈ Z, analyticOrderNatAt f ρ := by omega
    obtain ⟨a, haZ, ha_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_sum.ne'
    have haK : a ∈ K := hZK haZ
    have ha0 : f a = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero ha_pos
    let g₁ : ℂ → ℂ := dslope f a
    have hg₁_an : AnalyticOnNhd ℂ g₁ U := hf.dslope a
    have hfac : ∀ z : ℂ, f z = (z - a) * g₁ z := fun z ↦ by
      simpa [smul_eq_mul] using (sub_smul_dslope_of_zero ha0 z).symm
    have hg₁_KZ : ∀ ρ ∈ K, g₁ ρ = 0 → ρ ∈ Z := fun ρ hρK h0 ↦
      hKZ ρ hρK (by rw [hfac ρ, h0, mul_zero])
    have hg₁_ord_all : ∀ ρ ∈ Z,
        ρ ∈ U ∧ analyticOrderAt g₁ ρ ≠ ⊤ ∧
          (ρ = a → analyticOrderNatAt f ρ = analyticOrderNatAt g₁ ρ + 1) ∧
          (ρ ≠ a → analyticOrderNatAt f ρ = analyticOrderNatAt g₁ ρ) := by
      intro ρ hρZ
      obtain ⟨hρU, htop⟩ := hU ρ hρZ
      have hlin_an : AnalyticAt ℂ (fun z : ℂ ↦ z - a) ρ := by fun_prop
      have hg₁_at : AnalyticAt ℂ g₁ ρ := hg₁_an ρ hρU
      have hfeq : f = (fun z : ℂ ↦ z - a) * g₁ := funext hfac
      have hord_mul : analyticOrderAt f ρ =
          analyticOrderAt (fun z : ℂ ↦ z - a) ρ + analyticOrderAt g₁ ρ := by
        rw [hfeq]; exact analyticOrderAt_mul hlin_an hg₁_at
      have hg₁_top : analyticOrderAt g₁ ρ ≠ ⊤ := by
        intro h
        rw [h, add_top] at hord_mul
        exact htop hord_mul
      refine ⟨hρU, hg₁_top, fun hEq ↦ ?_, fun hNe ↦ ?_⟩
      · subst hEq
        have hlin_ord : analyticOrderAt (fun z : ℂ ↦ z - ρ) ρ = 1 := by
          have h1 : AnalyticAt ℂ (fun z : ℂ ↦ z - ρ) ρ := by fun_prop
          exact h1.analyticOrderAt_eq_natCast.mpr
            ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
              Filter.Eventually.of_forall fun z ↦ by simp⟩
        rw [hlin_ord] at hord_mul
        have hcast : ((analyticOrderNatAt f ρ : ℕ) : ℕ∞) =
            ((analyticOrderNatAt g₁ ρ + 1 : ℕ) : ℕ∞) := by
          push_cast
          rw [Nat.cast_analyticOrderNatAt htop, Nat.cast_analyticOrderNatAt hg₁_top, hord_mul, add_comm]
        exact Nat.cast_injective hcast
      · have hlin_ord : analyticOrderAt (fun z : ℂ ↦ z - a) ρ = 0 :=
          hlin_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hNe)
        rw [hlin_ord, zero_add] at hord_mul
        have hcast : ((analyticOrderNatAt f ρ : ℕ) : ℕ∞) = ((analyticOrderNatAt g₁ ρ : ℕ) : ℕ∞) := by
          rw [Nat.cast_analyticOrderNatAt htop, Nat.cast_analyticOrderNatAt hg₁_top, hord_mul]
        exact Nat.cast_injective hcast
    have hg₁_sum : ∑ ρ ∈ Z, analyticOrderNatAt g₁ ρ = n := by
      have hsplit : ∑ ρ ∈ Z, analyticOrderNatAt f ρ =
          ∑ ρ ∈ Z, (analyticOrderNatAt g₁ ρ + if ρ = a then 1 else 0) := by
        refine Finset.sum_congr rfl fun ρ hρZ ↦ ?_
        split_ifs with hEq
        · rw [(hg₁_ord_all ρ hρZ).2.2.1 hEq]
        · rw [(hg₁_ord_all ρ hρZ).2.2.2 hEq, add_zero]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsplit
      split_ifs at hsplit
      omega
    obtain ⟨zs', g, hzs'_prop, hzs'_len, hg_an, hg_ne, hprod'⟩ :=
      ih g₁ hg₁_an hg₁_KZ (fun ρ hρZ ↦ ⟨(hg₁_ord_all ρ hρZ).1, (hg₁_ord_all ρ hρZ).2.1⟩) hg₁_sum
    refine ⟨a :: zs', g, fun ρ hρ ↦ ?_, by simp [hzs'_len], hg_an, hg_ne, fun z ↦ ?_⟩
    · rcases List.mem_cons.mp hρ with rfl | hmem
      · exact ⟨haK, ha0⟩
      · obtain ⟨hK, hg10⟩ := hzs'_prop ρ hmem
        exact ⟨hK, by rw [hfac ρ, hg10, mul_zero]⟩
    · rw [List.map_cons, List.prod_cons, hfac z, hprod' z]
      ring

private lemma continuousOn_one_div_horiz (y₀ : ℝ) (ρ : ℂ) (hne : y₀ - ρ.im ≠ 0) (s : Set ℝ) :
    ContinuousOn (fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) + (y₀ : ℂ) * I - ρ)) s := by
  have hden : Continuous fun x : ℝ ↦ (x : ℂ) + (y₀ : ℂ) * I - ρ :=
    (Complex.continuous_ofReal.add continuous_const).sub continuous_const
  have hne' : ∀ x : ℝ, (x : ℂ) + (y₀ : ℂ) * I - ρ ≠ 0 := fun x h0 ↦ by
    have := congrArg Complex.im (sub_eq_zero.mp h0)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add] at this
    exact hne (sub_eq_zero.mpr this)
  exact (continuous_const.div hden hne').continuousOn

private lemma continuousOn_one_div_vert (x₀ : ℝ) (ρ : ℂ) (hne : x₀ - ρ.re ≠ 0) (s : Set ℝ) :
    ContinuousOn (fun y : ℝ ↦ (1 : ℂ) / ((x₀ : ℂ) + (y : ℂ) * I - ρ)) s := by
  have hden : Continuous fun y : ℝ ↦ (x₀ : ℂ) + (y : ℂ) * I - ρ :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
  have hne' : ∀ y : ℝ, (x₀ : ℂ) + (y : ℂ) * I - ρ ≠ 0 := fun y h0 ↦ by
    have := congrArg Complex.re (sub_eq_zero.mp h0)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at this
    exact hne (sub_eq_zero.mpr this)
  exact (continuous_const.div hden hne').continuousOn

private noncomputable def rectEdgeHorizAnti (y₀ : ℝ) (u : ℝ) : ℂ :=
  ((1 / 2 * Real.log (u ^ 2 + y₀ ^ 2) : ℝ) : ℂ) - I * ((Real.arctan (u / y₀) : ℝ) : ℂ)

private noncomputable def rectEdgeVertAnti (u₀ : ℝ) (v : ℝ) : ℂ :=
  ((1 / 2 * Real.log (u₀ ^ 2 + v ^ 2) : ℝ) : ℂ) + I * ((Real.arctan (v / u₀) : ℝ) : ℂ)

private lemma hasDerivAt_rectEdgeHorizAnti {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (u : ℝ) :
    HasDerivAt (rectEdgeHorizAnti y₀) (1 / ((u : ℂ) + (y₀ : ℂ) * I)) u := by
  have hden_pos : 0 < u ^ 2 + y₀ ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (t ^ 2 + y₀ ^ 2))
      (u / (u ^ 2 + y₀ ^ 2)) u := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y₀ ^ 2) (2 * u) u := by
      simpa using ((hasDerivAt_pow 2 u).add_const (y₀ ^ 2))
    have hlog := hsq.log hden_pos.ne'
    exact (hlog.const_mul (1 / 2 : ℝ)).congr_deriv (by
      field_simp [hden_pos.ne'])
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / y₀)) (y₀ / (u ^ 2 + y₀ ^ 2)) u := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / y₀) (1 / y₀) u := by
      simpa using (hasDerivAt_id u).div_const y₀
    have harc := (Real.hasDerivAt_arctan (u / y₀)).comp u hdiv
    refine harc.congr_deriv ?_
    field_simp [hy₀, hden_pos.ne']
    ring
  have hc : HasDerivAt (rectEdgeHorizAnti y₀)
      (((u / (u ^ 2 + y₀ ^ 2) : ℝ) : ℂ) - I * ((y₀ / (u ^ 2 + y₀ ^ 2) : ℝ) : ℂ)) u :=
    (h1.ofReal_comp).sub ((h2.ofReal_comp).const_mul I)
  refine hc.congr_deriv ?_
  have hden_c : ((u : ℂ) + (y₀ : ℂ) * I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hy₀ this
  have hden2_c : ((u : ℂ) ^ 2 + (y₀ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden_pos.ne'
  push_cast
  field_simp [hden_c, hden2_c]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma hasDerivAt_rectEdgeVertAnti {u₀ : ℝ} (hu₀ : u₀ ≠ 0) (v : ℝ) :
    HasDerivAt (rectEdgeVertAnti u₀) (I / ((u₀ : ℂ) + (v : ℂ) * I)) v := by
  have hden_pos : 0 < u₀ ^ 2 + v ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (u₀ ^ 2 + t ^ 2))
      (v / (u₀ ^ 2 + v ^ 2)) v := by
    have hsq : HasDerivAt (fun t : ℝ ↦ u₀ ^ 2 + t ^ 2) (2 * v) v := by
      simpa using ((hasDerivAt_pow 2 v).const_add (u₀ ^ 2))
    have hlog := hsq.log hden_pos.ne'
    exact (hlog.const_mul (1 / 2 : ℝ)).congr_deriv (by
      field_simp [hden_pos.ne'])
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / u₀)) (u₀ / (u₀ ^ 2 + v ^ 2)) v := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / u₀) (1 / u₀) v := by
      simpa using (hasDerivAt_id v).div_const u₀
    have harc := (Real.hasDerivAt_arctan (v / u₀)).comp v hdiv
    refine harc.congr_deriv ?_
    field_simp [hu₀, hden_pos.ne']
  have hc : HasDerivAt (rectEdgeVertAnti u₀)
      (((v / (u₀ ^ 2 + v ^ 2) : ℝ) : ℂ) + I * ((u₀ / (u₀ ^ 2 + v ^ 2) : ℝ) : ℂ)) v :=
    (h1.ofReal_comp).add ((h2.ofReal_comp).const_mul I)
  refine hc.congr_deriv ?_
  have hden_c : ((u₀ : ℂ) + (v : ℂ) * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hu₀ this
  have hden2_c : ((u₀ : ℂ) ^ 2 + (v : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden_pos.ne'
  push_cast
  field_simp [hden_c, hden2_c]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma arctan_div_add_arctan_div_inv {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.arctan (p / q) + Real.arctan (q / p) = Real.pi / 2 := by
  have h := Real.arctan_inv_of_pos (div_pos hq hp)
  rw [inv_div] at h
  linarith

private lemma integral_boundary_rect_inv_sub {a b c d : ℝ} {ρ : ℂ}
    (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im) (hd : ρ.im < d) :
    (∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ)) -
      (∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ)) +
      I * (∫ y in c..d, (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ)) -
      I * (∫ y in c..d, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ)) =
      2 * Real.pi * I := by
  let x₀ := ρ.re
  let y₀ := ρ.im
  have hc_ne : c - y₀ ≠ 0 := sub_ne_zero.mpr hc.ne
  have hd_ne : d - y₀ ≠ 0 := sub_ne_zero.mpr hd.ne'
  have ha_ne : a - x₀ ≠ 0 := sub_ne_zero.mpr ha.ne
  have hb_ne : b - x₀ ≠ 0 := sub_ne_zero.mpr hb.ne'
  have heval_bot : ∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ) =
      rectEdgeHorizAnti (c - y₀) (b - x₀) - rectEdgeHorizAnti (c - y₀) (a - x₀) := by
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ rectEdgeHorizAnti (c - y₀) (t - x₀))
          ((1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ)) x := by
      intro x _
      have hsub : HasDerivAt (fun t : ℝ ↦ t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
      have hc' := (hasDerivAt_rectEdgeHorizAnti hc_ne (x - x₀)).scomp x hsub
      refine hc'.congr_deriv ?_
      have hz_eq : ((x - x₀ : ℝ) : ℂ) + ((c - y₀ : ℝ) : ℂ) * I =
          (x : ℂ) + (c : ℂ) * I - ρ := by
        apply Complex.ext <;> simp [x₀, y₀]
      rw [one_smul, hz_eq]
    have hcont : ContinuousOn (fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ))
        (Set.uIcc a b) :=
      continuousOn_one_div_horiz c ρ hc_ne (Set.uIcc a b)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have heval_top : ∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ) =
      rectEdgeHorizAnti (d - y₀) (b - x₀) - rectEdgeHorizAnti (d - y₀) (a - x₀) := by
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ rectEdgeHorizAnti (d - y₀) (t - x₀))
          ((1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ)) x := by
      intro x _
      have hsub : HasDerivAt (fun t : ℝ ↦ t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
      have hc' := (hasDerivAt_rectEdgeHorizAnti hd_ne (x - x₀)).scomp x hsub
      refine hc'.congr_deriv ?_
      have hz_eq : ((x - x₀ : ℝ) : ℂ) + ((d - y₀ : ℝ) : ℂ) * I =
          (x : ℂ) + (d : ℂ) * I - ρ := by
        apply Complex.ext <;> simp [x₀, y₀]
      rw [one_smul, hz_eq]
    have hcont : ContinuousOn (fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ))
        (Set.uIcc a b) :=
      continuousOn_one_div_horiz d ρ hd_ne (Set.uIcc a b)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have heval_right : I * ∫ y in c..d, (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ) =
      rectEdgeVertAnti (b - x₀) (d - y₀) - rectEdgeVertAnti (b - x₀) (c - y₀) := by
    have hderiv : ∀ y ∈ Set.uIcc c d,
        HasDerivAt (fun t : ℝ ↦ rectEdgeVertAnti (b - x₀) (t - y₀))
          (I * ((1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ))) y := by
      intro y _
      have hsub : HasDerivAt (fun t : ℝ ↦ t - y₀) 1 y := (hasDerivAt_id y).sub_const y₀
      have hc' := (hasDerivAt_rectEdgeVertAnti hb_ne (y - y₀)).scomp y hsub
      refine hc'.congr_deriv ?_
      have hz_eq : ((b - x₀ : ℝ) : ℂ) + ((y - y₀ : ℝ) : ℂ) * I =
          (b : ℂ) + (y : ℂ) * I - ρ := by
        apply Complex.ext <;> simp [x₀, y₀]
      rw [one_smul, hz_eq, mul_one_div]
    have hcont : ContinuousOn (fun y : ℝ ↦ I * ((1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ)))
        (Set.uIcc c d) :=
      continuousOn_const.mul (continuousOn_one_div_vert b ρ hb_ne (Set.uIcc c d))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rwa [intervalIntegral.integral_const_mul] at hint
  have heval_left : I * ∫ y in c..d, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ) =
      rectEdgeVertAnti (a - x₀) (d - y₀) - rectEdgeVertAnti (a - x₀) (c - y₀) := by
    have hderiv : ∀ y ∈ Set.uIcc c d,
        HasDerivAt (fun t : ℝ ↦ rectEdgeVertAnti (a - x₀) (t - y₀))
          (I * ((1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ))) y := by
      intro y _
      have hsub : HasDerivAt (fun t : ℝ ↦ t - y₀) 1 y := (hasDerivAt_id y).sub_const y₀
      have hc' := (hasDerivAt_rectEdgeVertAnti ha_ne (y - y₀)).scomp y hsub
      refine hc'.congr_deriv ?_
      have hz_eq : ((a - x₀ : ℝ) : ℂ) + ((y - y₀ : ℝ) : ℂ) * I =
          (a : ℂ) + (y : ℂ) * I - ρ := by
        apply Complex.ext <;> simp [x₀, y₀]
      rw [one_smul, hz_eq, mul_one_div]
    have hcont : ContinuousOn (fun y : ℝ ↦ I * ((1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ)))
        (Set.uIcc c d) :=
      continuousOn_const.mul (continuousOn_one_div_vert a ρ ha_ne (Set.uIcc c d))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rwa [intervalIntegral.integral_const_mul] at hint
  rw [heval_bot, heval_top, heval_right, heval_left]
  unfold rectEdgeHorizAnti rectEdgeVertAnti
  have hreal_sq : ∀ p q : ℝ, p ^ 2 + q ^ 2 = q ^ 2 + p ^ 2 := fun p q ↦ add_comm _ _
  have hc1 : Real.arctan ((b - x₀) / (y₀ - c)) + Real.arctan ((y₀ - c) / (b - x₀)) = Real.pi / 2 :=
    arctan_div_add_arctan_div_inv (sub_pos.mpr hb) (sub_pos.mpr hc)
  have hc2 : Real.arctan ((d - y₀) / (b - x₀)) + Real.arctan ((b - x₀) / (d - y₀)) = Real.pi / 2 :=
    arctan_div_add_arctan_div_inv (sub_pos.mpr hd) (sub_pos.mpr hb)
  have hc3 : Real.arctan ((x₀ - a) / (d - y₀)) + Real.arctan ((d - y₀) / (x₀ - a)) = Real.pi / 2 :=
    arctan_div_add_arctan_div_inv (sub_pos.mpr ha) (sub_pos.mpr hd)
  have hc4 : Real.arctan ((y₀ - c) / (x₀ - a)) + Real.arctan ((x₀ - a) / (y₀ - c)) = Real.pi / 2 :=
    arctan_div_add_arctan_div_inv (sub_pos.mpr hc) (sub_pos.mpr ha)
  have harc_sum :
      -Real.arctan ((b - x₀) / (c - y₀)) + Real.arctan ((a - x₀) / (c - y₀)) +
        Real.arctan ((b - x₀) / (d - y₀)) - Real.arctan ((a - x₀) / (d - y₀)) +
        Real.arctan ((d - y₀) / (b - x₀)) - Real.arctan ((c - y₀) / (b - x₀)) -
        Real.arctan ((d - y₀) / (a - x₀)) + Real.arctan ((c - y₀) / (a - x₀)) =
      2 * Real.pi := by
    rw [show c - y₀ = -(y₀ - c) by ring, show a - x₀ = -(x₀ - a) by ring]
    simp only [div_neg, neg_div, neg_neg, Real.arctan_neg]
    linarith [hc1, hc2, hc3, hc4]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, mul_zero, mul_one, sub_zero, add_zero]
    rw [hreal_sq (b - x₀) (d - y₀), hreal_sq (b - x₀) (c - y₀),
      hreal_sq (a - x₀) (d - y₀), hreal_sq (a - x₀) (c - y₀)]
    ring
  · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.re_ofNat, Complex.im_ofNat,
      one_mul, mul_zero, add_zero, mul_one, zero_add, sub_zero, zero_mul]
    linarith [harc_sum]

private lemma continuousOn_list_sum_inv_sub (s : Set ℝ) (l : List ℂ) (p : ℝ → ℂ)
    (hp : ContinuousOn p s) (hp_ne : ∀ t ∈ s, ∀ r ∈ l, p t ≠ r) :
    ContinuousOn (fun t : ℝ ↦ (l.map (fun r ↦ (1 : ℂ) / (p t - r))).sum) s := by
  induction l with
  | nil => simp; exact continuousOn_const
  | cons r l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (continuousOn_const.div (hp.sub continuousOn_const) fun t ht h0 ↦
      hp_ne t ht r List.mem_cons_self (sub_eq_zero.mp h0)).add
      (ih fun t ht r' hr' ↦ hp_ne t ht r' (List.mem_cons_of_mem _ hr'))

theorem argument_principle_rect_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (Z : Finset ℂ) (hZ_int : ∀ ρ ∈ Z, ρ.re ∈ Set.Ioo a b ∧ ρ.im ∈ Set.Ioo c d)
    (hZ_all : ∀ w ∈ Set.Icc a b ×ℂ Set.Icc c d, f w = 0 → w ∈ Z) :
    (∫ x in a..b, deriv f ((x : ℂ) + (c : ℂ) * I) / f ((x : ℂ) + (c : ℂ) * I)) -
      (∫ x in a..b, deriv f ((x : ℂ) + (d : ℂ) * I) / f ((x : ℂ) + (d : ℂ) * I)) +
      I * (∫ y in c..d, deriv f ((b : ℂ) + (y : ℂ) * I) / f ((b : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in c..d, deriv f ((a : ℂ) + (y : ℂ) * I) / f ((a : ℂ) + (y : ℂ) * I)) =
      2 * Real.pi * I * ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) := by
  let K : Set ℂ := Set.Icc a b ×ℂ Set.Icc c d
  have hZK : (Z : Set ℂ) ⊆ K := fun ρ hρ ↦ by
    have hi := hZ_int ρ hρ
    exact ⟨Set.Ioo_subset_Icc_self hi.1, Set.Ioo_subset_Icc_self hi.2⟩
  have hf_ne : f ≠ 0 := by
    intro h0
    have ha_mem : (a : ℂ) + (c : ℂ) * I ∈ K :=
      ⟨by simp [hab.le], by simp [hcd.le]⟩
    have hz : f ((a : ℂ) + (c : ℂ) * I) = 0 := by simp [h0]
    have hin := hZ_int _ (hZ_all _ ha_mem hz)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, Complex.ofReal_im, mul_one, sub_zero, add_zero, Set.mem_Ioo] at hin
    exact lt_irrefl a hin.1.1
  have hf_an : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hU_ord : ∀ ρ ∈ Z, ρ ∈ (Set.univ : Set ℂ) ∧ analyticOrderAt f ρ ≠ ⊤ := by
    obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hf_ne
    intro ρ _
    refine ⟨Set.mem_univ ρ, hf_an.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ w₀) (Set.mem_univ ρ) ?_⟩
    rw [(hf_an w₀ (Set.mem_univ w₀)).analyticOrderAt_eq_zero.mpr hw₀]
    simp
  obtain ⟨zs, g, hzs_prop, hzs_len, hg_an, hg_ne, hprod⟩ :=
    extract_zeros_from_finset Set.univ K Z hZK (∑ ρ ∈ Z, analyticOrderNatAt f ρ) f hf_an
      hZ_all hU_ord rfl
  have hg_diff : Differentiable ℂ g := fun w ↦ (hg_an w (Set.mem_univ w)).differentiableAt
  have hK_eq : Set.uIcc a b ×ℂ Set.uIcc c d = K := by
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le]
  have hg_ld_diff : DifferentiableOn ℂ (fun w : ℂ ↦ deriv g w / g w) K := by
    intro w hw
    have hg_deriv_diff : DifferentiableAt ℂ (deriv g) w :=
      ((hg_an w (Set.mem_univ w)).deriv).differentiableAt
    exact (hg_deriv_diff.div (hg_diff w) (hg_ne w hw)).differentiableWithinAt
  have hg_rect_zero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun w ↦ deriv g w / g w) ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I)
    (by simpa [hK_eq] using hg_ld_diff)
  have hrect_g :
      (∫ x in a..b, deriv g ((x : ℂ) + (c : ℂ) * I) / g ((x : ℂ) + (c : ℂ) * I)) -
        (∫ x in a..b, deriv g ((x : ℂ) + (d : ℂ) * I) / g ((x : ℂ) + (d : ℂ) * I)) +
        I * (∫ y in c..d, deriv g ((b : ℂ) + (y : ℂ) * I) / g ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y in c..d, deriv g ((a : ℂ) + (y : ℂ) * I) / g ((a : ℂ) + (y : ℂ) * I)) = 0 := by
    simpa [smul_eq_mul] using hg_rect_zero
  have hld_split : ∀ w : ℂ, (∀ ρ ∈ zs, w ≠ ρ) → g w ≠ 0 →
      deriv f w / f w = (zs.map (fun ρ ↦ (1 : ℂ) / (w - ρ))).sum + deriv g w / g w := by
    intro w hw_ne hgw
    have hf_eq : f = fun z ↦ (zs.map (fun ρ ↦ z - ρ)).prod * g z := funext hprod
    have hP_ld : ∀ (l : List ℂ), (∀ ρ ∈ l, w ≠ ρ) →
        HasDerivAt (fun z : ℂ ↦ (l.map (fun ρ ↦ z - ρ)).prod)
          ((l.map (fun ρ ↦ w - ρ)).prod * (l.map (fun ρ ↦ (1 : ℂ) / (w - ρ))).sum) w ∧
          (l.map (fun ρ ↦ w - ρ)).prod ≠ 0 := by
      intro l hl
      induction l with
      | nil =>
        simp only [List.map_nil, List.prod_nil, List.sum_nil, mul_zero, ne_eq, one_ne_zero,
          not_false_eq_true, and_true]
        exact hasDerivAt_const w (1 : ℂ)
      | cons ρ l ih =>
        obtain ⟨ih_d, ih_ne⟩ := ih fun r hr ↦ hl r (List.mem_cons_of_mem ρ hr)
        have hwρ : w - ρ ≠ 0 := sub_ne_zero.mpr (hl ρ (List.mem_cons_self))
        have hd1 : HasDerivAt (fun z : ℂ ↦ z - ρ) 1 w := (hasDerivAt_id w).sub_const ρ
        have hmul := hd1.mul ih_d
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        refine ⟨hmul.congr_deriv ?_, mul_ne_zero hwρ ih_ne⟩
        field_simp [hwρ, ih_ne]
    obtain ⟨hPd, hPne⟩ := hP_ld zs hw_ne
    have hfg := hPd.mul (hg_diff w).hasDerivAt
    have hf_deriv : deriv f w =
        ((zs.map (fun ρ ↦ w - ρ)).prod * (zs.map (fun ρ ↦ (1 : ℂ) / (w - ρ))).sum) * g w +
          (zs.map (fun ρ ↦ w - ρ)).prod * deriv g w := by
      rw [hf_eq]
      exact hfg.deriv
    rw [hf_deriv, hprod w]
    field_simp [hPne, hgw]
  have hzs_int : ∀ ρ ∈ zs, ρ.re ∈ Set.Ioo a b ∧ ρ.im ∈ Set.Ioo c d := by
    intro ρ hρ
    obtain ⟨hK, hf0⟩ := hzs_prop ρ hρ
    exact hZ_int ρ (hZ_all ρ hK hf0)
  have hzs_avoid : ∀ w : ℂ, ¬ (w.re ∈ Set.Ioo a b ∧ w.im ∈ Set.Ioo c d) →
      ∀ ρ ∈ zs, w ≠ ρ := by
    intro w hw ρ hρ heq
    subst heq
    exact hw (hzs_int w hρ)
  have hbot_avoid : ∀ x ∈ Set.uIcc a b, ∀ ρ ∈ zs, (x : ℂ) + (c : ℂ) * I ≠ ρ := by
    intro x _ ρ hρ
    exact hzs_avoid _ (fun h ↦ by simp at h) ρ hρ
  have htop_avoid : ∀ x ∈ Set.uIcc a b, ∀ ρ ∈ zs, (x : ℂ) + (d : ℂ) * I ≠ ρ := by
    intro x _ ρ hρ
    exact hzs_avoid _ (fun h ↦ by simp at h) ρ hρ
  have hright_avoid : ∀ y ∈ Set.uIcc c d, ∀ ρ ∈ zs, (b : ℂ) + (y : ℂ) * I ≠ ρ := by
    intro y _ ρ hρ
    exact hzs_avoid _ (fun h ↦ by simp at h) ρ hρ
  have hleft_avoid : ∀ y ∈ Set.uIcc c d, ∀ ρ ∈ zs, (a : ℂ) + (y : ℂ) * I ≠ ρ := by
    intro y _ ρ hρ
    exact hzs_avoid _ (fun h ↦ by simp at h) ρ hρ
  have hbot_ne_g : ∀ x ∈ Set.uIcc a b, g ((x : ℂ) + (c : ℂ) * I) ≠ 0 := by
    intro x hx
    apply hg_ne
    rw [Set.uIcc_of_le hab.le] at hx
    exact ⟨by simpa using hx, by simpa using hcd.le⟩
  have htop_ne_g : ∀ x ∈ Set.uIcc a b, g ((x : ℂ) + (d : ℂ) * I) ≠ 0 := by
    intro x hx
    apply hg_ne
    rw [Set.uIcc_of_le hab.le] at hx
    exact ⟨by simpa using hx, by simpa using hcd.le⟩
  have hright_ne_g : ∀ y ∈ Set.uIcc c d, g ((b : ℂ) + (y : ℂ) * I) ≠ 0 := by
    intro y hy
    apply hg_ne
    rw [Set.uIcc_of_le hcd.le] at hy
    exact ⟨by simpa using hab.le, by simpa using hy⟩
  have hleft_ne_g : ∀ y ∈ Set.uIcc c d, g ((a : ℂ) + (y : ℂ) * I) ≠ 0 := by
    intro y hy
    apply hg_ne
    rw [Set.uIcc_of_le hcd.le] at hy
    exact ⟨by simpa using hab.le, by simpa using hy⟩
  have hsum_rect : ∀ (l : List ℂ), (∀ ρ ∈ l, ρ.re ∈ Set.Ioo a b ∧ ρ.im ∈ Set.Ioo c d) →
      (∫ x in a..b, (l.map (fun ρ ↦ (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ))).sum) -
        (∫ x in a..b, (l.map (fun ρ ↦ (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ))).sum) +
        I * (∫ y in c..d, (l.map (fun ρ ↦ (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ))).sum) -
        I * (∫ y in c..d, (l.map (fun ρ ↦ (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ))).sum) =
        2 * Real.pi * I * (l.length : ℂ) := by
    intro l hl
    induction l with
    | nil => simp
    | cons ρ l ih =>
      have hρ := hl ρ (List.mem_cons_self)
      have ihl := ih fun r hr ↦ hl r (List.mem_cons_of_mem ρ hr)
      have hc_term : ContinuousOn (fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ))
          (Set.uIcc a b) :=
        continuousOn_one_div_horiz c ρ (sub_ne_zero.mpr hρ.2.1.ne) (Set.uIcc a b)
      have hd_term : ContinuousOn (fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ))
          (Set.uIcc a b) :=
        continuousOn_one_div_horiz d ρ (sub_ne_zero.mpr hρ.2.2.ne') (Set.uIcc a b)
      have hb_term : ContinuousOn (fun y : ℝ ↦ (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ))
          (Set.uIcc c d) :=
        continuousOn_one_div_vert b ρ (sub_ne_zero.mpr hρ.1.2.ne') (Set.uIcc c d)
      have ha_term : ContinuousOn (fun y : ℝ ↦ (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ))
          (Set.uIcc c d) :=
        continuousOn_one_div_vert a ρ (sub_ne_zero.mpr hρ.1.1.ne) (Set.uIcc c d)
      have hlist_cont : ∀ (s : Set ℝ) (m : List ℂ) (g1 : ℂ → ℝ → ℂ),
          (∀ r ∈ m, ContinuousOn (fun t : ℝ ↦ (1 : ℂ) / (g1 r t)) s) →
          ContinuousOn (fun t : ℝ ↦ (m.map (fun r ↦ (1 : ℂ) / (g1 r t))).sum) s := by
        intro s m g1 hg1
        induction m with
        | nil => simp; exact continuousOn_const
        | cons r' l' ihl' =>
          simp only [List.map_cons, List.sum_cons]
          exact (hg1 r' List.mem_cons_self).add
            (ihl' fun u hu ↦ hg1 u (List.mem_cons_of_mem r' hu))
      have hcl_bot : ContinuousOn (fun x : ℝ ↦
          (l.map (fun r ↦ (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - r))).sum) (Set.uIcc a b) :=
        hlist_cont (Set.uIcc a b) l (fun r x ↦ (x : ℂ) + (c : ℂ) * I - r) fun r hr ↦
          continuousOn_one_div_horiz c r (sub_ne_zero.mpr (hl r (List.mem_cons_of_mem ρ hr)).2.1.ne)
            (Set.uIcc a b)
      have hcl_top : ContinuousOn (fun x : ℝ ↦
          (l.map (fun r ↦ (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - r))).sum) (Set.uIcc a b) :=
        hlist_cont (Set.uIcc a b) l (fun r x ↦ (x : ℂ) + (d : ℂ) * I - r) fun r hr ↦
          continuousOn_one_div_horiz d r (sub_ne_zero.mpr (hl r (List.mem_cons_of_mem ρ hr)).2.2.ne')
            (Set.uIcc a b)
      have hcl_right : ContinuousOn (fun y : ℝ ↦
          (l.map (fun r ↦ (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - r))).sum) (Set.uIcc c d) :=
        hlist_cont (Set.uIcc c d) l (fun r y ↦ (b : ℂ) + (y : ℂ) * I - r) fun r hr ↦
          continuousOn_one_div_vert b r (sub_ne_zero.mpr (hl r (List.mem_cons_of_mem ρ hr)).1.2.ne')
            (Set.uIcc c d)
      have hcl_left : ContinuousOn (fun y : ℝ ↦
          (l.map (fun r ↦ (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - r))).sum) (Set.uIcc c d) :=
        hlist_cont (Set.uIcc c d) l (fun r y ↦ (a : ℂ) + (y : ℂ) * I - r) fun r hr ↦
          continuousOn_one_div_vert a r (sub_ne_zero.mpr (hl r (List.mem_cons_of_mem ρ hr)).1.1.ne)
            (Set.uIcc c d)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [intervalIntegral.integral_add hc_term.intervalIntegrable hcl_bot.intervalIntegrable,
        intervalIntegral.integral_add hd_term.intervalIntegrable hcl_top.intervalIntegrable,
        intervalIntegral.integral_add hb_term.intervalIntegrable hcl_right.intervalIntegrable,
        intervalIntegral.integral_add ha_term.intervalIntegrable hcl_left.intervalIntegrable]
      have hρ_rect := integral_boundary_rect_inv_sub hρ.1.1 hρ.1.2 hρ.2.1 hρ.2.2
      calc
        _ = ((∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ)) -
              (∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ)) +
              I * (∫ y in c..d, (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ)) -
              I * (∫ y in c..d, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ))) +
            ((∫ x in a..b, (l.map (fun r ↦ (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - r))).sum) -
              (∫ x in a..b, (l.map (fun r ↦ (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - r))).sum) +
              I * (∫ y in c..d, (l.map (fun r ↦ (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - r))).sum) -
              I * (∫ y in c..d, (l.map (fun r ↦ (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - r))).sum)) := by
          ring
        _ = 2 * Real.pi * I + 2 * Real.pi * I * (l.length : ℂ) := by rw [hρ_rect, ihl]
        _ = 2 * Real.pi * I * ((l.length : ℂ) + 1) := by ring
  have hcont_sum_edge : ∀ (p : ℝ → ℂ) (t₁ t₂ : ℝ), ContinuousOn p (Set.uIcc t₁ t₂) →
      (∀ t ∈ Set.uIcc t₁ t₂, ∀ ρ ∈ zs, p t ≠ ρ) →
      IntervalIntegrable (fun t : ℝ ↦ (zs.map (fun ρ ↦ (1 : ℂ) / (p t - ρ))).sum) volume t₁ t₂ :=
    fun p t₁ t₂ hp hp_ne ↦ (continuousOn_list_sum_inv_sub (Set.uIcc t₁ t₂) zs p hp hp_ne).intervalIntegrable
  have hg_cont_edge : ∀ (p : ℝ → ℂ) (t₁ t₂ : ℝ), ContinuousOn p (Set.uIcc t₁ t₂) →
      (∀ t ∈ Set.uIcc t₁ t₂, g (p t) ≠ 0) →
      IntervalIntegrable (fun t : ℝ ↦ deriv g (p t) / g (p t)) volume t₁ t₂ := by
    intro p t₁ t₂ hp hne
    refine ContinuousOn.intervalIntegrable ?_
    have hdg_cont : Continuous (deriv g) :=
      continuous_iff_continuousAt.mpr fun w ↦ ((hg_an w (Set.mem_univ w)).deriv).continuousAt
    exact (hdg_cont.comp_continuousOn hp).div (hg_diff.continuous.comp_continuousOn hp) hne
  have hp_bot : ContinuousOn (fun x : ℝ ↦ (x : ℂ) + (c : ℂ) * I) (Set.uIcc a b) :=
    Complex.continuous_ofReal.continuousOn.add continuousOn_const
  have hp_top : ContinuousOn (fun x : ℝ ↦ (x : ℂ) + (d : ℂ) * I) (Set.uIcc a b) :=
    Complex.continuous_ofReal.continuousOn.add continuousOn_const
  have hp_right : ContinuousOn (fun y : ℝ ↦ (b : ℂ) + (y : ℂ) * I) (Set.uIcc c d) :=
    continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
  have hp_left : ContinuousOn (fun y : ℝ ↦ (a : ℂ) + (y : ℂ) * I) (Set.uIcc c d) :=
    continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
  have hbot_eq : ∫ x in a..b, deriv f ((x : ℂ) + (c : ℂ) * I) / f ((x : ℂ) + (c : ℂ) * I) =
      (∫ x in a..b, (zs.map (fun ρ ↦ (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ))).sum) +
        (∫ x in a..b, deriv g ((x : ℂ) + (c : ℂ) * I) / g ((x : ℂ) + (c : ℂ) * I)) := by
    rw [← intervalIntegral.integral_add
      (hcont_sum_edge _ a b hp_bot hbot_avoid) (hg_cont_edge _ a b hp_bot hbot_ne_g)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    exact hld_split _ (hbot_avoid x hx) (hbot_ne_g x hx)
  have htop_eq : ∫ x in a..b, deriv f ((x : ℂ) + (d : ℂ) * I) / f ((x : ℂ) + (d : ℂ) * I) =
      (∫ x in a..b, (zs.map (fun ρ ↦ (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ))).sum) +
        (∫ x in a..b, deriv g ((x : ℂ) + (d : ℂ) * I) / g ((x : ℂ) + (d : ℂ) * I)) := by
    rw [← intervalIntegral.integral_add
      (hcont_sum_edge _ a b hp_top htop_avoid) (hg_cont_edge _ a b hp_top htop_ne_g)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    exact hld_split _ (htop_avoid x hx) (htop_ne_g x hx)
  have hright_eq : ∫ y in c..d, deriv f ((b : ℂ) + (y : ℂ) * I) / f ((b : ℂ) + (y : ℂ) * I) =
      (∫ y in c..d, (zs.map (fun ρ ↦ (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ))).sum) +
        (∫ y in c..d, deriv g ((b : ℂ) + (y : ℂ) * I) / g ((b : ℂ) + (y : ℂ) * I)) := by
    rw [← intervalIntegral.integral_add
      (hcont_sum_edge _ c d hp_right hright_avoid) (hg_cont_edge _ c d hp_right hright_ne_g)]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    exact hld_split _ (hright_avoid y hy) (hright_ne_g y hy)
  have hleft_eq : ∫ y in c..d, deriv f ((a : ℂ) + (y : ℂ) * I) / f ((a : ℂ) + (y : ℂ) * I) =
      (∫ y in c..d, (zs.map (fun ρ ↦ (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ))).sum) +
        (∫ y in c..d, deriv g ((a : ℂ) + (y : ℂ) * I) / g ((a : ℂ) + (y : ℂ) * I)) := by
    rw [← intervalIntegral.integral_add
      (hcont_sum_edge _ c d hp_left hleft_avoid) (hg_cont_edge _ c d hp_left hleft_ne_g)]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    exact hld_split _ (hleft_avoid y hy) (hleft_ne_g y hy)
  rw [hbot_eq, htop_eq, hright_eq, hleft_eq]
  have hcombine :
      ((∫ x in a..b, (zs.map (fun ρ ↦ (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ))).sum) +
          (∫ x in a..b, deriv g ((x : ℂ) + (c : ℂ) * I) / g ((x : ℂ) + (c : ℂ) * I))) -
        ((∫ x in a..b, (zs.map (fun ρ ↦ (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ))).sum) +
          (∫ x in a..b, deriv g ((x : ℂ) + (d : ℂ) * I) / g ((x : ℂ) + (d : ℂ) * I))) +
        I * ((∫ y in c..d, (zs.map (fun ρ ↦ (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ))).sum) +
          (∫ y in c..d, deriv g ((b : ℂ) + (y : ℂ) * I) / g ((b : ℂ) + (y : ℂ) * I))) -
        I * ((∫ y in c..d, (zs.map (fun ρ ↦ (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ))).sum) +
          (∫ y in c..d, deriv g ((a : ℂ) + (y : ℂ) * I) / g ((a : ℂ) + (y : ℂ) * I))) =
      ((∫ x in a..b, (zs.map (fun ρ ↦ (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ))).sum) -
        (∫ x in a..b, (zs.map (fun ρ ↦ (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ))).sum) +
        I * (∫ y in c..d, (zs.map (fun ρ ↦ (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ))).sum) -
        I * (∫ y in c..d, (zs.map (fun ρ ↦ (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ))).sum)) +
      ((∫ x in a..b, deriv g ((x : ℂ) + (c : ℂ) * I) / g ((x : ℂ) + (c : ℂ) * I)) -
        (∫ x in a..b, deriv g ((x : ℂ) + (d : ℂ) * I) / g ((x : ℂ) + (d : ℂ) * I)) +
        I * (∫ y in c..d, deriv g ((b : ℂ) + (y : ℂ) * I) / g ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y in c..d, deriv g ((a : ℂ) + (y : ℂ) * I) / g ((a : ℂ) + (y : ℂ) * I))) := by
    ring
  rw [hcombine, hsum_rect zs hzs_int, hrect_g, add_zero, hzs_len, Nat.cast_sum]

def IsZeroOrdinate (T : ℝ) : Prop :=
  ∃ ρ ∈ CriticalStripZeros, ρ.im = T

noncomputable def argumentSApprox (t : ℝ) : ℝ :=
  (1 / Real.pi) * ((riemannZeta ((2 : ℂ) + (t : ℂ) * I)).arg -
    ∫ x in (1 / 2 : ℝ)..(2 : ℝ),
      (deriv riemannZeta ((x : ℂ) + (t : ℂ) * I) / riemannZeta ((x : ℂ) + (t : ℂ) * I)).im)

noncomputable def argumentS (T : ℝ) : ℝ :=
  Filter.limUnder (𝓝[>] T) argumentSApprox

theorem riemannZeta_two_add_mul_I_re_ge (y : ℝ) :
    (1 / 4 : ℝ) ≤ (riemannZeta ((2 : ℂ) + (y : ℂ) * I)).re := by
  let s : ℂ := (2 : ℂ) + (y : ℂ) * I
  have hs : 1 < s.re := by simp [s]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hsumm_c : Summable fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s := by
    refine (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs) |>.congr
      fun n ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  rw [hsumm_c.tsum_eq_zero_add]
  have h0 : 1 / (((0 : ℕ) : ℂ) + 1) ^ s = 1 := by simp
  rw [h0]
  have htail_bd : ‖∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 3 / 4 := by
    have hsumm_tail : Summable fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s :=
      (summable_nat_add_iff 1).mpr hsumm_c
    have hterm_le : ∀ n : ℕ, ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤
        1 / ((n : ℝ) + 2) ^ 2 := by
      intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hcast : (((n + 1 : ℕ) : ℂ) + 1) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
      have hs_re : s.re = ((2 : ℕ) : ℝ) := by simp [s]
      rw [one_div, norm_inv, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        hs_re, Real.rpow_natCast, one_div]
    have htel : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3)) (1 / 2) := by
      have hpart : ∀ N : ℕ,
          ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3)) =
            1 / 2 - 1 / ((N : ℝ) + 2) := by
        intro N
        induction N with
        | zero => norm_num
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by
        have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have h2 : (n : ℝ) + 2 ≤ (n : ℝ) + 3 := by linarith
        exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2))]
      simp_rw [hpart]
      have h0' : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ by
          dsimp only [Function.comp_apply]; push_cast; ring
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0'
    have hmaj : ∀ n : ℕ, 1 / ((n : ℝ) + 2) ^ 2 ≤
        if n = 0 then (1 / 4 : ℝ) else 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · norm_num
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        simp only [hn, ↓reduceIte]
        have hmul : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
        calc
          1 / ((n : ℝ) + 2) ^ 2 ≤ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
            one_div_le_one_div_of_le (by positivity) hmul
          _ = 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
            field_simp [h1.ne', h2.ne']; ring
    have hmaj_sum : HasSum (fun n : ℕ ↦
        if n = 0 then (1 / 4 : ℝ) else 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) (3 / 4) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by
        split_ifs
        · norm_num
        · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith)))]
      have hpart_maj : ∀ N : ℕ,
          ∑ n ∈ Finset.range (N + 1),
            (if n = 0 then (1 / 4 : ℝ) else 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
            3 / 4 - 1 / ((N : ℝ) + 2) := by
        intro N
        induction N with
        | zero => norm_num
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          push_cast; ring
      have h0' : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ by
          dsimp only [Function.comp_apply]; push_cast; ring
      refine (tendsto_add_atTop_iff_nat 1).mp ?_
      simp_rw [hpart_maj]
      simpa using (tendsto_const_nhds (x := (3 / 4 : ℝ))).sub h0'
    have hsumm_n : Summable fun n : ℕ ↦ ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ :=
      hsumm_tail.norm
    calc
      ‖∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖
          ≤ ∑' n : ℕ, ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsumm_n
      _ ≤ ∑' n : ℕ, (if n = 0 then (1 / 4 : ℝ) else 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) :=
        hsumm_n.tsum_le_tsum (fun n ↦ (hterm_le n).trans (hmaj n)) hmaj_sum.summable
      _ = 3 / 4 := hmaj_sum.tsum_eq
  have h1_re : (1 + ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s).re =
      1 + (∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s).re := by simp
  have hre_ge : -(3 / 4 : ℝ) ≤ (∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s).re := by
    have h := Complex.abs_re_le_norm (∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s)
    linarith [(neg_le_abs _).trans h]
  rw [h1_re]
  linarith

theorem xi_logDeriv_one_sub_star (z : ℂ) (hz : xi z ≠ 0) :
    deriv xi (1 - star z) / xi (1 - star z) = -star (deriv xi z / xi z) := by
  have hstar_ne : xi (star z) ≠ 0 := by
    change xi (starRingEnd ℂ z) ≠ 0
    rw [xi_conj]
    exact fun h ↦ hz (by have := congrArg (starRingEnd ℂ) h; simpa using this)
  have h1 : deriv xi (star z) / xi (star z) = star (deriv xi z / xi z) := by
    have hd_at : HasDerivAt (fun w : ℂ ↦ star (xi (star w))) (star (deriv xi z)) (star z) := by
      have hsl : Tendsto (slope (fun w : ℂ ↦ star (xi (star w))) (star z)) (𝓝[≠] (star z))
          (𝓝 (star (deriv xi z))) := by
        have hsl_xi : Tendsto (slope xi z) (𝓝[≠] z) (𝓝 (deriv xi z)) :=
          (differentiable_xi z).hasDerivAt.tendsto_slope
        have hstar_tend : Tendsto (star : ℂ → ℂ) (𝓝[≠] (star z)) (𝓝[≠] z) := by
          rw [tendsto_nhdsWithin_iff]
          have hc : Tendsto (star : ℂ → ℂ) (𝓝 (star z)) (𝓝 z) := by
            simpa only [star_star] using continuous_star.tendsto (star z)
          refine ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with w hw
          intro heq
          apply hw
          calc
            w = star (star w) := (star_star w).symm
            _ = star z := by rw [heq]
        have hcont_star : Tendsto (fun w : ℂ ↦ star (slope xi z (star w))) (𝓝[≠] (star z))
            (𝓝 (star (deriv xi z))) :=
          continuous_star.continuousAt.tendsto.comp (hsl_xi.comp hstar_tend)
        refine hcont_star.congr fun w ↦ ?_
        simp only [slope_def_module, smul_eq_mul, star_mul, star_sub, star_inv₀, star_star]
        ring
      exact hasDerivAt_iff_tendsto_slope.mpr hsl
    have hfun : (fun w : ℂ ↦ star (xi (star w))) = xi := by
      ext w
      change starRingEnd ℂ (xi (starRingEnd ℂ w)) = xi w
      rw [xi_conj, starRingEnd_self_apply]
    rw [hfun] at hd_at
    have hdx : deriv xi (star z) = starRingEnd ℂ (deriv xi z) := hd_at.deriv
    have hxi_s : xi (star z) = starRingEnd ℂ (xi z) := xi_conj z
    change deriv xi (star z) / xi (star z) = starRingEnd ℂ (deriv xi z / xi z)
    rw [hdx, hxi_s, map_div₀]
  have h2 : deriv xi (1 - star z) / xi (1 - star z) = -(deriv xi (star z) / xi (star z)) := by
    have hcomp : HasDerivAt (fun w : ℂ ↦ xi (1 - w)) (-deriv xi (1 - star z)) (star z) := by
      have hlin : HasDerivAt (fun w : ℂ ↦ 1 - w) (0 - 1 : ℂ) (star z) :=
        (hasDerivAt_const (star z) (1 : ℂ)).sub (hasDerivAt_id' (star z))
      have hd := (differentiable_xi (1 - star z)).hasDerivAt.comp (star z) hlin
      exact hd.congr_deriv (by ring)
    have hfun : (fun w : ℂ ↦ xi (1 - w)) = xi := funext xi_one_sub
    rw [hfun] at hcomp
    rw [hcomp.deriv, xi_one_sub (star z)]
    ring
  rw [h2, h1]

end AnalyticNumberTheory.RiemannZeta
end
