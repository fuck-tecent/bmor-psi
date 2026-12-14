import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleSmoothDIPart2
namespace Conjectures.Goldbach.Maynard11over21.TripleSmooth
open Finset MeasureTheory Set Filter
open Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial Erdos287.BesselTransform
open Erdos287.SpectralResolution Erdos287.SpectralProbe Erdos287.SpectralProbe.ExchangeBudget
open Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment
open Erdos287.DICutoff
open DistributionSwitch
open scoped BigOperators Topology ComplexConjugate SchwartzMap FourierTransform ContDiff Classical
noncomputable section
def logCut (W v : ℝ) : ℝ :=
  KernelIntegrals.averagedCutoff 4 (-v) * KernelIntegrals.averagedCutoff 4 (v - W)

lemma logCut_bounds (W v : ℝ) : 0 ≤ logCut W v ∧ logCut W v ≤ 1 := by
  have h1 := KernelIntegrals.averagedCutoff_bounds 4 (-v)
  have h2 := KernelIntegrals.averagedCutoff_bounds 4 (v - W)
  exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩

lemma logCut_eq_one {W v : ℝ} (hv0 : 0 ≤ v) (hvW : v ≤ W) : logCut W v = 1 := by
  unfold logCut
  rw [KernelIntegrals.averagedCutoff_eq_one (by linarith only [hv0]),
    KernelIntegrals.averagedCutoff_eq_one (by linarith only [hvW]), one_mul]

lemma logCut_eq_zero_left {W v : ℝ} (hv : v ≤ -1) : logCut W v = 0 := by
  unfold logCut
  rw [KernelIntegrals.averagedCutoff_eq_zero (r := 4) (x := -v) (by linarith only [hv]), zero_mul]

lemma logCut_eq_zero_right {W v : ℝ} (hv : W + 1 ≤ v) : logCut W v = 0 := by
  unfold logCut
  rw [KernelIntegrals.averagedCutoff_eq_zero (r := 4) (x := v - W) (by linarith only [hv]), mul_zero]

lemma logCut_contDiff (W : ℝ) : ContDiff ℝ ∞ (logCut W) :=
  ((KernelIntegrals.averagedCutoff_contDiff 4).comp contDiff_neg).mul
    ((KernelIntegrals.averagedCutoff_contDiff 4).comp (contDiff_id.sub contDiff_const))

private lemma logCut_deriv_bounds (W : ℝ) :
    (∀ v, |logCut W v| ≤ 1) ∧
    (∀ v, |deriv (logCut W) v| ≤ 80) ∧
    (∀ v, |deriv (deriv (logCut W)) v| ≤ 6400) := by
  let f (v : ℝ) : ℝ := KernelIntegrals.averagedCutoff 4 (-v)
  let g (v : ℝ) : ℝ := KernelIntegrals.averagedCutoff 4 (v - W)
  have hcd_a : ContDiff ℝ ∞ (KernelIntegrals.averagedCutoff 4) := KernelIntegrals.averagedCutoff_contDiff 4
  have hcd_f : ContDiff ℝ 2 f := (hcd_a.comp contDiff_neg).of_le (by simp)
  have hcd_g : ContDiff ℝ 2 g := (hcd_a.comp (contDiff_id.sub contDiff_const)).of_le (by simp)
  have ha0 (x : ℝ) : |KernelIntegrals.averagedCutoff 4 x| ≤ 1 := by
    have hb := KernelIntegrals.averagedCutoff_bounds 4 x
    exact abs_le.mpr ⟨by linarith only [hb.1], hb.2⟩
  have ha1 (x : ℝ) : |deriv (KernelIntegrals.averagedCutoff 4) x| ≤ 40 := by
    rw [← iteratedDeriv_one]
    exact (KernelIntegrals.averagedCutoff_derivative_bound 4 1 (by norm_num) x).trans (by norm_num)
  have ha2 (x : ℝ) : |deriv (deriv (KernelIntegrals.averagedCutoff 4)) x| ≤ 1600 := by
    have h2 : deriv (deriv (KernelIntegrals.averagedCutoff 4)) x =
        iteratedDeriv 2 (KernelIntegrals.averagedCutoff 4) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    exact (KernelIntegrals.averagedCutoff_derivative_bound 4 2 (by norm_num) x).trans (by norm_num)
  have hdf1 (v : ℝ) : HasDerivAt f (-deriv (KernelIntegrals.averagedCutoff 4) (-v)) v := by
    have hd := ((hcd_a.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable (by norm_num)).differentiableAt.hasDerivAt (x := -v)
    simpa [f, Function.comp_def] using hd.comp v (hasDerivAt_neg v)
  have hdg1 (v : ℝ) : HasDerivAt g (deriv (KernelIntegrals.averagedCutoff 4) (v - W)) v := by
    have hd := ((hcd_a.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable (by norm_num)).differentiableAt.hasDerivAt (x := v - W)
    simpa [g, Function.comp_def] using hd.comp v ((hasDerivAt_id v).sub_const W)
  have hcd_a1 : ContDiff ℝ 1 (deriv (KernelIntegrals.averagedCutoff 4)) :=
    (contDiff_succ_iff_deriv.mp (hcd_a.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))).2.2
  have hdf2 (v : ℝ) : HasDerivAt (deriv f) (deriv (deriv (KernelIntegrals.averagedCutoff 4)) (-v)) v := by
    have hfn : deriv f = fun x => -deriv (KernelIntegrals.averagedCutoff 4) (-x) := funext fun x => (hdf1 x).deriv
    rw [hfn]
    have hd := (hcd_a1.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := -v)
    simpa [Function.comp_def] using (hd.comp v (hasDerivAt_neg v)).fun_neg
  have hdg2 (v : ℝ) : HasDerivAt (deriv g) (deriv (deriv (KernelIntegrals.averagedCutoff 4)) (v - W)) v := by
    have hfn : deriv g = fun x => deriv (KernelIntegrals.averagedCutoff 4) (x - W) := funext fun x => (hdg1 x).deriv
    rw [hfn]
    have hd := (hcd_a1.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := v - W)
    simpa [Function.comp_def] using hd.comp v ((hasDerivAt_id v).sub_const W)
  have hfg_eq : logCut W = fun v => f v * g v := rfl
  have hd1 (v : ℝ) : deriv (logCut W) v = deriv f v * g v + f v * deriv g v := by
    have h1 := ((hdf1 v).mul (hdg1 v)).deriv
    rw [← (hdf1 v).deriv, ← (hdg1 v).deriv] at h1
    exact h1
  have hd2 (v : ℝ) : deriv (deriv (logCut W)) v =
      deriv (deriv f) v * g v + 2 * deriv f v * deriv g v + f v * deriv (deriv g) v := by
    have hfn : deriv (logCut W) = fun x => deriv f x * g x + f x * deriv g x := funext hd1
    rw [hfn]
    have h1 := (((hdf2 v).mul (hdg1 v)).add ((hdf1 v).mul (hdg2 v))).deriv
    rw [← (hdf1 v).deriv, ← (hdg1 v).deriv, ← (hdf2 v).deriv, ← (hdg2 v).deriv] at h1
    change deriv (deriv f * g + f * deriv g) v = _
    rw [h1]; ring
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · have hb := logCut_bounds W v; exact abs_le.mpr ⟨by linarith only [hb.1], hb.2⟩
  · rw [hd1 v]
    have h1 : |deriv f v| ≤ 40 := by rw [(hdf1 v).deriv, abs_neg]; exact ha1 (-v)
    have h2 : |deriv g v| ≤ 40 := by rw [(hdg1 v).deriv]; exact ha1 (v - W)
    calc |deriv f v * g v + f v * deriv g v|
        ≤ |deriv f v * g v| + |f v * deriv g v| := abs_add_le _ _
      _ = |deriv f v| * |g v| + |f v| * |deriv g v| := by rw [abs_mul, abs_mul]
      _ ≤ 40 * 1 + 1 * 40 := add_le_add (mul_le_mul h1 (ha0 _) (abs_nonneg _) (by norm_num))
          (mul_le_mul (ha0 _) h2 (abs_nonneg _) zero_le_one)
      _ = 80 := by norm_num
  · rw [hd2 v]
    have hf1 : |deriv f v| ≤ 40 := by rw [(hdf1 v).deriv, abs_neg]; exact ha1 (-v)
    have hg1 : |deriv g v| ≤ 40 := by rw [(hdg1 v).deriv]; exact ha1 (v - W)
    have hf2 : |deriv (deriv f) v| ≤ 1600 := by rw [(hdf2 v).deriv]; exact ha2 (-v)
    have hg2 : |deriv (deriv g) v| ≤ 1600 := by rw [(hdg2 v).deriv]; exact ha2 (v - W)
    calc |deriv (deriv f) v * g v + 2 * deriv f v * deriv g v + f v * deriv (deriv g) v|
        ≤ |deriv (deriv f) v * g v| + |2 * deriv f v * deriv g v| + |f v * deriv (deriv g) v| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |deriv (deriv f) v| * |g v| + 2 * |deriv f v| * |deriv g v| + |f v| * |deriv (deriv g) v| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      _ ≤ 1600 * 1 + 2 * 40 * 40 + 1 * 1600 := add_le_add (add_le_add (mul_le_mul hf2 (ha0 _) (abs_nonneg _) (by norm_num))

            (mul_le_mul (mul_le_mul_of_nonneg_left hf1 zero_le_two) hg1 (abs_nonneg _) (by norm_num)))
            (mul_le_mul (ha0 _) hg2 (abs_nonneg _) zero_le_one)
      _ = 6400 := by norm_num


def logShiftKern (r Δ Q W v : ℝ) : ℂ :=
  (logCut W v : ℂ) * TripleDivisor.shiftBumpHat r Δ (Real.exp v / (4 * Q))

private lemma fourierMajorant_integrable_eq_four :
    Integrable SwitchSqrt.fourierMajorant ∧ (∫ ξ : ℝ, SwitchSqrt.fourierMajorant ξ) = 4 := by
  let g1 (ξ : ℝ) : ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ)) ξ
  let g2 (ξ : ℝ) : ℝ := Set.indicator (Set.Ioi (1 : ℝ)) (fun x => x ^ (-2 : ℝ)) ξ
  let g3 (ξ : ℝ) : ℝ := Set.indicator (Set.Iio (-1 : ℝ)) (fun x => (-x) ^ (-2 : ℝ)) ξ
  have h1 : Integrable g1 :=
    IntegrableOn.integrable_indicator (integrableOn_const (by simp : volume (Set.Icc (-1 : ℝ) 1) ≠ ⊤))
      measurableSet_Icc
  have h2 : Integrable g2 :=
    (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) (by norm_num)).integrable_indicator
      measurableSet_Ioi
  have h3 : Integrable g3 := by
    refine h2.comp_neg.congr (Filter.Eventually.of_forall fun x => ?_)
    have hiff : (1 < -x) ↔ (x < -1) := by constructor <;> intro h <;> linarith
    simp [g2, g3, Set.indicator, Set.mem_Iio, Set.mem_Ioi, hiff]
  have heq : ∀ ξ : ℝ, SwitchSqrt.fourierMajorant ξ = g1 ξ + g2 ξ + g3 ξ := by
    intro ξ; dsimp only [SwitchSqrt.fourierMajorant, g1, g2, g3]
    by_cases h1le : |ξ| ≤ 1
    · have hmem : ξ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp h1le
      have hno1 : ξ ∉ Set.Ioi (1 : ℝ) := by simp [Set.mem_Ioi]; linarith only [hmem.2]
      have hno2 : ξ ∉ Set.Iio (-1 : ℝ) := by simp [Set.mem_Iio]; linarith only [hmem.1]
      simp [h1le, hmem, hno1, hno2]
    · have hgt : 1 < |ξ| := lt_of_not_ge h1le
      have hno0 : ξ ∉ Set.Icc (-1 : ℝ) 1 := fun hm => h1le (abs_le.mpr hm)
      rcases lt_or_gt_of_ne (show ξ ≠ 0 by intro hz; rw [hz, abs_zero] at hgt; linarith only [hgt]) with hneg | hpos
      · have hm2 : ξ ∈ Set.Iio (-1 : ℝ) := by rw [abs_of_neg hneg] at hgt; simp [Set.mem_Iio]; linarith only [hgt]
        have hno1 : ξ ∉ Set.Ioi (1 : ℝ) := by simp [Set.mem_Ioi]; linarith only [hneg]
        simp only [h1le, ↓reduceIte, Set.indicator_of_notMem hno0, Set.indicator_of_notMem hno1,
          Set.indicator_of_mem hm2, zero_add]
        rw [Real.rpow_neg (by linarith only [hneg]), Real.rpow_two, neg_sq, one_div]
      · have hm1 : ξ ∈ Set.Ioi (1 : ℝ) := by rw [abs_of_pos hpos] at hgt; exact hgt
        have hno2 : ξ ∉ Set.Iio (-1 : ℝ) := by simp [Set.mem_Iio]; linarith only [hpos]
        simp only [h1le, ↓reduceIte, Set.indicator_of_notMem hno0, Set.indicator_of_mem hm1,
          Set.indicator_of_notMem hno2, zero_add, add_zero]
        rw [Real.rpow_neg hpos.le, Real.rpow_two, one_div]
  refine ⟨((h1.add h2).add h3).congr (Filter.Eventually.of_forall fun ξ => (heq ξ).symm), ?_⟩
  have hIeq : (∫ ξ : ℝ, SwitchSqrt.fourierMajorant ξ) =
      (∫ ξ : ℝ, g1 ξ) + (∫ ξ : ℝ, g2 ξ) + (∫ ξ : ℝ, g3 ξ) := by
    have h12 : Integrable (fun ξ : ℝ => g1 ξ + g2 ξ) := h1.add h2
    rw [← integral_add h1 h2, ← integral_add h12 h3]
    exact integral_congr_ae (Filter.Eventually.of_forall heq)
  have hI1 : (∫ ξ : ℝ, g1 ξ) = 2 := by
    dsimp only [g1]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hI2 : (∫ ξ : ℝ, g2 ξ) = 1 := by
    dsimp only [g2]
    rw [integral_indicator measurableSet_Ioi,
      integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := (1 : ℝ)) (by norm_num) (by norm_num),
      Real.one_rpow]
    norm_num
  have hI3 : (∫ ξ : ℝ, g3 ξ) = 1 := by
    have hneg := Measure.integral_comp_mul_left g2 (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_mul, one_mul] at hneg
    have hcongr : (∫ ξ : ℝ, g3 ξ) = ∫ ξ : ℝ, g2 (-ξ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by
        have hiff : (1 < -x) ↔ (x < -1) := by constructor <;> intro h <;> linarith
        simp [g2, g3, Set.indicator, Set.mem_Iio, Set.mem_Ioi, hiff])
    rw [hcongr, hneg, hI2]
  linarith only [hIeq, hI1, hI2, hI3]

private lemma logShiftKern_C2_and_bounds {M r Δ Q : ℝ} {J : ℕ} (hM : 0 < M) (hQ : 1 ≤ Q) (hJ : 1 ≤ J)
    (hcd_sh : ContDiff ℝ 2 (TripleDivisor.shiftBumpHat r Δ))
    (hsh0 : ∀ ξ : ℝ, ‖TripleDivisor.shiftBumpHat r Δ ξ‖ ≤ M)
    (hsh1 : ∀ ξ : ℝ, ‖deriv (TripleDivisor.shiftBumpHat r Δ) ξ‖ ≤ M * (|r| + Δ))
    (hsh2 : ∀ ξ : ℝ, ‖deriv (deriv (TripleDivisor.shiftBumpHat r Δ)) ξ‖ ≤ M * (|r| + Δ) ^ 2) :
    let W : ℝ := Real.log (4 * (J : ℝ)) + 1
    let F : ℝ → ℂ := logShiftKern r Δ Q W
    let S_r : ℝ := (|r| + Δ) * ((J : ℝ) / Q)
    ContDiff ℝ 2 F ∧
    (∀ v : ℝ, v ∉ Set.Icc (-1 : ℝ) (W + 1) → F v = 0) ∧
    (∀ v : ℝ, ‖F v‖ ≤ M) ∧
    (∀ v : ℝ, v ≤ W + 1 → ‖deriv (deriv F) v‖ ≤ 100000 * M * (1 + S_r) ^ 2) := by
  intro W F S_r
  have hQpos : 0 < Q := by linarith only [hQ]
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hSr_nn : 0 ≤ S_r := by
    dsimp only [S_r]
    have hΔ0 : 0 ≤ |r| + Δ := by
      have h0 := hsh1 0
      have hnn : 0 ≤ ‖deriv (TripleDivisor.shiftBumpHat r Δ) 0‖ := norm_nonneg _
      nlinarith only [h0, hnn, hM]
    exact mul_nonneg hΔ0 (div_nonneg hJpos.le hQpos.le)
  obtain ⟨hc0, hc1, hc2⟩ := logCut_deriv_bounds W
  let cutC (v : ℝ) : ℂ := (logCut W v : ℂ)
  let shE (v : ℝ) : ℂ := TripleDivisor.shiftBumpHat r Δ (Real.exp v / (4 * Q))
  have hcd_cutC : ContDiff ℝ 2 cutC :=
    Complex.ofRealCLM.contDiff.comp ((logCut_contDiff W).of_le (by simp))
  have hcd_exp : ContDiff ℝ 2 (fun v : ℝ => Real.exp v / (4 * Q)) :=
    Real.contDiff_exp.div_const (4 * Q)
  have hcd_shE : ContDiff ℝ 2 shE := hcd_sh.comp hcd_exp
  have hcd_F : ContDiff ℝ 2 F := hcd_cutC.mul hcd_shE
  have hF_supp : ∀ v : ℝ, v ∉ Set.Icc (-1 : ℝ) (W + 1) → F v = 0 := by
    intro v hv
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
    dsimp only [F, logShiftKern]
    rcases hv with hlt | hgt
    · rw [logCut_eq_zero_left hlt.le, Complex.ofReal_zero, zero_mul]
    · rw [logCut_eq_zero_right hgt.le, Complex.ofReal_zero, zero_mul]
  have hcutC_d1 (v : ℝ) : HasDerivAt cutC ((deriv (logCut W) v : ℝ) : ℂ) v :=
    (((logCut_contDiff W).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable
      (by norm_num)).differentiableAt.hasDerivAt.ofReal_comp
  have hcutC_d2 (v : ℝ) : HasDerivAt (deriv cutC) ((deriv (deriv (logCut W)) v : ℝ) : ℂ) v := by
    have hfn : deriv cutC = fun x => ((deriv (logCut W) x : ℝ) : ℂ) := funext fun x => (hcutC_d1 x).deriv
    rw [hfn]
    have hcd1 : ContDiff ℝ 1 (deriv (logCut W)) :=
      (contDiff_succ_iff_deriv.mp ((logCut_contDiff W).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))).2.2
    exact (hcd1.differentiable (by norm_num)).differentiableAt.hasDerivAt.ofReal_comp
  have hshE_d1 (v : ℝ) : HasDerivAt shE (((Real.exp v / (4 * Q) : ℝ) : ℂ) *
      deriv (TripleDivisor.shiftBumpHat r Δ) (Real.exp v / (4 * Q))) v := by
    have hd1 := (hcd_sh.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := Real.exp v / (4 * Q))
    have hd2 : HasDerivAt (fun x : ℝ => Real.exp x / (4 * Q)) (Real.exp v / (4 * Q)) v :=
      (Real.hasDerivAt_exp v).div_const (4 * Q)
    simpa [shE, Function.comp_def, Complex.real_smul] using hd1.scomp v hd2
  have hcd_sh1 : ContDiff ℝ 1 (deriv (TripleDivisor.shiftBumpHat r Δ)) :=
    (contDiff_succ_iff_deriv.mp hcd_sh).2.2
  have hshE_d2 (v : ℝ) : HasDerivAt (deriv shE)
      ((((Real.exp v / (4 * Q) : ℝ) : ℂ) * deriv (TripleDivisor.shiftBumpHat r Δ) (Real.exp v / (4 * Q))) +
       (((Real.exp v / (4 * Q) : ℝ) : ℂ) ^ 2 *
          deriv (deriv (TripleDivisor.shiftBumpHat r Δ)) (Real.exp v / (4 * Q)))) v := by
    have hfn : deriv shE = fun x => (((Real.exp x / (4 * Q) : ℝ) : ℂ) *
        deriv (TripleDivisor.shiftBumpHat r Δ) (Real.exp x / (4 * Q))) := funext fun x => (hshE_d1 x).deriv
    rw [hfn]
    have hde : HasDerivAt (fun x : ℝ => ((Real.exp x / (4 * Q) : ℝ) : ℂ))
        ((Real.exp v / (4 * Q) : ℝ) : ℂ) v := ((Real.hasDerivAt_exp v).div_const (4 * Q)).ofReal_comp
    have hds : HasDerivAt (fun x : ℝ => deriv (TripleDivisor.shiftBumpHat r Δ) (Real.exp x / (4 * Q)))
        (((Real.exp v / (4 * Q) : ℝ) : ℂ) *
          deriv (deriv (TripleDivisor.shiftBumpHat r Δ)) (Real.exp v / (4 * Q))) v := by
      have hd1 := (hcd_sh1.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := Real.exp v / (4 * Q))
      have hd2 : HasDerivAt (fun x : ℝ => Real.exp x / (4 * Q)) (Real.exp v / (4 * Q)) v :=
        (Real.hasDerivAt_exp v).div_const (4 * Q)
      simpa [Function.comp_def, Complex.real_smul] using hd1.scomp v hd2
    have hm := hde.mul hds
    refine hm.congr_deriv ?_; ring
  have hexp_ub (v : ℝ) (hv : v ≤ W + 1) : Real.exp v / (4 * Q) ≤ 8 * ((J : ℝ) / Q) := by
    have he2 : Real.exp 2 ≤ 8 := by
      have h1 : Real.exp 1 ≤ 2.8 := by linarith only [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith only [h1, Real.exp_pos 1]
    have h1 : Real.exp v ≤ Real.exp (W + 1) := Real.exp_le_exp.mpr hv
    have h2 : Real.exp (W + 1) = Real.exp 2 * (4 * (J : ℝ)) := by
      dsimp only [W]
      rw [show Real.log (4 * (J : ℝ)) + 1 + 1 = 2 + Real.log (4 * (J : ℝ)) by ring,
        Real.exp_add, Real.exp_log (by positivity)]
    calc Real.exp v / (4 * Q) ≤ (Real.exp 2 * (4 * (J : ℝ))) / (4 * Q) :=
          div_le_div_of_nonneg_right (h1.trans_eq h2) (by positivity)
      _ = Real.exp 2 * ((J : ℝ) / Q) := by ring
      _ ≤ 8 * ((J : ℝ) / Q) := mul_le_mul_of_nonneg_right he2 (by positivity)
  have hF0_bd (v : ℝ) : ‖F v‖ ≤ M := by
    dsimp only [F, logShiftKern]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (hc0 v) (hsh0 _) (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hF2_bd (v : ℝ) (hv : v ≤ W + 1) : ‖deriv (deriv F) v‖ ≤ 100000 * M * (1 + S_r) ^ 2 := by
    have hdF1 (x : ℝ) : deriv F x = deriv cutC x * shE x + cutC x * deriv shE x := by
      have h1 := ((hcutC_d1 x).mul (hshE_d1 x)).deriv
      rw [← (hcutC_d1 x).deriv, ← (hshE_d1 x).deriv] at h1
      exact h1
    have hdF2 : deriv (deriv F) v =
        deriv (deriv cutC) v * shE v + 2 * deriv cutC v * deriv shE v + cutC v * deriv (deriv shE) v := by
      have hfn : deriv F = fun x => deriv cutC x * shE x + cutC x * deriv shE x := funext hdF1
      rw [hfn]
      have h1 := (((hcutC_d2 v).mul (hshE_d1 v)).add ((hcutC_d1 v).mul (hshE_d2 v))).deriv
      rw [← (hshE_d2 v).deriv, ← (hcutC_d2 v).deriv, ← (hcutC_d1 v).deriv, ← (hshE_d1 v).deriv] at h1
      change deriv (deriv cutC * shE + cutC * deriv shE) v = _
      rw [h1]; ring
    have hEv := hexp_ub v hv
    have hE_nn : 0 ≤ Real.exp v / (4 * Q) := by positivity
    have hshE1 : ‖deriv shE v‖ ≤ 8 * M * S_r := by
      rw [(hshE_d1 v).deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hE_nn]
      calc (Real.exp v / (4 * Q)) * ‖deriv (TripleDivisor.shiftBumpHat r Δ) (Real.exp v / (4 * Q))‖
          ≤ (8 * ((J : ℝ) / Q)) * (M * (|r| + Δ)) :=
            mul_le_mul hEv (hsh1 _) (norm_nonneg _) (by positivity)
        _ = 8 * M * S_r := by dsimp only [S_r]; ring
    have hshE2 : ‖deriv (deriv shE) v‖ ≤ 72 * M * (1 + S_r) ^ 2 := by
      rw [(hshE_d2 v).deriv]
      have ha : ‖(((Real.exp v / (4 * Q) : ℝ) : ℂ) * deriv (TripleDivisor.shiftBumpHat r Δ) (Real.exp v / (4 * Q)))‖ ≤
          8 * M * S_r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hE_nn]
        calc _ ≤ (8 * ((J : ℝ) / Q)) * (M * (|r| + Δ)) := mul_le_mul hEv (hsh1 _) (norm_nonneg _) (by positivity)
          _ = 8 * M * S_r := by dsimp only [S_r]; ring
      have hb : ‖(((Real.exp v / (4 * Q) : ℝ) : ℂ) ^ 2 *
          deriv (deriv (TripleDivisor.shiftBumpHat r Δ)) (Real.exp v / (4 * Q)))‖ ≤ 64 * M * S_r ^ 2 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hE_nn]
        calc _ ≤ (8 * ((J : ℝ) / Q)) ^ 2 * (M * (|r| + Δ) ^ 2) :=
              mul_le_mul (pow_le_pow_left₀ hE_nn hEv 2) (hsh2 _) (norm_nonneg _) (by positivity)
          _ = 64 * M * S_r ^ 2 := by dsimp only [S_r]; ring
      have hSr_le : S_r ≤ (1 + S_r) ^ 2 := by nlinarith only [hSr_nn]
      have hSr2_le : S_r ^ 2 ≤ (1 + S_r) ^ 2 := by nlinarith only [hSr_nn]
      refine (norm_add_le _ _).trans ?_
      nlinarith only [ha, hb, hSr_le, hSr2_le, hM]
    have hnc0 : ‖cutC v‖ ≤ 1 := by dsimp only [cutC]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hc0 v
    have hnc1 : ‖deriv cutC v‖ ≤ 80 := by rw [(hcutC_d1 v).deriv, Complex.norm_real, Real.norm_eq_abs]; exact hc1 v
    have hnc2 : ‖deriv (deriv cutC) v‖ ≤ 6400 := by
      rw [(hcutC_d2 v).deriv, Complex.norm_real, Real.norm_eq_abs]; exact hc2 v
    have h1_sq : (1 : ℝ) ≤ (1 + S_r) ^ 2 := by nlinarith only [hSr_nn]
    have hSr_sq : S_r ≤ (1 + S_r) ^ 2 := by nlinarith only [hSr_nn]
    rw [hdF2]
    have htri : ‖deriv (deriv cutC) v * shE v + 2 * deriv cutC v * deriv shE v + cutC v * deriv (deriv shE) v‖ ≤
        ‖deriv (deriv cutC) v * shE v‖ + ‖2 * deriv cutC v * deriv shE v‖ + ‖cutC v * deriv (deriv shE) v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have ht1 : ‖deriv (deriv cutC) v * shE v‖ ≤ 6400 * M * (1 + S_r) ^ 2 := by
      rw [norm_mul]
      calc _ ≤ 6400 * M := mul_le_mul hnc2 (hsh0 _) (norm_nonneg _) (by norm_num)
        _ ≤ 6400 * M * (1 + S_r) ^ 2 := le_mul_of_one_le_right (by positivity) h1_sq
    have ht2 : ‖2 * deriv cutC v * deriv shE v‖ ≤ 1280 * M * (1 + S_r) ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      calc 2 * ‖deriv cutC v‖ * ‖deriv shE v‖
          ≤ 2 * 80 * (8 * M * S_r) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnc1 zero_le_two) hshE1 (norm_nonneg _) (by norm_num)
        _ = 1280 * M * S_r := by ring
        _ ≤ 1280 * M * (1 + S_r) ^ 2 := mul_le_mul_of_nonneg_left hSr_sq (by positivity)
    have ht3 : ‖cutC v * deriv (deriv shE) v‖ ≤ 72 * M * (1 + S_r) ^ 2 := by
      rw [norm_mul]
      exact (mul_le_mul hnc0 hshE2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    nlinarith only [htri, ht1, ht2, ht3, hM, h1_sq]
  exact ⟨hcd_F, hF_supp, hF0_bd, hF2_bd⟩




theorem shiftBumpHat_log_fourier_sep :
    ∃ C_sep : ℝ, 0 < C_sep ∧
      ∀ (r Δ Q : ℝ) (J : ℕ), 0 < Δ → 1 ≤ Q → 1 ≤ J →
        let W : ℝ := Real.log (4 * (J : ℝ)) + 1
        let H (ξ : ℝ) : ℂ := 𝓕 (logShiftKern r Δ Q W) ξ
        Integrable H ∧
        (∫ ξ : ℝ, ‖H ξ‖) ≤ C_sep * (W + 2) * (1 + (|r| + Δ) * ((J : ℝ) / Q)) ^ 2 ∧
        ∀ (j q : ℕ), 1 ≤ j → j ≤ J → q ∈ dyadicIoc Q →
          TripleDivisor.shiftBumpHat r Δ ((j : ℝ) / (q : ℝ)) =
            ∫ ξ : ℝ, H ξ * SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) *
              SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) := by
  obtain ⟨M, hM, hsh⟩ := TripleDivisor.shiftBumpHat_C2_bounds
  refine ⟨4 * (100000 * M), by positivity, ?_⟩
  intro r Δ Q J hΔ hQ hJ W H
  have hQpos : 0 < Q := by linarith only [hQ]
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hW_ge1 : 1 ≤ W := by
    dsimp only [W]
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 4 * (J : ℝ) by linarith only [hJ1])]
  obtain ⟨hcd_sh, hsh0, hsh1, hsh2⟩ := hsh r Δ hΔ
  let F : ℝ → ℂ := logShiftKern r Δ Q W
  set S_r : ℝ := (|r| + Δ) * ((J : ℝ) / Q)
  have hSr_nn : 0 ≤ S_r := by dsimp only [S_r]; positivity
  obtain ⟨hcd_F, hF_supp, hF0_bd, hF2_bd⟩ :=
    logShiftKern_C2_and_bounds hM hQ hJ hcd_sh hsh0 hsh1 hsh2
  have hF_cont : Continuous F := hcd_F.continuous
  have hF_cs : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv => by
      by_contra hnot; exact hv (hF_supp v hnot)
  have hF_int : Integrable F := hF_cont.integrable_of_hasCompactSupport hF_cs

  have hFhat_int (ξ : ℝ) : H ξ = ∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * F v := by
    dsimp only [H]
    rw [SwitchSqrt.fourier_real_eq_eC, intervalIntegral.integral_of_le (by linarith only [hW_ge1] : (-1 : ℝ) ≤ W + 1)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-1 : ℝ) (W + 1))]
    intro x hx
    have hnot : x ∉ Set.Icc (-1 : ℝ) (W + 1) ∨ x = -1 := by
      simp only [Set.mem_Ioc, Set.mem_Icc] at hx ⊢
      by_cases hx1 : x = -1
      · right; exact hx1
      · left; intro ⟨h1, h2⟩; exact hx ⟨lt_of_le_of_ne h1 (Ne.symm hx1), h2⟩
    rcases hnot with hnot | rfl
    · change SwitchSqrt.eC (-(x * ξ)) * F x = 0; rw [show F x = 0 from hF_supp x hnot, mul_zero]
    · dsimp only [F, logShiftKern]; rw [logCut_eq_zero_left le_rfl, Complex.ofReal_zero, zero_mul, mul_zero]
  have hbd_small (ξ : ℝ) : ‖H ξ‖ ≤ (W + 2) * M := by
    rw [hFhat_int ξ]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := W + 1)
      (C := M) (f := fun v => SwitchSqrt.eC (-(v * ξ)) * F v) fun v _ => by
        rw [norm_mul, SwitchSqrt.norm_eC, one_mul]; exact hF0_bd v
    have hlen : |(W + 1) - (-1 : ℝ)| = W + 2 := (abs_of_pos (by linarith only [hW_ge1])).trans (by ring)
    rw [hlen] at hle; linarith only [hle]
  have hbd_large (ξ : ℝ) (hξ : ξ ≠ 0) :
      ‖H ξ‖ ≤ (W + 2) * (100000 * M * (1 + S_r) ^ 2) / (4 * Real.pi ^ 2 * ξ ^ 2) := by
    rw [hFhat_int ξ]
    let c : ℂ := ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hξ))
        Complex.I_ne_zero
    have hev_deriv (v : ℝ) : HasDerivAt (fun x : ℝ => (1 / c) * SwitchSqrt.eC (-(x * ξ)))
        (SwitchSqrt.eC (-(v * ξ))) v := by
      have hr : HasDerivAt (fun x : ℝ => 2 * Real.pi * (-(x * ξ))) (-2 * Real.pi * ξ) v := by
        have h1 : HasDerivAt (fun x : ℝ => -(x * ξ)) (-ξ) v := by
          simpa using ((hasDerivAt_id v).mul_const ξ).fun_neg
        exact (h1.const_mul (2 * Real.pi)).congr_deriv (by ring)
      have hexp := (hr.ofReal_comp.mul_const Complex.I).cexp.const_mul (1 / c)
      refine hexp.congr_deriv ?_; unfold SwitchSqrt.eC; field_simp [hc_ne]; dsimp only [c]; push_cast; ring
    have hF_l : F (-1) = 0 := by dsimp only [F, logShiftKern]; rw [logCut_eq_zero_left le_rfl, Complex.ofReal_zero, zero_mul]
    have hF_r : F (W + 1) = 0 := by dsimp only [F, logShiftKern]; rw [logCut_eq_zero_right le_rfl, Complex.ofReal_zero, zero_mul]


    have hF_cd1 : ContDiff ℝ 1 (deriv F) := hcd_F.deriv' (n := 1)
    have hdF_l : deriv F (-1) = 0 := by
      have h_eq : ∀ᶠ x in nhdsWithin (-1 : ℝ) (Set.Iio (-1 : ℝ)), deriv F x = 0 := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hev : F =ᶠ[nhds x] (fun _ => (0 : ℂ)) := by
          filter_upwards [Iio_mem_nhds (Set.mem_Iio.mp hx)] with y hy
          dsimp only [F, logShiftKern]
          rw [logCut_eq_zero_left (Set.mem_Iio.mp hy).le, Complex.ofReal_zero, zero_mul]
        rw [hev.deriv_eq]; simp
      have hlim := (hF_cd1.continuous.continuousWithinAt (s := Set.Iio (-1 : ℝ)) (x := -1)).tendsto
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (h_eq.mono fun _ h => h.symm))
    have hdF_r : deriv F (W + 1) = 0 := by
      have h_eq : ∀ᶠ x in nhdsWithin (W + 1) (Set.Ioi (W + 1)), deriv F x = 0 := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hev : F =ᶠ[nhds x] (fun _ => (0 : ℂ)) := by
          filter_upwards [Ioi_mem_nhds (Set.mem_Ioi.mp hx)] with y hy
          dsimp only [F, logShiftKern]
          rw [logCut_eq_zero_right (Set.mem_Ioi.mp hy).le, Complex.ofReal_zero, zero_mul]
        rw [hev.deriv_eq]; simp
      have hlim := (hF_cd1.continuous.continuousWithinAt (s := Set.Ioi (W + 1)) (x := W + 1)).tendsto
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (h_eq.mono fun _ h => h.symm))
    have hF_d1 : ∀ x ∈ Set.uIcc (-1 : ℝ) (W + 1), HasDerivAt F (deriv F x) x := fun x _ =>
      (hcd_F.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hF_d2 : ∀ x ∈ Set.uIcc (-1 : ℝ) (W + 1), HasDerivAt (deriv F) (deriv (deriv F) x) x := fun x _ =>
      (hF_cd1.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hd1_cont : Continuous (deriv F) := hF_cd1.continuous
    have hd2_cont : Continuous (deriv (deriv F)) := (hF_cd1.deriv' (n := 0)).continuous
    have heC_cont : Continuous (fun v : ℝ => SwitchSqrt.eC (-(v * ξ))) := by unfold SwitchSqrt.eC; fun_prop
    have hibp1 : (∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * F v) =
        -(1 / c) * ∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * deriv F v := by
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := F) (u' := deriv F) (v := fun x => (1 / c) * SwitchSqrt.eC (-(x * ξ)))
        (v' := fun x => SwitchSqrt.eC (-(x * ξ))) hF_d1 (fun x _ => hev_deriv x)
        (hd1_cont.intervalIntegrable _ _) (heC_cont.intervalIntegrable _ _)
      rw [hF_r, hF_l, zero_mul, zero_mul, sub_zero, zero_sub] at h1
      have hcomm : (∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * F v) =
          ∫ v in (-1 : ℝ)..(W + 1), F v * SwitchSqrt.eC (-(v * ξ)) :=
        intervalIntegral.integral_congr fun _ _ => by ring
      rw [hcomm, h1]
      have hpull : (∫ v in (-1 : ℝ)..(W + 1), deriv F v * ((1 / c) * SwitchSqrt.eC (-(v * ξ)))) =
          (1 / c) * ∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * deriv F v := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ => by ring
      rw [hpull]; ring
    have hibp2 : (∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * deriv F v) =
        -(1 / c) * ∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * deriv (deriv F) v := by
      have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := deriv F) (u' := deriv (deriv F)) (v := fun x => (1 / c) * SwitchSqrt.eC (-(x * ξ)))
        (v' := fun x => SwitchSqrt.eC (-(x * ξ))) hF_d2 (fun x _ => hev_deriv x)
        (hd2_cont.intervalIntegrable _ _) (heC_cont.intervalIntegrable _ _)
      rw [hdF_r, hdF_l, zero_mul, zero_mul, sub_zero, zero_sub] at h2
      have hcomm : (∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * deriv F v) =
          ∫ v in (-1 : ℝ)..(W + 1), deriv F v * SwitchSqrt.eC (-(v * ξ)) :=
        intervalIntegral.integral_congr fun _ _ => by ring
      rw [hcomm, h2]
      have hpull : (∫ v in (-1 : ℝ)..(W + 1), deriv (deriv F) v * ((1 / c) * SwitchSqrt.eC (-(v * ξ)))) =
          (1 / c) * ∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * deriv (deriv F) v := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ => by ring
      rw [hpull]; ring
    rw [hibp1, hibp2, norm_mul, norm_mul, norm_neg]
    have hcnorm : ‖(1 : ℂ) / c‖ = 1 / (2 * Real.pi * |ξ|) := by
      rw [one_div, norm_inv, one_div]; dsimp only [c]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos Real.pi_pos]
    rw [hcnorm]
    have hint_le : ‖∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * deriv (deriv F) v‖ ≤
        (W + 2) * (100000 * M * (1 + S_r) ^ 2) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := W + 1)
        (C := 100000 * M * (1 + S_r) ^ 2) (f := fun v => SwitchSqrt.eC (-(v * ξ)) * deriv (deriv F) v)
        fun v hv => by
          rw [Set.uIoc_of_le (by linarith only [hW_ge1] : (-1 : ℝ) ≤ W + 1)] at hv
          rw [norm_mul, SwitchSqrt.norm_eC, one_mul]
          exact hF2_bd v hv.2
      have hlen : |(W + 1) - (-1 : ℝ)| = W + 2 := (abs_of_pos (by linarith only [hW_ge1])).trans (by ring)
      rw [hlen] at hle; linarith only [hle]
    calc (1 / (2 * Real.pi * |ξ|)) * ((1 / (2 * Real.pi * |ξ|)) *
            ‖∫ v in (-1 : ℝ)..(W + 1), SwitchSqrt.eC (-(v * ξ)) * deriv (deriv F) v‖)
        ≤ (1 / (2 * Real.pi * |ξ|)) * ((1 / (2 * Real.pi * |ξ|)) * ((W + 2) * (100000 * M * (1 + S_r) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (by positivity)) (by positivity)
      _ = (W + 2) * (100000 * M * (1 + S_r) ^ 2) / (4 * Real.pi ^ 2 * ξ ^ 2) := by
          rw [← sq_abs ξ]; field_simp [Real.pi_pos.ne', (abs_pos.mpr hξ).ne']; ring

  set B_dom : ℝ := (W + 2) * (100000 * M * (1 + S_r) ^ 2)
  have hBdom_nn : 0 ≤ B_dom := by dsimp only [B_dom]; positivity
  have hpt_dom (ξ : ℝ) : ‖H ξ‖ ≤ B_dom * SwitchSqrt.fourierMajorant ξ := by
    unfold SwitchSqrt.fourierMajorant
    have h1_sq : (1 : ℝ) ≤ (1 + S_r) ^ 2 := by nlinarith only [hSr_nn]
    split_ifs with h1le
    · rw [mul_one]
      refine (hbd_small ξ).trans ?_
      dsimp only [B_dom]
      have hW2_nn : 0 ≤ W + 2 := by linarith only [hW_ge1]
      have hM1 : M ≤ 100000 * M * (1 + S_r) ^ 2 := by nlinarith only [hM, h1_sq]
      exact mul_le_mul_of_nonneg_left hM1 hW2_nn
    · have hne : ξ ≠ 0 := by intro hz; rw [hz, abs_zero] at h1le; linarith only [h1le]
      have hpi4 : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
      refine (hbd_large ξ hne).trans ?_
      dsimp only [B_dom]
      calc B_dom / (4 * Real.pi ^ 2 * ξ ^ 2)
          = (B_dom / (4 * Real.pi ^ 2)) * (1 / ξ ^ 2) := by ring
        _ ≤ B_dom * (1 / ξ ^ 2) :=
            mul_le_mul_of_nonneg_right (div_le_self hBdom_nn hpi4) (by positivity)
  obtain ⟨hmaj_int, hmaj_eq⟩ := fourierMajorant_integrable_eq_four
  have hH_cont : Continuous H :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hF_int
  have hH_int : Integrable H :=
    (hmaj_int.const_mul B_dom).mono' hH_cont.aestronglyMeasurable (Filter.Eventually.of_forall hpt_dom)
  have hH_l1 : (∫ ξ : ℝ, ‖H ξ‖) ≤ 4 * (100000 * M) * (W + 2) * (1 + S_r) ^ 2 := by
    calc (∫ ξ : ℝ, ‖H ξ‖) ≤ ∫ ξ : ℝ, B_dom * SwitchSqrt.fourierMajorant ξ :=
          integral_mono hH_int.norm (hmaj_int.const_mul B_dom) hpt_dom
      _ = B_dom * ∫ ξ : ℝ, SwitchSqrt.fourierMajorant ξ := integral_const_mul B_dom _
      _ = 4 * (100000 * M) * (W + 2) * (1 + S_r) ^ 2 := by rw [hmaj_eq]; dsimp only [B_dom]; ring
  refine ⟨hH_int, hH_l1, ?_⟩
  intro j q hj1 hjJ hq
  have hq_lo : Q < (q : ℝ) := (Nat.floor_lt hQpos.le).mp (mem_Ioc.mp hq).1
  have hq_hi : (q : ℝ) ≤ 2 * Q := (Nat.cast_le.mpr (mem_Ioc.mp hq).2).trans (Nat.floor_le (by positivity))
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans hQpos hq_lo
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have harg_ge1 : (1 : ℝ) ≤ 4 * Q * (j : ℝ) / (q : ℝ) := by
    rw [one_le_div hq_pos]
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    nlinarith only [hq_hi, hQ, hj1R]
  have harg_le : 4 * Q * (j : ℝ) / (q : ℝ) ≤ 4 * (J : ℝ) := by
    rw [div_le_iff₀ hq_pos]
    have hjJR : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
    nlinarith only [hq_lo, hQpos, hjJR, hJpos]
  let v : ℝ := Real.log (4 * Q * (j : ℝ) / (q : ℝ))
  have hv0 : 0 ≤ v := Real.log_nonneg harg_ge1
  have hvW : v ≤ W := (Real.log_le_log (by positivity) harg_le).trans (by dsimp only [W]; linarith only)
  have hFv : F v = TripleDivisor.shiftBumpHat r Δ ((j : ℝ) / (q : ℝ)) := by
    dsimp only [F, logShiftKern, v]
    rw [logCut_eq_one hv0 hvW, Complex.ofReal_one, one_mul, Real.exp_log (by positivity)]
    congr 1; field_simp [hQpos.ne', hq_pos.ne']
  have hinv := congrFun (hF_cont.fourierInv_fourier_eq hF_int hH_int) v
  rw [← hFv, ← hinv, SwitchSqrt.fourierInv_real_eq_eC]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hv_sub : v = Real.log (4 * Q * (j : ℝ)) - Real.log (q : ℝ) :=
    Real.log_div (by positivity) hq_pos.ne'
  have hec : SwitchSqrt.eC (ξ * v) =
      SwitchSqrt.eC (ξ * Real.log (4 * Q * (j : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) := by
    rw [← SwitchSqrt.eC_add, hv_sub]; congr 1; ring
  dsimp only [H, F]; rw [hec]; ring

end
end Conjectures.Goldbach.Maynard11over21.TripleSmooth

