import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CosetLograngeAp
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMHeckeDefs
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMArithmetic

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField MeasureTheory Finset Complex Filter Topology Set
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}
variable {δ D : ℝ}

lemma qDirSum_eq_sum_qDirCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) :
    qDirSum ξ N = ∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n :=
  sum_idealBall_eq_sum_norm N ξ

lemma norm_qDirSum_floor_le (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖qDirSum ξ ⌊t⌋₊‖ ≤ D * t ^ (1 - δ) := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  by_cases hn : ⌊t⌋₊ = 0
  · have hzero : qDirSum ξ 0 = 0 := by
      rw [qDirSum_eq_sum_qDirCoeff]
      simp
    rw [hn, hzero, norm_zero]
    exact mul_nonneg hD0 (Real.rpow_nonneg ht _)
  exact (hb _ (Nat.one_le_iff_ne_zero.mpr hn)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le ht)
      (by linarith only [hδ'])) hD0)

lemma measurable_qDirSum_floor (ξ : Ideal (𝓞 K) →*₀ ℂ) :
    Measurable (fun t : ℝ => qDirSum ξ ⌊t⌋₊) :=
  (measurable_of_countable (fun N : ℕ => qDirSum ξ N)).comp Nat.measurable_floor

lemma qTail_integrable (_hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 - δ < s.re) :
    IntegrableOn (fun t : ℝ => qDirSum ξ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))) (Set.Ioi u) := by
  have hp : (1 - δ) - s.re - 1 < -1 := by linarith only [hs]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul D
  have hm_pow : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi u)) :=
    (integrableOn_Ioi_cpow_of_lt (by simp only [neg_re, add_re, one_re]; linarith only [hs, hδ']) hu).aestronglyMeasurable
  refine hi.mono' ((measurable_qDirSum_floor ξ).aestronglyMeasurable.restrict.mul hm_pow) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := hu.trans ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
  simp only [neg_re, add_re, one_re]
  calc ‖qDirSum ξ ⌊t⌋₊‖ * t ^ (-(s.re + 1))
      ≤ (D * t ^ (1 - δ)) * t ^ (-(s.re + 1)) :=
        mul_le_mul_of_nonneg_right (norm_qDirSum_floor_le hδ' hD hb htpos.le)
          (Real.rpow_nonneg htpos.le _)
    _ = D * t ^ ((1 - δ) - s.re - 1) := by
        rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring

lemma qTail_norm_le (_hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 - δ < s.re) :
    ‖qTail ξ u s‖ ≤
      D *
        u ^ ((1 - δ) - s.re) / (s.re - (1 - δ)) := by
  have hp : (1 - δ) - s.re - 1 < -1 := by linarith only [hs]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul D
  calc ‖qTail ξ u s‖
      ≤ ∫ t in Set.Ioi u, D * t ^ ((1 - δ) - s.re - 1) := by
        apply norm_integral_le_of_norm_le hi
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := hu.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
        simp only [neg_re, add_re, one_re]
        calc ‖qDirSum ξ ⌊t⌋₊‖ * t ^ (-(s.re + 1))
            ≤ (D * t ^ (1 - δ)) * t ^ (-(s.re + 1)) :=
              mul_le_mul_of_nonneg_right (norm_qDirSum_floor_le hδ' hD hb htpos.le)
                (Real.rpow_nonneg htpos.le _)
          _ = D * t ^ ((1 - δ) - s.re - 1) := by
              rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring
    _ = D * (-u ^ ((1 - δ) - s.re - 1 + 1) / ((1 - δ) - s.re - 1 + 1)) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hu]
    _ = D * u ^ ((1 - δ) - s.re) / (s.re - (1 - δ)) := by
        have h1 : (1 - δ) - s.re - 1 + 1 = (1 - δ) - s.re := by ring
        rw [h1]
        have hne1 : (1 - δ) - s.re ≠ 0 := by linarith only [hs]
        have hne2 : s.re - (1 - δ) ≠ 0 := by linarith only [hs]
        have hneg : -u ^ ((1 - δ) - s.re) / ((1 - δ) - s.re) =
            u ^ ((1 - δ) - s.re) / (s.re - (1 - δ)) := by
          rw [div_eq_div_iff hne1 hne2]; ring
        rw [hneg]; ring

lemma qTail_eq_mellin (ξ : Ideal (𝓞 K) →*₀ ℂ) {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    qTail ξ u s = mellin ((Set.Ioi u).indicator (fun t : ℝ => qDirSum ξ ⌊t⌋₊)) (-s) := by
  rw [mellin]
  simp_rw [← Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have he : Set.Ioi u ∩ Set.Ioi 0 = Set.Ioi u := Set.inter_eq_left.2 fun t ht => hu.trans_lt ht
  rw [he]
  unfold qTail
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2; ring

lemma qTail_differentiableAt (_hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 - δ < s.re) :
    DifferentiableAt ℂ (qTail ξ u) s := by
  let B : ℝ → ℂ := (Set.Ioi u).indicator (fun t => qDirSum ξ ⌊t⌋₊)
  have hm : Measurable B := (measurable_qDirSum_floor ξ).indicator measurableSet_Ioi
  have hBbound : ∀ t : ℝ, 0 ≤ t → ‖B t‖ ≤ D * t ^ (1 - δ) := by
    intro t ht
    by_cases htu : t ∈ Set.Ioi u
    · simp only [B, Set.indicator_of_mem htu]
      exact norm_qDirSum_floor_le hδ' hD hb ht
    · simp only [B, Set.indicator_of_notMem htu, norm_zero]
      exact mul_nonneg (zero_le_one.trans hD) (Real.rpow_nonneg ht _)
  have hloc : LocallyIntegrableOn B (Set.Ioi 0) := by
    intro x hx
    have hmem : Set.Ioo (0 : ℝ) (x + 1) ∈ 𝓝[Set.Ioi 0] x :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hx (by linarith only))
    refine ⟨Set.Ioo (0 : ℝ) (x + 1), hmem, ?_⟩
    have hconst : IntegrableOn (fun _ : ℝ => D * (x + 1) ^ (1 - δ))
        (Set.Ioo (0 : ℝ) (x + 1)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hconst.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 ≤ t := ht.1.le
    calc ‖B t‖ ≤ D * t ^ (1 - δ) := hBbound t ht0
      _ ≤ D * (x + 1) ^ (1 - δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 ht.2.le (by linarith only [hδ']))
            (zero_le_one.trans hD)
  have htop : B =O[atTop] (fun t : ℝ => t ^ (-(-(1 - δ)))) := by
    refine Asymptotics.isBigO_iff.2 ⟨D, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht _)]
    exact hBbound t ht
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    refine Asymptotics.isBigO_iff.2 ⟨0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B, not_lt.2 ht.le]
  have hd_mel := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simp only [neg_re]; linarith only [hs] : (-s).re < -(1 - δ))
    hbot (by simp only [neg_re]; linarith only : -s.re - 1 < (-s).re)
  have heq : qTail ξ u = fun z => mellin B (-z) := funext (qTail_eq_mellin ξ hu.le)
  rw [heq]
  exact hd_mel.comp s differentiableAt_id.neg

lemma qLFunction_differentiableAt (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {s : ℂ} (hs : 1 - δ < s.re) :
    DifferentiableAt ℂ (qLFunction ξ) s :=
  differentiableAt_id.mul (qTail_differentiableAt hδ hδ' hD hb zero_lt_one hs)

lemma qLFunction_analyticAt (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {s : ℂ} (hs : 1 - δ < s.re) :
    AnalyticAt ℂ (qLFunction ξ) s := by
  have hopen : IsOpen {z : ℂ | (1 - δ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (qLFunction ξ) {z : ℂ | (1 - δ) < z.re} :=
    fun z hz => (qLFunction_differentiableAt hδ hδ' hD hb hz).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hs)

lemma qLFunction_cutoff (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 - δ < s.re) :
    qLFunction ξ s = (∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n * (n : ℂ) ^ (-s)) -
      qDirSum ξ N * (N : ℂ) ^ (-s) + s * qTail ξ N s := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hi := qTail_integrable hδ hδ' hD hb zero_lt_one hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have h0 : qDirCoeff ξ 0 = 0 := by
    unfold qDirCoeff
    refine Finset.sum_eq_zero fun I hI => ?_
    obtain ⟨hne, heq⟩ := mem_idealLayer.mp hI
    exact (hne (Ideal.absNorm_eq_zero_iff.mp heq)).elim
  have hab := OAI.LargePrimeGaps.weighted_sum_abel h0 hN (by linarith only [hs, hδ'])
  have hint : (∫ t in (1 : ℝ)..(N : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, qDirCoeff ξ n) * (t : ℂ) ^ (-(s + 1))) =
      qTail ξ 1 s - qTail ξ N s := by
    have hcongr : (∫ t in (1 : ℝ)..(N : ℝ),
        (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, qDirCoeff ξ n) * (t : ℂ) ^ (-(s + 1))) =
        ∫ t in (1 : ℝ)..(N : ℝ), qDirSum ξ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) :=
      intervalIntegral.integral_congr fun t _ => by rw [qDirSum_eq_sum_qDirCoeff]
    rw [hcongr, ← htail]
    rfl
  rw [hint, ← qDirSum_eq_sum_qDirCoeff] at hab
  unfold qLFunction
  linear_combination -hab

end CMGold
end
