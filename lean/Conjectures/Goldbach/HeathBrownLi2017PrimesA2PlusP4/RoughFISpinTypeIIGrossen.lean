import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIIGrossenCore

/-!
# Full-Frequency Grossencharacter Siegel–Walfisz (`gaussian_grossen_primeInterval_ap_sw_allM`)

Builds analytic continuation `gGrossenLFunctionM`, uniform strip lower bound
`gGrossenLFunctionM_strip_lower` (no Siegel zero for `¬ 4 ∣ m`), Riesz–Mellin inversion,
and unweighted prime-annulus Siegel–Walfisz `gaussian_grossen_primeInterval_ap_sw_allM`
for ALL integer angular frequencies `m : ℤ`.
-/

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

noncomputable section

section AllFreqGrossenSW

open GaussianChen

/-! ### Analytic Continuation, Strip Lower Bound, and Prime Annulus SW for `¬ 4 ∣ m` -/

lemma norm_gGrossenDirSumM_floor_le {d : GaussianInt} (hd : d ≠ 0) {m : ℤ}
    (hm : ¬ (4 : ℤ) ∣ m) {χ : GaussianChar d} (hc : IsCompatChar m χ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖gGrossenDirSumM χ m ⌊t⌋₊‖ ≤ 1000 * ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) * t ^ (1 / 2 : ℝ) := by
  calc ‖gGrossenDirSumM χ m ⌊t⌋₊‖
      ≤ 1000 * ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) * Real.sqrt (⌊t⌋₊ : ℝ) :=
        norm_gGrossenDirSumM_le hd hm hc ⌊t⌋₊
    _ ≤ 1000 * ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) * Real.sqrt t :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le ht)) (by positivity)
    _ = 1000 * ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) * t ^ (1 / 2 : ℝ) := by
        congr 1; exact Real.sqrt_eq_rpow t

def gGrossenTailM {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi u, gGrossenDirSumM χ m ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))

def gGrossenLFunctionM {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (s : ℂ) : ℂ :=
  s * gGrossenTailM χ m 1 s

private lemma gGrossenTailM_integrable {d : GaussianInt} (hd : d ≠ 0) {m : ℤ}
    (hm : ¬ (4 : ℤ) ∣ m) {χ : GaussianChar d} (hc : IsCompatChar m χ)
    {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 / 2 < s.re) :
    IntegrableOn (fun t : ℝ => gGrossenDirSumM χ m ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))) (Set.Ioi u) := by
  have hp : (1 / 2 : ℝ) - s.re - 1 < -1 := by linarith only [hs]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul
    (1000 * ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ))
  have hm_pow : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi u)) :=
    (integrableOn_Ioi_cpow_of_lt (by simp only [neg_re, add_re, one_re]; linarith only [hs]) hu).aestronglyMeasurable
  have hm_sum : Measurable (fun t : ℝ => gGrossenDirSumM χ m ⌊t⌋₊) :=
    (measurable_of_countable (fun N : ℕ => gGrossenDirSumM χ m N)).comp Nat.measurable_floor
  refine hi.mono' (hm_sum.aestronglyMeasurable.restrict.mul hm_pow) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := hu.trans ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
  simp only [neg_re, add_re, one_re]
  calc ‖gGrossenDirSumM χ m ⌊t⌋₊‖ * t ^ (-(s.re + 1))
      ≤ (1000 * ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) * t ^ (1 / 2 : ℝ)) * t ^ (-(s.re + 1)) :=
        mul_le_mul_of_nonneg_right (norm_gGrossenDirSumM_floor_le hd hm hc htpos.le)
          (Real.rpow_nonneg htpos.le _)
    _ = 1000 * ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) * t ^ ((1 / 2 : ℝ) - s.re - 1) := by
        rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring

private lemma gGrossenTailM_norm_le {d : GaussianInt} (hd : d ≠ 0) {m : ℤ}
    (hm : ¬ (4 : ℤ) ∣ m) {χ : GaussianChar d} (hc : IsCompatChar m χ)
    {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖gGrossenTailM χ m u s‖ ≤
      1000 * ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) * u ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2) := by
  have hp : (1 / 2 : ℝ) - s.re - 1 < -1 := by linarith only [hs]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul
    (1000 * ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ))
  calc ‖gGrossenTailM χ m u s‖
      ≤ ∫ t in Set.Ioi u, 1000 * ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) *
          t ^ ((1 / 2 : ℝ) - s.re - 1) := by
        apply norm_integral_le_of_norm_le hi
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := hu.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
        simp only [neg_re, add_re, one_re]
        calc ‖gGrossenDirSumM χ m ⌊t⌋₊‖ * t ^ (-(s.re + 1))
            ≤ (1000 * ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) * t ^ (1 / 2 : ℝ)) * t ^ (-(s.re + 1)) :=
              mul_le_mul_of_nonneg_right (norm_gGrossenDirSumM_floor_le hd hm hc htpos.le)
                (Real.rpow_nonneg htpos.le _)
          _ = 1000 * ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) * t ^ ((1 / 2 : ℝ) - s.re - 1) := by
              rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring
    _ = 1000 * ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) *
          (-u ^ ((1 / 2 : ℝ) - s.re - 1 + 1) / ((1 / 2 : ℝ) - s.re - 1 + 1)) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hu]
    _ = 1000 * ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) * u ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2) := by
        have h1 : (1 / 2 : ℝ) - s.re - 1 + 1 = (1 / 2 : ℝ) - s.re := by ring
        rw [h1]
        have hneg : -u ^ ((1 / 2 : ℝ) - s.re) / ((1 / 2 : ℝ) - s.re) =
            u ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2) := by
          rw [div_eq_div_iff (by linarith only [hs]) (by linarith only [hs])]; ring
        rw [hneg]; ring

private lemma gGrossenTailM_differentiableAt {d : GaussianInt} (hd : d ≠ 0) {m : ℤ}
    (hm : ¬ (4 : ℤ) ∣ m) {χ : GaussianChar d} (hc : IsCompatChar m χ)
    {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (gGrossenTailM χ m u) s := by
  let C0 : ℝ := 1000 * ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ)
  let B : ℝ → ℂ := (Set.Ioi u).indicator (fun t => gGrossenDirSumM χ m ⌊t⌋₊)
  have hmB : Measurable B :=
    ((measurable_of_countable (fun N : ℕ => gGrossenDirSumM χ m N)).comp Nat.measurable_floor).indicator
      measurableSet_Ioi
  have hBbound : ∀ t : ℝ, 0 ≤ t → ‖B t‖ ≤ C0 * t ^ (1 / 2 : ℝ) := fun t ht => by
    by_cases htu : t ∈ Set.Ioi u
    · simp only [B, Set.indicator_of_mem htu]; exact norm_gGrossenDirSumM_floor_le hd hm hc ht
    · simp only [B, Set.indicator_of_notMem htu, norm_zero]
      exact mul_nonneg (by dsimp [C0]; positivity) (Real.rpow_nonneg ht _)
  have hloc : LocallyIntegrableOn B (Set.Ioi 0) := fun x hx => by
    refine ⟨Set.Ioo (0 : ℝ) (x + 1), nhdsWithin_le_nhds (Ioo_mem_nhds hx (by linarith only)), ?_⟩
    refine (integrableOn_const (C := C0 * (x + 1) ^ (1 / 2 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono'
      hmB.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hBbound t ht.1.le).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.1.le ht.2.le (by norm_num)) (by dsimp [C0]; positivity))
  have htop : B =O[atTop] (fun t : ℝ => t ^ (-(-(1 / 2 : ℝ)))) := by
    refine Asymptotics.isBigO_iff.2 ⟨C0, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht _)]
    exact hBbound t ht
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    refine Asymptotics.isBigO_iff.2 ⟨0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    have hnot : t ∉ Set.Ioi u := Set.notMem_Ioi.2 ht.le
    rw [show B t = 0 from Set.indicator_of_notMem hnot _, norm_zero, zero_mul]
  have hd_mel := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simp only [neg_re]; linarith only [hs] : (-s).re < -(1 / 2 : ℝ))
    hbot (by simp only [neg_re]; linarith only : -s.re - 1 < (-s).re)
  have heq : gGrossenTailM χ m u = fun z => mellin B (-z) := funext fun z => by
    rw [mellin]; dsimp only [B]; simp_rw [← Set.indicator_smul]
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    rw [Set.inter_eq_left.2 fun t ht => hu.le.trans_lt ht]
    unfold gGrossenTailM
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [smul_eq_mul]; rw [mul_comm]; congr 2; ring
  rw [heq]; exact hd_mel.comp s differentiableAt_id.neg

private lemma gGrossenLFunctionM_differentiableAt {d : GaussianInt} (hd : d ≠ 0) {m : ℤ}
    (hm : ¬ (4 : ℤ) ∣ m) {χ : GaussianChar d} (hc : IsCompatChar m χ)
    {s : ℂ} (hs : 1 / 2 < s.re) : DifferentiableAt ℂ (gGrossenLFunctionM χ m) s :=
  differentiableAt_id.mul (gGrossenTailM_differentiableAt hd hm hc zero_lt_one hs)

private lemma gGrossenLFunctionM_analyticAt {d : GaussianInt} (hd : d ≠ 0) {m : ℤ}
    (hm : ¬ (4 : ℤ) ∣ m) {χ : GaussianChar d} (hc : IsCompatChar m χ)
    {s : ℂ} (hs : 1 / 2 < s.re) : AnalyticAt ℂ (gGrossenLFunctionM χ m) s := by
  have hopen : IsOpen {z : ℂ | (1 / 2 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (gGrossenLFunctionM χ m) {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    fun z hz => (gGrossenLFunctionM_differentiableAt hd hm hc hz).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hs)

private lemma gGrossenLFunctionM_eq_LSeries {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (m : ℤ) {s : ℂ} (hs : 1 < s.re) :
    gGrossenLFunctionM χ m s = LSeries (gGrossenDirCoeffM χ m) s := by
  have hO : (fun n : ℕ => ∑ j ∈ Finset.Icc 1 n, ‖gGrossenDirCoeffM χ m j‖) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.2 ⟨20, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [Real.rpow_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    calc ∑ j ∈ Finset.Icc 1 n, ‖gGrossenDirCoeffM χ m j‖
        ≤ ∑ j ∈ Finset.Icc 1 n, (gRepCount j : ℝ) :=
          Finset.sum_le_sum fun j _ => norm_gGrossenDirCoeffM_le hd χ m j
      _ = ((gPrimaryBall n).card : ℝ) := by rw [card_gPrimaryBall_eq_sum_gRepCount, Nat.cast_sum]
      _ ≤ 20 * (n : ℝ) := card_gPrimaryBall_le_twenty hn
  rw [LSeries_eq_mul_integral' (gGrossenDirCoeffM χ m) zero_le_one hs hO]
  unfold gGrossenLFunctionM gGrossenTailM
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [gGrossenDirSumM_eq_sum_coeff]

private lemma gGrossenLFunctionM_cutoff {d : GaussianInt} (hd : d ≠ 0) {m : ℤ}
    (hm : ¬ (4 : ℤ) ∣ m) {χ : GaussianChar d} (hc : IsCompatChar m χ)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 / 2 < s.re) :
    gGrossenLFunctionM χ m s =
      (∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeffM χ m n * (n : ℂ) ^ (-s)) -
      gGrossenDirSumM χ m N * (N : ℂ) ^ (-s) + s * gGrossenTailM χ m N s := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hi := gGrossenTailM_integrable hd hm hc zero_lt_one hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hab := OAI.LargePrimeGaps.weighted_sum_abel (gGrossenDirCoeffM_zero χ m) hN (by linarith only [hs])
  have hint : (∫ t in (1 : ℝ)..(N : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, gGrossenDirCoeffM χ m n) * (t : ℂ) ^ (-(s + 1))) =
      gGrossenTailM χ m 1 s - gGrossenTailM χ m N s := by
    have hcongr : (∫ t in (1 : ℝ)..(N : ℝ),
        (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, gGrossenDirCoeffM χ m n) * (t : ℂ) ^ (-(s + 1))) =
        ∫ t in (1 : ℝ)..(N : ℝ), gGrossenDirSumM χ m ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) :=
      intervalIntegral.integral_congr fun t _ => by rw [gGrossenDirSumM_eq_sum_coeff]
    rw [hcongr, ← htail]; rfl
  rw [hint, ← gGrossenDirSumM_eq_sum_coeff] at hab
  unfold gGrossenLFunctionM
  linear_combination -hab

private theorem gGrossenLFunctionM_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ m : ℤ, ¬ (4 : ℤ) ∣ m →
      ∀ (χ : GaussianChar d), IsCompatChar m χ → ∀ s : ℂ, 1 - ε ≤ s.re →
        ‖gGrossenLFunctionM χ m s‖ ≤
          K * ((((m.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * ε) := by
  have hsumm : Summable (fun n : ℕ => (gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) := by
    have hL := (LSeriesSummable_gRepCount (s := ((1 + ε : ℝ) : ℂ)) (by simp; linarith only [hε])).norm
    refine hL.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [gRepCount_zero]
    · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, Complex.ofReal_re,
        div_eq_mul_inv, ← Real.rpow_neg hnpos.le]
      congr 2; ring
  let Sε : ℝ := ∑' n : ℕ, (gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)
  have hSε : 0 ≤ Sε := tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let K₀ : ℝ := Sε + 5000
  have hK₀ : 0 < K₀ := by dsimp [K₀]; linarith only [hSε]
  refine ⟨K₀ * (2 : ℝ) ^ (2 * ε), by positivity, fun d hd m hm χ hc s hs => ?_⟩
  have hd1 : (1 : ℝ) ≤ gnorm d := by exact_mod_cast (gnorm_pos_iff d).2 hd
  let M : ℝ := ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ)
  have hM1 : 1 ≤ M := by dsimp [M]; nlinarith [Nat.cast_nonneg (α := ℝ) m.natAbs, hd1]
  let B : ℝ := M ^ 2 * (‖s‖ + 2) ^ 2
  have hB : 4 ≤ B := by
    dsimp [B]; nlinarith [show (1 : ℝ) ≤ M ^ 2 by nlinarith, show (4 : ℝ) ≤ (‖s‖ + 2) ^ 2 by nlinarith [norm_nonneg s]]
  have hBpos : 0 < B := by linarith only [hB]
  let N : ℕ := ⌈B⌉₊
  have hBN : B ≤ (N : ℝ) := Nat.le_ceil B
  have hN2 : (N : ℝ) ≤ 2 * B := by
    have : (N : ℝ) < B + 1 := Nat.ceil_lt_add_one hBpos.le
    linarith only [this, hB]
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by linarith only [hB, hBN]
    exact_mod_cast this
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNP : (0 : ℝ) < N := by linarith only [hNR]
  have hs_quarter : 3 / 4 ≤ s.re := by linarith only [hs, hε1]
  have hs_half : 1 / 2 < s.re := by linarith only [hs_quarter]
  rw [gGrossenLFunctionM_cutoff hd hm hc hN1 hs_half]
  have hterm1 : ‖∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeffM χ m n * (n : ℂ) ^ (-s)‖ ≤ Sε * (N : ℝ) ^ (2 * ε) := by
    calc ‖∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeffM χ m n * (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖gGrossenDirCoeffM χ m n * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε) * (N : ℝ) ^ (2 * ε) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
          have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hn).2
          have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnp, Complex.neg_re]
          have hpow : (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-1 - ε) * (N : ℝ) ^ (2 * ε) := by
            have h1 : (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-1 + ε) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith only [hs])
            have h2 : (n : ℝ) ^ (-1 + ε) = (n : ℝ) ^ (-1 - ε) * (n : ℝ) ^ (2 * ε) := by
              rw [← Real.rpow_add hnp]; congr 1; ring
            have h3 : (n : ℝ) ^ (2 * ε) ≤ (N : ℝ) ^ (2 * ε) := Real.rpow_le_rpow hnp.le hnN (by positivity)
            calc (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-1 - ε) * (n : ℝ) ^ (2 * ε) := h2 ▸ h1
              _ ≤ (n : ℝ) ^ (-1 - ε) * (N : ℝ) ^ (2 * ε) := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hnp.le _)
          calc ‖gGrossenDirCoeffM χ m n‖ * (n : ℝ) ^ (-s.re)
              ≤ (gRepCount n : ℝ) * ((n : ℝ) ^ (-1 - ε) * (N : ℝ) ^ (2 * ε)) :=
                mul_le_mul (norm_gGrossenDirCoeffM_le hd χ m n) hpow (Real.rpow_nonneg hnp.le _) (Nat.cast_nonneg _)
            _ = (gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε) * (N : ℝ) ^ (2 * ε) := by ring
      _ = (∑ n ∈ Finset.Icc 1 N, (gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) * (N : ℝ) ^ (2 * ε) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ Sε * (N : ℝ) ^ (2 * ε) := mul_le_mul_of_nonneg_right
          (hsumm.sum_le_tsum (Finset.Icc 1 N) fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg hNP.le _)
  have hM_le_rtN : M ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    refine (Real.le_sqrt (by positivity) hNP.le).2 ?_
    have : M ^ 2 ≤ B := by dsimp [B]; nlinarith [sq_nonneg M, show (1 : ℝ) ≤ (‖s‖ + 2) ^ 2 by nlinarith [norm_nonneg s]]
    exact this.trans hBN
  have hterm2 : ‖gGrossenDirSumM χ m N * (N : ℂ) ^ (-s)‖ ≤ 1000 * (N : ℝ) ^ (2 * ε) := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNP, Complex.neg_re]
    have h1 := norm_gGrossenDirSumM_floor_le hd hm hc hNP.le
    rw [Nat.floor_natCast] at h1
    calc ‖gGrossenDirSumM χ m N‖ * (N : ℝ) ^ (-s.re)
        ≤ (1000 * M * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (-s.re) := by
          dsimp [M]; rw [← mul_assoc 1000]; exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNP.le _)
      _ ≤ (1000 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (-s.re) := by gcongr
      _ = 1000 * (N : ℝ) ^ (1 - s.re) := by
          rw [mul_assoc 1000, mul_assoc 1000, ← Real.rpow_add hNP, ← Real.rpow_add hNP]; congr 2; ring
      _ ≤ 1000 * (N : ℝ) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNR (by linarith only [hs, hε])) (by norm_num)
  have hterm3 : ‖s * gGrossenTailM χ m N s‖ ≤ 4000 * (N : ℝ) ^ (2 * ε) := by
    rw [norm_mul]
    have htl := gGrossenTailM_norm_le hd hm hc hNP hs_half
    have hsM : ‖s‖ * M ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine (Real.le_sqrt (by positivity) hNP.le).2 ?_
      have : (‖s‖ * M) ^ 2 ≤ B := by
        rw [mul_pow]; dsimp [B]; nlinarith [sq_nonneg M, show ‖s‖ ^ 2 ≤ (‖s‖ + 2) ^ 2 by nlinarith [norm_nonneg s]]
      exact this.trans hBN
    have hdiv4 : 1 / (s.re - 1 / 2) ≤ 4 := by
      rw [div_le_iff₀ (by linarith only [hs_quarter])]; linarith only [hs_quarter]
    calc ‖s‖ * ‖gGrossenTailM χ m N s‖
        ≤ ‖s‖ * (1000 * M * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2)) := by
          dsimp [M]; rw [← mul_assoc 1000]; exact mul_le_mul_of_nonneg_left htl (norm_nonneg s)
      _ = 1000 * (‖s‖ * M) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) * (1 / (s.re - 1 / 2)) := by ring
      _ ≤ 1000 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) * 4 := by gcongr
      _ = 4000 * (N : ℝ) ^ (1 - s.re) := by
          rw [show 1000 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) * 4 =
            4000 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re)) by ring,
            ← Real.rpow_add hNP]; congr 2; ring
      _ ≤ 4000 * (N : ℝ) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNR (by linarith only [hs, hε])) (by norm_num)
  calc ‖(∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeffM χ m n * (n : ℂ) ^ (-s)) -
          gGrossenDirSumM χ m N * (N : ℂ) ^ (-s) + s * gGrossenTailM χ m N s‖
      ≤ (‖∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeffM χ m n * (n : ℂ) ^ (-s)‖ +
          ‖gGrossenDirSumM χ m N * (N : ℂ) ^ (-s)‖) + ‖s * gGrossenTailM χ m N s‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ K₀ * (N : ℝ) ^ (2 * ε) := by dsimp [K₀]; linarith only [hterm1, hterm2, hterm3]
    _ ≤ K₀ * (2 * B) ^ (2 * ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hNP.le hN2 (by positivity)) hK₀.le
    _ = K₀ * (2 : ℝ) ^ (2 * ε) * B ^ (2 * ε) := by rw [Real.mul_rpow (by norm_num) hBpos.le]; ring

private theorem deriv_gGrossenLFunctionM_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ m : ℤ, ¬ (4 : ℤ) ∣ m →
      ∀ (χ : GaussianChar d), IsCompatChar m χ → ∀ s : ℂ, 1 - ε / 2 ≤ s.re →
        ‖deriv (gGrossenLFunctionM χ m) s‖ ≤
          K * ((((m.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * ε) := by
  obtain ⟨K, hK, hb⟩ := gGrossenLFunctionM_norm_small_power hε hε1
  refine ⟨K * (4 : ℝ) ^ (2 * ε) / (ε / 2), by positivity, fun d hd m hm χ hc s hs => ?_⟩
  have hε2 : 0 < ε / 2 := by positivity
  have hre : ∀ z : ℂ, dist z s ≤ ε / 2 → 1 - ε ≤ z.re := fun z hz => by
    have hd' := Complex.re_le_norm (s - z)
    rw [Complex.sub_re, ← dist_eq_norm, dist_comm] at hd'; linarith only [hd', hz, hs]
  have hdiff : DiffContOnCl ℂ (gGrossenLFunctionM χ m) (Metric.ball s (ε / 2)) := by
    apply DifferentiableOn.diffContOnCl; rw [closure_ball _ hε2.ne']
    intro z hz
    exact (gGrossenLFunctionM_differentiableAt hd hm hc (by linarith only [hre z (Metric.mem_closedBall.1 hz), hε1])).differentiableWithinAt
  have hbnd : ∀ z ∈ Metric.sphere s (ε / 2),
      ‖gGrossenLFunctionM χ m z‖ ≤
        K * (4 : ℝ) ^ (2 * ε) * ((((m.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * ε) := fun z hz => by
    have hdist := Metric.mem_sphere.1 hz
    have hnorm : ‖z‖ + 2 ≤ 2 * (‖s‖ + 2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z - s) s
      rw [hdist] at this; linarith only [this, hε1, norm_nonneg s]
    have hsq : (((m.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖z‖ + 2) ^ 2 ≤
        4 * ((((m.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2) := by
      have hsq' : (‖z‖ + 2) ^ 2 ≤ 4 * (‖s‖ + 2) ^ 2 := by nlinarith [hnorm, norm_nonneg z, norm_nonneg s]
      nlinarith [sq_nonneg (((m.natAbs : ℝ) + 1) * (gnorm d : ℝ))]
    calc ‖gGrossenLFunctionM χ m z‖
        ≤ K * ((((m.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖z‖ + 2) ^ 2) ^ (2 * ε) :=
          hb d hd m hm χ hc z (hre z hdist.le)
      _ ≤ K * (4 * ((((m.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2)) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsq (by positivity)) hK.le
      _ = K * (4 : ℝ) ^ (2 * ε) *
            ((((m.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * ε) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
  convert Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hdiff hbnd using 1; ring

private lemma gGrossenM_line_upper_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (m : ℤ) (t : ℝ), ¬ (4 : ℤ) ∣ m →
      (∀ (χ : GaussianChar d), IsCompatChar m χ →
        ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
          ‖gGrossenLFunctionM χ m s‖ ≤
            K * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε ∧
          ‖deriv (gGrossenLFunctionM χ m) s‖ ≤
            K * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε) ∧
      (∀ (χ : GaussianChar d), IsCompatChar m χ →
        ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
          ‖LSeries (gGrossenDirCoeffM (χ ^ 2) (2 * m)) s‖ ≤
            K * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε) ∧
      (∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
        ‖LSeries (gDirCoeff (1 : GaussianChar d)) s‖ ≤
          K * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε * (1 + 1 / ‖s - 1‖)) := by
  obtain ⟨K1, hK1, hb1⟩ := gGrossenLFunctionM_norm_small_power (ε := ε / 4) (by linarith) (by linarith)
  obtain ⟨K2, hK2, hb2⟩ := deriv_gGrossenLFunctionM_norm_small_power (ε := ε / 4) (by linarith) (by linarith)
  obtain ⟨K3, hK3, hb3⟩ := gGrossenLFunction_norm_small_power (ε := ε / 4) (by linarith) (by linarith)
  obtain ⟨Ce, hCe, hbE⟩ := norm_gEulerFactor_le_rpow (ε := ε / 2) (by linarith)
  obtain ⟨Kz, hKz_ge1, hbZ⟩ := OAI.LargePrimeGaps.zetaRegular_bounds (ε := ε / 4) (by linarith) (by linarith)
  obtain ⟨Kc, hKc_ge1, hbC⟩ := OAI.LargePrimeGaps.character_line_bounds (ε := ε / 4) (by linarith) (by linarith)
  have hKz : 0 < Kz := by linarith only [hKz_ge1]
  have hKc : 0 < Kc := by linarith only [hKc_ge1]
  let K : ℝ := max 1 ((K1 + K2 + K3) * (64 : ℝ) ^ (ε / 2) + Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2))
  refine ⟨K, le_max_left _ _, fun d hd m t hm => ?_⟩
  have hX_box : ∀ (r : ℤ), r.natAbs ≤ 2 * m.natAbs → ∀ s : ℂ, ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ((((r.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * (ε / 4)) ≤
        (64 : ℝ) ^ (ε / 2) * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε := fun r hr s hn => by
    have hr1 : (r.natAbs : ℝ) + 1 ≤ 2 * ((m.natAbs : ℝ) + 2) := by
      have : (r.natAbs : ℝ) ≤ 2 * (m.natAbs : ℝ) := by exact_mod_cast hr
      linarith
    have hprod : ((r.natAbs : ℝ) + 1) * (gnorm d : ℝ) * (‖s‖ + 2) ≤
        8 * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) := by
      have hdg : (gnorm d : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith
      calc ((r.natAbs : ℝ) + 1) * (gnorm d : ℝ) * (‖s‖ + 2)
          ≤ (2 * ((m.natAbs : ℝ) + 2)) * ((gnorm d : ℝ) + 2) * (4 * (|t| + 2)) :=
            mul_le_mul (mul_le_mul hr1 hdg (Nat.cast_nonneg _) (by positivity)) hn (by positivity) (by positivity)
        _ = 8 * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) := by ring
    have hsq : (((r.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2 ≤
        64 * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ 2 := by
      have hsq' := pow_le_pow_left₀ (by positivity) hprod 2
      simpa only [mul_pow, show (8 : ℝ) ^ 2 = 64 by norm_num] using hsq'
    calc ((((r.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * (ε / 4))
        ≤ (64 * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ 2) ^ (ε / 2) := by
          rw [show 2 * (ε / 4) = ε / 2 by ring]
          exact Real.rpow_le_rpow (by positivity) hsq (by positivity)
      _ = (64 : ℝ) ^ (ε / 2) * ((((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ (2 : ℕ)) ^ (ε / 2) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
      _ = (64 : ℝ) ^ (ε / 2) * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 2; push_cast; ring
  have hK1_le : K1 * (64 : ℝ) ^ (ε / 2) ≤ K :=
    le_trans (by nlinarith [show 0 < (64 : ℝ) ^ (ε / 2) by positivity, show 0 < Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) by positivity])
      (le_max_right _ _)
  have hK2_le : K2 * (64 : ℝ) ^ (ε / 2) ≤ K :=
    le_trans (by nlinarith [show 0 < (64 : ℝ) ^ (ε / 2) by positivity, show 0 < Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) by positivity])
      (le_max_right _ _)
  have hK3_le : K3 * (64 : ℝ) ^ (ε / 2) ≤ K :=
    le_trans (by nlinarith [show 0 < (64 : ℝ) ^ (ε / 2) by positivity, show 0 < Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) by positivity])
      (le_max_right _ _)
  have hKe_le : Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) ≤ K :=
    le_trans (by nlinarith [show 0 < (64 : ℝ) ^ (ε / 2) by positivity]) (le_max_right _ _)
  refine ⟨fun χ hc s hs hn => ⟨?_, ?_⟩, fun χ hc s hs hn => ?_, fun s hs hn => ?_⟩
  · have h1 := hb1 d hd m hm χ hc s (by linarith)
    have h2 := hX_box m (by omega) s hn
    calc ‖gGrossenLFunctionM χ m s‖
        ≤ K1 * ((64 : ℝ) ^ (ε / 2) * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hK1.le)
      _ = (K1 * (64 : ℝ) ^ (ε / 2)) * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε := by ring
      _ ≤ K * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε := by gcongr
  · have h1 := hb2 d hd m hm χ hc s (by linarith)
    have h2 := hX_box m (by omega) s hn
    calc ‖deriv (gGrossenLFunctionM χ m) s‖
        ≤ K2 * ((64 : ℝ) ^ (ε / 2) * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hK2.le)
      _ = (K2 * (64 : ℝ) ^ (ε / 2)) * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε := by ring
      _ ≤ K * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε := by gcongr
  · by_cases h2m : (4 : ℤ) ∣ (2 * m)
    · have h2_dvd : (2 : ℤ) ∣ m := by rcases h2m with ⟨k, hk⟩; exact ⟨k, by omega⟩
      rcases h2_dvd with ⟨k, hk⟩
      have hk_ne : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; exact hm ⟨0, by omega⟩
      have he2 : IsEvenChar (χ ^ 2) := isEvenChar_sq_of_two_dvd ⟨k, hk⟩ hc
      have heq : gGrossenDirCoeffM (χ ^ 2) (2 * m) = gGrossenDirCoeff (χ ^ 2) k := by
        ext n; unfold gGrossenDirCoeffM gGrossenDirCoeff
        refine Finset.sum_congr rfl fun z _ => by
          rw [show 2 * m = 4 * k by omega, gAngleCharM_four_mul]
      rw [heq, ← gGrossenLFunction_eq_LSeries hd k hs]
      have h1 := hb3 d hd (χ ^ 2) he2 k (Or.inr hk_ne) s (by linarith)
      have hk_le : k.natAbs ≤ 2 * m.natAbs := by
        have : m.natAbs = 2 * k.natAbs := by rw [hk, Int.natAbs_mul]; norm_num
        omega
      have h2 := hX_box k hk_le s hn
      calc ‖gGrossenLFunction (χ ^ 2) k s‖
          ≤ K3 * ((64 : ℝ) ^ (ε / 2) * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hK3.le)
        _ = (K3 * (64 : ℝ) ^ (ε / 2)) * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε := by ring
        _ ≤ K * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε := by gcongr
    · rw [← gGrossenLFunctionM_eq_LSeries hd (2 * m) hs]
      have h1 := hb1 d hd (2 * m) h2m (χ ^ 2) (isCompatChar_sq hc) s (by linarith)
      have h2m_abs : (2 * m).natAbs ≤ 2 * m.natAbs := by rw [Int.natAbs_mul]; norm_num
      have h2 := hX_box (2 * m) h2m_abs s hn
      calc ‖gGrossenLFunctionM (χ ^ 2) (2 * m) s‖
          ≤ K1 * ((64 : ℝ) ^ (ε / 2) * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hK1.le)
        _ = (K1 * (64 : ℝ) ^ (ε / 2)) * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε := by ring
        _ ≤ K * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε := by gcongr
  · have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    have hs0 : 0 < s.re := by linarith only [hs]
    rw [LSeries_gDirCoeff_one_eq_eulerFactor_mul_gZeta hd hs, gZeta,
      show riemannZeta s = OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1) from by
        have h := OAI.LargePrimeGaps.zetaRegular_eq hs0 hs1; linear_combination -h,
      norm_mul, norm_mul]
    have hE := hbE d hd s hs0.le
    have hZ : ‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖ ≤
        Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) := by
      have hz0 := (hbZ s (by linarith only [hs, hε])).1
      rw [show 2 * (ε / 4) = ε / 2 by ring] at hz0
      have hz1 : ‖OAI.LargePrimeGaps.zetaRegular s‖ ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) :=
        hz0.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hn (by positivity)) (by linarith only [hKz_ge1]))
      have hge1 : 1 ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) :=
        one_le_mul_of_one_le_of_one_le hKz_ge1
          (Real.one_le_rpow (by linarith only [abs_nonneg t]) (by positivity))
      calc ‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖
          ≤ ‖OAI.LargePrimeGaps.zetaRegular s‖ + 1 / ‖s - 1‖ := by
            have := norm_add_le (OAI.LargePrimeGaps.zetaRegular s) (1 / (s - 1))
            rwa [norm_div, norm_one] at this
        _ ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) + 1 / ‖s - 1‖ := add_le_add hz1 le_rfl
        _ ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) := by
            have hinv : 0 ≤ 1 / ‖s - 1‖ := by positivity
            nlinarith only [hge1, hinv]
    have hC : ‖GaussianChen.chi4.LFunction s‖ ≤ Kc * (6 * (|t| + 2)) ^ (ε / 2) := by
      have h := (hbC 4 GaussianChen.chi4 t).1 s hs.le hn
      rw [OAI.LargePrimeGaps.characterRegular_eq_nonprincipal GaussianChen.chi4_ne_one hs0] at h
      have h6 : ((4 : ℕ) : ℝ) + 2 = 6 := by norm_num
      rw [h6, show 2 * (ε / 4) = ε / 2 by ring] at h; exact h
    have hpow_t : (4 * (|t| + 2)) ^ (ε / 2) * (6 * (|t| + 2)) ^ (ε / 2) =
        (24 : ℝ) ^ (ε / 2) * (|t| + 2) ^ ε := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by norm_num) (by positivity)]
      rw [show (4 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2) * ((6 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) =
          ((4 : ℝ) ^ (ε / 2) * (6 : ℝ) ^ (ε / 2)) * ((|t| + 2) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) by ring,
        ← Real.mul_rpow (by norm_num) (by norm_num), ← Real.rpow_add (by positivity)]; norm_num
    have hpow_d : (gnorm d : ℝ) ^ (ε / 2) ≤ (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2)) ^ ε := by
      have h1 : (gnorm d : ℝ) ≤ ((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (gnorm d), Nat.cast_nonneg (α := ℝ) m.natAbs]
      have hge1 : (1 : ℝ) ≤ ((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (gnorm d), Nat.cast_nonneg (α := ℝ) m.natAbs]
      exact (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith only [hε]))
    have hmul : ‖gEulerFactor d s‖ * (‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖ * ‖GaussianChen.chi4.LFunction s‖) ≤
        (Ce * (gnorm d : ℝ) ^ (ε / 2)) *
          ((Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖)) * (Kc * (6 * (|t| + 2)) ^ (ε / 2))) :=
      mul_le_mul hE (mul_le_mul hZ hC (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    calc ‖gEulerFactor d s‖ * (‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖ * ‖GaussianChen.chi4.LFunction s‖)
        ≤ (Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2)) *
            ((gnorm d : ℝ) ^ (ε / 2) * (|t| + 2) ^ ε) * (1 + 1 / ‖s - 1‖) := by
          refine hmul.trans_eq ?_
          linear_combination Ce * Kc * Kz * (gnorm d : ℝ) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) * hpow_t
      _ ≤ K * ((((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2)) ^ ε * (|t| + 2) ^ ε) * (1 + 1 / ‖s - 1‖) := by gcongr
      _ = K * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε * (1 + 1 / ‖s - 1‖) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]

private lemma gGrossenM_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖ + 2 ≤ 4 * (|t| + 2)) (hwn : ‖w‖ + 2 ≤ 4 * (|t| + 2)) :
    ‖f z - f w‖ ≤ D * ‖z - w‖ := by
  let S : Set ℂ := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4 * (|t| + 2) - 2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := S) (fun s hs => hf s hs.1) ?_ hS
    ⟨hw, by simp [Metric.mem_closedBall, dist_zero_right]; linarith only [hwn]⟩
    ⟨hz, by simp [Metric.mem_closedBall, dist_zero_right]; linarith only [hzn]⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith only [this])

theorem gGrossenLFunctionM_strip_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ m : ℤ, ¬ (4 : ℤ) ∣ m →
      ∀ (χ : GaussianChar d), IsCompatChar m χ → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        c * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)) ^ (-ε) ≤
          ‖gGrossenLFunctionM χ m ((σ : ℂ) + I * t)‖ := by
  obtain ⟨K, hK, hup⟩ := gGrossenM_line_upper_bounds (ε := ε / 9) (by linarith only [hε]) (by linarith only [hε1])
  have hK0 : 0 < K := by linarith only [hK]
  let c₁ : ℝ := 1 / (256 * K ^ 7)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  let c : ℝ := c₁ / (4 * K ^ 2)
  refine ⟨c, by dsimp [c]; positivity, fun d hd m hm χ hc σ t hσ hσ2 => ?_⟩
  let X : ℝ := ((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)
  let P : ℝ := X ^ (ε / 9)
  have hX1 : 1 ≤ X := by
    dsimp [X]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)])
        (by linarith [Nat.cast_nonneg (α := ℝ) m.natAbs])) (by linarith [abs_nonneg t])
  have hX0 : 0 < X := by linarith only [hX1]
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 (by positivity)
  have hP0 : 0 < P := by linarith only [hP1]
  have hKP : 1 ≤ K * P := one_le_mul_of_one_le_of_one_le hK hP1
  obtain ⟨hnp, hsq, hpr⟩ := hup d hd m t hm
  have hf_diff : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ (gGrossenLFunctionM χ m) s :=
    fun s hs => gGrossenLFunctionM_differentiableAt hd hm hc (by linarith only [hs])
  have hf_deriv : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ‖deriv (gGrossenLFunctionM χ m) s‖ ≤ K * P := fun s hs hn => (hnp χ hc s hs hn).2
  have hn0 : ‖(1 : ℂ) + I * t‖ + 2 ≤ 4 * (|t| + 2) := by
    simpa using OAI.LargePrimeGaps.line_sample_norm (t := t) (u := t) (δ := 0) le_rfl zero_le_one
      (by linarith only [abs_nonneg t])
  have hline : c₁ / P ^ 7 ≤ ‖gGrossenLFunctionM χ m (1 + I * t)‖ := by
    have hLo : 1 / (256 * (K * P) ^ 6 * (K * P)) ≤ ‖gGrossenLFunctionM χ m (1 + I * t)‖ := by
      refine OAI.LargePrimeGaps.three_four_one_lower (norm_nonneg _) hKP hKP fun δ hδ hδ1 => ?_
      have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := t)
        (by linarith only [abs_nonneg t])
      have hnδ2 : ‖(1 : ℂ) + δ + 2 * I * t‖ + 2 ≤ 4 * (|t| + 2) := by
        simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
          OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := 2 * t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖LSeries (gDirCoeff (1 : GaussianChar d)) ((1 + δ : ℝ) : ℂ)‖ ≤ 2 * (K * P) / δ := by
        have hn : ‖(1 : ℂ) + δ‖ + 2 ≤ 4 * (|t| + 2) := by
          simpa using OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := 0) (by simp)
        have h1 := hpr (1 + δ) (by simp; linarith only [hδ]) hn
        rw [show ‖(1 : ℂ) + δ - 1‖ = δ by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]] at h1
        rw [show ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + δ by push_cast; ring]
        have h12 : 1 + 1 / δ ≤ 2 / δ := by
          rw [le_div_iff₀ hδ, add_mul, one_mul, one_div_mul_cancel hδ.ne']; linarith only [hδ1]
        exact h1.trans ((mul_le_mul_of_nonneg_left h12 (by positivity)).trans_eq (by ring))
      have hLχ : ‖LSeries (gGrossenDirCoeffM χ m) (((1 + δ : ℝ) : ℂ) + I * t)‖ ≤
          ‖gGrossenLFunctionM χ m (1 + I * t)‖ + (K * P) * δ := by
        rw [show ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t by push_cast; ring,
          ← gGrossenLFunctionM_eq_LSeries hd m (by simp; linarith only [hδ])]
        have hl := gGrossenM_lipschitz hf_diff hf_deriv (z := 1 + δ + I * t) (w := 1 + I * t)
          (by simp; linarith only [hδ]) (by simp) hnδ hn0
        rw [show ‖(1 : ℂ) + δ + I * t - (1 + I * t)‖ = δ by
          rw [show (1 : ℂ) + δ + I * t - (1 + I * t) = (δ : ℂ) by ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]] at hl
        have ht := norm_add_le (gGrossenLFunctionM χ m (1 + δ + I * t) - gGrossenLFunctionM χ m (1 + I * t))
          (gGrossenLFunctionM χ m (1 + I * t))
        rw [sub_add_cancel] at ht; linarith only [ht, hl]
      have hL2 : ‖LSeries (gGrossenDirCoeffM (χ ^ 2) (2 * m)) (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤ K * P := by
        rw [show ((1 + δ : ℝ) : ℂ) + 2 * I * t = (1 : ℂ) + δ + 2 * I * t by push_cast; ring]
        exact hsq χ hc (1 + δ + 2 * I * t) (by simp; linarith only [hδ]) hnδ2
      exact (gGrossenLSeriesM_three_four_one hd hc (by linarith only [hδ] : 1 < 1 + δ) t).trans (by gcongr)
    calc c₁ / P ^ 7 = 1 / (256 * (K * P) ^ 6 * (K * P)) := by dsimp [c₁]; field_simp [hK0.ne', hP0.ne']
      _ ≤ ‖gGrossenLFunctionM χ m (1 + I * t)‖ := hLo
  let δ : ℝ := σ - 1
  have hδ : 0 ≤ δ := by linarith only [hσ]
  have hδ1 : δ ≤ 1 := by linarith only [hσ2]
  have hs_eq : (1 : ℂ) + (δ : ℂ) + I * t = (σ : ℂ) + I * t := by dsimp [δ]; push_cast; ring
  have hstrip : c / P ^ 9 ≤ ‖gGrossenLFunctionM χ m (1 + (δ : ℂ) + I * t)‖ := by
    by_cases hnear : δ ≤ c₁ / (2 * K * P ^ 8)
    · have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ hδ1 (t := t) (u := t) (by linarith only [abs_nonneg t])
      have hdif := gGrossenM_lipschitz hf_diff hf_deriv (z := 1 + I * t) (w := 1 + δ + I * t)
        (by simp) (by simp; linarith only [hδ]) hn0 hnδ
      rw [show ‖(1 : ℂ) + I * t - (1 + δ + I * t)‖ = δ by
        rw [show (1 : ℂ) + I * t - (1 + δ + I * t) = -(δ : ℂ) by ring, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]] at hdif
      have hdb : ‖gGrossenLFunctionM χ m (1 + I * t) - gGrossenLFunctionM χ m (1 + δ + I * t)‖ ≤ c₁ / (2 * P ^ 7) := by
        calc _ ≤ K * P * δ := hdif
          _ ≤ K * P * (c₁ / (2 * K * P ^ 8)) := mul_le_mul_of_nonneg_left hnear (by positivity)
          _ = c₁ / (2 * P ^ 7) := by field_simp [hK0.ne', hP0.ne']
      have htri := norm_add_le
        (gGrossenLFunctionM χ m (1 + I * t) - gGrossenLFunctionM χ m (1 + δ + I * t))
        (gGrossenLFunctionM χ m (1 + δ + I * t))
      rw [sub_add_cancel] at htri
      have hva : c₁ / (2 * P ^ 7) ≤ ‖gGrossenLFunctionM χ m (1 + δ + I * t)‖ := by
        have heq : c₁ / P ^ 7 = 2 * (c₁ / (2 * P ^ 7)) := by ring
        rw [heq] at hline; linarith only [htri, hdb, hline]
      have hden_le : 2 * P ^ 7 ≤ 4 * K ^ 2 * P ^ 9 := by
        have hP9 : P ^ 7 ≤ P ^ 9 := pow_le_pow_right₀ hP1 (by norm_num)
        have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
        nlinarith [show 0 ≤ P ^ 7 by positivity, show 0 ≤ P ^ 9 by positivity]
      calc c / P ^ 9 = c₁ / (4 * K ^ 2 * P ^ 9) := by dsimp [c]; ring
        _ ≤ c₁ / (2 * P ^ 7) := div_le_div_of_nonneg_left hc₁.le (by positivity) hden_le
        _ ≤ ‖gGrossenLFunctionM χ m (1 + δ + I * t)‖ := hva
    · have hδ0 : 0 < δ := lt_trans (by positivity : 0 < c₁ / (2 * K * P ^ 8)) (lt_of_not_ge hnear)
      have hL0 : ‖LSeries (gDirCoeff (1 : GaussianChar d)) ((1 + δ : ℝ) : ℂ)‖ ≤ 2 * K * P / δ := by
        have hn : ‖(1 : ℂ) + δ‖ + 2 ≤ 4 * (|t| + 2) := by
          simpa using OAI.LargePrimeGaps.line_sample_norm hδ hδ1 (t := t) (u := 0) (by simp)
        have h1 := hpr (1 + δ) (by simp; linarith only [hδ0]) hn
        rw [show ‖(1 : ℂ) + δ - 1‖ = δ by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]] at h1
        rw [show ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + δ by push_cast; ring]
        have h12 : 1 + 1 / δ ≤ 2 / δ := by
          rw [le_div_iff₀ hδ0, add_mul, one_mul, one_div_mul_cancel hδ0.ne']; linarith only [hδ1]
        exact h1.trans ((mul_le_mul_of_nonneg_left h12 (by positivity)).trans_eq (by ring))
      have hL2 : ‖LSeries (gGrossenDirCoeffM (χ ^ 2) (2 * m)) (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤
          2 * K * P / δ := by
        have hnδ2 : ‖(1 : ℂ) + δ + 2 * I * t‖ + 2 ≤ 4 * (|t| + 2) := by
          simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
            OAI.LargePrimeGaps.line_sample_norm hδ hδ1 (t := t) (u := 2 * t) (by rw [abs_mul]; norm_num)
        rw [show ((1 + δ : ℝ) : ℂ) + 2 * I * t = (1 : ℂ) + δ + 2 * I * t by push_cast; ring]
        exact (hsq χ hc (1 + δ + 2 * I * t) (by simp; linarith only [hδ0]) hnδ2).trans
          (by rw [le_div_iff₀ hδ0]; nlinarith [hδ1, hKP])
      have hprod := gGrossenLSeriesM_three_four_one hd hc (by linarith only [hδ0] : 1 < 1 + δ) t
      rw [show ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t by push_cast; ring,
        ← gGrossenLFunctionM_eq_LSeries hd m (by simp; linarith only [hδ0])] at hprod
      have hu : 1 ≤ (2 * K * P / δ) ^ 3 * ‖gGrossenLFunctionM χ m (1 + δ + I * t)‖ ^ 4 * (2 * K * P / δ) :=
        hprod.trans (by gcongr)
      have hp : (1 : ℝ) ^ 4 ≤ ((2 * K * P / δ) * ‖gGrossenLFunctionM χ m (1 + δ + I * t)‖) ^ 4 := by
        convert hu using 1 <;> ring
      have hv := le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) hp
      have hint : δ / (2 * K * P) ≤ ‖gGrossenLFunctionM χ m (1 + δ + I * t)‖ := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * K * P)]
        rw [show (2 * K * P / δ) * ‖gGrossenLFunctionM χ m (1 + δ + I * t)‖ =
            ‖gGrossenLFunctionM χ m (1 + δ + I * t)‖ * (2 * K * P) / δ by ring] at hv
        simpa only [one_mul] using (le_div_iff₀ hδ0).1 hv
      calc c / P ^ 9 = (c₁ / (2 * K * P ^ 8)) / (2 * K * P) := by dsimp [c]; field_simp [hK0.ne', hP0.ne']; ring
        _ ≤ δ / (2 * K * P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)
        _ ≤ ‖gGrossenLFunctionM χ m (1 + δ + I * t)‖ := hint
  have hP9 : P ^ 9 = X ^ ε := by dsimp [P]; rw [← Real.rpow_mul_natCast hX0.le]; congr 1; push_cast; ring
  rw [hs_eq, hP9] at hstrip
  change c * X ^ (-ε) ≤ ‖gGrossenLFunctionM χ m ((σ : ℂ) + I * t)‖
  simpa only [Real.rpow_neg hX0.le, div_eq_mul_inv] using hstrip

private lemma LSeries_gGrossenPrimeCoeffM_eq_neg_logDeriv {d : GaussianInt} (hd : d ≠ 0)
    {m : ℤ} {χ : GaussianChar d} (hc : IsCompatChar m χ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (gGrossenPrimeCoeffM χ m) s =
      -deriv (gGrossenLFunctionM χ m) s / gGrossenLFunctionM χ m s := by
  have habsD : LSeries.abscissaOfAbsConv (gGrossenDirCoeffM χ m) < (s.re : EReal) :=
    lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hz =>
      LSeriesSummable_gGrossenDirCoeffM hd χ m hz) (by exact_mod_cast hs)
  have hconv : LSeries (gGrossenPrimeCoeffM χ m) s * LSeries (gGrossenDirCoeffM χ m) s =
      LSeries (LSeries.logMul (gGrossenDirCoeffM χ m)) s := by
    rw [← LSeries_convolution' (LSeriesSummable_gGrossenPrimeCoeffM hd χ m hs)
      (LSeriesSummable_gGrossenDirCoeffM hd χ m hs), gGrossenPrimeCoeffM_conv_dirCoeffM hc]
  have hderiv_L : deriv (LSeries (gGrossenDirCoeffM χ m)) s =
      -LSeries (LSeries.logMul (gGrossenDirCoeffM χ m)) s := (LSeries_hasDerivAt habsD).deriv
  have hderiv_eq : deriv (gGrossenLFunctionM χ m) s = deriv (LSeries (gGrossenDirCoeffM χ m)) s := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds hs] with z hz
    exact gGrossenLFunctionM_eq_LSeries hd m hz
  have hne : LSeries (gGrossenDirCoeffM χ m) s ≠ 0 := by
    rw [LSeries_gGrossenDirCoeffM_eq_exp hd hc hs]; exact Complex.exp_ne_zero _
  rw [gGrossenLFunctionM_eq_LSeries hd m hs, hderiv_eq, hderiv_L, neg_neg, ← hconv,
    mul_div_cancel_right₀ _ hne]

private lemma gGrossenLFunctionM_ne_zero_of_one_le_re {d : GaussianInt} (hd : d ≠ 0)
    {m : ℤ} (hm : ¬ (4 : ℤ) ∣ m) {χ : GaussianChar d} (hc : IsCompatChar m χ)
    {s : ℂ} (hs : 1 ≤ s.re) : gGrossenLFunctionM χ m s ≠ 0 := by
  by_cases hs2 : s.re ≤ 2
  · obtain ⟨c, hc0, hstrip⟩ := gGrossenLFunctionM_strip_lower (ε := 1) zero_lt_one le_rfl
    have h := hstrip d hd m hm χ hc s.re s.im hs hs2
    rw [show (s.re : ℂ) + I * (s.im : ℂ) = s by apply Complex.ext <;> simp] at h
    exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h)
  · push Not at hs2
    rw [gGrossenLFunctionM_eq_LSeries hd m (by linarith only [hs2]),
      LSeries_gGrossenDirCoeffM_eq_exp hd hc (by linarith only [hs2])]
    exact Complex.exp_ne_zero _

private lemma gGrossenPrimeM_logDerivRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ m : ℤ, ¬ (4 : ℤ) ∣ m →
      ∀ (χ : GaussianChar d), IsCompatChar m χ → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n
            (holoRiesz (fun s => -deriv (gGrossenLFunctionM χ m) s / gGrossenLFunctionM χ m s))
            ((σ : ℂ) + I * t)‖ ≤
          D * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) *
            (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (4 * ((n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]; rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    linarith
  obtain ⟨c, hc0, hl⟩ := gGrossenLFunctionM_strip_lower (ε := ε / 2) (by linarith) (by linarith)
  obtain ⟨K0, hK0, hb⟩ := deriv_gGrossenLFunctionM_norm_small_power (ε := ε / 8) (by linarith) (by linarith)
  let K : ℝ := K0 * (3 : ℝ) ^ (ε / 2)
  have hK : 0 < K := by dsimp [K]; positivity
  let rad : ℝ := min (min (1 / 4 : ℝ) (ε / 16)) (c / (2 * K))
  have hrad : 0 < rad := by dsimp [rad]; positivity
  have hrad1 : rad ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hradε : rad ≤ (ε / 4) / 4 := by have : rad ≤ ε / 16 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hKrad : K * rad ≤ c / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans_eq (by field_simp [hK.ne'])
  let D : ℝ := (n.factorial : ℝ) * (32 * K / c) / rad ^ n
  refine ⟨D, by dsimp [D]; positivity, fun d hd m hm χ hc σ t hσ hσ2 => ?_⟩
  let X : ℝ := ((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) * (|t| + 2)
  let P : ℝ := X ^ (ε / 2)
  have hX1 : 1 ≤ X := by
    dsimp [X]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)])
        (by linarith [Nat.cast_nonneg (α := ℝ) m.natAbs])) (by linarith [abs_nonneg t])
  have hX0 : 0 < X := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 (by positivity)
  have hP0 : 0 < P := by linarith
  have hlow : c / P ≤ ‖gGrossenLFunctionM χ m ((σ : ℂ) + I * t)‖ := by
    have h := hl d hd m hm χ hc σ t hσ hσ2; rwa [Real.rpow_neg hX0.le, ← div_eq_mul_inv] at h
  have hder : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖deriv (gGrossenLFunctionM χ m) w‖ ≤ K * P := fun w hw => by
    obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    have h := hb d hd m hm χ hc w (by linarith)
    have hprod : (((m.natAbs : ℝ) + 1) * (gnorm d : ℝ)) * (‖w‖ + 2) ≤ 3 * X := by
      have h2 : ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) ≤ ((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (gnorm d), Nat.cast_nonneg (α := ℝ) m.natAbs]
      dsimp [X]
      exact (mul_le_mul h2 hnorm (by positivity) (by positivity)).trans_eq (by ring)
    have hsq : (((m.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖w‖ + 2) ^ 2 ≤ (3 * X) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hprod 2
    calc ‖deriv (gGrossenLFunctionM χ m) w‖
        ≤ K0 * ((3 * X) ^ 2) ^ (2 * (ε / 8)) :=
          h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsq (by positivity)) hK0.le)
      _ = K0 * (3 * X) ^ (ε / 2) := by
          rw [← Real.rpow_natCast (3 * X) 2, ← Real.rpow_mul (by positivity)]; congr 2; push_cast; ring
      _ = K * P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K, P]; ring
  have han : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      AnalyticAt ℂ (gGrossenLFunctionM χ m) w := fun w hw =>
    gGrossenLFunctionM_analyticAt hd hm hc (by
      obtain ⟨hre, _⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw; linarith)
  have hball_lo : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      c / (2 * P) ≤ ‖gGrossenLFunctionM χ m w‖ := fun w hw => by
    have hd_lip := Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => (han z hz).differentiableAt)
      hder (convex_closedBall _ _) hw (Metric.mem_closedBall_self (by positivity))
    have hdist : ‖((σ : ℂ) + I * t) - w‖ ≤ rad / P ^ 2 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
    have hsub_bd : ‖gGrossenLFunctionM χ m ((σ : ℂ) + I * t) - gGrossenLFunctionM χ m w‖ ≤ c / (2 * P) := by
      calc _ ≤ (K * P) * (rad / P ^ 2) := hd_lip.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        _ = (K * rad) / P := by field_simp [hP0.ne']
        _ ≤ (c / 2) / P := div_le_div_of_nonneg_right hKrad hP0.le
        _ = c / (2 * P) := by ring
    have htri := norm_add_le
      (gGrossenLFunctionM χ m ((σ : ℂ) + I * t) - gGrossenLFunctionM χ m w) (gGrossenLFunctionM χ m w)
    rw [sub_add_cancel] at htri
    have heq : c / P = 2 * (c / (2 * P)) := by ring
    linarith
  have hld_an : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      AnalyticAt ℂ (fun s => -deriv (gGrossenLFunctionM χ m) s / gGrossenLFunctionM χ m s) w := fun w hw =>
    (han w hw).deriv.neg.div (han w hw) (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hball_lo w hw)))
  have hld_bd : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖-deriv (gGrossenLFunctionM χ m) w / gGrossenLFunctionM χ m w‖ ≤ (2 * K / c) * P ^ 2 := fun w hw => by
    rw [norm_div, norm_neg]
    calc ‖deriv (gGrossenLFunctionM χ m) w‖ / ‖gGrossenLFunctionM χ m w‖
        ≤ (K * P) / (c / (2 * P)) := div_le_div₀ (by positivity) (hder w hw) (by positivity) (hball_lo w hw)
      _ = (2 * K / c) * P ^ 2 := by field_simp [hc0.ne', hP0.ne']
  have hh := holoRiesz_iteratedDeriv_bound n (by positivity : 0 < rad / P ^ 2)
    ((div_le_self hrad.le (one_le_pow₀ hP1)).trans hrad1) (by positivity) (by simpa using hσ) hld_an hld_bd
  simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hh
  have hPpow : P ^ (2 * n + 2) ≤ X ^ (1 / 2 : ℝ) := by
    dsimp [P]; rw [← Real.rpow_mul_natCast hX0.le]
    refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
    dsimp [ε]; push_cast; field_simp; linarith
  have hstep : (n.factorial : ℝ) * (16 * ((2 * K / c) * P ^ 2) / (|t| + 2) ^ 2) / (rad / P ^ 2) ^ n =
      D * P ^ (2 * n + 2) / (|t| + 2) ^ 2 := by
    rw [div_pow, ← pow_mul, pow_add]; dsimp [D]; field_simp [hrad.ne', hc0.ne', hP0.ne']; ring
  rw [hstep] at hh
  refine hh.trans ?_
  calc D * P ^ (2 * n + 2) / (|t| + 2) ^ 2
      ≤ D * X ^ (1 / 2 : ℝ) / (|t| + 2) ^ 2 := by gcongr
    _ = D * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
        dsimp [X]
        rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
        have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
          rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]; norm_num
        field_simp; rw [← ht]; ring

private lemma gGrossenPrimeMWeighted_error_bound (a : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ m : ℤ, ¬ (4 : ℤ) ∣ m →
      ∀ (χ : GaussianChar d), IsCompatChar m χ → ∀ x : ℝ, 1 < x → 1 ≤ Real.log x →
        ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) x‖ ≤
          D * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
  let n : ℕ := ⌈a⌉₊
  let D1 : ℕ → ℝ := fun k => Classical.choose (gGrossenPrimeM_logDerivRiesz_bound k)
  have hD1 : ∀ k, 0 < D1 k := fun k => (Classical.choose_spec (gGrossenPrimeM_logDerivRiesz_bound k)).1
  have hb1 := fun k => (Classical.choose_spec (gGrossenPrimeM_logDerivRiesz_bound k)).2
  let J : ℝ := |∫ t, OAI.LargePrimeGaps.decayMajorant t| + 1
  let D : ℝ := (2 * Real.pi) ^ n * D1 n * J * Real.exp 1
  have hDpos : 0 < D := by dsimp [D, J]; have := hD1 n; positivity
  refine ⟨D, hDpos, fun d hd m hm χ hc x hx hL => ?_⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  let σ : ℝ := 1 + 1 / Real.log x
  have hσ : 1 < σ := by dsimp [σ]; linarith [one_div_pos.2 hlog]
  have hσ2 : σ ≤ 2 := by dsimp [σ]; linarith [(div_le_one hlog).2 hL]
  let g : ℂ → ℂ := fun s => -deriv (gGrossenLFunctionM χ m) s / gGrossenLFunctionM χ m s
  have hgan : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g s := fun s hs =>
    (gGrossenLFunctionM_analyticAt hd hm hc (by linarith)).deriv.neg.div
      (gGrossenLFunctionM_analyticAt hd hm hc (by linarith))
      (gGrossenLFunctionM_ne_zero_of_one_le_re hd hm hc hs)
  have hriesz_eq : OAI.LargePrimeGaps.rieszSum (gGrossenPrimeCoeffM χ m) x =
      mellinInv σ (holoRiesz g) (1 / x) := by
    rw [← OAI.LargePrimeGaps.rieszSum_mellinInv hσ.le hx0 (gGrossenPrimeCoeffM χ m)
      (LSeriesSummable_gGrossenPrimeCoeffM hd χ m (by simpa using hσ))]
    unfold mellinInv holoRiesz
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [g]
    have hre : (1 : ℝ) < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
    rw [LSeries_gGrossenPrimeCoeffM_eq_neg_logDeriv hd hc hre]
  have hm_bd := holoRiesz_mellinInv_bound (g := g)
    (Q := (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ))
    (by positivity) hgan D1 hD1 (fun k σ' t' h1 h2 => hb1 k d hd m hm χ hc σ' t' h1 h2) n hσ.le hσ2 hx
  rw [OAI.LargePrimeGaps.weightedPrefix_eq_mul_rieszSum _ hx0, hriesz_eq,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  calc x * ‖mellinInv σ (holoRiesz g) (1 / x)‖
      ≤ x * (((2 * Real.pi) ^ n * D1 n * J) *
          (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * x ^ σ / (Real.log x) ^ n) :=
        mul_le_mul_of_nonneg_left hm_bd hx0.le
    _ = D * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-(n : ℝ)) := by
        dsimp [D, σ]
        rw [OAI.LargePrimeGaps.rpow_one_add_inv_log hx, Real.rpow_neg hlog.le, Real.rpow_natCast]; ring
    _ ≤ D * (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
        have hn : a ≤ (n : ℝ) := Nat.le_ceil a
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by positivity)

private theorem gaussian_grossenM_gLambda_sw (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
        ∀ m : ℤ, ¬ (4 : ℤ) ∣ m → (m.natAbs : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
          ∀ (χ : GaussianChar d), IsCompatChar m χ →
            ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z * gAngleCharM m z‖ ≤
              C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  let K : ℝ := A + 2
  let a : ℝ := A + B + K
  obtain ⟨D, hD, hb⟩ := gGrossenPrimeMWeighted_error_bound a
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (2 * A + 4) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Filter.eventually_atTop] at hev1
  obtain ⟨X1, hX1⟩ := hev1
  let N0 : ℕ := max 20 ⌈X1⌉₊
  let Csmall : ℝ := 40 * (Real.log (N0 : ℝ)) ^ (A + 1)
  let Cbig : ℝ := 15 * D + 168
  refine ⟨max Csmall Cbig, by dsimp [Cbig]; positivity, fun X hX d hd hd_le m hm hm_le χ hc => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hL0 : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hbig : N0 ≤ X
  · set x : ℝ := (X : ℝ)
    set L : ℝ := Real.log x
    have hX20 : (20 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (le_max_left 20 _).trans hbig
    have hx1 : 1 < x := by linarith
    have hL1 : 1 ≤ L := by
      rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hX1_le : X1 ≤ x := (Nat.le_ceil X1).trans (by dsimp [x]; exact_mod_cast (le_max_right 20 _).trans hbig)
    have hpow_rt : L ^ (2 * A + 4) ≤ x ^ (1 / 2 : ℝ) := hX1 x hX1_le
    let h : ℝ := x / L ^ K
    have hpK : 0 < L ^ K := Real.rpow_pos_of_pos hL0 K
    have hh0 : 0 < h := div_pos hXpos hpK
    have hhx : h ≤ x := div_le_self hXpos.le (Real.one_le_rpow hL1 (by dsimp [K]; linarith))
    have hLy : L ≤ Real.log (x + h) := Real.log_le_log hXpos (by linarith)
    have hLy1 : 1 ≤ Real.log (x + h) := hL1.trans hLy
    have hLy_le : Real.log (x + h) ≤ 2 * L := by
      have h2x : Real.log (x + h) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hXpos.ne'] at h2x
      linarith [Real.log_two_lt_d9, hL1]
    let Q : ℝ := (((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ)
    have hQ : Q ≤ 3 * L ^ B := by
      have hLB1 : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB.le
      have h1 : (gnorm d : ℝ) + 2 ≤ 3 * L ^ B := by linarith
      have h2 : (m.natAbs : ℝ) + 2 ≤ 3 * L ^ B := by linarith
      have hmul : ((gnorm d : ℝ) + 2) * ((m.natAbs : ℝ) + 2) ≤ (3 * L ^ B) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
      dsimp [Q]; rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (by positivity))
    let scale : ℝ := 2 * Real.log (x + h)
    have hscale_pos : 0 < scale := by dsimp [scale]; linarith
    let b : ℕ → ℂ := fun n => if n ≤ ⌊x + h⌋₊ then ((scale⁻¹ : ℝ) : ℂ) * gGrossenPrimeCoeffM χ m n else 0
    have hb_le : ∀ n : ℕ, ‖b n‖ ≤ (gRepCount n : ℝ) := fun n => by
      dsimp only [b]; split_ifs with hn
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hscale_pos)]
        by_cases hrep : gRepCount n = 0
        · have hempty : gPrimaryNormSet n = ∅ := Finset.card_eq_zero.1 hrep
          have h0 : gGrossenPrimeCoeffM χ m n = 0 := by unfold gGrossenPrimeCoeffM; rw [hempty, Finset.sum_empty]
          rw [h0, norm_zero, mul_zero]; exact Nat.cast_nonneg _
        · by_cases hn0 : n = 0
          · subst hn0; simp [gGrossenPrimeCoeffM_zero]
          · have hrep1 : (1 : ℝ) ≤ (gRepCount n : ℝ) := by exact_mod_cast (by omega : 1 ≤ gRepCount n)
            have hlog_n : Real.log (n : ℝ) ≤ Real.log (x + h) :=
              Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) ((Nat.le_floor_iff (by linarith)).1 hn)
            calc scale⁻¹ * ‖gGrossenPrimeCoeffM χ m n‖
                ≤ scale⁻¹ * (2 * Real.log (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left (norm_gGrossenPrimeCoeffM_le hd χ m n) (inv_nonneg.2 hscale_pos.le)
              _ ≤ scale⁻¹ * scale := by dsimp [scale]; gcongr
              _ = 1 := inv_mul_cancel₀ hscale_pos.ne'
              _ ≤ (gRepCount n : ℝ) := hrep1
      · rw [norm_zero]; exact Nat.cast_nonneg _
    have hu_b := gRepCount_prefix_unsmoothing hb_le hx1.le hh0
    have hwp_b_x : OAI.LargePrimeGaps.weightedPrefix b x =
        ((scale⁻¹ : ℝ) : ℂ) * OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) x := by
      unfold OAI.LargePrimeGaps.weightedPrefix; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => by
        dsimp only [b]; rw [ite_eq_left ((Finset.mem_Ioc.1 hn).2.trans (Nat.floor_mono (by linarith)))]; ring
    have hwp_b_xh : OAI.LargePrimeGaps.weightedPrefix b (x + h) =
        ((scale⁻¹ : ℝ) : ℂ) * OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) (x + h) := by
      unfold OAI.LargePrimeGaps.weightedPrefix; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => by dsimp only [b]; rw [ite_eq_left (Finset.mem_Ioc.1 hn).2]; ring
    have hsum_b : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, b n =
        ((scale⁻¹ : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc 0 X, gGrossenPrimeCoeffM χ m n := by
      rw [show ⌊x⌋₊ = X from Nat.floor_natCast (R := ℝ) X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => by
        dsimp only [b]
        rw [ite_eq_left ((Finset.mem_Ioc.1 hn).2.trans (by rw [← Nat.floor_natCast (R := ℝ) X]; exact Nat.floor_mono (by linarith)))]
    rw [hsum_b, hwp_b_x, hwp_b_xh, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hscale_pos)] at hu_b
    have hu : ‖∑ n ∈ Finset.Ioc 0 X, gGrossenPrimeCoeffM χ m n‖ ≤
        (‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) (x + h)‖ +
          ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) x‖) / h +
        scale * (h + 10 * Real.sqrt (x + h) + 20) := by
      have hm' := mul_le_mul_of_nonneg_left hu_b hscale_pos.le
      have hL_eq : scale * (scale⁻¹ * ‖∑ n ∈ Finset.Ioc 0 X, gGrossenPrimeCoeffM χ m n‖) =
          ‖∑ n ∈ Finset.Ioc 0 X, gGrossenPrimeCoeffM χ m n‖ := mul_inv_cancel_left₀ hscale_pos.ne' _
      have hR_eq : scale * ((scale⁻¹ * ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) (x + h)‖ +
            scale⁻¹ * ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) x‖) / h +
            (h + 10 * Real.sqrt (x + h) + 20)) =
          (‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) (x + h)‖ +
            ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) x‖) / h +
          scale * (h + 10 * Real.sqrt (x + h) + 20) := by field_simp [hscale_pos.ne', hh0.ne']
      linarith
    have hsum_eq : ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z * gAngleCharM m z =
        ∑ n ∈ Finset.Ioc 0 X, gGrossenPrimeCoeffM χ m n := by
      rw [sum_gPrimaryBall_eq_sum_norm]
      have hI : Finset.Icc 1 X = Finset.Ioc 0 X := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [hI]; rfl
    rw [hsum_eq]
    have hEx : ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) x‖ ≤ D * Q * x ^ 2 * L ^ (-a) :=
      hb d hd m hm χ hc x hx1 hL1
    have hEy : ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) (x + h)‖ ≤ 4 * D * Q * x ^ 2 * L ^ (-a) := by
      have h1 := hb d hd m hm χ hc (x + h) (by linarith) hLy1
      have hpow_m : (Real.log (x + h)) ^ (-a) ≤ L ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos hL0 hLy (by dsimp [a, K]; linarith)
      have hsq : (x + h) ^ 2 ≤ 4 * x ^ 2 := by nlinarith [hXpos, hhx]
      exact h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hpow_m (by positivity) (by positivity)).trans_eq (by ring))
    have herr : (‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) (x + h)‖ +
          ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) x‖) / h ≤ 15 * D * x * L ^ (-A) := by
      calc _ ≤ (5 * D * Q * x ^ 2 * L ^ (-a)) / h := div_le_div_of_nonneg_right (by linarith [hEx, hEy]) hh0.le
        _ ≤ (5 * D * (3 * L ^ B) * x ^ 2 * L ^ (-a)) / h := by gcongr
        _ = 15 * D * x * (L ^ B * L ^ (-a) * L ^ K) := by dsimp [h]; field_simp [hXpos.ne', hpK.ne']; ring
        _ = 15 * D * x * L ^ (-A) := by rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 2; dsimp [a, K]; ring
    have htail : scale * (h + 10 * Real.sqrt (x + h) + 20) ≤ 168 * x * L ^ (-A) := by
      have hLA1_rt : L ^ (A + 1) ≤ x ^ (1 / 2 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : A + 1 ≤ 2 * A + 4)).trans hpow_rt
      have hrt_x : Real.sqrt x ≤ x * L ^ (-(A + 1)) := by
        rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL0 (A + 1))]
        calc Real.sqrt x * L ^ (A + 1) ≤ Real.sqrt x * x ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hLA1_rt (Real.sqrt_nonneg _)
          _ = x := by rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hXpos.le]
      have hrt_le : Real.sqrt (x + h) ≤ 2 * x * L ^ (-(A + 1)) := by
        have h1 : Real.sqrt (x + h) ≤ 2 * Real.sqrt x := by
          calc Real.sqrt (x + h) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
            _ = 2 * Real.sqrt x := by
                rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        linarith
      have h1_le : (1 : ℝ) ≤ x * L ^ (-(A + 1)) := by
        have : (1 : ℝ) ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hXpos.le]; linarith
        linarith
      have hh_le : h ≤ x * L ^ (-(A + 1)) := by
        dsimp [h, K]; rw [div_eq_mul_inv, ← Real.rpow_neg hL0.le]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hXpos.le
      calc scale * (h + 10 * Real.sqrt (x + h) + 20)
          ≤ (4 * L) * (42 * x * L ^ (-(A + 1))) :=
            mul_le_mul (by dsimp [scale]; linarith) (by linarith) (by positivity) (by positivity)
        _ = 168 * x * (L ^ (1 : ℝ) * L ^ (-(A + 1))) := by rw [Real.rpow_one]; ring
        _ = 168 * x * L ^ (-A) := by rw [← Real.rpow_add hL0, show (1 : ℝ) + -(A + 1) = -A by ring]
    calc ‖∑ n ∈ Finset.Ioc 0 X, gGrossenPrimeCoeffM χ m n‖
        ≤ 15 * D * x * L ^ (-A) + 168 * x * L ^ (-A) := hu.trans (add_le_add herr htail)
      _ = Cbig * x / L ^ A := by dsimp [Cbig]; rw [Real.rpow_neg hL0.le, div_eq_mul_inv]; ring
      _ ≤ max Csmall Cbig * x / L ^ A := by gcongr; exact le_max_right _ _
  · push Not at hbig
    have htriv : ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z * gAngleCharM m z‖ ≤
        40 * (X : ℝ) * Real.log (X : ℝ) := by
      calc _ ≤ ∑ z ∈ gPrimaryBall X, ‖(gLambda z : ℂ) * gCharEval χ z * gAngleCharM m z‖ := norm_sum_le _ _
        _ ≤ ∑ _z ∈ gPrimaryBall X, Real.log (X : ℝ) := by
            refine Finset.sum_le_sum fun z hz => ?_
            rcases mem_gPrimaryBall.1 hz with ⟨hzp, hzn⟩
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg z)]
            have h12 : ‖gCharEval χ z‖ * ‖gAngleCharM m z‖ ≤ 1 :=
              (mul_le_mul (norm_gCharEval_le_one hd χ z) (norm_gAngleCharM_le_one m z)
                (norm_nonneg _) zero_le_one).trans (by norm_num)
            have hgn : (gnorm z : ℝ) ≤ (X : ℝ) := by exact_mod_cast hzn
            have hlam := (gLambda_le_log_gnorm (isPrimary_ne_zero hzp)).trans
              (Real.log_le_log (by exact_mod_cast (gnorm_pos_iff z).2 (isPrimary_ne_zero hzp)) hgn)
            rw [mul_assoc]; exact (mul_le_of_le_one_right (gLambda_nonneg z) h12).trans hlam
        _ = ((gPrimaryBall X).card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (20 * (X : ℝ)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right (card_gPrimaryBall_le_twenty (by omega)) hL0.le
        _ ≤ 40 * (X : ℝ) * Real.log (X : ℝ) := by nlinarith
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (N0 : ℝ) := Real.log_le_log hXpos (by exact_mod_cast hbig.le)
    have hpow : (Real.log (X : ℝ)) ^ (A + 1) ≤ (Real.log (N0 : ℝ)) ^ (A + 1) :=
      Real.rpow_le_rpow hL0.le hlog_le (by linarith)
    have hcs : 40 * (X : ℝ) * Real.log (X : ℝ) ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hL0 A)]
      have hmul : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ A = (Real.log (X : ℝ)) ^ (A + 1) := by
        rw [Real.rpow_add hL0, Real.rpow_one]; ring
      calc 40 * (X : ℝ) * Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ A
          = 40 * (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 1) := by rw [mul_assoc, hmul]
        _ ≤ 40 * (X : ℝ) * (Real.log (N0 : ℝ)) ^ (A + 1) := by gcongr
        _ = Csmall * (X : ℝ) := by dsimp [Csmall]; ring
    exact htriv.trans (hcs.trans (by gcongr; exact le_max_left _ _))

/-- **Full-frequency unweighted Grossencharacter Siegel–Walfisz on prime annuli `M < gnorm p ≤ M'`**:
holds for ALL integer angular frequencies `m : ℤ` (`|m| ≤ (log M)^B`) and ALL moduli `d ≠ 0`
(`gnorm d ≤ (log M)^B`), `IsCoprime a d`. -/
theorem gaussian_grossen_primeInterval_ap_sw_allM (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M M' : ℕ), 2 ≤ M → M ≤ M' → M' ≤ 2 * M →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (M : ℝ)) ^ B →
        ∀ a : GaussianInt, IsCoprime a d →
          ∀ m : ℤ, (m.natAbs : ℝ) ≤ (Real.log (M : ℝ)) ^ B →
            ‖(∑ p ∈ (gPrimeBall M' \ gPrimeBall M).filter (fun p => gModMk d p = gModMk d a),
                gAngleCharM m p) -
              (if m = 0 then (((4 / (gPhi d : ℝ)) * ∑ n ∈ Finset.Ioc M M', (Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) else 0)‖ ≤
              C * (M : ℝ) / (Real.log (M : ℝ)) ^ A := by
  obtain ⟨C4, hC4, hsw4⟩ := gaussian_grossen_primeInterval_ap_sw A B hA hB
  obtain ⟨Cm, hCm, hswm⟩ := gaussian_grossenM_gLambda_sw A B hA hB
  have hev0 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A + 2) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Filter.eventually_atTop] at hev0
  obtain ⟨X0, hX0⟩ := hev0
  let N0 : ℕ := max 3 ⌈X0⌉₊
  let Cpp : ℝ := max 160 (160 * (Real.log (N0 : ℝ)) ^ (A + 2))
  let C0 : ℝ := 4 * Cm + Cpp
  refine ⟨max C4 (12 * C0), by positivity, fun M M' hM hMM' hM'2 d hd hd_le a hacop m hm_le => ?_⟩
  by_cases h4m : (4 : ℤ) ∣ m
  · rcases h4m with ⟨k, rfl⟩
    have hk_le : (k.natAbs : ℝ) ≤ (Real.log (M : ℝ)) ^ B := by
      have hk1 : k.natAbs ≤ (4 * k).natAbs := by rw [Int.natAbs_mul]; norm_num; omega
      exact (by exact_mod_cast hk1 : (k.natAbs : ℝ) ≤ ((4 * k).natAbs : ℝ)).trans hm_le
    have hcongr : (∑ p ∈ (gPrimeBall M' \ gPrimeBall M).filter (fun p => gModMk d p = gModMk d a),
          gAngleCharM (4 * k) p) =
        ∑ p ∈ (gPrimeBall M' \ gPrimeBall M).filter (fun p => gModMk d p = gModMk d a), gAngleChar k p :=
      Finset.sum_congr rfl fun p _ => gAngleCharM_four_mul k p
    rw [hcongr]
    have hite : (if (4 * k : ℤ) = 0 then (((4 / (gPhi d : ℝ)) * ∑ n ∈ Finset.Ioc M M', (Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) else 0) =
        (if k = 0 then (((4 / (gPhi d : ℝ)) * ∑ n ∈ Finset.Ioc M M', (Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) else 0) := by
      by_cases hk : k = 0 <;> simp [hk]
    rw [hite]
    exact (hsw4 M M' hM hMM' hM'2 d hd hd_le a hacop k hk_le).trans (by gcongr; exact le_max_left _ _)
  · have hm_ne : m ≠ 0 := fun h0 => h4m (by rw [h0]; exact dvd_zero 4)
    rw [ite_eq_right hm_ne, sub_zero]
    -- PrimeBall bound for each n ∈ [M, M'] via character orthogonality + gPsi_sub_gTheta_le
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    let S : ℕ → ℂ := fun n =>
      ∑ p ∈ (gPrimeBall n).filter (fun p => gModMk d p = gModMk d a),
        (Real.log (gnorm p : ℝ) : ℂ) * gAngleCharM m p
    have hS_bd : ∀ n ∈ Finset.Icc M M', ‖S n‖ ≤ 2 * C0 * (M : ℝ) / (Real.log (M : ℝ)) ^ A := fun n hn => by
      rcases Finset.mem_Icc.1 hn with ⟨hMn, hnM'⟩
      have hn2 : 2 ≤ n := le_trans hM hMn
      have hlog_mono : Real.log (M : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hMn)
      have hpowB : (Real.log (M : ℝ)) ^ B ≤ (Real.log (n : ℝ)) ^ B :=
        Real.rpow_le_rpow hlogM_pos.le hlog_mono hB.le
      have hpowA : (Real.log (M : ℝ)) ^ A ≤ (Real.log (n : ℝ)) ^ A :=
        Real.rpow_le_rpow hlogM_pos.le hlog_mono hA.le
      -- Character orthogonality on gBallPos n
      have hlam_bd : ‖∑ z ∈ (gBallPos n).filter (fun z => gModMk d z = gModMk d a),
            (gLambda (primary z) : ℂ) * gAngleCharM m z‖ ≤ 4 * Cm * (n : ℝ) / (Real.log (n : ℝ)) ^ A := by
        let _ : Fintype (GMod d) := fintypeGMod hd
        let _ : Fintype (GaussianChar d) := fintypeGaussianChar hd
        have hphi_pos : (0 : ℝ) < (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd
        have hau : IsUnit (gModMk d a) := isUnit_gModMk_iff.2 hacop
        have horth : ∑ z ∈ (gBallPos n).filter (fun z => gModMk d z = gModMk d a),
              (gLambda (primary z) : ℂ) * gAngleCharM m z =
            (gPhi d : ℂ)⁻¹ * ∑ χ : GaussianChar d, (χ (gModMk d a))⁻¹ *
              ∑ z ∈ gBallPos n, ((gLambda (primary z) : ℂ) * gAngleCharM m z) * gCharEval χ z := by
          rw [Finset.mul_sum]
          have hswap : ∑ χ : GaussianChar d, (gPhi d : ℂ)⁻¹ * ((χ (gModMk d a))⁻¹ *
                ∑ z ∈ gBallPos n, ((gLambda (primary z) : ℂ) * gAngleCharM m z) * gCharEval χ z) =
              ∑ z ∈ gBallPos n, ((gLambda (primary z) : ℂ) * gAngleCharM m z) *
                ((gPhi d : ℂ)⁻¹ * ∑ χ : GaussianChar d, (χ (gModMk d a))⁻¹ * χ (gModMk d z)) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun χ _ => by unfold gCharEval; ring
          have hinv_eq : ∀ χ : GaussianChar d, (χ (gModMk d a))⁻¹ = χ⁻¹ (gModMk d a) := fun χ => by
            have hmul : χ (gModMk d a) * χ⁻¹ (gModMk d a) = 1 := by
              rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hau]
            have hne : χ (gModMk d a) ≠ 0 := MulChar.apply_ne_zero_iff.2 hau
            exact mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hmul])
          rw [hswap, Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp_rw [hinv_eq]
          rw [sum_gaussianChar_inv_mul hd hau (gModMk d z)]
          by_cases hmz : gModMk d z = gModMk d a
          · have hphi_ne : (gPhi d : ℂ) ≠ 0 := by exact_mod_cast (gPhi_pos hd).ne'
            rw [ite_eq_left hmz, ite_eq_left hmz.symm, inv_mul_cancel₀ hphi_ne, mul_one]
          · rw [ite_eq_right hmz, ite_eq_right (Ne.symm hmz), mul_zero, mul_zero]
        rw [horth, norm_mul, norm_inv, Complex.norm_natCast]
        have hinner : ∀ χ : GaussianChar d,
            ∑ z ∈ gBallPos n, ((gLambda (primary z) : ℂ) * gAngleCharM m z) * gCharEval χ z =
              (if IsCompatChar m χ then (4 : ℂ) else 0) *
                ∑ z ∈ gPrimaryBall n, (gLambda z : ℂ) * gCharEval χ z * gAngleCharM m z := fun χ => by
          rw [sum_gBallPos_eq_sum_units_primary]
          have hfac : ∀ u ∈ gUnits,
              ∑ z ∈ gPrimaryBall n, ((gLambda (primary (u * z)) : ℂ) * gAngleCharM m (u * z)) * gCharEval χ (u * z) =
              (gCharEval χ u * gAngleCharM m u) *
                ∑ z ∈ gPrimaryBall n, (gLambda z : ℂ) * gCharEval χ z * gAngleCharM m z := fun u hu => by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z hz => ?_
            rw [primary_mul_unit ((mem_gUnits_iff u).1 hu), primary_eq_self (mem_gPrimaryBall.1 hz).1,
              gAngleCharM_mul, gCharEval_mul]; ring
          rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, sum_gUnits_compat]
        have hsum_bd : ‖∑ χ : GaussianChar d, (χ (gModMk d a))⁻¹ *
              ∑ z ∈ gBallPos n, ((gLambda (primary z) : ℂ) * gAngleCharM m z) * gCharEval χ z‖ ≤
            (gPhi d : ℝ) * (4 * Cm * (n : ℝ) / (Real.log (n : ℝ)) ^ A) := by
          calc _ ≤ ∑ χ : GaussianChar d, ‖(χ (gModMk d a))⁻¹ *
                  ∑ z ∈ gBallPos n, ((gLambda (primary z) : ℂ) * gAngleCharM m z) * gCharEval χ z‖ := norm_sum_le _ _
            _ ≤ ∑ _χ : GaussianChar d, (4 * Cm * (n : ℝ) / (Real.log (n : ℝ)) ^ A) := by
                refine Finset.sum_le_sum fun χ _ => ?_
                rw [hinner χ, norm_mul, norm_mul, norm_inv]
                have hxa : ‖χ (gModMk d a)‖ = 1 := by
                  have hne : χ (gModMk d a) ≠ 0 := MulChar.apply_ne_zero_iff.2 hau
                  have hle1 : ‖χ (gModMk d a)‖ ≤ 1 := norm_gCharEval_le_one hd χ a
                  have hle2 : ‖χ⁻¹ (gModMk d a)‖ ≤ 1 := norm_gCharEval_le_one hd χ⁻¹ a
                  have hm1 : ‖χ (gModMk d a)‖ * ‖χ⁻¹ (gModMk d a)‖ = 1 := by
                    rw [← norm_mul, ← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hau, norm_one]
                  nlinarith [norm_nonneg (χ (gModMk d a)), norm_nonneg (χ⁻¹ (gModMk d a))]
                rw [hxa, inv_one, one_mul]
                by_cases hc : IsCompatChar m χ
                · rw [ite_eq_left hc, show ‖(4 : ℂ)‖ = 4 by norm_num]
                  have hb := hswm n hn2 d hd (hd_le.trans hpowB) m h4m (hm_le.trans hpowB) χ hc
                  calc 4 * ‖∑ z ∈ gPrimaryBall n, (gLambda z : ℂ) * gCharEval χ z * gAngleCharM m z‖
                      ≤ 4 * (Cm * (n : ℝ) / (Real.log (n : ℝ)) ^ A) := mul_le_mul_of_nonneg_left hb (by norm_num)
                    _ = 4 * Cm * (n : ℝ) / (Real.log (n : ℝ)) ^ A := by ring
                · rw [ite_eq_right hc, norm_zero, zero_mul]; positivity
            _ = (Fintype.card (GaussianChar d) : ℝ) * (4 * Cm * (n : ℝ) / (Real.log (n : ℝ)) ^ A) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ = (gPhi d : ℝ) * (4 * Cm * (n : ℝ) / (Real.log (n : ℝ)) ^ A) := by
                rw [GaussianChen.card_gaussianChar hd]
        calc (gPhi d : ℝ)⁻¹ * ‖∑ χ : GaussianChar d, (χ (gModMk d a))⁻¹ *
              ∑ z ∈ gBallPos n, ((gLambda (primary z) : ℂ) * gAngleCharM m z) * gCharEval χ z‖
            ≤ (gPhi d : ℝ)⁻¹ * ((gPhi d : ℝ) * (4 * Cm * (n : ℝ) / (Real.log (n : ℝ)) ^ A)) :=
              mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.2 hphi_pos.le)
          _ = 4 * Cm * (n : ℝ) / (Real.log (n : ℝ)) ^ A := inv_mul_cancel_left₀ hphi_pos.ne' _
      -- Compare S n against gBallPos n gLambda sum (prime power error ≤ 4*(gPsi - gTheta))
      have hsub : (gPrimeBall n).filter (fun p => gModMk d p = gModMk d a) ⊆
          (gBallPos n).filter (fun z => gModMk d z = gModMk d a) := fun p hp => by
        rcases Finset.mem_filter.1 hp with ⟨hpP, hmod⟩
        exact Finset.mem_filter.2 ⟨mem_gBallPos.2 ⟨(mem_gPrimeBall.1 hpP).1.ne_zero, (mem_gPrimeBall.1 hpP).2⟩, hmod⟩
      have hprime_eq : S n = ∑ p ∈ (gPrimeBall n).filter (fun p => gModMk d p = gModMk d a),
          (gLambda (primary p) : ℂ) * gAngleCharM m p :=
        Finset.sum_congr rfl fun p hp => by
          rw [gLambda_prime (isPrimaryPrime_primary (mem_gPrimeBall.1 (Finset.mem_filter.1 hp).1).1), gnorm_primary]
      have hdiff_le : ‖(∑ z ∈ (gBallPos n).filter (fun z => gModMk d z = gModMk d a),
            (gLambda (primary z) : ℂ) * gAngleCharM m z) - S n‖ ≤
          160 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        rw [hprime_eq, ← Finset.sum_sdiff_eq_sub hsub]
        calc _ ≤ ∑ z ∈ ((gBallPos n).filter (fun z => gModMk d z = gModMk d a)) \
                  ((gPrimeBall n).filter (fun p => gModMk d p = gModMk d a)), gLambda (primary z) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg _)]
              nlinarith [gLambda_nonneg (primary z), norm_gAngleCharM_le_one m z]
          _ ≤ ∑ z ∈ gBallPos n \ gPrimeBall n, gLambda (primary z) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by
                rcases Finset.mem_sdiff.1 hz with ⟨h1, h2⟩
                rcases Finset.mem_filter.1 h1 with ⟨hzB, hmod⟩
                exact Finset.mem_sdiff.2 ⟨hzB, fun hP => h2 (Finset.mem_filter.2 ⟨hP, hmod⟩)⟩)
                (fun _ _ _ => gLambda_nonneg _)
          _ = 4 * (gPsi n - gTheta n) := by
              have hPsub : gPrimeBall n ⊆ gBallPos n := fun p hp =>
                mem_gBallPos.2 ⟨(mem_gPrimeBall.1 hp).1.ne_zero, (mem_gPrimeBall.1 hp).2⟩
              rw [Finset.sum_sdiff_eq_sub hPsub, sum_gBallPos_eq_sum_units_primary]
              have hL : ∑ u ∈ gUnits, ∑ z ∈ gPrimaryBall n, gLambda (primary (u * z)) = 4 * gPsi n := by
                have hc : ∀ u ∈ gUnits, ∑ z ∈ gPrimaryBall n, gLambda (primary (u * z)) = gPsi n := fun u hu =>
                  Finset.sum_congr rfl fun z hz => by
                    rw [primary_mul_unit ((mem_gUnits_iff u).1 hu), primary_eq_self (mem_gPrimaryBall.1 hz).1]
                rw [Finset.sum_congr rfl hc, Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
              have hR : ∑ p ∈ gPrimeBall n, gLambda (primary p) = 4 * gTheta n := by
                have h1 : ∑ p ∈ gPrimeBall n, gLambda (primary p) =
                    ∑ z ∈ gBallPos n, if Prime z then gLambda (primary z) else 0 := by
                  rw [← Finset.sum_filter]; congr 1; ext z
                  simp only [Finset.mem_filter, mem_gPrimeBall, mem_gBallPos]
                  exact ⟨fun ⟨hp, hle⟩ => ⟨⟨hp.ne_zero, hle⟩, hp⟩, fun ⟨⟨_, hle⟩, hp⟩ => ⟨hp, hle⟩⟩
                rw [h1, sum_gBallPos_eq_sum_units_primary]
                have hc : ∀ u ∈ gUnits,
                    ∑ z ∈ gPrimaryBall n, (if Prime (u * z) then gLambda (primary (u * z)) else 0) = gTheta n := fun u hu => by
                  have hu' := (mem_gUnits_iff u).1 hu
                  unfold gTheta; rw [← Finset.sum_filter]
                  have hfilt : (gPrimaryBall n).filter (fun z => Prime (u * z)) = gPrimaryPrimes n := by
                    ext z; simp only [Finset.mem_filter, mem_gPrimaryBall, mem_gPrimaryPrimes, IsPrimaryPrime]
                    have hass : Associated (u * z) z := associated_unit_mul_left z u hu'
                    exact ⟨fun ⟨⟨hp, hle⟩, hpr⟩ => ⟨⟨hp, hass.prime_iff.1 hpr⟩, hle⟩,
                      fun ⟨⟨hp, hpr⟩, hle⟩ => ⟨⟨hp, hle⟩, hass.prime_iff.2 hpr⟩⟩
                  rw [hfilt]; refine Finset.sum_congr rfl fun p hp => by
                    rw [primary_mul_unit hu', primary_eq_self (mem_gPrimaryPrimes.1 hp).1.1,
                      gLambda_prime (mem_gPrimaryPrimes.1 hp).1]
                rw [Finset.sum_congr rfl hc, Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
              rw [hL, hR]; ring
          _ ≤ 160 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by linarith [gPsi_sub_gTheta_le n hn2]
      have hpp_le : 160 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ Cpp * (n : ℝ) / (Real.log (n : ℝ)) ^ A := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hln_pos A)]
        have hmul_log : (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ A = (Real.log (n : ℝ)) ^ (A + 2) := by
          rw [← Real.rpow_natCast (Real.log (n : ℝ)) 2, ← Real.rpow_add hln_pos]; congr 1; push_cast; ring
        by_cases hbig : N0 ≤ n
        · have hlog_le := hX0 (n : ℝ) ((Nat.le_ceil X0).trans (by exact_mod_cast (le_max_right 3 _).trans hbig))
          calc 160 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ A
              = 160 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (A + 2) := by rw [mul_assoc, hmul_log]
            _ ≤ 160 * Real.sqrt (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
            _ = 160 * (n : ℝ) := by rw [← Real.sqrt_eq_rpow, mul_assoc, Real.mul_self_sqrt hn_pos.le]
            _ ≤ Cpp * (n : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hn_pos.le
        · push Not at hbig
          have hrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
            rw [Real.sqrt_le_left hn_pos.le]; nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)]
          have hlog_le : (Real.log (n : ℝ)) ^ (A + 2) ≤ (Real.log (N0 : ℝ)) ^ (A + 2) :=
            Real.rpow_le_rpow hln_pos.le (Real.log_le_log hn_pos (by exact_mod_cast hbig.le)) (by linarith)
          calc 160 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ A
              = 160 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (A + 2) := by rw [mul_assoc, hmul_log]
            _ ≤ 160 * (n : ℝ) * (Real.log (N0 : ℝ)) ^ (A + 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hrt (by norm_num)) hlog_le (by positivity) (by positivity)
            _ = 160 * (Real.log (N0 : ℝ)) ^ (A + 2) * (n : ℝ) := by ring
            _ ≤ Cpp * (n : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hn_pos.le
      have htri := norm_add_le
        (S n - ∑ z ∈ (gBallPos n).filter (fun z => gModMk d z = gModMk d a), (gLambda (primary z) : ℂ) * gAngleCharM m z)
        (∑ z ∈ (gBallPos n).filter (fun z => gModMk d z = gModMk d a), (gLambda (primary z) : ℂ) * gAngleCharM m z)
      rw [sub_add_cancel, norm_sub_rev] at htri
      have hn_le : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (hnM'.trans hM'2)
      calc ‖S n‖ ≤ C0 * (n : ℝ) / (Real.log (n : ℝ)) ^ A := by
            dsimp [C0]; rw [add_mul, add_div]; linarith
        _ ≤ C0 * (2 * (M : ℝ)) / (Real.log (M : ℝ)) ^ A :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn_le (by dsimp [C0, Cpp]; positivity))
              (Real.rpow_pos_of_pos hlogM_pos A) hpowA
        _ = 2 * C0 * (M : ℝ) / (Real.log (M : ℝ)) ^ A := by ring
    -- Summation by parts on Ioc M M'
    have hstep_S : ∀ n : ℕ, 1 ≤ n →
        S n - S (n - 1) =
          ∑ p ∈ ((gPrimeBall n).filter (fun p => gModMk d p = gModMk d a)).filter (fun p => gnorm p = n),
            (Real.log (n : ℝ) : ℂ) * gAngleCharM m p := fun n hn => by
      have hsub : (gPrimeBall (n - 1)).filter (fun p => gModMk d p = gModMk d a) ⊆
          (gPrimeBall n).filter (fun p => gModMk d p = gModMk d a) := fun p hp => by
        rcases Finset.mem_filter.1 hp with ⟨hpP, hmod⟩
        exact Finset.mem_filter.2 ⟨mem_gPrimeBall.2 ⟨(mem_gPrimeBall.1 hpP).1, by have := (mem_gPrimeBall.1 hpP).2; omega⟩, hmod⟩
      dsimp only [S]; rw [← Finset.sum_sdiff_eq_sub hsub]
      have hsdiff : ((gPrimeBall n).filter (fun p => gModMk d p = gModMk d a)) \
          ((gPrimeBall (n - 1)).filter (fun p => gModMk d p = gModMk d a)) =
          ((gPrimeBall n).filter (fun p => gModMk d p = gModMk d a)).filter (fun p => gnorm p = n) := by
        ext p; simp only [Finset.mem_sdiff, Finset.mem_filter, mem_gPrimeBall]
        constructor
        · rintro ⟨⟨⟨hpr, hle⟩, hmod⟩, hnot⟩
          exact ⟨⟨⟨hpr, hle⟩, hmod⟩, by by_contra hne; exact hnot ⟨⟨hpr, by omega⟩, hmod⟩⟩
        · rintro ⟨⟨⟨hpr, hle⟩, hmod⟩, heq⟩; exact ⟨⟨⟨hpr, hle⟩, hmod⟩, fun ⟨⟨_, hle'⟩, _⟩ => by omega⟩
      rw [hsdiff]; exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    have hsum_ann : ∑ p ∈ (gPrimeBall M' \ gPrimeBall M).filter (fun p => gModMk d p = gModMk d a), gAngleCharM m p =
        ∑ n ∈ Finset.Ioc M M', (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * (S n - S (n - 1)) := by
      have hgroup : ∑ p ∈ (gPrimeBall M' \ gPrimeBall M).filter (fun p => gModMk d p = gModMk d a), gAngleCharM m p =
          ∑ n ∈ Finset.Ioc M M',
            ∑ p ∈ ((gPrimeBall M' \ gPrimeBall M).filter (fun p => gModMk d p = gModMk d a)).filter
              (fun p => gnorm p = n), gAngleCharM m p := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
        rcases Finset.mem_sdiff.1 (Finset.mem_filter.1 hp).1 with ⟨hp1, hp2⟩
        rcases mem_gPrimeBall.1 hp1 with ⟨hpr, hle1⟩
        exact Finset.mem_Ioc.2 ⟨by by_contra hle; push Not at hle; exact hp2 (mem_gPrimeBall.2 ⟨hpr, hle⟩), hle1⟩
      rw [hgroup]
      refine Finset.sum_congr rfl fun n hn => ?_
      rcases Finset.mem_Ioc.1 hn with ⟨hMn, hnM'⟩
      rw [hstep_S n (by omega), Finset.mul_sum]
      have hset : ((gPrimeBall M' \ gPrimeBall M).filter (fun p => gModMk d p = gModMk d a)).filter
            (fun p => gnorm p = n) =
          ((gPrimeBall n).filter (fun p => gModMk d p = gModMk d a)).filter (fun p => gnorm p = n) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_gPrimeBall]
        exact ⟨fun ⟨⟨⟨⟨hpr, _⟩, _⟩, hmod⟩, heq⟩ => ⟨⟨⟨hpr, by omega⟩, hmod⟩, heq⟩,
          fun ⟨⟨⟨hpr, _⟩, hmod⟩, heq⟩ => ⟨⟨⟨⟨hpr, by omega⟩, fun ⟨_, hle⟩ => by omega⟩, hmod⟩, heq⟩⟩
      rw [hset]
      refine Finset.sum_congr rfl fun p _ => by
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne',
          Complex.ofReal_one, one_mul]
    rw [hsum_ann]
    by_cases hMeq : M = M'
    · subst hMeq; simp only [Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty, norm_zero]
      exact div_nonneg (mul_nonneg (le_trans hC4.le (le_max_left _ _)) (Nat.cast_nonneg _)) (Real.rpow_nonneg hlogM_pos.le _)
    have hMlt : M < M' := lt_of_le_of_ne hMM' hMeq
    let w : ℕ → ℝ := fun n => (Real.log (n : ℝ))⁻¹
    have hw_pos : ∀ n ∈ Finset.Icc M M', 0 < w n := fun n hn =>
      inv_pos.2 (Real.log_pos (by have := (Finset.mem_Icc.1 hn).1; exact_mod_cast (by omega : 1 < n)))
    have hw_anti : ∀ n ∈ Finset.Ico M M', w (n + 1) ≤ w n := fun n hn => by
      have h1 := (Finset.mem_Ico.1 hn).1
      exact inv_anti₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast Nat.le_succ n))
    have hsbp : ∑ n ∈ Finset.Ioc M M', ((w n : ℝ) : ℂ) * (S n - S (n - 1)) =
        ((w M' : ℝ) : ℂ) * S M' - ((w (M + 1) : ℝ) : ℂ) * S M +
          ∑ n ∈ Finset.Ico (M + 1) M', (((w n - w (n + 1) : ℝ) : ℂ)) * S n := by
      have hsplit : ∑ n ∈ Finset.Ioc M M', ((w n : ℝ) : ℂ) * (S n - S (n - 1)) =
          (∑ n ∈ Finset.Ioc M M', ((w n : ℝ) : ℂ) * S n) -
          ∑ n ∈ Finset.Ioc M M', ((w n : ℝ) : ℂ) * S (n - 1) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hshift : ∑ n ∈ Finset.Ioc M M', ((w n : ℝ) : ℂ) * S (n - 1) =
          ∑ j ∈ Finset.Ico M M', ((w (j + 1) : ℝ) : ℂ) * S j := by
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; rcases Finset.mem_Ioc.1 hn with ⟨h1, h2⟩; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
        · intro n1 hn1 n2 hn2 h; rcases Finset.mem_Ioc.1 hn1 with ⟨h1, _⟩; rcases Finset.mem_Ioc.1 hn2 with ⟨h2, _⟩; omega
        · intro j hj; rcases Finset.mem_Ico.1 hj with ⟨h1, h2⟩
          exact ⟨j + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro n hn; rcases Finset.mem_Ioc.1 hn with ⟨h1, _⟩; rw [Nat.sub_add_cancel (by omega)]
      have hIoc_eq : Finset.Ioc M M' = insert M' (Finset.Ico (M + 1) M') := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega
      have hIco_eq : Finset.Ico M M' = insert M (Finset.Ico (M + 1) M') := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, hshift, hIoc_eq, hIco_eq,
        Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
      have hsub : ∑ n ∈ Finset.Ico (M + 1) M', ((w n : ℝ) : ℂ) * S n -
          ∑ n ∈ Finset.Ico (M + 1) M', ((w (n + 1) : ℝ) : ℂ) * S n =
          ∑ n ∈ Finset.Ico (M + 1) M', (((w n - w (n + 1) : ℝ) : ℂ)) * S n := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
      linear_combination hsub
    rw [hsbp]
    let Bnd : ℝ := 2 * C0 * (M : ℝ) / (Real.log (M : ℝ)) ^ A
    have hBnd_nn : 0 ≤ Bnd := by dsimp [Bnd, C0, Cpp]; positivity
    have htele : ∑ n ∈ Finset.Ico (M + 1) M', (w n - w (n + 1)) = w (M + 1) - w M' := by
      have h1 : ∀ k : ℕ, ∑ i ∈ Finset.range k, (w (M + 1 + i) - w (M + 1 + i + 1)) =
          w (M + 1) - w (M + 1 + k) := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih, show M + 1 + (k + 1) = M + 1 + k + 1 by omega]; ring
      have hbij : ∑ n ∈ Finset.Ico (M + 1) M', (w n - w (n + 1)) =
          ∑ i ∈ Finset.range (M' - (M + 1)), (w (M + 1 + i) - w (M + 1 + i + 1)) := by
        symm; refine Finset.sum_bij (fun i _ => M + 1 + i)
          (fun i hi => by rw [Finset.mem_range] at hi; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun n hn => by rcases Finset.mem_Ico.1 hn with ⟨h1, h2⟩; exact ⟨n - (M + 1), Finset.mem_range.2 (by omega), by omega⟩)
          (fun _ _ => rfl)
      rw [hbij, h1]; congr 2; omega
    have hmid : ‖∑ n ∈ Finset.Ico (M + 1) M', (((w n - w (n + 1) : ℝ) : ℂ)) * S n‖ ≤ (w (M + 1) - w M') * Bnd := by
      calc _ ≤ ∑ n ∈ Finset.Ico (M + 1) M', (w n - w (n + 1)) * Bnd := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
            rcases Finset.mem_Ico.1 hn with ⟨h1, h2⟩
            have hnn : 0 ≤ w n - w (n + 1) := sub_nonneg.2 (hw_anti n (Finset.mem_Ico.2 ⟨by omega, h2⟩))
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left (hS_bd n (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hnn
        _ = (w (M + 1) - w M') * Bnd := by rw [← Finset.sum_mul, htele]
    have h1 : ‖((w M' : ℝ) : ℂ) * S M'‖ ≤ w M' * Bnd := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos M' (Finset.mem_Icc.2 ⟨hMM', le_rfl⟩))]
      exact mul_le_mul_of_nonneg_left (hS_bd M' (Finset.mem_Icc.2 ⟨hMM', le_rfl⟩))
        (hw_pos M' (Finset.mem_Icc.2 ⟨hMM', le_rfl⟩)).le
    have h2 : ‖((w (M + 1) : ℝ) : ℂ) * S M‖ ≤ w (M + 1) * Bnd := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos (M + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))]
      exact mul_le_mul_of_nonneg_left (hS_bd M (Finset.mem_Icc.2 ⟨le_rfl, hMM'⟩))
        (hw_pos (M + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).le
    have hwM1_le : w (M + 1) ≤ 3 := by
      have hlog2 : (1 / 3 : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
        have h1 : Real.exp (1 / 3 : ℝ) ≤ 2 := by
          have h3 : Real.exp (1 / 3 : ℝ) ^ 3 = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 3 : ℝ), sq_nonneg (Real.exp (1 / 3 : ℝ) - 1)]
        rw [← Real.log_exp (1 / 3 : ℝ)]
        exact Real.log_le_log (Real.exp_pos _) (h1.trans (by exact_mod_cast (by omega : 2 ≤ M + 1)))
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 3) hlog2
      dsimp [w]; norm_num at hinv; simpa only [Nat.cast_add, Nat.cast_one] using hinv
    have htri := (norm_add_le (((w M' : ℝ) : ℂ) * S M' - ((w (M + 1) : ℝ) : ℂ) * S M)
      (∑ n ∈ Finset.Ico (M + 1) M', (((w n - w (n + 1) : ℝ) : ℂ)) * S n)).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    calc _ ≤ 2 * w (M + 1) * Bnd := by linarith
      _ ≤ 2 * 3 * Bnd := by gcongr
      _ = 12 * C0 * (M : ℝ) / (Real.log (M : ℝ)) ^ A := by dsimp [Bnd]; ring
      _ ≤ max C4 (12 * C0) * (M : ℝ) / (Real.log (M : ℝ)) ^ A := by gcongr; exact le_max_right _ _

end AllFreqGrossenSW

end

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
