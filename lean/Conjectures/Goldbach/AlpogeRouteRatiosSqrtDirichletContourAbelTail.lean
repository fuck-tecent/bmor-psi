import Mathlib

namespace AlpogeRouteRatiosSqrtDirichletContourAbelTailAux

open Complex Filter Topology Finset Set MeasureTheory Asymptotics

/-! ### Section 1: Character block sum bounds -/

private lemma sum_range_dirichlet_eq_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (shift : ℕ) :
    ∑ i ∈ Finset.range q, χ ((shift + i : ℕ) : ZMod q) = 0 := by
  cases q with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    have h1 : (∑ i ∈ Finset.range (n + 1), χ ((shift + i : ℕ) : ZMod (n + 1))) =
        ∑ x : ZMod (n + 1), χ ((shift : ZMod (n + 1)) + x) := by
      rw [← Fin.sum_univ_eq_sum_range]
      change (∑ x : ZMod (n + 1), χ ((shift + x.val : ℕ) : ZMod (n + 1))) =
        ∑ x : ZMod (n + 1), χ ((shift : ZMod (n + 1)) + x)
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.cast_add, ZMod.natCast_zmod_val x]
    have h2 : (∑ x : ZMod (n + 1), χ ((shift : ZMod (n + 1)) + x)) =
        ∑ x : ZMod (n + 1), χ x := by
      simpa [Equiv.addLeft] using
        Equiv.sum_comp (Equiv.addLeft (shift : ZMod (n + 1))) (fun x => χ x)
    rw [h1, h2, χ.sum_eq_zero_of_ne_one hχ]

private lemma norm_sum_range_dirichlet_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (L shift : ℕ) :
    ‖∑ i ∈ Finset.range L, χ ((shift + i : ℕ) : ZMod q)‖ ≤ (q : ℝ) := by
  induction L using Nat.strong_induction_on generalizing shift with
  | ind L ih =>
    by_cases hLq : L < q
    · calc
        ‖∑ i ∈ Finset.range L, χ ((shift + i : ℕ) : ZMod q)‖
            ≤ ∑ i ∈ Finset.range L, ‖χ ((shift + i : ℕ) : ZMod q)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range L, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => χ.norm_le_one _
        _ = (L : ℝ) := by simp
        _ ≤ (q : ℝ) := by exact_mod_cast hLq.le
    · have hqL : q ≤ L := le_of_not_gt hLq
      have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
      have hsub : L - q < L := Nat.sub_lt (lt_of_lt_of_le hqpos hqL) hqpos
      have hsplit : L = q + (L - q) := (Nat.add_sub_of_le hqL).symm
      rw [hsplit, Finset.sum_range_add, sum_range_dirichlet_eq_zero χ hχ shift, zero_add]
      have hshift : (∑ i ∈ Finset.range (L - q), χ ((shift + (q + i) : ℕ) : ZMod q)) =
          ∑ i ∈ Finset.range (L - q), χ (((shift + q) + i : ℕ) : ZMod q) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.add_assoc]
      rw [hshift]
      exact ih (L - q) hsub (shift + q)

private def tailCoeff (q M : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n ≤ M then 0 else χ (n : ZMod q)

private noncomputable def tailSum (q M : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, tailCoeff q M χ k

private lemma sum_Icc_tailCoeff_eq_range (q M : ℕ) (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, tailCoeff q M χ k =
      ∑ i ∈ Finset.range (N - M), χ ((M + 1 + i : ℕ) : ZMod q) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), ih]
    by_cases hNM : N + 1 ≤ M
    · have h1 : N + 1 - M = 0 := Nat.sub_eq_zero_of_le hNM
      have h2 : N - M = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_succ_le hNM)
      simp [tailCoeff, hNM, h1, h2]
    · have hMN : M ≤ N := Nat.le_of_lt_succ (lt_of_not_ge hNM)
      have hsub : N + 1 - M = (N - M) + 1 := Nat.succ_sub hMN
      rw [hsub, Finset.sum_range_succ, tailCoeff, ite_eq_right hNM]
      congr 3
      omega

private lemma norm_sum_Icc_tailCoeff_le {q : ℕ} [NeZero q] (M : ℕ)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 N, tailCoeff q M χ k‖ ≤ (q : ℝ) := by
  rw [sum_Icc_tailCoeff_eq_range]
  exact norm_sum_range_dirichlet_le χ hχ (N - M) (M + 1)

private lemma norm_tailSum_le {q : ℕ} [NeZero q] (M : ℕ)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    ‖tailSum q M χ t‖ ≤ (q : ℝ) :=
  norm_sum_Icc_tailCoeff_le M χ hχ ⌊t⌋₊

private lemma tailSum_eq_zero_of_le (q M : ℕ) (χ : DirichletCharacter ℂ q) {t : ℝ}
    (ht : t ≤ (M : ℝ)) : tailSum q M χ t = 0 := by
  rw [tailSum, sum_Icc_tailCoeff_eq_range]
  have hfl : ⌊t⌋₊ ≤ M := Nat.floor_le_of_le ht
  rw [Nat.sub_eq_zero_of_le hfl]
  simp

private lemma measurable_tailSum (q M : ℕ) (χ : DirichletCharacter ℂ q) :
    Measurable (tailSum q M χ) :=
  (measurable_of_countable (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, tailCoeff q M χ k)).comp
    Nat.measurable_floor

private lemma locallyIntegrableOn_tailSum {q : ℕ} [NeZero q] (M : ℕ)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    LocallyIntegrableOn (tailSum q M χ) (Ioi (0 : ℝ)) := by
  refine ((locallyIntegrable_const (q : ℝ)).mono
    (measurable_tailSum q M χ).aestronglyMeasurable ?_).locallyIntegrableOn _
  exact .of_forall fun t => (norm_tailSum_le M χ hχ t).trans (le_abs_self _)

/-! ### Section 2: Real improper integrals on (a, infinity) -/

private lemma integral_Ioi_rpow_neg_sub_one {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    (∫ t in Ioi a, t ^ (-σ - 1)) = a ^ (-σ) / σ := by
  have hp : -σ - 1 < -1 := by linarith
  rw [integral_Ioi_rpow_of_lt hp ha]
  have he : -σ - 1 + 1 = -σ := by ring
  rw [he, neg_div_neg_eq]

private lemma hasDerivAt_log_rpow_antideriv {σ t : ℝ} (ht : 0 < t) (hσ : 0 < σ) :
    HasDerivAt (fun x : ℝ => -(x ^ (-σ) * (Real.log x / σ + 1 / σ ^ 2)))
      (Real.log t * t ^ (-σ - 1)) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-σ)) (-σ * t ^ (-σ - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h2 : HasDerivAt (fun x : ℝ => Real.log x / σ + 1 / σ ^ 2) (t⁻¹ / σ) t :=
    ((Real.hasDerivAt_log ht.ne').div_const σ).add_const (1 / σ ^ 2)
  have h3 := (h1.mul h2).neg
  convert h3 using 1
  have hpow : t ^ (-σ - 1) = t ^ (-σ) * t⁻¹ := by
    rw [Real.rpow_sub_one ht.ne' (-σ), div_eq_mul_inv]
  have ht0 : t ≠ 0 := ht.ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  rw [hpow]
  field_simp [ht0, hσ0]
  ring

private lemma tendsto_log_rpow_antideriv_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun x : ℝ => -(x ^ (-σ) * (Real.log x / σ + 1 / σ ^ 2))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => x ^ (-σ) * Real.log x) atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop hσ).tendsto_div_nhds_zero
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_neg hx.le, div_eq_inv_mul]
  have hrpow : Tendsto (fun x : ℝ => x ^ (-σ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hσ
  have hcomb : Tendsto (fun x : ℝ => -((x ^ (-σ) * Real.log x) / σ + x ^ (-σ) / σ ^ 2))
      atTop (𝓝 (-((0 : ℝ) / σ + 0 / σ ^ 2))) :=
    ((hlog.div_const σ).add (hrpow.div_const (σ ^ 2))).neg
  simp only [zero_div, zero_add, neg_zero] at hcomb
  refine hcomb.congr' (.of_forall fun x => ?_)
  ring

private lemma integrableOn_Ioi_log_mul_rpow {a σ : ℝ} (ha : 1 ≤ a) (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => Real.log t * t ^ (-σ - 1)) (Ioi a) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  refine integrableOn_Ioi_deriv_of_nonneg'
    (fun t ht => hasDerivAt_log_rpow_antideriv (lt_of_lt_of_le ha0 ht) hσ)
    (fun t ht => ?_) (tendsto_log_rpow_antideriv_atTop hσ)
  have ht1 : 1 ≤ t := ha.trans ht.out.le
  exact mul_nonneg (Real.log_nonneg ht1) (Real.rpow_nonneg (zero_le_one.trans ht1) _)

private lemma integral_Ioi_log_mul_rpow {a σ : ℝ} (ha : 1 ≤ a) (hσ : 0 < σ) :
    (∫ t in Ioi a, Real.log t * t ^ (-σ - 1)) =
      a ^ (-σ) * (Real.log a / σ + 1 / σ ^ 2) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t ht => hasDerivAt_log_rpow_antideriv (lt_of_lt_of_le ha0 ht) hσ)
    (fun t ht => by
      have ht1 : 1 ≤ t := ha.trans ht.out.le
      exact mul_nonneg (Real.log_nonneg ht1) (Real.rpow_nonneg (zero_le_one.trans ht1) _))
    (tendsto_log_rpow_antideriv_atTop hσ)
  simpa only [zero_sub, neg_neg] using h

/-! ### Section 3: Mellin representation, derivative, and tail bounds -/

private lemma mellin_tailSum_hasDerivAt {q M : ℕ} [NeZero q] (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t => Real.log t • tailSum q M χ t) (-s) ∧
      HasDerivAt (mellin (tailSum q M χ))
        (mellin (fun t => Real.log t • tailSum q M χ t) (-s)) (-s) := by
  have hloc : LocallyIntegrableOn (tailSum q M χ) (Ioi (0 : ℝ)) :=
    locallyIntegrableOn_tailSum M χ hχ
  have htop : tailSum q M χ =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    refine isBigO_iff.mpr ⟨(q : ℝ), Eventually.of_forall fun t => ?_⟩
    simpa using norm_tailSum_le M χ hχ t
  have hbot : tailSum q M χ =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    refine isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht
    have htM : t ≤ (M : ℝ) := ht.le.trans (by exact_mod_cast hM)
    simp [tailSum_eq_zero_of_le q M χ htM]
  exact mellin_hasDerivAt_of_isBigO_rpow hloc htop
    (by simpa using hs : (-s).re < 0) hbot (by simp : -s.re - 1 < (-s).re)

private lemma tailIntegral_hasDerivAt {q M : ℕ} [NeZero q] (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun z : ℂ => z * mellin (tailSum q M χ) (-z))
      (mellin (tailSum q M χ) (-s) - s * mellin (fun t => Real.log t • tailSum q M χ t) (-s)) s := by
  have hm : HasDerivAt (fun z : ℂ => mellin (tailSum q M χ) (-z))
      (mellin (fun t => Real.log t • tailSum q M χ t) (-s) * -1) s :=
    (mellin_tailSum_hasDerivAt hM χ hχ hs).2.comp s (hasDerivAt_neg s)
  have hmul := (hasDerivAt_id' s).fun_mul hm
  convert hmul using 1
  ring

private lemma mellin_tailSum_eq_setIntegral_Ioi_M {q M : ℕ} (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (tailSum q M χ) (-s) =
      ∫ t in Ioi (M : ℝ), (t : ℂ) ^ (-s - 1) * tailSum q M χ t := by
  rw [mellin]
  simp_rw [smul_eq_mul]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1
  ext t
  by_cases htM : (M : ℝ) < t
  · have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by exact_mod_cast hM : (0 : ℝ) < M) htM.le
    rw [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
      Set.indicator_of_mem (show t ∈ Ioi (M : ℝ) from htM)]
  · rw [Set.indicator_of_notMem (show t ∉ Ioi (M : ℝ) from htM)]
    by_cases ht0 : (0 : ℝ) < t
    · rw [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
        tailSum_eq_zero_of_le q M χ (not_lt.mp htM), mul_zero]
    · rw [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0)]

private lemma mellin_log_tailSum_eq_setIntegral_Ioi_M {q M : ℕ} (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (fun t => Real.log t • tailSum q M χ t) (-s) =
      ∫ t in Ioi (M : ℝ), (t : ℂ) ^ (-s - 1) * ((Real.log t : ℂ) * tailSum q M χ t) := by
  rw [mellin]
  simp_rw [smul_eq_mul, Complex.real_smul]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1
  ext t
  by_cases htM : (M : ℝ) < t
  · have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by exact_mod_cast hM : (0 : ℝ) < M) htM.le
    rw [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
      Set.indicator_of_mem (show t ∈ Ioi (M : ℝ) from htM)]
  · rw [Set.indicator_of_notMem (show t ∉ Ioi (M : ℝ) from htM)]
    by_cases ht0 : (0 : ℝ) < t
    · rw [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
        tailSum_eq_zero_of_le q M χ (not_lt.mp htM), mul_zero, mul_zero]
    · rw [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0)]

private lemma norm_mellin_tailSum_le {q M : ℕ} [NeZero q] (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖mellin (tailSum q M χ) (-s)‖ ≤ (q : ℝ) * (M : ℝ) ^ (-s.re) / s.re := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  rw [mellin_tailSum_eq_setIntegral_Ioi_M hM χ s]
  have hi : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-s.re - 1)) (Ioi (M : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hM0).const_mul (q : ℝ)
  calc
    ‖∫ t in Ioi (M : ℝ), (t : ℂ) ^ (-s - 1) * tailSum q M χ t‖
        ≤ ∫ t in Ioi (M : ℝ), (q : ℝ) * t ^ (-s.re - 1) := by
      refine norm_integral_le_of_norm_le hi ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hM0.trans ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (-s - 1).re = -s.re - 1 := by simp
      rw [hre, mul_comm (q : ℝ)]
      exact mul_le_mul_of_nonneg_left (norm_tailSum_le M χ hχ t) (Real.rpow_nonneg ht0.le _)
    _ = (q : ℝ) * (M : ℝ) ^ (-s.re) / s.re := by
      rw [integral_const_mul, integral_Ioi_rpow_neg_sub_one hM0 hs, mul_div_assoc]

private lemma norm_mellin_log_tailSum_le {q M : ℕ} [NeZero q] (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖mellin (fun t => Real.log t • tailSum q M χ t) (-s)‖ ≤
      (q : ℝ) * (M : ℝ) ^ (-s.re) * (Real.log (M : ℝ) / s.re + 1 / s.re ^ 2) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le zero_lt_one hM1
  rw [mellin_log_tailSum_eq_setIntegral_Ioi_M hM χ s]
  have hi : IntegrableOn (fun t : ℝ => (q : ℝ) * (Real.log t * t ^ (-s.re - 1))) (Ioi (M : ℝ)) :=
    (integrableOn_Ioi_log_mul_rpow hM1 hs).const_mul (q : ℝ)
  calc
    ‖∫ t in Ioi (M : ℝ), (t : ℂ) ^ (-s - 1) * ((Real.log t : ℂ) * tailSum q M χ t)‖
        ≤ ∫ t in Ioi (M : ℝ), (q : ℝ) * (Real.log t * t ^ (-s.re - 1)) := by
      refine norm_integral_le_of_norm_le hi ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 ≤ t := hM1.trans ht.out.le
      have ht0 : 0 < t := hM0.trans ht
      have hlog : 0 ≤ Real.log t := Real.log_nonneg ht1
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
      have hre : (-s - 1).re = -s.re - 1 := by simp
      rw [hre]
      have hnonneg : 0 ≤ Real.log t * t ^ (-s.re - 1) :=
        mul_nonneg hlog (Real.rpow_nonneg ht0.le _)
      calc
        t ^ (-s.re - 1) * (Real.log t * ‖tailSum q M χ t‖)
            = (Real.log t * t ^ (-s.re - 1)) * ‖tailSum q M χ t‖ := by ring
        _ ≤ (Real.log t * t ^ (-s.re - 1)) * (q : ℝ) :=
            mul_le_mul_of_nonneg_left (norm_tailSum_le M χ hχ t) hnonneg
        _ = (q : ℝ) * (Real.log t * t ^ (-s.re - 1)) := by ring
    _ = (q : ℝ) * (M : ℝ) ^ (-s.re) * (Real.log (M : ℝ) / s.re + 1 / s.re ^ 2) := by
      rw [integral_const_mul, integral_Ioi_log_mul_rpow hM1 hs, mul_assoc]

/-! ### Section 4: Prefix sum derivative and analytic continuation -/

private noncomputable def prefixSum (q M : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range M, χ ((k + 1 : ℕ) : ZMod q) / ((k + 1 : ℕ) : ℂ) ^ s

private noncomputable def prefixDeriv (q M : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -(∑ k ∈ Finset.range M,
    (Real.log ((k + 1 : ℕ) : ℝ) : ℂ) * (χ ((k + 1 : ℕ) : ZMod q) / ((k + 1 : ℕ) : ℂ) ^ s))

private lemma hasDerivAt_prefixSum (q M : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) :
    HasDerivAt (prefixSum q M χ) (prefixDeriv q M χ s) s := by
  have hterm (k : ℕ) :
      HasDerivAt (fun z : ℂ => χ ((k + 1 : ℕ) : ZMod q) / ((k + 1 : ℕ) : ℂ) ^ z)
        (-((Real.log ((k + 1 : ℕ) : ℝ) : ℂ) *
          (χ ((k + 1 : ℕ) : ZMod q) / ((k + 1 : ℕ) : ℂ) ^ s))) s := by
    have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hpow : HasDerivAt (fun z : ℂ => ((k + 1 : ℕ) : ℂ) ^ (-z))
        (((k + 1 : ℕ) : ℂ) ^ (-s) * Complex.log ((k + 1 : ℕ) : ℂ) * (-1)) s :=
      (hasDerivAt_neg s).const_cpow (Or.inl hne)
    have hmul := hpow.const_mul (χ ((k + 1 : ℕ) : ZMod q))
    have hfun : (fun z : ℂ => χ ((k + 1 : ℕ) : ZMod q) / ((k + 1 : ℕ) : ℂ) ^ z) =
        (fun z : ℂ => χ ((k + 1 : ℕ) : ZMod q) * ((k + 1 : ℕ) : ℂ) ^ (-z)) := by
      ext z
      rw [div_eq_mul_inv, Complex.cpow_neg]
    rw [hfun]
    convert hmul using 1
    have hlog : Complex.log ((k + 1 : ℕ) : ℂ) = (Real.log ((k + 1 : ℕ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg _)]
    rw [hlog, div_eq_mul_inv, ← Complex.cpow_neg]
    ring
  induction M with
  | zero =>
    have hfun : prefixSum q 0 χ = fun _ : ℂ => (0 : ℂ) := by
      ext z
      simp [prefixSum]
    have hder : prefixDeriv q 0 χ s = 0 := by
      simp [prefixDeriv]
    rw [hfun, hder]
    exact hasDerivAt_const s (0 : ℂ)
  | succ M ih =>
    have hfun : prefixSum q (M + 1) χ =
        fun z => prefixSum q M χ z + χ ((M + 1 : ℕ) : ZMod q) / ((M + 1 : ℕ) : ℂ) ^ z := by
      ext z
      simp [prefixSum, Finset.sum_range_succ]
    rw [hfun]
    convert ih.add (hterm M) using 1
    simp only [prefixDeriv, Finset.sum_range_succ]
    ring

private lemma LSeries_sub_tailCoeff_eq_prefixSum (q M : ℕ) (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => χ (n : ZMod q)) s - LSeries (tailCoeff q M χ) s = prefixSum q M χ s := by
  have hS1 : LSeriesSummable (fun n : ℕ => χ (n : ZMod q)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ _ => χ.norm_le_one _) hs
  have hS2 : LSeriesSummable (tailCoeff q M χ) s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
    dsimp [tailCoeff]
    split_ifs
    · simp
    · exact χ.norm_le_one _
  rw [LSeries, LSeries, ← hS1.tsum_sub hS2]
  have hsupp : ∀ n ∉ Finset.Icc 1 M,
      LSeries.term (fun n : ℕ => χ (n : ZMod q)) s n - LSeries.term (tailCoeff q M χ) s n = 0 := by
    intro n hn
    by_cases h0 : n = 0
    · simp [LSeries.term, h0]
    · have hgt : M < n := by
        by_contra hle
        exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, le_of_not_gt hle⟩)
      simp [LSeries.term, h0, tailCoeff, not_le.mpr hgt]
  rw [tsum_eq_sum hsupp]
  have hIcc : (∑ n ∈ Finset.Icc 1 M,
      (LSeries.term (fun n : ℕ => χ (n : ZMod q)) s n - LSeries.term (tailCoeff q M χ) s n)) =
      ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ) ^ s := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have h2 : n ≤ M := (Finset.mem_Icc.mp hn).2
    have h0 : n ≠ 0 := (Nat.pos_of_ne_zero (by omega)).ne'
    simp [LSeries.term, h0, tailCoeff, h2]
  rw [hIcc, prefixSum]
  clear hS1 hS2 hsupp hIcc
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), Finset.sum_range_succ, ih]

private lemma LFunction_sub_prefixSum_eq_of_one_lt_re {q M : ℕ} [NeZero q] (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s - prefixSum q M χ s = s * mellin (tailSum q M χ) (-s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, ← LSeries_sub_tailCoeff_eq_prefixSum q M χ hs,
    sub_sub_cancel]
  have hS2 : LSeriesSummable (tailCoeff q M χ) s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
    dsimp [tailCoeff]
    split_ifs
    · simp
    · exact χ.norm_le_one _
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, tailCoeff q M χ k) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (0 : ℝ)) := by
    refine isBigO_iff.mpr ⟨(q : ℝ), Eventually.of_forall fun n => ?_⟩
    simpa using norm_sum_Icc_tailCoeff_le M χ hχ n
  rw [LSeries_eq_mul_integral (tailCoeff q M χ) le_rfl (zero_lt_one.trans hs) hS2 hO]
  congr 1
  rw [mellin]
  simp_rw [smul_eq_mul]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1
  ext t
  by_cases ht1 : (1 : ℝ) < t
  · have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht1
    rw [Set.indicator_of_mem ht1, Set.indicator_of_mem ht0]
    change tailSum q M χ t * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s - 1) * tailSum q M χ t
    rw [mul_comm]
    congr 2
    ring
  · rw [Set.indicator_of_notMem ht1]
    by_cases ht0 : (0 : ℝ) < t
    · have htM : t ≤ (M : ℝ) := (not_lt.mp ht1).trans (by exact_mod_cast hM)
      rw [Set.indicator_of_mem ht0, tailSum_eq_zero_of_le q M χ htM, mul_zero]
    · rw [Set.indicator_of_notMem ht0]

private lemma LFunction_sub_prefixSum_eq {q M : ℕ} [NeZero q] (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s - prefixSum q M χ s = s * mellin (tailSum q M χ) (-s) := by
  let H : ℂ → ℂ := fun z => χ.LFunction z - prefixSum q M χ z
  let G : ℂ → ℂ := fun z => z * mellin (tailSum q M χ) (-z)
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hH : AnalyticOnNhd ℂ H {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z _ => ?_) hopen
    exact ((DirichletCharacter.differentiable_LFunction hχ z).sub
      (hasDerivAt_prefixSum q M χ z).differentiableAt).differentiableWithinAt
  have hG : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hopen
    exact (tailIntegral_hasDerivAt hM χ hχ hz).differentiableAt.differentiableWithinAt
  have he : H =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [(Complex.continuous_re.tendsto (2 : ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))] with z hz
    exact LFunction_sub_prefixSum_eq_of_one_lt_re hM χ hχ hz
  exact hH.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) he hs

private lemma deriv_LFunction_sub_prefixDeriv_eq {q M : ℕ} [NeZero q] (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    deriv χ.LFunction s - prefixDeriv q M χ s =
      mellin (tailSum q M χ) (-s) - s * mellin (fun t => Real.log t • tailSum q M χ t) (-s) := by
  let H : ℂ → ℂ := fun z => χ.LFunction z - prefixSum q M χ z
  let G : ℂ → ℂ := fun z => z * mellin (tailSum q M χ) (-z)
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : H =ᶠ[𝓝 s] G := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact LFunction_sub_prefixSum_eq hM χ hχ hz
  have hH : HasDerivAt H (deriv χ.LFunction s - prefixDeriv q M χ s) s :=
    (DirichletCharacter.differentiable_LFunction hχ s).hasDerivAt.sub
      (hasDerivAt_prefixSum q M χ s)
  have hG : HasDerivAt G
      (mellin (tailSum q M χ) (-s) - s * mellin (fun t => Real.log t • tailSum q M χ t) (-s)) s :=
    tailIntegral_hasDerivAt hM χ hχ hs
  rw [← hH.deriv, heq.deriv_eq, hG.deriv]

theorem main_bounds :
    ∀ (q M : ℕ) [NeZero q], 3 ≤ q → 1 ≤ M →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 0 < s.re →
        let σ := s.re
        let c := fun k : ℕ => χ ((k+1 : ℕ) : ZMod q)/((k+1 : ℕ) : ℂ)^s
        let S := ∑ k ∈ Finset.range M, c k
        let D := -(∑ k ∈ Finset.range M, (Real.log ((k+1 : ℕ) : ℝ) : ℂ)*c k)
        ‖χ.LFunction s-S‖ ≤ (q : ℝ)*‖s‖*(M : ℝ)^(-σ)/σ ∧
        ‖deriv χ.LFunction s-D‖ ≤
          (q : ℝ)*(M : ℝ)^(-σ)*((‖s‖*Real.log (M : ℝ)+1)/σ+‖s‖/σ^2) := by
  intro q M _ _ hM χ hχ s hs
  dsimp only
  have h1 : ‖mellin (tailSum q M χ) (-s)‖ ≤ (q : ℝ) * (M : ℝ) ^ (-s.re) / s.re :=
    norm_mellin_tailSum_le hM χ hχ hs
  have h2 : ‖mellin (fun t => Real.log t • tailSum q M χ t) (-s)‖ ≤
      (q : ℝ) * (M : ℝ) ^ (-s.re) * (Real.log (M : ℝ) / s.re + 1 / s.re ^ 2) :=
    norm_mellin_log_tailSum_le hM χ hχ hs
  constructor
  · have heq := LFunction_sub_prefixSum_eq hM χ hχ hs
    change ‖χ.LFunction s - prefixSum q M χ s‖ ≤ (q : ℝ) * ‖s‖ * (M : ℝ) ^ (-s.re) / s.re
    rw [heq, norm_mul]
    calc
      ‖s‖ * ‖mellin (tailSum q M χ) (-s)‖
          ≤ ‖s‖ * ((q : ℝ) * (M : ℝ) ^ (-s.re) / s.re) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg s)
      _ = (q : ℝ) * ‖s‖ * (M : ℝ) ^ (-s.re) / s.re := by ring
  · have heq := deriv_LFunction_sub_prefixDeriv_eq hM χ hχ hs
    change ‖deriv χ.LFunction s - prefixDeriv q M χ s‖ ≤
      (q : ℝ) * (M : ℝ) ^ (-s.re) * ((‖s‖ * Real.log (M : ℝ) + 1) / s.re + ‖s‖ / s.re ^ 2)
    rw [heq]
    calc
      ‖mellin (tailSum q M χ) (-s) - s * mellin (fun t => Real.log t • tailSum q M χ t) (-s)‖
          ≤ ‖mellin (tailSum q M χ) (-s)‖ +
              ‖s * mellin (fun t => Real.log t • tailSum q M χ t) (-s)‖ := norm_sub_le _ _
      _ = ‖mellin (tailSum q M χ) (-s)‖ +
            ‖s‖ * ‖mellin (fun t => Real.log t • tailSum q M χ t) (-s)‖ := by rw [norm_mul]
      _ ≤ (q : ℝ) * (M : ℝ) ^ (-s.re) / s.re +
            ‖s‖ * ((q : ℝ) * (M : ℝ) ^ (-s.re) * (Real.log (M : ℝ) / s.re + 1 / s.re ^ 2)) := by
          exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg s))
      _ = (q : ℝ) * (M : ℝ) ^ (-s.re) * ((‖s‖ * Real.log (M : ℝ) + 1) / s.re + ‖s‖ / s.re ^ 2) := by
          ring

end AlpogeRouteRatiosSqrtDirichletContourAbelTailAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirichletContourAbelTail : (by
  classical
  exact
    ∀ (q M : ℕ) [NeZero q], 3 ≤ q → 1 ≤ M →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 0 < s.re →
        let σ := s.re
        let c := fun k : ℕ => χ ((k+1 : ℕ) : ZMod q)/((k+1 : ℕ) : ℂ)^s
        let S := ∑ k ∈ Finset.range M, c k
        let D := -(∑ k ∈ Finset.range M, (Real.log ((k+1 : ℕ) : ℝ) : ℂ)*c k)
        ‖χ.LFunction s-S‖ ≤ (q : ℝ)*‖s‖*(M : ℝ)^(-σ)/σ ∧
        ‖deriv χ.LFunction s-D‖ ≤
          (q : ℝ)*(M : ℝ)^(-σ)*((‖s‖*Real.log (M : ℝ)+1)/σ+‖s‖/σ^2)) := by
  classical
  exact AlpogeRouteRatiosSqrtDirichletContourAbelTailAux.main_bounds
