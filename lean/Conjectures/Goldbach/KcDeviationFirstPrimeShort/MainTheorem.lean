import Conjectures.Goldbach.KcDeviationFirstPrimeShort.ShiftedFourier

/-!
# Main Theorem: First-Prime Short-Progression Goldbach Deviation under GRH

Assembles the shifted Fourier identity, dynamic low/high major-arc threshold
`Q0 = max ⌊N^(1/4)⌋ ⌈√N / m^(1/4)⌉`, `MajorArcShifted.majorArcLow_shifted_main_term_error`,
and `SobolevWeighted.shifted_discrepancy_cross_bound` to prove
`kc_deviation_first_prime_short_under_grh` (Karalis & Cleveland, Corollary 3I'').
-/

namespace KcFirstPrimeShort

open scoped BigOperators Classical
open MeasureTheory Complex Real Filter Topology Set Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle KcDeviation AddCircle

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma intervalIntegrable_shifted_S {N σ a b η : ℝ} (hN3 : 3 ≤ N) (n : ℕ) :
    IntervalIntegrable (fun y : ℝ => smoothBoxHat σ a b y *
      ∫ x : AddCircle (1 : ℝ),
        positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) *
          positiveFrequencySeries (mangoldtWeight N) x * fourier (-(n : ℤ)) x ∂haarAddCircle)
      volume (-η) η := by
  have hc : Continuous (fun y : ℝ => ∫ x : AddCircle (1 : ℝ),
      positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) *
        positiveFrequencySeries (mangoldtWeight N) x * fourier (-(n : ℤ)) x ∂haarAddCircle) := by
    have heq : (fun y : ℝ => ∫ x : AddCircle (1 : ℝ),
        positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) *
          positiveFrequencySeries (mangoldtWeight N) x * fourier (-(n : ℤ)) x ∂haarAddCircle) =
        fun y : ℝ => ∑ t ∈ Finset.range (n + 1), mangoldtWeight N t * mangoldtWeight N (n - t) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ)) :=
      funext (shifted_mangoldt_fourier_coeff hN3 n)
    rw [heq]; fun_prop
  exact (smoothBoxHat_continuous.mul hc).intervalIntegrable _ _

private lemma intervalIntegrable_shifted_J1 {N σ a b : ℝ} {Q0 Q n : ℕ}
    (hN3000 : 3000 ≤ N) (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q) (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N) :
    IntervalIntegrable (fun y : ℝ => smoothBoxHat σ a b y *
      ∫ x : AddCircle (1 : ℝ),
        arcModelLow N Q0 Q (x + (y : AddCircle (1 : ℝ))) *
          arcModelLow N Q0 Q x * fourier (-(n : ℤ)) x ∂haarAddCircle)
      volume (-(1 / (4 * (Q0 : ℝ) * (Q : ℝ)))) (1 / (4 * (Q0 : ℝ) * (Q : ℝ))) := by
  have hN0_pos : 0 < N := by linarith
  have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (hQ0.trans hQ0Q)
  let η1 : ℝ := 1 / (4 * (Q0 : ℝ) * (Q : ℝ))
  have hη1_pos : 0 < η1 := by dsimp only [η1]; positivity
  have hsum_ii : IntervalIntegrable (∑ s ∈ (primesThrough Q0).powerset, fun y : ℝ =>
      if modulusOf s ≤ Q0 then
        (localProduct n s : ℂ) * (smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y)
      else 0) volume (-η1) η1 := by
    refine IntervalIntegrable.sum _ fun s hs => ?_
    split_ifs with hms
    · have hq_pos : 0 < modulusOf s :=
        Finset.prod_pos fun p hp =>
          (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2.pos
      have hdom : IntervalIntegrable (fun y : ℝ =>
          |localProduct n s| * (Real.pi * N) * ‖smoothBoxHat σ a b y‖) volume (-η1) η1 :=
        (smoothBoxHat_continuous.norm.intervalIntegrable (-η1) η1).const_mul _
      refine hdom.mono_fun'
        ((continuous_const.aestronglyMeasurable.mul
          (smoothBoxHat_continuous.aestronglyMeasurable.mul
            (shiftedArcIntegral_aestronglyMeasurable hN0_pos))).restrict)
        (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := norm_shiftedArcIntegral_le (Q := Q) (n := n) hN0_pos hq_pos y
      have h2 : |localProduct n s| * (‖smoothBoxHat σ a b y‖ *
          ‖shiftedArcIntegral N Q (modulusOf s) n y‖) ≤
          |localProduct n s| * (‖smoothBoxHat σ a b y‖ * (Real.pi * N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (abs_nonneg _)
      linarith
    · exact intervalIntegrable_const
  refine hsum_ii.congr fun y hy => ?_
  rw [Finset.sum_apply]
  rw [Set.uIoc_of_le (by linarith : -η1 ≤ η1)] at hy
  have hy_abs : |y| ≤ 1 / (4 * (Q0 : ℝ) * (Q : ℝ)) := abs_le.mpr ⟨hy.1.le, hy.2⟩
  rw [integral_arcModelLow_shifted_fourier hN3000 hQ0 hQ0Q h3Q2 hy_abs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring

private lemma integral_shifted_sub_fourier {N : ℝ} {Q0 Q n : ℕ} (hN3 : 3 ≤ N) (y : ℝ) :
    (∫ x : AddCircle (1 : ℝ),
      (positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) *
          positiveFrequencySeries (mangoldtWeight N) x -
        arcModelLow N Q0 Q (x + (y : AddCircle (1 : ℝ))) *
          arcModelLow N Q0 Q x) * fourier (-(n : ℤ)) x ∂haarAddCircle) =
    (∫ x : AddCircle (1 : ℝ),
      positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) *
        positiveFrequencySeries (mangoldtWeight N) x * fourier (-(n : ℤ)) x ∂haarAddCircle) -
    (∫ x : AddCircle (1 : ℝ),
      arcModelLow N Q0 Q (x + (y : AddCircle (1 : ℝ))) *
        arcModelLow N Q0 Q x * fourier (-(n : ℤ)) x ∂haarAddCircle) := by
  have hN0_pos : 0 < N := by linarith
  have hS_cont : Continuous (positiveFrequencySeries (mangoldtWeight N)) :=
    series_continuous (mangoldtWeight_summable (by linarith))
  have hS2 : MemLp (positiveFrequencySeries (mangoldtWeight N)) 2 haarAddCircle := by
    obtain ⟨MS, hMS⟩ := isCompact_univ.exists_bound_of_continuousOn hS_cont.continuousOn
    exact MemLp.of_bound hS_cont.aestronglyMeasurable MS
      (Filter.Eventually.of_forall fun x => hMS x (Set.mem_univ x))
  have hS2_sh : MemLp (fun x => positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ)))) 2 haarAddCircle :=
    hS2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)
  have hJ1_2 : MemLp (arcModelLow N Q0 Q) 2 haarAddCircle := arcModelLow_memLp hN0_pos Q0 Q 2
  have hJ1_2_sh : MemLp (fun x => arcModelLow N Q0 Q (x + (y : AddCircle (1 : ℝ)))) 2 haarAddCircle :=
    hJ1_2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)
  have hSS_int : Integrable (fun x : AddCircle (1 : ℝ) =>
      positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) *
        positiveFrequencySeries (mangoldtWeight N) x * fourier (-(n : ℤ)) x) haarAddCircle := by
    have hp1 := hS2_sh.integrable_mul hS2
    refine hp1.norm.mono' (hp1.aestronglyMeasurable.mul (fourier (-(n : ℤ))).continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Pi.mul_apply]
    rw [norm_mul, show ‖fourier (-(n : ℤ)) x‖ = 1 by simp [fourier_apply], mul_one]
  have hJJ_int : Integrable (fun x : AddCircle (1 : ℝ) =>
      arcModelLow N Q0 Q (x + (y : AddCircle (1 : ℝ))) *
        arcModelLow N Q0 Q x * fourier (-(n : ℤ)) x) haarAddCircle := by
    have hp1 := hJ1_2_sh.integrable_mul hJ1_2
    refine hp1.norm.mono' (hp1.aestronglyMeasurable.mul (fourier (-(n : ℤ))).continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Pi.mul_apply]
    rw [norm_mul, show ‖fourier (-(n : ℤ)) x‖ = 1 by simp [fourier_apply], mul_one]
  have hrew : (fun x : AddCircle (1 : ℝ) =>
      (positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) *
          positiveFrequencySeries (mangoldtWeight N) x -
        arcModelLow N Q0 Q (x + (y : AddCircle (1 : ℝ))) * arcModelLow N Q0 Q x) *
        fourier (-(n : ℤ)) x) =
      fun x => positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) *
          positiveFrequencySeries (mangoldtWeight N) x * fourier (-(n : ℤ)) x -
        arcModelLow N Q0 Q (x + (y : AddCircle (1 : ℝ))) *
          arcModelLow N Q0 Q x * fourier (-(n : ℤ)) x := by ext x; ring
  rw [hrew, integral_sub hSS_int hJJ_int]

private lemma intervalIntegrable_shifted_diff_term {N σ a b c : ℝ} {Q0 Q n : ℕ}
    (hN3000 : 3000 ≤ N) (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q) (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N) :
    IntervalIntegrable (fun y : ℝ =>
      (c : ℂ) * (smoothBoxHat σ a b y *
        ∫ x : AddCircle (1 : ℝ),
          (positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) *
              positiveFrequencySeries (mangoldtWeight N) x -
            arcModelLow N Q0 Q (x + (y : AddCircle (1 : ℝ))) *
              arcModelLow N Q0 Q x) * fourier (-(n : ℤ)) x ∂haarAddCircle))
      volume (-(1 / (4 * (Q0 : ℝ) * (Q : ℝ)))) (1 / (4 * (Q0 : ℝ) * (Q : ℝ))) := by
  have hN3 : 3 ≤ N := by linarith
  have hS := intervalIntegrable_shifted_S (σ := σ) (a := a) (b := b) (η := 1 / (4 * (Q0 : ℝ) * (Q : ℝ))) hN3 n
  have hJ1 := intervalIntegrable_shifted_J1 (σ := σ) (a := a) (b := b) (n := n) hN3000 hQ0 hQ0Q h3Q2
  refine ((hS.sub hJ1).const_mul (c : ℂ)).congr fun y _ => ?_
  change (c : ℂ) * (_ - _) = _
  rw [← mul_sub, ← integral_shifted_sub_fourier hN3 y]

set_option maxHeartbeats 3000000 in
/-- Core bound for positive step `d > 0`, sufficiently large `N ≥ N₀`, and the good subset where
`goldbachR n ≤ 2 * n * singularSeriesS n`. -/
private lemma core_progression_bound_pos
    (C7 CJ C_main : ℝ) (hC7 : 0 < C7) (hCJ : 0 < CJ) (hC_main : 0 < C_main)
    (hgrid : ∀ (N : ℝ) (k : ℕ) (h β : ℝ),
      3 ≤ N → 1 ≤ k → (k : ℝ) ≤ h → h ≤ N →
      ∑ j ∈ Finset.range k,
        ∫ t in -(1 / h)..(1 / h),
          ‖circleDiscrepancy N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
        C7 * N * Real.sqrt ((k : ℝ) / h) * (Real.log (3 * N)) ^ 2)
    (hJ_en : ∀ (N : ℝ), 3 ≤ N →
      ∫ x : AddCircle (1 : ℝ),
        ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ ^ 2 ∂haarAddCircle ≤
        CJ * N * Real.log (3 * N))
    (hMain : ∀ {N σ a b : ℝ} {Q0 Q n : ℕ},
      3000 ≤ N → 0 < σ → a ≤ b → b - a ≤ 3 * N →
      16 ≤ Q0 → Q0 ≤ Q → 3 * (Q : ℝ) ^ 2 ≤ N → Real.sqrt (N / 3) / 2 ≤ (Q : ℝ) →
      N ≤ (n : ℝ) → (n : ℝ) ≤ 2 * N → Even n → n ≤ Q0 ^ 6 →
      1 ≤ σ * (1 / (4 * (Q0 : ℝ) * (Q : ℝ))) →
      ‖(∫ y in -(1 / (4 * (Q0 : ℝ) * (Q : ℝ)))..(1 / (4 * (Q0 : ℝ) * (Q : ℝ))),
          smoothBoxHat σ a b y *
            (∫ x, arcModelLow N Q0 Q (x + (y : AddCircle (1 : ℝ))) *
              arcModelLow N Q0 Q x * fourier (-(n : ℤ)) x ∂haarAddCircle)) -
        Complex.exp (-(n : ℝ) / N) *
          ((∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v : ℝ) : ℂ) *
          (singularSeriesS n : ℂ)‖ ≤
        C_main * (N * (n : ℝ) ^ (1 / 64 : ℝ) *
            Real.exp (-(Real.pi ^ 2 * (σ * (1 / (4 * (Q0 : ℝ) * (Q : ℝ)))) ^ 2)) +
          (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) *
            (Real.log (3 * N)) ^ 2 +
          N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ))) :
    ∃ (N0 C_core : ℝ), 3000 ≤ N0 ∧ 0 < C_core ∧
      ∀ (N ϑ : ℝ), N0 ≤ N → N ^ (-1 / 10 : ℝ) ≤ ϑ → ϑ ≤ 1 →
        ∀ (a d : ℤ) (m : ℕ), 0 < d →
          (((Finset.range m).filter (fun k : ℕ =>
            let n := a + d * (k : ℤ)
            N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
            goldbachR n.toNat ≤ 2 * (n.toNat : ℝ) * singularSeriesS n.toNat ∧
            ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (n : ℝ) ∧
              |intervalGoldbachR n.toNat lo hi lc rc - (hi - lo) * singularSeriesS n.toNat| >
                ϑ * (n : ℝ) * singularSeriesS n.toNat)).card : ℝ) ≤
            C_core * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
  -- Choose N0 large enough that all lower-order power/log errors are ≤ (1/64) * exp(-2) * N^(9/10)
  let K_err : ℝ := max (10 ^ 6) (10 ^ 6 * (C_main + 1))
  have hK_pos : 10 ^ 6 ≤ K_err := le_max_left _ _
  let N0 : ℝ := max (10 ^ 30 : ℝ) (K_err ^ (64 : ℕ))
  have hN0_ge : 3000 ≤ N0 := le_trans (by norm_num) (le_max_left _ _)
  let C_cross : ℝ := (2 * Real.sqrt CJ + Real.sqrt (800 + 2 * CJ)) * Real.sqrt (20 * C7)
  let C_tot : ℝ := Real.sqrt 32 + C_cross
  let C_core : ℝ := max (10 ^ 9 : ℝ) ((16 * Real.exp 2 * 64 * C_tot) ^ 2 + 1)
  refine ⟨N0, C_core, hN0_ge, by positivity, ?_⟩
  intro N ϑ hN_ge hϑ0 hϑ1 a d m hd_pos
  have hN3000 : 3000 ≤ N := hN0_ge.trans hN_ge
  have hN3 : 3 ≤ N := by linarith
  have hN0_pos : 0 < N := by linarith
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0_pos _) hϑ0
  have hL_ge1 : 1 ≤ Real.log (3 * N) := by
    have : Real.exp 1 ≤ 3 * N := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (3 * N) := Real.log_le_log (Real.exp_pos 1) this
  have hLϑ : (1 / 2 : ℝ) ≤ Real.log (2 / ϑ) := half_le_log_two_div hϑ_pos hϑ1
  -- Trivial case: m = 0 or small m
  let B_idx := (Finset.range m).filter (fun k : ℕ =>
    let n := a + d * (k : ℤ)
    N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
    goldbachR n.toNat ≤ 2 * (n.toNat : ℝ) * singularSeriesS n.toNat ∧
    ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (n : ℝ) ∧
      |intervalGoldbachR n.toNat lo hi lc rc - (hi - lo) * singularSeriesS n.toNat| >
        ϑ * (n : ℝ) * singularSeriesS n.toNat)
  change (B_idx.card : ℝ) ≤ _
  by_cases hm_small : (m : ℝ) ≤ (10000 : ℝ) ^ 4 * (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6
  · have hcard_le_m : (B_idx.card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hsqrt_le : Real.sqrt (m : ℝ) ≤ 10000 ^ 2 * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * (Real.log (3 * N)) ^ 3 := by
      have h1 : (m : ℝ) ≤ (10000 ^ 2 * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * (Real.log (3 * N)) ^ 3) ^ 2 := by
        calc (m : ℝ) ≤ (10000 : ℝ) ^ 4 * (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6 := hm_small
          _ = (10000 ^ 2 * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * (Real.log (3 * N)) ^ 3) ^ 2 := by ring
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
    calc (B_idx.card : ℝ) ≤ (m : ℝ) := hcard_le_m
      _ = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg m)).symm
      _ ≤ (10000 ^ 2 * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * (Real.log (3 * N)) ^ 3) * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
      _ = 10 ^ 8 * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by ring
      _ ≤ C_core * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
          have hC : (10 ^ 8 : ℝ) ≤ C_core := le_trans (by norm_num) (le_max_left _ _)
          have hfac : 0 ≤ (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
            positivity
          nlinarith
  push Not at hm_small
  have hm_pos : 1 ≤ m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    rw [hm0, Nat.cast_zero] at hm_small
    have : (0 : ℝ) < (10000 : ℝ) ^ 4 * (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6 := by positivity
    linarith
  -- Map `B_idx` injectively into `B' : Finset ℕ`
  let B' : Finset ℕ := B_idx.image (fun k : ℕ => (a + d * (k : ℤ)).toNat)
  have hcard_eq : B'.card = B_idx.card := by
    refine Finset.card_image_of_injOn fun k1 hk1 k2 hk2 heq => ?_
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    have hnn1 : 0 ≤ a + d * (k1 : ℤ) := by
      have : (0 : ℝ) ≤ ((a + d * (k1 : ℤ) : ℤ) : ℝ) := by linarith [h1.1]
      exact_mod_cast this
    have hnn2 : 0 ≤ a + d * (k2 : ℤ) := by
      have : (0 : ℝ) ≤ ((a + d * (k2 : ℤ) : ℤ) : ℝ) := by linarith [h2.1]
      exact_mod_cast this
    have hz : a + d * (k1 : ℤ) = a + d * (k2 : ℤ) := by
      have := congr_arg (fun x : ℕ => (x : ℤ)) heq
      rwa [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2] at this
    have hdk : d * (k1 : ℤ) = d * (k2 : ℤ) := add_left_cancel hz
    have hk : (k1 : ℤ) = (k2 : ℤ) := mul_left_cancel₀ hd_pos.ne' hdk
    exact_mod_cast hk
  rw [← hcard_eq]
  by_cases hB2 : B'.card < 2
  · have h1 : (B'.card : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hB2
    have hm1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; norm_num; exact_mod_cast hm_pos
    have hϑ_inv : 1 ≤ 1 / ϑ ^ 2 := by rw [one_le_div (by positivity)]; nlinarith only [hϑ_pos, hϑ1]
    have hLϑ_sq : (1 / 4 : ℝ) ≤ (Real.log (2 / ϑ)) ^ 2 := by nlinarith only [hLϑ]
    have hL3 : 1 ≤ (Real.log (3 * N)) ^ 3 := one_le_pow₀ hL_ge1
    have hC4 : (4 : ℝ) ≤ C_core := le_trans (by norm_num) (le_max_left _ _)
    have hprod : (1 / 4 : ℝ) ≤ (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
      have hA : (1 / 4 : ℝ) ≤ (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 := by nlinarith only [hϑ_inv, hLϑ_sq]
      have hB : 1 ≤ Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by nlinarith only [hm1, hL3]
      nlinarith only [hA, hB]
    nlinarith only [h1, hC4, hprod]
  push Not at hB2
  -- Set up progression geometry on `B'`
  have hBne : B'.Nonempty := Finset.card_pos.mp (by omega)
  let n0 := B'.min' hBne
  let n1 := B'.max' hBne
  let k_step := d.toNat
  have hk_step_pos : 1 ≤ k_step := by omega
  have hge_n0 : ∀ n ∈ B', n0 ≤ n := fun n hn => Finset.min'_le B' n hn
  have hle_n1 : ∀ n ∈ B', n ≤ n1 := fun n hn => Finset.le_max' B' n hn
  have hmem_props : ∀ n ∈ B', N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
      goldbachR n ≤ 2 * (n : ℝ) * singularSeriesS n ∧
      (∃ k ∈ Finset.range m, a + d * (k : ℤ) = (n : ℤ)) ∧
      (∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (n : ℝ) ∧
        |intervalGoldbachR n lo hi lc rc - (hi - lo) * singularSeriesS n| >
          ϑ * (n : ℝ) * singularSeriesS n) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    have hkf := Finset.mem_filter.mp hk
    have hnn : 0 ≤ a + d * (k : ℤ) := by
      have : (0 : ℝ) ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) := by linarith [hkf.2.1]
      exact_mod_cast this
    have hcast : ((a + d * (k : ℤ)).toNat : ℤ) = a + d * (k : ℤ) := Int.toNat_of_nonneg hnn
    have hcastR : ((a + d * (k : ℤ)).toNat : ℝ) = ((a + d * (k : ℤ) : ℤ) : ℝ) := by exact_mod_cast hcast
    refine ⟨by rw [hcastR]; exact hkf.2.1, by rw [hcastR]; exact hkf.2.2.1, ?_, hkf.2.2.2.2.1, ⟨k, hkf.1, hcast.symm⟩, ?_⟩
    · obtain ⟨r, hr⟩ := hkf.2.2.2.1
      refine ⟨r.toNat, ?_⟩
      have hr_nn : 0 ≤ r := by omega
      omega
    · simpa only [hcastR] using hkf.2.2.2.2.2
  have hdvd_step : ∀ n ∈ B', k_step ∣ (n - n0) := by
    intro n hn
    obtain ⟨k0, _, hk0⟩ := (hmem_props n0 (Finset.min'_mem B' hBne)).2.2.2.2.1
    obtain ⟨k, _, hk⟩ := (hmem_props n hn).2.2.2.2.1
    have hge := hge_n0 n hn
    have hsubZ : ((n - n0 : ℕ) : ℤ) = d * ((k : ℤ) - (k0 : ℤ)) := by
      rw [Nat.cast_sub hge, ← hk, ← hk0]; ring
    have hk_ge : k0 ≤ k := by
      have hnn : (0 : ℤ) ≤ d * ((k : ℤ) - (k0 : ℤ)) := by rw [← hsubZ]; exact Nat.cast_nonneg _
      have hsub_nn : (0 : ℤ) ≤ (k : ℤ) - (k0 : ℤ) := nonneg_of_mul_nonneg_right hnn hd_pos
      omega
    refine ⟨k - k0, ?_⟩
    have hd_eq : (k_step : ℤ) = d := Int.toNat_of_nonneg hd_pos.le
    have : ((n - n0 : ℕ) : ℤ) = ((k_step * (k - k0) : ℕ) : ℤ) := by
      rw [hsubZ, Nat.cast_mul, hd_eq, Nat.cast_sub hk_ge]
    exact_mod_cast this
  have hn0_lt_n1 : n0 < n1 := by
    by_contra hle; push Not at hle
    have hsub : B' ⊆ {n0} := fun n hn => by
      rw [Finset.mem_singleton]
      have h1 := hge_n0 n hn
      have h2 := hle_n1 n hn
      omega
    have := Finset.card_le_card hsub
    simp at this; omega
  let m' : ℕ := (n1 - n0) / k_step + 1
  have hm'_ge2 : 2 ≤ m' := by
    obtain ⟨q, hq⟩ := hdvd_step n1 (Finset.max'_mem B' hBne)
    have hq_pos : 1 ≤ q := by
      by_contra h0; push Not at h0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq; omega
    dsimp only [m']
    rw [hq, Nat.mul_div_cancel_left q (by omega)]; omega
  have hm'_le_m : m' ≤ m := by
    obtain ⟨k0, hk0_mem, hk0⟩ := (hmem_props n0 (Finset.min'_mem B' hBne)).2.2.2.2.1
    obtain ⟨k1, hk1_mem, hk1⟩ := (hmem_props n1 (Finset.max'_mem B' hBne)).2.2.2.2.1
    have hk0_lt : k0 < m := Finset.mem_range.mp hk0_mem
    have hk1_lt : k1 < m := Finset.mem_range.mp hk1_mem
    have hd_eq : (k_step : ℤ) = d := Int.toNat_of_nonneg hd_pos.le
    have hsubZ : ((n1 - n0 : ℕ) : ℤ) = d * ((k1 : ℤ) - (k0 : ℤ)) := by
      rw [Nat.cast_sub hn0_lt_n1.le, ← hk1, ← hk0]; ring
    have hk_ge : k0 ≤ k1 := by
      have hnn : (0 : ℤ) ≤ d * ((k1 : ℤ) - (k0 : ℤ)) := by rw [← hsubZ]; exact Nat.cast_nonneg _
      have hsub_nn : (0 : ℤ) ≤ (k1 : ℤ) - (k0 : ℤ) := nonneg_of_mul_nonneg_right hnn hd_pos
      omega
    have hnat : n1 - n0 = k_step * (k1 - k0) := by
      have : ((n1 - n0 : ℕ) : ℤ) = ((k_step * (k1 - k0) : ℕ) : ℤ) := by
        rw [hsubZ, Nat.cast_mul, hd_eq, Nat.cast_sub hk_ge]
      exact_mod_cast this
    dsimp only [m']
    rw [hnat, Nat.mul_div_cancel_left _ (by omega)]; omega
  let h : ℝ := ((n1 - n0 : ℕ) : ℝ)
  have hh_def : h = ((n1 - n0 : ℕ) : ℝ) := rfl
  have hh_eq : h = ((m' - 1 : ℕ) : ℝ) * (k_step : ℝ) := by
    obtain ⟨q, hq⟩ := hdvd_step n1 (Finset.max'_mem B' hBne)
    have hq_eq : m' - 1 = q := by
      dsimp only [m']; rw [hq, Nat.mul_div_cancel_left q (by omega)]; omega
    dsimp only [h]; rw [hq, hq_eq, Nat.cast_mul, mul_comm]
  have hk_le_h : (k_step : ℝ) ≤ h := by
    rw [hh_eq]
    have h1 : (1 : ℝ) ≤ ((m' - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m' - 1)
    have hks : (0 : ℝ) ≤ (k_step : ℝ) := Nat.cast_nonneg _
    nlinarith only [h1, hks]
  have hh_le_N : h ≤ N := by
    have h0 := (hmem_props n0 (Finset.min'_mem B' hBne)).1
    have h1 := (hmem_props n1 (Finset.max'_mem B' hBne)).2.1
    dsimp only [h]; rw [Nat.cast_sub hn0_lt_n1.le]; linarith
  -- Dynamic threshold Q0 and smoothing parameters R, σ, η1
  let Q : ℕ := arcQ N
  let R : ℝ := Real.sqrt (2 * Real.log (64 / ϑ))
  let σ : ℝ := ϑ * N / (64 * R)
  let Q0 : ℕ := max (Nat.floor (N ^ (1 / 4 : ℝ))) (Nat.ceil (Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)))
  let η1 : ℝ := 1 / (4 * (Q0 : ℝ) * (Q : ℝ))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by
    have : (2 : ℝ) ≤ 64 / ϑ := by rw [le_div_iff₀ hϑ_pos]; linarith
    linarith [Real.log_pos (by linarith : (1 : ℝ) < 64 / ϑ)])
  have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
  have hQ_ge1 : 1 ≤ Q := arcQ_ge_one hN3
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (N / 3) := arcQ_le_sqrt hN3
  have hQ_ge : Real.sqrt (N / 3) / 2 ≤ (Q : ℝ) := sqrt_div_two_le_arcQ hN3
  have h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 2
    rw [Real.sq_sqrt (by positivity)] at hsq; linarith
  have hQ_le_N : (Q : ℝ) ≤ N := arcQ_le_N hN3
  have hN14_ge17 : (17 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    have h1 : (17 : ℝ) ^ (4 : ℝ) ≤ N := by
      have : (17 : ℝ) ^ (4 : ℝ) = (17 : ℝ) ^ (4 : ℕ) := Real.rpow_natCast 17 4
      rw [this]; linarith [le_max_left (10 ^ 30 : ℝ) (K_err ^ (64 : ℕ))]
    calc (17 : ℝ) = ((17 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ N ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hQ0_ge16 : 16 ≤ Q0 := by
    have hfl : 17 ≤ Nat.floor (N ^ (1 / 4 : ℝ)) := Nat.le_floor hN14_ge17
    exact le_trans (by omega) (le_trans hfl (le_max_left _ _))
  have hQ0_ge_N14_half : N ^ (1 / 4 : ℝ) / 2 ≤ (Q0 : ℝ) := by
    have hfl : N ^ (1 / 4 : ℝ) - 1 ≤ (Nat.floor (N ^ (1 / 4 : ℝ)) : ℝ) := (Nat.sub_one_lt_floor _).le
    have hle : (Nat.floor (N ^ (1 / 4 : ℝ)) : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast le_max_left _ _
    linarith
  have hQ0_ge_ratio : Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ) ≤ (Q0 : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hm14_gt : 10000 * (1 / ϑ) * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) < (m : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow4 : (10000 * (1 / ϑ) * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ)) ^ (4 : ℝ) =
        (10000 : ℝ) ^ 4 * (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6 := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith)]
      norm_num
    have hlt : (10000 * (1 / ϑ) * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ)) ^ (4 : ℝ) < (m : ℝ) := by
      rwa [hpow4]
    calc 10000 * (1 / ϑ) * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ)
        = ((10000 * (1 / ϑ) * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ < (m : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_lt_rpow (by positivity) hlt (by norm_num)
  have hm14_gt_100 : (100 : ℝ) < (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (1 : ℝ) ≤ 1 / ϑ := by rw [one_le_div hϑ_pos]; exact hϑ1
    have h2 : (1 : ℝ) ≤ (Real.log (3 * N)) ^ (3 / 2 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    have h3 : 100 ≤ 10000 * (1 / ϑ) * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) := by
      have hA : (1 / 2 : ℝ) ≤ (1 / ϑ) * Real.log (2 / ϑ) := by nlinarith only [h1, hLϑ]
      nlinarith only [hA, h2]
    linarith
  have hQ0_le_Q : Q0 ≤ Q := by
    apply max_le
    · refine Nat.floor_mono ?_
      have hsq : (N ^ (1 / 4 : ℝ)) ^ 2 ≤ (Real.sqrt (N / 3)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hN0_pos.le]
        have : (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 := by norm_num
        rw [this, ← Real.sqrt_eq_rpow]
        have h9 : (9 : ℝ) ≤ N := by linarith
        have : Real.sqrt N ≤ N / 3 := by
          rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith only [h9]⟩
        exact this
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    · refine Nat.ceil_le.mpr ?_
      have h1 : Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt N / 100 :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hm14_gt_100.le
      have h2 : Real.sqrt N / 100 ≤ Real.sqrt (N / 3) / 2 := by
        have hsq : (Real.sqrt N / 100) ^ 2 ≤ (Real.sqrt (N / 3) / 2) ^ 2 := by
          rw [div_pow, div_pow, Real.sq_sqrt hN0_pos.le, Real.sq_sqrt (by positivity)]
          linarith
        exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
      exact h1.trans (h2.trans hQ_ge)
  have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast (by omega : 0 < Q0)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hη1_pos : 0 < η1 := by dsimp only [η1]; positivity
  -- Prove `2 * N ≤ Q0 ^ 6` (so `n ≤ Q0 ^ 6` for all `n ∈ B'`)
  have h2N_le_Q06 : 2 * N ≤ (Q0 : ℝ) ^ 6 := by
    have hpow : (N ^ (1 / 4 : ℝ) / 2) ^ 6 ≤ (Q0 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (by positivity) hQ0_ge_N14_half 6
    have heq : (N ^ (1 / 4 : ℝ) / 2) ^ 6 = N * N ^ (1 / 2 : ℝ) / 64 := by
      rw [div_pow, ← Real.rpow_natCast (N ^ (1 / 4 : ℝ)) 6, ← Real.rpow_mul hN0_pos.le]
      have h32 : (1 / 4 : ℝ) * (6 : ℕ) = 1 + 1 / 2 := by norm_num
      rw [h32, Real.rpow_add hN0_pos, Real.rpow_one]; norm_num
    have hN12 : (128 : ℝ) ≤ N ^ (1 / 2 : ℝ) := by
      have hN1030 : (10 ^ 30 : ℝ) ≤ N := le_trans (le_max_left _ _) hN_ge
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hN0_pos.le]; linarith
    have : 2 * N ≤ N * N ^ (1 / 2 : ℝ) / 64 := by nlinarith only [hN12, hN0_pos]
    linarith
  -- Prove `√(log(3N)) ≤ σ * η1` (which also gives `1 ≤ σ * η1`)
  have hση_ge_sqrtL : Real.sqrt (Real.log (3 * N)) ≤ σ * η1 := by
    have hQ_le_sqN : (Q : ℝ) ≤ Real.sqrt N :=
      hQ_le.trans (Real.sqrt_le_sqrt (by linarith))
    have hR_le_5 : R ≤ 5 * Real.sqrt (Real.log (2 / ϑ)) := sqrt_log64_le hϑ_pos hϑ1
    -- Split by which branch attains `Q0 = max ...`
    rcases le_total (Nat.floor (N ^ (1 / 4 : ℝ))) (Nat.ceil (Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ))) with hbr | hbr
    · -- Branch 2: `Q0 = ⌈√N / m^(1/4)⌉ ≤ 2 * √N / m^(1/4)`
      have hQ0_eq : Q0 = Nat.ceil (Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)) := max_eq_right hbr
      have hrat_ge1 : (1 : ℝ) ≤ Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ) := by
        have hfl : (17 : ℝ) ≤ (Nat.floor (N ^ (1 / 4 : ℝ)) : ℝ) := by
          exact_mod_cast Nat.le_floor hN14_ge17
        have hce : (17 : ℝ) ≤ (Nat.ceil (Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)) : ℝ) :=
          hfl.trans (by exact_mod_cast hbr)
        have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ))
        linarith
      have hQ0_le : (Q0 : ℝ) ≤ 2 * (Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [hQ0_eq]
        have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ))
        linarith
      have hden_le : 4 * (Q0 : ℝ) * (Q : ℝ) ≤ 8 * N / (m : ℝ) ^ (1 / 4 : ℝ) := by
        calc 4 * (Q0 : ℝ) * (Q : ℝ)
            ≤ 4 * (2 * (Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ))) * Real.sqrt N := by gcongr
          _ = 8 * (Real.sqrt N * Real.sqrt N) / (m : ℝ) ^ (1 / 4 : ℝ) := by ring
          _ = 8 * N / (m : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.mul_self_sqrt hN0_pos.le]
      have hση_lb : ϑ * (m : ℝ) ^ (1 / 4 : ℝ) / (512 * R) ≤ σ * η1 := by
        dsimp only [σ, η1]
        have h1 : 1 / (8 * N / (m : ℝ) ^ (1 / 4 : ℝ)) ≤ 1 / (4 * (Q0 : ℝ) * (Q : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hden_le
        calc ϑ * (m : ℝ) ^ (1 / 4 : ℝ) / (512 * R)
            = (ϑ * N / (64 * R)) * (1 / (8 * N / (m : ℝ) ^ (1 / 4 : ℝ))) := by
              field_simp [hN0_pos.ne', hR_pos.ne']; ring
          _ ≤ (ϑ * N / (64 * R)) * (1 / (4 * (Q0 : ℝ) * (Q : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      have hnum_gt : 10000 * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) ≤
          ϑ * (m : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hm14_gt.le hϑ_pos.le
        have h2 : ϑ * (10000 * (1 / ϑ) * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ)) =
            10000 * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) := by
          field_simp [hϑ_pos.ne']
        linarith
      have hR_le_5L : 512 * R ≤ 2560 * Real.sqrt (Real.log (2 / ϑ)) := by linarith
      have hsqrt_le : Real.sqrt (Real.log (3 * N)) ≤ (Real.log (3 * N)) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
      have hLϑ_sq : Real.sqrt (Real.log (2 / ϑ)) ≤ 2 * Real.log (2 / ϑ) := by
        have : Real.log (2 / ϑ) ≤ (2 * Real.log (2 / ϑ)) ^ 2 := by nlinarith only [hLϑ]
        exact Real.sqrt_le_iff.mpr ⟨by linarith, this⟩
      have hstep : Real.sqrt (Real.log (3 * N)) ≤ ϑ * (m : ℝ) ^ (1 / 4 : ℝ) / (512 * R) := by
        rw [le_div_iff₀ (by positivity)]
        calc Real.sqrt (Real.log (3 * N)) * (512 * R)
            ≤ (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (2560 * Real.sqrt (Real.log (2 / ϑ))) := by gcongr
          _ ≤ (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (2560 * (2 * Real.log (2 / ϑ))) := by gcongr
          _ = 5120 * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) := by ring
          _ ≤ 10000 * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) := by
              have : 0 ≤ Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) := by positivity
              linarith
          _ ≤ ϑ * (m : ℝ) ^ (1 / 4 : ℝ) := hnum_gt
      exact hstep.trans hση_lb
    · -- Branch 1: `Q0 = ⌊N^(1/4)⌋ ≤ N^(1/4)`
      have hQ0_eq : Q0 = Nat.floor (N ^ (1 / 4 : ℝ)) := max_eq_left hbr
      have hQ0_le : (Q0 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
        rw [hQ0_eq]; exact Nat.floor_le (by positivity)
      have hden_le : 4 * (Q0 : ℝ) * (Q : ℝ) ≤ 4 * N ^ (3 / 4 : ℝ) := by
        calc 4 * (Q0 : ℝ) * (Q : ℝ)
            ≤ 4 * N ^ (1 / 4 : ℝ) * N ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow]; gcongr
          _ = 4 * (N ^ (1 / 4 : ℝ) * N ^ (1 / 2 : ℝ)) := by ring
          _ = 4 * N ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hN0_pos]; norm_num
      have hR_le_2L : R ≤ 2 * Real.log (3 * N) := by
        have h64_le : 64 / ϑ ≤ 3 * N := by
          have h1 : 64 / ϑ ≤ 64 * N ^ (1 / 10 : ℝ) := by
            rw [div_le_iff₀ hϑ_pos]
            have := mul_le_mul_of_nonneg_left hϑ0 (by positivity : 0 ≤ 64 * N ^ (1 / 10 : ℝ))
            have hmul : 64 * N ^ (1 / 10 : ℝ) * N ^ (-1 / 10 : ℝ) = 64 := by
              rw [mul_assoc, ← Real.rpow_add hN0_pos]; norm_num
            linarith
          have h2 : 64 * N ^ (1 / 10 : ℝ) ≤ 3 * N := by
            have hN910 : (64 : ℝ) ≤ N ^ (9 / 10 : ℝ) := by
              have h10 : (64 : ℝ) ^ (10 : ℝ) ≤ N ^ (9 : ℝ) := by
                have h64 : (64 : ℝ) ^ (10 : ℝ) = (64 : ℝ) ^ (10 : ℕ) := Real.rpow_natCast 64 10
                have hN9 : N ^ (9 : ℝ) = N ^ (9 : ℕ) := Real.rpow_natCast N 9
                rw [h64, hN9]
                have hN1030 : (10 ^ 30 : ℝ) ≤ N := le_trans (le_max_left _ _) hN_ge
                have : (64 : ℝ) ^ (10 : ℕ) ≤ (10 ^ 30 : ℝ) := by norm_num
                have : (10 ^ 30 : ℝ) ≤ N ^ (9 : ℕ) := by
                  calc (10 ^ 30 : ℝ) ≤ N := hN1030
                    _ = N ^ (1 : ℕ) := (pow_one N).symm
                    _ ≤ N ^ (9 : ℕ) := pow_le_pow_right₀ (by linarith) (by omega)
                linarith
              calc (64 : ℝ) = ((64 : ℝ) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) := by
                    rw [← Real.rpow_mul (by norm_num)]; norm_num
                _ ≤ (N ^ (9 : ℝ)) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) h10 (by norm_num)
                _ = N ^ (9 / 10 : ℝ) := by rw [← Real.rpow_mul hN0_pos.le]; norm_num
            calc 64 * N ^ (1 / 10 : ℝ) ≤ N ^ (9 / 10 : ℝ) * N ^ (1 / 10 : ℝ) :=
                  mul_le_mul_of_nonneg_right hN910 (by positivity)
              _ = N := by rw [← Real.rpow_add hN0_pos]; norm_num
              _ ≤ 3 * N := by linarith
          exact h1.trans h2
        have hlog_le : Real.log (64 / ϑ) ≤ Real.log (3 * N) :=
          Real.log_le_log (by positivity) h64_le
        calc R = Real.sqrt (2 * Real.log (64 / ϑ)) := rfl
          _ ≤ Real.sqrt (4 * (Real.log (3 * N)) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith only [hlog_le, hL_ge1])
          _ = 2 * Real.log (3 * N) := by
              rw [show 4 * (Real.log (3 * N)) ^ 2 = (2 * Real.log (3 * N)) ^ 2 by ring,
                Real.sqrt_sq (by linarith)]
      -- Now `σ * η1 ≥ N^(3/20) / (512 * log(3N)) ≥ √(log(3N))`
      have hL_rpow : Real.log (3 * N) ≤ 40 * (3 * N) ^ (1 / 40 : ℝ) := by
        have := log_le_rpow_div (x := 3 * N) (ε := 1 / 40) (by positivity) (by norm_num)
        linarith
      have h3_rpow : (3 : ℝ) ^ (1 / 40 : ℝ) ≤ 2 := by
        have : (3 : ℝ) ≤ (2 : ℝ) ^ (40 : ℝ) := by
          rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        calc (3 : ℝ) ^ (1 / 40 : ℝ) ≤ ((2 : ℝ) ^ (40 : ℝ)) ^ (1 / 40 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) this (by norm_num)
          _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      have hL_le_N : Real.log (3 * N) ≤ 80 * N ^ (1 / 40 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hN0_pos.le] at hL_rpow
        have hnn := Real.rpow_nonneg hN0_pos.le (1 / 40 : ℝ)
        nlinarith only [hL_rpow, h3_rpow, hnn]
      have hL2_le : 512 * (Real.log (3 * N)) ^ 2 ≤ N ^ (3 / 20 : ℝ) := by
        have h1 : (Real.log (3 * N)) ^ 2 ≤ (80 * N ^ (1 / 40 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hL_le_N 2
        have h2 : (80 * N ^ (1 / 40 : ℝ)) ^ 2 = 6400 * N ^ (1 / 20 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (N ^ (1 / 40 : ℝ)) 2, ← Real.rpow_mul hN0_pos.le]
          norm_num
        have hN110 : (512 * 6400 : ℝ) ≤ N ^ (1 / 10 : ℝ) := by
          have h10 : (512 * 6400 : ℝ) ^ (10 : ℝ) ≤ N := by
            rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have : (512 * 6400 : ℝ) ^ (10 : ℕ) ≤ (10 ^ 70 : ℝ) := by norm_num
            -- Wait: 512*6400 = 3.2768e6, (3.28e6)^10 ≈ 1.4e65, while N0 ≥ K_err^64 ≥ (10^6)^64 = 10^384!
            have hK64 : (10 ^ 6 : ℝ) ^ (64 : ℕ) ≤ N :=
              (pow_le_pow_left₀ (by positivity) hK_pos 64).trans ((le_max_right _ _).trans hN_ge)
            have h70 : (10 ^ 70 : ℝ) ≤ (10 ^ 6 : ℝ) ^ (64 : ℕ) := by norm_num
            linarith
          calc (512 * 6400 : ℝ) = ((512 * 6400 : ℝ) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) := by
                rw [← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ N ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) h10 (by norm_num)
        calc 512 * (Real.log (3 * N)) ^ 2 ≤ 512 * (6400 * N ^ (1 / 20 : ℝ)) := by linarith
          _ = (512 * 6400) * N ^ (1 / 20 : ℝ) := by ring
          _ ≤ N ^ (1 / 10 : ℝ) * N ^ (1 / 20 : ℝ) :=
              mul_le_mul_of_nonneg_right hN110 (by positivity)
          _ = N ^ (3 / 20 : ℝ) := by rw [← Real.rpow_add hN0_pos]; norm_num
      have hsqrt_le : Real.sqrt (Real.log (3 * N)) ≤ Real.log (3 * N) := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith only [hL_ge1]⟩
      calc Real.sqrt (Real.log (3 * N))
          ≤ Real.log (3 * N) := hsqrt_le
        _ ≤ N ^ (3 / 20 : ℝ) / (512 * Real.log (3 * N)) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith only [hL2_le]
        _ ≤ (N ^ (-1 / 10 : ℝ) * N / (64 * (2 * Real.log (3 * N)))) * (1 / (4 * N ^ (3 / 4 : ℝ))) := by
            have hpow : N ^ (-1 / 10 : ℝ) * N / N ^ (3 / 4 : ℝ) = N ^ (3 / 20 : ℝ) := by
              calc N ^ (-1 / 10 : ℝ) * N / N ^ (3 / 4 : ℝ)
                  = N ^ (-1 / 10 : ℝ) * N ^ (1 : ℝ) / N ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
                _ = N ^ (-1 / 10 + 1 - 3 / 4 : ℝ) := by rw [← Real.rpow_add hN0_pos, ← Real.rpow_sub hN0_pos]
                _ = N ^ (3 / 20 : ℝ) := by norm_num
            have heq : (N ^ (-1 / 10 : ℝ) * N / (64 * (2 * Real.log (3 * N)))) * (1 / (4 * N ^ (3 / 4 : ℝ))) =
                (N ^ (-1 / 10 : ℝ) * N / N ^ (3 / 4 : ℝ)) / (512 * Real.log (3 * N)) := by
              field_simp [hN0_pos.ne', (show Real.log (3 * N) ≠ 0 by linarith)]
              ring
            rw [heq, hpow]
        _ ≤ σ * η1 := by
            dsimp only [σ, η1]
            have h1 : N ^ (-1 / 10 : ℝ) * N / (64 * (2 * Real.log (3 * N))) ≤ ϑ * N / (64 * R) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hϑ0 hN0_pos.le)
                (by positivity) (by linarith)
            have h2 : 1 / (4 * N ^ (3 / 4 : ℝ)) ≤ 1 / (4 * (Q0 : ℝ) * (Q : ℝ)) :=
              one_div_le_one_div_of_le (by positivity) hden_le
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hση_ge1 : 1 ≤ σ * η1 :=
    (by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; exact hL_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (3 * N))).trans hση_ge_sqrtL
  -- Gaussian tail bound: `exp(-π² * (σ * η1)²) ≤ (3 * N)^(-9)`
  have hgauss_tail : Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) ≤ (3 * N) ^ (-9 : ℝ) := by
    have hsq : Real.log (3 * N) ≤ (σ * η1) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hση_ge_sqrtL 2
      rwa [Real.sq_sqrt (by linarith)] at this
    have hpi9 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
    have hexp_le : -(Real.pi ^ 2 * (σ * η1) ^ 2) ≤ -9 * Real.log (3 * N) := by
      nlinarith only [hpi9, hsq, hL_ge1]
    calc Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2))
        ≤ Real.exp (-9 * Real.log (3 * N)) := Real.exp_le_exp.mpr hexp_le
      _ = (3 * N) ^ (-9 : ℝ) := by
          rw [Real.rpow_def_of_pos (by positivity)]; ring_nf
  -- Per-element total lower-order error bound: ≤ (1 / 16) * exp(-2) * ϑ * N
  have hper_err_bound : ∀ n ∈ B',
      2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 +
      400 * N * Real.log (3 * N) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
      C_main * (N * (n : ℝ) ^ (1 / 64 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
        (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2 +
        N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) ≤
      (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N := by
    intro n hn
    have hn_lo := (hmem_props n hn).1
    have hn_hi := (hmem_props n hn).2.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hexp2_ge : (1 / 8 : ℝ) ≤ Real.exp (-2) := by
      rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 2)]
      have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h1]; nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hK_le_N164 : K_err ≤ N ^ (1 / 64 : ℝ) := by
      have h1 : K_err ^ (64 : ℝ) ≤ N := by
        rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (le_max_right _ _).trans hN_ge
      calc K_err = (K_err ^ (64 : ℝ)) ^ (1 / 64 : ℝ) := by
            rw [← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ N ^ (1 / 64 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hL_le_N164 : Real.log (3 * N) ≤ 64 * (3 * N) ^ (1 / 64 : ℝ) := by
      have := log_le_rpow_div (x := 3 * N) (ε := 1 / 64) (by positivity) (by norm_num)
      linarith
    have h3_164 : (3 : ℝ) ^ (1 / 64 : ℝ) ≤ 2 := by
      have : (3 : ℝ) ≤ (2 : ℝ) ^ (64 : ℝ) := by
        rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      calc (3 : ℝ) ^ (1 / 64 : ℝ) ≤ ((2 : ℝ) ^ (64 : ℝ)) ^ (1 / 64 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) this (by norm_num)
        _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have h2_164 : (2 : ℝ) ^ (1 / 64 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow (by norm_num) (by norm_num : (2 : ℝ) ≤ 3) (by norm_num)).trans h3_164
    have hL_N164 : Real.log (3 * N) ≤ 128 * N ^ (1 / 64 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hN0_pos.le] at hL_le_N164
      have hnn := Real.rpow_nonneg hN0_pos.le (1 / 64 : ℝ)
      nlinarith only [hL_le_N164, h3_164, hnn]
    have hn_164 : (n : ℝ) ^ (1 / 64 : ℝ) ≤ 2 * N ^ (1 / 64 : ℝ) := by
      calc (n : ℝ) ^ (1 / 64 : ℝ) ≤ (2 * N) ^ (1 / 64 : ℝ) :=
            Real.rpow_le_rpow hn_pos.le hn_hi (by norm_num)
        _ = (2 : ℝ) ^ (1 / 64 : ℝ) * N ^ (1 / 64 : ℝ) := Real.mul_rpow (by norm_num) hN0_pos.le
        _ ≤ 2 * N ^ (1 / 64 : ℝ) := mul_le_mul_of_nonneg_right h2_164 (by positivity)
    have hϑN_ge : N ^ (9 / 10 : ℝ) ≤ ϑ * N := by
      calc N ^ (9 / 10 : ℝ) = N ^ (-1 / 10 : ℝ) * N ^ (1 : ℝ) := by
            rw [← Real.rpow_add hN0_pos]; norm_num
        _ = N ^ (-1 / 10 : ℝ) * N := by rw [Real.rpow_one]
        _ ≤ ϑ * N := mul_le_mul_of_nonneg_right hϑ0 hN0_pos.le
    -- Term 1: prime-power error ≤ (1/512) * N^(9/10)
    have hT1 : 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
        (1 / 512 : ℝ) * N ^ (9 / 10 : ℝ) := by
      have hsq : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (2 * N) := by
        have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le]
          rw [sq]; exact_mod_cast Nat.sqrt_le n
        have h2 : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt hn_hi
        have h3 : (1 : ℝ) ≤ Real.sqrt (2 * N) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
        push_cast; linarith
      have hlog2 : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * Real.log (3 * N) := by
        have h1 : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by exact_mod_cast hn_pos.ne' : n ≠ 0)
        have h2 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
          calc (Nat.log 2 n : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (Nat.log 2 n)) := (Real.log_pow 2 _).symm
            _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) h1
        have h3 : Real.log (n : ℝ) ≤ Real.log (3 * N) := Real.log_le_log hn_pos (by linarith)
        have h4 : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (3 * N) := by
          have hnn : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
          nlinarith only [h2, h3, hnn, Real.log_two_gt_d9]
        push_cast; linarith
      have hlogn : Real.log (n : ℝ) ≤ Real.log (3 * N) := Real.log_le_log hn_pos (by linarith)
      have hsq2N : Real.sqrt (2 * N) ≤ 2 * N ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow N]
        have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        have hnn := Real.rpow_nonneg hN0_pos.le (1 / 2 : ℝ)
        nlinarith only [hsq2, hnn]
      have hL3 : (Real.log (3 * N)) ^ 3 ≤ 128 ^ 3 * N ^ (3 / 64 : ℝ) := by
        calc (Real.log (3 * N)) ^ 3 ≤ (128 * N ^ (1 / 64 : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (by linarith) hL_N164 3
          _ = 128 ^ 3 * (N ^ (1 / 64 : ℝ)) ^ (3 : ℕ) := by ring
          _ = 128 ^ 3 * N ^ (3 / 64 : ℝ) := by
              rw [← Real.rpow_natCast (N ^ (1 / 64 : ℝ)) 3, ← Real.rpow_mul hN0_pos.le]; norm_num
      have hpow_le : (24 * 128 ^ 3 * 512 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
        have h1 : (24 * 128 ^ 3 * 512 : ℝ) ≤ K_err ^ (2 : ℕ) := by
          calc (24 * 128 ^ 3 * 512 : ℝ) ≤ (10 ^ 6 : ℝ) ^ (2 : ℕ) := by norm_num
            _ ≤ K_err ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hK_pos 2
        have h2 : K_err ^ (2 : ℕ) ≤ N ^ (2 / 64 : ℝ) := by
          calc K_err ^ (2 : ℕ) ≤ (N ^ (1 / 64 : ℝ)) ^ (2 : ℕ) :=
                pow_le_pow_left₀ (by linarith) hK_le_N164 2
            _ = N ^ (2 / 64 : ℝ) := by
                rw [← Real.rpow_natCast (N ^ (1 / 64 : ℝ)) 2, ← Real.rpow_mul hN0_pos.le]; norm_num
        exact h1.trans (h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
      have hcomb : 24 * 128 ^ 3 * N ^ (1 / 2 : ℝ) * N ^ (3 / 64 : ℝ) ≤ (1 / 512 : ℝ) * N ^ (9 / 10 : ℝ) := by
        have h1 : 512 * (24 * 128 ^ 3 * N ^ (1 / 2 : ℝ) * N ^ (3 / 64 : ℝ)) ≤
            N ^ (1 / 4 : ℝ) * N ^ (1 / 2 : ℝ) * N ^ (3 / 64 : ℝ) := by
          have : 512 * (24 * 128 ^ 3 * N ^ (1 / 2 : ℝ) * N ^ (3 / 64 : ℝ)) =
              (24 * 128 ^ 3 * 512) * (N ^ (1 / 2 : ℝ) * N ^ (3 / 64 : ℝ)) := by ring
          rw [this, mul_assoc (N ^ (1 / 4 : ℝ))]
          exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
        have h2 : N ^ (1 / 4 : ℝ) * N ^ (1 / 2 : ℝ) * N ^ (3 / 64 : ℝ) ≤ N ^ (9 / 10 : ℝ) := by
          rw [← Real.rpow_add hN0_pos, ← Real.rpow_add hN0_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith
      calc 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2
          ≤ 2 * (2 * (2 * N ^ (1 / 2 : ℝ))) * (3 * Real.log (3 * N)) * (Real.log (3 * N)) ^ 2 := by
            have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
            gcongr; linarith
        _ = 24 * N ^ (1 / 2 : ℝ) * (Real.log (3 * N)) ^ 3 := by ring
        _ ≤ 24 * N ^ (1 / 2 : ℝ) * (128 ^ 3 * N ^ (3 / 64 : ℝ)) := by gcongr
        _ = 24 * 128 ^ 3 * N ^ (1 / 2 : ℝ) * N ^ (3 / 64 : ℝ) := by ring
        _ ≤ (1 / 512 : ℝ) * N ^ (9 / 10 : ℝ) := hcomb
    -- Term 2: Gaussian tail terms (both y-tail and C_main Error A) ≤ (1/512) * N^(9/10)
    have hT2 : (400 * N * Real.log (3 * N) + C_main * N * (n : ℝ) ^ (1 / 64 : ℝ)) *
          Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) ≤ (1 / 512 : ℝ) * N ^ (9 / 10 : ℝ) := by
      have hcoeff : 400 * N * Real.log (3 * N) + C_main * N * (n : ℝ) ^ (1 / 64 : ℝ) ≤
          K_err * N * N ^ (1 / 64 : ℝ) := by
        have hK1 : 400 * 128 + 2 * C_main ≤ K_err := by
          have : 10 ^ 6 * (C_main + 1) ≤ K_err := le_max_right _ _
          linarith
        calc 400 * N * Real.log (3 * N) + C_main * N * (n : ℝ) ^ (1 / 64 : ℝ)
            ≤ 400 * N * (128 * N ^ (1 / 64 : ℝ)) + C_main * N * (2 * N ^ (1 / 64 : ℝ)) := by gcongr
          _ = (400 * 128 + 2 * C_main) * (N * N ^ (1 / 64 : ℝ)) := by ring
          _ ≤ K_err * (N * N ^ (1 / 64 : ℝ)) := mul_le_mul_of_nonneg_right hK1 (by positivity)
          _ = K_err * N * N ^ (1 / 64 : ℝ) := by ring
      have h3N9 : (3 * N) ^ (-9 : ℝ) ≤ N ^ (-9 : ℝ) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hN0_pos.le]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hN0_pos.le (by linarith) (by norm_num))
      calc (400 * N * Real.log (3 * N) + C_main * N * (n : ℝ) ^ (1 / 64 : ℝ)) *
            Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2))
          ≤ (K_err * N * N ^ (1 / 64 : ℝ)) * N ^ (-9 : ℝ) :=
            mul_le_mul hcoeff (hgauss_tail.trans h3N9) (Real.exp_nonneg _) (by positivity)
        _ ≤ (N ^ (1 / 64 : ℝ) * N * N ^ (1 / 64 : ℝ)) * N ^ (-9 : ℝ) := by gcongr
        _ = N ^ (1 / 64 : ℝ) * N ^ (1 : ℝ) * N ^ (1 / 64 : ℝ) * N ^ (-9 : ℝ) := by rw [Real.rpow_one]
        _ = N ^ (1 / 64 + 1 + 1 / 64 + (-9) : ℝ) := by
            rw [← Real.rpow_add hN0_pos, ← Real.rpow_add hN0_pos, ← Real.rpow_add hN0_pos]
        _ ≤ N ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ ≤ (1 / 512 : ℝ) * N ^ (9 / 10 : ℝ) := by
            have h1 : N ^ (-1 : ℝ) ≤ 1 / 512 := by
              rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
            have h2 : (1 : ℝ) ≤ N ^ (9 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
            nlinarith only [h1, h2]
    -- Term 3: C_main Error B ≤ (1/512) * N^(9/10)
    have hT3 : C_main * ((N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) *
          (Real.log (3 * N)) ^ 2) ≤ (1 / 512 : ℝ) * N ^ (9 / 10 : ℝ) := by
      have hNQ : N / (Q : ℝ) ≤ 4 * N ^ (1 / 2 : ℝ) := by
        rw [div_le_iff₀ hQ_pos]
        have h1 : N ^ (1 / 2 : ℝ) / 4 ≤ Real.sqrt (N / 3) / 2 := by
          rw [← Real.sqrt_eq_rpow]
          have hsq : (Real.sqrt N / 4) ^ 2 ≤ (Real.sqrt (N / 3) / 2) ^ 2 := by
            rw [div_pow, div_pow, Real.sq_sqrt hN0_pos.le, Real.sq_sqrt (by positivity)]; linarith
          exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
        have h2 : N ^ (1 / 2 : ℝ) / 4 ≤ (Q : ℝ) := h1.trans hQ_ge
        calc N = N ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hN0_pos]; norm_num
          _ = 4 * N ^ (1 / 2 : ℝ) * (N ^ (1 / 2 : ℝ) / 4) := by ring
          _ ≤ 4 * N ^ (1 / 2 : ℝ) * (Q : ℝ) := by gcongr
      have hQ0_14 : (Q0 : ℝ) ^ (1 / 4 : ℝ) ≤ N ^ (1 / 8 : ℝ) := by
        have h1 : (Q0 : ℝ) ≤ N ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact (by exact_mod_cast hQ0_le_Q : (Q0 : ℝ) ≤ (Q : ℝ)).trans
            (hQ_le.trans (Real.sqrt_le_sqrt (by linarith)))
        calc (Q0 : ℝ) ^ (1 / 4 : ℝ) ≤ (N ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow hQ0_pos.le h1 (by norm_num)
          _ = N ^ (1 / 8 : ℝ) := by rw [← Real.rpow_mul hN0_pos.le]; norm_num
      have hL2 : (Real.log (3 * N)) ^ 2 ≤ 128 ^ 2 * N ^ (2 / 64 : ℝ) := by
        calc (Real.log (3 * N)) ^ 2 ≤ (128 * N ^ (1 / 64 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by linarith) hL_N164 2
          _ = 128 ^ 2 * (N ^ (1 / 64 : ℝ)) ^ (2 : ℕ) := by ring
          _ = 128 ^ 2 * N ^ (2 / 64 : ℝ) := by
              rw [← Real.rpow_natCast (N ^ (1 / 64 : ℝ)) 2, ← Real.rpow_mul hN0_pos.le]; norm_num
      have hC_le : 512 * (8 * 128 ^ 2 * C_main) ≤ N ^ (1 / 8 : ℝ) := by
        have h1 : 512 * (8 * 128 ^ 2 * C_main) ≤ K_err ^ (2 : ℕ) := by
          have hKm : 10 ^ 6 * (C_main + 1) ≤ K_err := le_max_right _ _
          have h1e6 : (10 ^ 6 : ℝ) ≤ K_err := hK_pos
          nlinarith only [hKm, h1e6, hC_main]
        have h2 : K_err ^ (2 : ℕ) ≤ N ^ (2 / 64 : ℝ) := by
          calc K_err ^ (2 : ℕ) ≤ (N ^ (1 / 64 : ℝ)) ^ (2 : ℕ) :=
                pow_le_pow_left₀ (by linarith) hK_le_N164 2
            _ = N ^ (2 / 64 : ℝ) := by
                rw [← Real.rpow_natCast (N ^ (1 / 64 : ℝ)) 2, ← Real.rpow_mul hN0_pos.le]; norm_num
        exact h1.trans (h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
      have hprod_le : C_main * ((N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) *
            (Real.log (3 * N)) ^ 2) ≤
          (8 * 128 ^ 2 * C_main) * N ^ (1 / 2 + 1 / 8 + 1 / 64 + 2 / 64 : ℝ) := by
        calc C_main * ((N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2)
            ≤ C_main * ((4 * N ^ (1 / 2 : ℝ)) * N ^ (1 / 8 : ℝ) * (2 * N ^ (1 / 64 : ℝ)) *
                (128 ^ 2 * N ^ (2 / 64 : ℝ))) := by gcongr
          _ = (8 * 128 ^ 2 * C_main) * (N ^ (1 / 2 : ℝ) * N ^ (1 / 8 : ℝ) *
                N ^ (1 / 64 : ℝ) * N ^ (2 / 64 : ℝ)) := by ring
          _ = (8 * 128 ^ 2 * C_main) * N ^ (1 / 2 + 1 / 8 + 1 / 64 + 2 / 64 : ℝ) := by
              rw [← Real.rpow_add hN0_pos, ← Real.rpow_add hN0_pos, ← Real.rpow_add hN0_pos]
      have hfin : 512 * ((8 * 128 ^ 2 * C_main) * N ^ (1 / 2 + 1 / 8 + 1 / 64 + 2 / 64 : ℝ)) ≤
          N ^ (9 / 10 : ℝ) := by
        calc 512 * ((8 * 128 ^ 2 * C_main) * N ^ (1 / 2 + 1 / 8 + 1 / 64 + 2 / 64 : ℝ))
            = (512 * (8 * 128 ^ 2 * C_main)) * N ^ (1 / 2 + 1 / 8 + 1 / 64 + 2 / 64 : ℝ) := by ring
          _ ≤ N ^ (1 / 8 : ℝ) * N ^ (1 / 2 + 1 / 8 + 1 / 64 + 2 / 64 : ℝ) := by gcongr
          _ = N ^ (1 / 8 + (1 / 2 + 1 / 8 + 1 / 64 + 2 / 64) : ℝ) := (Real.rpow_add hN0_pos _ _).symm
          _ ≤ N ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    -- Term 4: C_main Error C ≤ (1/512) * N^(9/10)
    have hT4 : C_main * (N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) ≤
        (1 / 512 : ℝ) * N ^ (9 / 10 : ℝ) := by
      have hQ0_34 : N ^ (3 / 16 : ℝ) / 2 ≤ (Q0 : ℝ) ^ (3 / 4 : ℝ) := by
        have h234 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        calc N ^ (3 / 16 : ℝ) / 2
            ≤ N ^ (3 / 16 : ℝ) / (2 : ℝ) ^ (3 / 4 : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h234
          _ = (N ^ (1 / 4 : ℝ) / 2) ^ (3 / 4 : ℝ) := by
              rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hN0_pos.le]; norm_num
          _ ≤ (Q0 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hQ0_ge_N14_half (by norm_num)
      have hC_le : 512 * (4 * C_main) ≤ N ^ (1 / 32 : ℝ) := by
        have h1 : 512 * (4 * C_main) ≤ K_err := by
          have := le_max_right (10 ^ 6 : ℝ) (10 ^ 6 * (C_main + 1)); linarith
        exact h1.trans (hK_le_N164.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
      have h1 : C_main * (N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) ≤
          (4 * C_main) * N ^ (1 + 1 / 64 - 3 / 16 : ℝ) := by
        have hdiv : N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) ≤
            N * (2 * N ^ (1 / 64 : ℝ)) / (N ^ (3 / 16 : ℝ) / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn_164 hN0_pos.le)
            (by positivity) hQ0_34
        calc C_main * (N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ))
            ≤ C_main * (N * (2 * N ^ (1 / 64 : ℝ)) / (N ^ (3 / 16 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hdiv hC_main.le
          _ = (4 * C_main) * (N * N ^ (1 / 64 : ℝ) / N ^ (3 / 16 : ℝ)) := by ring
          _ = (4 * C_main) * (N ^ (1 : ℝ) * N ^ (1 / 64 : ℝ) / N ^ (3 / 16 : ℝ)) := by rw [Real.rpow_one]
          _ = (4 * C_main) * N ^ (1 + 1 / 64 - 3 / 16 : ℝ) := by
              rw [← Real.rpow_add hN0_pos, ← Real.rpow_sub hN0_pos]
      have h2 : 512 * ((4 * C_main) * N ^ (1 + 1 / 64 - 3 / 16 : ℝ)) ≤ N ^ (9 / 10 : ℝ) := by
        calc 512 * ((4 * C_main) * N ^ (1 + 1 / 64 - 3 / 16 : ℝ))
            = (512 * (4 * C_main)) * N ^ (1 + 1 / 64 - 3 / 16 : ℝ) := by ring
          _ ≤ N ^ (1 / 32 : ℝ) * N ^ (1 + 1 / 64 - 3 / 16 : ℝ) := by gcongr
          _ = N ^ (1 / 32 + (1 + 1 / 64 - 3 / 16) : ℝ) := (Real.rpow_add hN0_pos _ _).symm
          _ ≤ N ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    -- Combine T1..T4: total ≤ (4/512) * N^(9/10) = (1/128) * N^(9/10) ≤ (1/16) * exp(-2) * ϑ * N
    have hsum4 : 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 +
        400 * N * Real.log (3 * N) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
        C_main * (N * (n : ℝ) ^ (1 / 64 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
          (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2 +
          N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) ≤ (4 / 512 : ℝ) * N ^ (9 / 10 : ℝ) := by
      linarith [hT1, hT2, hT3, hT4]
    have h128 : (4 / 512 : ℝ) * N ^ (9 / 10 : ℝ) ≤ (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N := by
      calc (4 / 512 : ℝ) * N ^ (9 / 10 : ℝ)
          = (1 / 16 : ℝ) * (1 / 8 : ℝ) * N ^ (9 / 10 : ℝ) := by ring
        _ ≤ (1 / 16 : ℝ) * Real.exp (-2) * (ϑ * N) :=
            mul_le_mul (by linarith) hϑN_ge (by positivity) (by positivity)
        _ = (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N := by ring
    exact hsum4.trans h128
  -- Choose `(a_n, b_n, sgn_n)` for each `n ∈ B'` via `interval_reduction_to_smoothBox`
  have hex_box : ∀ n : ℕ, n ∈ B' →
      ∃ (an bn sgn : ℝ), (sgn = 1 ∨ sgn = -1) ∧
        -(R * σ) ≤ an ∧ an ≤ bn ∧ bn ≤ (n : ℝ) + R * σ ∧ bn - an ≤ 3 * N ∧
        (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n <
          sgn * ((∑ t ∈ Finset.range (n + 1),
            smoothBox σ an bn (t : ℝ) * (primeWeight t * primeWeight (n - t))) -
            (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ an bn v) * singularSeriesS n) := by
    intro n hn
    have hp := hmem_props n hn
    exact interval_reduction_to_smoothBox hN3000 hϑ0 hϑ1 hp.1 hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2
  classical
  let aF : ℕ → ℝ := fun n => if h : n ∈ B' then (hex_box n h).choose else 0
  let bF : ℕ → ℝ := fun n => if h : n ∈ B' then (hex_box n h).choose_spec.choose else 0
  let sF : ℕ → ℝ := fun n => if h : n ∈ B' then (hex_box n h).choose_spec.choose_spec.choose else 0
  have hF_spec : ∀ n ∈ B', (sF n = 1 ∨ sF n = -1) ∧
      aF n ≤ bF n ∧ bF n - aF n ≤ 3 * N ∧
      (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n <
        sF n * ((∑ t ∈ Finset.range (n + 1),
          smoothBox σ (aF n) (bF n) (t : ℝ) * (primeWeight t * primeWeight (n - t))) -
          (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ (aF n) (bF n) v) * singularSeriesS n) := by
    intro n hn
    have hsp := (hex_box n hn).choose_spec.choose_spec.choose_spec
    simp only [aF, bF, sF, hn, ↓reduceDIte]
    exact ⟨hsp.1, hsp.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
  -- For each `n ∈ B'`, lower bound the real part of the circle-difference integral
  let S_fn := positiveFrequencySeries (mangoldtWeight N)
  let J1_fn := arcModelLow N Q0 Q
  let diff_n : ℕ → ℂ := fun n =>
    ((sF n : ℝ) : ℂ) * ∫ y in -η1..η1, smoothBoxHat σ (aF n) (bF n) y *
      (∫ x : AddCircle (1 : ℝ),
        (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x -
          J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) *
          fourier (-(n : ℤ)) x ∂haarAddCircle)
  have hdiff_lb : ∀ n ∈ B', (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N ≤ (diff_n n).re := by
    intro n hn
    have hp := hmem_props n hn
    have hsp := hF_spec n hn
    have hn_ge2 : 2 ≤ n := by
      have : (2 : ℝ) ≤ (n : ℝ) := by linarith [hp.1]
      exact_mod_cast this
    have hn_Q06 : n ≤ Q0 ^ 6 := by
      have : (n : ℝ) ≤ ((Q0 ^ 6 : ℕ) : ℝ) := by
        rw [Nat.cast_pow]; exact hp.2.1.trans h2N_le_Q06
      exact_mod_cast this
    have hexp_ge : Real.exp (-2) ≤ Real.exp (-(n : ℝ) / N) :=
      Real.exp_le_exp.mpr (by rw [neg_div, neg_le_neg_iff, div_le_iff₀ hN0_pos]; linarith [hp.2.1])
    have hS_ge1 : 1 ≤ singularSeriesS n := singularSeriesS_ge_one n
    have hbase : (1 / 8 : ℝ) * Real.exp (-2) * ϑ * N ≤
        sF n * (Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
            smoothBox σ (aF n) (bF n) (t : ℝ) * (primeWeight t * primeWeight (n - t))) -
          Real.exp (-(n : ℝ) / N) * (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ (aF n) (bF n) v) *
            singularSeriesS n) := by
      have h1 : (1 / 8 : ℝ) * ϑ * N ≤ (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n := by
        have hA : N ≤ (n : ℝ) * singularSeriesS n := by nlinarith only [hp.1, hS_ge1, hN0_pos]
        have hB : 0 ≤ (1 / 8 : ℝ) * ϑ := by positivity
        nlinarith only [hA, hB]
      have h2 := mul_le_mul hexp_ge (h1.trans hsp.2.2.2.le) (by positivity) (Real.exp_nonneg _)
      have heq : Real.exp (-(n : ℝ) / N) * (sF n * ((∑ t ∈ Finset.range (n + 1),
            smoothBox σ (aF n) (bF n) (t : ℝ) * (primeWeight t * primeWeight (n - t))) -
            (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ (aF n) (bF n) v) * singularSeriesS n)) =
          sF n * (Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
            smoothBox σ (aF n) (bF n) (t : ℝ) * (primeWeight t * primeWeight (n - t))) -
          Real.exp (-(n : ℝ) / N) * (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ (aF n) (bF n) v) *
            singularSeriesS n) := by ring
      linarith [h2, heq]
    -- Compare `(diff_n n).re` with `sF n * (Re(∫_ℝ S) - Re(main_val * S(n)))`
    have hpp := smoothBox_prime_sub_mangoldt_le hN3 hσ_pos hsp.2.1 hn_ge2
    have hyt := shifted_mangoldt_y_tail_le hN3 hσ_pos hsp.2.1 hη1_pos hση_ge1 n
    have hmt := hMain hN3000 hσ_pos hsp.2.1 hsp.2.2.1 hQ0_ge16 hQ0_le_Q h3Q2 hQ_ge
      hp.1 hp.2.1 hp.2.2.1 hn_Q06 hση_ge1
    -- Split `diff_n n` into `sF n * (∫_{-η1}^{η1} S_int - ∫_{-η1}^{η1} J1_int)`
    have hI_S_ii := intervalIntegrable_shifted_S (σ := σ) (a := aF n) (b := bF n) (η := η1) hN3 n
    have hI_J1_ii := intervalIntegrable_shifted_J1 (σ := σ) (a := aF n) (b := bF n) (n := n) hN3000 (by omega) hQ0_le_Q h3Q2
    have hdiff_split : diff_n n =
        ((sF n : ℝ) : ℂ) * ((∫ y in -η1..η1, smoothBoxHat σ (aF n) (bF n) y *
            (∫ x : AddCircle (1 : ℝ), S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x * fourier (-(n : ℤ)) x ∂haarAddCircle)) -
          (∫ y in -η1..η1, smoothBoxHat σ (aF n) (bF n) y *
            (∫ x : AddCircle (1 : ℝ), J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x * fourier (-(n : ℤ)) x ∂haarAddCircle))) := by
      dsimp only [diff_n]
      rw [← intervalIntegral.integral_sub hI_S_ii hI_J1_ii]
      congr 1
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [← mul_sub, ← integral_shifted_sub_fourier hN3 y]
    -- Compare `(diff_n n).re` with `hbase`
    let I_S_full : ℂ := ∫ y : ℝ, smoothBoxHat σ (aF n) (bF n) y *
      (∫ x : AddCircle (1 : ℝ), S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x * fourier (-(n : ℤ)) x ∂haarAddCircle)
    let I_S_cut : ℂ := ∫ y in -η1..η1, smoothBoxHat σ (aF n) (bF n) y *
      (∫ x : AddCircle (1 : ℝ), S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x * fourier (-(n : ℤ)) x ∂haarAddCircle)
    let I_J1_cut : ℂ := ∫ y in -η1..η1, smoothBoxHat σ (aF n) (bF n) y *
      (∫ x : AddCircle (1 : ℝ), J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x * fourier (-(n : ℤ)) x ∂haarAddCircle)
    let M_val : ℂ := Complex.exp (-(n : ℝ) / N) *
      ((∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ (aF n) (bF n) v : ℝ) : ℂ) * (singularSeriesS n : ℂ)
    have hM_re : M_val.re = Real.exp (-(n : ℝ) / N) *
        (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ (aF n) (bF n) v) * singularSeriesS n := by
      dsimp only [M_val]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hIS_eq : I_S_full = ∑ t ∈ Finset.range (n + 1),
        ((smoothBox σ (aF n) (bF n) (t : ℝ) : ℝ) : ℂ) * mangoldtWeight N t * mangoldtWeight N (n - t) :=
      (smoothBox_mangoldt_eq_integral_circle hN3 hσ_pos hsp.2.1 n).symm
    have hdiff_re : (diff_n n).re = sF n * (I_S_cut.re - I_J1_cut.re) := by
      rw [hdiff_split, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.sub_re]
    have habs_sF : |sF n| = 1 := by rcases hsp.1 with h1 | h1 <;> rw [h1] <;> norm_num
    have hgap1 : |I_S_full.re - I_S_cut.re| ≤
        400 * N * Real.log (3 * N) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) :=
      (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (I_S_full - I_S_cut) : |I_S_full.re - I_S_cut.re| ≤ ‖I_S_full - I_S_cut‖).trans hyt
    have hgap2 : |I_J1_cut.re - M_val.re| ≤
        C_main * (N * (n : ℝ) ^ (1 / 64 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
          (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2 +
          N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) :=
      (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (I_J1_cut - M_val) : |I_J1_cut.re - M_val.re| ≤ ‖I_J1_cut - M_val‖).trans hmt
    have hgap0 : |Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
          smoothBox σ (aF n) (bF n) (t : ℝ) * (primeWeight t * primeWeight (n - t))) - I_S_full.re| ≤
        2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      rw [hIS_eq]; exact hpp
    have htot_gap : |sF n * (Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
          smoothBox σ (aF n) (bF n) (t : ℝ) * (primeWeight t * primeWeight (n - t))) - M_val.re) -
        (diff_n n).re| ≤ (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N := by
      rw [hdiff_re, ← mul_sub, abs_mul, habs_sF, one_mul]
      have hdecomp : (Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
            smoothBox σ (aF n) (bF n) (t : ℝ) * (primeWeight t * primeWeight (n - t))) - M_val.re) -
          (I_S_cut.re - I_J1_cut.re) =
          (Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
            smoothBox σ (aF n) (bF n) (t : ℝ) * (primeWeight t * primeWeight (n - t))) - I_S_full.re) +
          (I_S_full.re - I_S_cut.re) + (I_J1_cut.re - M_val.re) := by ring
      rw [hdecomp]
      have htri1 := abs_add_le
        ((Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
          smoothBox σ (aF n) (bF n) (t : ℝ) * (primeWeight t * primeWeight (n - t))) - I_S_full.re) +
          (I_S_full.re - I_S_cut.re))
        (I_J1_cut.re - M_val.re)
      have htri2 := abs_add_le
        (Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
          smoothBox σ (aF n) (bF n) (t : ℝ) * (primeWeight t * primeWeight (n - t))) - I_S_full.re)
        (I_S_full.re - I_S_cut.re)
      linarith [hper_err_bound n hn, hgap0, hgap1, hgap2, htri1, htri2]
    rw [← hM_re] at hbase
    have hle_abs := le_abs_self (sF n * (Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
          smoothBox σ (aF n) (bF n) (t : ℝ) * (primeWeight t * primeWeight (n - t))) - M_val.re) -
        (diff_n n).re)
    linarith
  -- Sum `hdiff_lb` over `n ∈ B'`
  have hsum_lb : (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N * (B'.card : ℝ) ≤ ‖∑ n ∈ B', diff_n n‖ := by
    have h1 : (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N * (B'.card : ℝ) ≤ (∑ n ∈ B', diff_n n).re := by
      rw [Complex.re_sum]
      calc (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N * (B'.card : ℝ)
          = ∑ _n ∈ B', ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * N) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ n ∈ B', (diff_n n).re := Finset.sum_le_sum hdiff_lb
    exact h1.trans (Complex.re_le_norm _)
  -- Rewrite `∑ n ∈ B', diff_n n` as `∫ y in -η1..η1, F y`
  let P_poly : ℝ → AddCircle (1 : ℝ) → ℂ := fun y x =>
    ∑ n ∈ B', ((sF n : ℝ) : ℂ) * smoothBoxHat σ (aF n) (bF n) y * fourier (-(n : ℤ)) x
  let F_int : ℝ → ℂ := fun y =>
    ∫ x : AddCircle (1 : ℝ),
      (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x -
        J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) * P_poly y x ∂haarAddCircle
  have hsum_eq_int : ∑ n ∈ B', diff_n n = ∫ y in -η1..η1, F_int y := by
    have hterm_ii : ∀ n ∈ B', IntervalIntegrable (fun y : ℝ =>
        ((sF n : ℝ) : ℂ) * (smoothBoxHat σ (aF n) (bF n) y *
          ∫ x : AddCircle (1 : ℝ),
            (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x -
              J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) * fourier (-(n : ℤ)) x ∂haarAddCircle))
        volume (-η1) η1 :=
      fun n _ => intervalIntegrable_shifted_diff_term hN3000 (by omega) hQ0_le_Q h3Q2
    have hpull : ∑ n ∈ B', diff_n n = ∫ y in -η1..η1, ∑ n ∈ B',
        ((sF n : ℝ) : ℂ) * (smoothBoxHat σ (aF n) (bF n) y *
          ∫ x : AddCircle (1 : ℝ),
            (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x -
              J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) * fourier (-(n : ℤ)) x ∂haarAddCircle) := by
      rw [intervalIntegral.integral_finsetSum hterm_ii]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [diff_n]; rw [intervalIntegral.integral_const_mul]
    rw [hpull]
    refine intervalIntegral.integral_congr fun y _ => ?_
    dsimp only [F_int, P_poly]
    have hS_cont : Continuous S_fn := series_continuous (mangoldtWeight_summable (by linarith))
    have hS2 : MemLp S_fn 2 haarAddCircle := by
      obtain ⟨MS, hMS⟩ := isCompact_univ.exists_bound_of_continuousOn hS_cont.continuousOn
      exact MemLp.of_bound hS_cont.aestronglyMeasurable MS
        (Filter.Eventually.of_forall fun x => hMS x (Set.mem_univ x))
    have hS2_sh : MemLp (fun x => S_fn (x + (y : AddCircle (1 : ℝ)))) 2 haarAddCircle :=
      hS2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)
    have hJ1_2 : MemLp J1_fn 2 haarAddCircle := arcModelLow_memLp hN0_pos Q0 Q 2
    have hJ1_2_sh : MemLp (fun x => J1_fn (x + (y : AddCircle (1 : ℝ)))) 2 haarAddCircle :=
      hJ1_2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)
    have hdiff_int : Integrable (fun x : AddCircle (1 : ℝ) =>
        S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x - J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) haarAddCircle :=
      (hS2_sh.integrable_mul hS2).sub (hJ1_2_sh.integrable_mul hJ1_2)
    have hint_n : ∀ n ∈ B', Integrable (fun x : AddCircle (1 : ℝ) =>
        (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x - J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) *
          (((sF n : ℝ) : ℂ) * smoothBoxHat σ (aF n) (bF n) y * fourier (-(n : ℤ)) x)) haarAddCircle := by
      intro n _
      refine (hdiff_int.norm.const_mul ‖((sF n : ℝ) : ℂ) * smoothBoxHat σ (aF n) (bF n) y‖).mono'
        (hdiff_int.aestronglyMeasurable.mul
          ((continuous_const.mul (fourier (-(n : ℤ))).continuous).aestronglyMeasurable))
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, norm_mul, show ‖fourier (-(n : ℤ)) x‖ = 1 by simp [fourier_apply], mul_one, mul_comm]
    have hmul_sum : (fun x : AddCircle (1 : ℝ) =>
        (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x - J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) *
          ∑ n ∈ B', ((sF n : ℝ) : ℂ) * smoothBoxHat σ (aF n) (bF n) y * fourier (-(n : ℤ)) x) =
        fun x => ∑ n ∈ B', (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x -
          J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) *
          (((sF n : ℝ) : ℂ) * smoothBoxHat σ (aF n) (bF n) y * fourier (-(n : ℤ)) x) := by
      ext x; rw [Finset.mul_sum]
    rw [hmul_sum, integral_finsetSum _ hint_n]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  -- Pointwise bound on `‖F_int y‖` for `y ∈ [-η1, η1]`
  have hF_pt : ∀ y ∈ Set.Icc (-η1) η1,
      ‖F_int y‖ ≤ (2 * rhoWeight N σ y) *
        (C_tot * N * (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (B'.card : ℝ)) := by
    intro y hy
    have hy_abs : |y| ≤ 1 / (4 * (Q0 : ℝ) * (Q : ℝ)) := abs_le.mpr hy
    have hw_pos : 0 < 2 * rhoWeight N σ y := by
      unfold rhoWeight
      split_ifs with h1
      · positivity
      · push Not at h1
        have hy0 : 0 < |y| := lt_trans (by positivity) h1
        positivity
    let w_y : ℝ := 2 * rhoWeight N σ y
    let coeff_y : ℕ → ℂ := fun n =>
      ((sF n : ℝ) : ℂ) * smoothBoxHat σ (aF n) (bF n) y / (w_y : ℂ)
    have hcoeff_y : ∀ n ∈ B', ‖coeff_y n‖ ≤ 1 := by
      intro n hn
      have hsp := hF_spec n hn
      dsimp only [coeff_y]
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hw_pos]
      have hs1 : |sF n| = 1 := by rcases hsp.1 with h1 | h1 <;> rw [h1] <;> norm_num
      rw [hs1, one_mul, div_le_one hw_pos]
      exact norm_smoothBoxHat_le_two_rhoWeight hN0_pos hsp.2.1 hsp.2.2.1 y
    let G_y : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', coeff_y n * fourier (-(n : ℤ)) x
    have hPG : ∀ x, P_poly y x = (w_y : ℂ) * G_y x := fun x => by
      dsimp only [P_poly, G_y, coeff_y]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hw_ne : (w_y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
      field_simp [hw_ne]
    let J2_fn := arcModelHigh N Q0 Q
    let J_fn := arcModel N (Q : ℝ) Q (majorProfile N)
    let E_fn := circleDiscrepancy N
    have hsplit_x : ∀ x : AddCircle (1 : ℝ),
        (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x -
          J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) * P_poly y x =
        (w_y : ℂ) * (J2_fn (x + (y : AddCircle (1 : ℝ))) * J2_fn x * G_y x +
          (E_fn (x + (y : AddCircle (1 : ℝ))) * J_fn x + J_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x +
            E_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x) * G_y x) := fun x => by
      rw [hPG x, shifted_circle_product_split hN3 (by omega) hQ0_le_Q hy_abs x]; ring
    have hG_cont : Continuous G_y := by dsimp only [G_y]; fun_prop
    have hG2 : MemLp G_y 2 haarAddCircle := by
      obtain ⟨MG, hMG⟩ := isCompact_univ.exists_bound_of_continuousOn hG_cont.continuousOn
      exact MemLp.of_bound hG_cont.aestronglyMeasurable MG
        (Filter.Eventually.of_forall fun x => hMG x (Set.mem_univ x))
    have hG_bd : ∀ x, ‖G_y x‖ ≤ (B'.card : ℝ) := fun x => by
      calc ‖∑ n ∈ B', coeff_y n * fourier (-(n : ℤ)) x‖
          ≤ ∑ n ∈ B', ‖coeff_y n * fourier (-(n : ℤ)) x‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ B', (1 : ℝ) := Finset.sum_le_sum fun n hn => by
            rw [norm_mul, show ‖fourier (-(n : ℤ)) x‖ = 1 by simp [fourier_apply], mul_one]
            exact hcoeff_y n hn
        _ = (B'.card : ℝ) := by simp
    have hJ2_int : Integrable (fun x : AddCircle (1 : ℝ) =>
        J2_fn (x + (y : AddCircle (1 : ℝ))) * J2_fn x * G_y x) haarAddCircle := by
      have hJ2_2 := arcModelHigh_memLp hN0_pos Q0 Q 2
      have hJ2_2_sh := hJ2_2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle (y : AddCircle (1 : ℝ)))
      have hp := hJ2_2_sh.integrable_mul hJ2_2
      refine (hp.norm.mul_const (B'.card : ℝ)).mono'
        (hp.aestronglyMeasurable.mul hG_cont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [Pi.mul_apply]
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hG_bd x) (norm_nonneg _)
    have hcross_int : Integrable (fun x : AddCircle (1 : ℝ) =>
        (E_fn (x + (y : AddCircle (1 : ℝ))) * J_fn x + J_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x +
          E_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x) * G_y x) haarAddCircle := by
      have hS_cont : Continuous S_fn := series_continuous (mangoldtWeight_summable (by linarith))
      have hS2 : MemLp S_fn 2 haarAddCircle := by
        obtain ⟨MS, hMS⟩ := isCompact_univ.exists_bound_of_continuousOn hS_cont.continuousOn
        exact MemLp.of_bound hS_cont.aestronglyMeasurable MS
          (Filter.Eventually.of_forall fun x => hMS x (Set.mem_univ x))
      have hJ2 := arcModel_memLp N (Q : ℝ) Q (majorProfile N) (majorProfile_continuous hN0_pos) 2
      have hE2 := hS2.sub hJ2
      have hJ2_sh := hJ2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle (y : AddCircle (1 : ℝ)))
      have hE2_sh := hE2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle (y : AddCircle (1 : ℝ)))
      have hp : Integrable (fun x : AddCircle (1 : ℝ) =>
          E_fn (x + (y : AddCircle (1 : ℝ))) * J_fn x + J_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x +
            E_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x) haarAddCircle :=
        ((hE2_sh.integrable_mul hJ2).add (hJ2_sh.integrable_mul hE2)).add (hE2_sh.integrable_mul hE2)
      refine (hp.norm.mul_const (B'.card : ℝ)).mono'
        (hp.aestronglyMeasurable.mul hG_cont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hG_bd x) (norm_nonneg _)
    have hF_eq : F_int y = (w_y : ℂ) *
        ((∫ x, J2_fn (x + (y : AddCircle (1 : ℝ))) * J2_fn x * G_y x ∂haarAddCircle) +
          (∫ x, (E_fn (x + (y : AddCircle (1 : ℝ))) * J_fn x + J_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x +
            E_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x) * G_y x ∂haarAddCircle)) := by
      dsimp only [F_int]
      simp_rw [hsplit_x]
      rw [integral_const_mul, integral_add hJ2_int hcross_int]
    -- Bound J2 term
    have hJ2_bd : ‖∫ x, J2_fn (x + (y : AddCircle (1 : ℝ))) * J2_fn x * G_y x ∂haarAddCircle‖ ≤
        Real.sqrt 32 * N * (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (B'.card : ℝ) := by
      have h1 := norm_integral_arcModelHigh_shifted_mul_le (N := N) (Q0 := Q0) (Q := Q) hN0_pos y hG2
      have hL4 := arcModelHigh_L4_le hN3 (by omega) hQ0_le_Q h3Q2 hQ_le_N
      have hGL2 := trig_poly_L2_le B' coeff_y hcoeff_y
      have hsq4 : Real.sqrt (32 * N ^ 3 * (Real.log (3 * N)) ^ 3 / (Q0 : ℝ) ^ 2) =
          Real.sqrt 32 * N ^ (3 / 2 : ℝ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) / (Q0 : ℝ) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq hQ0_pos.le]
        have hN32 : Real.sqrt (N ^ 3) = N ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast N 3, ← Real.rpow_mul hN0_pos.le]; norm_num
        have hL32 : Real.sqrt ((Real.log (3 * N)) ^ 3) = (Real.log (3 * N)) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by linarith)]; norm_num
        rw [hN32, hL32]
      have hNQ0 : N ^ (3 / 2 : ℝ) / (Q0 : ℝ) ≤ N * (m : ℝ) ^ (1 / 4 : ℝ) := by
        rw [div_le_iff₀ hQ0_pos]
        calc N ^ (3 / 2 : ℝ) = N ^ (1 : ℝ) * N ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hN0_pos]; norm_num
          _ = N * Real.sqrt N := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
          _ = N * (m : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)) := by
              field_simp [(by positivity : (m : ℝ) ^ (1 / 4 : ℝ) ≠ 0)]
          _ ≤ N * (m : ℝ) ^ (1 / 4 : ℝ) * (Q0 : ℝ) := by gcongr
      calc ‖∫ x, J2_fn (x + (y : AddCircle (1 : ℝ))) * J2_fn x * G_y x ∂haarAddCircle‖
          ≤ Real.sqrt (32 * N ^ 3 * (Real.log (3 * N)) ^ 3 / (Q0 : ℝ) ^ 2) * Real.sqrt (B'.card : ℝ) :=
            h1.trans (mul_le_mul (Real.sqrt_le_sqrt hL4) (Real.sqrt_le_sqrt hGL2)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = Real.sqrt 32 * (N ^ (3 / 2 : ℝ) / (Q0 : ℝ)) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) *
            Real.sqrt (B'.card : ℝ) := by rw [hsq4]; ring
        _ ≤ Real.sqrt 32 * (N * (m : ℝ) ^ (1 / 4 : ℝ)) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) *
            Real.sqrt (B'.card : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hNQ0 (Real.sqrt_nonneg _))
              (Real.rpow_nonneg (by linarith) _)) (Real.sqrt_nonneg _)
        _ = Real.sqrt 32 * N * (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) *
            Real.sqrt (B'.card : ℝ) := by ring
    -- Bound cross terms via `shifted_discrepancy_cross_bound`
    have hcross_bd : ‖∫ x, (E_fn (x + (y : AddCircle (1 : ℝ))) * J_fn x +
          J_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x +
          E_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x) * G_y x ∂haarAddCircle‖ ≤
        C_cross * N * (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (B'.card : ℝ) := by
      have h1 := shifted_discrepancy_cross_bound y hN3 hk_step_pos hm'_ge2 hh_def hh_eq
        hk_le_h hh_le_N hC7 hCJ (hJ_en N hN3) hge_n0 hle_n1 hdvd_step hcoeff_y
        (fun β => hgrid N k_step h β hN3 hk_step_pos hk_le_h hh_le_N)
      have hm'_rpow : (m' : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm'_le_m) (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm'_rpow
        (by positivity)) (Real.sqrt_nonneg _))
    rw [hF_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw_pos]
    refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
    have htri := norm_add_le
      (∫ x, J2_fn (x + (y : AddCircle (1 : ℝ))) * J2_fn x * G_y x ∂haarAddCircle)
      (∫ x, (E_fn (x + (y : AddCircle (1 : ℝ))) * J_fn x + J_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x +
        E_fn (x + (y : AddCircle (1 : ℝ))) * E_fn x) * G_y x ∂haarAddCircle)
    calc _ ≤ _ := htri
      _ ≤ Real.sqrt 32 * N * (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (B'.card : ℝ) +
          C_cross * N * (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (B'.card : ℝ) :=
          by exact add_le_add hJ2_bd hcross_bd
      _ = C_tot * N * (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (B'.card : ℝ) := by
          dsimp only [C_tot]; ring
  -- Integrate `hF_pt` over `y ∈ [-η1, η1]`
  have hF_norm_ii : IntervalIntegrable (fun y => ‖F_int y‖) volume (-η1) η1 := by
    -- `F_int` is a.e. equal on `[-η1, η1]` to the finite sum of `term_ii` integrands, hence IntervalIntegrable
    have hF_ii : IntervalIntegrable F_int volume (-η1) η1 := by
      have hterm_ii : ∀ n ∈ B', IntervalIntegrable (fun y : ℝ =>
          ((sF n : ℝ) : ℂ) * (smoothBoxHat σ (aF n) (bF n) y *
            ∫ x : AddCircle (1 : ℝ),
              (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x -
                J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) * fourier (-(n : ℤ)) x ∂haarAddCircle))
          volume (-η1) η1 :=
        fun n _ => intervalIntegrable_shifted_diff_term hN3000 (by omega) hQ0_le_Q h3Q2
      refine (IntervalIntegrable.sum B' hterm_ii).congr fun y _ => ?_
      rw [Finset.sum_apply]
      dsimp only [F_int, P_poly]
      have hS_cont : Continuous S_fn := series_continuous (mangoldtWeight_summable (by linarith))
      have hS2 : MemLp S_fn 2 haarAddCircle := by
        obtain ⟨MS, hMS⟩ := isCompact_univ.exists_bound_of_continuousOn hS_cont.continuousOn
        exact MemLp.of_bound hS_cont.aestronglyMeasurable MS
          (Filter.Eventually.of_forall fun x => hMS x (Set.mem_univ x))
      have hS2_sh : MemLp (fun x => S_fn (x + (y : AddCircle (1 : ℝ)))) 2 haarAddCircle :=
        hS2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)
      have hJ1_2 : MemLp J1_fn 2 haarAddCircle := arcModelLow_memLp hN0_pos Q0 Q 2
      have hJ1_2_sh : MemLp (fun x => J1_fn (x + (y : AddCircle (1 : ℝ)))) 2 haarAddCircle :=
        hJ1_2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)
      have hdiff_int : Integrable (fun x : AddCircle (1 : ℝ) =>
          S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x - J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) haarAddCircle :=
        (hS2_sh.integrable_mul hS2).sub (hJ1_2_sh.integrable_mul hJ1_2)
      have hint_n : ∀ n ∈ B', Integrable (fun x : AddCircle (1 : ℝ) =>
          (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x - J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) *
            (((sF n : ℝ) : ℂ) * smoothBoxHat σ (aF n) (bF n) y * fourier (-(n : ℤ)) x)) haarAddCircle := by
        intro n _
        refine (hdiff_int.norm.const_mul ‖((sF n : ℝ) : ℂ) * smoothBoxHat σ (aF n) (bF n) y‖).mono'
          (hdiff_int.aestronglyMeasurable.mul
            ((continuous_const.mul (fourier (-(n : ℤ))).continuous).aestronglyMeasurable))
          (Filter.Eventually.of_forall fun x => ?_)
        rw [norm_mul, norm_mul, show ‖fourier (-(n : ℤ)) x‖ = 1 by simp [fourier_apply], mul_one, mul_comm]
      have hmul_sum : (fun x : AddCircle (1 : ℝ) =>
          (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x - J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) *
            ∑ n ∈ B', ((sF n : ℝ) : ℂ) * smoothBoxHat σ (aF n) (bF n) y * fourier (-(n : ℤ)) x) =
          fun x => ∑ n ∈ B', (S_fn (x + (y : AddCircle (1 : ℝ))) * S_fn x -
            J1_fn (x + (y : AddCircle (1 : ℝ))) * J1_fn x) *
            (((sF n : ℝ) : ℂ) * smoothBoxHat σ (aF n) (bF n) y * fourier (-(n : ℤ)) x) := by
        ext x; rw [Finset.mul_sum]
      rw [hmul_sum, integral_finsetSum _ hint_n]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    exact hF_ii.norm
  have hσ_le_N : σ ≤ N := by
    dsimp only [σ]
    have hR_ge1 : (1 : ℝ) ≤ R := by
      have h2 : (2 : ℝ) ≤ 64 / ϑ := by rw [le_div_iff₀ hϑ_pos]; linarith
      have hlg : (1 / 2 : ℝ) ≤ Real.log (64 / ϑ) := by
        linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hR_ge1, hϑ1, hN0_pos]
  have hrho_int : ∫ y in -η1..η1, rhoWeight N σ y ≤ 32 * Real.log (2 / ϑ) := by
    have h1 := integral_rhoWeight_le hN3 hσ_pos hσ_le_N hη1_pos
    have hNdivσ : N / σ = 64 * R / ϑ := by
      dsimp only [σ]; field_simp [hN0_pos.ne', hϑ_pos.ne', hR_pos.ne']
    rw [hNdivσ] at h1
    exact h1.trans (rhoWeight_log_bound hϑ_pos hϑ1)
  set A_fac := C_tot * N * (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (B'.card : ℝ)
  have hA_nn : 0 ≤ A_fac := by dsimp only [A_fac, C_tot, C_cross]; positivity
  have hsum_ub : ‖∑ n ∈ B', diff_n n‖ ≤ 64 * Real.log (2 / ϑ) * A_fac := by
    rw [hsum_eq_int]
    calc ‖∫ y in -η1..η1, F_int y‖
        ≤ ∫ y in -η1..η1, ‖F_int y‖ := intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ y in -η1..η1, (2 * rhoWeight N σ y) * A_fac := by
          refine intervalIntegral.integral_mono_on (by linarith) hF_norm_ii
            (((rhoWeight_intervalIntegrable (σ := σ) (η := η1) hN0_pos).const_mul 2).mul_const A_fac)
            hF_pt
      _ = (2 * ∫ y in -η1..η1, rhoWeight N σ y) * A_fac := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      _ ≤ (2 * (32 * Real.log (2 / ϑ))) * A_fac :=
          mul_le_mul_of_nonneg_right (by linarith) hA_nn
      _ = 64 * Real.log (2 / ϑ) * A_fac := by ring
  -- Cancel `N * √(B'.card)` and square
  have hmain_ineq : (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N * (B'.card : ℝ) ≤
      64 * Real.log (2 / ϑ) * (C_tot * N * (Real.log (3 * N)) ^ (3 / 2 : ℝ) *
        (m : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (B'.card : ℝ)) :=
    hsum_lb.trans hsum_ub
  have hB_pos : (0 : ℝ) < Real.sqrt (B'.card : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < B'.card))
  have hsqrtB_le : Real.sqrt (B'.card : ℝ) ≤
      (16 * Real.exp 2 * 64 * C_tot) * (1 / ϑ) * Real.log (2 / ϑ) *
        (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (1 / 16 : ℝ) * Real.exp (-2) * ϑ * Real.sqrt (B'.card : ℝ) ≤
        64 * C_tot * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hfac : (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N * (B'.card : ℝ) =
          (N * Real.sqrt (B'.card : ℝ)) * ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * Real.sqrt (B'.card : ℝ)) := by
        have hsq := Real.mul_self_sqrt (Nat.cast_nonneg B'.card)
        calc (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N * (B'.card : ℝ)
            = (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N * (Real.sqrt (B'.card : ℝ) * Real.sqrt (B'.card : ℝ)) := by
              rw [hsq]
          _ = (N * Real.sqrt (B'.card : ℝ)) * ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * Real.sqrt (B'.card : ℝ)) := by ring
      have hfac2 : 64 * Real.log (2 / ϑ) * (C_tot * N * (Real.log (3 * N)) ^ (3 / 2 : ℝ) *
            (m : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (B'.card : ℝ)) =
          (N * Real.sqrt (B'.card : ℝ)) * (64 * C_tot * Real.log (2 / ϑ) *
            (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) := by ring
      rw [hfac, hfac2] at hmain_ineq
      exact le_of_mul_le_mul_left hmain_ineq (mul_pos hN0_pos hB_pos)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 * Real.exp 2 / ϑ)
    have hlhs : (16 * Real.exp 2 / ϑ) * ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * Real.sqrt (B'.card : ℝ)) =
        Real.sqrt (B'.card : ℝ) := by
      have he : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
      have hϑc : (1 / ϑ) * ϑ = 1 := one_div_mul_cancel hϑ_pos.ne'
      calc (16 * Real.exp 2 / ϑ) * ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * Real.sqrt (B'.card : ℝ))
          = (Real.exp 2 * Real.exp (-2)) * ((1 / ϑ) * ϑ) * Real.sqrt (B'.card : ℝ) := by ring
        _ = Real.sqrt (B'.card : ℝ) := by rw [he, hϑc, one_mul, one_mul]
    have hrhs : (16 * Real.exp 2 / ϑ) * (64 * C_tot * Real.log (2 / ϑ) *
          (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) =
        (16 * Real.exp 2 * 64 * C_tot) * (1 / ϑ) * Real.log (2 / ϑ) *
          (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) := by ring
    linarith
  have hB_sq : (B'.card : ℝ) ≤
      (16 * Real.exp 2 * 64 * C_tot) ^ 2 * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 *
        Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtB_le 2
    rw [Real.sq_sqrt (Nat.cast_nonneg B'.card)] at hsq
    have hL3 : ((Real.log (3 * N)) ^ (3 / 2 : ℝ)) ^ 2 = (Real.log (3 * N)) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; norm_num
    have hm12 : ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    calc (B'.card : ℝ)
        ≤ ((16 * Real.exp 2 * 64 * C_tot) * (1 / ϑ) * Real.log (2 / ϑ) *
            (Real.log (3 * N)) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := hsq
      _ = (16 * Real.exp 2 * 64 * C_tot) ^ 2 * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 *
          ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * ((Real.log (3 * N)) ^ (3 / 2 : ℝ)) ^ 2 := by ring
      _ = (16 * Real.exp 2 * 64 * C_tot) ^ 2 * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 *
          Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by rw [hm12, hL3]
  have hC_ge : (16 * Real.exp 2 * 64 * C_tot) ^ 2 ≤ C_core := by
    have := le_max_right (10 ^ 9 : ℝ) ((16 * Real.exp 2 * 64 * C_tot) ^ 2 + 1); linarith
  have hfac_nn : 0 ≤ (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
    positivity
  calc (B'.card : ℝ)
      ≤ (16 * Real.exp 2 * 64 * C_tot) ^ 2 * ((1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 *
          Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3) := by linarith
    _ ≤ C_core * ((1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3) :=
        mul_le_mul_of_nonneg_right hC_ge hfac_nn
    _ = C_core * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by ring

/-! ### Part 4: Main theorem under GRH -/

/-- Karalis & Cleveland (2026), Corollary 3I'':
Under GRH, the number of even `n ∈ P ∩ [N, 2N]` on any finite arithmetic progression `P` of length `m`
for which some subinterval `I ⊆ [0, n]` has `|R(n; I) - |I| S(n)| > ϑ n S(n)` is
`≪ ϑ⁻² (log(2/ϑ))² √m (log 3N)³`, uniformly for `N ≥ 3` and `N^(-1/10) ≤ ϑ ≤ 1`. -/
theorem kc_deviation_first_prime_short_under_grh
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N ϑ : ℝ), 3 ≤ N → N ^ (-1 / 10 : ℝ) ≤ ϑ → ϑ ≤ 1 →
      ∀ (a d : ℤ) (m : ℕ), d ≠ 0 →
        (((Finset.range m).filter (fun k : ℕ =>
          let n := a + d * (k : ℤ)
          N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
          ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (n : ℝ) ∧
            |(∑ t ∈ Finset.range (n.toNat + 1),
                if ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
                    (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
                then primeWeight t * primeWeight (n.toNat - t) else 0) -
              (hi - lo) * singularSeriesS n.toNat| >
              ϑ * (n : ℝ) * singularSeriesS n.toNat)).card : ℝ) ≤
          C * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
  obtain ⟨C7, hC7, hgrid⟩ := translated_grid_l2 hGRH
  obtain ⟨CJ, hCJ, hJ_en⟩ := arcModel_energy_sharp
  obtain ⟨C_main, hC_main, hMain⟩ := majorArcLow_shifted_main_term_error
  obtain ⟨C_thr, hC_thr, hThr⟩ := kc_deviation_progression_threshold_under_grh hGRH
  obtain ⟨N0, C_core, hN0, hC_core, hCore⟩ :=
    core_progression_bound_pos C7 CJ C_main hC7 hCJ hC_main hgrid hJ_en hMain
  let C : ℝ := max (16 * (2 * N0 + 2)) (C_core + 4 * C_thr)
  refine ⟨C, by positivity, ?_⟩
  intro N ϑ hN hϑ0 hϑ1 a d m hd
  have hN0_pos : 0 < N := by linarith
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0_pos _) hϑ0
  have hL_ge1 : 1 ≤ Real.log (3 * N) := by
    have : Real.exp 1 ≤ 3 * N := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (3 * N) := Real.log_le_log (Real.exp_pos 1) this
  have hLϑ : (1 / 2 : ℝ) ≤ Real.log (2 / ϑ) := half_le_log_two_div hϑ_pos hϑ1
  have hϑ_inv : 1 ≤ 1 / ϑ ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
  have hfactor_ge : (1 / 4 : ℝ) ≤ (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 := by nlinarith
  -- Case 1: m = 0
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  -- Case 2: N < N0
  by_cases hN_small : N < N0
  · let S_flt := (Finset.range m).filter (fun k : ℕ =>
      let n := a + d * (k : ℤ)
      N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
      ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (n : ℝ) ∧
        |(∑ t ∈ Finset.range (n.toNat + 1),
            if ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
                (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
            then primeWeight t * primeWeight (n.toNat - t) else 0) -
          (hi - lo) * singularSeriesS n.toNat| >
          ϑ * (n : ℝ) * singularSeriesS n.toNat)
    change (S_flt.card : ℝ) ≤ _
    have hcard_le : (S_flt.card : ℝ) ≤ 2 * N0 + 2 := by
      have hinj : Set.InjOn (fun k : ℕ => (a + d * (k : ℤ)).toNat) (S_flt : Set ℕ) := by
        intro k1 hk1 k2 hk2 heq
        have h1 := (Finset.mem_filter.mp hk1).2.1
        have h2 := (Finset.mem_filter.mp hk2).2.1
        have hnn1 : 0 ≤ a + d * (k1 : ℤ) := by
          have : (0 : ℝ) ≤ ((a + d * (k1 : ℤ) : ℤ) : ℝ) := by linarith
          exact_mod_cast this
        have hnn2 : 0 ≤ a + d * (k2 : ℤ) := by
          have : (0 : ℝ) ≤ ((a + d * (k2 : ℤ) : ℤ) : ℝ) := by linarith
          exact_mod_cast this
        have hz : a + d * (k1 : ℤ) = a + d * (k2 : ℤ) := by
          have hof := congr_arg (fun x : ℕ => (x : ℤ)) heq
          dsimp only at hof
          rwa [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2] at hof
        exact_mod_cast mul_left_cancel₀ hd (add_left_cancel hz)
      have hsub : S_flt.image (fun k : ℕ => (a + d * (k : ℤ)).toNat) ⊆ Finset.range (Nat.floor (2 * N0) + 1) := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        have h1 := (Finset.mem_filter.mp hk).2.1
        have h2 := (Finset.mem_filter.mp hk).2.2.1
        rw [Finset.mem_range]
        have hnn : 0 ≤ a + d * (k : ℤ) := by
          have : (0 : ℝ) ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) := by linarith
          exact_mod_cast this
        have hle : ((a + d * (k : ℤ)).toNat : ℝ) ≤ 2 * N0 := by
          have hcast : ((a + d * (k : ℤ)).toNat : ℝ) = ((a + d * (k : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hnn
          linarith
        exact Nat.lt_succ_of_le (Nat.le_floor hle)
      have hle_nat : S_flt.card ≤ Nat.floor (2 * N0) + 1 := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsub).trans (by simp)
      calc (S_flt.card : ℝ) ≤ ((Nat.floor (2 * N0) + 1 : ℕ) : ℝ) := by exact_mod_cast hle_nat
        _ ≤ 2 * N0 + 1 := by push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 2 * N0)]
        _ ≤ 2 * N0 + 2 := by linarith
    have hm1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; norm_num; exact_mod_cast hm_pos
    have hL3 : (1 : ℝ) ≤ (Real.log (3 * N)) ^ 3 := one_le_pow₀ hL_ge1
    have hC_ge : 16 * (2 * N0 + 2) ≤ C := le_max_left _ _
    have hprod_ge : (1 / 4 : ℝ) ≤ (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
      have hB : (1 : ℝ) ≤ Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by nlinarith
      nlinarith
    calc (S_flt.card : ℝ) ≤ 2 * N0 + 2 := hcard_le
      _ ≤ (16 * (2 * N0 + 2)) * (1 / 4 : ℝ) := by linarith
      _ ≤ C * ((1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3) :=
          mul_le_mul hC_ge hprod_ge (by norm_num) (by positivity)
      _ = C * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by ring
  push Not at hN_small
  -- Case 3: N ≥ N0. Split into `goldbachR n > 2 * n * S(n)` and `goldbachR n ≤ 2 * n * S(n)`
  let P_all : ℕ → Prop := fun k =>
    let n := a + d * (k : ℤ)
    N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
    ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (n : ℝ) ∧
      |intervalGoldbachR n.toNat lo hi lc rc - (hi - lo) * singularSeriesS n.toNat| >
        ϑ * (n : ℝ) * singularSeriesS n.toNat
  let P_badR : ℕ → Prop := fun k =>
    let n := a + d * (k : ℤ)
    N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
    |goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat| > 1 * (n : ℝ)
  let P_good : ℕ → Prop := fun k =>
    let n := a + d * (k : ℤ)
    N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
    goldbachR n.toNat ≤ 2 * (n.toNat : ℝ) * singularSeriesS n.toNat ∧
    ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (n : ℝ) ∧
      |intervalGoldbachR n.toNat lo hi lc rc - (hi - lo) * singularSeriesS n.toNat| >
        ϑ * (n : ℝ) * singularSeriesS n.toNat
  have hsub_union : ((Finset.range m).filter P_all).card ≤
      ((Finset.range m).filter P_badR).card + ((Finset.range m).filter P_good).card := by
    calc ((Finset.range m).filter P_all).card
        ≤ (((Finset.range m).filter P_badR) ∪ ((Finset.range m).filter P_good)).card := by
          refine Finset.card_le_card fun k hk => ?_
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          have hkf := Finset.mem_filter.mp hk
          have hnn : 0 ≤ a + d * (k : ℤ) := by
            have : (0 : ℝ) ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) := by linarith [hkf.2.1]
            exact_mod_cast this
          have hcastR : ((a + d * (k : ℤ)).toNat : ℝ) = ((a + d * (k : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hnn
          by_cases hR : goldbachR (a + d * (k : ℤ)).toNat ≤
              2 * ((a + d * (k : ℤ)).toNat : ℝ) * singularSeriesS (a + d * (k : ℤ)).toNat
          · exact Or.inr ⟨hkf.1, hkf.2.1, hkf.2.2.1, hkf.2.2.2.1, hR, hkf.2.2.2.2⟩
          · push Not at hR
            refine Or.inl ⟨hkf.1, hkf.2.1, hkf.2.2.1, hkf.2.2.2.1, ?_⟩
            rw [hcastR] at hR
            have hS1 : 1 ≤ singularSeriesS (a + d * (k : ℤ)).toNat := singularSeriesS_ge_one _
            have hgt : ((a + d * (k : ℤ) : ℤ) : ℝ) * singularSeriesS (a + d * (k : ℤ)).toNat <
                goldbachR (a + d * (k : ℤ)).toNat -
                  ((a + d * (k : ℤ) : ℤ) : ℝ) * singularSeriesS (a + d * (k : ℤ)).toNat := by linarith
            have hnS : 1 * ((a + d * (k : ℤ) : ℤ) : ℝ) ≤
                ((a + d * (k : ℤ) : ℤ) : ℝ) * singularSeriesS (a + d * (k : ℤ)).toNat := by
              nlinarith [hkf.2.1]
            exact lt_of_le_of_lt hnS (hgt.trans_le (le_abs_self _))
      _ ≤ ((Finset.range m).filter P_badR).card + ((Finset.range m).filter P_good).card :=
          Finset.card_union_le _ _
  -- Bound P_badR via `kc_deviation_progression_threshold_under_grh` with `ϑ = 1`
  have hbadR_le : (((Finset.range m).filter P_badR).card : ℝ) ≤
      (4 * C_thr) * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
    have h1 := hThr N 1 hN zero_lt_one le_rfl a d m hd
    simp only [one_pow, div_one, mul_one] at h1
    have h2 : (((Finset.range m).filter P_badR).card : ℝ) ≤ C_thr * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
      exact h1
    calc (((Finset.range m).filter P_badR).card : ℝ)
        ≤ C_thr * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := h2
      _ = (4 * C_thr) * (1 / 4 : ℝ) * (Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3) := by ring
      _ ≤ (4 * C_thr) * ((1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2) *
          (Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3) := by
          gcongr
      _ = (4 * C_thr) * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by ring
  -- Bound P_good via `hCore` (flipping sign of d if d < 0)
  have hgood_le : (((Finset.range m).filter P_good).card : ℝ) ≤
      C_core * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
    rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
    · -- Flip `k ↦ m - 1 - k` with `a' = a + d * (m - 1)`, `d' = -d > 0`
      let a' : ℤ := a + d * ((m - 1 : ℕ) : ℤ)
      let d' : ℤ := -d
      have hd'_pos : 0 < d' := neg_pos.mpr hd_neg
      have hcard_eq : ((Finset.range m).filter P_good).card =
          ((Finset.range m).filter (fun k : ℕ =>
            let n := a' + d' * (k : ℤ)
            N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
            goldbachR n.toNat ≤ 2 * (n.toNat : ℝ) * singularSeriesS n.toNat ∧
            ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (n : ℝ) ∧
              |intervalGoldbachR n.toNat lo hi lc rc - (hi - lo) * singularSeriesS n.toNat| >
                ϑ * (n : ℝ) * singularSeriesS n.toNat)).card := by
        refine Finset.card_bij (fun k _ => m - 1 - k) ?_ ?_ ?_
        · intro k hk
          have hkf := Finset.mem_filter.mp hk
          have hkm : k < m := Finset.mem_range.mp hkf.1
          rw [Finset.mem_filter, Finset.mem_range]
          have hneq : a' + d' * ((m - 1 - k : ℕ) : ℤ) = a + d * (k : ℤ) := by
            dsimp only [a', d']
            rw [Nat.cast_sub (by omega : k ≤ m - 1)]
            ring
          refine ⟨by omega, ?_⟩
          simpa only [hneq] using hkf.2
        · intro k1 hk1 k2 hk2 heq
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hk1).1
          have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hk2).1
          omega
        · intro k hk
          have hkf := Finset.mem_filter.mp hk
          have hkm : k < m := Finset.mem_range.mp hkf.1
          refine ⟨m - 1 - k, ?_, by omega⟩
          rw [Finset.mem_filter, Finset.mem_range]
          have hneq : a + d * ((m - 1 - k : ℕ) : ℤ) = a' + d' * (k : ℤ) := by
            dsimp only [a', d']
            rw [Nat.cast_sub (by omega : k ≤ m - 1)]
            ring
          refine ⟨by omega, ?_⟩
          simpa only [P_good, hneq] using hkf.2
      rw [hcard_eq]
      exact hCore N ϑ hN_small hϑ0 hϑ1 a' d' m hd'_pos
    · exact hCore N ϑ hN_small hϑ0 hϑ1 a d m hd_pos
  have hcast_union : (((Finset.range m).filter P_all).card : ℝ) ≤
      (((Finset.range m).filter P_badR).card : ℝ) + (((Finset.range m).filter P_good).card : ℝ) := by
    exact_mod_cast hsub_union
  have hC_ge : C_core + 4 * C_thr ≤ C := le_max_right _ _
  have hfac_nn : 0 ≤ (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
    positivity
  calc (((Finset.range m).filter P_all).card : ℝ)
      ≤ (((Finset.range m).filter P_badR).card : ℝ) + (((Finset.range m).filter P_good).card : ℝ) := hcast_union
    _ ≤ (C_core + 4 * C_thr) * ((1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3) := by
        linarith [hbadR_le, hgood_le]
    _ ≤ C * ((1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3) :=
        mul_le_mul_of_nonneg_right hC_ge hfac_nn
    _ = C * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by ring

end

end KcFirstPrimeShort
