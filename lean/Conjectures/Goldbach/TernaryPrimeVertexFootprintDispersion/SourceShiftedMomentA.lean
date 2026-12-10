import Mathlib
import Main
import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.SourceShiftedSobolev

namespace KcFirstPrimePlace

open scoped BigOperators Classical
open MeasureTheory Complex Real Filter Topology Set Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle KcDeviation AddCircle

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

lemma intervalIntegrable_shifted_S {N σ a b η : ℝ} (hN3 : 3 ≤ N) (n : ℕ) :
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

lemma intervalIntegrable_shifted_J1 {N σ a b : ℝ} {Q0 Q n : ℕ}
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

lemma integral_shifted_sub_fourier {N : ℝ} {Q0 Q n : ℕ} (hN3 : 3 ≤ N) (y : ℝ) :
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

lemma intervalIntegrable_shifted_diff_term {N σ a b c : ℝ} {Q0 Q n : ℕ}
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

/-- Dynamic `Q0` and Gaussian width `σ * η1` bounds. -/
lemma q0_params_ok {K_err N ϑ : ℝ} {m : ℕ}
    (hK_pos : 10 ^ 6 ≤ K_err)
    (hN_ge : max (10 ^ 30 : ℝ) (K_err ^ (64 : ℕ)) ≤ N)
    (hϑ0 : N ^ (-1 / 10 : ℝ) ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (hm_big : (10000 : ℝ) ^ 4 * (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6 < (m : ℝ)) :
    let Q := arcQ N
    let R := Real.sqrt (2 * Real.log (64 / ϑ))
    let σ := ϑ * N / (64 * R)
    let Q0 := max (Nat.floor (N ^ (1 / 4 : ℝ))) (Nat.ceil (Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)))
    let η1 := 1 / (4 * (Q0 : ℝ) * (Q : ℝ))
    0 < R ∧ 0 < σ ∧ σ ≤ N ∧ 16 ≤ Q0 ∧ Q0 ≤ Q ∧
    N ^ (1 / 4 : ℝ) / 2 ≤ (Q0 : ℝ) ∧ Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ) ≤ (Q0 : ℝ) ∧
    2 * N ≤ (Q0 : ℝ) ^ 6 ∧ Real.sqrt (Real.log (3 * N)) ≤ σ * η1 ∧ 1 ≤ σ * η1 := by
  dsimp only
  have hN1030 : (10 ^ 30 : ℝ) ≤ N := (le_max_left _ _).trans hN_ge
  have hN3 : 3 ≤ N := by linarith
  have hN0_pos : 0 < N := by linarith
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0_pos _) hϑ0
  have hL_ge1 : 1 ≤ Real.log (3 * N) := by
    apply (Real.le_log_iff_exp_le (by linarith)).mpr
    linarith [Real.exp_one_lt_d9]
  have hLϑ : (1 / 2 : ℝ) ≤ Real.log (2 / ϑ) := half_le_log_two_div hϑ_pos hϑ1
  let Q := arcQ N
  let R := Real.sqrt (2 * Real.log (64 / ϑ))
  let σ := ϑ * N / (64 * R)
  let Q0 := max (Nat.floor (N ^ (1 / 4 : ℝ))) (Nat.ceil (Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)))
  let η1 := 1 / (4 * (Q0 : ℝ) * (Q : ℝ))
  have hR_ge1 : (1 : ℝ) ≤ R := by
    have h2 : (2 : ℝ) ≤ 64 / ϑ := by rw [le_div_iff₀ hϑ_pos]; linarith
    have hlg : (1 / 2 : ℝ) ≤ Real.log (64 / ϑ) := by
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hR_pos : 0 < R := by linarith
  have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
  have hσ_le_N : σ ≤ N := by
    dsimp only [σ]; rw [div_le_iff₀ (by positivity)]; nlinarith only [hR_ge1, hϑ1, hN0_pos]
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (N / 3) := arcQ_le_sqrt hN3
  have hQ_ge : Real.sqrt (N / 3) / 2 ≤ (Q : ℝ) := sqrt_div_two_le_arcQ hN3
  have hN14_ge17 : (17 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    have h1 : (17 : ℝ) ^ (4 : ℝ) ≤ N := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; linarith
    calc (17 : ℝ) = ((17 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ N ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hQ0_ge16 : 16 ≤ Q0 := by
    have hfl : 17 ≤ Nat.floor (N ^ (1 / 4 : ℝ)) := Nat.le_floor hN14_ge17
    exact le_trans (by omega) (le_trans hfl (le_max_left _ _))
  have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast (by omega : 0 < Q0)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast arcQ_ge_one hN3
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
    have hA : (1 / 2 : ℝ) ≤ (1 / ϑ) * Real.log (2 / ϑ) := by nlinarith only [h1, hLϑ]
    nlinarith only [hA, h2, hm14_gt]
  have hQ0_le_Q : Q0 ≤ Q := by
    apply max_le
    · refine Nat.floor_mono ?_
      have hsq : (N ^ (1 / 4 : ℝ)) ^ 2 ≤ (Real.sqrt (N / 3)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hN0_pos.le]
        have : (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 := by norm_num
        rw [this, ← Real.sqrt_eq_rpow]
        rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith only [hN1030]⟩
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    · refine Nat.ceil_le.mpr ?_
      have h1 : Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt N / 100 :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hm14_gt_100.le
      have h2 : Real.sqrt N / 100 ≤ Real.sqrt (N / 3) / 2 := by
        have hsq : (Real.sqrt N / 100) ^ 2 ≤ (Real.sqrt (N / 3) / 2) ^ 2 := by
          rw [div_pow, div_pow, Real.sq_sqrt hN0_pos.le, Real.sq_sqrt (by positivity)]; linarith
        exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
      exact h1.trans (h2.trans hQ_ge)
  have h2N_le_Q06 : 2 * N ≤ (Q0 : ℝ) ^ 6 := by
    have hpow : (N ^ (1 / 4 : ℝ) / 2) ^ 6 ≤ (Q0 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (by positivity) hQ0_ge_N14_half 6
    have heq : (N ^ (1 / 4 : ℝ) / 2) ^ 6 = N * N ^ (1 / 2 : ℝ) / 64 := by
      rw [div_pow, ← Real.rpow_natCast (N ^ (1 / 4 : ℝ)) 6, ← Real.rpow_mul hN0_pos.le]
      rw [show (1 / 4 : ℝ) * (6 : ℕ) = 1 + 1 / 2 by norm_num, Real.rpow_add hN0_pos, Real.rpow_one]; norm_num
    have hN12 : (128 : ℝ) ≤ N ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hN0_pos.le]; linarith
    have : 2 * N ≤ N * N ^ (1 / 2 : ℝ) / 64 := by nlinarith only [hN12, hN0_pos]
    linarith
  have hση_ge_sqrtL : Real.sqrt (Real.log (3 * N)) ≤ σ * η1 := by
    have hQ_le_sqN : (Q : ℝ) ≤ Real.sqrt N := hQ_le.trans (Real.sqrt_le_sqrt (by linarith))
    have hR_le_5 : R ≤ 5 * Real.sqrt (Real.log (2 / ϑ)) := sqrt_log64_le hϑ_pos hϑ1
    rcases le_total (Nat.floor (N ^ (1 / 4 : ℝ))) (Nat.ceil (Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ))) with hbr | hbr
    · have hQ0_eq : Q0 = Nat.ceil (Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)) := max_eq_right hbr
      have hrat_ge1 : (1 : ℝ) ≤ Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ) := by
        have hfl : (17 : ℝ) ≤ (Nat.floor (N ^ (1 / 4 : ℝ)) : ℝ) := by exact_mod_cast Nat.le_floor hN14_ge17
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
      have hnum_gt : 10000 * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) ≤ ϑ * (m : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hm14_gt.le hϑ_pos.le
        have h2 : ϑ * (10000 * (1 / ϑ) * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ)) =
            10000 * Real.log (2 / ϑ) * (Real.log (3 * N)) ^ (3 / 2 : ℝ) := by field_simp [hϑ_pos.ne']
        linarith
      have hsqrt_le : Real.sqrt (Real.log (3 * N)) ≤ (Real.log (3 * N)) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
      have hLϑ_sq : Real.sqrt (Real.log (2 / ϑ)) ≤ 2 * Real.log (2 / ϑ) := by
        exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hLϑ]⟩
      have hR512 : 512 * R ≤ 2560 * Real.sqrt (Real.log (2 / ϑ)) := by linarith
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
    · have hQ0_le : (Q0 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
        dsimp only [Q0]; rw [max_eq_left hbr]; exact Nat.floor_le (by positivity)
      have hden_le : 4 * (Q0 : ℝ) * (Q : ℝ) ≤ 4 * N ^ (3 / 4 : ℝ) := by
        calc 4 * (Q0 : ℝ) * (Q : ℝ)
            ≤ 4 * N ^ (1 / 4 : ℝ) * N ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; gcongr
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
          have hN910 : (64 : ℝ) ≤ N ^ (9 / 10 : ℝ) := by
            have h10 : (64 : ℝ) ^ (10 : ℝ) ≤ N ^ (9 : ℝ) := by
              rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              have h64 : (64 : ℝ) ^ (10 : ℕ) ≤ (10 ^ 30 : ℝ) := by norm_num
              have hN9 : (10 ^ 30 : ℝ) ≤ N ^ (9 : ℕ) :=
                hN1030.trans (by simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ N) (by omega : 1 ≤ 9))
              linarith
            calc (64 : ℝ) = ((64 : ℝ) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) := by
                  rw [← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ (N ^ (9 : ℝ)) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) h10 (by norm_num)
              _ = N ^ (9 / 10 : ℝ) := by rw [← Real.rpow_mul hN0_pos.le]; norm_num
          have h2 : 64 * N ^ (1 / 10 : ℝ) ≤ 3 * N := by
            calc 64 * N ^ (1 / 10 : ℝ) ≤ N ^ (9 / 10 : ℝ) * N ^ (1 / 10 : ℝ) :=
                  mul_le_mul_of_nonneg_right hN910 (by positivity)
              _ = N := by rw [← Real.rpow_add hN0_pos]; norm_num
              _ ≤ 3 * N := by linarith
          exact h1.trans h2
        have hlog_le : Real.log (64 / ϑ) ≤ Real.log (3 * N) := Real.log_le_log (by positivity) h64_le
        calc R = Real.sqrt (2 * Real.log (64 / ϑ)) := rfl
          _ ≤ Real.sqrt (4 * (Real.log (3 * N)) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith only [hlog_le, hL_ge1])
          _ = 2 * Real.log (3 * N) := by
              rw [show 4 * (Real.log (3 * N)) ^ 2 = (2 * Real.log (3 * N)) ^ 2 by ring,
                Real.sqrt_sq (by linarith)]
      have hL_rpow : Real.log (3 * N) ≤ 40 * (3 * N) ^ (1 / 40 : ℝ) := by
        have := log_le_rpow_div (x := 3 * N) (ε := 1 / 40) (by positivity) (by norm_num); linarith
      have h3_rpow : (3 : ℝ) ^ (1 / 40 : ℝ) ≤ 2 := by
        have : (3 : ℝ) ≤ (2 : ℝ) ^ (40 : ℝ) := by
          rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        calc (3 : ℝ) ^ (1 / 40 : ℝ) ≤ ((2 : ℝ) ^ (40 : ℝ)) ^ (1 / 40 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) this (by norm_num)
          _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      have hL_le_N : Real.log (3 * N) ≤ 80 * N ^ (1 / 40 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hN0_pos.le] at hL_rpow
        nlinarith only [hL_rpow, h3_rpow, Real.rpow_nonneg hN0_pos.le (1 / 40 : ℝ)]
      have hL2_le : 512 * (Real.log (3 * N)) ^ 2 ≤ N ^ (3 / 20 : ℝ) := by
        have h1 : (Real.log (3 * N)) ^ 2 ≤ (80 * N ^ (1 / 40 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hL_le_N 2
        have h2 : (80 * N ^ (1 / 40 : ℝ)) ^ 2 = 6400 * N ^ (1 / 20 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (N ^ (1 / 40 : ℝ)) 2, ← Real.rpow_mul hN0_pos.le]; norm_num
        have hN110 : (512 * 6400 : ℝ) ≤ N ^ (1 / 10 : ℝ) := by
          have h10 : (512 * 6400 : ℝ) ^ (10 : ℝ) ≤ N := by
            rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have hK64 : (10 ^ 6 : ℝ) ^ (64 : ℕ) ≤ N :=
              (pow_le_pow_left₀ (by positivity) hK_pos 64).trans ((le_max_right _ _).trans hN_ge)
            have h70 : (512 * 6400 : ℝ) ^ (10 : ℕ) ≤ (10 ^ 6 : ℝ) ^ (64 : ℕ) := by norm_num
            linarith
          calc (512 * 6400 : ℝ) = ((512 * 6400 : ℝ) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) := by
                rw [← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ N ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) h10 (by norm_num)
        calc 512 * (Real.log (3 * N)) ^ 2 ≤ (512 * 6400) * N ^ (1 / 20 : ℝ) := by linarith
          _ ≤ N ^ (1 / 10 : ℝ) * N ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_right hN110 (by positivity)
          _ = N ^ (3 / 20 : ℝ) := by rw [← Real.rpow_add hN0_pos]; norm_num
      have hsqrt_le : Real.sqrt (Real.log (3 * N)) ≤ Real.log (3 * N) :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hL_ge1]⟩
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
              field_simp [hN0_pos.ne', (show Real.log (3 * N) ≠ 0 by linarith)]; ring
            rw [heq, hpow]
        _ ≤ σ * η1 := by
            dsimp only [σ, η1]
            have h1 : N ^ (-1 / 10 : ℝ) * N / (64 * (2 * Real.log (3 * N))) ≤ ϑ * N / (64 * R) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hϑ0 hN0_pos.le) (by positivity) (by linarith)
            have h2 : 1 / (4 * N ^ (3 / 4 : ℝ)) ≤ 1 / (4 * (Q0 : ℝ) * (Q : ℝ)) :=
              one_div_le_one_div_of_le (by positivity) hden_le
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hση_ge1 : 1 ≤ σ * η1 :=
    (by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; exact hL_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (3 * N))).trans hση_ge_sqrtL
  exact ⟨hR_pos, hσ_pos, hσ_le_N, hQ0_ge16, hQ0_le_Q, hQ0_ge_N14_half, hQ0_ge_ratio, h2N_le_Q06, hση_ge_sqrtL, hση_ge1⟩

/-- Per-element lower-order error bound (prime powers + Gaussian tails + major-arc tail). -/
lemma per_element_err_le {C_main N ϑ σ η1 : ℝ} {Q0 Q n : ℕ}
    (hC_main : 0 < C_main)
    (hN_ge : max (10 ^ 30 : ℝ) ((max (10 ^ 6) (10 ^ 6 * (C_main + 1))) ^ (64 : ℕ)) ≤ N)
    (hϑ0 : N ^ (-1 / 10 : ℝ) ≤ ϑ)
    (hQ0_le_Q : Q0 ≤ Q) (hQ_ge : Real.sqrt (N / 3) / 2 ≤ (Q : ℝ)) (hQ_le : (Q : ℝ) ≤ Real.sqrt (N / 3))
    (hQ0_ge_N14_half : N ^ (1 / 4 : ℝ) / 2 ≤ (Q0 : ℝ))
    (hση_ge_sqrtL : Real.sqrt (Real.log (3 * N)) ≤ σ * η1)
    (hn_lo : N ≤ (n : ℝ)) (hn_hi : (n : ℝ) ≤ 2 * N) :
    2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 +
    400 * N * Real.log (3 * N) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
    C_main * (N * (n : ℝ) ^ (1 / 64 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
      (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2 +
      N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) ≤
    (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N := by
  let K_err : ℝ := max (10 ^ 6) (10 ^ 6 * (C_main + 1))
  have hK_pos : 10 ^ 6 ≤ K_err := le_max_left _ _
  have hN1030 : (10 ^ 30 : ℝ) ≤ N := (le_max_left _ _).trans hN_ge
  have hN0_pos : 0 < N := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hL_ge1 : 1 ≤ Real.log (3 * N) := by
    apply (Real.le_log_iff_exp_le (by linarith)).mpr; linarith [Real.exp_one_lt_d9]
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := lt_of_lt_of_le (by positivity) hQ_ge
  have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := lt_of_lt_of_le (by positivity) hQ0_ge_N14_half
  have hgauss_tail : Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) ≤ (3 * N) ^ (-9 : ℝ) := by
    have hsq : Real.log (3 * N) ≤ (σ * η1) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hση_ge_sqrtL 2
      rwa [Real.sq_sqrt (by linarith)] at this
    have hpi9 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
    calc Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2))
        ≤ Real.exp (-9 * Real.log (3 * N)) := Real.exp_le_exp.mpr (by nlinarith only [hpi9, hsq, hL_ge1])
      _ = (3 * N) ^ (-9 : ℝ) := by rw [Real.rpow_def_of_pos (by positivity)]; ring_nf
  have hexp2_ge : (1 / 8 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 2)]
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h1]; nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hK_le_N164 : K_err ≤ N ^ (1 / 64 : ℝ) := by
    have h1 : K_err ^ (64 : ℝ) ≤ N := by
      rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (le_max_right _ _).trans hN_ge
    calc K_err = (K_err ^ (64 : ℝ)) ^ (1 / 64 : ℝ) := by rw [← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ N ^ (1 / 64 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hL_le_N164 : Real.log (3 * N) ≤ 64 * (3 * N) ^ (1 / 64 : ℝ) := by
    have := log_le_rpow_div (x := 3 * N) (ε := 1 / 64) (by positivity) (by norm_num); linarith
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
    nlinarith only [hL_le_N164, h3_164, Real.rpow_nonneg hN0_pos.le (1 / 64 : ℝ)]
  have hn_164 : (n : ℝ) ^ (1 / 64 : ℝ) ≤ 2 * N ^ (1 / 64 : ℝ) := by
    calc (n : ℝ) ^ (1 / 64 : ℝ) ≤ (2 * N) ^ (1 / 64 : ℝ) := Real.rpow_le_rpow hn_pos.le hn_hi (by norm_num)
      _ = (2 : ℝ) ^ (1 / 64 : ℝ) * N ^ (1 / 64 : ℝ) := Real.mul_rpow (by norm_num) hN0_pos.le
      _ ≤ 2 * N ^ (1 / 64 : ℝ) := mul_le_mul_of_nonneg_right h2_164 (by positivity)
  have hϑN_ge : N ^ (9 / 10 : ℝ) ≤ ϑ * N := by
    calc N ^ (9 / 10 : ℝ) = N ^ (-1 / 10 : ℝ) * N ^ (1 : ℝ) := by rw [← Real.rpow_add hN0_pos]; norm_num
      _ = N ^ (-1 / 10 : ℝ) * N := by rw [Real.rpow_one]
      _ ≤ ϑ * N := mul_le_mul_of_nonneg_right hϑ0 hN0_pos.le
  have hT1 : 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
      (1 / 512 : ℝ) * N ^ (9 / 10 : ℝ) := by
    have hsq : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (2 * N) := by
      have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le, sq]; exact_mod_cast Nat.sqrt_le n
      have h2 : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt hn_hi
      have h3 : (1 : ℝ) ≤ Real.sqrt (2 * N) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
      push_cast; linarith
    have hlog2 : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * Real.log (3 * N) := by
      have h1 : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by exact_mod_cast hn_pos.ne' : n ≠ 0)
      have h2 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        calc (Nat.log 2 n : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (Nat.log 2 n)) := (Real.log_pow 2 _).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) h1
      have h3 : Real.log (n : ℝ) ≤ Real.log (3 * N) := Real.log_le_log hn_pos (by linarith)
      have h4 : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (3 * N) := by
        nlinarith only [h2, h3, Nat.cast_nonneg (α := ℝ) (Nat.log 2 n), Real.log_two_gt_d9]
      push_cast; linarith
    have hlogn : Real.log (n : ℝ) ≤ Real.log (3 * N) := Real.log_le_log hn_pos (by linarith)
    have hsq2N : Real.sqrt (2 * N) ≤ 2 * N ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow N]
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      nlinarith only [hsq2, Real.rpow_nonneg hN0_pos.le (1 / 2 : ℝ)]
    have hL3 : (Real.log (3 * N)) ^ 3 ≤ 128 ^ 3 * N ^ (3 / 64 : ℝ) := by
      calc (Real.log (3 * N)) ^ 3 ≤ (128 * N ^ (1 / 64 : ℝ)) ^ 3 := pow_le_pow_left₀ (by linarith) hL_N164 3
        _ = 128 ^ 3 * (N ^ (1 / 64 : ℝ)) ^ (3 : ℕ) := by ring
        _ = 128 ^ 3 * N ^ (3 / 64 : ℝ) := by
            rw [← Real.rpow_natCast (N ^ (1 / 64 : ℝ)) 3, ← Real.rpow_mul hN0_pos.le]; norm_num
    have hpow_le : (24 * 128 ^ 3 * 512 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
      have h1 : (24 * 128 ^ 3 * 512 : ℝ) ≤ K_err ^ (2 : ℕ) :=
        (by norm_num : (24 * 128 ^ 3 * 512 : ℝ) ≤ (10 ^ 6 : ℝ) ^ (2 : ℕ)).trans
          (pow_le_pow_left₀ (by positivity) hK_pos 2)
      have h2 : K_err ^ (2 : ℕ) ≤ N ^ (2 / 64 : ℝ) := by
        calc K_err ^ (2 : ℕ) ≤ (N ^ (1 / 64 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith) hK_le_N164 2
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
  have hT2 : (400 * N * Real.log (3 * N) + C_main * N * (n : ℝ) ^ (1 / 64 : ℝ)) *
        Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) ≤ (1 / 512 : ℝ) * N ^ (9 / 10 : ℝ) := by
    have hcoeff : 400 * N * Real.log (3 * N) + C_main * N * (n : ℝ) ^ (1 / 64 : ℝ) ≤
        K_err * N * N ^ (1 / 64 : ℝ) := by
      have hK1 : 400 * 128 + 2 * C_main ≤ K_err := by
        have : 10 ^ 6 * (C_main + 1) ≤ K_err := le_max_right _ _; linarith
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
      calc (Real.log (3 * N)) ^ 2 ≤ (128 * N ^ (1 / 64 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hL_N164 2
        _ = 128 ^ 2 * (N ^ (1 / 64 : ℝ)) ^ (2 : ℕ) := by ring
        _ = 128 ^ 2 * N ^ (2 / 64 : ℝ) := by
            rw [← Real.rpow_natCast (N ^ (1 / 64 : ℝ)) 2, ← Real.rpow_mul hN0_pos.le]; norm_num
    have hC_le : 512 * (8 * 128 ^ 2 * C_main) ≤ N ^ (1 / 8 : ℝ) := by
      have h1 : 512 * (8 * 128 ^ 2 * C_main) ≤ K_err ^ (2 : ℕ) := by
        have hKm : 10 ^ 6 * (C_main + 1) ≤ K_err := le_max_right _ _
        nlinarith only [hKm, hK_pos, hC_main]
      have h2 : K_err ^ (2 : ℕ) ≤ N ^ (2 / 64 : ℝ) := by
        calc K_err ^ (2 : ℕ) ≤ (N ^ (1 / 64 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith) hK_le_N164 2
          _ = N ^ (2 / 64 : ℝ) := by
              rw [← Real.rpow_natCast (N ^ (1 / 64 : ℝ)) 2, ← Real.rpow_mul hN0_pos.le]; norm_num
      exact h1.trans (h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
    have hprod_le : C_main * ((N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2) ≤
        (8 * 128 ^ 2 * C_main) * N ^ (1 / 2 + 1 / 8 + 1 / 64 + 2 / 64 : ℝ) := by
      calc C_main * ((N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2)
          ≤ C_main * ((4 * N ^ (1 / 2 : ℝ)) * N ^ (1 / 8 : ℝ) * (2 * N ^ (1 / 64 : ℝ)) * (128 ^ 2 * N ^ (2 / 64 : ℝ))) := by gcongr
        _ = (8 * 128 ^ 2 * C_main) * (N ^ (1 / 2 : ℝ) * N ^ (1 / 8 : ℝ) * N ^ (1 / 64 : ℝ) * N ^ (2 / 64 : ℝ)) := by ring
        _ = (8 * 128 ^ 2 * C_main) * N ^ (1 / 2 + 1 / 8 + 1 / 64 + 2 / 64 : ℝ) := by
            rw [← Real.rpow_add hN0_pos, ← Real.rpow_add hN0_pos, ← Real.rpow_add hN0_pos]
    have hfin : 512 * ((8 * 128 ^ 2 * C_main) * N ^ (1 / 2 + 1 / 8 + 1 / 64 + 2 / 64 : ℝ)) ≤ N ^ (9 / 10 : ℝ) := by
      calc 512 * ((8 * 128 ^ 2 * C_main) * N ^ (1 / 2 + 1 / 8 + 1 / 64 + 2 / 64 : ℝ))
          = (512 * (8 * 128 ^ 2 * C_main)) * N ^ (1 / 2 + 1 / 8 + 1 / 64 + 2 / 64 : ℝ) := by ring
        _ ≤ N ^ (1 / 8 : ℝ) * N ^ (1 / 2 + 1 / 8 + 1 / 64 + 2 / 64 : ℝ) := by gcongr
        _ = N ^ (1 / 8 + (1 / 2 + 1 / 8 + 1 / 64 + 2 / 64) : ℝ) := (Real.rpow_add hN0_pos _ _).symm
        _ ≤ N ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have hT4 : C_main * (N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) ≤ (1 / 512 : ℝ) * N ^ (9 / 10 : ℝ) := by
    have hQ0_34 : N ^ (3 / 16 : ℝ) / 2 ≤ (Q0 : ℝ) ^ (3 / 4 : ℝ) := by
      have h234 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      calc N ^ (3 / 16 : ℝ) / 2 ≤ N ^ (3 / 16 : ℝ) / (2 : ℝ) ^ (3 / 4 : ℝ) :=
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
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn_164 hN0_pos.le) (by positivity) hQ0_34
      calc C_main * (N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ))
          ≤ C_main * (N * (2 * N ^ (1 / 64 : ℝ)) / (N ^ (3 / 16 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hdiv hC_main.le
        _ = (4 * C_main) * (N ^ (1 : ℝ) * N ^ (1 / 64 : ℝ) / N ^ (3 / 16 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = (4 * C_main) * N ^ (1 + 1 / 64 - 3 / 16 : ℝ) := by
            rw [← Real.rpow_add hN0_pos, ← Real.rpow_sub hN0_pos]
    have h2 : 512 * ((4 * C_main) * N ^ (1 + 1 / 64 - 3 / 16 : ℝ)) ≤ N ^ (9 / 10 : ℝ) := by
      calc 512 * ((4 * C_main) * N ^ (1 + 1 / 64 - 3 / 16 : ℝ))
          = (512 * (4 * C_main)) * N ^ (1 + 1 / 64 - 3 / 16 : ℝ) := by ring
        _ ≤ N ^ (1 / 32 : ℝ) * N ^ (1 + 1 / 64 - 3 / 16 : ℝ) := by gcongr
        _ = N ^ (1 / 32 + (1 + 1 / 64 - 3 / 16) : ℝ) := (Real.rpow_add hN0_pos _ _).symm
        _ ≤ N ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have h128 : (4 / 512 : ℝ) * N ^ (9 / 10 : ℝ) ≤ (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N := by
    calc (4 / 512 : ℝ) * N ^ (9 / 10 : ℝ)
        = (1 / 16 : ℝ) * (1 / 8 : ℝ) * N ^ (9 / 10 : ℝ) := by ring
      _ ≤ (1 / 16 : ℝ) * Real.exp (-2) * (ϑ * N) :=
          mul_le_mul (by linarith) hϑN_ge (by positivity) (by positivity)
      _ = (1 / 16 : ℝ) * Real.exp (-2) * ϑ * N := by ring
  linarith [hT1, hT2, hT3, hT4, h128]

end

end KcFirstPrimePlace
