import Mathlib
import Conjectures.Goldbach.KcDeviationTwoCoefficientsV2.MajorArcAB
import Conjectures.Goldbach.KcDeviationProgressionThreshold.MomentAndThreshold

namespace KcTwoCoeff

open scoped BigOperators Classical
open MeasureTheory Complex Real Filter Topology Set Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle KcDeviation AddCircle

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### Part 1: Shifted Fourier identity for `A * p + B * q = n` -/

private lemma conv_range_eq_double_sum {N y : ℝ} {A B n : ℕ} (hA : 0 < A) (hB : 0 < B) :
    (∑ t ∈ Finset.range (n + 1),
      (if A ∣ t then mangoldtWeight (N / (A : ℝ)) (t / A) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ)) else 0) *
        (if B ∣ (n - t) then mangoldtWeight (N / (B : ℝ)) ((n - t) / B) else 0)) =
      ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        if A * p + B * q = n then
          mangoldtWeight (N / (A : ℝ)) p * mangoldtWeight (N / (B : ℝ)) q *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((A * p : ℕ) : ℂ) * (y : ℂ))
        else 0 := by
  have hinner : ∀ p ∈ Finset.range (n + 1),
      (∑ q ∈ Finset.range (n + 1),
        if A * p + B * q = n then
          mangoldtWeight (N / (A : ℝ)) p * mangoldtWeight (N / (B : ℝ)) q *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((A * p : ℕ) : ℂ) * (y : ℂ))
        else 0) =
      if A * p ≤ n ∧ B ∣ (n - A * p) then
        mangoldtWeight (N / (A : ℝ)) p * mangoldtWeight (N / (B : ℝ)) ((n - A * p) / B) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((A * p : ℕ) : ℂ) * (y : ℂ))
      else 0 := by
    intro p _
    by_cases hcond : A * p ≤ n ∧ B ∣ (n - A * p)
    · rw [ite_eq_left hcond]
      let q0 := (n - A * p) / B
      have hq0_eq : A * p + B * q0 = n := by dsimp only [q0]; rw [Nat.mul_div_cancel' hcond.2]; omega
      have hq0_mem : q0 ∈ Finset.range (n + 1) := by
        refine Finset.mem_range.mpr ?_; have := Nat.le_mul_of_pos_left q0 hB; omega
      rw [Finset.sum_eq_single q0]
      · rw [ite_eq_left hq0_eq]
      · intro q _ hne; rw [ite_eq_right]; intro heq
        exact hne (Nat.eq_of_mul_eq_mul_left hB (by omega))
      · intro hnot; exact absurd hq0_mem hnot
    · rw [ite_eq_right hcond]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [ite_eq_right]; intro heq; exact hcond ⟨by omega, ⟨q, by omega⟩⟩
  rw [Finset.sum_congr rfl hinner]
  have h1 : (∑ p ∈ Finset.range (n + 1),
      if A * p ≤ n ∧ B ∣ (n - A * p) then
        mangoldtWeight (N / (A : ℝ)) p * mangoldtWeight (N / (B : ℝ)) ((n - A * p) / B) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((A * p : ℕ) : ℂ) * (y : ℂ))
      else 0) =
      ∑ p ∈ (Finset.range (n + 1)).filter (fun p => A * p ≤ n),
        if B ∣ (n - A * p) then
          mangoldtWeight (N / (A : ℝ)) p * mangoldtWeight (N / (B : ℝ)) ((n - A * p) / B) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((A * p : ℕ) : ℂ) * (y : ℂ))
        else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => by by_cases hle : A * p ≤ n <;> simp [hle]
  have h2 : (∑ t ∈ Finset.range (n + 1),
      (if A ∣ t then mangoldtWeight (N / (A : ℝ)) (t / A) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ)) else 0) *
        (if B ∣ (n - t) then mangoldtWeight (N / (B : ℝ)) ((n - t) / B) else 0)) =
      ∑ t ∈ (Finset.range (n + 1)).filter (fun t => A ∣ t),
        if B ∣ (n - t) then
          mangoldtWeight (N / (A : ℝ)) (t / A) * mangoldtWeight (N / (B : ℝ)) ((n - t) / B) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ))
        else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hdA : A ∣ t
    · by_cases hdB : B ∣ (n - t)
      · simp only [hdA, hdB, ↓reduceIte]; ring
      · simp [hdA, hdB]
    · simp [hdA]
  rw [h1, h2]; symm
  refine Finset.sum_nbij' (fun p => A * p) (fun t => t / A) ?_ ?_ ?_ ?_ ?_
  · intro p hp; obtain ⟨_, hle⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), dvd_mul_right A p⟩
  · intro t ht; obtain ⟨htr, hdA⟩ := Finset.mem_filter.mp ht
    have hlt : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp htr)
    have hdiv_le : t / A ≤ t := Nat.div_le_self t A
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.mul_div_cancel' hdA]; exact hlt
  · intro p _; exact Nat.mul_div_cancel_left p hA
  · intro t ht; exact Nat.mul_div_cancel' (Finset.mem_filter.mp ht).2
  · intro p _; rw [Nat.mul_div_cancel_left p hA]

private def shiftedCoeffA (N y : ℝ) (A : ℕ) (k : ℕ) : ℂ :=
  if A ∣ k then
    mangoldtWeight (N / (A : ℝ)) (k / A) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (y : ℂ))
  else 0

private def coeffB (N : ℝ) (B : ℕ) (k : ℕ) : ℂ :=
  if B ∣ k then mangoldtWeight (N / (B : ℝ)) (k / B) else 0

private lemma fourier_nsmul_eq (m k : ℕ) (z : AddCircle (1 : ℝ)) :
    fourier (k : ℤ) (m • z) = fourier ((m * k : ℕ) : ℤ) z := by
  induction z using QuotientAddGroup.induction_on with
  | H r =>
    have h1 : m • (r : AddCircle (1 : ℝ)) = (((m : ℝ) * r : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    rw [h1, fourier_coe_apply, fourier_coe_apply]
    congr 1; simp only [Int.cast_natCast, Nat.cast_mul, Complex.ofReal_one, div_one]; push_cast; ring

private lemma summable_norm_shiftedCoeffA {N y : ℝ} {A : ℕ} (hA : 0 < A) (hNA : 1 ≤ N / (A : ℝ)) :
    Summable (fun k => ‖shiftedCoeffA N y A k‖) := by
  have hwA : Summable (fun p => ‖mangoldtWeight (N / (A : ℝ)) p‖) := mangoldtWeight_summable hNA
  have hinj : Function.Injective (fun p : ℕ => A * p) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hA h
  have hnorm : ∀ p : ℕ, ‖shiftedCoeffA N y A (A * p)‖ = ‖mangoldtWeight (N / (A : ℝ)) p‖ := fun p => by
    unfold shiftedCoeffA
    rw [ite_eq_left (dvd_mul_right A p), Nat.mul_div_cancel_left p hA, norm_mul, Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * ((A * p : ℕ) : ℂ) * (y : ℂ)).re = 0 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * ((A * p : ℕ) : ℂ) * (y : ℂ) =
          ((2 * Real.pi * ((A * p : ℕ) : ℝ) * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
    rw [hre, Real.exp_zero, mul_one]
  rw [← Function.Injective.summable_iff hinj]
  · refine hwA.congr fun p => ?_
    dsimp only [Function.comp_apply]; exact (hnorm p).symm
  · intro k hk
    have hnd : ¬ A ∣ k := fun ⟨p, hp⟩ => hk ⟨p, hp.symm⟩
    simp [shiftedCoeffA, hnd]

private lemma summable_norm_coeffB {N : ℝ} {B : ℕ} (hB : 0 < B) (hNB : 1 ≤ N / (B : ℝ)) :
    Summable (fun k => ‖coeffB N B k‖) := by
  have hwB : Summable (fun q => ‖mangoldtWeight (N / (B : ℝ)) q‖) := mangoldtWeight_summable hNB
  have hinj : Function.Injective (fun q : ℕ => B * q) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hB h
  rw [← Function.Injective.summable_iff hinj]
  · refine hwB.congr fun q => ?_
    dsimp only [Function.comp_apply]; unfold coeffB
    rw [ite_eq_left (dvd_mul_right B q), Nat.mul_div_cancel_left q hB]
  · intro k hk
    have hnd : ¬ B ∣ k := fun ⟨q, hq⟩ => hk ⟨q, hq.symm⟩
    simp [coeffB, hnd]

private lemma series_shifted_A_eq {N y : ℝ} {A : ℕ} (hA : 0 < A) (x : AddCircle (1 : ℝ)) :
    positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) =
      positiveFrequencySeries (shiftedCoeffA N y A) x := by
  unfold positiveFrequencySeries
  have hinj : Function.Injective (fun p : ℕ => A * p) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hA h
  have htsum := hinj.tsum_eq (f := fun k : ℕ => shiftedCoeffA N y A k * fourier (k : ℤ) x) fun k hk => by
    by_cases hd : A ∣ k
    · obtain ⟨p, hp⟩ := hd; exact ⟨p, hp.symm⟩
    · exact absurd (by simp [shiftedCoeffA, hd]) hk
  rw [← htsum]
  refine tsum_congr fun p => ?_
  unfold shiftedCoeffA
  rw [ite_eq_left (dvd_mul_right A p), Nat.mul_div_cancel_left p hA, fourier_nsmul_eq A p]
  have hadd : fourier ((A * p : ℕ) : ℤ) (x + (y : AddCircle (1 : ℝ))) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((A * p : ℕ) : ℂ) * (y : ℂ)) *
        fourier ((A * p : ℕ) : ℤ) x := by
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      have h1 : (r : AddCircle (1 : ℝ)) + (y : AddCircle (1 : ℝ)) = ((r + y : ℝ) : AddCircle (1 : ℝ)) := rfl
      rw [h1, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
      congr 1; simp only [Int.cast_natCast, Complex.ofReal_one, div_one]; push_cast; ring
  rw [hadd]; ring

private lemma series_scaled_B_eq {N : ℝ} {B : ℕ} (hB : 0 < B) (x : AddCircle (1 : ℝ)) :
    positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) =
      positiveFrequencySeries (coeffB N B) x := by
  unfold positiveFrequencySeries
  have hinj : Function.Injective (fun q : ℕ => B * q) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hB h
  have htsum := hinj.tsum_eq (f := fun k : ℕ => coeffB N B k * fourier (k : ℤ) x) fun k hk => by
    by_cases hd : B ∣ k
    · obtain ⟨q, hq⟩ := hd; exact ⟨q, hq.symm⟩
    · exact absurd (by simp [coeffB, hd]) hk
  rw [← htsum]
  refine tsum_congr fun q => ?_
  unfold coeffB
  rw [ite_eq_left (dvd_mul_right B q), Nat.mul_div_cancel_left q hB, fourier_nsmul_eq B q]

lemma shifted_mangoldt_fourier_coeff_AB {N : ℝ} {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hNA : 3 ≤ N / (A : ℝ)) (hNB : 3 ≤ N / (B : ℝ)) (n : ℕ) (y : ℝ) :
    ∫ x : AddCircle (1 : ℝ),
      positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
        positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) *
        fourier (-(n : ℤ)) x ∂haarAddCircle =
      ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        if A * p + B * q = n then
          mangoldtWeight (N / (A : ℝ)) p * mangoldtWeight (N / (B : ℝ)) q *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((A * p : ℕ) : ℂ) * (y : ℂ))
        else 0 := by
  have hc1_sum := summable_norm_shiftedCoeffA (y := y) hA (by linarith : 1 ≤ N / (A : ℝ))
  have hc2_sum := summable_norm_coeffB hB (by linarith : 1 ≤ N / (B : ℝ))
  let b : ℕ → ℂ := fun k => ∑ t ∈ Finset.range (k + 1), shiftedCoeffA N y A t * coeffB N B (k - t)
  have hb : Summable (fun k => ‖b k‖) := summable_norm_sum_mul_range_of_summable_norm hc1_sum hc2_sum
  have hprod : (fun x : AddCircle (1 : ℝ) =>
      positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
        positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x)) = positiveFrequencySeries b := by
    funext x
    rw [series_shifted_A_eq hA x, series_scaled_B_eq hB x]
    have ha1 : Summable (fun k => ‖shiftedCoeffA N y A k * fourier (k : ℤ) x‖) :=
      hc1_sum.congr fun k => by rw [norm_mul, show ‖fourier (k : ℤ) x‖ = 1 by simp [fourier_apply], mul_one]
    have ha2 : Summable (fun k => ‖coeffB N B k * fourier (k : ℤ) x‖) :=
      hc2_sum.congr fun k => by rw [norm_mul, show ‖fourier (k : ℤ) x‖ = 1 by simp [fourier_apply], mul_one]
    unfold positiveFrequencySeries
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha1 ha2]
    refine tsum_congr fun k => ?_
    dsimp only [b]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    have H : (t : ℤ) + ((k - t : ℕ) : ℤ) = (k : ℤ) := by have := Finset.mem_range.mp ht; omega
    rw [← H, fourier_add]; ring
  have hfc : ∫ x : AddCircle (1 : ℝ),
      positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
        positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) *
        fourier (-(n : ℤ)) x ∂haarAddCircle = b n := by
    have h1 := series_coefficient_nat hb n
    rw [← hprod] at h1; rw [← h1]; unfold fourierCoeff
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [smul_eq_mul, mul_comm]
  rw [hfc]
  dsimp only [b]; unfold shiftedCoeffA coeffB
  exact conv_range_eq_double_sum hA hB

/-- Exact Gaussian-smoothed convolution identity for `A * p + B * q = n`. -/
lemma smoothBox_mangoldt_eq_integral_circle_AB {N σ a b : ℝ} {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hNA : 3 ≤ N / (A : ℝ)) (hNB : 3 ≤ N / (B : ℝ))
    (hσ : 0 < σ) (hab : a ≤ b) (n : ℕ) :
    (∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        if A * p + B * q = n then
          ((smoothBox σ a b ((A * p : ℕ) : ℝ) : ℝ) : ℂ) *
            mangoldtWeight (N / (A : ℝ)) p * mangoldtWeight (N / (B : ℝ)) q
        else 0) =
      ∫ y : ℝ, smoothBoxHat σ a b y *
        (∫ x : AddCircle (1 : ℝ),
          positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
            positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) *
            fourier (-(n : ℤ)) x ∂haarAddCircle) := by
  simp_rw [shifted_mangoldt_fourier_coeff_AB hA hB hNA hNB n, Finset.mul_sum]
  have hint_inner : ∀ p ∈ Finset.range (n + 1), ∀ q ∈ Finset.range (n + 1),
      Integrable (fun y : ℝ => smoothBoxHat σ a b y *
        (if A * p + B * q = n then
          mangoldtWeight (N / (A : ℝ)) p * mangoldtWeight (N / (B : ℝ)) q *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((A * p : ℕ) : ℂ) * (y : ℂ))
        else 0)) := by
    intro p _ q _
    by_cases h : A * p + B * q = n
    · simp only [h, ↓reduceIte]
      have hdom := (smoothBoxHat_integrable hσ hab).norm.const_mul
        (‖mangoldtWeight (N / (A : ℝ)) p‖ * ‖mangoldtWeight (N / (B : ℝ)) q‖)
      refine hdom.mono'
        (smoothBoxHat_continuous.aestronglyMeasurable.mul
          ((continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable))
        (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp]
      have hre : (2 * (Real.pi : ℂ) * Complex.I * ((A * p : ℕ) : ℂ) * (y : ℂ)).re = 0 := by
        have : 2 * (Real.pi : ℂ) * Complex.I * ((A * p : ℕ) : ℂ) * (y : ℂ) =
            ((2 * Real.pi * ((A * p : ℕ) : ℝ) * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
      rw [hre, Real.exp_zero, mul_one]; ring_nf; exact le_rfl
    · simp only [h, ↓reduceIte, mul_zero]; exact integrable_zero _ _ _
  rw [integral_finsetSum _ fun p hp => integrable_finsetSum _ fun q hq => hint_inner p hp q hq]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [integral_finsetSum _ fun q hq => hint_inner p hp q hq]
  refine Finset.sum_congr rfl fun q hq => ?_
  by_cases h : A * p + B * q = n
  · simp only [h, ↓reduceIte]
    have hpull : (fun y : ℝ => smoothBoxHat σ a b y *
        (mangoldtWeight (N / (A : ℝ)) p * mangoldtWeight (N / (B : ℝ)) q *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((A * p : ℕ) : ℂ) * (y : ℂ)))) =
        fun y : ℝ => (mangoldtWeight (N / (A : ℝ)) p * mangoldtWeight (N / (B : ℝ)) q) *
          (smoothBoxHat σ a b y *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((A * p : ℕ) : ℂ) * (y : ℂ))) := by
      ext y; ring
    have hinv := smoothBox_eq_integral_hat hσ hab ((A * p : ℕ) : ℝ)
    simp only [Complex.ofReal_natCast] at hinv
    rw [hpull, integral_const_mul, ← hinv]
    ring
  · simp only [h, ↓reduceIte, mul_zero, integral_zero]

/-- Product of exponentially damped von Mangoldt weights at `A * p + B * q = n`. -/
lemma mangoldtWeight_mul_AB {N : ℝ} {A B p q n : ℕ} (_hA : 0 < A) (_hB : 0 < B) (_hN : 0 < N)
    (heq : A * p + B * q = n) :
    mangoldtWeight (N / (A : ℝ)) p * mangoldtWeight (N / (B : ℝ)) q =
      ((Real.exp (-(n : ℝ) / N) * (vonMangoldt p * vonMangoldt q) : ℝ) : ℂ) := by
  have hsum : -(p : ℝ) / (N / (A : ℝ)) + -(q : ℝ) / (N / (B : ℝ)) = -(n : ℝ) / N := by
    have h1 : -(p : ℝ) / (N / (A : ℝ)) = -((A : ℝ) * (p : ℝ)) / N := by
      rw [neg_div, div_div_eq_mul_div, mul_comm, ← neg_div]
    have h2 : -(q : ℝ) / (N / (B : ℝ)) = -((B : ℝ) * (q : ℝ)) / N := by
      rw [neg_div, div_div_eq_mul_div, mul_comm, ← neg_div]
    have hn : (A : ℝ) * (p : ℝ) + (B : ℝ) * (q : ℝ) = (n : ℝ) := by exact_mod_cast heq
    rw [h1, h2, ← add_div, ← neg_add, hn]
  unfold mangoldtWeight
  rw [← Complex.ofReal_mul]
  congr 1
  calc vonMangoldt p * Real.exp (-(p : ℝ) / (N / (A : ℝ))) *
        (vonMangoldt q * Real.exp (-(q : ℝ) / (N / (B : ℝ))))
      = (Real.exp (-(p : ℝ) / (N / (A : ℝ))) * Real.exp (-(q : ℝ) / (N / (B : ℝ)))) *
          (vonMangoldt p * vonMangoldt q) := by ring
    _ = Real.exp (-(n : ℝ) / N) * (vonMangoldt p * vonMangoldt q) := by rw [← Real.exp_add, hsum]

/-- Outer `|y| > η` tail of the shifted circle integral for `S_A(A • (x + y)) * S_B(B • x)`. -/
lemma shifted_mangoldt_y_tail_le_AB {N σ a b η : ℝ} {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hNA : 3 ≤ N / (A : ℝ)) (hNB : 3 ≤ N / (B : ℝ))
    (hσ : 0 < σ) (hab : a ≤ b) (hη : 0 < η) (hση : 1 ≤ σ * η) (n : ℕ) :
    ‖(∫ y in -η..η, smoothBoxHat σ a b y *
        (∫ x : AddCircle (1 : ℝ),
          positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
            positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) *
            fourier (-(n : ℤ)) x ∂haarAddCircle)) -
      (∫ y : ℝ, smoothBoxHat σ a b y *
        (∫ x : AddCircle (1 : ℝ),
          positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
            positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) *
            fourier (-(n : ℤ)) x ∂haarAddCircle))‖ ≤
      400 * N * Real.log (3 * N) * Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) := by
  have hN0 : 0 < N := by
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    nlinarith [(le_div_iff₀ (by positivity : (0 : ℝ) < (A : ℝ))).mp hNA]
  have hNA_le : N / (A : ℝ) ≤ N := div_le_self hN0.le (by exact_mod_cast hA)
  have hNB_le : N / (B : ℝ) ≤ N := div_le_self hN0.le (by exact_mod_cast hB)
  have hN3 : 3 ≤ N := hNA.trans hNA_le
  let SA : AddCircle (1 : ℝ) → ℂ := fun x => positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • x)
  let SB : AddCircle (1 : ℝ) → ℂ := fun x => positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x)
  let I_S : ℝ → ℂ := fun y =>
    ∫ x : AddCircle (1 : ℝ), SA (x + (y : AddCircle (1 : ℝ))) * SB x * fourier (-(n : ℤ)) x ∂haarAddCircle
  have hIS_cont : Continuous I_S := by
    have heq : I_S = fun y : ℝ =>
        ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
          if A * p + B * q = n then
            mangoldtWeight (N / (A : ℝ)) p * mangoldtWeight (N / (B : ℝ)) q *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((A * p : ℕ) : ℂ) * (y : ℂ))
          else 0 := funext (shifted_mangoldt_fourier_coeff_AB hA hB hNA hNB n)
    rw [heq]
    have hcsum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℂ), (∀ i ∈ s, Continuous (f i)) →
        Continuous (fun y => ∑ i ∈ s, f i y) := fun s f hf => by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self ..)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine hcsum _ _ fun p _ => hcsum _ _ fun q _ => ?_
    by_cases h : A * p + B * q = n
    · simp only [h, ↓reduceIte]; fun_prop
    · simp only [h, ↓reduceIte]; exact continuous_const
  have hSA_cont : Continuous (positiveFrequencySeries (mangoldtWeight (N / (A : ℝ)))) :=
    series_continuous (mangoldtWeight_summable (by linarith))
  have hSB_cont : Continuous (positiveFrequencySeries (mangoldtWeight (N / (B : ℝ)))) :=
    series_continuous (mangoldtWeight_summable (by linarith))
  have hSA2_base : MemLp (positiveFrequencySeries (mangoldtWeight (N / (A : ℝ)))) 2 haarAddCircle := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hSA_cont.continuousOn
    exact MemLp.of_bound hSA_cont.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => hM x (Set.mem_univ x))
  have hSB2_base : MemLp (positiveFrequencySeries (mangoldtWeight (N / (B : ℝ)))) 2 haarAddCircle := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hSB_cont.continuousOn
    exact MemLp.of_bound hSB_cont.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => hM x (Set.mem_univ x))
  have hSA2 : MemLp SA 2 haarAddCircle :=
    hSA2_base.comp_measurePreserving (measurePreserving_nsmul_haarAddCircle hA)
  have hSB2 : MemLp SB 2 haarAddCircle :=
    hSB2_base.comp_measurePreserving (measurePreserving_nsmul_haarAddCircle hB)
  have hSA_en : ∫ x, ‖SA x‖ ^ 2 ∂haarAddCircle ≤ 400 * N * Real.log (3 * N) := by
    have h1 : ∫ x, ‖SA x‖ ^ 2 ∂haarAddCircle =
        ∫ z, ‖positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) z‖ ^ 2 ∂haarAddCircle := by
      have hmp := measurePreserving_nsmul_haarAddCircle hA
      have hm := MeasureTheory.integral_map (μ := haarAddCircle) hmp.measurable.aemeasurable
        (hSA_cont.norm.pow 2).aestronglyMeasurable
      rw [hmp.map_eq] at hm
      exact hm.symm
    rw [h1]
    have h2 := mangoldt_series_energy_sharp hNA
    have hL : Real.log (3 * (N / (A : ℝ))) ≤ Real.log (3 * N) := Real.log_le_log (by positivity) (by linarith)
    have hLnn : 0 ≤ Real.log (3 * (N / (A : ℝ))) := Real.log_nonneg (by linarith)
    exact h2.trans (mul_le_mul (by linarith) hL hLnn (by positivity))
  have hSB_en : ∫ x, ‖SB x‖ ^ 2 ∂haarAddCircle ≤ 400 * N * Real.log (3 * N) := by
    have h1 : ∫ x, ‖SB x‖ ^ 2 ∂haarAddCircle =
        ∫ z, ‖positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) z‖ ^ 2 ∂haarAddCircle := by
      have hmp := measurePreserving_nsmul_haarAddCircle hB
      have hm := MeasureTheory.integral_map (μ := haarAddCircle) hmp.measurable.aemeasurable
        (hSB_cont.norm.pow 2).aestronglyMeasurable
      rw [hmp.map_eq] at hm
      exact hm.symm
    rw [h1]
    have h2 := mangoldt_series_energy_sharp hNB
    have hL : Real.log (3 * (N / (B : ℝ))) ≤ Real.log (3 * N) := Real.log_le_log (by positivity) (by linarith)
    have hLnn : 0 ≤ Real.log (3 * (N / (B : ℝ))) := Real.log_nonneg (by linarith)
    exact h2.trans (mul_le_mul (by linarith) hL hLnn (by positivity))
  have hIS_bd : ∀ y : ℝ, ‖I_S y‖ ≤ 400 * N * Real.log (3 * N) := fun y => by
    have hSA_sh : MemLp (fun x => SA (x + (y : AddCircle (1 : ℝ)))) 2 haarAddCircle :=
      hSA2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)
    have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2)
      (Real.HolderConjugate.two_two) (hSA_sh.norm) (hSB2.norm)
    have hSA_int : ∫ x, ‖SA (x + (y : AddCircle (1 : ℝ)))‖ ^ 2 ∂haarAddCircle = ∫ x, ‖SA x‖ ^ 2 ∂haarAddCircle :=
      MeasureTheory.integral_add_right_eq_self (μ := haarAddCircle) (fun x => ‖SA x‖ ^ 2) _
    have hint : Integrable (fun x => ‖SA (x + (y : AddCircle (1 : ℝ)))‖ * ‖SB x‖) haarAddCircle :=
      hSA_sh.norm.integrable_mul hSB2.norm
    have hnorm : ‖I_S y‖ ≤ ∫ x, ‖SA (x + (y : AddCircle (1 : ℝ)))‖ * ‖SB x‖ ∂haarAddCircle := by
      calc ‖I_S y‖ ≤ ∫ x, ‖SA (x + (y : AddCircle (1 : ℝ))) * SB x * fourier (-(n : ℤ)) x‖ ∂haarAddCircle :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ x, ‖SA (x + (y : AddCircle (1 : ℝ)))‖ * ‖SB x‖ ∂haarAddCircle := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            dsimp only
            rw [norm_mul, norm_mul, show ‖fourier (-(n : ℤ)) x‖ = 1 by simp [fourier_apply], mul_one]
    have hcs_sq : ∫ x, ‖SA (x + (y : AddCircle (1 : ℝ)))‖ * ‖SB x‖ ∂haarAddCircle ≤
        Real.sqrt (∫ x, ‖SA x‖ ^ 2 ∂haarAddCircle) * Real.sqrt (∫ x, ‖SB x‖ ^ 2 ∂haarAddCircle) := by
      have hL : (∫ x, ‖SA (x + (y : AddCircle (1 : ℝ)))‖ ^ (2 : ℝ) ∂haarAddCircle) ^ (1 / 2 : ℝ) =
          Real.sqrt (∫ x, ‖SA x‖ ^ 2 ∂haarAddCircle) := by
        simp_rw [Real.rpow_two, hSA_int, ← Real.sqrt_eq_rpow]
      have hR : (∫ x, ‖SB x‖ ^ (2 : ℝ) ∂haarAddCircle) ^ (1 / 2 : ℝ) =
          Real.sqrt (∫ x, ‖SB x‖ ^ 2 ∂haarAddCircle) := by
        simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow]
      simpa only [Real.norm_eq_abs, abs_norm, hL, hR] using hcs
    have hmul : Real.sqrt (∫ x, ‖SA x‖ ^ 2 ∂haarAddCircle) * Real.sqrt (∫ x, ‖SB x‖ ^ 2 ∂haarAddCircle) ≤
        400 * N * Real.log (3 * N) := by
      have hnn : 0 ≤ 400 * N * Real.log (3 * N) := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 3 * N); positivity
      calc _ ≤ Real.sqrt (400 * N * Real.log (3 * N)) * Real.sqrt (400 * N * Real.log (3 * N)) :=
            mul_le_mul (Real.sqrt_le_sqrt hSA_en) (Real.sqrt_le_sqrt hSB_en) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 400 * N * Real.log (3 * N) := Real.mul_self_sqrt hnn
    exact hnorm.trans (hcs_sq.trans hmul)
  have hf_int : Integrable (fun y : ℝ => smoothBoxHat σ a b y * I_S y) := by
    refine ((smoothBoxHat_integrable hσ hab).norm.const_mul (400 * N * Real.log (3 * N))).mono'
      (smoothBoxHat_continuous.aestronglyMeasurable.mul hIS_cont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, mul_comm (400 * N * Real.log (3 * N))]
    exact mul_le_mul_of_nonneg_left (hIS_bd y) (norm_nonneg _)
  change ‖(∫ y in -η..η, smoothBoxHat σ a b y * I_S y) - ∫ y : ℝ, smoothBoxHat σ a b y * I_S y‖ ≤ _
  rw [intervalIntegral.integral_of_le (by linarith : -η ≤ η)]
  have hcomp := integral_add_compl (s := Set.Ioc (-η) η) measurableSet_Ioc hf_int
  have heq : (∫ y in Set.Ioc (-η) η, smoothBoxHat σ a b y * I_S y) - (∫ y : ℝ, smoothBoxHat σ a b y * I_S y) =
      -(∫ y in (Set.Ioc (-η) η)ᶜ, smoothBoxHat σ a b y * I_S y) := by linear_combination hcomp
  rw [heq, norm_neg]
  have hset_ae : (Set.Ioc (-η) η)ᶜ =ᵐ[volume] {y : ℝ | η < |y|} := by
    rw [compl_Ioc]
    have h2 : {y : ℝ | η < |y|} = Set.Iio (-η) ∪ Set.Ioi η := by ext y; simp [lt_abs, lt_neg]; tauto
    rw [h2]; exact Iio_ae_eq_Iic.symm.union .rfl
  calc ‖∫ y in (Set.Ioc (-η) η)ᶜ, smoothBoxHat σ a b y * I_S y‖
      ≤ ∫ y in (Set.Ioc (-η) η)ᶜ, ‖smoothBoxHat σ a b y * I_S y‖ := norm_integral_le_integral_norm _
    _ = ∫ y in {y : ℝ | η < |y|}, ‖smoothBoxHat σ a b y * I_S y‖ := setIntegral_congr_set hset_ae
    _ ≤ ∫ y in {y : ℝ | η < |y|}, (400 * N * Real.log (3 * N)) * ‖smoothBoxHat σ a b y‖ := by
        refine setIntegral_mono_on hf_int.norm.integrableOn
          ((smoothBoxHat_integrable hσ hab).norm.const_mul _).integrableOn
          (measurableSet_lt measurable_const measurable_id.abs) fun y _ => ?_
        rw [norm_mul, mul_comm (400 * N * Real.log (3 * N))]
        exact mul_le_mul_of_nonneg_left (hIS_bd y) (norm_nonneg _)
    _ = (400 * N * Real.log (3 * N)) * ∫ y in {y : ℝ | η < |y|}, ‖smoothBoxHat σ a b y‖ := integral_const_mul _ _
    _ ≤ (400 * N * Real.log (3 * N)) * Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) :=
        mul_le_mul_of_nonneg_left (smoothBoxHat_tail_integral hσ hη hση hab)
          (by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 3 * N); positivity)

private lemma sum_vonMangoldt_sub_primeWeight_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (vonMangoldt k - primeWeight k) ≤
      ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
  let Bad := (Finset.range (n + 1)).filter (fun k => ¬ Nat.Prime k ∧ IsPrimePow k)
  have hsub : Bad ⊆ (Finset.range (Nat.sqrt n + 1) ×ˢ Finset.range (Nat.log 2 n + 1)).image (fun p => p.1 ^ p.2) := by
    intro k hk
    obtain ⟨hkr, hnp, hpp⟩ := Finset.mem_filter.mp hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    obtain ⟨p, e, hp', he_pos, hpe⟩ := hpp
    have hp : Nat.Prime p := Nat.prime_iff.mpr hp'
    have he2 : 2 ≤ e := by
      by_contra hlt; have : e = 1 := by omega
      subst this; rw [pow_one] at hpe; exact hnp (hpe ▸ hp)
    have hp_le : p ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
        _ = k := hpe
        _ ≤ n := hkn)
    have he_le : e ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by
      calc 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        _ = k := hpe
        _ ≤ n := hkn)
    exact Finset.mem_image.mpr ⟨(p, e), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hpe⟩
  have hcard : Bad.card ≤ (Nat.sqrt n + 1) * (Nat.log 2 n + 1) := by
    calc Bad.card ≤ ((Finset.range (Nat.sqrt n + 1) ×ˢ Finset.range (Nat.log 2 n + 1)).image (fun p => p.1 ^ p.2)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range (Nat.sqrt n + 1) ×ˢ Finset.range (Nat.log 2 n + 1)).card := Finset.card_image_le
      _ = (Nat.sqrt n + 1) * (Nat.log 2 n + 1) := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have hsum_eq : ∑ k ∈ Finset.range (n + 1), (vonMangoldt k - primeWeight k) =
      ∑ k ∈ Bad, (vonMangoldt k - primeWeight k) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hkr hnb => ?_
    by_cases hp : Nat.Prime k
    · unfold primeWeight; rw [ite_eq_left hp, ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
    · have hnp : ¬ IsPrimePow k := fun h => hnb (Finset.mem_filter.mpr ⟨hkr, hp, h⟩)
      unfold primeWeight; rw [ite_eq_right hp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp, sub_self]
  rw [hsum_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  calc ∑ k ∈ Bad, (vonMangoldt k - primeWeight k)
      ≤ ∑ _k ∈ Bad, Real.log (n : ℝ) := Finset.sum_le_sum fun k hk => by
        have hkr := (Finset.mem_filter.mp hk).1
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
        have hpw_nn : 0 ≤ primeWeight k := by unfold primeWeight; split_ifs with h; exact Real.log_nonneg (by exact_mod_cast h.one_le); exact le_rfl
        have hL_le : vonMangoldt k ≤ Real.log (n : ℝ) := by
          by_cases hk0 : k = 0
          · subst hk0; simp [hlog_nn]
          · exact (ArithmeticFunction.vonMangoldt_le_log).trans
              (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk0) (by exact_mod_cast hkn))
        linarith
    _ = (Bad.card : ℝ) * Real.log (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
        have hcR : (Bad.card : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
          exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcR hlog_nn

/-- Prime-power vs prime difference for `A * p + B * q = n`. -/
lemma smoothBox_prime_sub_mangoldt_le_AB {N σ a b : ℝ} {A B n : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hN : 3 ≤ N) (hσ : 0 < σ) (hab : a ≤ b) (hn : 2 ≤ n) :
    Real.exp (-(n : ℝ) / N) *
      |(∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
          if A * p + B * q = n then smoothBox σ a b ((A * p : ℕ) : ℝ) * (primeWeight p * primeWeight q) else 0) -
       (∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
          if A * p + B * q = n then smoothBox σ a b ((A * p : ℕ) : ℝ) * (vonMangoldt p * vonMangoldt q) else 0)| ≤
      2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hexp_le : Real.exp (-(n : ℝ) / N) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hw_le_L : ∀ k : ℕ, primeWeight k ≤ vonMangoldt k := fun k => by
    unfold primeWeight; split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have hw_nn : ∀ k : ℕ, 0 ≤ primeWeight k := fun k => by
    unfold primeWeight; split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hL_le : ∀ k ∈ Finset.range (n + 1), vonMangoldt k ≤ Real.log (n : ℝ) := fun k hk => by
    by_cases hk0 : k = 0
    · subst hk0; simp [hlog_nn]
    · exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk0) (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hdiff_le : |(∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        if A * p + B * q = n then smoothBox σ a b ((A * p : ℕ) : ℝ) * (primeWeight p * primeWeight q) else 0) -
      (∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        if A * p + B * q = n then smoothBox σ a b ((A * p : ℕ) : ℝ) * (vonMangoldt p * vonMangoldt q) else 0)| ≤
      2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    rw [abs_sub_comm, ← Finset.sum_sub_distrib]
    have hterm_rew : ∀ p ∈ Finset.range (n + 1),
        (∑ q ∈ Finset.range (n + 1), if A * p + B * q = n then smoothBox σ a b ((A * p : ℕ) : ℝ) * (vonMangoldt p * vonMangoldt q) else 0) -
        (∑ q ∈ Finset.range (n + 1), if A * p + B * q = n then smoothBox σ a b ((A * p : ℕ) : ℝ) * (primeWeight p * primeWeight q) else 0) =
        ∑ q ∈ Finset.range (n + 1), if A * p + B * q = n then
          smoothBox σ a b ((A * p : ℕ) : ℝ) * (vonMangoldt p * vonMangoldt q - primeWeight p * primeWeight q) else 0 := by
      intro p _; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm_rew]
    have hnn_sum : 0 ≤ ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        if A * p + B * q = n then
          smoothBox σ a b ((A * p : ℕ) : ℝ) * (vonMangoldt p * vonMangoldt q - primeWeight p * primeWeight q) else 0 :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => by
        split_ifs
        · refine mul_nonneg (smoothBox_nonneg hσ hab _) ?_
          have h1 := mul_le_mul (hw_le_L p) (hw_le_L q) (hw_nn q) ArithmeticFunction.vonMangoldt_nonneg
          linarith
        · exact le_rfl
    rw [abs_of_nonneg hnn_sum]
    have hpt : ∀ p ∈ Finset.range (n + 1), ∀ q ∈ Finset.range (n + 1),
        (if A * p + B * q = n then
          smoothBox σ a b ((A * p : ℕ) : ℝ) * (vonMangoldt p * vonMangoldt q - primeWeight p * primeWeight q) else 0) ≤
        (if A * p + B * q = n then (vonMangoldt p - primeWeight p) * Real.log (n : ℝ) else 0) +
        (if A * p + B * q = n then Real.log (n : ℝ) * (vonMangoldt q - primeWeight q) else 0) := by
      intro p hp q hq
      split_ifs
      · have h1 := mul_le_mul (hw_le_L p) (hw_le_L q) (hw_nn q) ArithmeticFunction.vonMangoldt_nonneg
        have hsb := smoothBox_le_one hσ hab ((A * p : ℕ) : ℝ)
        have hstep1 : smoothBox σ a b ((A * p : ℕ) : ℝ) * (vonMangoldt p * vonMangoldt q - primeWeight p * primeWeight q) ≤
            vonMangoldt p * vonMangoldt q - primeWeight p * primeWeight q := by nlinarith
        have hdecomp : vonMangoldt p * vonMangoldt q - primeWeight p * primeWeight q =
            (vonMangoldt p - primeWeight p) * vonMangoldt q + primeWeight p * (vonMangoldt q - primeWeight q) := by ring
        have h2 : (vonMangoldt p - primeWeight p) * vonMangoldt q ≤ (vonMangoldt p - primeWeight p) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left (hL_le q hq) (sub_nonneg.mpr (hw_le_L p))
        have h3 : primeWeight p * (vonMangoldt q - primeWeight q) ≤ Real.log (n : ℝ) * (vonMangoldt q - primeWeight q) :=
          mul_le_mul_of_nonneg_right ((hw_le_L p).trans (hL_le p hp)) (sub_nonneg.mpr (hw_le_L q))
        linarith
      · linarith
    have hS1 : (∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        if A * p + B * q = n then (vonMangoldt p - primeWeight p) * Real.log (n : ℝ) else 0) ≤
        (∑ p ∈ Finset.range (n + 1), (vonMangoldt p - primeWeight p)) * Real.log (n : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hex : ∃ q ∈ Finset.range (n + 1), A * p + B * q = n
      · obtain ⟨q0, hq0, hq0_eq⟩ := hex
        rw [Finset.sum_eq_single q0]
        · rw [ite_eq_left hq0_eq]
        · intro q _ hne; rw [ite_eq_right]; intro heq; exact hne (Nat.eq_of_mul_eq_mul_left hB (by omega))
        · intro hnot; exact absurd hq0 hnot
      · push Not at hex
        rw [Finset.sum_eq_zero fun q hq => ite_eq_right (hex q hq)]
        exact mul_nonneg (sub_nonneg.mpr (hw_le_L p)) hlog_nn
    have hS2 : (∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        if A * p + B * q = n then Real.log (n : ℝ) * (vonMangoldt q - primeWeight q) else 0) ≤
        Real.log (n : ℝ) * (∑ q ∈ Finset.range (n + 1), (vonMangoldt q - primeWeight q)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases hex : ∃ p ∈ Finset.range (n + 1), A * p + B * q = n
      · obtain ⟨p0, hp0, hp0_eq⟩ := hex
        rw [Finset.sum_eq_single p0]
        · rw [ite_eq_left hp0_eq]
        · intro p _ hne; rw [ite_eq_right]; intro heq; exact hne (Nat.eq_of_mul_eq_mul_left hA (by omega))
        · intro hnot; exact absurd hp0 hnot
      · push Not at hex
        rw [Finset.sum_eq_zero fun p hp => ite_eq_right (hex p hp)]
        exact mul_nonneg hlog_nn (sub_nonneg.mpr (hw_le_L q))
    have hsum_bd := sum_vonMangoldt_sub_primeWeight_le hn
    calc (∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
          if A * p + B * q = n then
            smoothBox σ a b ((A * p : ℕ) : ℝ) * (vonMangoldt p * vonMangoldt q - primeWeight p * primeWeight q) else 0)
        ≤ ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
            ((if A * p + B * q = n then (vonMangoldt p - primeWeight p) * Real.log (n : ℝ) else 0) +
             (if A * p + B * q = n then Real.log (n : ℝ) * (vonMangoldt q - primeWeight q) else 0)) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpt p hp q hq
      _ = (∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
            if A * p + B * q = n then (vonMangoldt p - primeWeight p) * Real.log (n : ℝ) else 0) +
          (∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
            if A * p + B * q = n then Real.log (n : ℝ) * (vonMangoldt q - primeWeight q) else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ (∑ p ∈ Finset.range (n + 1), (vonMangoldt p - primeWeight p)) * Real.log (n : ℝ) +
          Real.log (n : ℝ) * (∑ q ∈ Finset.range (n + 1), (vonMangoldt q - primeWeight q)) := add_le_add hS1 hS2
      _ ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) * Real.log (n : ℝ) +
          Real.log (n : ℝ) * (((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
          exact add_le_add (mul_le_mul_of_nonneg_right hsum_bd hlog_nn) (mul_le_mul_of_nonneg_left hsum_bd hlog_nn)
      _ = 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
  calc Real.exp (-(n : ℝ) / N) * |_ - _|
      ≤ 1 * (2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul hexp_le hdiff_le (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Pointwise bound `‖smoothBoxHat σ a b y‖ ≤ 2 * rhoWeight N σ y` whenever `b - a ≤ 3 * N`. -/
lemma norm_smoothBoxHat_le_two_rhoWeight {N σ a b : ℝ} (hN : 0 < N) (hab : a ≤ b)
    (hba : b - a ≤ 3 * N) (y : ℝ) :
    ‖smoothBoxHat σ a b y‖ ≤ 2 * rhoWeight N σ y := by
  unfold rhoWeight
  split_ifs with hy
  · have h1 := norm_smoothBoxHat_le_len (σ := σ) hab y
    have hexp : Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.pi * σ * y)])
    calc ‖smoothBoxHat σ a b y‖ ≤ (b - a) * 1 :=
          h1.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
      _ = b - a := mul_one _
      _ ≤ 3 * N := hba
      _ ≤ 2 * (3 * N) := by linarith
  · push Not at hy
    have hy0 : y ≠ 0 := by intro h0; rw [h0, abs_zero] at hy; linarith [div_pos zero_lt_one hN]
    have h1 := norm_smoothBoxHat_le_inv (σ := σ) (a := a) (b := b) hy0
    have heq : (1 / (Real.pi * |y|)) * Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) =
        2 * (Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) / (2 * Real.pi * |y|)) := by
      have habs : |y| ≠ 0 := abs_ne_zero.mpr hy0
      field_simp [Real.pi_ne_zero, habs]
    linarith

lemma log_le_rpow_div {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [Real.log_rpow hx] at h1; rw [le_div_iff₀ hε]; linarith

lemma half_le_log_two_div {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1) :
    (1 / 2 : ℝ) ≤ Real.log (2 / ϑ) := by
  have h2 : (2 : ℝ) ≤ 2 / ϑ := by rw [le_div_iff₀ hϑ0]; linarith
  exact (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans (Real.log_le_log (by norm_num) h2)

lemma sqrt_log64_le {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1) :
    Real.sqrt (2 * Real.log (64 / ϑ)) ≤ 5 * Real.sqrt (Real.log (2 / ϑ)) := by
  have hL : (1 / 2 : ℝ) ≤ Real.log (2 / ϑ) := half_le_log_two_div hϑ0 hϑ1
  have hlog32 : Real.log 32 ≤ 4 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have h64 : Real.log (64 / ϑ) = Real.log 32 + Real.log (2 / ϑ) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  have hle : 2 * Real.log (64 / ϑ) ≤ 25 * Real.log (2 / ϑ) := by rw [h64]; linarith
  calc Real.sqrt (2 * Real.log (64 / ϑ)) ≤ Real.sqrt (25 * Real.log (2 / ϑ)) := Real.sqrt_le_sqrt hle
    _ = 5 * Real.sqrt (Real.log (2 / ϑ)) := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 25 = 5 by norm_num]

lemma rhoWeight_log_bound {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1) :
    8 + (1 / Real.pi) * Real.log (64 * Real.sqrt (2 * Real.log (64 / ϑ)) / ϑ) ≤
      32 * Real.log (2 / ϑ) := by
  have hL : (1 / 2 : ℝ) ≤ Real.log (2 / ϑ) := half_le_log_two_div hϑ0 hϑ1
  have hR_le : Real.sqrt (2 * Real.log (64 / ϑ)) ≤ 5 * Real.sqrt (Real.log (2 / ϑ)) := sqrt_log64_le hϑ0 hϑ1
  have hsq_le : Real.sqrt (Real.log (2 / ϑ)) ≤ 2 * Real.log (2 / ϑ) :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have harg : 64 * Real.sqrt (2 * Real.log (64 / ϑ)) / ϑ ≤ 320 * (2 / ϑ) ^ 2 := by
    have hlog_le : Real.log (2 / ϑ) ≤ 2 / ϑ := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 / ϑ)]
    have h1 : Real.sqrt (2 * Real.log (64 / ϑ)) ≤ 10 * (2 / ϑ) := by linarith
    have h2 : 64 * Real.sqrt (2 * Real.log (64 / ϑ)) / ϑ ≤ 64 * (10 * (2 / ϑ)) / ϑ :=
      div_le_div_of_nonneg_right (by linarith) hϑ0.le
    have h3 : 64 * (10 * (2 / ϑ)) / ϑ = 320 * (2 / ϑ) ^ 2 := by field_simp [hϑ0.ne']; ring
    linarith
  have hlog320 : Real.log 320 ≤ 7 := by
    have h2 : Real.log 320 ≤ 9 * Real.log 2 := by
      calc Real.log 320 ≤ Real.log ((2 : ℝ) ^ (9 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 9 * Real.log 2 := by rw [Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hlog_arg : Real.log (64 * Real.sqrt (2 * Real.log (64 / ϑ)) / ϑ) ≤ 7 + 2 * Real.log (2 / ϑ) := by
    have hRpos : 0 < Real.sqrt (2 * Real.log (64 / ϑ)) := Real.sqrt_pos.mpr (by
      have : (2 : ℝ) ≤ 64 / ϑ := by rw [le_div_iff₀ hϑ0]; linarith
      linarith [Real.log_pos (by linarith : (1 : ℝ) < 64 / ϑ)])
    calc Real.log (64 * Real.sqrt (2 * Real.log (64 / ϑ)) / ϑ)
        ≤ Real.log (320 * (2 / ϑ) ^ 2) := Real.log_le_log (by positivity) harg
      _ = Real.log 320 + 2 * Real.log (2 / ϑ) := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      _ ≤ 7 + 2 * Real.log (2 / ϑ) := by linarith
  have hinv_pi : 1 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hnn : 0 ≤ 7 + 2 * Real.log (2 / ϑ) := by linarith
  calc 8 + (1 / Real.pi) * Real.log (64 * Real.sqrt (2 * Real.log (64 / ϑ)) / ϑ)
      ≤ 8 + (1 / Real.pi) * (7 + 2 * Real.log (2 / ϑ)) := by gcongr
    _ ≤ 8 + 1 * (7 + 2 * Real.log (2 / ϑ)) := by linarith [mul_le_mul_of_nonneg_right hinv_pi hnn]
    _ = 15 + 2 * Real.log (2 / ϑ) := by ring
    _ ≤ 32 * Real.log (2 / ϑ) := by linarith

end

end KcTwoCoeff

