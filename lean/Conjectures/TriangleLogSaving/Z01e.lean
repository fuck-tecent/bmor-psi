import Mathlib
open Finset

lemma z01eGeom34 (K : ℕ) : (∑ j ∈ range K, (3/4 : ℝ)^j) ≤ 4 := by
  have h := geom_sum_mul_neg (3/4 : ℝ) K
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3/4) K]

lemma z01eGeom23 (K : ℕ) : (∑ j ∈ range K, (2/3 : ℝ)^j) ≤ 3 := by
  have h := geom_sum_mul_neg (2/3 : ℝ) K
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2/3) K]

lemma z01eNormSum (K : ℕ) (b : ℕ → ℂ) :
    ‖∑ j ∈ range K, b j‖^2 ≤ 4*∑ j ∈ range K, (4/3 : ℝ)^j*‖b j‖^2 := by
  have hc : (∑ j ∈ range K, ‖b j‖)^2 ≤
      (∑ j ∈ range K, (3/4 : ℝ)^j)*(∑ j ∈ range K, (4/3 : ℝ)^j*‖b j‖^2) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro j hj; positivity
    · intro j hj; positivity
    · intro j hj
      rw [← mul_assoc,← mul_pow]
      norm_num
  calc
    _ ≤ (∑ j ∈ range K, ‖b j‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := hc
    _ ≤ _ := mul_le_mul_of_nonneg_right (z01eGeom34 K) (sum_nonneg (by intros; positivity))

theorem Conjectures.TriangleLogSaving.Z01e : (∀ (Y T0 C0 L : ℝ) (K : ℕ) (b : ℕ → ℝ → ℂ),
  0 < Y → 0 < T0 → 0 ≤ C0 → 0 ≤ L →
  (∀ j : ℕ, j < K →
    IntervalIntegrable (fun u : ℝ => ‖b j u‖ ^ 2 / u) MeasureTheory.volume Y (2 * Y) ∧
    (∫ u in Y..(2 * Y), ‖b j u‖ ^ 2 / u) ≤ 72 * C0 * L / ((2 : ℝ) ^ j * T0)) →
  IntervalIntegrable
    (fun u : ℝ => ‖∑ j ∈ Finset.range K, b j u‖ ^ 2 / u) MeasureTheory.volume Y (2 * Y) →
  (∫ u in Y..(2 * Y), ‖∑ j ∈ Finset.range K, b j u‖ ^ 2 / u) ≤ 985 * C0 * L / T0) := by
  intro Y T0 C0 L K b hY hT hC hL hb hint
  have hintj (j : ℕ) (hj : j ∈ range K) :
      IntervalIntegrable (fun u : ℝ => (4/3 : ℝ)^j*(‖b j u‖^2/u))
        MeasureTheory.volume Y (2*Y) :=
    (hb j (mem_range.mp hj)).1.const_mul _
  have hintsum : IntervalIntegrable
      (fun u : ℝ => 4*∑ j ∈ range K, (4/3 : ℝ)^j*(‖b j u‖^2/u))
      MeasureTheory.volume Y (2*Y) := by
    simpa only [sum_fn] using (IntervalIntegrable.sum (range K) hintj).const_mul 4
  have hi : (∫ u in Y..(2*Y), ‖∑ j ∈ range K, b j u‖^2/u) ≤
      ∫ u in Y..(2*Y), 4*∑ j ∈ range K, (4/3 : ℝ)^j*(‖b j u‖^2/u) := by
    apply intervalIntegral.integral_mono_on (by linarith) hint hintsum
    intro u hu
    have hu0 : 0 ≤ u := hY.le.trans hu.1
    have hh := div_le_div_of_nonneg_right (z01eNormSum K (fun j => b j u)) hu0
    simpa only [mul_div_assoc,sum_div] using hh
  have hjbound (j : ℕ) (hj : j ∈ range K) :
      (4/3 : ℝ)^j*(∫ u in Y..(2*Y), ‖b j u‖^2/u) ≤
      (72*C0*L/T0)*(2/3 : ℝ)^j := by
    calc
      _ ≤ (4/3 : ℝ)^j*(72*C0*L/((2 : ℝ)^j*T0)) :=
        mul_le_mul_of_nonneg_left (hb j (mem_range.mp hj)).2 (by positivity)
      _ = _ := by
        have hp : (4/3 : ℝ)^j = (2/3 : ℝ)^j*(2 : ℝ)^j := by
          rw [← mul_pow]; congr 1; norm_num
        rw [hp]
        field_simp
  have hs : (∑ j ∈ range K, (4/3 : ℝ)^j*(∫ u in Y..(2*Y), ‖b j u‖^2/u)) ≤
      (72*C0*L/T0)*3 := by
    calc
      _ ≤ ∑ j ∈ range K, (72*C0*L/T0)*(2/3 : ℝ)^j := sum_le_sum hjbound
      _ = (72*C0*L/T0)*(∑ j ∈ range K, (2/3 : ℝ)^j) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (z01eGeom23 K) (by positivity)
  calc
    _ ≤ _ := hi
    _ = 4*(∑ j ∈ range K, (4/3 : ℝ)^j*(∫ u in Y..(2*Y), ‖b j u‖^2/u)) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun j hj => hintj j hj)]
      simp only [intervalIntegral.integral_const_mul]
    _ ≤ 4*((72*C0*L/T0)*3) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ _ := by
      calc
        _ = (864*C0*L)/T0 := by ring
        _ ≤ (985*C0*L)/T0 := div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hC hL]) hT.le
