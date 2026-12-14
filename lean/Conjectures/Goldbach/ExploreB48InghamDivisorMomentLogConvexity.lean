import Mathlib


theorem Conjectures.Goldbach.ExploreB48InghamDivisorMomentLogConvexity : (letI := Classical.propDecidable;
∀ (S : Finset ℕ) (f : ℕ → ℝ) (C2 C4 X : ℝ),
  (∀ n ∈ S, 0 ≤ f n) → 0 < C2 → 0 < C4 → 1 < X →
  let M1 : ℝ := Finset.sum S (fun n => f n);
  let M2 : ℝ := Finset.sum S (fun n => (f n) ^ 2);
  let M3 : ℝ := Finset.sum S (fun n => (f n) ^ 3);
  let M4 : ℝ := Finset.sum S (fun n => (f n) ^ 4);
  (M2 ^ 2 ≤ M1 * M3) ∧
  (M3 ^ 2 ≤ M2 * M4) ∧
  ((M2 ≤ C2 * X * (Real.log X) ^ 3 ∧ M4 ≤ C4 * X * (Real.log X) ^ 15) →
    M3 ≤ Real.sqrt (C2 * C4) * X * (Real.log X) ^ 9)) := by
  intro S f C2 C4 X hf hC2 hC4 hX M1 M2 M3 M4
  have h1 : M2 ^ 2 ≤ M1 * M3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun n => Real.sqrt (f n))
      (fun n => Real.sqrt (f n) ^ 3)
    have e1 : ∀ n ∈ S, Real.sqrt (f n) * Real.sqrt (f n) ^ 3 = (f n) ^ 2 := by
      intro n hn
      have h0 := Real.sq_sqrt (hf n hn)
      calc Real.sqrt (f n) * Real.sqrt (f n) ^ 3 = (Real.sqrt (f n) ^ 2) ^ 2 := by ring
        _ = (f n) ^ 2 := by rw [h0]
    have e2 : ∀ n ∈ S, Real.sqrt (f n) ^ 2 = f n := fun n hn => Real.sq_sqrt (hf n hn)
    have e3 : ∀ n ∈ S, (Real.sqrt (f n) ^ 3) ^ 2 = (f n) ^ 3 := by
      intro n hn
      have h0 := Real.sq_sqrt (hf n hn)
      calc (Real.sqrt (f n) ^ 3) ^ 2 = (Real.sqrt (f n) ^ 2) ^ 3 := by ring
        _ = (f n) ^ 3 := by rw [h0]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
    exact h
  have h2 : M3 ^ 2 ≤ M2 * M4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun n => f n) (fun n => (f n) ^ 2)
    have e1 : ∀ n ∈ S, f n * (f n) ^ 2 = (f n) ^ 3 := fun n _ => by ring
    have e3 : ∀ n ∈ S, ((f n) ^ 2) ^ 2 = (f n) ^ 4 := fun n _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e3] at h
    exact h
  refine ⟨h1, h2, fun hb => ?_⟩
  obtain ⟨hb2, hb4⟩ := hb
  have hL : 0 < Real.log X := Real.log_pos hX
  have hX0 : 0 < X := by linarith
  have hM3 : 0 ≤ M3 := Finset.sum_nonneg (fun n hn => pow_nonneg (hf n hn) 3)
  have hM4 : 0 ≤ M4 := Finset.sum_nonneg (fun n hn => pow_nonneg (hf n hn) 4)
  have hprod : M2 * M4 ≤ (C2 * X * (Real.log X) ^ 3) * (C4 * X * (Real.log X) ^ 15) :=
    mul_le_mul hb2 hb4 hM4 (by positivity)
  have e : (Real.sqrt (C2 * C4) * X * (Real.log X) ^ 9) ^ 2 =
      (C2 * X * (Real.log X) ^ 3) * (C4 * X * (Real.log X) ^ 15) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hsq : M3 ^ 2 ≤ (Real.sqrt (C2 * C4) * X * (Real.log X) ^ 9) ^ 2 := by
    rw [e]
    linarith
  calc M3 = Real.sqrt (M3 ^ 2) := (Real.sqrt_sq hM3).symm
    _ ≤ Real.sqrt ((Real.sqrt (C2 * C4) * X * (Real.log X) ^ 9) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (C2 * C4) * X * (Real.log X) ^ 9 := Real.sqrt_sq (by positivity)
