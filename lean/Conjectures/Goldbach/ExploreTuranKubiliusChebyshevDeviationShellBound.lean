import Mathlib

theorem Conjectures.Goldbach.ExploreTuranKubiliusChebyshevDeviationShellBound : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (f : ℕ → ℝ) (μ σ C lam : ℝ), 0 < σ → 0 < C → 0 < lam → Finset.sum A (fun n => (f n - μ) ^ 2) ≤ C * (A.card : ℝ) * σ ^ 2 → let B := A.filter (fun n => lam * σ ≤ |f n - μ|); (B.card : ℝ) ≤ (C / lam ^ 2) * (A.card : ℝ)) := by
  intro A f μ σ C lam hσ hC hlam hvar
  dsimp only
  set B := A.filter (fun n => lam * σ ≤ |f n - μ|) with hB
  have hσ2 : (0:ℝ) < σ^2 := by positivity
  have hlam2 : (0:ℝ) < lam^2 := by positivity
  have hσ0 : 0 ≤ σ := le_of_lt hσ
  have hlam0 : 0 ≤ lam := le_of_lt hlam
  have hkey : ((B.card : ℝ)) * (lam*σ)^2 ≤ Finset.sum A (fun n => (f n - μ)^2) := by
    have h1 : Finset.sum B (fun _ => (lam*σ)^2) = (B.card : ℝ) * (lam*σ)^2 := by
      rw [Finset.sum_const]
      simp
    rw [← h1]
    calc Finset.sum B (fun _ => (lam*σ)^2)
        ≤ Finset.sum B (fun n => (f n - μ)^2) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [hB] at hn
          simp only [Finset.mem_filter] at hn
          have h := hn.2
          have hpos : 0 ≤ lam*σ := mul_nonneg hlam0 hσ0
          nlinarith [sq_abs (f n - μ), sq_nonneg (lam*σ), hpos, h]
      _ ≤ Finset.sum A (fun n => (f n - μ)^2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.filter_subset _ _
          · intro n _ _; positivity
  have h3 : (lam*σ)^2 = lam^2 * σ^2 := by ring
  rw [h3] at hkey
  have h4 : ((B.card : ℝ)) * (lam^2 * σ^2) ≤ C * (A.card : ℝ) * σ^2 := by linarith
  have h6 : ((B.card : ℝ) * lam^2) * σ^2 ≤ (C * (A.card : ℝ)) * σ^2 := by linarith
  have h5 : ((B.card : ℝ)) * lam^2 ≤ C * (A.card : ℝ) := le_of_mul_le_mul_right h6 hσ2
  rw [div_mul_eq_mul_div, le_div_iff₀ hlam2]
  linarith
