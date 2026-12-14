import Mathlib

-- Independent proof of the ported statement. Source of the statement:
-- https://github.com/Goldbach-Proofs/binary-goldbach-chowla/blob/631ef17a1a11c6d78557cf7d6fc6f5f2a9eeae6e/Conjectures/Goldbach/KcTargetThm15TwoLiouvilleAllN.lean

theorem Conjectures.Goldbach.PortCorradiReflectedThreeWay : (by
  classical
  exact
    ∀ (H : ℕ) (f : ℕ → ℝ), (∀ n, |f n| ≤ 1) →
      ∀ (P : ℕ → Prop) (_ : DecidablePred P) (B₁ B₂ B₃ : ℝ),
        |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H-n)), f n * f (H-n)| ≤ B₁ →
        |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H-n) ∧ ¬ P n), f n * f (H-n)| ≤ B₂ →
        (((Finset.Ioo 0 H).filter (fun n => ¬ P n ∧ ¬ P (H-n))).card : ℝ) ≤ B₃ →
        |∑ n ∈ Finset.Ioo 0 H, f n * f (H-n)| ≤ B₁+B₂+B₃) := by
  intro H f hf P hP B₁ B₂ B₃ h₁ h₂ h₃
  let S := Finset.Ioo 0 H
  let g (n : ℕ) := f n * f (H-n)
  let A := S.filter (fun n => P (H-n))
  let B := S.filter (fun n => P n ∧ ¬P (H-n))
  let D := S.filter (fun n => ¬P n ∧ ¬P (H-n))
  have hB : |∑ n ∈ B, g n| ≤ B₂ := by
    refine le_trans (le_of_eq (congrArg abs ?_)) h₂
    refine Finset.sum_bij' (fun n _ => H-n) (fun n _ => H-n) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [B, S, Finset.mem_filter, Finset.mem_Ioo] at hn ⊢
      rw [Nat.sub_sub_self hn.1.2.le]
      exact ⟨⟨by omega, by omega⟩, hn.2⟩
    · intro n hn
      simp only [B, S, Finset.mem_filter, Finset.mem_Ioo] at hn ⊢
      rw [Nat.sub_sub_self hn.1.2.le]
      exact ⟨⟨by omega, by omega⟩, hn.2⟩
    · intro n hn
      exact Nat.sub_sub_self (Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1).2.le
    · intro n hn
      exact Nat.sub_sub_self (Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1).2.le
    · intro n hn
      unfold g
      rw [Nat.sub_sub_self (Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1).2.le, mul_comm]
  have hD : |∑ n ∈ D, g n| ≤ B₃ := by
    calc
      _ ≤ ∑ n ∈ D, |g n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ D, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        unfold g
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (hf _)
      _ ≤ B₃ := by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h₃
  have he : (∑ n ∈ S, g n) = (∑ n ∈ A, g n) + (∑ n ∈ B, g n) + (∑ n ∈ D, g n) := by
    unfold A B D
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : P n <;> by_cases k : P (H-n) <;> simp [h, k]
  change |∑ n ∈ S, g n| ≤ _
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ hB)) hD)
