import Mathlib

/-!
# L2 major/minor threshold coupling

If every even `N ∈ (X/2, X]` carries model mass `M N ≥ c₀ X / log(X)^2`, and the total
squared deviation of the prime-pair count from the model is at most
`C₂ X^(2+δ) / log(X)^4`, then only `(C₂ / c₀^2) X^δ` of the even `N` can have no
prime-pair representation at all: on the exceptional set the deviation is at least
`c₀ X / log(X)^2`, and Markov's inequality finishes.
-/

theorem Conjectures.Goldbach.ExploreExceptionalSetL2MajorMinorThresholdCoupling : (letI := Classical.propDecidable;
∀ (X : ℕ) (c₀ C₂ δ : ℝ) (M : ℕ → ℝ),
  16 ≤ X → 0 < c₀ → 0 ≤ C₂ → 0 < δ → δ < 1 →
  let S_even : Finset ℕ := (Finset.Ioc (X / 2) X).filter (fun N : ℕ => 2 ∣ N);
  let r2 : ℕ → ℝ := fun N => (((Finset.Ico 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ);
  (∀ N ∈ S_even, c₀ * (X : ℝ) / ((Real.log (X : ℝ)) ^ 2) ≤ M N) →
  (∑ N ∈ S_even, (r2 N - M N) ^ 2) ≤
    C₂ * ((X : ℝ) ^ (2 + δ)) / ((Real.log (X : ℝ)) ^ 4) →
  ((S_even.filter (fun N : ℕ => r2 N = 0)).card : ℝ) ≤
    (C₂ / (c₀ ^ 2)) * ((X : ℝ) ^ δ)) := by
  classical
  intro X c₀ C₂ δ M hX hc₀ hC₂ hδ hδ1 S_even r2 hM hL2
  have hX16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < (X : ℝ) := by linarith
  have hlog1 : (1 : ℝ) < (X : ℝ) := by linarith
  have hLpos : 0 < Real.log (X : ℝ) := Real.log_pos hlog1
  have hpoint : ∀ N ∈ S_even, r2 N = 0 →
      (1 : ℝ) ≤ ((Real.log (X : ℝ)) ^ 4 / (c₀ ^ 2 * (X : ℝ) ^ 2)) * (r2 N - M N) ^ 2 := by
    intro N hN hr
    have hMN : c₀ * (X : ℝ) / ((Real.log (X : ℝ)) ^ 2) ≤ M N := hM N hN
    have hg : (c₀ * (X : ℝ) / ((Real.log (X : ℝ)) ^ 2)) ^ 2 ≤ (r2 N - M N) ^ 2 := by
      rw [hr, zero_sub, neg_sq]
      exact pow_le_pow_left₀ (by positivity) hMN 2
    have hkey : ((Real.log (X : ℝ)) ^ 4 / (c₀ ^ 2 * (X : ℝ) ^ 2)) *
        (c₀ * (X : ℝ) / ((Real.log (X : ℝ)) ^ 2)) ^ 2 = 1 := by
      field_simp <;> ring
    calc (1 : ℝ) = ((Real.log (X : ℝ)) ^ 4 / (c₀ ^ 2 * (X : ℝ) ^ 2)) *
          (c₀ * (X : ℝ) / ((Real.log (X : ℝ)) ^ 2)) ^ 2 := hkey.symm
      _ ≤ ((Real.log (X : ℝ)) ^ 4 / (c₀ ^ 2 * (X : ℝ) ^ 2)) * (r2 N - M N) ^ 2 :=
        mul_le_mul_of_nonneg_left hg (by positivity)
  rw [Finset.card_eq_sum_ones]
  push_cast
  refine (Finset.sum_le_sum fun N hN => hpoint N ?_ ?_).trans ?_
  · have h := hN
    simp only [Finset.mem_filter] at h
    exact h.1
  · have h := hN
    simp only [Finset.mem_filter] at h
    exact h.2
  have hstep : (∑ i ∈ S_even.filter (fun N : ℕ => r2 N = 0), (r2 i - M i) ^ 2) ≤
      C₂ * ((X : ℝ) ^ (2 + δ)) / ((Real.log (X : ℝ)) ^ 4) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => sq_nonneg _)).trans hL2
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq ?_
  rw [Real.rpow_add hX0, Real.rpow_two]
  field_simp <;> ring
