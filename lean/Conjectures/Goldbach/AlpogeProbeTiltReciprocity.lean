import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeTiltReciprocity : (by
  classical
  exact
    ∀ (N : ℕ) (w : ℕ → ℝ), (∀ x, 0 ≤ w x) →
    let S := Finset.range (N+1)
    let c : ℕ → ℝ := fun x => w x*w (N-x)
    let Z : ℝ → ℝ := fun t => ∑ x ∈ S, c x*t^x
    (∀ t : ℝ, t ≠ 0 → t^N * Z (1/t) = Z t)) := by
  classical
  dsimp only
  intro N w _ t ht
  let S := Finset.range (N + 1)
  let c : ℕ → ℝ := fun x => w x * w (N - x)
  have hc_sym : ∀ x ≤ N, c (N - x) = c x := by
    intro x hx
    dsimp only [c]
    rw [Nat.sub_sub_self hx, mul_comm]
  rw [Finset.mul_sum]
  conv_lhs => rw [← Finset.sum_range_reflect (fun x => t ^ N * (c x * (1 / t) ^ x)) (N + 1)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hle : x ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  have hsub : N + 1 - 1 - x = N - x := by omega
  rw [hsub, hc_sym x hle, one_div, inv_pow]
  have hpow : t ^ N * (t ^ (N - x))⁻¹ = t ^ x := by
    have h1 : t ^ N = t ^ x * t ^ (N - x) := by rw [← pow_add, Nat.add_sub_of_le hle]
    rw [h1, mul_inv_cancel_right₀ (pow_ne_zero _ ht)]
  linear_combination c x * hpow
