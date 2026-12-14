import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeTiltOdd : (by
  classical
  exact
    ∀ (N : ℕ) (w : ℕ → ℝ), (∀ x, 0 ≤ w x) →
    let S := Finset.range (N+1)
    let c : ℕ → ℝ := fun x => w x*w (N-x)
    let M : ℕ → ℝ := fun j => ∑ x ∈ S, c x*(2*(x:ℝ)-N)^j
    (∀ j : ℕ, M (2*j+1) = 0)) := by
  classical
  dsimp only
  intro N w _ j
  let S := Finset.range (N + 1)
  let c : ℕ → ℝ := fun x => w x * w (N - x)
  have hc_sym : ∀ x ≤ N, c (N - x) = c x := by
    intro x hx
    dsimp only [c]
    rw [Nat.sub_sub_self hx, mul_comm]
  have hrefl : ∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ (2 * j + 1) =
      -(∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ (2 * j + 1)) := by
    conv_lhs => rw [← Finset.sum_range_reflect (fun x => c x * (2 * (x : ℝ) - (N : ℝ)) ^ (2 * j + 1)) (N + 1)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hle : x ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hsub : N + 1 - 1 - x = N - x := by omega
    rw [hsub, hc_sym x hle, Nat.cast_sub hle]
    have hneg : 2 * ((N : ℝ) - (x : ℝ)) - (N : ℝ) = -(2 * (x : ℝ) - (N : ℝ)) := by ring
    rw [hneg, Odd.neg_pow ⟨j, rfl⟩]
    ring
  linarith
