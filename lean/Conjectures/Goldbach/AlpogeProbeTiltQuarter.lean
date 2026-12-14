import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeTiltQuarter : (by
  classical
  exact
    ∀ (N : ℕ) (w : ℕ → ℝ), (∀ x, 0 ≤ w x) →
    let S := Finset.range (N+1)
    let c : ℕ → ℝ := fun x => w x*w (N-x)
    let M : ℕ → ℝ := fun j => ∑ x ∈ S, c x*(2*(x:ℝ)-N)^j
    (N % 4 = 2 → (∀ x ∈ S, Odd x → c x = 0) → (∑ x ∈ S, c x*(-1:ℝ)^(x/2)) = 0)) := by
  classical
  dsimp only
  intro N w _ hN4 hodd
  let S := Finset.range (N + 1)
  let c : ℕ → ℝ := fun x => w x * w (N - x)
  have hc_sym : ∀ x ≤ N, c (N - x) = c x := by
    intro x hx
    dsimp only [c]
    rw [Nat.sub_sub_self hx, mul_comm]
  have hrefl : ∑ x ∈ S, c x * (-1 : ℝ) ^ (x / 2) =
      -(∑ x ∈ S, c x * (-1 : ℝ) ^ (x / 2)) := by
    conv_lhs => rw [← Finset.sum_range_reflect (fun x => c x * (-1 : ℝ) ^ (x / 2)) (N + 1)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hle : x ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hsub : N + 1 - 1 - x = N - x := by omega
    rw [hsub, hc_sym x hle]
    by_cases hpar : Odd x
    · have hcx0 : c x = 0 := hodd x hx hpar
      rw [hcx0]; ring
    · have hev : x % 2 = 0 := by
        rw [Nat.not_odd_iff_even] at hpar
        exact Nat.even_iff.mp hpar
      have hpow : (-1 : ℝ) ^ ((N - x) / 2) = -((-1 : ℝ) ^ (x / 2)) := by
        rcases Nat.even_or_odd (x / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hodd2 : Odd ((N - x) / 2) := by
            rw [Nat.odd_iff]; omega
          rw [hodd2.neg_one_pow, (show Even (x / 2) from ⟨k, hk⟩).neg_one_pow]
        · have hev2 : Even ((N - x) / 2) := by
            rw [Nat.even_iff]; omega
          rw [hev2.neg_one_pow, (show Odd (x / 2) from ⟨k, hk⟩).neg_one_pow]
          ring
      rw [hpow]; ring
  linarith
