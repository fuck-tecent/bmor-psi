import Mathlib

open Finset
private lemma offRow (P : Finset ℕ) (a : ℕ → ℝ) :
    (∑ p ∈ P, a p)^2 = (∑ p ∈ P, ∑ q ∈ P.erase p, a p * a q) + ∑ p ∈ P, (a p)^2 := by
  rw [sq, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum, sq]
  exact (sum_erase_add _ (fun q => a p * a q) hp).symm

set_option maxHeartbeats 1000000 in

theorem Conjectures.Goldbach.FixedEvenSignedRowOrderedPairVariance : (by
  classical
  exact ∀ (U : Finset ℕ) (P : ℕ → Finset ℕ) (W B A : ℕ → ℝ)
    (a : ℕ → ℕ → ℝ) (m₀ L E : ℝ), 0 < m₀ → 0 ≤ L →
    let m := fun r : ℕ => ((P r).card : ℝ)
    (∀ r ∈ U, m₀ ≤ m r ∧ 0 ≤ W r ∧ (A r ≠ 0 → W r = 1)) →
    (∀ r ∈ U, ∀ p ∈ P r, |a r p| ≤ L) →
    let F := fun r : ℕ => ∑ p ∈ P r, a r p
    let V := ∑ r ∈ U, W r * m r
    V - E ≤ (∑ r ∈ U, W r * F r) →
    let Q := ∑ r ∈ U, W r / m r *
      (∑ p ∈ P r, ∑ q ∈ (P r).erase p, a r p * a r q)
    let J := ∑ r ∈ U, W r / m r * (∑ p ∈ P r, (a r p)^2)
    let D := ∑ r ∈ U, m r * (A r)^2
    let S := ∑ r ∈ U, A r * (F r - B r)
    let δ := ∑ r ∈ U, |A r| * |B r - m r|
    (max 0 (S-δ))^2 ≤ D * (Q - V + 2*E + J) ∧
    J ≤ L^2 * V / m₀ ∧
    D * (Q - V + 2*E + J) ≤ D * (Q - V + 2*E + L^2 * V / m₀)) := by
  classical
  intro U P W B A a m₀ L E h₀ hL m hm ha F V hV Q J D S δ
  have pos (r) (hr : r ∈ U) : 0 < m r := h₀.trans_le (hm r hr).1
  have hd : 0 ≤ D := sum_nonneg fun r hr => mul_nonneg (pos r hr).le (sq_nonneg _)
  have hj : J ≤ L^2 * V / m₀ := by
    unfold J V
    rw [mul_sum, sum_div]
    refine sum_le_sum fun r hr => ?_
    have hp := pos r hr
    have hw := (hm r hr).2.1
    have hsum : (∑ p ∈ P r, a r p ^ 2) ≤ m r * L^2 := by
      simpa [m] using (sum_le_card_nsmul (P r) (fun p => a r p ^ 2) (L^2)
        (fun p h => by simpa using pow_le_pow_left₀ (abs_nonneg _) (ha r hr p h) 2))
    calc
      _ ≤ W r / m r * (m r * L^2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = W r * L^2 := by field_simp
      _ ≤ _ := by
        rw [le_div_iff₀ h₀]
        nlinarith only [mul_le_mul_of_nonneg_left (hm r hr).1 (mul_nonneg hw (sq_nonneg L))]
  refine ⟨?_, hj, mul_le_mul_of_nonneg_left (add_le_add_right hj _) hd⟩
  let x := fun r => Real.sqrt (m r) * A r
  let y := fun r => Real.sqrt (W r / m r) * (F r - m r)
  have hx : ∑ r ∈ U, x r ^ 2 = D := by
    refine sum_congr rfl fun r hr => ?_
    dsimp only [x]
    rw [mul_pow, Real.sq_sqrt (pos r hr).le]
  have hy : ∑ r ∈ U, y r ^ 2 ≤ Q - V + 2*E + J := by
    have he : (∑ r ∈ U, y r ^ 2) =
        Q + J - 2 * (∑ r ∈ U, W r * F r) + V := by
      unfold Q J V
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun r hr => ?_
      have hp := pos r hr
      have hw := (hm r hr).2.1
      dsimp only [y]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hw hp.le), ← mul_add, ← offRow]
      change W r / m r * (F r - m r)^2 = W r / m r * (F r)^2 - 2 * (W r * F r) + W r * m r
      field_simp
      <;> ring
    linarith only [he, hV]
  have hs : S - δ ≤ ∑ r ∈ U, x r * y r := by
    unfold S δ
    rw [← sum_sub_distrib]
    refine sum_le_sum fun r hr => ?_
    dsimp only [x, y]
    by_cases h : A r = 0
    · simp [h]
    rw [(hm r hr).2.2 h, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one]
    have ht : Real.sqrt (m r) * A r * (1 / Real.sqrt (m r) * (F r - m r)) =
        A r * (F r - m r) := by
      have hp := Real.sqrt_pos.mpr (pos r hr)
      field_simp
    rw [ht, ← abs_mul]
    linarith only [neg_le_abs (A r * (B r - m r))]
  have hc := sum_mul_sq_le_sq_mul_sq U x y
  rw [hx] at hc
  exact (pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg _) (hs.trans (le_abs_self _))) 2).trans
    (by rw [sq_abs]; exact hc.trans (mul_le_mul_of_nonneg_left hy hd))
