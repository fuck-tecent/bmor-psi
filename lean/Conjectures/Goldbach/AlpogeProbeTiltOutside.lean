import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeTiltOutside : (by
  classical
  exact
    ∀ (N : ℕ) (w : ℕ → ℝ), (∀ x, 0 ≤ w x) →
    let S := Finset.range (N+1)
    let c : ℕ → ℝ := fun x => w x*w (N-x)
    let M : ℕ → ℝ := fun j => ∑ x ∈ S, c x*(2*(x:ℝ)-N)^j
    (∀ h : ℕ, M 2 ≤ (h:ℝ)^2*M 0 + (N:ℝ)^2 * ∑ x ∈ S, if h < |2*(x:ℝ)-N| then c x else 0)) := by
  classical
  intro N w hw
  dsimp only
  intro h
  let t : ℕ → ℝ := fun x => 2 * (x : ℝ) - (N : ℝ)
  have hpoint : ∀ x ∈ Finset.range (N + 1),
      w x * w (N - x) * (t x) ^ 2 ≤
        (h : ℝ) ^ 2 * (w x * w (N - x)) +
          (N : ℝ) ^ 2 * (if h < |t x| then w x * w (N - x) else 0) := by
    intro x hx
    have hxle : x ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
    have hxleR : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hxle
    have hxnonneg : (0 : ℝ) ≤ (x : ℝ) := by positivity
    have ht_abs_le : |t x| ≤ (N : ℝ) := by
      rw [abs_le]
      constructor
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
    have ht_sq_le : (t x) ^ 2 ≤ (N : ℝ) ^ 2 := by
      have h1 : 0 ≤ (N : ℝ) - t x := by
        have := (abs_le.mp ht_abs_le).2
        linarith
      have h2 : 0 ≤ (N : ℝ) + t x := by
        have := (abs_le.mp ht_abs_le).1
        linarith
      have hprod : 0 ≤ ((N : ℝ) - t x) * ((N : ℝ) + t x) :=
        mul_nonneg h1 h2
      nlinarith
    have hc : 0 ≤ w x * w (N - x) := mul_nonneg (hw x) (hw (N - x))
    by_cases hlt : h < |t x|
    · rw [if_pos hlt]
      have hmul : w x * w (N - x) * (t x) ^ 2 ≤
          w x * w (N - x) * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left ht_sq_le hc
      nlinarith
    · rw [if_neg hlt]
      have hle : |t x| ≤ (h : ℝ) := le_of_not_gt hlt
      have ht_sq_le_h : (t x) ^ 2 ≤ (h : ℝ) ^ 2 := by
        have h1 : 0 ≤ (h : ℝ) - t x := by
          have := (abs_le.mp hle).2
          linarith
        have h2 : 0 ≤ (h : ℝ) + t x := by
          have := (abs_le.mp hle).1
          linarith
        have hprod : 0 ≤ ((h : ℝ) - t x) * ((h : ℝ) + t x) :=
          mul_nonneg h1 h2
        nlinarith
      have hmul : w x * w (N - x) * (t x) ^ 2 ≤
          w x * w (N - x) * (h : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left ht_sq_le_h hc
      nlinarith
  have hsum :
      (∑ x ∈ Finset.range (N + 1), w x * w (N - x) * (t x) ^ 2) ≤
        ∑ x ∈ Finset.range (N + 1),
          ((h : ℝ) ^ 2 * (w x * w (N - x)) +
            (N : ℝ) ^ 2 * (if h < |t x| then w x * w (N - x) else 0)) := by
    exact Finset.sum_le_sum hpoint
  have hsplit :
      (∑ x ∈ Finset.range (N + 1),
          ((h : ℝ) ^ 2 * (w x * w (N - x)) +
            (N : ℝ) ^ 2 * (if h < |t x| then w x * w (N - x) else 0))) =
        (h : ℝ) ^ 2 * (∑ x ∈ Finset.range (N + 1), w x * w (N - x)) +
          (N : ℝ) ^ 2 *
            (∑ x ∈ Finset.range (N + 1),
              if h < |t x| then w x * w (N - x) else 0) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  calc
    (∑ x ∈ Finset.range (N + 1), w x * w (N - x) * (2 * (x : ℝ) - (N : ℝ)) ^ 2)
        = ∑ x ∈ Finset.range (N + 1), w x * w (N - x) * (t x) ^ 2 := by
          rfl
    _ ≤ ∑ x ∈ Finset.range (N + 1),
          ((h : ℝ) ^ 2 * (w x * w (N - x)) +
            (N : ℝ) ^ 2 * (if h < |t x| then w x * w (N - x) else 0)) := hsum
    _ = (h : ℝ) ^ 2 * (∑ x ∈ Finset.range (N + 1), w x * w (N - x)) +
          (N : ℝ) ^ 2 *
            (∑ x ∈ Finset.range (N + 1),
              if h < |t x| then w x * w (N - x) else 0) := hsplit
    _ = (h : ℝ) ^ 2 * (∑ x ∈ Finset.range (N + 1), w x * w (N - x) * (2 * (x : ℝ) - (N : ℝ)) ^ 0) +
          (N : ℝ) ^ 2 *
            (∑ x ∈ Finset.range (N + 1),
              if h < |2 * (x : ℝ) - (N : ℝ)| then w x * w (N - x) else 0) := by
          simp [t]