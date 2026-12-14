import Mathlib

private theorem crt_one_factor (z : ℝ) (hz : 2 < z) (a b : Bool) :
    (if a then (if b then (0:ℝ) else 1 / z)
      else (if b then 1 / z else (z - 2) / z)) ≤
    ((z - 1)^2 / (z * (z - 2))) *
    (if a then 1 / (z - 1) else 1 - 1 / (z - 1)) *
    (if b then 1 / (z - 1) else 1 - 1 / (z - 1)) := by
  have h0 : 0 < z := by linarith
  have h1 : 0 < z - 1 := by linarith
  have h2 : 0 < z - 2 := by linarith
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals first | positivity | (apply le_of_eq; field_simp; ring)

theorem Conjectures.Goldbach.FixedEvenRoughCrtSquareLift : (by
  classical
  exact ∀ (P : Finset ℕ) (l : P) (j : ℕ)
    (U V : (P → Bool) → ℝ), (∀ p ∈ P, Nat.Prime p ∧ 2 < p) →
    (j = 1 ∨ j = 2) → (∀ x, 0 ≤ U x ∧ 0 ≤ V x) →
    let z : P → ℝ := fun p => (p.val : ℝ)
    let g := fun p => 1 / (z p - 1)
    let prob := fun x : P → Bool => ∏ p : P, (if x p then g p else 1 - g p)
    let pair := fun (x y : P → Bool) => ∏ p : P,
      (if x p then (if y p then 0 else 1 / z p)
       else (if y p then 1 / z p else (z p - 2) / z p))
    let Q := (∑ x : P → Bool, (if x l then prob x * U x else 0)) / g l
    let R := ∑ y : P → Bool, prob y * V y
    let K := ∏ p : P, (z p - 1)^2 / (z p * (z p - 2))
    (∑ x : P → Bool, ∑ y : P → Bool,
      (if x l then pair x y * U x * V y / (z l)^(j-1) else 0)) ≤
      K * (g l / (z l)^(j-1)) * Q * R) := by
  intro P l j U V hP _ hj
  intro z g prob pair Q R K
  have hz (p : P) : 2 < z p := by
    dsimp [z]
    exact_mod_cast (hP p p.property).2
  have hg : 0 < g l := div_pos one_pos (by linarith [hz l])
  have hd : 0 < z l ^ (j-1) := pow_pos (by linarith [hz l]) _
  have hp (x y : P → Bool) : pair x y ≤ K * prob x * prob y := by
    dsimp only [K, prob, pair, g]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro p _
      have h0 : 0 < z p := by linarith [hz p]
      have h2 : 0 < z p - 2 := by linarith [hz p]
      split_ifs <;> positivity
    · intro p _
      exact crt_one_factor (z p) (hz p) (x p) (y p)
  calc
    _ ≤ ∑ x : P → Bool, ∑ y : P → Bool,
          K / (z l)^(j-1) * (if x l then prob x * U x else 0) * (prob y * V y) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      split_ifs
      · apply le_trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hp x y) (hj x).1) (hj y).2) hd.le)
        exact le_of_eq (by ring)
      · simp
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [R, Q]
      field_simp
      <;> ring
