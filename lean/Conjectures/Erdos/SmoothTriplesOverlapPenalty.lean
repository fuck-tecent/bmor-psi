import Mathlib

private lemma overlapSquare (p q x y v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 1/2 - 2*x ≤ p) (hq : 1/2 - 2*y ≤ q) (hv : -1 ≤ v) :
    (max 0 (3/28 - x - y))^2 ≤ (p*q + v/7)^2 := by
  rcases le_total (3/28 - x - y) 0 with h | h
  · rw [max_eq_left h, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · rw [max_eq_right h]
    have hx' : 0 ≤ 1/2 - 2*x := by linarith
    have hy' : 0 ≤ 1/2 - 2*y := by linarith
    have hm := mul_le_mul hp hq hy' (hx'.trans hp)
    apply pow_le_pow_left₀ h
    linarith only [hm, mul_nonneg hx hy, hv]

theorem Conjectures.Erdos.SmoothTriplesOverlapPenalty : (by
  classical
  exact
    ∀ (H : ℕ) (z x : ℕ → ℝ),
    (∀ i, |z i| ≤ 1/2) → (∀ i, 0 ≤ x i) → (∀ i, 1/2 - 2*x i ≤ z i) →
    let I := Finset.range H
    let U := fun i => z (i+1) * z (i+2)
    let V := fun i => z i + z (i+3)
    let a := fun i => max 0 (3/28 - x (i+1) - x (i+2))
    (4:ℝ)/7 * |∑ i ∈ I, z i * U i| ≤
      (∑ i ∈ I, ((U i)^2 + (V i)^2/49 - (a i)^2)) + 1/14) := by
  intro H z x hz hx hl I U V a
  let B := fun i : ℕ => z i * U i
  let E := fun i : ℕ => (U i)^2 + (V i)^2/49 - (a i)^2
  have hb (i : ℕ) : |B i| ≤ 1/8 := by
    change |z i * (z (i+1) * z (i+2))| ≤ 1/8
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (1/2 : ℝ) * (1/2 * (1/2)) :=
        mul_le_mul (hz i)
          (mul_le_mul (hz (i+1)) (hz (i+2)) (abs_nonneg _) (by norm_num))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
      _ = _ := by norm_num
  have hs : (∑ i ∈ I, U i * V i) = 2 * (∑ i ∈ I, B i) + (B H - B 0) := by
    calc
      _ = ∑ i ∈ I, (2 * B i + (B (i+1) - B i)) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        change z (i+1) * z (i+2) * (z i + z (i+3)) =
          2 * (z i * (z (i+1) * z (i+2))) +
            (z (i+1) * (z (i+2) * z (i+3)) - z i * (z (i+1) * z (i+2)))
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact congrArg (fun t => 2 * (∑ i ∈ I, B i) + t) (Finset.sum_range_sub B H)
  have step (i : ℕ) :
      (2:ℝ)/7 * (U i * V i) ≤ E i ∧ (-2:ℝ)/7 * (U i * V i) ≤ E i := by
    have hv : |V i| ≤ 1 := by
      exact (abs_add_le (z i) (z (i+3))).trans
        ((add_le_add (hz i) (hz (i+3))).trans (by norm_num))
    have hsq (v : ℝ) (h : -1 ≤ v) : (a i)^2 ≤ (U i + v/7)^2 :=
      overlapSquare _ _ _ _ v (hx (i+1)) (hx (i+2)) (hl (i+1)) (hl (i+2)) h
    dsimp only [E]
    constructor
    · linarith only [hsq (-V i) (neg_le_neg (abs_le.mp hv).2)]
    · linarith only [hsq (V i) (abs_le.mp hv).1]
  have h₁ : (2:ℝ)/7 * (∑ i ∈ I, U i * V i) ≤ ∑ i ∈ I, E i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (step i).1
  have h₂ : (-2:ℝ)/7 * (∑ i ∈ I, U i * V i) ≤ ∑ i ∈ I, E i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (step i).2
  change (4:ℝ)/7 * |∑ i ∈ I, B i| ≤ (∑ i ∈ I, E i) + 1/14
  rcases le_total 0 (∑ i ∈ I, B i) with h | h
  · rw [abs_of_nonneg h]
    linarith only [hs, h₁, (abs_le.mp (hb H)).1, (abs_le.mp (hb 0)).2]
  · rw [abs_of_nonpos h]
    linarith only [hs, h₂, (abs_le.mp (hb H)).2, (abs_le.mp (hb 0)).1]
