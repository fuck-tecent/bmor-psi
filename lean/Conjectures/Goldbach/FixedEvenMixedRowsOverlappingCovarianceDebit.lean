import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.FixedEvenMixedRowsOverlappingCovarianceDebit : (by
  classical
  exact ∀ (n k : ℕ) (w r y : Fin n → ℝ) (f : Fin k → Fin n → ℝ)
    (C R ε : ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → 0 ≤ R → 0 ≤ ε →
    let E := fun g : Fin n → ℝ => ∑ i, w i * g i
    let m := E r
    let z := fun j i => f j i - E (f j)
    let b := fun j => E (fun i => (r i-m)*z j i)
    let d := fun j => ∑ h, |E (fun i => z j i*z h i)|
    E (fun i => (r i)^2) ≤ R^2 → E (fun i => (r i+y i-C)^2) ≤ ε^2 →
    E (fun i => r i*y i) + (∑ j, (b j)^2 / d j) ≤ m*(C-m) + R*ε) := by
  classical
  intro n k w r y f C R ε hw hsum hR hε E m z b d hr he
  let B := fun x t : Fin n → ℝ => E (fun i => x i * t i)
  have sym (x t : Fin n → ℝ) : B x t = B t x := by
    unfold B
    simp only [mul_comm (x _) (t _)]
  have cs (x t : Fin n → ℝ) :
      B x t ^ 2 ≤ E (fun i => x i ^ 2) * E (fun i => t i ^ 2) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    · exact fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    · intro i _
      exact le_of_eq (by ring)
  let u := fun i => r i - m
  let a := fun j => b j / d j
  let v := fun i => ∑ j, a j * z j i
  have expand (x : Fin n → ℝ) : B x v = ∑ j, a j * B x (z j) := by
    dsimp only [B, E, v]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  let D := ∑ j, b j ^ 2 / d j
  have huv : B u v = D := by
    rw [expand]
    apply Finset.sum_congr rfl
    intro j _
    change b j / d j * b j = b j ^ 2 / d j
    ring
  let T := fun j h => a j ^ 2 * |B (z j) (z h)|
  have ht : (∑ j, ∑ h, T j h) = D := by
    apply Finset.sum_congr rfl
    intro j _
    unfold T
    rw [← Finset.mul_sum]
    change (b j / d j) ^ 2 * d j = b j ^ 2 / d j
    by_cases hd : d j = 0
    · simp [hd]
    · field_simp
  have hpair (j h : Fin k) :
      2 * (a j * (a h * B (z j) (z h))) ≤ T j h + T h j := by
    unfold T
    rw [sym (z h) (z j)]
    calc
      _ ≤ |2 * (a j * (a h * B (z j) (z h)))| := le_abs_self _
      _ = 2 * |a j| * |a h| * |B (z j) (z h)| := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        ring
      _ ≤ (|a j| ^ 2 + |a h| ^ 2) * |B (z j) (z h)| :=
        mul_le_mul_of_nonneg_right (two_mul_le_add_sq _ _) (abs_nonneg _)
      _ = _ := by rw [sq_abs, sq_abs, add_mul]
  have hv : E (fun i => v i ^ 2) ≤ D := by
    have hvv : B v v = ∑ j, ∑ h, a j * (a h * B (z j) (z h)) := by
      rw [expand]
      apply Finset.sum_congr rfl
      intro j _
      rw [sym v, expand, Finset.mul_sum]
    have hbound : 2 * B v v ≤ D + D := by
      rw [hvv]
      simp only [Finset.mul_sum]
      calc
        _ ≤ ∑ j, ∑ h, (T j h + T h j) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun h _ => hpair j h
        _ = D + D := by
          simp only [Finset.sum_add_distrib]
          rw [ht, Finset.sum_comm, ht]
    have hvv' : E (fun i => v i ^ 2) = B v v := by simp only [sq, B]
    rw [hvv']
    linarith only [hbound]
  have debit : D ≤ E (fun i => u i ^ 2) := by
    have hu : 0 ≤ E (fun i => u i ^ 2) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    have h := (cs u v).trans (mul_le_mul_of_nonneg_left hv hu)
    rw [huv, sq] at h
    by_cases hp : 0 < D
    · exact le_of_mul_le_mul_right h hp
    · exact (le_of_not_gt hp).trans hu
  let t := fun i => r i + y i - C
  have err : B r t ≤ R * ε := by
    apply le_of_sq_le_sq _ (mul_nonneg hR hε)
    rw [mul_pow]
    exact (cs r t).trans (mul_le_mul hr he
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (sq_nonneg _))
  have ident : E (fun i => r i * y i) + E (fun i => u i ^ 2) =
      B r t + (C - 2 * m) * E r + m ^ 2 * (∑ i, w i) := by
    dsimp only [B, E, t, u]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, show E r = m from rfl] at ident
  change E (fun i => r i * y i) + D ≤ m * (C - m) + R * ε
  linarith only [debit, err, ident]
