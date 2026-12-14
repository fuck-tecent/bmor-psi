import Mathlib

theorem Conjectures.TwinPrimes.SharpThreeTransferClippingCost : (by
  classical
  exact
    let test := fun (n : ℕ) (z d e ε r : ℝ) =>
     ∃ (J E D μ : Fin n → ℝ) (B : Fin n → Fin n → ℝ),
     (∀ i, 0 ≤ J i ∧ 0 ≤ E i ∧ 0 ≤ D i ∧ 0 ≤ μ i) ∧ (∀ i j, 0 ≤ B i j) ∧
     let m := fun f : Fin n → ℝ => ∑ i, μ i*f i
     let b := fun f g : Fin n → ℝ => ∑ i, ∑ j, B i j*f i*g j
     let K := J-E
     let W := K+D
     let g := z+d
     m K=z ∧ m D=d ∧ m E=e ∧ b E E ≤ e ∧ |b K W-z*g| ≤ ε ∧ |b W K-z*g| ≤ ε ∧
     |b W W-g^2| ≤ ε ∧ b J J=r
    ∀ z d e : ℝ, 0 ≤ z → 0 ≤ d → 0 ≤ e → d^2+e ≤ z^2 →
    (∀ (n : ℕ) (ε r : ℝ), 0 ≤ ε → test n z d e ε r → z^2-d^2-e-3*ε ≤ r) ∧
    test 3 z d e 0 (z^2-d^2-e)) := by
  classical
  dsimp only
  intro z d e hz hd he h
  constructor
  · intro n ε r _ ht
    rcases ht with ⟨J, E, D, μ, B, hp, hB, _, _, _, hEE, hKW, hWK, hWW, hJJ⟩
    let b := fun f g : Fin n → ℝ => ∑ i, ∑ j, B i j * f i * g j
    let K := J - E
    let W := K + D
    have key : b K W + b W K - b W W ≤ b J J + b E E := by
      unfold b
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      simp only [W, K, Pi.add_apply, Pi.sub_apply]
      have h₁ := mul_nonneg (mul_nonneg (hB i j) (hp i).1) (hp j).2.1
      have h₂ := mul_nonneg (mul_nonneg (hB i j) (hp i).2.1) (hp j).1
      have h₃ := mul_nonneg (mul_nonneg (hB i j) (hp i).2.2.1) (hp j).2.2.1
      linarith only [h₁, h₂, h₃]
    unfold b W K at key
    linarith only [key, hEE, (abs_le.mp hKW).1, (abs_le.mp hWK).1,
      (abs_le.mp hWW).2, hJJ]
  · have hc : 0 ≤ z ^ 2 - d ^ 2 - e := by linarith
    have hx : 0 ≤ (z + d) * d := mul_nonneg (add_nonneg hz hd) hd
    refine ⟨![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![z + e, e, d],
      ![![z ^ 2 - d ^ 2 - e, 0, (z + d) * d], ![0, e, 0], ![(z + d) * d, 0, 0]],
      ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [add_nonneg hz he, he, hd]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [hc, hx, he]
    · simp [Fin.sum_univ_succ]
      ring_nf
      simp
