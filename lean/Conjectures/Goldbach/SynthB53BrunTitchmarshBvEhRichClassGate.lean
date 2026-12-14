import Mathlib

theorem Conjectures.Goldbach.SynthB53BrunTitchmarshBvEhRichClassGate : (letI := Classical.propDecidable;
∀ {α : Type} (x phi_q c0 : ℝ) (R : Finset α) (pi : α → ℝ),
  1 < x → 0 < c0 → c0 ≤ 1 →
  let q : ℝ := x ^ ((1 : ℝ) / 2)
  c0 * q ≤ phi_q → 4 / c0 < Real.log x →
  R.Nonempty →
  let pi_bar : ℝ := R.sum pi / (R.card : ℝ)
  0 < pi_bar → (∀ a ∈ R, pi a ≤ 4 * pi_bar) →
  let BT : ℝ := 2 * x / (phi_q * Real.log (x / q))
  let M : ℝ := x / (phi_q * Real.log x)
  let R_rich : Finset α := R.filter (fun a => (1 / 2 : ℝ) * pi_bar ≤ pi a)
  (BT / M = 4) ∧
  (BT < x / q) ∧
  (((1 : ℝ) / 7) * (R.card : ℝ) ≤ (R_rich.card : ℝ))) := by
  classical
  intro α x p c R f hx hc _
  dsimp only
  intro hcp hlog hR hm hf
  let q := x ^ ((1 : ℝ)/2)
  let m := R.sum f / (R.card : ℝ)
  have x0 : 0 < x := by linarith
  have q0 : 0 < q := Real.rpow_pos_of_pos x0 _
  have p0 : 0 < p := lt_of_lt_of_le (mul_pos hc q0) hcp
  have l0 := Real.log_pos hx
  have hl : Real.log (x / q) = Real.log x / 2 := by
    rw [Real.log_div x0.ne' q0.ne']
    unfold q
    rw [Real.log_rpow x0]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hl]
    field_simp
    <;> ring
  · rw [hl]
    have h1 := (div_lt_iff₀ hc).mp hlog
    have h2 : 4 * q < p * Real.log x := by
      nlinarith only [mul_lt_mul_of_pos_right h1 q0, mul_le_mul_of_nonneg_right hcp l0.le]
    rw [div_lt_div_iff₀ (by positivity) q0]
    nlinarith only [mul_lt_mul_of_pos_left h2 x0]
  · let P := fun a => (1/2:ℝ)*m ≤ f a
    have hn : (R.card : ℝ) ≠ 0 := by exact_mod_cast hR.card_pos.ne'
    have hs : R.sum f = (R.card:ℝ)*m := by
      unfold m
      field_simp
    have le : R.sum f ≤ R.sum (fun a => m/2 + (if P a then 7*m/2 else 0)) := by
      refine Finset.sum_le_sum fun a ha => ?_
      by_cases h : P a
      · rw [if_pos h]
        have h4 : f a ≤ 4*m := hf a ha
        linarith
      · rw [if_neg h]
        have h1 : ¬ (1/2:ℝ)*m ≤ f a := h
        linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hs] at le
    change (1/7:ℝ) * R.card ≤ ((R.filter P).card : ℝ)
    apply le_of_mul_le_mul_right _ (show 0 < m from hm)
    linarith only [le]
