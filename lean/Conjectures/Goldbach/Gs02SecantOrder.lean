import Mathlib

theorem Conjectures.Goldbach.Gs02SecantOrder : (by
  classical
  exact
    ∀ (S : Finset ℕ) (A B : ℕ → ℝ), S.Nonempty →
      (∀ i ∈ S, 0 < A i ∧ 0 < B i) →
      let F := fun t : ℝ => ∑ i ∈ S, A i * Real.tanh (B i*t)
      StrictAntiOn (fun t : ℝ => F t/t) (Set.Ioi 0)) := by
  have h : StrictAntiOn (fun x : ℝ => Real.tanh x / x) (Set.Ioi 0) := by
    simp only [Real.tanh_eq_sinh_div_cosh, div_div]
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    · exact (Real.continuous_sinh.continuousOn.div
        (Real.continuous_cosh.mul continuous_id').continuousOn
        (fun x hx => mul_ne_zero (Real.cosh_pos x).ne' (ne_of_gt hx)))
    intro x hx
    have xp : 0 < x := interior_subset hx
    have p := mul_pos (Real.cosh_pos x) xp
    rw [((Real.hasDerivAt_sinh x).fun_div
      ((Real.hasDerivAt_cosh x).fun_mul (hasDerivAt_id' x)) p.ne').deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos p)
    have q := Real.self_lt_sinh_iff.mpr (show 0 < 2 * x by positivity)
    rw [Real.sinh_two_mul] at q
    linarith only [q, congrArg (fun a : ℝ => a * x) (Real.cosh_sq_sub_sinh_sq x)]
  intro S A B hs hab
  dsimp only
  intro x hx y hy hxy
  dsimp only
  rw [Finset.sum_div, Finset.sum_div]
  apply Finset.sum_lt_sum_of_nonempty hs
  intro i hi
  obtain ⟨ha, hb⟩ := hab i hi
  have r := h (show B i * x ∈ Set.Ioi 0 from mul_pos hb hx)
    (show B i * y ∈ Set.Ioi 0 from mul_pos hb hy) (mul_lt_mul_of_pos_left hxy hb)
  have e (t : ℝ) : A i * Real.tanh (B i * t) / t =
      A i * B i * (Real.tanh (B i * t) / (B i * t)) := by
    rw [← mul_div_assoc, mul_right_comm, mul_comm (B i) t, mul_div_mul_right _ _ hb.ne']
  rw [e, e]
  exact mul_lt_mul_of_pos_left r (mul_pos ha hb)
