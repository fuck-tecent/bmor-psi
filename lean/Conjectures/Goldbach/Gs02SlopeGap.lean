import Mathlib

theorem Conjectures.Goldbach.Gs02SlopeGap : (by
  classical
  exact
    ∀ (S : Finset ℕ) (A B : ℕ → ℝ), S.Nonempty →
      (∀ i ∈ S, 0 < A i ∧ 0 < B i) →
      let F := fun t : ℝ => ∑ i ∈ S, A i * Real.tanh (B i*t)
      ∀ t : ℝ, 0 < t → ∃ L : ℝ, HasDerivAt F L t ∧ 0 < L ∧ t*L < F t) := by
  intro S A B hS h F t ht
  have hd (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
    have hh := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x)
      (Real.cosh_pos x).ne'
    rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq] at hh
    simpa only [← Real.tanh_eq_sinh_div_cosh] using hh
  refine ⟨∑ i ∈ S, A i * (1 / Real.cosh (B i*t) ^ 2 * B i), ?_, ?_, ?_⟩
  · refine HasDerivAt.fun_sum (A := fun i u => A i * Real.tanh (B i*u)) ?_
    intro i _
    have hb : HasDerivAt (fun u : ℝ => B i*u) (B i) t := by
      simpa using (hasDerivAt_id' t).const_mul (B i)
    exact ((hd (B i*t)).comp t hb).const_mul (A i)
  · refine Finset.sum_pos (fun i hi => ?_) hS
    exact mul_pos (h i hi).1 (mul_pos (div_pos one_pos
      (pow_pos (Real.cosh_pos _) 2)) (h i hi).2)
  · unfold F
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty hS (fun i hi => ?_)
    have hx := mul_pos (h i hi).2 ht
    have hs := Real.self_lt_sinh_iff.mpr (mul_pos zero_lt_two hx)
    rw [Real.sinh_two_mul] at hs
    rw [mul_left_comm t, Real.tanh_eq_sinh_div_cosh]
    apply mul_lt_mul_of_pos_left _ (h i hi).1
    have hc := Real.cosh_pos (B i*t)
    field_simp
    rw [mul_comm (B i) t] at hs
    linarith only [hs]
