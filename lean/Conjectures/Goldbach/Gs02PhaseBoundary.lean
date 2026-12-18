import Mathlib

theorem Conjectures.Goldbach.Gs02PhaseBoundary : (by
  classical
  exact
    ∀ (S : Finset ℕ) (A B : ℕ → ℝ), S.Nonempty →
      (∀ i ∈ S, 0 < A i ∧ 0 < B i) →
      let F := fun t : ℝ => ∑ i ∈ S, A i * Real.tanh (B i*t)
      ∀ D : ℝ, 0 < D → ((∃ t : ℝ, 0 < t ∧ D*t = F t) ↔ D < ∑ i ∈ S, A i*B i)) := by
  intro S A B hS h F D hD
  constructor
  · rintro ⟨t, ht, he⟩
    apply lt_of_mul_lt_mul_right _ ht.le
    rw [he, Finset.sum_mul]
    apply Finset.sum_lt_sum_of_nonempty hS
    intro i hi
    rw [mul_assoc]
    apply mul_lt_mul_of_pos_left _ (h i hi).1
    let x := B i * t
    have hx : 0 < x := mul_pos (h i hi).2 ht
    obtain ⟨c, hc, eq⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hx
      Real.continuous_sinh.continuousOn (fun y _ => Real.hasDerivAt_sinh y)
    rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hx.ne'] at eq
    change Real.tanh x < x
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos x), ← eq, mul_comm x]
    exact mul_lt_mul_of_pos_right (Real.cosh_strictMonoOn hc.1.le hx.le hc.2) hx
  · intro hlt
    have hd : HasDerivAt F (∑ i ∈ S, A i * B i) 0 := by
      unfold F
      apply HasDerivAt.fun_sum
      intro i _
      have hb := (hasDerivAt_id' (0 : ℝ)).const_mul (B i)
      have hs := (Real.hasDerivAt_sinh (B i * 0)).comp 0 hb
      have hc := (Real.hasDerivAt_cosh (B i * 0)).comp 0 hb
      simpa [Function.comp_def, Real.tanh_eq_sinh_div_cosh] using
        ((hs.div hc (Real.cosh_pos _).ne').const_mul (A i))
    obtain ⟨a, ha, hap⟩ := ((hd.tendsto_slope_zero_right.eventually
      (lt_mem_nhds hlt)).and self_mem_nhdsWithin).exists
    have ha0 : 0 < a := hap
    have hf : F 0 = 0 := by simp [F]
    change D < a⁻¹ • (F (0 + a) - F 0) at ha
    rw [zero_add, hf, sub_zero, smul_eq_mul, ← div_eq_inv_mul, lt_div_iff₀ ha0] at ha
    let b := max a ((∑ i ∈ S, A i) / D)
    have hab : a ≤ b := le_max_left _ _
    have hb : F b ≤ D * b := by
      calc
        F b ≤ ∑ i ∈ S, A i := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_of_le_one_right (h i hi).1.le (Real.tanh_lt_one _).le
        _ ≤ D * b := by
          rw [mul_comm, ← div_le_iff₀ hD]
          exact le_max_right _ _
    have cf : Continuous F := by
      unfold F
      apply continuous_finsetSum
      intro i _
      simp only [Real.tanh_eq_sinh_div_cosh]
      exact continuous_const.mul ((Real.continuous_sinh.comp
        (continuous_const.mul continuous_id')).div (Real.continuous_cosh.comp
        (continuous_const.mul continuous_id')) (fun _ => (Real.cosh_pos _).ne'))
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab
      ((continuous_const.mul continuous_id').sub cf).continuousOn
      (show (0 : ℝ) ∈ Set.Icc (D * a - F a) (D * b - F b) from
        ⟨sub_nonpos.mpr ha.le, sub_nonneg.mpr hb⟩)
    exact ⟨t, ha0.trans_le ht.1, sub_eq_zero.mp he⟩
