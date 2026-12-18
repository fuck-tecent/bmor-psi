import Mathlib

theorem Conjectures.Goldbach.Gs02MomentCertificate : (by
  classical
  exact
    ∀ (S : Finset ℕ) (A B : ℕ → ℝ), S.Nonempty →
      (∀ i ∈ S, 0 < A i ∧ 0 < B i) →
      let F := fun t : ℝ => ∑ i ∈ S, A i * Real.tanh (B i*t)
      ∀ D s M : ℝ, 0 < D → 0 < s → 0 < M → (∀ i ∈ S, B i ≤ M) →
        D ≤ (1-M^2*s^2/3)*(∑ i ∈ S, A i*B i) →
        ∃ t : ℝ, s ≤ t ∧ D*t = F t) := by
  classical
  intro S A B _ h F D s M hD hs _ hM hbound
  have grow (f : ℝ → ℝ) (hf : Differentiable ℝ f)
      (hd : ∀ x : ℝ, 0 ≤ x → 0 ≤ deriv f x) (x : ℝ) (hx : 0 ≤ x) : f 0 ≤ f x := by
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      hf.continuous.continuousOn hf.differentiableOn
      (fun y hy => hd y (interior_subset hy))
    exact hm (show (0 : ℝ) ≤ 0 from le_rfl) hx hx
  have aux (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x * Real.cosh x - Real.sinh x := by
    have hh := grow (fun y => y * Real.cosh y - Real.sinh y) (by fun_prop)
      (fun y hy => by
        erw [(((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub
          (Real.hasDerivAt_sinh y)).deriv]
        nlinarith [mul_nonneg hy (Real.sinh_nonneg_iff.mpr hy)]) x hx
    simpa using hh
  have cubic (x : ℝ) (hx : 0 ≤ x) : x - x^3/3 ≤ Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos x)]
    have hh := grow (fun y => Real.sinh y - (y - y^3/3) * Real.cosh y) (by fun_prop)
      (fun y hy => by
        have dy := hasDerivAt_id' y
        erw [((Real.hasDerivAt_sinh y).sub ((dy.sub ((dy.pow 3).div_const 3)).mul
          (Real.hasDerivAt_cosh y))).deriv]
        norm_num [Pi.sub_apply, Pi.pow_apply]
        linarith only [mul_nonneg hy (aux y hy),
          mul_nonneg (pow_nonneg hy 3) (Real.sinh_nonneg_iff.mpr hy)]) x hx
    simpa [sub_nonneg] using hh
  have low : D*s ≤ F s := by
    refine (mul_le_mul_of_nonneg_right hbound hs.le).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨ha,hb⟩ := h i hi
    have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le (hM i hi) 2)
      (sq_nonneg s)
    calc
      _ = A i * ((1-M^2*s^2/3)*(B i*s)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ ha.le
        refine le_trans ?_ (cubic _ (mul_pos hb hs).le)
        linarith only [mul_le_mul_of_nonneg_right he (mul_pos hb hs).le]
  let u := max s ((∑ i ∈ S, A i) / D)
  have high : F u ≤ D*u := by
    refine le_trans (b := ∑ i ∈ S, A i) (Finset.sum_le_sum ?_) ?_
    · intro i hi
      exact mul_le_of_le_one_right (h i hi).1.le (Real.tanh_lt_one _).le
    · rw [mul_comm]
      exact (div_le_iff₀ hD).mp (le_max_right _ _)
  have hc : Continuous F := by
    unfold F
    apply continuous_finsetSum
    intro i _
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact continuous_const.mul ((Real.continuous_sinh.comp (continuous_const.mul continuous_id')).div
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id'))
      (fun x => (Real.cosh_pos _).ne'))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show s ≤ u from le_max_left _ _)
    ((continuous_const.mul continuous_id').sub hc).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (D*s - F s) (D*u - F u) from
      ⟨sub_nonpos.mpr low, sub_nonneg.mpr high⟩)
  exact ⟨t,ht.1,sub_eq_zero.mp he⟩
