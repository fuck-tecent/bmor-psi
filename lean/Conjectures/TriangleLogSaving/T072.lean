import Mathlib

open Set Real

theorem Conjectures.TriangleLogSaving.T072 : (∀ (x1 x2 B2 : ℝ) (Z Z' Z'' : ℝ → ℝ),
  x1 < x2 → 0 ≤ B2 →
  (∀ x ∈ Set.Icc x1 x2, HasDerivAt Z (Z' x) x ∧ HasDerivAt Z' (Z'' x) x) →
  (∀ x ∈ Set.Icc x1 x2, |Z'' x| ≤ B2) →
  Z x1 = 0 → Z x2 = 0 →
  (∀ x ∈ Set.Icc x1 x2, |Z x| ≤ (B2 / 8) * (x2 - x1) ^ 2) ∧
  (B2 = 0 → ∀ x ∈ Set.Icc x1 x2, Z x = 0) ∧
  (0 < B2 → ∀ (A x0 : ℝ), 0 ≤ A → x0 ∈ Set.Icc x1 x2 → 0 < |Z x0| →
    max 0 (Real.log (1 / |Z x0|)) ≤ A →
    Real.sqrt (8 / B2) * Real.exp (-A / 2) ≤ x2 - x1)) := by

  intro a b B Z D E hab hp hd he ha hb
  have h (x : ℝ) (hx : x ∈ Icc a b) : |Z x| ≤ B/8 * (b-a)^2 := by
    obtain ⟨hl,hr⟩ := hx
    rcases hl.eq_or_lt with rfl|hl
    · rw [ha,abs_zero]; positivity
    rcases hr.eq_or_lt with rfl|hr
    · rw [hb,abs_zero]; positivity
    let c := Z x / ((x-a)*(b-x))
    let F := fun t => Z t - c*((t-a)*(b-t))
    let G := fun t => D t - c*(b+a-2*t)
    have hf (t) (ht : t ∈ Icc a b) : HasDerivAt F (G t) t := by
      apply ((hd t ht).1.sub ((((hasDerivAt_id' t).sub_const a).mul
        ((hasDerivAt_id' t).const_sub b)).const_mul c)).congr_deriv
      unfold G
      ring
    have hg (t) (ht : t ∈ Icc a b) : HasDerivAt G (E t + 2*c) t := by
      apply ((hd t ht).2.sub ((((hasDerivAt_id' t).const_mul 2).const_sub (b+a)).const_mul c)).congr_deriv
      ring
    have cf : ContinuousOn F (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
    have cg : ContinuousOn G (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
    have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hr.le
    have hsub' : Icc x b ⊆ Icc a b := Icc_subset_Icc hl.le le_rfl
    have h0 : 0 < (x-a)*(b-x) := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)
    have hc : c*((x-a)*(b-x)) = Z x := div_mul_cancel₀ _ h0.ne'
    have fx : F x = 0 := sub_eq_zero.mpr hc.symm
    obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_zero (f' := G) hl (cf.mono hsub)
      (by rw [fx]; simp [F,ha]) (fun t ht => hf t (hsub (Ioo_subset_Icc_self ht)))
    obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_zero (f' := G) hr (cf.mono hsub')
      (by rw [fx]; simp [F,hb]) (fun t ht => hf t (hsub' (Ioo_subset_Icc_self ht)))
    have hsub'' : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1.le hv.2.le
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_zero (f' := fun t => E t+2*c)
      (hu.2.trans hv.1) (cg.mono hsub'') (hu'.trans hv'.symm)
      (fun t ht => hg t (hsub'' (Ioo_subset_Icc_self ht)))
    have hl' := abs_le.mp (he z (hsub'' (Ioo_subset_Icc_self hz)))
    have hj : |c| ≤ B/2 := by rw [abs_le]; constructor <;> linarith
    rw [← hc,abs_mul,abs_of_pos h0]
    apply (mul_le_mul_of_nonneg_right hj h0.le).trans
    have hz : (x-a)*(b-x) ≤ (b-a)^2/4 := by nlinarith [sq_nonneg (x+x-a-b)]
    linarith [mul_le_mul_of_nonneg_left hz hp]
  refine ⟨h,?_,?_⟩
  · intro hz x hx
    simpa [hz] using h x hx
  · intro hB A x _ hx hx' ht
    have hv := (le_max_right _ _).trans ht
    rw [one_div,log_inv] at hv
    have hl : exp (-A) ≤ |Z x| := by
      rw [← Real.le_log_iff_exp_le hx']
      linarith
    apply le_of_sq_le_sq _ (sub_nonneg.mpr hab.le)
    rw [mul_pow,Real.sq_sqrt (by positivity),sq (exp _),← Real.exp_add,
      show -A/2+-A/2 = -A by ring]
    apply (mul_le_mul_of_nonneg_left (hl.trans (h x hx)) (by positivity : 0 ≤ 8/B)).trans
    exact le_of_eq (by field_simp)