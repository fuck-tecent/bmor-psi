import Mathlib

open MeasureTheory Set



theorem Conjectures.Goldbach.FixedEvenFourthSieveLayerExactSignedSaving : (by
  classical
  exact ∀ (f F D : ℝ → ℝ) (A : Set ℝ) (h c S : ℝ),
    0 < h → h ≤ c → 2*c < S → Continuous F → AntitoneOn F (Set.Ici 1) →
    (∀ s ≥ 1, 0 ≤ F s) → (∀ s > 2, HasDerivAt (fun x => x*f x) (F (s-1)) s) →
    MeasurableSet A → A ⊆ Set.Icc h c → Measurable D → (∀ x ∈ A, 0 ≤ D x) →
    let k := fun x => F (S/x-1)/x^2
    let k' := fun x => if x ∈ A then F ((S+D x)/x-1)/x^2 else k x
    let G := ∫ x in h..c, (k x - k' x)
    f (S/c)/c = f (S/h)/h - (∫ x in h..c, k x) ∧
    0 ≤ G ∧
    -(f (S/h)/h) + (∫ x in h..c, k' x) = -(f (S/c)/c) - G) := by
  classical
  intro f F D A h c S hh hc hS hF hmono hpos hder hA _ hD hnon k k' G
  have hc0 := hh.trans_le hc
  have hS0 : 0 < S := by linarith
  have hx0 : ∀ x ∈ Icc h c, 0 < x := fun _ hx => hh.trans_le hx.1
  have harg : ∀ x ∈ Icc h c, 2 < S / x := by
    intro x hx
    exact (lt_div_iff₀ (hx0 x hx)).mpr (by linarith [hx.2])
  have hi : IntervalIntegrable k volume h c := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hc]
    have hn : ∀ x ∈ Icc h c, x ≠ 0 := fun x hx => (hx0 x hx).ne'
    exact (hF.comp_continuousOn
      ((continuousOn_const.div continuousOn_id hn).sub continuousOn_const)).div
      (continuousOn_id.pow 2) (fun x hx => pow_ne_zero _ (hn x hx))
  let g := fun x : ℝ => (S/x * f (S/x)) / S
  have hd : ∀ x ∈ uIcc h c, HasDerivAt g (-k x) x := by
    rw [uIcc_of_le hc]
    intro x hx
    have hp := hx0 x hx
    have hq : HasDerivAt (fun y => S/y) ((0*x-S*1)/x^2) x :=
      (hasDerivAt_const x S).div (hasDerivAt_id' x) hp.ne'
    have hd' := ((hder (S/x) (harg x hx)).comp x hq).div_const S
    have he : -k x = F (S/x-1) * ((0*x-S*1)/x^2) / S := by
      dsimp only [k]
      field_simp
      ring
    rw [he]
    exact hd'
  have heq : f (S/c)/c = f (S/h)/h - (∫ x in h..c, k x) := by
    have hi' : IntervalIntegrable (fun x => -k x) volume h c := hi.neg
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi'
    have hg (x : ℝ) (hx : 0 < x) : g x = f (S/x)/x := by
      dsimp only [g]
      field_simp
    rw [intervalIntegral.integral_neg,hg c hc0,hg h hh] at he
    linarith only [he]
  have hle : ∀ x ∈ Icc h c, 0 ≤ k' x ∧ k' x ≤ k x := by
    intro x hx
    have hp := hx0 x hx
    have ht : 1 ≤ S/x-1 := by linarith [harg x hx]
    dsimp only [k']
    split_ifs with ha
    · have hq : S/x - 1 ≤ (S+D x)/x - 1 :=
        by gcongr; exact le_add_of_nonneg_right (hnon x ha)
      exact ⟨div_nonneg (hpos _ (ht.trans hq)) (sq_nonneg _),
        div_le_div_of_nonneg_right (hmono ht (ht.trans hq) hq) (sq_nonneg _)⟩
    · exact ⟨div_nonneg (hpos _ ht) (sq_nonneg _), le_rfl⟩
  have hm : Measurable k' := by
    dsimp only [k',k]
    apply Measurable.ite hA <;> fun_prop
  have hi' : IntervalIntegrable k' volume h c := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hc] at hi ⊢
    apply Integrable.mono' hi hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hle x hx).1]
    exact (hle x hx).2
  refine ⟨heq,intervalIntegral.integral_nonneg hc (fun x hx =>
    sub_nonneg.mpr (hle x hx).2),?_⟩
  dsimp only [G]
  rw [intervalIntegral.integral_sub hi hi']
  linarith only [heq]
