import Mathlib

open MeasureTheory Set

private theorem interval_indicator_eq_setIntegral {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {A : Set ℝ} (hA : MeasurableSet A) (hsub : A ⊆ Icc 0 1) (g : ℝ → V) :
    (∫ x in (0 : ℝ)..1, A.indicator g x) = ∫ x in A, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator hA, inter_eq_right.mpr hsub]

private theorem minor_arc_bessel (S : ℝ → ℂ) (hS : Continuous S)
    {A : Set ℝ} (hA : MeasurableSet A) (hsub : A ⊆ Icc 0 1) (E : Finset ℤ) :
    (∑ k ∈ E, ‖∫ x in A, S x ^ 2 *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))‖ ^ 2)
      ≤ ∫ x in A, ‖S x‖ ^ 4 := by
  classical
  let f := A.indicator (fun x => S x ^ 2)
  have hc : Continuous (fun x => S x ^ 2) := hS.pow 2
  have hm : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    apply MemLp.indicator hA.nullMeasurableSet
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    exact ((hc.norm.pow 2).intervalIntegrable (μ := volume) 0 1).1
  have hcoef (k : ℤ) : fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) f k =
      ∫ x in A, S x ^ 2 *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) := by
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul,
      ← interval_indicator_eq_setIntegral hA hsub]
    apply intervalIntegral.integral_congr
    intro x _
    by_cases hx : x ∈ A
    · simp only [f, indicator_of_mem hx, smul_eq_mul, fourier_coe_apply,
        Complex.ofReal_one, div_one, Int.cast_neg]
      rw [mul_comm]
      congr 2
      ring
    · simp [f, hx]
  have henergy : (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) = ∫ x in A, ‖S x‖ ^ 4 := by
    rw [← interval_indicator_eq_setIntegral hA hsub]
    apply intervalIntegral.integral_congr
    intro x _
    by_cases hx : x ∈ A
    · simp only [f, indicator_of_mem hx, norm_pow, ← pow_mul]
    · simp [f, hx]
  have hb := sum_le_hasSum E (fun i _ => sq_nonneg ‖fourierCoeffOn zero_lt_one f i‖)
    (hasSum_sq_fourierCoeffOn zero_lt_one hm)
  simpa only [hcoef, sub_zero, inv_one, one_smul, henergy] using hb

theorem Conjectures.Goldbach.ExploreMinorArcL4FourierBesselTransfer : (letI := Classical.propDecidable;
∀ (X : ℕ) (w : ℕ → ℝ) (m_arcs : Set ℝ) (E : Finset ℤ),
  1 ≤ X →
  MeasurableSet m_arcs →
  m_arcs ⊆ Set.Icc (0 : ℝ) 1 →
  let S_w : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 X,
      ((w n : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
  let R_min : ℤ → ℂ := fun k =>
    MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
      (fun α : ℝ =>
        ((S_w α) ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)));
  (∑ k ∈ E, ‖R_min k‖ ^ 2) ≤
    MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
      (fun α : ℝ => ‖S_w α‖ ^ 4)) := by
  intro X w A E _ hA hsub S R
  apply minor_arc_bessel S _ hA hsub E
  dsimp [S]
  fun_prop

