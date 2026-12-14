import Mathlib

lemma granPoint (A D t : ℝ) (Z : ℂ) (hD : 0 ≤ D) (ht : 0 < t) (hZ : ‖Z‖ ≤ D) :
    A^2 ≤ (D+t)*D + (1+D/t)*‖(A:ℂ)-Z‖^2 := by
  have bound : |A| ≤ ‖(A:ℂ)-Z‖ + D := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    exact (norm_le_norm_sub_add (A:ℂ) Z).trans (add_le_add_right hZ _)
  calc
    A^2 = |A|^2 := (sq_abs _).symm
    _ ≤ (‖(A:ℂ)-Z‖ + D)^2 := pow_le_pow_left₀ (abs_nonneg _) bound 2
    _ ≤ _ := by
      have u := mul_nonneg hD (sq_nonneg (‖(A:ℂ)-Z‖-t))
      field_simp
      nlinarith


theorem Conjectures.Goldbach.GranvilleVarianceComparison : (by
  classical
  exact ∀ (X D b e : ℝ) (A : ℝ → ℝ) (Z : ℝ → ℂ),
    0 < X → 0 ≤ D → 0 ≤ b → 0 ≤ e →
    IntervalIntegrable A MeasureTheory.volume X (2 * X) →
    IntervalIntegrable (fun z : ℝ => A z ^ 2) MeasureTheory.volume X (2 * X) →
    IntervalIntegrable (fun z : ℝ => ‖(A z : ℂ) - Z z‖ ^ 2)
      MeasureTheory.volume X (2 * X) →
    (∀ᵐ z ∂(MeasureTheory.volume.restrict (Set.Icc X (2 * X))), ‖Z z‖ ≤ D) →
    (1 / X) * intervalIntegral (fun z : ℝ => ‖(A z : ℂ) - Z z‖ ^ 2)
      X (2 * X) MeasureTheory.volume ≤ b →
    |(1 / X) * intervalIntegral A X (2 * X) MeasureTheory.volume - D| ≤ e →
    (1 / X) * intervalIntegral (fun z : ℝ => (A z - D) ^ 2)
      X (2 * X) MeasureTheory.volume ≤ 2 * D * Real.sqrt b + b + 2 * D * e) := by
  intro X D b e A Z hX hD hb _ iA iS iE hZ hE hA
  have c (r : ℝ) : (1 / X) * ((2 * X - X) * r) = r := by
    field_simp
    ring
  have bound (t : ℝ) (ht : 0 < t) :
      (1 / X) * intervalIntegral (fun z => A z ^ 2) X (2 * X) MeasureTheory.volume ≤
        (D+t)*D+(1+D/t)*b := by
    have h := intervalIntegral.integral_mono_ae_restrict (by linarith : X ≤ 2*X) iS
      ((intervalIntegrable_const (c:=(D+t)*D)).add (iE.const_mul (1+D/t)))
      (hZ.mono (fun z hz => granPoint (A z) D t (Z z) hD ht hz))
    change _ ≤ intervalIntegral (fun z => (D+t)*D + (1+D/t)*‖(A z:ℂ)-Z z‖^2)
      X (2*X) MeasureTheory.volume at h
    rw [intervalIntegral.integral_add intervalIntegrable_const (iE.const_mul _),
      intervalIntegral.integral_const_mul (1+D/t),intervalIntegral.integral_const,smul_eq_mul] at h
    have v := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/X)
    rw [mul_add,c,mul_left_comm (1/X)] at v
    exact v.trans (add_le_add_right (mul_le_mul_of_nonneg_left hE (by positivity)) _)
  have second : (1 / X) * intervalIntegral (fun z => A z ^ 2) X (2 * X) MeasureTheory.volume ≤
      D^2 + 2*D*Real.sqrt b + b := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    let t := Real.sqrt b + δ/(D+1)
    have ht : 0 < t := by unfold t;positivity
    apply (bound t ht).trans
    have hq : b/t ≤ Real.sqrt b := by
      rw [div_le_iff₀ ht]
      unfold t
      nlinarith [Real.sq_sqrt hb,mul_nonneg (Real.sqrt_nonneg b)
        (show 0 ≤ δ/(D+1) by positivity)]
    have hr : D*(δ/(D+1)) ≤ δ := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < D+1)]
      nlinarith
    rw [add_mul (1:ℝ),one_mul,div_mul_eq_mul_div, mul_div_assoc]
    have hd := mul_le_mul_of_nonneg_left hq hD
    unfold t at *
    linarith
  have eq : (fun z => (A z-D)^2) = (fun z => (A z^2 - (2*D)*A z)+D^2) := by
    funext z;ring
  rw [eq,intervalIntegral.integral_add (iS.sub (iA.const_mul (2*D))) intervalIntegrable_const,
    intervalIntegral.integral_sub iS (iA.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,mul_add,c,mul_sub,mul_left_comm (1/X) (2*D)]
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp hA).1 hD]
