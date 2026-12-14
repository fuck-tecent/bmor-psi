import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.ZetaBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/- Derived from PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
-/
section
open Complex Real Filter Set Finset MeasureTheory
open scoped Topology
namespace RiemannZeta
noncomputable def rectInt (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
    I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
    I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I))
lemma rectInt_def (f : ℂ → ℂ) (a b c d : ℝ) :
    rectInt f a b c d =
      (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
        (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
        I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I)) := rfl
lemma rectInt_eq_zero_of_diff {f : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : DifferentiableOn ℂ f (Set.Icc a b ×ℂ Set.Icc c d)) :
    rectInt f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, Set.uIcc_of_le hab, Set.uIcc_of_le hcd, smul_eq_mul] at h
  exact h hf
lemma rectInt_congr {f g : ℂ → ℂ} {a b c d : ℝ}
    (hbot : ∀ x ∈ Set.uIcc a b, f ((x : ℂ) + (c : ℂ) * I) = g ((x : ℂ) + (c : ℂ) * I))
    (htop : ∀ x ∈ Set.uIcc a b, f ((x : ℂ) + (d : ℂ) * I) = g ((x : ℂ) + (d : ℂ) * I))
    (hright : ∀ y ∈ Set.uIcc c d, f ((b : ℂ) + (y : ℂ) * I) = g ((b : ℂ) + (y : ℂ) * I))
    (hleft : ∀ y ∈ Set.uIcc c d,
      f ((a : ℂ) + (y : ℂ) * I) = g ((a : ℂ) + (y : ℂ) * I)) :
    rectInt f a b c d = rectInt g a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_congr hbot, intervalIntegral.integral_congr htop,
    intervalIntegral.integral_congr hright, intervalIntegral.integral_congr hleft]
lemma rectInt_const_mul (c₀ : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectInt (fun z ↦ c₀ * f z) a b c d = c₀ * rectInt f a b c d := by
  dsimp only [rectInt]
  simp only [intervalIntegral.integral_const_mul]
  ring
lemma rectInt_add {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf₁ : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (c : ℂ) * I)) volume a b)
    (hf₂ : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (d : ℂ) * I)) volume a b)
    (hf₃ : IntervalIntegrable (fun y : ℝ ↦ f ((b : ℂ) + (y : ℂ) * I)) volume c d)
    (hf₄ : IntervalIntegrable (fun y : ℝ ↦ f ((a : ℂ) + (y : ℂ) * I)) volume c d)
    (hg₁ : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (c : ℂ) * I)) volume a b)
    (hg₂ : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (d : ℂ) * I)) volume a b)
    (hg₃ : IntervalIntegrable (fun y : ℝ ↦ g ((b : ℂ) + (y : ℂ) * I)) volume c d)
    (hg₄ : IntervalIntegrable (fun y : ℝ ↦ g ((a : ℂ) + (y : ℂ) * I)) volume c d) :
    rectInt (fun z ↦ f z + g z) a b c d = rectInt f a b c d + rectInt g a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_add hf₁ hg₁, intervalIntegral.integral_add hf₂ hg₂,
    intervalIntegral.integral_add hf₃ hg₃, intervalIntegral.integral_add hf₄ hg₄]
  ring
lemma rectInt_inv_sub_sq {p : ℂ} {a b c d : ℝ}
    (ha : p.re ≠ a) (hb : p.re ≠ b) (hc : p.im ≠ c) (hd : p.im ≠ d) :
    rectInt (fun z ↦ ((z - p) ^ 2)⁻¹) a b c d = 0 := by
  have hhoriz : ∀ {y₀ : ℝ}, p.im ≠ y₀ →
      ∫ x : ℝ in a..b, (((x : ℂ) + (y₀ : ℂ) * I - p) ^ 2)⁻¹ =
        -(((b : ℂ) + (y₀ : ℂ) * I - p)⁻¹) -
          -(((a : ℂ) + (y₀ : ℂ) * I - p)⁻¹) := by
    intro y₀ hy₀
    have hne : ∀ x : ℝ, (x : ℂ) + (y₀ : ℂ) * I - p ≠ 0 := fun x h ↦
      hy₀ (by have := congrArg Complex.im h; simp at this; linarith)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ -(((x : ℂ) + (y₀ : ℂ) * I - p)⁻¹))
      (f' := fun x : ℝ ↦ (((x : ℂ) + (y₀ : ℂ) * I - p) ^ 2)⁻¹) (fun x _ ↦ ?_)
      (Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop)
        fun x ↦ pow_ne_zero 2 (hne x)) a b)
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y₀ : ℂ) * I - p) 1 x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y₀ : ℂ) * I)).sub_const p
    exact (h1.inv (hne x)).neg.congr_deriv (by rw [neg_div, neg_neg, one_div])
  have hvert : ∀ {x₀ : ℝ}, p.re ≠ x₀ →
      I * (∫ y : ℝ in c..d, (((x₀ : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹) =
        -(((x₀ : ℂ) + (d : ℂ) * I - p)⁻¹) -
          -(((x₀ : ℂ) + (c : ℂ) * I - p)⁻¹) := by
    intro x₀ hx₀
    have hne : ∀ y : ℝ, (x₀ : ℂ) + (y : ℂ) * I - p ≠ 0 := fun y h ↦
      hx₀ (by have := congrArg Complex.re h; simp at this; linarith)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ -(((x₀ : ℂ) + (y : ℂ) * I - p)⁻¹))
      (f' := fun y : ℝ ↦ I * (((x₀ : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹) (fun y _ ↦ ?_)
      (Continuous.intervalIntegrable (continuous_const.mul
        (Continuous.inv₀ (by fun_prop) fun y ↦ pow_ne_zero 2 (hne y))) c d)
    have h1 : HasDerivAt (fun t : ℝ ↦ (x₀ : ℂ) + (t : ℂ) * I - p) I y := by
      have hm := (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
      simpa using (hm.const_add (x₀ : ℂ)).sub_const p
    have h2 := (h1.inv (hne y)).neg
    convert h2 using 1
    simp [div_eq_mul_inv]
  dsimp only [rectInt]
  rw [hhoriz hc, hhoriz hd, hvert hb, hvert ha]
  ring
lemma rectInt_inv_sub {p : ℂ} {a b c d : ℝ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    rectInt (fun z ↦ (z - p)⁻¹) a b c d = 2 * (π : ℂ) * I := by
  set a' : ℝ := a - p.re
  set b' : ℝ := b - p.re
  set c' : ℝ := c - p.im
  set d' : ℝ := d - p.im
  have ha' : a' < 0 := sub_neg.mpr ha
  have hb' : 0 < b' := sub_pos.mpr hb
  have hc' : c' < 0 := sub_neg.mpr hc
  have hd' : 0 < d' := sub_pos.mpr hd
  have hshift_x : ∀ y : ℝ, ∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I - p)⁻¹ =
      ∫ x : ℝ in a'..b', ((x : ℂ) + ((y - p.im : ℝ) : ℂ) * I)⁻¹ := by
    intro y
    rw [← intervalIntegral.integral_comp_sub_right
      (fun x : ℝ ↦ ((x : ℂ) + ((y - p.im : ℝ) : ℂ) * I)⁻¹) p.re]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 1; apply Complex.ext <;> simp
  have hshift_y : ∀ x : ℝ, ∫ y : ℝ in c..d, ((x : ℂ) + (y : ℂ) * I - p)⁻¹ =
      ∫ y : ℝ in c'..d', (((x - p.re : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := by
    intro x
    rw [← intervalIntegral.integral_comp_sub_right
      (fun y : ℝ ↦ (((x - p.re : ℝ) : ℂ) + (y : ℂ) * I)⁻¹) p.im]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    congr 1; apply Complex.ext <;> simp
  have hhoriz : ∀ {y : ℝ}, y ≠ 0 →
      ∫ x : ℝ in a'..b', ((x : ℂ) + (y : ℂ) * I)⁻¹ =
        ((1 / 2 * Real.log (b' ^ 2 + y ^ 2) - 1 / 2 * Real.log (a' ^ 2 + y ^ 2) : ℝ) : ℂ) +
        ((-Real.arctan (b' / y) + Real.arctan (a' / y) : ℝ) : ℂ) * I := by
    intro y hy
    have hpos : ∀ x : ℝ, 0 < x ^ 2 + y ^ 2 := fun x ↦ by positivity
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h ↦
      hy (by simpa using congrArg Complex.im h)
    set F : ℝ → ℂ := fun x ↦
      ((1 / 2 * Real.log (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((-Real.arctan (x / y) : ℝ) : ℂ) * I
    have hderiv : ∀ x : ℝ, HasDerivAt F (((x : ℂ) + (y : ℂ) * I)⁻¹) x := fun x ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * Real.log (t ^ 2 + y ^ 2))
          (x / (x ^ 2 + y ^ 2)) x := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
        have hlog := (hsq.log (hpos x).ne').const_mul (1 / 2 : ℝ)
        convert hlog using 1; field_simp
      have hd2 : HasDerivAt (fun t : ℝ ↦ -Real.arctan (t / y)) (-y / (x ^ 2 + y ^ 2)) x := by
        have hdiv : HasDerivAt (fun t : ℝ ↦ t / y) (1 / y) x := by
          simpa using (hasDerivAt_id x).div_const y
        have harc1 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / y))
            (1 / (1 + (x / y) ^ 2) * (1 / y)) x :=
          HasDerivAt.comp (h₂ := Real.arctan) x (Real.hasDerivAt_arctan (x / y)) hdiv
        have harc : HasDerivAt (fun t : ℝ ↦ -Real.arctan (t / y))
            (-(1 / (1 + (x / y) ^ 2) * (1 / y))) x := harc1.neg
        refine harc.congr_deriv ?_
        have hden : x ^ 2 + y ^ 2 ≠ 0 := (hpos x).ne'
        field_simp [hy, hden]; ring
      have hdC : HasDerivAt F
          (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((-y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ ((1 / 2 * Real.log (t ^ 2 + y ^ 2) : ℝ) : ℂ))
            ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) x :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd1
        have h2 : HasDerivAt (fun t : ℝ ↦ ((-Real.arctan (t / y) : ℝ) : ℂ) * I)
            (((-y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) x :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd2).mul_const I
        exact h1.add h2
      refine hdC.congr_deriv ?_
      refine eq_inv_of_mul_eq_one_left ?_
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, mul_one, mul_zero, sub_zero, add_zero, zero_add]
      · field_simp [(hpos x).ne']; ring
      · field_simp [(hpos x).ne']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a') (b := b')
      (fun x _ ↦ hderiv x)
      (Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) hne) a' b')
    rw [hftc]; dsimp only [F]; apply Complex.ext <;> simp
  have hvert : ∀ {x : ℝ}, x ≠ 0 →
      I * (∫ y : ℝ in c'..d', ((x : ℂ) + (y : ℂ) * I)⁻¹) =
        ((1 / 2 * Real.log (x ^ 2 + d' ^ 2) - 1 / 2 * Real.log (x ^ 2 + c' ^ 2) : ℝ) : ℂ) +
        ((Real.arctan (d' / x) - Real.arctan (c' / x) : ℝ) : ℂ) * I := by
    intro x hx
    have hpos : ∀ y : ℝ, 0 < x ^ 2 + y ^ 2 := fun y ↦ by positivity
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h ↦
      hx (by simpa using congrArg Complex.re h)
    set F : ℝ → ℂ := fun y ↦
      ((1 / 2 * Real.log (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((Real.arctan (y / x) : ℝ) : ℂ) * I
    have hderiv : ∀ y : ℝ, HasDerivAt F (I * ((x : ℂ) + (y : ℂ) * I)⁻¹) y := fun y ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * Real.log (x ^ 2 + t ^ 2))
          (y / (x ^ 2 + y ^ 2)) y := by
        have hsq : HasDerivAt (fun t : ℝ ↦ x ^ 2 + t ^ 2) (2 * y) y := by
          simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
        have hlog := (hsq.log (hpos y).ne').const_mul (1 / 2 : ℝ)
        convert hlog using 1; field_simp
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / x)) (x / (x ^ 2 + y ^ 2)) y := by
        have hdiv : HasDerivAt (fun t : ℝ ↦ t / x) (1 / x) y := by
          simpa using (hasDerivAt_id y).div_const x
        have harc : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / x))
            (1 / (1 + (y / x) ^ 2) * (1 / x)) y :=
          HasDerivAt.comp (h₂ := Real.arctan) y (Real.hasDerivAt_arctan (y / x)) hdiv
        refine harc.congr_deriv ?_
        have hden : x ^ 2 + y ^ 2 ≠ 0 := (hpos y).ne'
        field_simp [hx, hden]
      have hdC : HasDerivAt F
          (((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ ((1 / 2 * Real.log (x ^ 2 + t ^ 2) : ℝ) : ℂ))
            ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) y :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd1
        have h2 : HasDerivAt (fun t : ℝ ↦ ((Real.arctan (t / x) : ℝ) : ℂ) * I)
            (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) y :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd2).mul_const I
        exact h1.add h2
      refine hdC.congr_deriv ?_
      rw [← div_eq_mul_inv, eq_div_iff (hne y)]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, sub_zero, add_zero, zero_add]
      · field_simp [(hpos y).ne']; ring
      · field_simp [(hpos y).ne']; ring
    rw [← intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c') (b := d')
      (fun y _ ↦ hderiv y)
      (Continuous.intervalIntegrable
        (continuous_const.mul (Continuous.inv₀ (by fun_prop) hne)) c' d')
    rw [hftc]; dsimp only [F]; apply Complex.ext <;> simp
  dsimp only [rectInt]
  rw [hshift_x c, hshift_x d, hshift_y b, hshift_y a]
  change (∫ x : ℝ in a'..b', ((x : ℂ) + (c' : ℂ) * I)⁻¹) -
      (∫ x : ℝ in a'..b', ((x : ℂ) + (d' : ℂ) * I)⁻¹) +
      I * (∫ y : ℝ in c'..d', ((b' : ℂ) + (y : ℂ) * I)⁻¹) -
      I * (∫ y : ℝ in c'..d', ((a' : ℂ) + (y : ℂ) * I)⁻¹) = 2 * (π : ℂ) * I
  rw [hhoriz hc'.ne, hhoriz hd'.ne', hvert hb'.ne', hvert ha'.ne]
  have h1 : Real.arctan (d' / b') = π / 2 - Real.arctan (b' / d') := by
    simpa [inv_div] using Real.arctan_inv_of_pos (div_pos hb' hd')
  have h2 : Real.arctan (c' / a') = π / 2 - Real.arctan (a' / c') := by
    simpa [inv_div] using Real.arctan_inv_of_pos (div_pos_of_neg_of_neg ha' hc')
  have h3 : Real.arctan (d' / a') = -(π / 2) - Real.arctan (a' / d') := by
    simpa [inv_div] using Real.arctan_inv_of_neg (div_neg_of_neg_of_pos ha' hd')
  have h4 : Real.arctan (c' / b') = -(π / 2) - Real.arctan (b' / c') := by
    simpa [inv_div] using Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hb' hc')
  apply Complex.ext <;> simp
  · ring
  · linarith
lemma rectInt_add_continuous {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf : ContinuousOn f (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d))
    (hg : ContinuousOn g (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d)) :
    rectInt (fun z ↦ f z + g z) a b c d = rectInt f a b c d + rectInt g a b c d := by
  have hi : ∀ {h : ℂ → ℂ},
      ContinuousOn h (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d) →
      (IntervalIntegrable (fun x : ℝ ↦ h ((x : ℂ) + (c : ℂ) * I)) volume a b) ∧
      (IntervalIntegrable (fun x : ℝ ↦ h ((x : ℂ) + (d : ℂ) * I)) volume a b) ∧
      (IntervalIntegrable (fun y : ℝ ↦ h ((b : ℂ) + (y : ℂ) * I)) volume c d) ∧
      (IntervalIntegrable (fun y : ℝ ↦ h ((a : ℂ) + (y : ℂ) * I)) volume c d) := fun hh ↦
    ⟨(hh.comp (by fun_prop) fun x hx ↦
        Or.inl ⟨by simpa using hx, by simp⟩).intervalIntegrable,
      (hh.comp (by fun_prop) fun x hx ↦
        Or.inl ⟨by simpa using hx, by simp⟩).intervalIntegrable,
      (hh.comp (by fun_prop) fun y hy ↦
        Or.inr ⟨by simp, by simpa using hy⟩).intervalIntegrable,
      (hh.comp (by fun_prop) fun y hy ↦
        Or.inr ⟨by simp, by simpa using hy⟩).intervalIntegrable⟩
  obtain ⟨f1, f2, f3, f4⟩ := hi hf
  obtain ⟨g1, g2, g3, g4⟩ := hi hg
  exact rectInt_add f1 f2 f3 f4 g1 g2 g3 g4
lemma continuousOn_rectEdges_inv_sub {p : ℂ} {a b c d : ℝ}
    (ha : p.re ≠ a) (hb : p.re ≠ b) (hc : p.im ≠ c) (hd : p.im ≠ d) :
    ContinuousOn (fun z : ℂ ↦ (z - p)⁻¹)
      (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d) := by
  refine ContinuousOn.inv₀ (by fun_prop) fun z hz h0 ↦ ?_
  have hzp : z = p := sub_eq_zero.mp h0
  subst hzp
  simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩
  · exact hc h
  · exact hd h
  · exact ha h
  · exact hb h
end RiemannZeta
