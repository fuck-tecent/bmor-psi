import Mathlib
import Conjectures.TwinPrimes.GouRatiosFixedShifts.Defs
import Conjectures.TwinPrimes.GouRatiosFixedShifts.Zeta.AnalyticToolsGammaStirling
import Conjectures.TwinPrimes.GouRatiosFixedShifts.StirlingAux1
import Conjectures.TwinPrimes.GouRatiosFixedShifts.StirlingAux2

/- Adapted from Conjectures.Goldbach.GouRatiosLegendreChebyshev.StirlingAux3 in Goldbach-Proofs, revision a072e191a. -/

/-!
The integration step: comparison of the integrated product of functional-equation factors
with the integrated power, via the normalized product `rhoB` and a primitive of the power.
-/

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

namespace StirlingAux

/-- The power `(x / (2 pi)) ^ (-z)` in exponential form. -/
def pfunZ (z : ℂ) (x : ℝ) : ℂ := Complex.exp (-z * (ellR x : ℂ))

/-- A primitive of `pfunZ z`. -/
def PrimZ (z : ℂ) (x : ℝ) : ℂ := (x : ℂ) * pfunZ z x / (1 - z)

theorem cpow_eq_pfunZ (z : ℂ) {x : ℝ} (hx : 0 < x) :
    ((x / (2 * Real.pi) : ℝ) : ℂ) ^ (-z) = pfunZ z x := by
  have hpos : 0 < x / (2 * Real.pi) := by positivity
  have hne : ((x / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hpos.le]
  unfold pfunZ ellR
  congr 1
  ring

theorem pfunZ_hasDerivAt (z : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (pfunZ z) (pfunZ z x * (-z * ((1 / x : ℝ) : ℂ))) x := by
  have h3 : HasDerivAt (fun x : ℝ => -z * (ellR x : ℂ)) (-z * ((1 / x : ℝ) : ℂ)) x :=
    ((ellR_hasDerivAt hx).ofReal_comp).const_mul _
  exact h3.cexp

theorem PrimZ_hasDerivAt {z : ℂ} (hz : 1 - z ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (PrimZ z) (pfunZ z x) x := by
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have h2 := (h1.mul (pfunZ_hasDerivAt z hx)).div_const (1 - z)
  have key : HasDerivAt (fun x : ℝ => (x : ℂ) * pfunZ z x / (1 - z)) (pfunZ z x) x := by
    refine h2.congr_deriv ?_
    push_cast
    field_simp
    ring
  exact key

theorem ellR_nonneg {x : ℝ} (hx : 8 ≤ x) : 0 ≤ ellR x := by
  unfold ellR
  apply Real.log_nonneg
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [le_div_iff₀ hpi]
  linarith [Real.pi_le_four]

theorem pfunZ_norm_le_one {z : ℂ} (hz : 0 ≤ z.re) {x : ℝ} (hx : 8 ≤ x) : ‖pfunZ z x‖ ≤ 1 := by
  unfold pfunZ
  rw [Complex.norm_exp]
  have hre : (-z * (ellR x : ℂ)).re = -(z.re * ellR x) := by simp
  rw [hre]
  have hell : 0 ≤ ellR x := ellR_nonneg hx
  have hle : -(z.re * ellR x) ≤ 0 := by nlinarith [mul_nonneg hz hell]
  calc Real.exp (-(z.re * ellR x)) ≤ Real.exp 0 := Real.exp_le_exp.mpr hle
    _ = 1 := Real.exp_zero

theorem one_sub_z_ne_zero {η : ℝ} (hη' : η ≤ 1 / 50) (r : ℝ) :
    (1 - (((2 * η : ℝ) : ℂ) + (r : ℂ) * I)) ≠ 0 := by
  intro h
  have h2 := congrArg Complex.re h
  simp at h2
  linarith

theorem norm_one_sub_z_ge {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) (r : ℝ) :
    (1 + |r|) / 3 ≤ ‖1 - (((2 * η : ℝ) : ℂ) + (r : ℂ) * I)‖ := by
  have hre : (1 - (((2 * η : ℝ) : ℂ) + (r : ℂ) * I)).re = 1 - 2 * η := by simp
  have him : (1 - (((2 * η : ℝ) : ℂ) + (r : ℂ) * I)).im = -r := by simp
  have h1 := Complex.abs_re_le_norm (1 - (((2 * η : ℝ) : ℂ) + (r : ℂ) * I))
  have h2 := Complex.abs_im_le_norm (1 - (((2 * η : ℝ) : ℂ) + (r : ℂ) * I))
  rw [hre] at h1
  rw [him, abs_neg] at h2
  have h3 : 1 - 2 * η ≤ |1 - 2 * η| := le_abs_self _
  linarith

theorem PrimZ_norm_le {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) (r : ℝ) {x : ℝ} (hx : 8 ≤ x) :
    ‖PrimZ (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) x‖ ≤ 3 * x / (1 + |r|) := by
  have hx0 : 0 < x := by linarith
  have hrn : 0 ≤ |r| := abs_nonneg r
  have hz := norm_one_sub_z_ge hη hη' r
  have hre : 0 ≤ (((2 * η : ℝ) : ℂ) + (r : ℂ) * I).re := by
    have e : (((2 * η : ℝ) : ℂ) + (r : ℂ) * I).re = 2 * η := by simp
    rw [e]
    linarith
  have hp := pfunZ_norm_le_one hre hx
  unfold PrimZ
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  have hpos : 0 < (1 + |r|) / 3 := by positivity
  calc x * ‖pfunZ (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) x‖ /
        ‖1 - (((2 * η : ℝ) : ℂ) + (r : ℂ) * I)‖ ≤ x * 1 / ((1 + |r|) / 3) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hp hx0.le) hpos hz
    _ = 3 * x / (1 + |r|) := by
        field_simp

theorem pair_eq_rhoB_mul (η r x : ℝ) :
    chi (((1 / 2 + η : ℝ) : ℂ) + (x : ℂ) * I) *
        chi (((1 / 2 + η : ℝ) : ℂ) + (r : ℂ) * I - (x : ℂ) * I) =
      rhoB η x r * pfunZ (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) x := by
  unfold rhoB pfunZ Lη
  rw [chi_line_conj, mul_assoc, ← Complex.exp_add]
  have e : (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) * (ellR x : ℂ) +
      -(((2 * η : ℝ) : ℂ) + (r : ℂ) * I) * (ellR x : ℂ) = 0 := by ring
  rw [e, Complex.exp_zero, mul_one]

/-- The main estimate, with the power in exponential form and an explicit constant. -/
theorem chi_pair_integral_aux {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) {H₁ H₂ r : ℝ}
    (hH1 : 8 ≤ H₁) (hH12 : H₁ ≤ H₂) (hH2 : H₂ ≤ 2 * H₁) (hr : |r| ≤ H₁ / 2) :
    ‖∫ x in H₁..H₂, (chi (((1 / 2 + η : ℝ) : ℂ) + (x : ℂ) * I) *
            chi (((1 / 2 + η : ℝ) : ℂ) + (r : ℂ) * I - (x : ℂ) * I) -
          pfunZ (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) x)‖ ≤ 400 * Real.exp 9 * (1 + |r|) := by
  have hH0 : 0 < H₁ := by linarith
  have hrn : 0 ≤ |r| := abs_nonneg r
  have he9 : 0 < Real.exp 9 := Real.exp_pos 9
  have hfc : Continuous fun x : ℝ => chi (((1 / 2 + η : ℝ) : ℂ) + (x : ℂ) * I) *
      chi (((1 / 2 + η : ℝ) : ℂ) + (r : ℂ) * I - (x : ℂ) * I) :=
    chi_pair_continuous_aux (d := 1 / 2 + η) (by linarith) (by linarith) r
  have A1 := fun x : ℝ => pair_eq_rhoB_mul η r x
  have A2 := fun (x : ℝ) (hx : 0 < x) => rhoB_hasDerivAt_x hη hη' r hx
  have A3 := fun (x : ℝ) (hx : 4 ≤ x) (hrx : |r| ≤ x / 2) => lam_diff_bound hη hη' hx hrx
  have A5 := fun (x : ℝ) (hx : 8 ≤ x) => PrimZ_norm_le hη hη' r hx
  have A6 := one_sub_z_ne_zero hη' r
  generalize ((2 * η : ℝ) : ℂ) + (r : ℂ) * I = z at A1 A2 A3 A5 A6 ⊢
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun x : ℝ => chi (((1 / 2 + η : ℝ) : ℂ) + (x : ℂ) * I) *
      chi (((1 / 2 + η : ℝ) : ℂ) + (r : ℂ) * I - (x : ℂ) * I) - pfunZ z x := ⟨_, rfl⟩
  rw [← hg]
  have hgc : ContinuousOn g (Set.Ioi 0) := by
    rw [hg]
    refine hfc.continuousOn.sub ?_
    intro x hx
    exact (pfunZ_hasDerivAt z hx).continuousAt.continuousWithinAt
  have hgu : ∀ u : ℝ, g u = rhoB η u r * pfunZ z u - pfunZ z u := by
    intro u
    rw [hg]
    simp only []
    rw [A1 u]
  have hderiv : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun u : ℝ => (∫ x in H₁..u, g x) - (rhoB η u r - 1) * PrimZ z u)
        (-(rhoB η u r * (I * lamη η u - I * (starRingEnd ℂ) (lamη η (u - r)) + z / (u : ℂ))) *
          PrimZ z u) u := by
    intro u hu
    have hint : IntervalIntegrable g volume H₁ u := by
      apply ContinuousOn.intervalIntegrable
      apply hgc.mono
      intro t ht
      rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Set.mem_Ioi.mpr (by linarith)
      · exact Set.mem_Ioi.mpr (by linarith)
    have hmeas : StronglyMeasurableAtFilter g (nhds u) volume :=
      hgc.stronglyMeasurableAtFilter isOpen_Ioi u hu
    have hcont : ContinuousAt g u := hgc.continuousAt (Ioi_mem_nhds hu)
    have d1 := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
    have d2 := ((A2 u hu).sub_const 1).mul (PrimZ_hasDerivAt A6 hu)
    have d := d1.sub d2
    refine d.congr_deriv ?_
    rw [hgu u]
    ring
  have hbound : ∀ u ∈ Set.Icc H₁ H₂,
      ‖-(rhoB η u r * (I * lamη η u - I * (starRingEnd ℂ) (lamη η (u - r)) + z / (u : ℂ))) *
          PrimZ z u‖ ≤ Real.exp 9 * (150 * (1 + |r|) / H₁) := by
    intro u hu
    have hu1 : H₁ ≤ u := hu.1
    have hu0 : 0 < u := by linarith
    have hru : |r| ≤ u / 2 := by linarith
    have b1 := rhoB_norm_le hη hη' (x := u) (t := r) (by linarith) hru
    have b2 := A3 u (by linarith) hru
    have b3 := A5 u (by linarith)
    rw [norm_mul, norm_neg, norm_mul, mul_assoc]
    refine mul_le_mul b1 ?_ (by positivity) he9.le
    calc ‖I * lamη η u - I * (starRingEnd ℂ) (lamη η (u - r)) + z / (u : ℂ)‖ * ‖PrimZ z u‖
        ≤ (2 * r ^ 2 + |r| + 50) / u ^ 2 * (3 * u / (1 + |r|)) :=
          mul_le_mul b2 b3 (norm_nonneg _) (by positivity)
      _ = 3 * (2 * r ^ 2 + |r| + 50) / (u * (1 + |r|)) := by
          field_simp
      _ ≤ 150 * (1 + |r|) / H₁ := by
          rw [div_le_div_iff₀ (by positivity) hH0]
          have k1 : 2 * r ^ 2 + |r| + 50 ≤ 50 * (1 + |r|) ^ 2 := by
            nlinarith [sq_abs r]
          have k2 : 0 ≤ (1 + |r|) ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hu1 k2, mul_le_mul_of_nonneg_right k1 hH0.le]
  have hmv : ‖((∫ x in H₁..H₂, g x) - (rhoB η H₂ r - 1) * PrimZ z H₂) -
      ((∫ x in H₁..H₁, g x) - (rhoB η H₁ r - 1) * PrimZ z H₁)‖ ≤
        Real.exp 9 * (150 * (1 + |r|) / H₁) * ‖H₂ - H₁‖ :=
    (convex_Icc H₁ H₂).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u : ℝ => (∫ x in H₁..u, g x) - (rhoB η u r - 1) * PrimZ z u)
      (f' := fun u : ℝ =>
        -(rhoB η u r * (I * lamη η u - I * (starRingEnd ℂ) (lamη η (u - r)) + z / (u : ℂ))) *
          PrimZ z u)
      (fun u hu => (hderiv u (by linarith [hu.1])).hasDerivWithinAt) hbound
      (Set.left_mem_Icc.mpr hH12) (Set.right_mem_Icc.mpr hH12)
  rw [intervalIntegral.integral_same] at hmv
  have hbd : ∀ u : ℝ, H₁ ≤ u →
      ‖(rhoB η u r - 1) * PrimZ z u‖ ≤ 93 * Real.exp 9 * (1 + |r|) := by
    intro u hu1
    have hu0 : 0 < u := by linarith
    have hru : |r| ≤ u / 2 := by linarith
    have b1 := rhoB_sub_one hη hη' (x := u) (r := r) (by linarith) hru
    have b3 := A5 u (by linarith)
    rw [norm_mul]
    calc ‖rhoB η u r - 1‖ * ‖PrimZ z u‖
        ≤ (Real.exp 9 * ((2 * |r| + 11) * |r|) + 20 * Real.exp 5) / u *
            (3 * u / (1 + |r|)) := mul_le_mul b1 b3 (norm_nonneg _) (by positivity)
      _ = 3 * (Real.exp 9 * ((2 * |r| + 11) * |r|) + 20 * Real.exp 5) / (1 + |r|) := by
          field_simp
      _ ≤ 93 * Real.exp 9 * (1 + |r|) := by
          rw [div_le_iff₀ (by positivity)]
          have h59 : Real.exp 5 ≤ Real.exp 9 := Real.exp_le_exp.mpr (by norm_num)
          nlinarith [mul_nonneg he9.le hrn, mul_nonneg he9.le (mul_nonneg hrn hrn)]
  have hH : ‖H₂ - H₁‖ ≤ H₁ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have m1 : Real.exp 9 * (150 * (1 + |r|) / H₁) * ‖H₂ - H₁‖ ≤ 150 * Real.exp 9 * (1 + |r|) := by
    calc Real.exp 9 * (150 * (1 + |r|) / H₁) * ‖H₂ - H₁‖
        ≤ Real.exp 9 * (150 * (1 + |r|) / H₁) * H₁ :=
          mul_le_mul_of_nonneg_left hH (by positivity)
      _ = 150 * Real.exp 9 * (1 + |r|) := by
          field_simp
  have e : ∫ x in H₁..H₂, g x =
      (((∫ x in H₁..H₂, g x) - (rhoB η H₂ r - 1) * PrimZ z H₂) -
        (0 - (rhoB η H₁ r - 1) * PrimZ z H₁)) + (rhoB η H₂ r - 1) * PrimZ z H₂ -
        (rhoB η H₁ r - 1) * PrimZ z H₁ := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  have q1 := hbd H₁ le_rfl
  have q2 := hbd H₂ hH12
  have q3 : 0 ≤ Real.exp 9 * (1 + |r|) := by positivity
  nlinarith

end StirlingAux

end

end GouLegendre
