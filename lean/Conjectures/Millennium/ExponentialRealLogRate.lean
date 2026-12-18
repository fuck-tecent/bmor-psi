import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-
Copyright (c) OpenAI. Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Source: OpenAI/NavierStokesAndEuler, NavierStokes/AnalyticPrimitive.lean,
f9e8bc5b38b6e212696e8a30e3e91517af887bbd, real_amplitude_log_derivative.
Changes: use a real substitution in the segment integral and real FTC,
instead of building a holomorphic primitive on all of the complex domain.
-/

theorem Conjectures.Millennium.ExponentialRealLogRate : (by
  classical
  exact
    ∀ (U : Set ℂ) (g : ℂ → ℂ), IsOpen U → Convex ℝ U → (0 : ℂ) ∈ U → DifferentiableOn ℂ g U →
    let P : ℂ → ℂ := fun z => z * ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z)
    ∀ f : ℝ → ℝ, (∀ x : ℝ, g x = (f x : ℂ)) → ∀ Λ C : ℝ, 0 < C →
    let A : ℝ → ℝ := fun y => (Complex.exp ((Λ : ℂ) * P y) / (C : ℂ)).re
    ∀ x : ℝ, (x : ℂ) ∈ U → deriv A x / A x = Λ * f x) := by
  intro U g ho hu h0 hg P f he Λ C hC A x hx
  have hP (y : ℝ) : P y = Complex.ofReal (∫ t in (0 : ℝ)..y, f t) := by
    have eq (t : ℝ) : g ((t : ℂ) * (y : ℂ)) = (f (t*y) : ℂ) := by
      rw [← Complex.ofReal_mul, he]
    unfold P
    simp_rw [eq, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by
      simpa only [smul_eq_mul, zero_mul, one_mul] using
        intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) f y)
  have hA : A = fun y : ℝ => Real.exp (Λ * ∫ t in (0 : ℝ)..y, f t) / C := by
    funext y
    unfold A
    rw [hP, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_div,
      Complex.ofReal_re]
  let V : Set ℝ := Complex.ofReal ⁻¹' U
  have hv : IsOpen V := ho.preimage Complex.continuous_ofReal
  have hvx : x ∈ V := hx
  have hv0 : 0 ∈ V := by simpa only [V, Set.mem_preimage, Complex.ofReal_zero] using h0
  have hconv : Convex ℝ V := hu.linear_preimage Complex.ofRealCLM.toLinearMap
  have sub : Set.uIcc (0 : ℝ) x ⊆ V := by
    rw [← segment_eq_uIcc]
    exact hconv.segment_subset hv0 hvx
  have hcont : ContinuousOn f V := by
    have h := hg.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (show Set.MapsTo Complex.ofReal V U from fun _ h => h)
    exact (Complex.continuous_re.comp_continuousOn h).congr (fun y _ => by
      simp only [Function.comp_apply, he, Complex.ofReal_re])
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono sub).intervalIntegrable (μ := MeasureTheory.volume))
    (hcont.stronglyMeasurableAtFilter hv x hvx)
    (hcont.continuousAt (hv.mem_nhds hvx))
  rw [hA, ((hd.const_mul Λ).exp.div_const C).deriv]
  exact (div_eq_iff (div_pos (Real.exp_pos _) hC).ne').mpr (by
    rw [← mul_div_assoc, mul_comm (Λ * f x)])
