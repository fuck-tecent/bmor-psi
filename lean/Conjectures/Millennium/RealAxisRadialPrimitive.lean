import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Basic

/-
Adapted from OpenAI NavierStokesAndEuler:
- NavierStokes/AnalyticPrimitive.lean (theorem primitive_im_eq_zero, line 160)
- Apache 2.0 License, Copyright (c) 2026 OpenAI.
Modifications:
- Direct self-contained proof using intervalIntegral.integral_congr and
  intervalIntegral.integral_ofReal on the segment from 0 to x.
-/

theorem Conjectures.Millennium.RealAxisRadialPrimitive : (by
  classical
  exact
    ∀ (U : Set ℂ) (g : ℂ → ℂ), Convex ℝ U → (0 : ℂ) ∈ U → (∀ x : ℝ, (x : ℂ) ∈ U → (g x).im = 0) →
    let P : ℂ → ℂ := fun z => z * ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z)
    ∀ x : ℝ, (x : ℂ) ∈ U → (P x).im = 0) := by
  intro U g hU h0 hreal P x hx
  have hseg : Set.EqOn (fun t : ℝ => g ((t : ℂ) * (x : ℂ)))
      (fun t : ℝ => (((g ((t : ℂ) * (x : ℂ))).re : ℝ) : ℂ)) (Set.uIcc (0 : ℝ) 1) := by
    intro t ht
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    have hmem : ((t * x : ℝ) : ℂ) ∈ U := by
      have hconv := hU h0 hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      simpa [Complex.real_smul, Complex.ofReal_mul] using hconv
    have him : (g ((t : ℂ) * (x : ℂ))).im = 0 := by
      simpa [Complex.ofReal_mul] using hreal (t * x) hmem
    exact Complex.ext rfl (by simpa using him)
  have hint : (∫ t in (0 : ℝ)..1, g ((t : ℂ) * (x : ℂ))) =
      ((∫ t in (0 : ℝ)..1, (g ((t : ℂ) * (x : ℂ))).re : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_congr hseg, intervalIntegral.integral_ofReal]
  change ((x : ℂ) * ∫ t in (0 : ℝ)..1, g ((t : ℂ) * (x : ℂ))).im = 0
  rw [hint, ← Complex.ofReal_mul, Complex.ofReal_im]
