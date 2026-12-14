import Mathlib

/-
Independent proof of a statement motivated by Visio-Vanitas and collaborators.
Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/1+1/OnePlusOne/Linnik/Reduction.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabLacunaryFejerDisk :
    (∀ t : ℝ,
  ((Real.cos t + Real.cos (2*t) + Real.cos (4*t))/3 - 1/5)^2 +
    ((Real.sin t + Real.sin (2*t) + Real.sin (4*t))/3)^2 ≤ (4/5 : ℝ)^2) := by
  intro t
  set x : ℝ := Real.cos t
  set y : ℝ := Real.sin t
  have hc : Real.cos (2*t) = 2*x^2-1 := Real.cos_two_mul t
  have hs : Real.sin (2*t) = 2*y*x := Real.sin_two_mul t
  have hc4 : Real.cos (4*t) = 8*x^4-8*x^2+1 := by
    rw [show (4:ℝ)*t = 2*(2*t) by ring, Real.cos_two_mul, hc]
    ring
  have hs4 : Real.sin (4*t) = 8*y*x^3-4*y*x := by
    rw [show (4:ℝ)*t = 2*(2*t) by ring, Real.sin_two_mul, hs, hc]
    ring
  have hCircle : y^2 = 1-x^2 := by
    have h := Real.sin_sq_add_cos_sq t
    change y^2+x^2 = 1 at h
    linarith
  have hx : 0 ≤ 1-x := sub_nonneg.mpr (Real.cos_le_one t)
  have hcoef : 0 ≤ 25-24*x := by linarith
  have hpoly : 0 ≤ (25-24*x)*(x+5/8)^2 + (x+17/16)^2 + 27/256 := by positivity
  have hGap : 0 ≤ (2/45 : ℝ)*(1-x) *
      ((25-24*x)*(x+5/8)^2 + (x+17/16)^2 + 27/256) := by positivity
  rw [hc, hs, hc4, hs4]
  have hY : ((y+2*y*x+(8*y*x^3-4*y*x))/3)^2 = y^2*((1-2*x+8*x^3)/3)^2 := by
    ring
  rw [hY, hCircle]
  have hIdentity :
      (4/5 : ℝ)^2 - (((x+(2*x^2-1)+(8*x^4-8*x^2+1))/3-1/5)^2 +
        (1-x^2)*((1-2*x+8*x^3)/3)^2) =
      (2/45 : ℝ)*(1-x)*((25-24*x)*(x+5/8)^2+(x+17/16)^2+27/256) := by ring
  apply sub_nonneg.mp
  rw [hIdentity]
  exact hGap
