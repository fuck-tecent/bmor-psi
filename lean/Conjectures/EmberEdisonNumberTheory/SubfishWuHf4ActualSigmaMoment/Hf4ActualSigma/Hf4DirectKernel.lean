import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.Hf4DirectCoordinates

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

/-! Direct 371-node kernel bridge. -/
noncomputable section
namespace WuHf4Actual
open WuHf4Actual.Compact

def directUpper (t : ℝ) : ℝ :=
  upZ ((t-1)/(t+11))+upZ ((t-1)/(3*(t+3)))

def directNegative (t : ℝ) : ℝ :=
  lowZ (t*(t-1)/(t^2+23*t+24))+lowZ (t*(t-1)/(3*(t^2+7*t+8)))

def directQuadratic (t : ℝ) : ℝ :=
  let n := (t^2+18*t+21)*(t+2)^2
  let d := 90*(t+1)^2
  lowZ ((n-d)/(n+3*d))+lowZ ((n-d)/(3*n+d))

def directRadical (t : ℝ) : ℝ :=
  let n := WuHf4Actual.TerminalE.radical*(t-1)
  let a := 10*(t+3)
  lowZ (n/(a-n))+lowZ (n/(a+n))

def directKernel (t : ℝ) : ℝ :=
  (-(2145*t^2+4418*t+2280)/(210*(t+1)^2))*directUpper t/t+
  (64*(10*t^4+18*t^3-t^2-6*t+3)/(945*t^4))*directNegative t/t+
  (250*(-5*t^2+21*t+26)/(189*(-t^2+6*t+6)))*directQuadratic t/t+
  (250*(-11*t^2+97*t+108)/(189*WuHf4Actual.TerminalE.radical*(-t^2+6*t+6)))*directRadical t/t+
  WuHf4Actual.OuterFTC.jointNum t/WuHf4Actual.OuterFTC.jointDen t

theorem compactKernel_eq_directKernel {t : ℝ} (ht : 1 ≤ t) :
    compactKernel t = directKernel t := by
  have h0 := DirectCoordinates.zero_coordinates t
  have h1 := DirectCoordinates.negative_coordinates ht
  have hq := DirectCoordinates.quotient_coordinates
    (n := (t^2+18*t+21)*(t+2)^2) (DirectCoordinates.quadratic_den_ne ht)
  have hr := DirectCoordinates.conjugate_coordinates
    (a := 5*(t+3)) (b := WuHf4Actual.TerminalE.radical*(t-1)) (DirectCoordinates.radical_den_ne ht)
  have ha : 2*(5*(t+3)) = (10:ℝ)*(t+3) := by ring
  simp only [ha] at hr
  simp only [compactKernel, directKernel, directUpper, directNegative,
    directQuadratic, directRadical, slCompact, suCompact,
    h0.1, h0.2, h1.1, h1.2, hq.1, hq.2,
    DirectCoordinates.radical_argument t, hr.1, hr.2]

end WuHf4Actual
