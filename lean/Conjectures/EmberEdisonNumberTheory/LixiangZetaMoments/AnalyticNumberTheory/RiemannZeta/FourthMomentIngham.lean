import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.FourthMomentCrossTerm
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.FourthMomentSharpRemainder

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.RiemannZeta.FourthMomentIngham (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

open Real Complex MeasureTheory Filter
open scoped Interval
namespace LixiangAnalyticNumberTheory.RiemannZeta

theorem fourthMoment_riemannZeta_dyadic_sharp :
    ∃ C : ℝ,0<C ∧ ∀ᶠ T : ℝ in atTop,
      |(∫t in T..2*T,‖riemannZeta ((1/2:ℂ)+t*I)‖^4)-
        (1/(2*π^2))*T*(Real.log T)^4|≤C*T*(1+Real.log T)^3 :=
  fourthMoment_dyadic_sharp_of_crossTerm fourthMomentCrossTerm_integral_bound

theorem fourthMoment_riemannZeta_sharp_remainder :
    ∃ C : ℝ,0<C ∧ ∀ {T : ℝ}, 2≤T →
      |(∫t in (0:ℝ)..T,‖riemannZeta ((1/2:ℂ)+t*I)‖^4)-
        T*(Real.log T)^4/(2*π^2)|≤C*T*(Real.log T)^3 := by
  obtain ⟨C,hC,H⟩ := fourthMoment_sharp_of_crossTerm fourthMomentCrossTerm_integral_bound
  refine ⟨C,hC,fun {T} hT => ?_⟩
  rw [show T*(Real.log T)^4/(2*π^2)=(1/(2*π^2))*T*(Real.log T)^4 by ring]
  exact H hT

end LixiangAnalyticNumberTheory.RiemannZeta
