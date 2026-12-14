import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPrimeGapPatternMoments

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPrimeGapMarkedMomentLimit :
    (∀ (_ : OAI.LargePrimeGaps.BombieriVinogradov) (n s K : ℕ)
      (lam : ℝ), 0 < lam → ∀ p : Fin n → Fin s, Function.Surjective p →
      ∀ a : ℕ → Fin (s + 1) → ℕ,
        Filter.Eventually (fun X : ℕ => ∀ j, a X j ≤ K * OAI.LargePrimeGaps.blockLength lam X) Filter.atTop →
      ∀ (F : (Fin n → ℝ) → ℝ) (rho : ℝ), 0 ≤ rho → rho < 1 / 2 →
        OAI.LargePrimeGaps.HasBudget F rho →
      ∀ (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp : ℂ)))
        (hFs : ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
          (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp : ℂ))),
      ∀ M : ℝ, 0 ≤ M → (∀ v, (∀ i, 0 ≤ v i) → |F v| ≤ M) →
      Filter.Tendsto (fun X : ℕ =>
        ∑ u ∈ OAI.LargePrimeGaps.distinctBox (h := OAI.LargePrimeGaps.blockLength lam X) (fun j => (a X j : ℤ)),
          (OAI.LargePrimeGaps.average X (fun m => OAI.LargePrimeGaps.divisorSum X F m
            (OAI.LargePrimeGaps.patternBoxShifts p (fun j => a X j.castSucc) (fun j => u j.castSucc)) *
            OAI.LargePrimeGaps.theta (m + (a X (Fin.last s) + (u (Fin.last s) : ℕ)))) : ℂ) /
              (Real.log X : ℂ)) Filter.atTop
        (nhds ((lam : ℂ) ^ (s + 1) * OAI.LargePrimeGaps.kernelConstant
          (OAI.LargePrimeGaps.sourceFourier (OAI.LargePrimeGaps.fourierCoordinateSum (Fin n))
            (fun v => (F v.ofLp : ℂ)) hF hFs) (OAI.LargePrimeGaps.shiftFamily (fun i => ((p i).val : ℤ)))))) := by
  intro hBV n s K lam hlam p hp a ha F rho hrho hrhohalf hbudget hF hFs M hM hbound
  exact OAI.LargePrimeGaps.marked_box_pattern_limit hBV hlam p hp a ha F rho hrho hrhohalf hbudget hF hFs M hM hbound
