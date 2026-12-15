import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierBoxMellin
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierDs4AnalyticSigns
import Conjectures.EmberEdisonNumberTheory.FrontierDs6BranchClosing
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6GuardInput
import Conjectures.EmberEdisonNumberTheory.FrontierPrimeProductVariance
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Main
import Conjectures.EmberEdisonNumberTheory.FrontierDs6ModelInput.Goldbach.DoubleSieve6GapModel

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6GapModel.guarded_modelLowerBound (Migrated snapshot after v0.2.0).
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs6ModelInput :
    (∀ (H : DirichletLZerosOnLine) {w : Goldbach.DS6.Witness} (hc : Goldbach.DS6.Certificate w)
  (p : Goldbach.SRParams) (hp : Goldbach.srNu p = 1 / 30) {J : ℕ} (hJ : 0 < J)
  (l r : w.Index → ℝ) (ρ : w.GuardedIndex → Goldbach.DSWeight)
  (hl : ∀ i, Goldbach.DS6.ScoreBound (w.termAt i).left (l i))
  (hr : ∀ i, Goldbach.DS6.ScoreBound (w.termAt i).right (r i))
  (hPrice : (2 * Goldbach.DS6.tensorBudget (fun i => (w.termAt i).coefficient) l r +
      w.guardConstant l r) *
    Goldbach.DS6.boundaryMass
      (Goldbach.DS6.typeMean w.exponent (fun _ => 1))
      (Goldbach.DS6.typeMean w.exponent (fun _ => 1))
      (Goldbach.DS6.typeMean w.exponent (Goldbach.DS6.boundaryScore w.leftGrid J))
      (Goldbach.DS6.typeMean w.exponent (Goldbach.DS6.boundaryScore w.rightGrid J)) ≤
    Goldbach.DS6.allowance)
  (hProfile : ∀ i, Goldbach.DS5Plan.ProfileRegular (ρ i) ∧
    Goldbach.DS5Plan.UniformProfile (ρ i)
      (Goldbach.DS6.commonCutoff (w.guardedBranches J l r ρ i).slot.other)
      (Goldbach.DS6.typeMean w.exponent
        (match i with
        | .inl j => Goldbach.DS6.boxedScore (w.gridIn (w.termAt j).slot.other) J
            ((w.termAt j).scoreIn (w.termAt j).slot.other)
        | .inr b => Goldbach.DS6.boundaryScore
            (w.gridIn (w.guardedBranches J l r ρ (.inr b)).slot.other) J))),
  Goldbach.DS6.modelLowerBound (w.guardedBranches J l r ρ) p ((w.margin : ℝ) / 8)) := by
  intro H w hc p hp J hJ l r ρ hl hr hPrice hProfile
  exact Goldbach.DS6.guarded_modelLowerBound H hc p hp hJ l r ρ hl hr hPrice hProfile
