import Main
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7BranchClosing
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7Certificate150
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7SpectralCircle
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierTypeI2GridTransfer
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierClassicalExceptionTransfer
import Conjectures.EmberEdisonNumberTheory.FrontierDs7GuardedModel
import Conjectures.EmberEdisonNumberTheory.FrontierDs7RampBranches

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
Adapted from Goldbach.DoubleSieve7Join and Goldbach.Published.Spectral150.
-/

open Goldbach Goldbach.DS6

/-- The dyadic and classical forms of the original Level 2 exceptional-set bound. -/
theorem Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional :
    (by
      classical
      exact Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2) →
        (∀ θ : ℝ, (19 / 150 : ℝ) < θ →
          ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
            ((Goldbach.sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ) ∧
        (∀ θ : ℝ, (19 / 150 : ℝ) < θ →
          ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
            (((Finset.Icc 4 X).filter (fun n =>
              Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)).card : ℝ) ≤ C * (X : ℝ) ^ θ)) := by
  classical
  intro hPublished
  have hDyadic : ∀ θ : ℝ, (19 / 150 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
    let w := DS7.Finite.small150
    have hCertificate : DS7.Certificate w :=
      Conjectures.EmberEdisonNumberTheory.FrontierDs7Certificate150
    have hCutoff : (w.exponent : ℝ) = (19 / 150 : ℝ) := by
      change ((DS7.Finite.small150.exponent : ℚ) : ℝ) = _
      rw [DS7.Finite.small150_exponent]
      norm_num
    have hGrid : DS7.spectralTypeI2Grid :=
      Conjectures.EmberEdisonNumberTheory.FrontierTypeI2GridTransfer.2
        Conjectures.EmberEdisonNumberTheory.FrontierDs7SpectralCircle
    have hDirichlet := LFunction_eq_zero_re
    have hBranch : ∀ a : ℝ, (w.exponent : ℝ) < a → a < 1 / 6 →
        ∃ (B : (Fin w.terms.length ⊕ Bool) → Branch) (p : SRParams),
          physicalComparison B ∧ modelLowerBound B p ((w.margin : ℝ) / 8) ∧
            ∀ i, branchBound (B i) p a := by
      intro a ha haSixth
      have hEighth : (1 / 8 : ℝ) < (w.exponent : ℝ) := by rw [hCutoff]; norm_num
      obtain ⟨N, Δ, B, hN, hΔ, hShort, hPhysical, hTable, hModel⟩ :=
        Conjectures.EmberEdisonNumberTheory.FrontierDs7GuardedModel hDirichlet w hCertificate
      obtain ⟨p, hp, _, hRamp⟩ :=
        Conjectures.EmberEdisonNumberTheory.FrontierDs7RampBranches
          hGrid hPublished hDirichlet hEighth ha haSixth hΔ
      obtain ⟨hLower, _, hWhole⟩ := hModel p
      refine ⟨B, p.primeSide, hPhysical, hLower, ?_⟩
      intro i
      obtain ⟨D, hD, hWeight⟩ := hTable i
      let g := w.gridIn (B i).slot
      exact hRamp (B i) (DS7.trimGrid N g) D
        (DS7.trimGrid_typeI_valid hN (DS7.Certificate.grid_valid hCertificate (B i).slot)
          (DS7.Certificate.le_sixth hCertificate))
        (hShort (B i).slot) hD (by simpa only [hp] using hWeight) (hWhole i)
    intro θ hθ
    exact Conjectures.EmberEdisonNumberTheory.FrontierDs7BranchClosing
      hCertificate hBranch θ (by simpa only [hCutoff] using hθ)
  exact ⟨hDyadic,
    Conjectures.EmberEdisonNumberTheory.FrontierClassicalExceptionTransfer (19 / 150) (by norm_num) hDyadic⟩
