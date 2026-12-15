import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierBoxMellin
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierDs4AnalyticSigns
import Conjectures.EmberEdisonNumberTheory.FrontierDs6BranchClosing
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierPrimeProductVariance
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierDs6GuardInput.Goldbach.DoubleSieve6GapGuard

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6GapGuard.score_value_bounds, called exactly as in
Goldbach.DoubleSieve6GapGuard.guarded_physicalComparison (Migrated snapshot after v0.2.0).
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs6GuardInput :
    (∀ {w : Goldbach.DS6.Witness} (hc : Goldbach.DS6.Certificate w) {X n : ℕ} (hX : 3 ≤ X)
  (l : Fin w.terms.length → ℝ)
  (hL : ∀ i, 0 ≤ l i ∧ |(w.terms.get i).left .prime| ≤ l i ∧
    ∀ k ≤ 7, ∀ u : Fin k → ℝ, |(w.terms.get i).left (.composite k u)| ≤ l i)
  (hn : (@ite ℝ (n ∈ Goldbach.dsIv false X ∧ 1 < n ∧ Squarefree n ∧
        Goldbach.srPhi (Goldbach.sr2Z (Goldbach.Y X) (w.exponent : ℝ)) n = 1)
      (Classical.propDecidable _) (Real.log (Goldbach.x X) * 1) 0) *
    Goldbach.DS6.commonCutoff .left X n ≠ 0),
  ∀ i, |(w.terms.get i).left (if n.Prime then .prime
    else .composite n.primeFactorsList.length
      (fun j => Real.log (n.primeFactorsList.get j : ℝ) / Real.log (n : ℝ)))| ≤ l i) := by
  intro w hc X n hX l hL hn i
  have ht : 1 / 8 < (w.exponent : ℝ) := by
    have hh : ((1 / 8 : ℚ) : ℝ) < (w.exponent : ℝ) := Rat.cast_lt.mpr hc.range.1
    norm_num at hh ⊢
    exact hh
  have hB' : Goldbach.DS6.ScoreBound (w.terms.get i).left (l i) := hL i
  have hsupp : n ∈ Goldbach.dsIv false X ∧ 1 < n ∧ Squarefree n ∧
      Goldbach.srPhi (Goldbach.sr2Z (Goldbach.Y X) (w.exponent : ℝ)) n = 1 := by
    by_contra h
    exact hn (by rw [if_neg h]; simp)
  obtain ⟨hSlot, hn₁, _, hRough⟩ := hsupp
  have hY : n ≤ Goldbach.Y X :=
    (Goldbach.DS6.support_bounds .left hSlot).2.trans (by unfold Goldbach.Y; omega)
  have hDeg : n.primeFactorsList.length ≤ 7 :=
    Goldbach.DS5Pieces.rough_length_le_seven hX (by omega : 0 < n) hY ht hRough
  by_cases hp : n.Prime
  · rw [if_pos hp]
    exact hB'.2.1
  · rw [if_neg hp]
    exact hB'.2.2 _ hDeg (Goldbach.DS5Profile.relativePrimeVector n)
