import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompSpectral.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwDecompSpectral
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwDecompCover

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Adapted from BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompSpectral (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

open scoped BigOperators Classical

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompSpectral :
    ∀ (prim : Bool) {U_h D_t : Finset ℕ}
      (hUh_pr : ∀ ℓ ∈ U_h, ℓ.Prime) (hUh3 : ∀ ℓ ∈ U_h, 3 ≤ ℓ)
      (hDt_pr : ∀ ℓ ∈ D_t, ℓ.Prime) (hDt3 : ∀ ℓ ∈ D_t, 3 ≤ ℓ)
      (hdisj : Disjoint U_h D_t)
      {P : Finset ℕ} (hP_pos : ∀ p ∈ P, 0 < p)
      (hP_cop : ∀ p ∈ P, Nat.Coprime p ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)))
      {a : ℕ → ℝ} (ha0 : ∀ p ∈ P, 0 ≤ a p)
      {dRoot oRoot : ℝ}
      (hbd : BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.DecompPrimeL2Bounds P a dRoot oRoot)
      (t : ℝ),
      let u_h := ∏ ℓ ∈ U_h, ℓ
      let d_t := ∏ ℓ ∈ D_t, ℓ
      letI : DecidablePred (fun ψ_h : DirichletCharacter ℂ u_h => ψ_h.IsPrimitive) := 
        fun _ => Classical.propDecidable _
      let avg := (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) *
        ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
          ∑ χ_t : DirichletCharacter ℂ d_t,
            ‖BuchstabSwitchingK2.FiniteSlabs.primeCharSum P a
              (BuchstabSwitchingK2.FiniteSlabs.coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2
      Real.sqrt avg ≤
        Real.sqrt (BuchstabSwitchingK2.FiniteSlabs.effDiagFactor prim U_h) * dRoot +
        Real.sqrt (BuchstabSwitchingK2.FiniteSlabs.effSpaceFactor prim U_h / (d_t : ℝ)) * oRoot := by
  exact BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.decompPrimeL2Bounds_to_mixed_l2
