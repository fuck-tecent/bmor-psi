import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseHeadSoundness_P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup.ChenRay.Rosser.Weights
import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Switched.DivSieveModel

/-
SPDX-License-Identifier: Apache-2.0
Source: Visio-Vanitas/buchstab-switching, feat/chenray-l3-support, commit e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2, file k2/ChenRay/Switched/DivSieve.lean (toSieve_mainNotDvd, toSieve_main). The auxiliary
modules are the upstream ChenRay files of the source closure that are not archived yet, plus
an adapter module that restates the two theorems with a statement that uses archived
definitions only. Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain :
    (∀ {N : ℕ} {L : List (ℕ × ChenRay.Rosser.Item)}
  (hnodup : (L.map Prod.fst).Nodup)
  (hprime : ∀ y ∈ L, y.1.Prime)
  (hthree : ∀ y ∈ L, 3 ≤ y.1)
  (hndvd : ∀ y ∈ L, ¬ y.1 ∣ N)
  (kk : ℤ) {q : ℕ} (hq : q.Prime)
  (E : (List ℕ → ℝ) → Bool → ℤ → List (ℕ × ChenRay.Rosser.Item) → List ℕ → ℝ)
  (hE_nil : ∀ (F : List ℕ → ℝ) (ε : Bool) (k : ℤ) (acc : List ℕ), E F ε k [] acc = F acc)
  (hE_true : ∀ (F : List ℕ → ℝ) (k : ℤ) (y : ℕ × ChenRay.Rosser.Item)
      (L' : List (ℕ × ChenRay.Rosser.Item)) (acc : List ℕ),
    E F true k (y :: L') acc = E F true k L' acc -
      ChenRay.Rosser.psum
        (fun c => if 3 * (c.1 : ℤ) < k then c.2 * E F false (k - c.1) L' (y.1 :: acc) else 0)
        y.2.parts)
  (hE_false : ∀ (F : List ℕ → ℝ) (k : ℤ) (y : ℕ × ChenRay.Rosser.Item)
      (L' : List (ℕ × ChenRay.Rosser.Item)) (acc : List ℕ),
    E F false k (y :: L') acc = E F false k L' acc -
      ChenRay.Rosser.psum (fun c => c.2 * E F true (k - c.1) L' (y.1 :: acc)) y.2.parts),
  ∃ S : BuchstabSwitchingK2.FiniteSlabs.FinDivSieve N,
    S.supp = (L.map Prod.fst).prod.divisors ∧
    (∀ d : ℕ, S.wt d = E (fun T => if T.prod = d then 1 else 0) true kk L []) ∧
    S.sqfreeSupp ∧
    S.mainNotDvd q = ChenRay.Rosser.W true kk
      (L.map (fun y => ⟨y.2.parts.map (fun c => (c.1,
        (if y.1 = q then 0 else 1 / ((y.1 : ℝ) - 1)) * c.2))⟩)) ∧
    S.main = ChenRay.Rosser.W true kk
      (L.map (fun y => ⟨y.2.parts.map (fun c => (c.1, (1 / ((y.1 : ℝ) - 1)) * c.2))⟩))) := by
  exact ChenrayDivisorSieveMain.DivSieveModel.divSieve_main_model
