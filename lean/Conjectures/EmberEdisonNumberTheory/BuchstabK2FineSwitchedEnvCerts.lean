import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineApEnvelope.BuchstabSwitchingK2.FiniteSlabs.CertTypes
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwEnvAll
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQrAll

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Adapted from BuchstabSwitchingK2.FiniteSlabs.CertTypes, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvAll, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrAll (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

open BuchstabSwitchingK2.FiniteSlabs

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts :
    ∀ (entries : List BuchstabSwitchingK2.FiniteSlabs.TreeCertEntry)
      (tab : BuchstabSwitchingK2.FiniteSlabs.TreeMetaTab),
      BuchstabSwitchingK2.FiniteSlabs.checkTreeTable entries tab = true →
      ∀ (e : BuchstabSwitchingK2.FiniteSlabs.TreeCertEntry) (he : e ∈ entries),
        ∃ (i : Nat) (m : BuchstabSwitchingK2.FiniteSlabs.TreeMetaEntry),
          entries[i]? = some e ∧
          tab.get i = some m ∧
          m.numPrimes = e.numPrimes ∧
          m.wCap = e.wCap ∧
          0 ≤ m.gapHi ∧
          BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree.checkWellFormed e.numPrimes e.tree = true ∧
          1 ≤ e.wCap ∧
          BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree.treeExactMaxWeight e.numPrimes e.tree ≤ e.wCap := by
  intro entries tab h e he
  have h0 : checkTreeTableAux tab 0 entries = true := h
  have aux : ∀ (es : List TreeCertEntry) (idx : Nat),
      checkTreeTableAux tab idx es = true →
      ∀ (e' : TreeCertEntry), e' ∈ es →
        ∃ (i : Nat) (m : TreeMetaEntry),
          es[i]? = some e' ∧
          tab.get (idx + i) = some m ∧
          m.numPrimes = e'.numPrimes ∧
          m.wCap = e'.wCap ∧
          0 ≤ m.gapHi ∧
          OddStoppingTree.checkWellFormed e'.numPrimes e'.tree = true ∧
          1 ≤ e'.wCap ∧
          OddStoppingTree.treeExactMaxWeight e'.numPrimes e'.tree ≤ e'.wCap := by
    intro es
    induction es with
    | nil =>
      intro idx h' e' he'
      cases he'
    | cons e0 tl ih =>
      intro idx h' e' he'
      simp only [checkTreeTableAux, Bool.and_eq_true] at h'
      rcases h' with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      rcases List.mem_cons.mp he' with rfl | hmem
      · cases hget : tab.get idx with
        | none => simp [hget] at h1
        | some m =>
          simp only [hget, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, decide_eq_true_eq] at h1 h3 h4
          have hgap : 0 ≤ m.gapHi := by
            cases hgapEq : m.gapHi with
            | ofNat n => exact Int.natCast_nonneg n
            | negSucc n => simp [bleInt, hgapEq] at h1
          exact ⟨0, m, by simp, by simpa only [Nat.add_zero] using hget, h1.1.1, h1.1.2, hgap, h2, h3, h4⟩
      · obtain ⟨i, m, hi, hm, hnp, hwc, hgap, hwf, hcap, hmax⟩ := ih (idx + 1) h5 e' hmem
        have hEq : idx + (i + 1) = idx + 1 + i := by lia
        exact ⟨i + 1, m, by simp only [List.getElem?_cons_succ]; exact hi,
          by simpa only [hEq] using hm, hnp, hwc, hgap, hwf, hcap, hmax⟩
  obtain ⟨i, m, hi, hm, hnp, hwc, hgap, hwf, hcap, hmax⟩ := aux entries 0 h0 e he
  exact ⟨i, m, hi, by simpa only [Nat.zero_add] using hm, hnp, hwc, hgap, hwf, hcap, hmax⟩
