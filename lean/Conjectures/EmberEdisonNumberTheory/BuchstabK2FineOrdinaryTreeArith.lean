import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryTreeMoments.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertTree

open BuchstabSwitchingK2.FiniteSlabs

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryTreeArith :
  ∀ (entries : List BuchstabSwitchingK2.FiniteSlabs.TreeCertEntry) (tab : BuchstabSwitchingK2.FiniteSlabs.TreeMetaTab),
    BuchstabSwitchingK2.FiniteSlabs.checkTreeMetaTab entries tab = true →
    ∀ (idx : Nat) (hidx : idx < entries.length),
      ∃ tm : BuchstabSwitchingK2.FiniteSlabs.TreeMetaEntry,
        tab.get idx = some tm ∧ BuchstabSwitchingK2.FiniteSlabs.checkTreeMetaEntry entries[idx] tm = true := by
  intro entries tab h idx hidx
  exact checkTreeMetaTab_get h hidx
