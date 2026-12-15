import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaEngine.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaEngine

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaEngine :
    ∀ (a b : Int) (u : BuchstabSwitchingK2.FiniteSlabs.SciHi), a ≤ b →
      BuchstabSwitchingK2.FiniteSlabs.leS18SciHi b u = true →
      BuchstabSwitchingK2.FiniteSlabs.leS18SciHi a u = true := by
  intro a b u hab hb
  exact BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.leS18SciHi_mono hab hb
