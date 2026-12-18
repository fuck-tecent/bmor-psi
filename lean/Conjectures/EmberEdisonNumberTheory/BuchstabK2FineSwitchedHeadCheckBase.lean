import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckBase.SwHeadSeedCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckBase.SwHeadCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckBase.SwHeadCheckWeights
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckBase.SwHeadPremiseBundle

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckBase : ∀ (si fp : ℕ) (prim : Bool) (sn k : ℕ),
    ((si, fp, prim) = (16, 47, true) ∨ (si, fp, prim) = (8, 47, true) ∨
      (si, fp, prim) = (8, 47, false) ∨ (si, fp, prim) = (8, 19, false)) → sn ≤ 4 →
    ∃ sd : BuchstabSwitchingK2.FiniteSlabs.SwHeadSeed, BuchstabSwitchingK2.FiniteSlabs.SwAuditData.getSwHeadSeed si fp prim sn k = some sd := by
  intro si fp prim sn k hcfg hsn
  exact BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.getSwHeadSeed_isSome_of_cfg hcfg hsn k
