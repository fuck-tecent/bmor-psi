import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast :
  (let gap := BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go
let count := BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go
let fold := BuchstabSwitchingK2.FiniteSlabs.runFoldedDp18.go
let Sci := BuchstabSwitchingK2.FiniteSlabs.SciHi18
(∀ (bins : Nat → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18) (cap a b j : Nat) (st : List Int × List Int),
    gap bins cap (a + b) j st = gap bins cap b (j + a) (gap bins cap a j st)) ∧
(∀ (bins : Nat → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18) (a b j : Nat) (st : List Sci × List Sci),
    count bins (a + b) j st = count bins b (j + a) (count bins a j st)) ∧
(∀ (bins : Nat → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18) (trackDeg : Bool) (a b j : Nat)
    (curB curD : List Sci × List Sci),
    fold bins trackDeg (a + b) j curB curD =
      let mid := fold bins trackDeg a j curB curD
      fold bins trackDeg b (j + a) mid.1 mid.2)) :=
  ⟨BuchstabSwitchingK2.FiniteSlabs.runGapDp18_go_add, BuchstabSwitchingK2.FiniteSlabs.runCountDp18_go_add, BuchstabSwitchingK2.FiniteSlabs.runFoldedDp18_go_add⟩
