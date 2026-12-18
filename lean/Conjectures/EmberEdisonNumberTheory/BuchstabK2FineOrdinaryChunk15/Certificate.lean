import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAudit.BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk15
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk15Slice1
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk15Slice2

namespace BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 16384 in
theorem chunk15_certs_split :
    chunk15.certs = (chunk15.certs.drop 0).take 50 ++ (chunk15.certs.drop 50).take 24 := by
  decide

set_option maxRecDepth 16384 in
theorem chunk15_cells_ok : ∀ c ∈ chunk15.certs, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := by
  intro c hc
  have hc' : c ∈ (chunk15.certs.drop 0).take 50 ++ (chunk15.certs.drop 50).take 24 := by
    rw [chunk15_certs_split] at hc
    exact hc
  match List.mem_append.mp hc' with
  | Or.inl h => exact BuchstabSwitchingK2.FiniteSlabs.OrdCh15Slice1.cells_ok c h
  | Or.inr h =>
    exact BuchstabSwitchingK2.FiniteSlabs.OrdCh15Slice2.cells_ok c h

set_option maxRecDepth 16384 in
theorem ordCh15_valid : ∀ (tml : Nat → Int), ∀ c ∈ chunk15.certs, OrdCellCertOK sharedGridsExt chunk15.dpTab tml c :=
  fun tml c hc => ordCellCertOK_congr_noPruned noPruned_ch15 (chunk15_cells_ok c hc)

end BuchstabSwitchingK2.FiniteSlabs
