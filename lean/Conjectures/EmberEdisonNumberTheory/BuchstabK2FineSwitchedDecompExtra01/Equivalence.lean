import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwDecompCover
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompExtra01.PureChecker

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem nat_blt_zero_eq (n : ℕ) : Nat.blt 0 n = decide (0 < n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.blt_eq, decide_eq_true_eq]

private theorem checkEnvCutLoPure_eq (k idx : ℕ) (cutQ : RatQ) :
    checkEnvCutLoPure k idx cutQ = checkEnvCutLo k idx cutQ := by
  unfold checkEnvCutLoPure checkEnvCutLo
  cases envLookupBMax k idx with
  | none => rfl
  | some p => simp only [nat_blt_zero_eq]

private theorem checkFamDecompExtraPure_eq (k : ℕ) (yQ cutQ : RatQ) (g : SwitchGroupCert) (f : FamilyWitness) :
    checkFamDecompExtraPure k yQ cutQ g f = checkFamDecompExtra k yQ cutQ g f := by
  unfold checkFamDecompExtraPure checkFamDecompExtra
  cases (qrTreeOfChunk k).get (fwQrIdx f) with
  | none => rfl
  | some p =>
    cases f <;> simp only [checkEnvCutLoPure_eq, swMomTargetNZPure, swMomTargetNZ]

theorem checkCellDecompExtraPure_eq (k : ℕ) (c : FiniteCellCert) :
    checkCellDecompExtraPure k c = checkCellDecompExtra k c := by
  unfold checkCellDecompExtraPure checkCellDecompExtra checkGroupDecompExtraPure checkGroupDecompExtra
  have hfam : ∀ (yQ cutQ : RatQ) (g : SwitchGroupCert),
      checkFamDecompExtraPure k yQ cutQ g = checkFamDecompExtra k yQ cutQ g :=
    fun yQ cutQ g => funext (checkFamDecompExtraPure_eq k yQ cutQ g)
  simp only [headBinsForPure, headBinsFor, hfam]

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
