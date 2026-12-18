import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAudit.BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk09
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightQuadGap.Checkpoints
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightQuadCount.Checkpoints
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightFold47.Checkpoints
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightFold47Primitive.Checkpoints
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightFold19.Checkpoints
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightFold19Primitive.Checkpoints


namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh09Internal

set_option maxRecDepth 16384 in
def rem_0 : List FiniteCellCert := chunk09.certs
set_option maxRecDepth 16384 in
def sl_0 : List FiniteCellCert := rem_0.take 16
set_option maxRecDepth 16384 in
def rem_1 : List FiniteCellCert := rem_0.drop 16
set_option maxRecDepth 16384 in
def sl_1 : List FiniteCellCert := rem_1.take 14
set_option maxRecDepth 16384 in
def rem_2 : List FiniteCellCert := rem_1.drop 14
set_option maxRecDepth 16384 in
def sl_2 : List FiniteCellCert := rem_2.take 25
set_option maxRecDepth 16384 in
def rem_3 : List FiniteCellCert := rem_2.drop 25
set_option maxRecDepth 16384 in
def sl_3 : List FiniteCellCert := rem_3.take 30
set_option maxRecDepth 16384 in
def rem_4 : List FiniteCellCert := rem_3.drop 30
set_option maxRecDepth 16384 in
def sl_4 : List FiniteCellCert := rem_4.take 3
set_option maxRecDepth 16384 in
def rem_5 : List FiniteCellCert := rem_4.drop 3
set_option maxRecDepth 16384 in
def sl_5 : List FiniteCellCert := rem_5.take 21
set_option maxRecDepth 16384 in
def rem_6 : List FiniteCellCert := rem_5.drop 21
set_option maxRecDepth 16384 in
def sl_6 : List FiniteCellCert := rem_6.take 15
set_option maxRecDepth 16384 in
def rem_7 : List FiniteCellCert := rem_6.drop 15
set_option maxRecDepth 16384 in
theorem rem_7_nil : rem_7 = [] := by decide +kernel

set_option maxRecDepth 16384 in
def keys_0 : List (Nat × Nat) := [(67, 42)]
set_option maxRecDepth 16384 in
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem sw_0 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk09.dpTab (fun _ => 0) 8 47 457 sl_0 67 TrajT8Q.g_67 TrajT8Q.c_67 TrajF8Q_47_0.f_67 TrajF8Q_47_P.f_67 keys_0 = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk09.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 67 TrajT8Q.g_67 TrajT8Q.c_67 TrajF8Q_47_0.f_67 TrajF8Q_47_P.f_67 keys_0 (by decide) TrajT8Q.g_67_eq TrajT8Q.c_67_eq TrajF8Q_47_0.f_67_eq TrajF8Q_47_P.f_67_eq sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

set_option maxRecDepth 16384 in
def keys_1 : List (Nat × Nat) := [(68, 43)]
set_option maxRecDepth 16384 in
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem sw_1 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk09.dpTab (fun _ => 0) 8 47 457 sl_1 68 TrajT8Q.g_68 TrajT8Q.c_68 TrajF8Q_47_0.f_68 TrajF8Q_47_P.f_68 keys_1 = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk09.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 68 TrajT8Q.g_68 TrajT8Q.c_68 TrajF8Q_47_0.f_68 TrajF8Q_47_P.f_68 keys_1 (by decide) TrajT8Q.g_68_eq TrajT8Q.c_68_eq TrajF8Q_47_0.f_68_eq TrajF8Q_47_P.f_68_eq sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

set_option maxRecDepth 16384 in
def keys_2 : List (Nat × Nat) := [(68, 44)]
set_option maxRecDepth 16384 in
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 8 19 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem sw_2 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk09.dpTab (fun _ => 0) 8 19 457 sl_2 68 TrajT8Q.g_68 TrajT8Q.c_68 TrajF8Q_19_0.f_68 TrajF8Q_19_P.f_68 keys_2 = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk09.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 68 TrajT8Q.g_68 TrajT8Q.c_68 TrajF8Q_19_0.f_68 TrajF8Q_19_P.f_68 keys_2 (by decide) TrajT8Q.g_68_eq TrajT8Q.c_68_eq TrajF8Q_19_0.f_68_eq TrajF8Q_19_P.f_68_eq sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

set_option maxRecDepth 16384 in
def keys_3 : List (Nat × Nat) := [(69, 45)]
set_option maxRecDepth 16384 in
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 8 19 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem sw_3 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk09.dpTab (fun _ => 0) 8 19 457 sl_3 69 TrajT8Q.g_69 TrajT8Q.c_69 TrajF8Q_19_0.f_69 TrajF8Q_19_P.f_69 keys_3 = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk09.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 69 TrajT8Q.g_69 TrajT8Q.c_69 TrajF8Q_19_0.f_69 TrajF8Q_19_P.f_69 keys_3 (by decide) TrajT8Q.g_69_eq TrajT8Q.c_69_eq TrajF8Q_19_0.f_69_eq TrajF8Q_19_P.f_69_eq sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

set_option maxRecDepth 16384 in
def keys_4 : List (Nat × Nat) := [(69, 45)]
set_option maxRecDepth 16384 in
theorem cov_4 : sl_4.all (fun c => keys_4.any (fun k => cellMatchesKey 8 19 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem sw_4 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk09.dpTab (fun _ => 0) 8 19 457 sl_4 69 TrajT8Q.g_69 TrajT8Q.c_69 TrajF8Q_19_0.f_69 TrajF8Q_19_P.f_69 keys_4 = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem ok_4 : ∀ c ∈ sl_4, OrdCellCertOK sharedGridsExt chunk09.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 69 TrajT8Q.g_69 TrajT8Q.c_69 TrajF8Q_19_0.f_69 TrajF8Q_19_P.f_69 keys_4 (by decide) TrajT8Q.g_69_eq TrajT8Q.c_69_eq TrajF8Q_19_0.f_69_eq TrajF8Q_19_P.f_69_eq sw_4 c hc (List.all_eq_true.mp cov_4 c hc)

set_option maxRecDepth 16384 in
def keys_5 : List (Nat × Nat) := [(70, 46)]
set_option maxRecDepth 16384 in
theorem cov_5 : sl_5.all (fun c => keys_5.any (fun k => cellMatchesKey 8 19 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem sw_5 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk09.dpTab (fun _ => 0) 8 19 457 sl_5 70 TrajT8Q.g_70 TrajT8Q.c_70 TrajF8Q_19_0.f_70 TrajF8Q_19_P.f_70 keys_5 = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem ok_5 : ∀ c ∈ sl_5, OrdCellCertOK sharedGridsExt chunk09.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 70 TrajT8Q.g_70 TrajT8Q.c_70 TrajF8Q_19_0.f_70 TrajF8Q_19_P.f_70 keys_5 (by decide) TrajT8Q.g_70_eq TrajT8Q.c_70_eq TrajF8Q_19_0.f_70_eq TrajF8Q_19_P.f_70_eq sw_5 c hc (List.all_eq_true.mp cov_5 c hc)

set_option maxRecDepth 16384 in
def keys_6 : List (Nat × Nat) := [(71, 47)]
set_option maxRecDepth 16384 in
theorem cov_6 : sl_6.all (fun c => keys_6.any (fun k => cellMatchesKey 8 19 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem sw_6 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk09.dpTab (fun _ => 0) 8 19 457 sl_6 71 TrajT8Q.g_71 TrajT8Q.c_71 TrajF8Q_19_0.f_71 TrajF8Q_19_P.f_71 keys_6 = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem ok_6 : ∀ c ∈ sl_6, OrdCellCertOK sharedGridsExt chunk09.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 71 TrajT8Q.g_71 TrajT8Q.c_71 TrajF8Q_19_0.f_71 TrajF8Q_19_P.f_71 keys_6 (by decide) TrajT8Q.g_71_eq TrajT8Q.c_71_eq TrajF8Q_19_0.f_71_eq TrajF8Q_19_P.f_71_eq sw_6 c hc (List.all_eq_true.mp cov_6 c hc)

set_option maxRecDepth 16384 in
theorem rem_7_ok : ∀ c ∈ rem_7, OrdCellCertOK sharedGridsExt chunk09.dpTab (fun _ => 0) c := by
  rw [rem_7_nil]; intro c hc; nomatch hc
set_option maxRecDepth 16384 in
theorem rem_6_ok : ∀ c ∈ rem_6, OrdCellCertOK sharedGridsExt chunk09.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 15 rem_6 hc with
  | Or.inl h => ok_6 c h
  | Or.inr h => rem_7_ok c h
set_option maxRecDepth 16384 in
theorem rem_5_ok : ∀ c ∈ rem_5, OrdCellCertOK sharedGridsExt chunk09.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 21 rem_5 hc with
  | Or.inl h => ok_5 c h
  | Or.inr h => rem_6_ok c h
set_option maxRecDepth 16384 in
theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk09.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_4 hc with
  | Or.inl h => ok_4 c h
  | Or.inr h => rem_5_ok c h
set_option maxRecDepth 16384 in
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk09.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 30 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
set_option maxRecDepth 16384 in
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk09.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 25 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
set_option maxRecDepth 16384 in
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk09.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 14 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
set_option maxRecDepth 16384 in
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk09.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 16 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h
end OrdCh09Internal

set_option maxRecDepth 16384 in
theorem ordCh09_valid : ∀ (tml : Nat → Int), ∀ c ∈ chunk09.certs, OrdCellCertOK sharedGridsExt chunk09.dpTab tml c :=
  fun tml c hc => ordCellCertOK_congr_noPruned noPruned_ch09 (OrdCh09Internal.rem_0_ok c hc)

end BuchstabSwitchingK2.FiniteSlabs
