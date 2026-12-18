import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAudit.BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk16
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GCheckpoints001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CCheckpoints001.Archive

namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh16Slice4

set_option maxRecDepth 16384 in
def rem_0 : List FiniteCellCert := (chunk16.certs.drop 56).take 17
set_option maxRecDepth 16384 in
def sl_0 : List FiniteCellCert := rem_0.take 1
set_option maxRecDepth 16384 in
def rem_1 : List FiniteCellCert := rem_0.drop 1
set_option maxRecDepth 16384 in
def sl_1 : List FiniteCellCert := rem_1.take 1
set_option maxRecDepth 16384 in
def rem_2 : List FiniteCellCert := rem_1.drop 1
set_option maxRecDepth 16384 in
def sl_2 : List FiniteCellCert := rem_2.take 1
set_option maxRecDepth 16384 in
def rem_3 : List FiniteCellCert := rem_2.drop 1
set_option maxRecDepth 16384 in
def sl_3 : List FiniteCellCert := rem_3.take 1
set_option maxRecDepth 16384 in
def rem_4 : List FiniteCellCert := rem_3.drop 1
set_option maxRecDepth 16384 in
def sl_4 : List FiniteCellCert := rem_4.take 1
set_option maxRecDepth 16384 in
def rem_5 : List FiniteCellCert := rem_4.drop 1
set_option maxRecDepth 16384 in
def sl_5 : List FiniteCellCert := rem_5.take 1
set_option maxRecDepth 16384 in
def rem_6 : List FiniteCellCert := rem_5.drop 1
set_option maxRecDepth 16384 in
def sl_6 : List FiniteCellCert := rem_6.take 1
set_option maxRecDepth 16384 in
def rem_7 : List FiniteCellCert := rem_6.drop 1
set_option maxRecDepth 16384 in
def sl_7 : List FiniteCellCert := rem_7.take 1
set_option maxRecDepth 16384 in
def rem_8 : List FiniteCellCert := rem_7.drop 1
set_option maxRecDepth 16384 in
def sl_8 : List FiniteCellCert := rem_8.take 1
set_option maxRecDepth 16384 in
def rem_9 : List FiniteCellCert := rem_8.drop 1
set_option maxRecDepth 16384 in
def sl_9 : List FiniteCellCert := rem_9.take 1
set_option maxRecDepth 16384 in
def rem_10 : List FiniteCellCert := rem_9.drop 1
set_option maxRecDepth 16384 in
def sl_10 : List FiniteCellCert := rem_10.take 1
set_option maxRecDepth 16384 in
def rem_11 : List FiniteCellCert := rem_10.drop 1
set_option maxRecDepth 16384 in
def sl_11 : List FiniteCellCert := rem_11.take 1
set_option maxRecDepth 16384 in
def rem_12 : List FiniteCellCert := rem_11.drop 1
set_option maxRecDepth 16384 in
def sl_12 : List FiniteCellCert := rem_12.take 1
set_option maxRecDepth 16384 in
def rem_13 : List FiniteCellCert := rem_12.drop 1
set_option maxRecDepth 16384 in
def sl_13 : List FiniteCellCert := rem_13.take 1
set_option maxRecDepth 16384 in
def rem_14 : List FiniteCellCert := rem_13.drop 1
set_option maxRecDepth 16384 in
def sl_14 : List FiniteCellCert := rem_14.take 1
set_option maxRecDepth 16384 in
def rem_15 : List FiniteCellCert := rem_14.drop 1
set_option maxRecDepth 16384 in
def sl_15 : List FiniteCellCert := rem_15.take 1
set_option maxRecDepth 16384 in
def rem_16 : List FiniteCellCert := rem_15.drop 1
set_option maxRecDepth 16384 in
def sl_16 : List FiniteCellCert := rem_16.take 1
set_option maxRecDepth 16384 in
def rem_17 : List FiniteCellCert := rem_16.drop 1

set_option maxRecDepth 16384 in
theorem rem_17_nil : rem_17 = [] := by decide +kernel

def keys_0 : List (Nat × Nat) := [(111, 223)]
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_0 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_0 111 TrajT2.g_111 TrajT2.c_111 keys_0 = true := by decide +kernel
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 111 TrajT2.g_111 TrajT2.c_111 keys_0 TrajT2.g_111_eq TrajT2.c_111_eq sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

def keys_1 : List (Nat × Nat) := [(113, 224)]
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_1 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_1 113 TrajT2.g_113 TrajT2.c_113 keys_1 = true := by decide +kernel
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 113 TrajT2.g_113 TrajT2.c_113 keys_1 TrajT2.g_113_eq TrajT2.c_113_eq sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

def keys_2 : List (Nat × Nat) := [(115, 225)]
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_2 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_2 115 TrajT2.g_115 TrajT2.c_115 keys_2 = true := by decide +kernel
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 115 TrajT2.g_115 TrajT2.c_115 keys_2 TrajT2.g_115_eq TrajT2.c_115_eq sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

def keys_3 : List (Nat × Nat) := [(117, 226)]
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_3 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_3 117 TrajT2.g_117 TrajT2.c_117 keys_3 = true := by decide +kernel
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 117 TrajT2.g_117 TrajT2.c_117 keys_3 TrajT2.g_117_eq TrajT2.c_117_eq sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

def keys_4 : List (Nat × Nat) := [(119, 227)]
theorem cov_4 : sl_4.all (fun c => keys_4.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_4 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_4 119 TrajT2.g_119 TrajT2.c_119 keys_4 = true := by decide +kernel
theorem ok_4 : ∀ c ∈ sl_4, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 119 TrajT2.g_119 TrajT2.c_119 keys_4 TrajT2.g_119_eq TrajT2.c_119_eq sw_4 c hc (List.all_eq_true.mp cov_4 c hc)

def keys_5 : List (Nat × Nat) := [(120, 228)]
theorem cov_5 : sl_5.all (fun c => keys_5.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_5 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_5 120 TrajT2.g_120 TrajT2.c_120 keys_5 = true := by decide +kernel
theorem ok_5 : ∀ c ∈ sl_5, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 120 TrajT2.g_120 TrajT2.c_120 keys_5 TrajT2.g_120_eq TrajT2.c_120_eq sw_5 c hc (List.all_eq_true.mp cov_5 c hc)

def keys_6 : List (Nat × Nat) := [(122, 229)]
theorem cov_6 : sl_6.all (fun c => keys_6.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_6 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_6 122 TrajT2.g_122 TrajT2.c_122 keys_6 = true := by decide +kernel
theorem ok_6 : ∀ c ∈ sl_6, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 122 TrajT2.g_122 TrajT2.c_122 keys_6 TrajT2.g_122_eq TrajT2.c_122_eq sw_6 c hc (List.all_eq_true.mp cov_6 c hc)

def keys_7 : List (Nat × Nat) := [(124, 230)]
theorem cov_7 : sl_7.all (fun c => keys_7.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_7 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_7 124 TrajT2.g_124 TrajT2.c_124 keys_7 = true := by decide +kernel
theorem ok_7 : ∀ c ∈ sl_7, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 124 TrajT2.g_124 TrajT2.c_124 keys_7 TrajT2.g_124_eq TrajT2.c_124_eq sw_7 c hc (List.all_eq_true.mp cov_7 c hc)

def keys_8 : List (Nat × Nat) := [(126, 231)]
theorem cov_8 : sl_8.all (fun c => keys_8.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_8 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_8 126 TrajT2.g_126 TrajT2.c_126 keys_8 = true := by decide +kernel
theorem ok_8 : ∀ c ∈ sl_8, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 126 TrajT2.g_126 TrajT2.c_126 keys_8 TrajT2.g_126_eq TrajT2.c_126_eq sw_8 c hc (List.all_eq_true.mp cov_8 c hc)

def keys_9 : List (Nat × Nat) := [(128, 232)]
theorem cov_9 : sl_9.all (fun c => keys_9.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_9 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_9 128 TrajT2.g_128 TrajT2.c_128 keys_9 = true := by decide +kernel
theorem ok_9 : ∀ c ∈ sl_9, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 128 TrajT2.g_128 TrajT2.c_128 keys_9 TrajT2.g_128_eq TrajT2.c_128_eq sw_9 c hc (List.all_eq_true.mp cov_9 c hc)

def keys_10 : List (Nat × Nat) := [(130, 233)]
theorem cov_10 : sl_10.all (fun c => keys_10.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_10 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_10 130 TrajT2.g_130 TrajT2.c_130 keys_10 = true := by decide +kernel
theorem ok_10 : ∀ c ∈ sl_10, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 130 TrajT2.g_130 TrajT2.c_130 keys_10 TrajT2.g_130_eq TrajT2.c_130_eq sw_10 c hc (List.all_eq_true.mp cov_10 c hc)

def keys_11 : List (Nat × Nat) := [(132, 234)]
theorem cov_11 : sl_11.all (fun c => keys_11.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_11 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_11 132 TrajT2.g_132 TrajT2.c_132 keys_11 = true := by decide +kernel
theorem ok_11 : ∀ c ∈ sl_11, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 132 TrajT2.g_132 TrajT2.c_132 keys_11 TrajT2.g_132_eq TrajT2.c_132_eq sw_11 c hc (List.all_eq_true.mp cov_11 c hc)

def keys_12 : List (Nat × Nat) := [(134, 235)]
theorem cov_12 : sl_12.all (fun c => keys_12.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_12 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_12 134 TrajT2.g_134 TrajT2.c_134 keys_12 = true := by decide +kernel
theorem ok_12 : ∀ c ∈ sl_12, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 134 TrajT2.g_134 TrajT2.c_134 keys_12 TrajT2.g_134_eq TrajT2.c_134_eq sw_12 c hc (List.all_eq_true.mp cov_12 c hc)

def keys_13 : List (Nat × Nat) := [(136, 236)]
theorem cov_13 : sl_13.all (fun c => keys_13.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_13 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_13 136 TrajT2.g_136 TrajT2.c_136 keys_13 = true := by decide +kernel
theorem ok_13 : ∀ c ∈ sl_13, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 136 TrajT2.g_136 TrajT2.c_136 keys_13 TrajT2.g_136_eq TrajT2.c_136_eq sw_13 c hc (List.all_eq_true.mp cov_13 c hc)

def keys_14 : List (Nat × Nat) := [(138, 237)]
theorem cov_14 : sl_14.all (fun c => keys_14.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_14 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_14 138 TrajT2.g_138 TrajT2.c_138 keys_14 = true := by decide +kernel
theorem ok_14 : ∀ c ∈ sl_14, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 138 TrajT2.g_138 TrajT2.c_138 keys_14 TrajT2.g_138_eq TrajT2.c_138_eq sw_14 c hc (List.all_eq_true.mp cov_14 c hc)

def keys_15 : List (Nat × Nat) := [(140, 238)]
theorem cov_15 : sl_15.all (fun c => keys_15.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_15 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_15 140 TrajT2.g_140 TrajT2.c_140 keys_15 = true := by decide +kernel
theorem ok_15 : ∀ c ∈ sl_15, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 140 TrajT2.g_140 TrajT2.c_140 keys_15 TrajT2.g_140_eq TrajT2.c_140_eq sw_15 c hc (List.all_eq_true.mp cov_15 c hc)

def keys_16 : List (Nat × Nat) := [(142, 239)]
theorem cov_16 : sl_16.all (fun c => keys_16.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_16 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 2 961 WeightMode.linear sl_16 142 TrajT2.g_142 TrajT2.c_142 keys_16 = true := by decide +kernel
theorem ok_16 : ∀ c ∈ sl_16, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch16 142 TrajT2.g_142 TrajT2.c_142 keys_16 TrajT2.g_142_eq TrajT2.c_142_eq sw_16 c hc (List.all_eq_true.mp cov_16 c hc)

set_option maxRecDepth 16384 in
theorem rem_17_ok : ∀ c ∈ rem_17, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := by
  rw [rem_17_nil]; intro c hc; nomatch hc
set_option maxRecDepth 16384 in
theorem rem_16_ok : ∀ c ∈ rem_16, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_16 hc with
  | Or.inl h => ok_16 c h
  | Or.inr h => rem_17_ok c h
set_option maxRecDepth 16384 in
theorem rem_15_ok : ∀ c ∈ rem_15, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_15 hc with
  | Or.inl h => ok_15 c h
  | Or.inr h => rem_16_ok c h
set_option maxRecDepth 16384 in
theorem rem_14_ok : ∀ c ∈ rem_14, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_14 hc with
  | Or.inl h => ok_14 c h
  | Or.inr h => rem_15_ok c h
set_option maxRecDepth 16384 in
theorem rem_13_ok : ∀ c ∈ rem_13, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_13 hc with
  | Or.inl h => ok_13 c h
  | Or.inr h => rem_14_ok c h
set_option maxRecDepth 16384 in
theorem rem_12_ok : ∀ c ∈ rem_12, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_12 hc with
  | Or.inl h => ok_12 c h
  | Or.inr h => rem_13_ok c h
set_option maxRecDepth 16384 in
theorem rem_11_ok : ∀ c ∈ rem_11, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_11 hc with
  | Or.inl h => ok_11 c h
  | Or.inr h => rem_12_ok c h
set_option maxRecDepth 16384 in
theorem rem_10_ok : ∀ c ∈ rem_10, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_10 hc with
  | Or.inl h => ok_10 c h
  | Or.inr h => rem_11_ok c h
set_option maxRecDepth 16384 in
theorem rem_9_ok : ∀ c ∈ rem_9, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_9 hc with
  | Or.inl h => ok_9 c h
  | Or.inr h => rem_10_ok c h
set_option maxRecDepth 16384 in
theorem rem_8_ok : ∀ c ∈ rem_8, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_8 hc with
  | Or.inl h => ok_8 c h
  | Or.inr h => rem_9_ok c h
set_option maxRecDepth 16384 in
theorem rem_7_ok : ∀ c ∈ rem_7, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_7 hc with
  | Or.inl h => ok_7 c h
  | Or.inr h => rem_8_ok c h
set_option maxRecDepth 16384 in
theorem rem_6_ok : ∀ c ∈ rem_6, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_6 hc with
  | Or.inl h => ok_6 c h
  | Or.inr h => rem_7_ok c h
set_option maxRecDepth 16384 in
theorem rem_5_ok : ∀ c ∈ rem_5, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_5 hc with
  | Or.inl h => ok_5 c h
  | Or.inr h => rem_6_ok c h
set_option maxRecDepth 16384 in
theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_4 hc with
  | Or.inl h => ok_4 c h
  | Or.inr h => rem_5_ok c h
set_option maxRecDepth 16384 in
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
set_option maxRecDepth 16384 in
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
set_option maxRecDepth 16384 in
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
set_option maxRecDepth 16384 in
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h

set_option maxRecDepth 16384 in
theorem cells_ok : ∀ c ∈ (chunk16.certs.drop 56).take 17, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := by
  intro c hc
  exact rem_0_ok c hc

end OrdCh16Slice4
end BuchstabSwitchingK2.FiniteSlabs
