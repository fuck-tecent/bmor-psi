import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAudit.BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk15
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GCheckpoints001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4CCheckpoints001.Archive

namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh15Slice2

set_option maxRecDepth 16384 in
def rem_0 : List FiniteCellCert := (chunk15.certs.drop 50).take 24
set_option maxRecDepth 16384 in
def sl_0 : List FiniteCellCert := rem_0.take 2
set_option maxRecDepth 16384 in
def rem_1 : List FiniteCellCert := rem_0.drop 2
set_option maxRecDepth 16384 in
def sl_1 : List FiniteCellCert := rem_1.take 1
set_option maxRecDepth 16384 in
def rem_2 : List FiniteCellCert := rem_1.drop 1
set_option maxRecDepth 16384 in
def sl_2 : List FiniteCellCert := rem_2.take 1
set_option maxRecDepth 16384 in
def rem_3 : List FiniteCellCert := rem_2.drop 1
set_option maxRecDepth 16384 in
def sl_3 : List FiniteCellCert := rem_3.take 2
set_option maxRecDepth 16384 in
def rem_4 : List FiniteCellCert := rem_3.drop 2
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
def sl_7 : List FiniteCellCert := rem_7.take 2
set_option maxRecDepth 16384 in
def rem_8 : List FiniteCellCert := rem_7.drop 2
set_option maxRecDepth 16384 in
def sl_8 : List FiniteCellCert := rem_8.take 1
set_option maxRecDepth 16384 in
def rem_9 : List FiniteCellCert := rem_8.drop 1
set_option maxRecDepth 16384 in
def sl_9 : List FiniteCellCert := rem_9.take 1
set_option maxRecDepth 16384 in
def rem_10 : List FiniteCellCert := rem_9.drop 1
set_option maxRecDepth 16384 in
def sl_10 : List FiniteCellCert := rem_10.take 2
set_option maxRecDepth 16384 in
def rem_11 : List FiniteCellCert := rem_10.drop 2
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
def sl_17 : List FiniteCellCert := rem_17.take 1
set_option maxRecDepth 16384 in
def rem_18 : List FiniteCellCert := rem_17.drop 1
set_option maxRecDepth 16384 in
def sl_18 : List FiniteCellCert := rem_18.take 1
set_option maxRecDepth 16384 in
def rem_19 : List FiniteCellCert := rem_18.drop 1
set_option maxRecDepth 16384 in
def sl_19 : List FiniteCellCert := rem_19.take 1
set_option maxRecDepth 16384 in
def rem_20 : List FiniteCellCert := rem_19.drop 1

set_option maxRecDepth 16384 in
theorem rem_20_nil : rem_20 = [] := by decide +kernel

def keys_0 : List (Nat × Nat) := [(89, 152)]
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_0 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_0 89 TrajT4.g_89 TrajT4.c_89 keys_0 = true := by decide +kernel
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 89 TrajT4.g_89 TrajT4.c_89 keys_0 TrajT4.g_89_eq TrajT4.c_89_eq sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

def keys_1 : List (Nat × Nat) := [(90, 153)]
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_1 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_1 90 TrajT4.g_90 TrajT4.c_90 keys_1 = true := by decide +kernel
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 90 TrajT4.g_90 TrajT4.c_90 keys_1 TrajT4.g_90_eq TrajT4.c_90_eq sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

def keys_2 : List (Nat × Nat) := [(91, 154)]
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_2 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_2 91 TrajT4.g_91 TrajT4.c_91 keys_2 = true := by decide +kernel
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 91 TrajT4.g_91 TrajT4.c_91 keys_2 TrajT4.g_91_eq TrajT4.c_91_eq sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

def keys_3 : List (Nat × Nat) := [(92, 155)]
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_3 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_3 92 TrajT4.g_92 TrajT4.c_92 keys_3 = true := by decide +kernel
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 92 TrajT4.g_92 TrajT4.c_92 keys_3 TrajT4.g_92_eq TrajT4.c_92_eq sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

def keys_4 : List (Nat × Nat) := [(93, 156)]
theorem cov_4 : sl_4.all (fun c => keys_4.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_4 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_4 93 TrajT4.g_93 TrajT4.c_93 keys_4 = true := by decide +kernel
theorem ok_4 : ∀ c ∈ sl_4, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 93 TrajT4.g_93 TrajT4.c_93 keys_4 TrajT4.g_93_eq TrajT4.c_93_eq sw_4 c hc (List.all_eq_true.mp cov_4 c hc)

def keys_5 : List (Nat × Nat) := [(94, 157)]
theorem cov_5 : sl_5.all (fun c => keys_5.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_5 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_5 94 TrajT4.g_94 TrajT4.c_94 keys_5 = true := by decide +kernel
theorem ok_5 : ∀ c ∈ sl_5, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 94 TrajT4.g_94 TrajT4.c_94 keys_5 TrajT4.g_94_eq TrajT4.c_94_eq sw_5 c hc (List.all_eq_true.mp cov_5 c hc)

def keys_6 : List (Nat × Nat) := [(95, 158)]
theorem cov_6 : sl_6.all (fun c => keys_6.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_6 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_6 95 TrajT4.g_95 TrajT4.c_95 keys_6 = true := by decide +kernel
theorem ok_6 : ∀ c ∈ sl_6, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 95 TrajT4.g_95 TrajT4.c_95 keys_6 TrajT4.g_95_eq TrajT4.c_95_eq sw_6 c hc (List.all_eq_true.mp cov_6 c hc)

def keys_7 : List (Nat × Nat) := [(96, 159)]
theorem cov_7 : sl_7.all (fun c => keys_7.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_7 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_7 96 TrajT4.g_96 TrajT4.c_96 keys_7 = true := by decide +kernel
theorem ok_7 : ∀ c ∈ sl_7, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 96 TrajT4.g_96 TrajT4.c_96 keys_7 TrajT4.g_96_eq TrajT4.c_96_eq sw_7 c hc (List.all_eq_true.mp cov_7 c hc)

def keys_8 : List (Nat × Nat) := [(97, 160)]
theorem cov_8 : sl_8.all (fun c => keys_8.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_8 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_8 97 TrajT4.g_97 TrajT4.c_97 keys_8 = true := by decide +kernel
theorem ok_8 : ∀ c ∈ sl_8, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 97 TrajT4.g_97 TrajT4.c_97 keys_8 TrajT4.g_97_eq TrajT4.c_97_eq sw_8 c hc (List.all_eq_true.mp cov_8 c hc)

def keys_9 : List (Nat × Nat) := [(98, 161)]
theorem cov_9 : sl_9.all (fun c => keys_9.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_9 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_9 98 TrajT4.g_98 TrajT4.c_98 keys_9 = true := by decide +kernel
theorem ok_9 : ∀ c ∈ sl_9, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 98 TrajT4.g_98 TrajT4.c_98 keys_9 TrajT4.g_98_eq TrajT4.c_98_eq sw_9 c hc (List.all_eq_true.mp cov_9 c hc)

def keys_10 : List (Nat × Nat) := [(99, 162)]
theorem cov_10 : sl_10.all (fun c => keys_10.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_10 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_10 99 TrajT4.g_99 TrajT4.c_99 keys_10 = true := by decide +kernel
theorem ok_10 : ∀ c ∈ sl_10, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 99 TrajT4.g_99 TrajT4.c_99 keys_10 TrajT4.g_99_eq TrajT4.c_99_eq sw_10 c hc (List.all_eq_true.mp cov_10 c hc)

def keys_11 : List (Nat × Nat) := [(100, 163)]
theorem cov_11 : sl_11.all (fun c => keys_11.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_11 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_11 100 TrajT4.g_100 TrajT4.c_100 keys_11 = true := by decide +kernel
theorem ok_11 : ∀ c ∈ sl_11, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 100 TrajT4.g_100 TrajT4.c_100 keys_11 TrajT4.g_100_eq TrajT4.c_100_eq sw_11 c hc (List.all_eq_true.mp cov_11 c hc)

def keys_12 : List (Nat × Nat) := [(101, 164)]
theorem cov_12 : sl_12.all (fun c => keys_12.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_12 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_12 101 TrajT4.g_101 TrajT4.c_101 keys_12 = true := by decide +kernel
theorem ok_12 : ∀ c ∈ sl_12, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 101 TrajT4.g_101 TrajT4.c_101 keys_12 TrajT4.g_101_eq TrajT4.c_101_eq sw_12 c hc (List.all_eq_true.mp cov_12 c hc)

def keys_13 : List (Nat × Nat) := [(102, 165)]
theorem cov_13 : sl_13.all (fun c => keys_13.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_13 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_13 102 TrajT4.g_102 TrajT4.c_102 keys_13 = true := by decide +kernel
theorem ok_13 : ∀ c ∈ sl_13, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 102 TrajT4.g_102 TrajT4.c_102 keys_13 TrajT4.g_102_eq TrajT4.c_102_eq sw_13 c hc (List.all_eq_true.mp cov_13 c hc)

def keys_14 : List (Nat × Nat) := [(103, 166)]
theorem cov_14 : sl_14.all (fun c => keys_14.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_14 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_14 103 TrajT4.g_103 TrajT4.c_103 keys_14 = true := by decide +kernel
theorem ok_14 : ∀ c ∈ sl_14, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 103 TrajT4.g_103 TrajT4.c_103 keys_14 TrajT4.g_103_eq TrajT4.c_103_eq sw_14 c hc (List.all_eq_true.mp cov_14 c hc)

def keys_15 : List (Nat × Nat) := [(104, 167)]
theorem cov_15 : sl_15.all (fun c => keys_15.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_15 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_15 104 TrajT4.g_104 TrajT4.c_104 keys_15 = true := by decide +kernel
theorem ok_15 : ∀ c ∈ sl_15, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 104 TrajT4.g_104 TrajT4.c_104 keys_15 TrajT4.g_104_eq TrajT4.c_104_eq sw_15 c hc (List.all_eq_true.mp cov_15 c hc)

def keys_16 : List (Nat × Nat) := [(105, 168)]
theorem cov_16 : sl_16.all (fun c => keys_16.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_16 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_16 105 TrajT4.g_105 TrajT4.c_105 keys_16 = true := by decide +kernel
theorem ok_16 : ∀ c ∈ sl_16, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 105 TrajT4.g_105 TrajT4.c_105 keys_16 TrajT4.g_105_eq TrajT4.c_105_eq sw_16 c hc (List.all_eq_true.mp cov_16 c hc)

def keys_17 : List (Nat × Nat) := [(106, 169)]
theorem cov_17 : sl_17.all (fun c => keys_17.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_17 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_17 106 TrajT4.g_106 TrajT4.c_106 keys_17 = true := by decide +kernel
theorem ok_17 : ∀ c ∈ sl_17, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 106 TrajT4.g_106 TrajT4.c_106 keys_17 TrajT4.g_106_eq TrajT4.c_106_eq sw_17 c hc (List.all_eq_true.mp cov_17 c hc)

def keys_18 : List (Nat × Nat) := [(107, 170)]
theorem cov_18 : sl_18.all (fun c => keys_18.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_18 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_18 107 TrajT4.g_107 TrajT4.c_107 keys_18 = true := by decide +kernel
theorem ok_18 : ∀ c ∈ sl_18, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 107 TrajT4.g_107 TrajT4.c_107 keys_18 TrajT4.g_107_eq TrajT4.c_107_eq sw_18 c hc (List.all_eq_true.mp cov_18 c hc)

def keys_19 : List (Nat × Nat) := [(108, 171)]
theorem cov_19 : sl_19.all (fun c => keys_19.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_19 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_19 108 TrajT4.g_108 TrajT4.c_108 keys_19 = true := by decide +kernel
theorem ok_19 : ∀ c ∈ sl_19, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 108 TrajT4.g_108 TrajT4.c_108 keys_19 TrajT4.g_108_eq TrajT4.c_108_eq sw_19 c hc (List.all_eq_true.mp cov_19 c hc)

set_option maxRecDepth 16384 in
theorem rem_20_ok : ∀ c ∈ rem_20, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := by
  rw [rem_20_nil]; intro c hc; nomatch hc
set_option maxRecDepth 16384 in
theorem rem_19_ok : ∀ c ∈ rem_19, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_19 hc with
  | Or.inl h => ok_19 c h
  | Or.inr h => rem_20_ok c h
set_option maxRecDepth 16384 in
theorem rem_18_ok : ∀ c ∈ rem_18, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_18 hc with
  | Or.inl h => ok_18 c h
  | Or.inr h => rem_19_ok c h
set_option maxRecDepth 16384 in
theorem rem_17_ok : ∀ c ∈ rem_17, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_17 hc with
  | Or.inl h => ok_17 c h
  | Or.inr h => rem_18_ok c h
set_option maxRecDepth 16384 in
theorem rem_16_ok : ∀ c ∈ rem_16, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_16 hc with
  | Or.inl h => ok_16 c h
  | Or.inr h => rem_17_ok c h
set_option maxRecDepth 16384 in
theorem rem_15_ok : ∀ c ∈ rem_15, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_15 hc with
  | Or.inl h => ok_15 c h
  | Or.inr h => rem_16_ok c h
set_option maxRecDepth 16384 in
theorem rem_14_ok : ∀ c ∈ rem_14, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_14 hc with
  | Or.inl h => ok_14 c h
  | Or.inr h => rem_15_ok c h
set_option maxRecDepth 16384 in
theorem rem_13_ok : ∀ c ∈ rem_13, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_13 hc with
  | Or.inl h => ok_13 c h
  | Or.inr h => rem_14_ok c h
set_option maxRecDepth 16384 in
theorem rem_12_ok : ∀ c ∈ rem_12, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_12 hc with
  | Or.inl h => ok_12 c h
  | Or.inr h => rem_13_ok c h
set_option maxRecDepth 16384 in
theorem rem_11_ok : ∀ c ∈ rem_11, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_11 hc with
  | Or.inl h => ok_11 c h
  | Or.inr h => rem_12_ok c h
set_option maxRecDepth 16384 in
theorem rem_10_ok : ∀ c ∈ rem_10, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_10 hc with
  | Or.inl h => ok_10 c h
  | Or.inr h => rem_11_ok c h
set_option maxRecDepth 16384 in
theorem rem_9_ok : ∀ c ∈ rem_9, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_9 hc with
  | Or.inl h => ok_9 c h
  | Or.inr h => rem_10_ok c h
set_option maxRecDepth 16384 in
theorem rem_8_ok : ∀ c ∈ rem_8, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_8 hc with
  | Or.inl h => ok_8 c h
  | Or.inr h => rem_9_ok c h
set_option maxRecDepth 16384 in
theorem rem_7_ok : ∀ c ∈ rem_7, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_7 hc with
  | Or.inl h => ok_7 c h
  | Or.inr h => rem_8_ok c h
set_option maxRecDepth 16384 in
theorem rem_6_ok : ∀ c ∈ rem_6, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_6 hc with
  | Or.inl h => ok_6 c h
  | Or.inr h => rem_7_ok c h
set_option maxRecDepth 16384 in
theorem rem_5_ok : ∀ c ∈ rem_5, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_5 hc with
  | Or.inl h => ok_5 c h
  | Or.inr h => rem_6_ok c h
set_option maxRecDepth 16384 in
theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_4 hc with
  | Or.inl h => ok_4 c h
  | Or.inr h => rem_5_ok c h
set_option maxRecDepth 16384 in
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
set_option maxRecDepth 16384 in
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
set_option maxRecDepth 16384 in
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
set_option maxRecDepth 16384 in
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h

set_option maxRecDepth 16384 in
theorem cells_ok : ∀ c ∈ (chunk15.certs.drop 50).take 24, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := by
  intro c hc
  exact rem_0_ok c hc

end OrdCh15Slice2
end BuchstabSwitchingK2.FiniteSlabs
