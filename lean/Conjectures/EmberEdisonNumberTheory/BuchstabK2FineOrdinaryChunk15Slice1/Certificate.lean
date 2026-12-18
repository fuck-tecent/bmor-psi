import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAudit.BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk15
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGCheckpoints001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LCCheckpoints001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GCheckpoints001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4CCheckpoints001.Archive

namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh15Slice1

set_option maxRecDepth 16384 in
def rem_0 : List FiniteCellCert := (chunk15.certs.drop 0).take 50
set_option maxRecDepth 16384 in
def sl_0 : List FiniteCellCert := rem_0.take 1
set_option maxRecDepth 16384 in
def rem_1 : List FiniteCellCert := rem_0.drop 1
set_option maxRecDepth 16384 in
def sl_1 : List FiniteCellCert := rem_1.take 3
set_option maxRecDepth 16384 in
def rem_2 : List FiniteCellCert := rem_1.drop 3
set_option maxRecDepth 16384 in
def sl_2 : List FiniteCellCert := rem_2.take 3
set_option maxRecDepth 16384 in
def rem_3 : List FiniteCellCert := rem_2.drop 3
set_option maxRecDepth 16384 in
def sl_3 : List FiniteCellCert := rem_3.take 2
set_option maxRecDepth 16384 in
def rem_4 : List FiniteCellCert := rem_3.drop 2
set_option maxRecDepth 16384 in
def sl_4 : List FiniteCellCert := rem_4.take 3
set_option maxRecDepth 16384 in
def rem_5 : List FiniteCellCert := rem_4.drop 3
set_option maxRecDepth 16384 in
def sl_5 : List FiniteCellCert := rem_5.take 2
set_option maxRecDepth 16384 in
def rem_6 : List FiniteCellCert := rem_5.drop 2
set_option maxRecDepth 16384 in
def sl_6 : List FiniteCellCert := rem_6.take 3
set_option maxRecDepth 16384 in
def rem_7 : List FiniteCellCert := rem_6.drop 3
set_option maxRecDepth 16384 in
def sl_7 : List FiniteCellCert := rem_7.take 3
set_option maxRecDepth 16384 in
def rem_8 : List FiniteCellCert := rem_7.drop 3
set_option maxRecDepth 16384 in
def sl_8 : List FiniteCellCert := rem_8.take 2
set_option maxRecDepth 16384 in
def rem_9 : List FiniteCellCert := rem_8.drop 2
set_option maxRecDepth 16384 in
def sl_9 : List FiniteCellCert := rem_9.take 3
set_option maxRecDepth 16384 in
def rem_10 : List FiniteCellCert := rem_9.drop 3
set_option maxRecDepth 16384 in
def sl_10 : List FiniteCellCert := rem_10.take 2
set_option maxRecDepth 16384 in
def rem_11 : List FiniteCellCert := rem_10.drop 2
set_option maxRecDepth 16384 in
def sl_11 : List FiniteCellCert := rem_11.take 3
set_option maxRecDepth 16384 in
def rem_12 : List FiniteCellCert := rem_11.drop 3
set_option maxRecDepth 16384 in
def sl_12 : List FiniteCellCert := rem_12.take 3
set_option maxRecDepth 16384 in
def rem_13 : List FiniteCellCert := rem_12.drop 3
set_option maxRecDepth 16384 in
def sl_13 : List FiniteCellCert := rem_13.take 2
set_option maxRecDepth 16384 in
def rem_14 : List FiniteCellCert := rem_13.drop 2
set_option maxRecDepth 16384 in
def sl_14 : List FiniteCellCert := rem_14.take 3
set_option maxRecDepth 16384 in
def rem_15 : List FiniteCellCert := rem_14.drop 3
set_option maxRecDepth 16384 in
def sl_15 : List FiniteCellCert := rem_15.take 2
set_option maxRecDepth 16384 in
def rem_16 : List FiniteCellCert := rem_15.drop 2
set_option maxRecDepth 16384 in
def sl_16 : List FiniteCellCert := rem_16.take 3
set_option maxRecDepth 16384 in
def rem_17 : List FiniteCellCert := rem_16.drop 3
set_option maxRecDepth 16384 in
def sl_17 : List FiniteCellCert := rem_17.take 3
set_option maxRecDepth 16384 in
def rem_18 : List FiniteCellCert := rem_17.drop 3
set_option maxRecDepth 16384 in
def sl_18 : List FiniteCellCert := rem_18.take 2
set_option maxRecDepth 16384 in
def rem_19 : List FiniteCellCert := rem_18.drop 2
set_option maxRecDepth 16384 in
def sl_19 : List FiniteCellCert := rem_19.take 1
set_option maxRecDepth 16384 in
def rem_20 : List FiniteCellCert := rem_19.drop 1
set_option maxRecDepth 16384 in
def sl_20 : List FiniteCellCert := rem_20.take 1
set_option maxRecDepth 16384 in
def rem_21 : List FiniteCellCert := rem_20.drop 1

set_option maxRecDepth 16384 in
theorem rem_21_nil : rem_21 = [] := by decide +kernel

def keys_0 : List (Nat × Nat) := [(156, 131)]
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_0 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_0 156 TrajT8L.g_156 TrajT8L.c_156 keys_0 = true := by decide +kernel
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 156 TrajT8L.g_156 TrajT8L.c_156 keys_0 TrajT8L.g_156_eq TrajT8L.c_156_eq sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

def keys_1 : List (Nat × Nat) := [(157, 132)]
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_1 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_1 157 TrajT8L.g_157 TrajT8L.c_157 keys_1 = true := by decide +kernel
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 157 TrajT8L.g_157 TrajT8L.c_157 keys_1 TrajT8L.g_157_eq TrajT8L.c_157_eq sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

def keys_2 : List (Nat × Nat) := [(158, 133)]
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_2 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_2 158 TrajT8L.g_158 TrajT8L.c_158 keys_2 = true := by decide +kernel
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 158 TrajT8L.g_158 TrajT8L.c_158 keys_2 TrajT8L.g_158_eq TrajT8L.c_158_eq sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

def keys_3 : List (Nat × Nat) := [(159, 134)]
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_3 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_3 159 TrajT8L.g_159 TrajT8L.c_159 keys_3 = true := by decide +kernel
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 159 TrajT8L.g_159 TrajT8L.c_159 keys_3 TrajT8L.g_159_eq TrajT8L.c_159_eq sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

def keys_4 : List (Nat × Nat) := [(160, 135)]
theorem cov_4 : sl_4.all (fun c => keys_4.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_4 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_4 160 TrajT8L.g_160 TrajT8L.c_160 keys_4 = true := by decide +kernel
theorem ok_4 : ∀ c ∈ sl_4, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 160 TrajT8L.g_160 TrajT8L.c_160 keys_4 TrajT8L.g_160_eq TrajT8L.c_160_eq sw_4 c hc (List.all_eq_true.mp cov_4 c hc)

def keys_5 : List (Nat × Nat) := [(161, 136)]
theorem cov_5 : sl_5.all (fun c => keys_5.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_5 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_5 161 TrajT8L.g_161 TrajT8L.c_161 keys_5 = true := by decide +kernel
theorem ok_5 : ∀ c ∈ sl_5, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 161 TrajT8L.g_161 TrajT8L.c_161 keys_5 TrajT8L.g_161_eq TrajT8L.c_161_eq sw_5 c hc (List.all_eq_true.mp cov_5 c hc)

def keys_6 : List (Nat × Nat) := [(162, 137)]
theorem cov_6 : sl_6.all (fun c => keys_6.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_6 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_6 162 TrajT8L.g_162 TrajT8L.c_162 keys_6 = true := by decide +kernel
theorem ok_6 : ∀ c ∈ sl_6, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 162 TrajT8L.g_162 TrajT8L.c_162 keys_6 TrajT8L.g_162_eq TrajT8L.c_162_eq sw_6 c hc (List.all_eq_true.mp cov_6 c hc)

def keys_7 : List (Nat × Nat) := [(163, 138)]
theorem cov_7 : sl_7.all (fun c => keys_7.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_7 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_7 163 TrajT8L.g_163 TrajT8L.c_163 keys_7 = true := by decide +kernel
theorem ok_7 : ∀ c ∈ sl_7, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 163 TrajT8L.g_163 TrajT8L.c_163 keys_7 TrajT8L.g_163_eq TrajT8L.c_163_eq sw_7 c hc (List.all_eq_true.mp cov_7 c hc)

def keys_8 : List (Nat × Nat) := [(164, 139)]
theorem cov_8 : sl_8.all (fun c => keys_8.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_8 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_8 164 TrajT8L.g_164 TrajT8L.c_164 keys_8 = true := by decide +kernel
theorem ok_8 : ∀ c ∈ sl_8, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 164 TrajT8L.g_164 TrajT8L.c_164 keys_8 TrajT8L.g_164_eq TrajT8L.c_164_eq sw_8 c hc (List.all_eq_true.mp cov_8 c hc)

def keys_9 : List (Nat × Nat) := [(165, 140)]
theorem cov_9 : sl_9.all (fun c => keys_9.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_9 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_9 165 TrajT8L.g_165 TrajT8L.c_165 keys_9 = true := by decide +kernel
theorem ok_9 : ∀ c ∈ sl_9, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 165 TrajT8L.g_165 TrajT8L.c_165 keys_9 TrajT8L.g_165_eq TrajT8L.c_165_eq sw_9 c hc (List.all_eq_true.mp cov_9 c hc)

def keys_10 : List (Nat × Nat) := [(166, 141)]
theorem cov_10 : sl_10.all (fun c => keys_10.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_10 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_10 166 TrajT8L.g_166 TrajT8L.c_166 keys_10 = true := by decide +kernel
theorem ok_10 : ∀ c ∈ sl_10, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 166 TrajT8L.g_166 TrajT8L.c_166 keys_10 TrajT8L.g_166_eq TrajT8L.c_166_eq sw_10 c hc (List.all_eq_true.mp cov_10 c hc)

def keys_11 : List (Nat × Nat) := [(167, 142)]
theorem cov_11 : sl_11.all (fun c => keys_11.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_11 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_11 167 TrajT8L.g_167 TrajT8L.c_167 keys_11 = true := by decide +kernel
theorem ok_11 : ∀ c ∈ sl_11, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 167 TrajT8L.g_167 TrajT8L.c_167 keys_11 TrajT8L.g_167_eq TrajT8L.c_167_eq sw_11 c hc (List.all_eq_true.mp cov_11 c hc)

def keys_12 : List (Nat × Nat) := [(168, 143)]
theorem cov_12 : sl_12.all (fun c => keys_12.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_12 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_12 168 TrajT8L.g_168 TrajT8L.c_168 keys_12 = true := by decide +kernel
theorem ok_12 : ∀ c ∈ sl_12, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 168 TrajT8L.g_168 TrajT8L.c_168 keys_12 TrajT8L.g_168_eq TrajT8L.c_168_eq sw_12 c hc (List.all_eq_true.mp cov_12 c hc)

def keys_13 : List (Nat × Nat) := [(169, 144)]
theorem cov_13 : sl_13.all (fun c => keys_13.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_13 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_13 169 TrajT8L.g_169 TrajT8L.c_169 keys_13 = true := by decide +kernel
theorem ok_13 : ∀ c ∈ sl_13, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 169 TrajT8L.g_169 TrajT8L.c_169 keys_13 TrajT8L.g_169_eq TrajT8L.c_169_eq sw_13 c hc (List.all_eq_true.mp cov_13 c hc)

def keys_14 : List (Nat × Nat) := [(170, 145)]
theorem cov_14 : sl_14.all (fun c => keys_14.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_14 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_14 170 TrajT8L.g_170 TrajT8L.c_170 keys_14 = true := by decide +kernel
theorem ok_14 : ∀ c ∈ sl_14, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 170 TrajT8L.g_170 TrajT8L.c_170 keys_14 TrajT8L.g_170_eq TrajT8L.c_170_eq sw_14 c hc (List.all_eq_true.mp cov_14 c hc)

def keys_15 : List (Nat × Nat) := [(171, 146)]
theorem cov_15 : sl_15.all (fun c => keys_15.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_15 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_15 171 TrajT8L.g_171 TrajT8L.c_171 keys_15 = true := by decide +kernel
theorem ok_15 : ∀ c ∈ sl_15, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 171 TrajT8L.g_171 TrajT8L.c_171 keys_15 TrajT8L.g_171_eq TrajT8L.c_171_eq sw_15 c hc (List.all_eq_true.mp cov_15 c hc)

def keys_16 : List (Nat × Nat) := [(172, 147)]
theorem cov_16 : sl_16.all (fun c => keys_16.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_16 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_16 172 TrajT8L.g_172 TrajT8L.c_172 keys_16 = true := by decide +kernel
theorem ok_16 : ∀ c ∈ sl_16, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 172 TrajT8L.g_172 TrajT8L.c_172 keys_16 TrajT8L.g_172_eq TrajT8L.c_172_eq sw_16 c hc (List.all_eq_true.mp cov_16 c hc)

def keys_17 : List (Nat × Nat) := [(173, 148)]
theorem cov_17 : sl_17.all (fun c => keys_17.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_17 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_17 173 TrajT8L.g_173 TrajT8L.c_173 keys_17 = true := by decide +kernel
theorem ok_17 : ∀ c ∈ sl_17, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 173 TrajT8L.g_173 TrajT8L.c_173 keys_17 TrajT8L.g_173_eq TrajT8L.c_173_eq sw_17 c hc (List.all_eq_true.mp cov_17 c hc)

def keys_18 : List (Nat × Nat) := [(174, 149)]
theorem cov_18 : sl_18.all (fun c => keys_18.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_18 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_18 174 TrajT8L.g_174 TrajT8L.c_174 keys_18 = true := by decide +kernel
theorem ok_18 : ∀ c ∈ sl_18, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 174 TrajT8L.g_174 TrajT8L.c_174 keys_18 TrajT8L.g_174_eq TrajT8L.c_174_eq sw_18 c hc (List.all_eq_true.mp cov_18 c hc)

def keys_19 : List (Nat × Nat) := [(87, 150)]
theorem cov_19 : sl_19.all (fun c => keys_19.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_19 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_19 87 TrajT4.g_87 TrajT4.c_87 keys_19 = true := by decide +kernel
theorem ok_19 : ∀ c ∈ sl_19, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 87 TrajT4.g_87 TrajT4.c_87 keys_19 TrajT4.g_87_eq TrajT4.c_87_eq sw_19 c hc (List.all_eq_true.mp cov_19 c hc)

def keys_20 : List (Nat × Nat) := [(88, 151)]
theorem cov_20 : sl_20.all (fun c => keys_20.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_20 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_20 88 TrajT4.g_88 TrajT4.c_88 keys_20 = true := by decide +kernel
theorem ok_20 : ∀ c ∈ sl_20, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 88 TrajT4.g_88 TrajT4.c_88 keys_20 TrajT4.g_88_eq TrajT4.c_88_eq sw_20 c hc (List.all_eq_true.mp cov_20 c hc)

set_option maxRecDepth 16384 in
theorem rem_21_ok : ∀ c ∈ rem_21, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := by
  rw [rem_21_nil]; intro c hc; nomatch hc
set_option maxRecDepth 16384 in
theorem rem_20_ok : ∀ c ∈ rem_20, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_20 hc with
  | Or.inl h => ok_20 c h
  | Or.inr h => rem_21_ok c h
set_option maxRecDepth 16384 in
theorem rem_19_ok : ∀ c ∈ rem_19, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_19 hc with
  | Or.inl h => ok_19 c h
  | Or.inr h => rem_20_ok c h
set_option maxRecDepth 16384 in
theorem rem_18_ok : ∀ c ∈ rem_18, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_18 hc with
  | Or.inl h => ok_18 c h
  | Or.inr h => rem_19_ok c h
set_option maxRecDepth 16384 in
theorem rem_17_ok : ∀ c ∈ rem_17, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_17 hc with
  | Or.inl h => ok_17 c h
  | Or.inr h => rem_18_ok c h
set_option maxRecDepth 16384 in
theorem rem_16_ok : ∀ c ∈ rem_16, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_16 hc with
  | Or.inl h => ok_16 c h
  | Or.inr h => rem_17_ok c h
set_option maxRecDepth 16384 in
theorem rem_15_ok : ∀ c ∈ rem_15, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_15 hc with
  | Or.inl h => ok_15 c h
  | Or.inr h => rem_16_ok c h
set_option maxRecDepth 16384 in
theorem rem_14_ok : ∀ c ∈ rem_14, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_14 hc with
  | Or.inl h => ok_14 c h
  | Or.inr h => rem_15_ok c h
set_option maxRecDepth 16384 in
theorem rem_13_ok : ∀ c ∈ rem_13, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_13 hc with
  | Or.inl h => ok_13 c h
  | Or.inr h => rem_14_ok c h
set_option maxRecDepth 16384 in
theorem rem_12_ok : ∀ c ∈ rem_12, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_12 hc with
  | Or.inl h => ok_12 c h
  | Or.inr h => rem_13_ok c h
set_option maxRecDepth 16384 in
theorem rem_11_ok : ∀ c ∈ rem_11, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_11 hc with
  | Or.inl h => ok_11 c h
  | Or.inr h => rem_12_ok c h
set_option maxRecDepth 16384 in
theorem rem_10_ok : ∀ c ∈ rem_10, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_10 hc with
  | Or.inl h => ok_10 c h
  | Or.inr h => rem_11_ok c h
set_option maxRecDepth 16384 in
theorem rem_9_ok : ∀ c ∈ rem_9, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_9 hc with
  | Or.inl h => ok_9 c h
  | Or.inr h => rem_10_ok c h
set_option maxRecDepth 16384 in
theorem rem_8_ok : ∀ c ∈ rem_8, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_8 hc with
  | Or.inl h => ok_8 c h
  | Or.inr h => rem_9_ok c h
set_option maxRecDepth 16384 in
theorem rem_7_ok : ∀ c ∈ rem_7, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_7 hc with
  | Or.inl h => ok_7 c h
  | Or.inr h => rem_8_ok c h
set_option maxRecDepth 16384 in
theorem rem_6_ok : ∀ c ∈ rem_6, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_6 hc with
  | Or.inl h => ok_6 c h
  | Or.inr h => rem_7_ok c h
set_option maxRecDepth 16384 in
theorem rem_5_ok : ∀ c ∈ rem_5, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_5 hc with
  | Or.inl h => ok_5 c h
  | Or.inr h => rem_6_ok c h
set_option maxRecDepth 16384 in
theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_4 hc with
  | Or.inl h => ok_4 c h
  | Or.inr h => rem_5_ok c h
set_option maxRecDepth 16384 in
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
set_option maxRecDepth 16384 in
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
set_option maxRecDepth 16384 in
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
set_option maxRecDepth 16384 in
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h

set_option maxRecDepth 16384 in
theorem cells_ok : ∀ c ∈ (chunk15.certs.drop 0).take 50, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := by
  intro c hc
  exact rem_0_ok c hc

end OrdCh15Slice1
end BuchstabSwitchingK2.FiniteSlabs
