import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bBatch
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.BaseChecks
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt13312Shared

noncomputable section
namespace BmorTaskGlue

def modCfg_92 : Bmor10797aEngine.ModCfg21 :=
  ⟨92, 66, 31, [2], 11, [45, 71], 255255, 92160, 1388280, 1296120, 124853, 8824661565720, 200560490130, [2, 23], [19, 29, 31], [(3, 31), (5, 37), (7, 79), (11, 67), (13, 85), (17, 65), (19, 63), (29, 73), (31, 3)], 255443520, 11, 128, 0, 1018000000000, 306520, 368062, 306512, 20517, 15, 7955, [(4, 1351), (3, 2309), (2, 2372), (1, 3439)]⟩
def mod_92_groups : List ℕ := [12, 13, 14, 15]
def mod_92_slots : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7)]
def modCfg_104 : Bmor10797aEngine.ModCfg21 :=
  ⟨104, 97, 35, [2, 2], 6, [53, 79, 89], 983535, 387072, 6126561, 5739489, 841679, 9626903526240, 200560490130, [2, 13], [11, 23, 31], [(3, 35), (5, 21), (7, 15), (11, 19), (17, 49), (19, 11), (23, 95), (29, 61), (31, 47)], 1274324688, 19, 152, 0, 1068000000000, 306520, 368701, 306512, 20730, 15, 8346, [(4, 2372), (3, 1805), (2, 2154), (1, 1516)]⟩
def mod_104_groups : List ℕ := [15, 16, 17, 18, 19]
def mod_104_slots : List (ℕ × ℕ) := [(0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7)]
def modCfg_105 : Bmor10797aEngine.ModCfg21 :=
  ⟨105, 132, 35, [2, 2], 6, [76, 71, 37], 111826, 42240, 429044, 386804, 110761, 9626903526240, 200560490130, [3, 5, 7], [19, 29, 31], [(2, 53), (11, 86), (13, 97), (17, 68), (19, 94), (23, 32), (29, 29), (31, 61)], 90099240, 11, 93, 0, 1081000000000, 306520, 368863, 306512, 20784, 15, 8450, [(4, 3095), (3, 1537), (2, 1895)]⟩
def mod_105_groups : List ℕ := [19, 20, 21, 22, 23]
def mod_105_slots : List (ℕ × ℕ) := [(0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_92_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_13312_cfg bkt_13312_dlog bkt_13312_ewin.1 bkt_13312_banks modCfg_92 mod_92_groups mod_92_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_92_mid (a n : ℕ) (ha : a < 92) (hc : a.Coprime 92) (h1 : 10000000000 < n) (h2 : n < 1018000000000) :
    |Bmor10797aCore.Grid.psi 92 a n - (n : ℝ) / (Nat.totient 92 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_92) bkt_13312_meta bkt_13312_micro bkt_13312_tileUnit_eq bkt_13312_tiles bkt_13312_dlog_eq bkt_13312_ewin.2 bkt_13312_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 92 255255 92160 1388280 1296120 124853 (by decide) (by decide) (by decide) baseOk_255255) mod_92_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_104_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_13312_cfg bkt_13312_dlog bkt_13312_ewin.1 bkt_13312_banks modCfg_104 mod_104_groups mod_104_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_104_mid (a n : ℕ) (ha : a < 104) (hc : a.Coprime 104) (h1 : 10000000000 < n) (h2 : n < 1068000000000) :
    |Bmor10797aCore.Grid.psi 104 a n - (n : ℝ) / (Nat.totient 104 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_104) bkt_13312_meta bkt_13312_micro bkt_13312_tileUnit_eq bkt_13312_tiles bkt_13312_dlog_eq bkt_13312_ewin.2 bkt_13312_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 104 983535 387072 6126561 5739489 841679 (by decide) (by decide) (by decide) baseOk_983535) mod_104_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_105_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_13312_cfg bkt_13312_dlog bkt_13312_ewin.1 bkt_13312_banks modCfg_105 mod_105_groups mod_105_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_105_mid (a n : ℕ) (ha : a < 105) (hc : a.Coprime 105) (h1 : 10000000000 < n) (h2 : n < 1081000000000) :
    |Bmor10797aCore.Grid.psi 105 a n - (n : ℝ) / (Nat.totient 105 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_105) bkt_13312_meta bkt_13312_micro bkt_13312_tileUnit_eq bkt_13312_tiles bkt_13312_dlog_eq bkt_13312_ewin.2 bkt_13312_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 105 111826 42240 429044 386804 110761 (by decide) (by decide) (by decide) baseOk_111826) mod_105_ok a ha hc n h1 h2

end BmorTaskGlue
end
