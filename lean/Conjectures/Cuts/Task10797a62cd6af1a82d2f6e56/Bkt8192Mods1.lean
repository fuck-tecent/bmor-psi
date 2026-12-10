import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bBatch
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.BaseChecks
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt8192Shared

noncomputable section
namespace BmorTaskGlue

def modCfg_83 : Bmor10797aEngine.ModCfg21 :=
  ⟨83, 50, 28, [], 41, [79], 510510, 92160, 2776560, 2684400, 399797, 16646520680790, 16646520680790, [], [19, 23, 29, 31], [(2, 42), (3, 28), (5, 50), (7, 12), (11, 68), (13, 32), (17, 44), (19, 35), (23, 65), (29, 63), (31, 75)], 460908960, 15, 248, 0, 1136000000000, 188627, 227399, 188619, 12927, 14, 8879, [(4, 1443), (3, 1218), (2, 1271), (1, 956)]⟩
def mod_83_groups : List ℕ := [12, 13, 14, 15, 16, 17, 18, 19]
def mod_83_slots : List (ℕ × ℕ) := [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 0), (7, 1), (7, 2), (7, 3)]
def modCfg_95 : Bmor10797aEngine.ModCfg21 :=
  ⟨95, 108, 32, [2], 18, [56, 42], 102102, 23040, 448782, 425742, 66635, 14440355289360, 200560490130, [5, 19], [23, 29, 31], [(2, 48), (3, 32), (7, 68), (11, 26), (13, 22), (17, 28), (23, 62), (29, 59), (31, 46)], 85268580, 10, 104, 0, 1039000000000, 188627, 226667, 188619, 12683, 14, 8120, [(4, 1211), (3, 1127), (2, 1469), (1, 1517)]⟩
def mod_95_groups : List ℕ := [25, 26, 27, 28, 29, 30, 31]
def mod_95_slots : List (ℕ × ℕ) := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1), (6, 2), (6, 3)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_83_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_8192_cfg bkt_8192_dlog bkt_8192_ewin.1 bkt_8192_banks modCfg_83 mod_83_groups mod_83_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_83_mid (a n : ℕ) (ha : a < 83) (hc : a.Coprime 83) (h1 : 10000000000 < n) (h2 : n < 1136000000000) :
    |Bmor10797aCore.Grid.psi 83 a n - (n : ℝ) / (Nat.totient 83 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_83) bkt_8192_meta bkt_8192_micro bkt_8192_tileUnit_eq bkt_8192_tiles bkt_8192_dlog_eq bkt_8192_ewin.2 bkt_8192_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 83 510510 92160 2776560 2684400 399797 (by decide) (by decide) (by decide) baseOk_510510) mod_83_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_95_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_8192_cfg bkt_8192_dlog bkt_8192_ewin.1 bkt_8192_banks modCfg_95 mod_95_groups mod_95_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_95_mid (a n : ℕ) (ha : a < 95) (hc : a.Coprime 95) (h1 : 10000000000 < n) (h2 : n < 1039000000000) :
    |Bmor10797aCore.Grid.psi 95 a n - (n : ℝ) / (Nat.totient 95 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_95) bkt_8192_meta bkt_8192_micro bkt_8192_tileUnit_eq bkt_8192_tiles bkt_8192_dlog_eq bkt_8192_ewin.2 bkt_8192_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 95 102102 23040 448782 425742 66635 (by decide) (by decide) (by decide) baseOk_102102) mod_95_ok a ha hc n h1 h2

end BmorTaskGlue
end
