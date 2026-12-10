import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bBatch
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.BaseChecks
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt10240Shared

noncomputable section
namespace BmorTaskGlue

def modCfg_77 : Bmor10797aEngine.ModCfg21 :=
  ⟨77, 24, 26, [2], 15, [43, 26], 192270, 43008, 827778, 784770, 189773, 12033629407800, 200560490130, [7, 11], [19, 23, 31], [(2, 39), (3, 26), (5, 31), (13, 6), (17, 68), (19, 73), (23, 67), (29, 8), (31, 5)], 127477812, 10, 102, 0, 1001000000000, 235784, 282953, 235776, 15726, 14, 7823, [(4, 1861), (3, 1370), (2, 1611), (1, 947)]⟩
def mod_77_groups : List ℕ := [5, 6, 7, 8, 9, 10]
def mod_77_slots : List (ℕ × ℕ) := [(0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)]
def modCfg_85 : Bmor10797aEngine.ModCfg21 :=
  ⟨85, 50, 28, [4], 8, [52, 71], 174174, 40320, 822486, 782166, 135241, 12835871368320, 200560490130, [5, 17], [19, 23, 31], [(2, 43), (3, 57), (7, 73), (11, 31), (13, 72), (19, 9), (23, 37), (29, 44), (31, 11)], 139822620, 10, 111, 0, 1017000000000, 235784, 283115, 235776, 15780, 14, 7950, [(6, 110), (4, 2316), (3, 1069), (2, 1323)]⟩
def mod_85_groups : List ℕ := [10, 11, 12, 13, 14, 15, 16]
def mod_85_slots : List (ℕ × ℕ) := [(0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1)]
def modCfg_99 : Bmor10797aEngine.ModCfg21 :=
  ⟨99, 138, 33, [2], 15, [10, 59], 293930, 82944, 1430848, 1347904, 2969, 12033629407800, 200560490130, [3, 11], [23, 29, 31], [(2, 50), (5, 20), (7, 85), (13, 61), (17, 35), (19, 73), (23, 56), (29, 41), (31, 16)], 283307904, 10, 114, 0, 1060000000000, 235784, 283541, 235776, 15922, 14, 8285, [(4, 1866), (3, 1233), (2, 1681), (1, 1394)]⟩
def mod_99_groups : List ℕ := [25, 26, 27, 28, 29, 30]
def mod_99_slots : List (ℕ × ℕ) := [(0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_77_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_10240_cfg bkt_10240_dlog bkt_10240_ewin.1 bkt_10240_banks modCfg_77 mod_77_groups mod_77_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_77_mid (a n : ℕ) (ha : a < 77) (hc : a.Coprime 77) (h1 : 10000000000 < n) (h2 : n < 1001000000000) :
    |Bmor10797aCore.Grid.psi 77 a n - (n : ℝ) / (Nat.totient 77 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_77) bkt_10240_meta bkt_10240_micro bkt_10240_tileUnit_eq bkt_10240_tiles bkt_10240_dlog_eq bkt_10240_ewin.2 bkt_10240_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 77 192270 43008 827778 784770 189773 (by decide) (by decide) (by decide) baseOk_192270) mod_77_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_85_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_10240_cfg bkt_10240_dlog bkt_10240_ewin.1 bkt_10240_banks modCfg_85 mod_85_groups mod_85_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_85_mid (a n : ℕ) (ha : a < 85) (hc : a.Coprime 85) (h1 : 10000000000 < n) (h2 : n < 1017000000000) :
    |Bmor10797aCore.Grid.psi 85 a n - (n : ℝ) / (Nat.totient 85 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_85) bkt_10240_meta bkt_10240_micro bkt_10240_tileUnit_eq bkt_10240_tiles bkt_10240_dlog_eq bkt_10240_ewin.2 bkt_10240_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 85 174174 40320 822486 782166 135241 (by decide) (by decide) (by decide) baseOk_174174) mod_85_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_99_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_10240_cfg bkt_10240_dlog bkt_10240_ewin.1 bkt_10240_banks modCfg_99 mod_99_groups mod_99_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_99_mid (a n : ℕ) (ha : a < 99) (hc : a.Coprime 99) (h1 : 10000000000 < n) (h2 : n < 1060000000000) :
    |Bmor10797aCore.Grid.psi 99 a n - (n : ℝ) / (Nat.totient 99 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_99) bkt_10240_meta bkt_10240_micro bkt_10240_tileUnit_eq bkt_10240_tiles bkt_10240_dlog_eq bkt_10240_ewin.2 bkt_10240_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 99 293930 82944 1430848 1347904 2969 (by decide) (by decide) (by decide) baseOk_293930) mod_99_ok a ha hc n h1 h2

end BmorTaskGlue
end
