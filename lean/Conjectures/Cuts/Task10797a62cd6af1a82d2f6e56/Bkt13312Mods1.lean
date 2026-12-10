import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bBatch
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.BaseChecks
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt13312Shared

noncomputable section
namespace BmorTaskGlue

def modCfg_47 : Bmor10797aEngine.ModCfg21 :=
  ⟨47, 0, 16, [], 23, [22], 510510, 92160, 2776560, 2684400, 130343, 9426343036110, 9426343036110, [], [19, 23, 29, 31], [(2, 24), (3, 16), (5, 19), (7, 27), (11, 30), (13, 29), (17, 36), (19, 5), (23, 45), (29, 13), (31, 44)], 260996640, 14, 247, 28, 1033000000000, 306520, 368257, 306512, 20582, 15, 8072, [(4, 1205), (3, 2507), (2, 2637), (1, 2964)]⟩
def mod_47_groups : List ℕ := [0, 1, 2, 3]
def mod_47_slots : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9)]
def modCfg_69 : Bmor10797aEngine.ModCfg21 :=
  ⟨69, 16, 23, [2], 11, [22, 2], 170170, 46080, 755880, 709800, 138109, 8824661565720, 200560490130, [3, 23], [19, 29, 31], [(2, 35), (5, 14), (7, 10), (11, 44), (13, 16), (17, 65), (19, 40), (29, 50), (31, 49)], 104311440, 11, 106, 0, 978000000000, 306520, 367531, 306512, 20340, 15, 7644, [(4, 1766), (3, 1928), (2, 2433), (1, 2623)]⟩
def mod_69_groups : List ℕ := [3, 4, 5, 6, 7]
def mod_69_slots : List (ℕ × ℕ) := [(0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5)]
def modCfg_81 : Bmor10797aEngine.ModCfg21 :=
  ⟨81, 39, 27, [], 27, [77], 190190, 51840, 830070, 778230, 93921, 10830266467020, 200560490130, [3], [17, 23, 29, 31], [(2, 41), (5, 65), (7, 58), (11, 59), (13, 25), (17, 62), (19, 64), (23, 74), (29, 14), (31, 34)], 134471340, 10, 197, 0, 1067000000000, 306520, 368692, 306512, 20727, 15, 8342, [(6, 101), (4, 3252), (3, 1480), (2, 1335)]⟩
def mod_81_groups : List ℕ := [7, 8, 9, 10, 11]
def mod_81_slots : List (ℕ × ℕ) := [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_47_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_13312_cfg bkt_13312_dlog bkt_13312_ewin.1 bkt_13312_banks modCfg_47 mod_47_groups mod_47_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_47_mid (a n : ℕ) (ha : a < 47) (hc : a.Coprime 47) (h1 : 10000000000 < n) (h2 : n < 1033000000000) :
    |Bmor10797aCore.Grid.psi 47 a n - (n : ℝ) / (Nat.totient 47 : ℝ)| + (28 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_47) bkt_13312_meta bkt_13312_micro bkt_13312_tileUnit_eq bkt_13312_tiles bkt_13312_dlog_eq bkt_13312_ewin.2 bkt_13312_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 47 510510 92160 2776560 2684400 130343 (by decide) (by decide) (by decide) baseOk_510510) mod_47_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_69_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_13312_cfg bkt_13312_dlog bkt_13312_ewin.1 bkt_13312_banks modCfg_69 mod_69_groups mod_69_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_69_mid (a n : ℕ) (ha : a < 69) (hc : a.Coprime 69) (h1 : 10000000000 < n) (h2 : n < 978000000000) :
    |Bmor10797aCore.Grid.psi 69 a n - (n : ℝ) / (Nat.totient 69 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_69) bkt_13312_meta bkt_13312_micro bkt_13312_tileUnit_eq bkt_13312_tiles bkt_13312_dlog_eq bkt_13312_ewin.2 bkt_13312_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 69 170170 46080 755880 709800 138109 (by decide) (by decide) (by decide) baseOk_170170) mod_69_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_81_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_13312_cfg bkt_13312_dlog bkt_13312_ewin.1 bkt_13312_banks modCfg_81 mod_81_groups mod_81_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_81_mid (a n : ℕ) (ha : a < 81) (hc : a.Coprime 81) (h1 : 10000000000 < n) (h2 : n < 1067000000000) :
    |Bmor10797aCore.Grid.psi 81 a n - (n : ℝ) / (Nat.totient 81 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_81) bkt_13312_meta bkt_13312_micro bkt_13312_tileUnit_eq bkt_13312_tiles bkt_13312_dlog_eq bkt_13312_ewin.2 bkt_13312_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 81 190190 51840 830070 778230 93921 (by decide) (by decide) (by decide) baseOk_190190) mod_81_ok a ha hc n h1 h2

end BmorTaskGlue
end
