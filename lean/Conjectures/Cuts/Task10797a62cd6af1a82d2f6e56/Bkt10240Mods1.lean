import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bBatch
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.BaseChecks
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt10240Shared

noncomputable section
namespace BmorTaskGlue

def modCfg_71 : Bmor10797aEngine.ModCfg21 :=
  ⟨71, 0, 24, [], 35, [55], 510510, 92160, 2776560, 2684400, 280421, 14239794799230, 14239794799230, [], [19, 23, 29, 31], [(2, 36), (3, 24), (5, 57), (7, 61), (11, 13), (13, 11), (17, 46), (19, 15), (23, 34), (29, 49), (31, 55)], 394271520, 19, 252, 0, 1104000000000, 235784, 283955, 235776, 16060, 14, 8630, [(6, 147), (4, 2316), (3, 1099), (2, 1307)]⟩
def mod_71_groups : List ℕ := [0, 1, 2, 3, 4, 5]
def mod_71_slots : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)]
def modCfg_87 : Bmor10797aEngine.ModCfg21 :=
  ⟨87, 78, 29, [2], 14, [59, 76], 170170, 46080, 755880, 709800, 86063, 11231387447280, 200560490130, [3, 29], [19, 23, 31], [(2, 44), (5, 35), (7, 25), (11, 8), (13, 67), (17, 41), (19, 55), (23, 53), (31, 73)], 131523120, 9, 104, 0, 1014000000000, 235784, 283085, 235776, 15770, 14, 7924, [(4, 1055), (3, 1792), (2, 1679), (1, 2813)]⟩
def mod_87_groups : List ℕ := [16, 17, 18, 19, 20]
def mod_87_slots : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9)]
def modCfg_93 : Bmor10797aEngine.ModCfg21 :=
  ⟨93, 107, 31, [2], 15, [61, 59], 190190, 51840, 830070, 778230, 75667, 12033629407800, 200560490130, [3, 31], [17, 23, 29], [(2, 47), (5, 56), (7, 40), (11, 17), (13, 43), (17, 11), (19, 49), (23, 89), (29, 77)], 154393020, 9, 103, 0, 1026000000000, 235784, 283205, 235776, 15810, 14, 8018, [(4, 1944), (3, 1236), (2, 1639), (1, 1045)]⟩
def mod_93_groups : List ℕ := [20, 21, 22, 23, 24, 25]
def mod_93_slots : List (ℕ × ℕ) := [(0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_71_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_10240_cfg bkt_10240_dlog bkt_10240_ewin.1 bkt_10240_banks modCfg_71 mod_71_groups mod_71_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_71_mid (a n : ℕ) (ha : a < 71) (hc : a.Coprime 71) (h1 : 10000000000 < n) (h2 : n < 1104000000000) :
    |Bmor10797aCore.Grid.psi 71 a n - (n : ℝ) / (Nat.totient 71 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_71) bkt_10240_meta bkt_10240_micro bkt_10240_tileUnit_eq bkt_10240_tiles bkt_10240_dlog_eq bkt_10240_ewin.2 bkt_10240_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 71 510510 92160 2776560 2684400 280421 (by decide) (by decide) (by decide) baseOk_510510) mod_71_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_87_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_10240_cfg bkt_10240_dlog bkt_10240_ewin.1 bkt_10240_banks modCfg_87 mod_87_groups mod_87_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_87_mid (a n : ℕ) (ha : a < 87) (hc : a.Coprime 87) (h1 : 10000000000 < n) (h2 : n < 1014000000000) :
    |Bmor10797aCore.Grid.psi 87 a n - (n : ℝ) / (Nat.totient 87 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_87) bkt_10240_meta bkt_10240_micro bkt_10240_tileUnit_eq bkt_10240_tiles bkt_10240_dlog_eq bkt_10240_ewin.2 bkt_10240_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 87 170170 46080 755880 709800 86063 (by decide) (by decide) (by decide) baseOk_170170) mod_87_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_93_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_10240_cfg bkt_10240_dlog bkt_10240_ewin.1 bkt_10240_banks modCfg_93 mod_93_groups mod_93_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_93_mid (a n : ℕ) (ha : a < 93) (hc : a.Coprime 93) (h1 : 10000000000 < n) (h2 : n < 1026000000000) :
    |Bmor10797aCore.Grid.psi 93 a n - (n : ℝ) / (Nat.totient 93 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_93) bkt_10240_meta bkt_10240_micro bkt_10240_tileUnit_eq bkt_10240_tiles bkt_10240_dlog_eq bkt_10240_ewin.2 bkt_10240_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 93 190190 51840 830070 778230 75667 (by decide) (by decide) (by decide) baseOk_190190) mod_93_ok a ha hc n h1 h2

end BmorTaskGlue
end
