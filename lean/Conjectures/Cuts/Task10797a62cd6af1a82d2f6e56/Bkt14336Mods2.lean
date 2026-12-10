import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bBatch
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.BaseChecks
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt14336Shared

noncomputable section
namespace BmorTaskGlue

def modCfg_49 : Bmor10797aEngine.ModCfg21 :=
  ⟨49, 14, 16, [], 21, [33], 81510, 17280, 331680, 314400, 28279, 8423540585460, 200560490130, [7], [17, 23, 29, 31], [(2, 25), (3, 33), (5, 10), (11, 9), (13, 34), (17, 26), (19, 31), (23, 32), (29, 22), (31, 19)], 32504640, 10, 184, 28, 993000000000, 330098, 396020, 330090, 21977, 15, 7760, [(4, 1062), (3, 2210), (2, 3409), (1, 4278)]⟩
def mod_49_groups : List ℕ := [3, 4, 5, 6]
def mod_49_slots : List (ℕ × ℕ) := [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)]
def modCfg_88 : Bmor10797aEngine.ModCfg21 :=
  ⟨88, 55, 29, [2, 2], 5, [65, 45, 15], 672945, 258048, 4087272, 3829224, 298237, 8022419605200, 200560490130, [2, 11], [19, 23, 31], [(3, 59), (5, 53), (7, 63), (13, 61), (17, 57), (19, 51), (23, 23), (29, 85), (31, 71)], 483501816, 10, 98, 0, 1043000000000, 330098, 396722, 330090, 22211, 15, 8150, [(4, 1707), (3, 2110), (2, 2690), (1, 3670)]⟩
def mod_88_groups : List ℕ := [10, 11, 12, 13]
def mod_88_slots : List (ℕ × ℕ) := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_49_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_14336_cfg bkt_14336_dlog bkt_14336_ewin.1 bkt_14336_banks modCfg_49 mod_49_groups mod_49_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_49_mid (a n : ℕ) (ha : a < 49) (hc : a.Coprime 49) (h1 : 10000000000 < n) (h2 : n < 993000000000) :
    |Bmor10797aCore.Grid.psi 49 a n - (n : ℝ) / (Nat.totient 49 : ℝ)| + (28 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_49) bkt_14336_meta bkt_14336_micro bkt_14336_tileUnit_eq bkt_14336_tiles bkt_14336_dlog_eq bkt_14336_ewin.2 bkt_14336_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 49 81510 17280 331680 314400 28279 (by decide) (by decide) (by decide) baseOk_81510) mod_49_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_88_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_14336_cfg bkt_14336_dlog bkt_14336_ewin.1 bkt_14336_banks modCfg_88 mod_88_groups mod_88_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_88_mid (a n : ℕ) (ha : a < 88) (hc : a.Coprime 88) (h1 : 10000000000 < n) (h2 : n < 1043000000000) :
    |Bmor10797aCore.Grid.psi 88 a n - (n : ℝ) / (Nat.totient 88 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_88) bkt_14336_meta bkt_14336_micro bkt_14336_tileUnit_eq bkt_14336_tiles bkt_14336_dlog_eq bkt_14336_ewin.2 bkt_14336_chunks_ok periodOk_88 mod_88_ok a ha hc n h1 h2

end BmorTaskGlue
end
