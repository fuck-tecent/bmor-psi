import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bBatch
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.BaseChecks
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt6656Shared

noncomputable section
namespace BmorTaskGlue

def modCfg_97 : Bmor10797aEngine.ModCfg21 :=
  ⟨97, 30, 32, [], 48, [10], 510510, 92160, 2776560, 2684400, 5263, 19454367542610, 19454367542610, [], [19, 23, 29, 31], [(2, 49), (3, 65), (5, 39), (7, 14), (11, 53), (13, 15), (17, 40), (19, 46), (23, 38), (29, 87), (31, 72)], 538652640, 16, 249, 0, 1171000000000, 153260, 184964, 153252, 10571, 14, 9154, [(4, 874), (3, 954), (2, 1240), (1, 1730)]⟩
def mod_97_groups : List ℕ := [7, 8, 9, 10, 11, 12, 13, 14, 15]
def mod_97_slots : List (ℕ × ℕ) := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7), (7, 8), (7, 9), (7, 10), (7, 11), (8, 0), (8, 1), (8, 2), (8, 3)]
def modCfg_101 : Bmor10797aEngine.ModCfg21 :=
  ⟨101, 62, 34, [], 50, [59], 510510, 92160, 2776560, 2684400, 45491, 20256609503130, 20256609503130, [], [19, 23, 29, 31], [(2, 51), (3, 34), (5, 81), (7, 29), (11, 46), (13, 70), (17, 6), (19, 16), (23, 22), (29, 7), (31, 88)], 560865120, 14, 247, 0, 1180000000000, 153260, 185015, 153252, 10588, 14, 9224, [(4, 1100), (3, 1003), (2, 1081), (1, 1014)]⟩
def mod_101_groups : List ℕ := [15, 16, 17, 18, 19, 20, 21, 22, 23]
def mod_101_slots : List (ℕ × ℕ) := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7), (7, 8), (7, 9), (7, 10), (7, 11), (8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_97_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_6656_cfg bkt_6656_dlog bkt_6656_ewin.1 bkt_6656_banks modCfg_97 mod_97_groups mod_97_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_97_mid (a n : ℕ) (ha : a < 97) (hc : a.Coprime 97) (h1 : 10000000000 < n) (h2 : n < 1171000000000) :
    |Bmor10797aCore.Grid.psi 97 a n - (n : ℝ) / (Nat.totient 97 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_97) bkt_6656_meta bkt_6656_micro bkt_6656_tileUnit_eq bkt_6656_tiles bkt_6656_dlog_eq bkt_6656_ewin.2 bkt_6656_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 97 510510 92160 2776560 2684400 5263 (by decide) (by decide) (by decide) baseOk_510510) mod_97_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_101_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_6656_cfg bkt_6656_dlog bkt_6656_ewin.1 bkt_6656_banks modCfg_101 mod_101_groups mod_101_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_101_mid (a n : ℕ) (ha : a < 101) (hc : a.Coprime 101) (h1 : 10000000000 < n) (h2 : n < 1180000000000) :
    |Bmor10797aCore.Grid.psi 101 a n - (n : ℝ) / (Nat.totient 101 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_101) bkt_6656_meta bkt_6656_micro bkt_6656_tileUnit_eq bkt_6656_tiles bkt_6656_dlog_eq bkt_6656_ewin.2 bkt_6656_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 101 510510 92160 2776560 2684400 45491 (by decide) (by decide) (by decide) baseOk_510510) mod_101_ok a ha hc n h1 h2

end BmorTaskGlue
end
