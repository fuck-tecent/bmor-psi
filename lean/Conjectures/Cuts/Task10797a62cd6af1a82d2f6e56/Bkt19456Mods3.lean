import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bBatch
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.BaseChecks
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt19456Shared

noncomputable section
namespace BmorTaskGlue

def modCfg_37 : Bmor10797aEngine.ModCfg21 :=
  ⟨37, 0, 12, [], 18, [15], 510510, 92160, 2776560, 2684400, 96583, 7420738134810, 7420738134810, [], [19, 23, 29, 31], [(2, 19), (3, 25), (5, 15), (7, 16), (11, 27), (13, 20), (17, 24), (19, 2), (23, 29), (29, 23), (31, 6)], 205465440, 12, 245, 28, 1005000000000, 447990, 537687, 447982, 29902, 15, 7854, [(6, 14), (4, 5124), (3, 2181), (2, 1388)]⟩
def mod_37_groups : List ℕ := [0, 1, 2]
def mod_37_slots : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11)]
def modCfg_68 : Bmor10797aEngine.ModCfg21 :=
  ⟨68, 43, 23, [2], 8, [35, 37], 345345, 126720, 2044515, 1917795, 319952, 6417935684160, 200560490130, [2, 17], [19, 29, 31], [(3, 23), (5, 41), (7, 39), (11, 31), (13, 21), (19, 43), (23, 3), (29, 61), (31, 11)], 278054040, 13, 140, 0, 985000000000, 447990, 537297, 447982, 29772, 15, 7697, [(4, 3109), (3, 2842), (2, 3178), (1, 2451)]⟩
def mod_68_groups : List ℕ := [9, 10, 11]
def mod_68_slots : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7)]
def modCfg_76 : Bmor10797aEngine.ModCfg21 :=
  ⟨76, 66, 25, [2], 9, [37, 23], 255255, 92160, 1388280, 1296120, 70531, 7220177644680, 200560490130, [2, 19], [23, 29, 31], [(3, 51), (5, 61), (7, 11), (11, 7), (13, 41), (17, 9), (23, 43), (29, 21), (31, 27)], 211018560, 17, 134, 0, 995000000000, 447990, 537495, 447982, 29838, 15, 7777, [(6, 304), (4, 4991), (3, 1969), (2, 1070)]⟩
def mod_76_groups : List ℕ := [11, 12, 13, 14]
def mod_76_slots : List (ℕ × ℕ) := [(0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_37_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_19456_cfg bkt_19456_dlog bkt_19456_ewin.1 bkt_19456_banks modCfg_37 mod_37_groups mod_37_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_37_mid (a n : ℕ) (ha : a < 37) (hc : a.Coprime 37) (h1 : 10000000000 < n) (h2 : n < 1005000000000) :
    |Bmor10797aCore.Grid.psi 37 a n - (n : ℝ) / (Nat.totient 37 : ℝ)| + (28 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_37) bkt_19456_meta bkt_19456_micro bkt_19456_tileUnit_eq bkt_19456_tiles bkt_19456_dlog_eq bkt_19456_ewin.2 bkt_19456_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 37 510510 92160 2776560 2684400 96583 (by decide) (by decide) (by decide) baseOk_510510) mod_37_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_68_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_19456_cfg bkt_19456_dlog bkt_19456_ewin.1 bkt_19456_banks modCfg_68 mod_68_groups mod_68_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_68_mid (a n : ℕ) (ha : a < 68) (hc : a.Coprime 68) (h1 : 10000000000 < n) (h2 : n < 985000000000) :
    |Bmor10797aCore.Grid.psi 68 a n - (n : ℝ) / (Nat.totient 68 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_68) bkt_19456_meta bkt_19456_micro bkt_19456_tileUnit_eq bkt_19456_tiles bkt_19456_dlog_eq bkt_19456_ewin.2 bkt_19456_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 68 345345 126720 2044515 1917795 319952 (by decide) (by decide) (by decide) baseOk_345345) mod_68_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_76_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_19456_cfg bkt_19456_dlog bkt_19456_ewin.1 bkt_19456_banks modCfg_76 mod_76_groups mod_76_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_76_mid (a n : ℕ) (ha : a < 76) (hc : a.Coprime 76) (h1 : 10000000000 < n) (h2 : n < 995000000000) :
    |Bmor10797aCore.Grid.psi 76 a n - (n : ℝ) / (Nat.totient 76 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_76) bkt_19456_meta bkt_19456_micro bkt_19456_tileUnit_eq bkt_19456_tiles bkt_19456_dlog_eq bkt_19456_ewin.2 bkt_19456_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 76 255255 92160 1388280 1296120 70531 (by decide) (by decide) (by decide) baseOk_255255) mod_76_ok a ha hc n h1 h2

end BmorTaskGlue
end
