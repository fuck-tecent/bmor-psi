import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bBatch
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.BaseChecks
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt24576Shared

noncomputable section
namespace BmorTaskGlue

def modCfg_45 : Bmor10797aEngine.ModCfg21 :=
  ⟨45, 25, 15, [2], 6, [26, 22], 782782, 253440, 4164974, 3911534, 556645, 4813451763120, 200560490130, [3, 5], [19, 29, 31], [(2, 23), (7, 13), (11, 41), (13, 7), (17, 8), (19, 19), (23, 2), (29, 14), (31, 16)], 374847660, 14, 128, 28, 960000000000, 565883, 678059, 565875, 37395, 16, 7501, [(4, 2907), (3, 4104), (2, 4147), (1, 5158)]⟩
def mod_45_groups : List ℕ := [4, 5]
def mod_45_slots : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11)]
def modCfg_72 : Bmor10797aEngine.ModCfg21 :=
  ⟨72, 40, 24, [2, 2], 3, [17, 37, 31], 115115, 63360, 599335, 535975, 97528, 4813451763120, 200560490130, [2, 3], [17, 19, 29, 31], [(5, 29), (7, 31), (11, 59), (13, 61), (17, 17), (19, 19), (23, 47), (29, 5), (31, 7)], 51440400, 12, 145, 0, 1061000000000, 565883, 680516, 565875, 38214, 16, 8290, [(4, 2492), (3, 4081), (2, 4412), (1, 7176)]⟩
def mod_72_groups : List ℕ := [6, 7]
def mod_72_slots : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_45_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_24576_cfg bkt_24576_dlog bkt_24576_ewin.1 bkt_24576_banks modCfg_45 mod_45_groups mod_45_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_45_mid (a n : ℕ) (ha : a < 45) (hc : a.Coprime 45) (h1 : 10000000000 < n) (h2 : n < 960000000000) :
    |Bmor10797aCore.Grid.psi 45 a n - (n : ℝ) / (Nat.totient 45 : ℝ)| + (28 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_45) bkt_24576_meta bkt_24576_micro bkt_24576_tileUnit_eq bkt_24576_tiles bkt_24576_dlog_eq bkt_24576_ewin.2 bkt_24576_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 45 782782 253440 4164974 3911534 556645 (by decide) (by decide) (by decide) baseOk_782782) mod_45_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_72_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_24576_cfg bkt_24576_dlog bkt_24576_ewin.1 bkt_24576_banks modCfg_72 mod_72_groups mod_72_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_72_mid (a n : ℕ) (ha : a < 72) (hc : a.Coprime 72) (h1 : 10000000000 < n) (h2 : n < 1061000000000) :
    |Bmor10797aCore.Grid.psi 72 a n - (n : ℝ) / (Nat.totient 72 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_72) bkt_24576_meta bkt_24576_micro bkt_24576_tileUnit_eq bkt_24576_tiles bkt_24576_dlog_eq bkt_24576_ewin.2 bkt_24576_chunks_ok periodOk_72 mod_72_ok a ha hc n h1 h2

end BmorTaskGlue
end
