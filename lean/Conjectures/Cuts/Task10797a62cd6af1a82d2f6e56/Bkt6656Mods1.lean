import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bBatch
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.BaseChecks
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt6656Shared

noncomputable section
namespace BmorTaskGlue

def modCfg_89 : Bmor10797aEngine.ModCfg21 :=
  ⟨89, 0, 30, [], 44, [54], 690690, 126720, 4089030, 3962310, 124169, 17849883621570, 17849883621570, [], [17, 19, 29, 31], [(2, 45), (3, 30), (5, 18), (7, 51), (11, 81), (13, 48), (17, 21), (19, 75), (23, 31), (29, 43), (31, 23)], 486175800, 13, 182, 0, 1151000000000, 153260, 184850, 153252, 10533, 14, 8998, [(4, 654), (3, 998), (2, 1413), (1, 2094)]⟩
def mod_89_groups : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]
def mod_89_slots : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 0), (7, 1), (7, 2), (7, 3)]
def modCfg_103 : Bmor10797aEngine.ModCfg21 :=
  ⟨103, 96, 34, [], 51, [88], 510510, 92160, 2776560, 2684400, 376687, 20657730483390, 20657730483390, [], [19, 23, 29, 31], [(2, 52), (3, 69), (5, 62), (7, 59), (11, 75), (13, 8), (17, 97), (19, 38), (23, 9), (29, 32), (31, 10)], 571971360, 16, 249, 0, 1186000000000, 153260, 185048, 153252, 10599, 14, 9270, [(4, 1202), (3, 979), (2, 1037), (1, 777)]⟩
def mod_103_groups : List ℕ := [23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
def mod_103_slots : List (ℕ × ℕ) := [(0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7), (7, 8), (7, 9), (7, 10), (7, 11), (8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7), (8, 8), (8, 9), (8, 10), (8, 11), (9, 0), (9, 1)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_89_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_6656_cfg bkt_6656_dlog bkt_6656_ewin.1 bkt_6656_banks modCfg_89 mod_89_groups mod_89_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_89_mid (a n : ℕ) (ha : a < 89) (hc : a.Coprime 89) (h1 : 10000000000 < n) (h2 : n < 1151000000000) :
    |Bmor10797aCore.Grid.psi 89 a n - (n : ℝ) / (Nat.totient 89 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_89) bkt_6656_meta bkt_6656_micro bkt_6656_tileUnit_eq bkt_6656_tiles bkt_6656_dlog_eq bkt_6656_ewin.2 bkt_6656_chunks_ok periodOk_89 mod_89_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_103_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_6656_cfg bkt_6656_dlog bkt_6656_ewin.1 bkt_6656_banks modCfg_103 mod_103_groups mod_103_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_103_mid (a n : ℕ) (ha : a < 103) (hc : a.Coprime 103) (h1 : 10000000000 < n) (h2 : n < 1186000000000) :
    |Bmor10797aCore.Grid.psi 103 a n - (n : ℝ) / (Nat.totient 103 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_103) bkt_6656_meta bkt_6656_micro bkt_6656_tileUnit_eq bkt_6656_tiles bkt_6656_dlog_eq bkt_6656_ewin.2 bkt_6656_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 103 510510 92160 2776560 2684400 376687 (by decide) (by decide) (by decide) baseOk_510510) mod_103_ok a ha hc n h1 h2

end BmorTaskGlue
end
