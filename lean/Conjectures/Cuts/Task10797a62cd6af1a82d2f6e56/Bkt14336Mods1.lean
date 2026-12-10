import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bBatch
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.BaseChecks
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt14336Shared

noncomputable section
namespace BmorTaskGlue

def modCfg_43 : Bmor10797aEngine.ModCfg21 :=
  ⟨43, 0, 14, [], 21, [29], 510510, 92160, 2776560, 2684400, 35617, 8624101075590, 8624101075590, [], [19, 23, 29, 31], [(2, 22), (3, 29), (5, 26), (7, 37), (11, 4), (13, 10), (17, 38), (19, 34), (23, 15), (29, 3), (31, 25)], 238784160, 16, 249, 28, 1021000000000, 330098, 396419, 330090, 22110, 15, 7979, [(4, 1350), (3, 2458), (2, 2963), (1, 3407)]⟩
def mod_43_groups : List ℕ := [0, 1, 2, 3]
def mod_43_slots : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5)]
def modCfg_75 : Bmor10797aEngine.ModCfg21 :=
  ⟨75, 30, 25, [2], 10, [26, 37], 782782, 253440, 4164974, 3911534, 333987, 8022419605200, 200560490130, [3, 5], [19, 29, 31], [(2, 38), (7, 43), (11, 41), (13, 52), (17, 53), (19, 4), (23, 62), (29, 44), (31, 46)], 624746100, 10, 124, 0, 1012000000000, 330098, 396290, 330090, 22067, 15, 7908, [(4, 1303), (3, 2318), (2, 2759), (1, 4380)]⟩
def mod_75_groups : List ℕ := [7, 8, 9, 10]
def mod_75_slots : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_43_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_14336_cfg bkt_14336_dlog bkt_14336_ewin.1 bkt_14336_banks modCfg_43 mod_43_groups mod_43_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_43_mid (a n : ℕ) (ha : a < 43) (hc : a.Coprime 43) (h1 : 10000000000 < n) (h2 : n < 1021000000000) :
    |Bmor10797aCore.Grid.psi 43 a n - (n : ℝ) / (Nat.totient 43 : ℝ)| + (28 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_43) bkt_14336_meta bkt_14336_micro bkt_14336_tileUnit_eq bkt_14336_tiles bkt_14336_dlog_eq bkt_14336_ewin.2 bkt_14336_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 43 510510 92160 2776560 2684400 35617 (by decide) (by decide) (by decide) baseOk_510510) mod_43_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_75_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_14336_cfg bkt_14336_dlog bkt_14336_ewin.1 bkt_14336_banks modCfg_75 mod_75_groups mod_75_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_75_mid (a n : ℕ) (ha : a < 75) (hc : a.Coprime 75) (h1 : 10000000000 < n) (h2 : n < 1012000000000) :
    |Bmor10797aCore.Grid.psi 75 a n - (n : ℝ) / (Nat.totient 75 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_75) bkt_14336_meta bkt_14336_micro bkt_14336_tileUnit_eq bkt_14336_tiles bkt_14336_dlog_eq bkt_14336_ewin.2 bkt_14336_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 75 782782 253440 4164974 3911534 333987 (by decide) (by decide) (by decide) baseOk_782782) mod_75_ok a ha hc n h1 h2

end BmorTaskGlue
end
