import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bBatch
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.BaseChecks
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt24576Shared

noncomputable section
namespace BmorTaskGlue

def modCfg_35 : Bmor10797aEngine.ModCfg21 :=
  ⟨35, 0, 12, [2], 6, [6, 2], 422994, 107520, 1915092, 1807572, 132941, 4813451763120, 200560490130, [5, 7], [19, 23, 31], [(2, 18), (3, 12), (11, 16), (13, 27), (17, 33), (19, 24), (23, 32), (29, 29), (31, 26)], 134056440, 8, 105, 28, 903000000000, 565883, 676553, 565875, 36893, 16, 7055, [(4, 3506), (3, 3486), (2, 4245), (1, 3918)]⟩
def mod_35_groups : List ℕ := [0, 1]
def mod_35_slots : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11)]
def modCfg_39 : Bmor10797aEngine.ModCfg21 :=
  ⟨39, 12, 13, [2], 6, [14, 37], 248710, 69120, 1265230, 1196110, 70149, 4813451763120, 200560490130, [3, 13], [23, 29, 31], [(2, 20), (5, 8), (7, 28), (11, 32), (17, 23), (19, 37), (23, 17), (29, 35), (31, 34)], 98687940, 8, 117, 28, 922000000000, 565883, 677066, 565875, 37064, 16, 7204, [(4, 3256), (3, 3769), (2, 4116), (1, 4498)]⟩
def mod_39_groups : List ℕ := [2, 3]
def mod_39_slots : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11)]
def modCfg_84 : Bmor10797aEngine.ModCfg21 :=
  ⟨84, 64, 28, [2, 2], 3, [13, 29, 79], 230945, 138240, 1212870, 1074630, 151214, 4813451763120, 200560490130, [2, 3, 7], [23, 29, 31], [(5, 17), (11, 23), (13, 13), (17, 5), (19, 31), (23, 11), (29, 29), (31, 19)], 203762160, 21, 134, 0, 1088000000000, 565883, 681134, 565875, 38420, 16, 8501, [(4, 2760), (3, 3689), (2, 4712), (1, 6886)]⟩
def mod_84_groups : List ℕ := [8, 9]
def mod_84_slots : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_35_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_24576_cfg bkt_24576_dlog bkt_24576_ewin.1 bkt_24576_banks modCfg_35 mod_35_groups mod_35_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_35_mid (a n : ℕ) (ha : a < 35) (hc : a.Coprime 35) (h1 : 10000000000 < n) (h2 : n < 903000000000) :
    |Bmor10797aCore.Grid.psi 35 a n - (n : ℝ) / (Nat.totient 35 : ℝ)| + (28 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_35) bkt_24576_meta bkt_24576_micro bkt_24576_tileUnit_eq bkt_24576_tiles bkt_24576_dlog_eq bkt_24576_ewin.2 bkt_24576_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 35 422994 107520 1915092 1807572 132941 (by decide) (by decide) (by decide) baseOk_422994) mod_35_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_39_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_24576_cfg bkt_24576_dlog bkt_24576_ewin.1 bkt_24576_banks modCfg_39 mod_39_groups mod_39_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_39_mid (a n : ℕ) (ha : a < 39) (hc : a.Coprime 39) (h1 : 10000000000 < n) (h2 : n < 922000000000) :
    |Bmor10797aCore.Grid.psi 39 a n - (n : ℝ) / (Nat.totient 39 : ℝ)| + (28 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_39) bkt_24576_meta bkt_24576_micro bkt_24576_tileUnit_eq bkt_24576_tiles bkt_24576_dlog_eq bkt_24576_ewin.2 bkt_24576_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 39 248710 69120 1265230 1196110 70149 (by decide) (by decide) (by decide) baseOk_248710) mod_39_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_84_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_24576_cfg bkt_24576_dlog bkt_24576_ewin.1 bkt_24576_banks modCfg_84 mod_84_groups mod_84_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_84_mid (a n : ℕ) (ha : a < 84) (hc : a.Coprime 84) (h1 : 10000000000 < n) (h2 : n < 1088000000000) :
    |Bmor10797aCore.Grid.psi 84 a n - (n : ℝ) / (Nat.totient 84 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_84) bkt_24576_meta bkt_24576_micro bkt_24576_tileUnit_eq bkt_24576_tiles bkt_24576_dlog_eq bkt_24576_ewin.2 bkt_24576_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 84 230945 138240 1212870 1074630 151214 (by decide) (by decide) (by decide) baseOk_230945) mod_84_ok a ha hc n h1 h2

end BmorTaskGlue
end
