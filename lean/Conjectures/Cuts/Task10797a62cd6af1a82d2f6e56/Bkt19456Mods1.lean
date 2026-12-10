import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bBatch
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.BaseChecks
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt19456Shared

noncomputable section
namespace BmorTaskGlue

def modCfg_80 : Bmor10797aEngine.ModCfg21 :=
  ⟨80, 91, 27, [2, 4], 2, [31, 17, 21], 969969, 414720, 6747471, 6332751, 375863, 6417935684160, 200560490130, [2, 5], [23, 29, 31], [(3, 27), (7, 23), (11, 51), (13, 37), (17, 33), (19, 59), (23, 7), (29, 69), (31, 31)], 1079595360, 18, 167, 0, 1064000000000, 447990, 538797, 447982, 30272, 15, 8314, [(4, 2718), (3, 2976), (2, 3295), (1, 3879)]⟩
def mod_80_groups : List ℕ := [14, 15, 16, 17]
def mod_80_slots : List (ℕ × ℕ) := [(0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3)]
def modCfg_100 : Bmor10797aEngine.ModCfg21 :=
  ⟨100, 150, 33, [2], 10, [51, 37], 969969, 414720, 6747471, 6332751, 688678, 8022419605200, 200560490130, [2, 5], [23, 29, 31], [(3, 67), (7, 43), (11, 91), (13, 77), (17, 53), (19, 79), (23, 87), (29, 69), (31, 71)], 1349494200, 11, 160, 0, 1053000000000, 447990, 538599, 447982, 30206, 15, 8232, [(6, 1930), (4, 3671), (3, 1313)]⟩
def mod_100_groups : List ℕ := [20, 21, 22, 23]
def mod_100_slots : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_80_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_19456_cfg bkt_19456_dlog bkt_19456_ewin.1 bkt_19456_banks modCfg_80 mod_80_groups mod_80_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_80_mid (a n : ℕ) (ha : a < 80) (hc : a.Coprime 80) (h1 : 10000000000 < n) (h2 : n < 1064000000000) :
    |Bmor10797aCore.Grid.psi 80 a n - (n : ℝ) / (Nat.totient 80 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_80) bkt_19456_meta bkt_19456_micro bkt_19456_tileUnit_eq bkt_19456_tiles bkt_19456_dlog_eq bkt_19456_ewin.2 bkt_19456_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 80 969969 414720 6747471 6332751 375863 (by decide) (by decide) (by decide) baseOk_969969) mod_80_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_100_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_19456_cfg bkt_19456_dlog bkt_19456_ewin.1 bkt_19456_banks modCfg_100 mod_100_groups mod_100_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_100_mid (a n : ℕ) (ha : a < 100) (hc : a.Coprime 100) (h1 : 10000000000 < n) (h2 : n < 1053000000000) :
    |Bmor10797aCore.Grid.psi 100 a n - (n : ℝ) / (Nat.totient 100 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_100) bkt_19456_meta bkt_19456_micro bkt_19456_tileUnit_eq bkt_19456_tiles bkt_19456_dlog_eq bkt_19456_ewin.2 bkt_19456_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 100 969969 414720 6747471 6332751 688678 (by decide) (by decide) (by decide) baseOk_969969) mod_100_ok a ha hc n h1 h2

end BmorTaskGlue
end
