import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bBatch
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.BaseChecks
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt19456Shared

noncomputable section
namespace BmorTaskGlue

def modCfg_41 : Bmor10797aEngine.ModCfg21 :=
  ⟨41, 12, 14, [], 20, [24], 510510, 92160, 2776560, 2684400, 348641, 8222980095330, 8222980095330, [], [19, 23, 29, 31], [(2, 21), (3, 14), (5, 33), (7, 6), (11, 15), (13, 19), (17, 29), (19, 13), (23, 25), (29, 17), (31, 4)], 227677920, 22, 255, 28, 1016000000000, 447990, 537906, 447982, 29975, 15, 7944, [(6, 1273), (4, 4580), (3, 1338)]⟩
def mod_41_groups : List ℕ := [3, 4, 5, 6]
def mod_41_slots : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 0), (3, 1), (3, 2), (3, 3)]
def modCfg_51 : Bmor10797aEngine.ModCfg21 :=
  ⟨51, 26, 17, [2], 8, [35, 37], 190190, 51840, 830070, 778230, 137981, 6417935684160, 200560490130, [3, 17], [23, 29, 31], [(2, 26), (5, 41), (7, 22), (11, 14), (13, 4), (19, 43), (23, 20), (29, 44), (31, 28)], 84667140, 9, 103, 28, 945000000000, 447990, 536490, 447982, 29503, 15, 7384, [(4, 3656), (3, 2660), (2, 2958), (1, 980)]⟩
def mod_51_groups : List ℕ := [6, 7, 8]
def mod_51_slots : List (ℕ × ℕ) := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11)]
def modCfg_96 : Bmor10797aEngine.ModCfg21 :=
  ⟨96, 118, 32, [2, 2], 4, [65, 31, 37], 95095, 51840, 415035, 363195, 88161, 6417935684160, 200560490130, [2, 3], [17, 23, 29, 31], [(5, 77), (7, 55), (11, 35), (13, 37), (17, 17), (19, 91), (23, 71), (29, 53), (31, 31)], 79686720, 15, 202, 0, 1113000000000, 447990, 539673, 447982, 30564, 15, 8697, [(4, 2281), (3, 2888), (2, 3538), (1, 5697)]⟩
def mod_96_groups : List ℕ := [17, 18, 19]
def mod_96_slots : List (ℕ × ℕ) := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_41_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_19456_cfg bkt_19456_dlog bkt_19456_ewin.1 bkt_19456_banks modCfg_41 mod_41_groups mod_41_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_41_mid (a n : ℕ) (ha : a < 41) (hc : a.Coprime 41) (h1 : 10000000000 < n) (h2 : n < 1016000000000) :
    |Bmor10797aCore.Grid.psi 41 a n - (n : ℝ) / (Nat.totient 41 : ℝ)| + (28 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_41) bkt_19456_meta bkt_19456_micro bkt_19456_tileUnit_eq bkt_19456_tiles bkt_19456_dlog_eq bkt_19456_ewin.2 bkt_19456_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 41 510510 92160 2776560 2684400 348641 (by decide) (by decide) (by decide) baseOk_510510) mod_41_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_51_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_19456_cfg bkt_19456_dlog bkt_19456_ewin.1 bkt_19456_banks modCfg_51 mod_51_groups mod_51_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_51_mid (a n : ℕ) (ha : a < 51) (hc : a.Coprime 51) (h1 : 10000000000 < n) (h2 : n < 945000000000) :
    |Bmor10797aCore.Grid.psi 51 a n - (n : ℝ) / (Nat.totient 51 : ℝ)| + (28 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_51) bkt_19456_meta bkt_19456_micro bkt_19456_tileUnit_eq bkt_19456_tiles bkt_19456_dlog_eq bkt_19456_ewin.2 bkt_19456_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 51 190190 51840 830070 778230 137981 (by decide) (by decide) (by decide) baseOk_190190) mod_51_ok a ha hc n h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mod_96_ok : Bmor10797aEngine.verifyModFromBank21Q_21 bkt_19456_cfg bkt_19456_dlog bkt_19456_ewin.1 bkt_19456_banks modCfg_96 mod_96_groups mod_96_slots = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem mod_96_mid (a n : ℕ) (ha : a < 96) (hc : a.Coprime 96) (h1 : 10000000000 < n) (h2 : n < 1113000000000) :
    |Bmor10797aCore.Grid.psi 96 a n - (n : ℝ) / (Nat.totient 96 : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) :=
  Bmor10797aEngine.verifyModFromBank21Q_21_sound (m := modCfg_96) bkt_19456_meta bkt_19456_micro bkt_19456_tileUnit_eq bkt_19456_tiles bkt_19456_dlog_eq bkt_19456_ewin.2 bkt_19456_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 96 95095 51840 415035 363195 88161 (by decide) (by decide) (by decide) baseOk_95095) mod_96_ok a ha hc n h1 h2

end BmorTaskGlue
end
