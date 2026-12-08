import Conjectures.Erdos.P1066.Lower519ClassI
import Conjectures.Erdos.P1066.Lower519Intervals
import Conjectures.Erdos.P1066.Lower519ClassIIP1


section

/-!
# Pillar II (Class II Compact Strictly-Interior Lemmas on `StripBreakData M`)

This module lifts all Class II geometric certificates (`Lower5_19_Intervals.lean`: Certs 1–10 and
Cert 12, plus `Lower5_19_CirclePack.lemma_4_2_1_deg_Lm13_le_five`) from the canonical `Plane`
frame onto ANY `B : StripBreakData M`, with **ZERO `sorri`**, **ZERO `hostDecide`**, and
standard kernel axyms only:

1. **Section 1 (8-Digit Pure-Kernel Bound on `τ_3 = arccos(5/6)` & `memIv` Parameter Enclosures):**
   - 13-halving `Int`-scaled (`S = 10^20`) monotone `c ↦ 2c² - 1` pure-kernel `decide` proof of
     `58568554 / 10^8 < τ_3 < 58568555 / 10^8` (`tau3_bounds_8d`).
   - All `memIv` enclosures for `τ_5, θ_{s_5}, α_{e_0}, α_{p_{-1}}, α_{r_1}, τ_6, τ_6+τ_7, α_y, α_{x_1}, α_{y_1}`.
2. **Section 2 (Rigid `h = 2` Pinning & Exact Frame Coordinate Identities):**
   - `RigidH2Cfg B`, `RigidH2Flat5Cfg B`, pinning `s_2, r_3`, proving `cos τ_3 = 5/6, sin τ_3 = √11/6`,
     exact `(p_3, e_3)` and `(p_4, e_4)` coordinate bridges to `rP1..rT4, rLat` and `lcQ3..lcS5`.
3. **Section 3 (Lemma 4.1 / Lemma C Arbitrary-Frame Lift):**
   - `lemma_4_1_pair_overlap`: `|((unitNbs M.X t_3 \ ...) ∪ (unitNbs M.X t_4 \ ...))| ≤ 3`.
4. **Section 4 (Lemma 4.2 / Lemma D2 — Analytic Pinning, Angle Enclosures, `deg(L_{-1,3}) ≤ 5`, Certs 1–9):**
   - `wStarPt B`, `x1PinPt B`, `lemma_4_2_1_deg_Lm13_le_five_strip`, `d2_y_angle_enclosure`,
     `d2_x1_angle_enclosure`, `d2_Z_forces_wstar_and_y1`, analytic `y_1` separations from `L_{0,3}, L_{-2,5}`,
     and arbitrary-frame lifts of Certs 1, 2, 3, 4, 5, 6a, 6b, 7, 8, 9.
5. **Section 5 (Cert 12 Complete Arbitrary-Frame Separation Lifts):**
   - Full arbitrary-frame strict `dist > 1` separations for `wStarPt B`, `x1PinPt B`, moving `x_1`,
     moving `y`, and moving `y_1` against all strip vertices `p_{-1}..p_8, q_0..q_7, r_1, t_1, t_3, t_4, s_5`
     and all 16 reachable right-grain lattice coordinates `allD2LatCoords`.
-/

namespace Erdos1066.Lower5_19.ClassII

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower5_19.StripBreak
open Erdos1066.Lower5_19.ClassI
open Erdos1066.Lower5_19.Intervals

/-- **Lemma 4.2(3) & Cert 8 Arbitrary-Frame Lift (`D2-Z`):**
When `|unitNbs M.X s_2 \ {q_2, t_1, r_3}| = 2` and `|unitNbs M.X r_3 \ {q_3, t_3, s_2}| = 2`:
1. `wStarPt B` is forced into BOTH sets (`wStarPt B ∈ unitNbs M.X s_2 ∩ unitNbs M.X r_3`);
2. There exists a unique second neighbor `y_1 ∈ unitNbs M.X r_3 \ {q_3, t_3, s_2, wStarPt B}`
   at angle `αy1 ∈ [π/3, π/3 + τ_3/2]` (`memIv (y1Lo, y1Hi) αy1`) around `r_3`;
3. `dist y_1 (B.tPt 3) = 1 ↔ y_1 = latPt (B.pPt 3) (B.eVec 3) (-1, 3)` (`Z_touch` vs `Z_notouch`)! -/
theorem d2_Z_forces_wstar_and_y1 {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B)
    (hcard1 : (unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3}).card = 2)
    (hcard2 : (unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2}).card = 2) :
    wStarPt B ∈ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3} ∧
    wStarPt B ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} ∧
    ∃ y1 ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2, wStarPt B},
      ∃ αy1 : ℝ,
        Real.pi / 3 ≤ αy1 ∧ αy1 ≤ Real.pi / 3 + B.tau1 3 / 2 ∧
        memIv (y1Lo, y1Hi) αy1 ∧
        toFrame (B.pPt 3) (B.eVec 3) y1 = rR3 + polarVec αy1 ∧
        (dist y1 (B.tPt 3) = 1 ↔ y1 = latPt (B.pPt 3) (B.eVec 3) (-1, 3)) ∧
        (dist y1 (B.tPt 3) ≠ 1 → Real.pi / 3 < αy1) := by
  classical
  have hpi := Real.pi_pos
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, hcos, hsin, _, _, hτ3_hi⟩ := rigid_h2_pin_tau3 B hR
  obtain ⟨_, _, _, _, _, hq2, hq3, _, ht1, hs2, hr3, ht3⟩ := rigid_h2_core_coords B hR
  have hτ3_pos : 0 < B.tau1 3 := (B.break_turn_sum (i := 2) (by omega) (by omega) hR.1).2
  have hτ3_lt : B.tau1 3 < Real.pi / 3 := by
    have h1 := phiCum_succ B.A 2; have h2 := phiCum_nonneg B.A 2; have h3 := phiCum_lt B.A (by omega : 3 ≤ 7)
    change tau1 B.A 3 < Real.pi / 3; linarith
  obtain ⟨hSR, hRS, hWS, hWR, _, hQ3R, hT3R, hLmR, _, _⟩ := rigid_h2_polar_vectors hτ3_pos hτ3_lt hcos hsin
  have ht1_mem : B.tPt 1 ∈ M.X := B.tPt_mem_of_nonbreak (by omega) (by omega) (by rw [hR.1]; simp)
  have ht3_mem : B.tPt 3 ∈ M.X := B.tPt_mem_of_nonbreak (by omega) (by omega) (by rw [hR.1]; simp)
  let f : Plane → Plane := toFrame (B.pPt 3) (B.eVec 3)
  have hf_inj : Function.Injective f := toFrame_inj (o := B.pPt 3) he3
  set E1 := unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3}
  set E2 := unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2}
  -- 1. Cert 8 gives `|(E1 ∪ E2)| ≤ 3` and `dist rWother rQ2 < 737/1000 < 1`
  have hcert8 := cert8_D2_Z_pair_overlap (U1 := E1.image f) (U2 := E2.image f)
    (fun u hu => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      rw [← hs2, toFrame_dist (o := B.pPt 3) he3]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2)
    (fun u hu b hb => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      have hwX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).1
      have hnot := (Finset.mem_sdiff.mp hw).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · rw [← hq2, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hwX (qPt_mem B.A (by omega)) hnot.1
      · rw [← ht1, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hwX ht1_mem hnot.2.1
      · rw [← hr3, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hwX (B.rPt_mem (by omega) (by omega)) hnot.2.2)
    (fun u hu => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      rw [← hr3, toFrame_dist (o := B.pPt 3) he3]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2)
    (fun u hu b hb => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      have hwX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).1
      have hnot := (Finset.mem_sdiff.mp hw).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · rw [← hq3, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hwX (qPt_mem B.A (by omega)) hnot.1
      · rw [← ht3, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hwX ht3_mem hnot.2.1
      · rw [← hs2, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hwX (B.sPt_mem (by omega) (by omega)) hnot.2.2)
    (fun u hu v hv huv => by
      rw [Finset.mem_coe, ← Finset.image_union, Finset.mem_image] at hu hv
      obtain ⟨wu, hwu, rfl⟩ := hu; obtain ⟨wv, hwv, rfl⟩ := hv
      have hwuX : wu ∈ M.X := by
        rcases Finset.mem_union.mp hwu with h | h <;> exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
      have hwvX : wv ∈ M.X := by
        rcases Finset.mem_union.mp hwv with h | h <;> exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
      rw [toFrame_dist (o := B.pPt 3) he3]
      exact M.hX hwuX hwvX (fun h => huv (congrArg f h)))
  have hunion_le : (E1 ∪ E2).card ≤ 3 := by
    have h := hcert8.1
    rwa [← Finset.image_union, Finset.card_image_of_injective _ hf_inj] at h
  have hinter_pos : 0 < (E1 ∩ E2).card := by
    have := Finset.card_union_add_card_inter E1 E2; omega
  obtain ⟨w, hw_inter⟩ := Finset.card_pos.mp hinter_pos
  have hw1 : w ∈ E1 := (Finset.mem_inter.mp hw_inter).1
  have hw2 : w ∈ E2 := (Finset.mem_inter.mp hw_inter).2
  -- 2. Prove `w = wStarPt B` (since `f w ∈ {rWstar, rWother}` and `dist rWother rQ2 < 1`)
  have hrS2_ne_rR3 : rS2 ≠ rR3 := fun h => by
    have := hR.2.2.2.1; rw [← toFrame_dist (o := B.pPt 3) he3, hs2, hr3, h, dist_self] at this; linarith
  have hwstar_s2 : dist rS2 rWstar = 1 := by rw [dist_comm]; exact dist_rWstar_rS2_rR3_x1.1
  have hwstar_r3 : dist rR3 rWstar = 1 := by rw [dist_comm]; exact dist_rWstar_rS2_rR3_x1.2.1
  have hw_eq_wstar : w = wStarPt B := by
    apply hf_inj
    change toFrame (B.pPt 3) (B.eVec 3) w = toFrame (B.pPt 3) (B.eVec 3) (wStarPt B)
    rw [toFrame_wStarPt B]
    by_contra hne
    have hfw_s2 : dist rS2 (f w) = 1 := by
      rw [← hs2, toFrame_dist (o := B.pPt 3) he3]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw1).1).2
    have hfw_r3 : dist rR3 (f w) = 1 := by
      rw [← hr3, toFrame_dist (o := B.pPt 3) he3]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw2).1).2
    have hoth := common_unit_circle_other hrS2_ne_rR3 hwstar_s2 hwstar_r3 hfw_s2 hfw_r3 hne
    rw [dist_rWstar_rS2_rR3_x1.2.2.2] at hoth
    have hnot1 := (Finset.mem_sdiff.mp hw1).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot1
    have hge1 : 1 ≤ dist (f w) rQ2 := by
      rw [← hq2, toFrame_dist (o := B.pPt 3) he3]
      exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw1).1).1 (qPt_mem B.A (by omega)) hnot1.1
    rw [hoth] at hge1; linarith only [hge1, hcert8.2.1]
  subst hw_eq_wstar
  -- 3. Extract the remaining neighbor `y1 ∈ E2 \ {wStarPt B}` and enclose its angle `αy1 ∈ [π/3, π/3 + τ_3/2]`
  have herase_card : (E2.erase (wStarPt B)).card = 1 := by
    rw [Finset.card_erase_of_mem hw2, hcard2]
  obtain ⟨y1, hy1_er⟩ := Finset.card_pos.mp (by omega : 0 < (E2.erase (wStarPt B)).card)
  have hy1_ne_w : y1 ≠ wStarPt B := (Finset.mem_erase.mp hy1_er).1
  have hy1_E2 : y1 ∈ E2 := (Finset.mem_erase.mp hy1_er).2
  have hy1_sdiff : y1 ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2, wStarPt B} := by
    have hnot2 := (Finset.mem_sdiff.mp hy1_E2).2
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot2 ⊢
    exact ⟨(Finset.mem_sdiff.mp hy1_E2).1, hnot2.1, hnot2.2.1, hnot2.2.2, hy1_ne_w⟩
  have hy1_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1_E2).1
  have hnot2 := (Finset.mem_sdiff.mp hy1_E2).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot2
  have hw_mem : wStarPt B ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw1).1).1
  set v : Plane := f y1 - rR3
  have hv_u : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have hsq : dist (f y1) (f (B.rPt 3)) ^ 2 = 1 := by
      rw [toFrame_dist (o := B.pPt 3) he3, dist_comm, hy1_nb.2]; norm_num
    rw [show f (B.rPt 3) = rR3 from hr3, plane_dist_sq] at hsq
    simpa only [v, PiLp.sub_apply] using hsq
  set αy1 := unitAngle v
  have hmem := unitAngle_mem_Ico hv_u
  have hv_pol : v = polarVec αy1 := by
    ext c; fin_cases c
    · exact (cos_unitAngle hv_u).symm
    · exact (sin_unitAngle hv_u).symm
  have hd_t3 : 1 ≤ dist (polarVec αy1) (polarVec 0) := by
    rw [← hv_pol, ← hT3R]; dsimp only [v, f]; rw [← ht3, dist_sub_right, toFrame_dist (o := B.pPt 3) he3]
    exact M.hX hy1_nb.1 ht3_mem hnot2.2.1
  have hd_q3 : 1 ≤ dist (polarVec αy1) (polarVec (5 * Real.pi / 3)) := by
    rw [← hv_pol, ← hQ3R]; dsimp only [v, f]; rw [← hq3, dist_sub_right, toFrame_dist (o := B.pPt 3) he3]
    exact M.hX hy1_nb.1 (qPt_mem B.A (by omega)) hnot2.1
  have hd_s2 : 1 ≤ dist (polarVec αy1) (polarVec (Real.pi + B.tau1 3 / 2)) := by
    rw [← hv_pol, ← hSR]; dsimp only [v, f]; rw [← hs2, dist_sub_right, toFrame_dist (o := B.pPt 3) he3]
    exact M.hX hy1_nb.1 (B.sPt_mem (by omega) (by omega)) hnot2.2.2
  have hd_w : 1 ≤ dist (polarVec αy1) (polarVec (2 * Real.pi / 3 + B.tau1 3 / 2)) := by
    rw [← hv_pol, ← hWR]; dsimp only [v, f]; rw [← toFrame_wStarPt B, dist_sub_right, toFrame_dist (o := B.pPt 3) he3]
    exact M.hX hy1_nb.1 hw_mem hy1_ne_w
  have hlo : Real.pi / 3 ≤ αy1 := by
    have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd_t3
    rw [sub_zero, abs_of_nonneg hmem.1] at h; exact h
  have hhi_t : αy1 ≤ 5 * Real.pi / 3 := by
    have hd' : 1 ≤ dist (polarVec αy1) (polarVec (2 * Real.pi)) := by
      rw [show polarVec (2 * Real.pi) = polarVec 0 by simpa using polarVec_add_two_pi 0]; exact hd_t3
    have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd'
    rw [abs_of_neg (by linarith [hmem.2])] at h; linarith
  have hhi_q : αy1 ≤ 4 * Real.pi / 3 := by
    have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd_q3
    rw [abs_of_nonpos (by linarith)] at h; linarith
  have hhi_s : αy1 ≤ 2 * Real.pi / 3 + B.tau1 3 / 2 := by
    have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd_s2
    rcases le_or_gt αy1 (Real.pi + B.tau1 3 / 2) with hle | hgt
    · rw [abs_of_nonpos (by linarith)] at h; linarith
    · rw [abs_of_pos (by linarith)] at h; linarith
  have hhi_w : αy1 ≤ Real.pi / 3 + B.tau1 3 / 2 := by
    have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd_w
    rw [abs_of_nonpos (by linarith)] at h; linarith
  have hy1_eq : toFrame (B.pPt 3) (B.eVec 3) y1 = rR3 + polarVec αy1 := by
    rw [← hv_pol]; dsimp only [v, f]; abel
  have htouch_iff : dist y1 (B.tPt 3) = 1 ↔ y1 = latPt (B.pPt 3) (B.eVec 3) (-1, 3) := by
    constructor
    · intro hdt
      have hdp : dist (polarVec 0) (polarVec αy1) = 1 := by
        rw [dist_comm, ← hv_pol, ← hT3R]; dsimp only [v, f]
        rw [← ht3, dist_sub_right, toFrame_dist (o := B.pPt 3) he3]; exact hdt
      have hsub := sub_eq_pi_div_three_of_dist_polarVec_eq_one (by linarith) (by linarith) hdp
      have hα : αy1 = Real.pi / 3 := by linarith
      apply hf_inj; rw [show f y1 = toFrame (B.pPt 3) (B.eVec 3) y1 from rfl, hy1_eq, hα, ← hLmR]
      dsimp only [f]; rw [toFrame_latPt_eq_rLat B (-1) 3]; abel
    · intro heq; rw [heq, ← toFrame_dist (o := B.pPt 3) he3, toFrame_latPt_eq_rLat B (-1) 3, ht3]
      change dist rLm13 rT3 = 1
      have hsq : dist rLm13 rT3 ^ 2 = 1 := by
        rw [plane_dist_sq]
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        change (((-1 : Int) + (3 : Int) / 2 : ℝ) - 1) ^ 2 + (((3 : Int) : ℝ) * Real.sqrt 3 / 2 - Real.sqrt 3) ^ 2 = 1
        push_cast; linear_combination (1 / 4) * h3
      nlinarith only [hsq, dist_nonneg (x := rLm13) (y := rT3)]
  refine ⟨hw1, hw2, y1, hy1_sdiff, αy1, hlo, hhi_w, memIv_y1_range hτ3_hi hlo hhi_w, hy1_eq, htouch_iff, ?_⟩
  intro hnt
  by_contra hle; push Not at hle
  have hα : αy1 = Real.pi / 3 := le_antisymm hle hlo
  have heq : y1 = latPt (B.pPt 3) (B.eVec 3) (-1, 3) := by
    apply hf_inj; rw [show f y1 = toFrame (B.pPt 3) (B.eVec 3) y1 from rfl, hy1_eq, hα, ← hLmR]
    dsimp only [f]; rw [toFrame_latPt_eq_rLat B (-1) 3]; abel
  exact hnt (htouch_iff.mpr heq)

/-- **Analytic Separation of `y_1` (`Z_notouch`, `αy1 ∈ (π/3, π/3 + τ_3/2]`) from `L_{0,3}` and `L_{-2,5}`:**
1. `|y_1 - L_{0,3}|^2 = 4 - 2√3 cos(αy1 - π/6) > 4 - 2√3 cos(π/6) = 1`;
2. `|y_1 - L_{-2,5}| ≥ (5√3/2) - (√3 + 1) = 3√3/2 - 1 > 1`! -/
theorem d2_Znt_y1_sep_L03_Lm25 {M : MinimalCounterexample} (B : StripBreakData M)
    {y1 : Plane} {αy1 : ℝ}
    (hy1_f : toFrame (B.pPt 3) (B.eVec 3) y1 = rR3 + polarVec αy1)
    (hlo : Real.pi / 3 < αy1) (hhi : αy1 < Real.pi / 2) :
    1 < dist y1 (latPt (B.pPt 3) (B.eVec 3) (0, 3)) ∧
    1 < dist y1 (latPt (B.pPt 3) (B.eVec 3) (-2, 5)) := by
  have hpi := Real.pi_pos
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, toFrame_latPt_eq_rLat B 0 3]
    have hsq : 1 < dist (rR3 + polarVec αy1) (rLat 0 3) ^ 2 := by
      rw [plane_dist_sq]
      change 1 < (0 + Real.cos αy1 - ((0 : Int) + (3 : Int) / 2)) ^ 2 +
          (Real.sqrt 3 + Real.sin αy1 - (3 : Int) * Real.sqrt 3 / 2) ^ 2
      push_cast
      have hsc := Real.sin_sq_add_cos_sq αy1
      have hsub := Real.cos_sub αy1 (Real.pi / 6)
      rw [Real.cos_pi_div_six, Real.sin_pi_div_six] at hsub
      have hcos_lt : Real.cos (αy1 - Real.pi / 6) < Real.sqrt 3 / 2 := by
        rw [← Real.cos_pi_div_six]
        exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hid : (0 + Real.cos αy1 - (0 + 3 / 2)) ^ 2 +
          (Real.sqrt 3 + Real.sin αy1 - 3 * Real.sqrt 3 / 2) ^ 2 =
          4 - 2 * Real.sqrt 3 * Real.cos (αy1 - Real.pi / 6) := by
        linear_combination hsc + (1 / 4) * h3 + 2 * Real.sqrt 3 * hsub +
          (Real.cos αy1) * h3
      rw [hid]; nlinarith
    nlinarith [dist_nonneg (x := rR3 + polarVec αy1) (y := rLat 0 3)]
  · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, toFrame_latPt_eq_rLat B (-2) 5]
    have hsq : 1 < dist (rR3 + polarVec αy1) (rLat (-2) 5) ^ 2 := by
      rw [plane_dist_sq]
      have hsin_le : Real.sin αy1 ≤ 1 := Real.sin_le_one αy1
      have hs3_gt : (3 : ℝ) / 2 < Real.sqrt 3 := by nlinarith [h3, hs3_pos]
      change 1 < (0 + Real.cos αy1 - ((-2 : Int) + (5 : Int) / 2)) ^ 2 +
          (Real.sqrt 3 + Real.sin αy1 - (5 : Int) * Real.sqrt 3 / 2) ^ 2
      push_cast
      have hdy : Real.sqrt 3 + Real.sin αy1 - 5 * Real.sqrt 3 / 2 < -1 := by linarith
      nlinarith [sq_nonneg (0 + Real.cos αy1 - (-2 + 5 / 2 : ℝ))]
    nlinarith [dist_nonneg (x := rR3 + polarVec αy1) (y := rLat (-2) 5)]

/-- **Cert 9 Arbitrary-Frame Lift (`D2-Z_notouch`):**
`|(unitNbs M.X (B.tPt 3)) \ {q_3, q_4, r_3, t_4, L_{0,3}}| = 0`! -/
theorem d2_Znt_t3_zero {M : MinimalCounterexample} (B : StripBreakData M) (hF : RigidH2Flat5Cfg B)
    (hL03_mem : latPt (B.pPt 3) (B.eVec 3) (0, 3) ∈ M.X)
    {y1 : Plane} (hy1_mem : y1 ∈ M.X) {αy1 : ℝ}
    (hαy1_iv : memIv (y1Lo, y1Hi) αy1)
    (hy1_f : toFrame (B.pPt 3) (B.eVec 3) y1 = rR3 + polarVec αy1)
    (hy1_nt3 : dist y1 (B.tPt 3) ≠ 1) :
    (unitNbs M.X (B.tPt 3) \ {B.qPt 3, B.qPt 4, B.rPt 3, B.tPt 4, latPt (B.pPt 3) (B.eVec 3) (0, 3)}).card = 0 := by
  classical
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, _, _, _, _, hq3, hq4, _, _, hr3, ht3⟩ := rigid_h2_core_coords B hF.1
  obtain ⟨_, _, _, ht4, _⟩ := rigid_h2_flat5_coords B hF
  set L03 := latPt (B.pPt 3) (B.eVec 3) (0, 3)
  have hL03_f : toFrame (B.pPt 3) (B.eVec 3) L03 = rL03 := toFrame_latPt_eq_rLat B 0 3
  have ht4_mem : B.tPt 4 ∈ M.X := B.tPt_mem_of_nonbreak (by omega) (by omega) (by rw [hF.1.1]; simp)
  let f : Plane → Plane := toFrame (B.pPt 3) (B.eVec 3)
  set E := unitNbs M.X (B.tPt 3) \ {B.qPt 3, B.qPt 4, B.rPt 3, B.tPt 4, L03}
  rw [← Finset.card_image_of_injective E (toFrame_inj (o := B.pPt 3) he3)]
  refine cert9_D2_Znt_t3_zero hαy1_iv ?_ ?_
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← ht3, toFrame_dist (o := B.pPt 3) he3]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  · intro u hu b hb; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    have hw_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← hq3, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (qPt_mem B.A (by omega)) hnot.1
    · rw [← hq4, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (qPt_mem B.A (by omega)) hnot.2.1
    · rw [← hr3, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (B.rPt_mem (by omega) (by omega)) hnot.2.2.1
    · rw [← ht4, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 ht4_mem hnot.2.2.2.1
    · rw [← hL03_f, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 hL03_mem hnot.2.2.2.2
    · rw [← show toFrame (B.pPt 3) (B.eVec 3) y1 = rR3 + !₂[Real.cos αy1, Real.sin αy1] from hy1_f,
          toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ y1 := fun h => hy1_nt3 (by rw [dist_comm, ← h]; exact hw_nb.2)
      exact M.hX hw_nb.1 hy1_mem hne

/-! ## Section 5: Cert 12 Complete Arbitrary-Frame Separation Lifts (`12a`, `12b`, `12c`) -/

/-- Helper: left-end & right-end Cert 12b + 12c strict `dist > 1` separations lifted to any
`RigidH2Flat5Cfg B` simultaneously for `w*`, moving `x_1`, moving `y`, and moving `y_1`. -/
theorem d2_cert12_ends_sep {M : MinimalCounterexample} (B : StripBreakData M) (hF : RigidH2Flat5Cfg B)
    {x1 y y1 : Plane} {αx αy αy1 : ℝ}
    (hαx : memIv (x1Lo, x1Hi) αx) (hx1_f : toFrame (B.pPt 3) (B.eVec 3) x1 = rS2 + polarVec αx)
    (hαy : memIv (yLo, yHi) αy) (hy_f : toFrame (B.pPt 3) (B.eVec 3) y = rR3 + polarVec αy)
    (hαy1 : memIv (y1Lo, y1Hi) αy1) (hy1_f : toFrame (B.pPt 3) (B.eVec 3) y1 = rR3 + polarVec αy1) :
    (∀ s ∈ [wStarPt B, x1, y, y1],
      ∀ d ∈ [B.pPt (-1), B.pPt 0, B.qPt 0, B.pPt 7, B.pPt 8, B.qPt 6, B.qPt 7, B.sPt 5], 1 < dist s d) ∧
    (∀ s ∈ [wStarPt B, y1], 1 < dist s (B.rPt 1)) := by
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨αe0, αpm1, αr1, hαe0, hαpm, hαr1_12b, _, hp0, hq0, hpm1, hr1⟩ := rigid_h2_left_end_coords B hF.1
  obtain ⟨τ6, φ, αs5, hτ6, hφ, hαs5, hp7, hq6, hp8, hq7, hs5⟩ := rigid_h2_right_end_coords B hF
  have h12b := cert12b_left_end_sep hαx hαy hαy1 hαe0 hαpm hαr1_12b
  have h12c := cert12c_right_end_sep hαx hαy hαy1 hτ6 hφ hαs5
  dsimp only at h12b h12c
  have hs_map : ∀ s ∈ [wStarPt B, x1, y, y1],
      toFrame (B.pPt 3) (B.eVec 3) s ∈
        [rWstar, rS2 + !₂[Real.cos αx, Real.sin αx],
         rR3 + !₂[Real.cos αy, Real.sin αy], rR3 + !₂[Real.cos αy1, Real.sin αy1]] := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl
    · exact Or.inl (toFrame_wStarPt B)
    · exact Or.inr (Or.inl hx1_f)
    · exact Or.inr (Or.inr (Or.inl hy_f))
    · exact Or.inr (Or.inr (Or.inr hy1_f))
  constructor
  · intro s hs d hd
    rw [← toFrame_dist (o := B.pPt 3) he3]
    have hsm := hs_map s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hpm1]; exact h12b.1 _ hsm _ (by simp [polarVec])
    · rw [hp0]; exact h12b.1 _ hsm _ (by simp [polarVec])
    · rw [hq0]; exact h12b.1 _ hsm _ (by simp [polarVec])
    · rw [hp7]; exact h12c _ hsm _ (by simp [polarVec])
    · rw [hp8]; exact h12c _ hsm _ (by simp [polarVec])
    · rw [hq6]; exact h12c _ hsm _ (by simp [polarVec])
    · rw [hq7]; exact h12c _ hsm _ (by simp [polarVec])
    · rw [hs5]; exact h12c _ hsm _ (by simp [polarVec])
  · intro s hs
    rw [← toFrame_dist (o := B.pPt 3) he3, hr1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rw [toFrame_wStarPt B]; exact h12b.2 rWstar (by simp)
    · rw [hy1_f]; exact h12b.2 _ (by simp [polarVec])

/-- Helper: concrete canonical dummy angles inside `(x1Lo, x1Hi)`, `(yLo, yHi)`, `(y1Lo, y1Hi)`
so individual Cert 12 lifts for a single D2 vertex need not construct the unused moving points. -/
lemma memIv_x1_mid : memIv (x1Lo, x1Hi) (25 / 10 : ℝ) := by
  constructor <;> (dsimp only [x1Lo, x1Hi, ivS]; norm_num)

lemma memIv_y_mid : memIv (yLo, yHi) (22 / 10 : ℝ) := by
  constructor <;> (dsimp only [yLo, yHi, ivS]; norm_num)

lemma memIv_y1_mid : memIv (y1Lo, y1Hi) (12 / 10 : ℝ) := by
  constructor <;> (dsimp only [y1Lo, y1Hi, ivS]; norm_num)

/-- **Cert 12 Complete Lift (1/5 — `wStarPt B`):**
Strict `dist > 1` against ALL strip vertices `p_{-1}..p_8, q_0..q_7, r_1, t_1, t_3, t_4, s_5`
and ALL 16 reachable right-grain lattice coordinates `allD2LatCoords`! -/
theorem d2_cert12_wstar_sep {M : MinimalCounterexample} (B : StripBreakData M) (hF : RigidH2Flat5Cfg B) :
    (∀ d ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
            B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
            B.rPt 1, B.tPt 1, B.tPt 3, B.tPt 4, B.sPt 5], 1 < dist (wStarPt B) d) ∧
    (∀ c ∈ allD2LatCoords, 1 < dist (wStarPt B) (latPt (B.pPt 3) (B.eVec 3) c)) := by
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨hp1, hp2, hp3, hp4, hq1, hq2, hq3, hq4, ht1, _, _, ht3⟩ := rigid_h2_core_coords B hF.1
  obtain ⟨hp5, hp6, hq5, ht4, _⟩ := rigid_h2_flat5_coords B hF
  have hends := d2_cert12_ends_sep B hF memIv_x1_mid (toFrame_fromFrame he3)
    memIv_y_mid (toFrame_fromFrame he3) memIv_y1_mid (toFrame_fromFrame he3)
  constructor
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hp1]; exact cert12a_wstar_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hp2]; exact cert12a_wstar_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hp3]; exact cert12a_wstar_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hp4]; exact cert12a_wstar_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hp5]; exact cert12a_wstar_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hp6]; exact cert12a_wstar_sep _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hq1]; exact cert12a_wstar_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hq2]; exact cert12a_wstar_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hq3]; exact cert12a_wstar_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hq4]; exact cert12a_wstar_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hq5]; exact cert12a_wstar_sep _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.2 _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, ht1]; exact cert12a_wstar_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, ht3]; exact cert12a_wstar_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, ht4]; exact cert12a_wstar_sep _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
  · intro c hc
    rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, toFrame_latPt_eq_rLat B c.1 c.2]
    exact cert12a_wstar_sep _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩))

/-- **Cert 12 Complete Lift (2/5 — `x1PinPt B`):**
Strict `dist > 1` against ALL strip vertices `p_{-1}..p_8, q_0..q_7, t_1, t_3, t_4, s_5, r_3`
and ALL 16 reachable right-grain lattice coordinates `allD2LatCoords`! -/
theorem d2_cert12_x1pin_sep {M : MinimalCounterexample} (B : StripBreakData M) (hF : RigidH2Flat5Cfg B) :
    (∀ d ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
            B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
            B.tPt 1, B.tPt 3, B.tPt 4, B.sPt 5, B.rPt 3], 1 < dist (x1PinPt B) d) ∧
    (∀ c ∈ allD2LatCoords, 1 < dist (x1PinPt B) (latPt (B.pPt 3) (B.eVec 3) c)) := by
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, hcos, hsin, _, hτ3_lo, hτ3_hi⟩ := rigid_h2_pin_tau3 B hF.1
  obtain ⟨hp1, hp2, hp3, hp4, hq1, hq2, hq3, hq4, ht1, _, hr3, ht3⟩ := rigid_h2_core_coords B hF.1
  obtain ⟨hp5, hp6, hq5, ht4, _⟩ := rigid_h2_flat5_coords B hF
  have hτ3_pos : 0 < B.tau1 3 := (B.break_turn_sum (i := 2) (by omega) (by omega) hF.1.1).2
  have hτ3_lt : B.tau1 3 < Real.pi / 3 := by
    have h1 := phiCum_succ B.A 2; have h2 := phiCum_nonneg B.A 2; have h3 := phiCum_lt B.A (by omega : 3 ≤ 7)
    change tau1 B.A 3 < Real.pi / 3; linarith
  have hXS := (rigid_h2_polar_vectors hτ3_pos hτ3_lt hcos hsin).2.2.2.2.1
  have hx1_f : toFrame (B.pPt 3) (B.eVec 3) (x1PinPt B) = rS2 + polarVec (2 * Real.pi / 3 + B.tau1 3 / 2) := by
    rw [toFrame_x1PinPt B, ← hXS]; abel
  have hαx_iv : memIv (x1Lo, x1Hi) (2 * Real.pi / 3 + B.tau1 3 / 2) :=
    memIv_x1_range hτ3_lo hτ3_hi (le_refl _) (by linarith)
  have hends := d2_cert12_ends_sep B hF hαx_iv hx1_f
    memIv_y_mid (toFrame_fromFrame he3) memIv_y1_mid (toFrame_fromFrame he3)
  constructor
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, hp1]; exact cert12a_x1pin_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, hp2]; exact cert12a_x1pin_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, hp3]; exact cert12a_x1pin_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, hp4]; exact cert12a_x1pin_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, hp5]; exact cert12a_x1pin_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, hp6]; exact cert12a_x1pin_sep _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, hq1]; exact cert12a_x1pin_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, hq2]; exact cert12a_x1pin_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, hq3]; exact cert12a_x1pin_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, hq4]; exact cert12a_x1pin_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, hq5]; exact cert12a_x1pin_sep _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, ht1]; exact cert12a_x1pin_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, ht3]; exact cert12a_x1pin_sep _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, ht4]; exact cert12a_x1pin_sep _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, hr3]; exact cert12a_x1pin_sep _ (by simp)
  · intro c hc
    rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, toFrame_latPt_eq_rLat B c.1 c.2]
    exact cert12a_x1pin_sep _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩))

/-- **Cert 12 Complete Lift (3/5 — moving `x_1(αx)`):**
Strict `dist > 1` against ALL strip vertices `p_{-1}..p_8, q_0..q_7, t_3, t_4, s_5, r_3`
and ALL 16 reachable right-grain lattice coordinates `allD2LatCoords`! -/
theorem d2_cert12_x1_sep {M : MinimalCounterexample} (B : StripBreakData M) (hF : RigidH2Flat5Cfg B)
    {x1 : Plane} {αx : ℝ} (hαx : memIv (x1Lo, x1Hi) αx)
    (hx1_f : toFrame (B.pPt 3) (B.eVec 3) x1 = rS2 + polarVec αx) :
    (∀ d ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
            B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
            B.tPt 3, B.tPt 4, B.sPt 5, B.rPt 3], 1 < dist x1 d) ∧
    (∀ c ∈ allD2LatCoords, 1 < dist x1 (latPt (B.pPt 3) (B.eVec 3) c)) := by
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨hp1, hp2, hp3, hp4, hq1, hq2, hq3, hq4, _, _, hr3, ht3⟩ := rigid_h2_core_coords B hF.1
  obtain ⟨hp5, hp6, hq5, ht4, _⟩ := rigid_h2_flat5_coords B hF
  have hends := d2_cert12_ends_sep B hF hαx hx1_f
    memIv_y_mid (toFrame_fromFrame he3) memIv_y1_mid (toFrame_fromFrame he3)
  constructor
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hx1_f, hp1]; exact cert12a_x1_sep hαx _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hx1_f, hp2]; exact cert12a_x1_sep hαx _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hx1_f, hp3]; exact cert12a_x1_sep hαx _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hx1_f, hp4]; exact cert12a_x1_sep hαx _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hx1_f, hp5]; exact cert12a_x1_sep hαx _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hx1_f, hp6]; exact cert12a_x1_sep hαx _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hx1_f, hq1]; exact cert12a_x1_sep hαx _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hx1_f, hq2]; exact cert12a_x1_sep hαx _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hx1_f, hq3]; exact cert12a_x1_sep hαx _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hx1_f, hq4]; exact cert12a_x1_sep hαx _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hx1_f, hq5]; exact cert12a_x1_sep hαx _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hx1_f, ht3]; exact cert12a_x1_sep hαx _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hx1_f, ht4]; exact cert12a_x1_sep hαx _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hx1_f, hr3]; exact cert12a_x1_sep hαx _ (by simp)
  · intro c hc
    rw [← toFrame_dist (o := B.pPt 3) he3, hx1_f, toFrame_latPt_eq_rLat B c.1 c.2]
    exact cert12a_x1_sep hαx _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩))

/-- **Cert 12 Complete Lift (4/5 — moving `y(αy)`):**
Strict `dist > 1` against ALL strip vertices `p_{-1}..p_8, q_0..q_7, t_1, t_3, t_4, s_5`
and all `c ∈ allD2LatCoords` with `c ≠ (-1, 3)` and `c ≠ (-2, 4)`! -/
theorem d2_cert12_y_sep {M : MinimalCounterexample} (B : StripBreakData M) (hF : RigidH2Flat5Cfg B)
    {y : Plane} {αy : ℝ} (hαy : memIv (yLo, yHi) αy)
    (hy_f : toFrame (B.pPt 3) (B.eVec 3) y = rR3 + polarVec αy) :
    (∀ d ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
            B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
            B.tPt 1, B.tPt 3, B.tPt 4, B.sPt 5], 1 < dist y d) ∧
    (∀ c ∈ allD2LatCoords, c ≠ (-1, 3) → c ≠ (-2, 4) →
      1 < dist y (latPt (B.pPt 3) (B.eVec 3) c)) := by
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨hp1, hp2, hp3, hp4, hq1, hq2, hq3, hq4, ht1, _, _, ht3⟩ := rigid_h2_core_coords B hF.1
  obtain ⟨hp5, hp6, hq5, ht4, _⟩ := rigid_h2_flat5_coords B hF
  have hends := d2_cert12_ends_sep B hF memIv_x1_mid (toFrame_fromFrame he3)
    hαy hy_f memIv_y1_mid (toFrame_fromFrame he3)
  constructor
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy_f, hp1]; exact cert12a_y_sep hαy _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy_f, hp2]; exact cert12a_y_sep hαy _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy_f, hp3]; exact cert12a_y_sep hαy _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy_f, hp4]; exact cert12a_y_sep hαy _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy_f, hp5]; exact cert12a_y_sep hαy _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy_f, hp6]; exact cert12a_y_sep hαy _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy_f, hq1]; exact cert12a_y_sep hαy _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy_f, hq2]; exact cert12a_y_sep hαy _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy_f, hq3]; exact cert12a_y_sep hαy _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy_f, hq4]; exact cert12a_y_sep hαy _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy_f, hq5]; exact cert12a_y_sep hαy _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy_f, ht1]; exact cert12a_y_sep hαy _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy_f, ht3]; exact cert12a_y_sep hαy _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy_f, ht4]; exact cert12a_y_sep hαy _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
  · intro c hc hne1 hne2
    rw [← toFrame_dist (o := B.pPt 3) he3, hy_f, toFrame_latPt_eq_rLat B c.1 c.2]
    refine cert12a_y_sep hαy _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, ?_, rfl⟩))
    rw [List.mem_filter]; exact ⟨hc, by simp [hne1, hne2]⟩

/-- **Cert 12 Complete Lift (5/5 — moving `y_1(αy1)` in `Z_notouch`, `αy1 ∈ (π/3, π/3 + τ_3/2]`):**
Strict `dist > 1` against ALL strip vertices `p_{-1}..p_8, q_0..q_7, r_1, t_1, t_4, s_5, s_2`
and ALL `c ∈ allD2LatCoords` with `c ∉ {(-1, 3), (-1, 4), (-2, 4)}` (including `L_{0,3}` and `L_{-2,5}`
via `d2_Znt_y1_sep_L03_Lm25`!)! -/
theorem d2_cert12_y1_sep {M : MinimalCounterexample} (B : StripBreakData M) (hF : RigidH2Flat5Cfg B)
    {y1 : Plane} {αy1 : ℝ}
    (hlo : Real.pi / 3 < αy1) (hhi : αy1 ≤ Real.pi / 3 + B.tau1 3 / 2)
    (hy1_f : toFrame (B.pPt 3) (B.eVec 3) y1 = rR3 + polarVec αy1) :
    (∀ d ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
            B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
            B.rPt 1, B.tPt 1, B.tPt 4, B.sPt 5, B.sPt 2], 1 < dist y1 d) ∧
    (∀ c ∈ allD2LatCoords, c ≠ (-1, 3) → c ≠ (-1, 4) → c ≠ (-2, 4) →
      1 < dist y1 (latPt (B.pPt 3) (B.eVec 3) c)) := by
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, _, _, _, _, hτ3_hi⟩ := rigid_h2_pin_tau3 B hF.1
  obtain ⟨hp1, hp2, hp3, hp4, hq1, hq2, hq3, hq4, ht1, hs2, _, _⟩ := rigid_h2_core_coords B hF.1
  obtain ⟨hp5, hp6, hq5, ht4, _⟩ := rigid_h2_flat5_coords B hF
  have hτ3_lt : B.tau1 3 < Real.pi / 3 := by
    have h1 := phiCum_succ B.A 2; have h2 := phiCum_nonneg B.A 2; have h3 := phiCum_lt B.A (by omega : 3 ≤ 7)
    change tau1 B.A 3 < Real.pi / 3; linarith
  have hαy1 : memIv (y1Lo, y1Hi) αy1 := memIv_y1_range hτ3_hi (le_of_lt hlo) hhi
  have hends := d2_cert12_ends_sep B hF memIv_x1_mid (toFrame_fromFrame he3)
    memIv_y_mid (toFrame_fromFrame he3) hαy1 hy1_f
  have han := d2_Znt_y1_sep_L03_Lm25 B hy1_f hlo (by linarith)
  constructor
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, hp1]; exact cert12a_y1_sep hαy1 _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, hp2]; exact cert12a_y1_sep hαy1 _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, hp3]; exact cert12a_y1_sep hαy1 _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, hp4]; exact cert12a_y1_sep hαy1 _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, hp5]; exact cert12a_y1_sep hαy1 _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, hp6]; exact cert12a_y1_sep hαy1 _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, hq1]; exact cert12a_y1_sep hαy1 _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, hq2]; exact cert12a_y1_sep hαy1 _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, hq3]; exact cert12a_y1_sep hαy1 _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, hq4]; exact cert12a_y1_sep hαy1 _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, hq5]; exact cert12a_y1_sep hαy1 _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · exact hends.2 _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, ht1]; exact cert12a_y1_sep hαy1 _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, ht4]; exact cert12a_y1_sep hαy1 _ (by simp)
    · exact hends.1 _ (by simp) _ (by simp)
    · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, hs2]; exact cert12a_y1_sep hαy1 _ (by simp)
  · intro c hc hne1 hne2 hne3
    by_cases hc03 : c = (0, 3)
    · subst hc03; exact han.1
    · by_cases hcm25 : c = (-2, 5)
      · subst hcm25; exact han.2
      · rw [← toFrame_dist (o := B.pPt 3) he3, hy1_f, toFrame_latPt_eq_rLat B c.1 c.2]
        refine cert12a_y1_sep hαy1 _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, ?_, rfl⟩))
        rw [List.mem_filter]; exact ⟨hc, by simp [hne1, hne2, hne3, hcm25, hc03]⟩

end Erdos1066.Lower5_19.ClassII

