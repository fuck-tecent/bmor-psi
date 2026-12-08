import Conjectures.Erdos.P1066.Lower519ClassI
import Conjectures.Erdos.P1066.Lower519Intervals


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

/-! ## Section 1: 8-Digit Pure-Kernel Bound on `τ_3 = arccos(5/6)` & `memIv` Enclosures -/

/-- Scale `S20 = 10^20` for 8-digit pure-kernel cosine bracketing via 13 double-angle steps. -/
abbrev S20 : Int := 100000000000000000000

lemma S20_pos : (0 : ℝ) < (S20 : ℝ) := by norm_num [S20]

/-- Denominator `2 * 8192^2 * (10^8)^2` for `(n / (8192 * 10^8))^2 / 2`. -/
abbrev D13 : Int := 2 * 8192 * 8192 * 100000000 * 100000000

/-- One outward-rounded double-angle step `c ↦ 2 c^2 - 1` on `[0, 1]` scaled by `S20`. -/
def dblCos20 (iv : Int × Int) : Int × Int :=
  (divFloor (2 * iv.1 * iv.1) S20 - S20, divCeil (2 * iv.2 * iv.2) S20 - S20)

/-- Iterate `dblCos20` `k` times. -/
def dblCos20Iter : Nat → Int × Int → Int × Int
  | 0, iv => iv
  | k + 1, iv => dblCos20 (dblCos20Iter k iv)

/-- Check that `lo ≥ 0` holds at every intermediate step `0..k`. -/
def dblCos20Nonneg : Nat → Int × Int → Bool
  | 0, iv => decide (0 ≤ iv.1 ∧ iv.1 ≤ iv.2)
  | k + 1, iv =>
    let prev := dblCos20Iter k iv
    dblCos20Nonneg k iv && decide (0 ≤ prev.1 ∧ prev.1 ≤ prev.2)

/-- Initial step-0 cosine bracket for `t = n / (8192 * 10^8)` (valid for `0 ≤ n ≤ 60000000`). -/
def cosInit20 (n : Int) : Int × Int :=
  (S20 - divCeil (n * n * S20) D13 - 150, S20 - divFloor (n * n * S20) D13 + 150)

/-- Pure-kernel check that `cos(58568554 / 10^8) > 5/6 > cos(58568555 / 10^8)`. -/
def checkTau3_8d : Bool :=
  let ivLo := cosInit20 58568554
  let ivHi := cosInit20 58568555
  let rLo := dblCos20Iter 13 ivLo
  let rHi := dblCos20Iter 13 ivHi
  dblCos20Nonneg 13 ivLo && dblCos20Nonneg 13 ivHi &&
  decide (5 * S20 < 6 * rLo.1) && decide (6 * rHi.2 < 5 * S20)

theorem tau3_8d_kernel_ok : checkTau3_8d = true := by decide

lemma dblCos20_sound {lo hi : Int} {θ : ℝ}
    (h0 : 0 ≤ lo) (hle : (lo : ℝ) / (S20 : ℝ) ≤ Real.cos θ)
    (hhi : Real.cos θ ≤ (hi : ℝ) / (S20 : ℝ)) :
    ((dblCos20 (lo, hi)).1 : ℝ) / (S20 : ℝ) ≤ Real.cos (2 * θ) ∧
    Real.cos (2 * θ) ≤ ((dblCos20 (lo, hi)).2 : ℝ) / (S20 : ℝ) := by
  have hS := S20_pos
  have hSi : (0 : Int) < S20 := by decide
  have hlo_nn : (0 : ℝ) ≤ (lo : ℝ) / (S20 : ℝ) := div_nonneg (by exact_mod_cast h0) (le_of_lt hS)
  have hc_nn : (0 : ℝ) ≤ Real.cos θ := le_trans hlo_nn hle
  rw [Real.cos_two_mul]
  constructor
  · dsimp only [dblCos20]
    have hfl := divFloor_le (2 * lo * lo) S20 hSi
    have h1 : ((divFloor (2 * lo * lo) S20 - S20 : Int) : ℝ) / (S20 : ℝ) =
        (divFloor (2 * lo * lo) S20 : ℝ) / (S20 : ℝ) - 1 := by
      push_cast; field_simp [ne_of_gt hS]
    rw [h1]
    have h2 : (divFloor (2 * lo * lo) S20 : ℝ) / (S20 : ℝ) ≤
        2 * ((lo : ℝ) / (S20 : ℝ)) ^ 2 := by
      have hd := div_le_div_of_nonneg_right hfl (le_of_lt hS)
      have heq : ((2 * lo * lo : Int) : ℝ) / (S20 : ℝ) / (S20 : ℝ) =
          2 * ((lo : ℝ) / (S20 : ℝ)) ^ 2 := by push_cast; ring
      linarith
    have hsq : ((lo : ℝ) / (S20 : ℝ)) ^ 2 ≤ Real.cos θ ^ 2 := by nlinarith
    linarith
  · dsimp only [dblCos20]
    have hcl := le_divCeil (2 * hi * hi) S20 hSi
    have h1 : ((divCeil (2 * hi * hi) S20 - S20 : Int) : ℝ) / (S20 : ℝ) =
        (divCeil (2 * hi * hi) S20 : ℝ) / (S20 : ℝ) - 1 := by
      push_cast; field_simp [ne_of_gt hS]
    rw [h1]
    have h2 : 2 * ((hi : ℝ) / (S20 : ℝ)) ^ 2 ≤
        (divCeil (2 * hi * hi) S20 : ℝ) / (S20 : ℝ) := by
      have hd := div_le_div_of_nonneg_right hcl (le_of_lt hS)
      have heq : ((2 * hi * hi : Int) : ℝ) / (S20 : ℝ) / (S20 : ℝ) =
          2 * ((hi : ℝ) / (S20 : ℝ)) ^ 2 := by push_cast; ring
      linarith
    have hsq : Real.cos θ ^ 2 ≤ ((hi : ℝ) / (S20 : ℝ)) ^ 2 := by nlinarith
    linarith

lemma dblCos20Iter_sound : ∀ (k : Nat) (iv : Int × Int) (θ : ℝ),
    dblCos20Nonneg k iv = true →
    (iv.1 : ℝ) / (S20 : ℝ) ≤ Real.cos θ →
    Real.cos θ ≤ (iv.2 : ℝ) / (S20 : ℝ) →
    ((dblCos20Iter k iv).1 : ℝ) / (S20 : ℝ) ≤ Real.cos ((2 : ℝ) ^ k * θ) ∧
    Real.cos ((2 : ℝ) ^ k * θ) ≤ ((dblCos20Iter k iv).2 : ℝ) / (S20 : ℝ)
  | 0, iv, θ, _, hlo, hhi => by simpa [dblCos20Iter] using ⟨hlo, hhi⟩
  | k + 1, iv, θ, hnn, hlo, hhi => by
    simp only [dblCos20Nonneg, Bool.and_eq_true, decide_eq_true_eq] at hnn
    have ih := dblCos20Iter_sound k iv θ hnn.1 hlo hhi
    have hstep := dblCos20_sound hnn.2.1 ih.1 ih.2
    have hpow : (2 : ℝ) ^ (k + 1) * θ = 2 * ((2 : ℝ) ^ k * θ) := by ring
    simpa only [dblCos20Iter, hpow] using hstep

lemma cosInit20_sound {n : Int} (hn0 : 0 ≤ n) (hn6 : n ≤ 60000000) :
    let t : ℝ := (n : ℝ) / (8192 * 100000000 : ℝ)
    ((cosInit20 n).1 : ℝ) / (S20 : ℝ) ≤ Real.cos t ∧
    Real.cos t ≤ ((cosInit20 n).2 : ℝ) / (S20 : ℝ) := by
  have hS := S20_pos
  have hD : (0 : Int) < D13 := by decide
  have hn0R : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
  have hn6R : (n : ℝ) ≤ 60000000 := by exact_mod_cast hn6
  set t : ℝ := (n : ℝ) / (8192 * 100000000 : ℝ)
  have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
  have ht_le : t ≤ (3 : ℝ) / (5 * 8192) := by
    dsimp only [t]; linarith
  have hcb := Real.cos_bound (x := t) (by rw [abs_of_nonneg ht_nn]; linarith)
  rw [abs_of_nonneg ht_nn, abs_le] at hcb
  have herr : t ^ 4 * (5 / 96) ≤ (150 : ℝ) / (S20 : ℝ) := by
    have ht4 : t ^ 4 ≤ ((3 : ℝ) / (5 * 8192)) ^ 4 := by
      have h2 : t ^ 2 ≤ ((3 : ℝ) / (5 * 8192)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg t]
    have hc : ((3 : ℝ) / (5 * 8192)) ^ 4 * (5 / 96) ≤ (150 : ℝ) / (S20 : ℝ) := by
      norm_num [S20]
    linarith
  have htsq : t ^ 2 / 2 = ((n * n * S20 : Int) : ℝ) / (D13 : ℝ) / (S20 : ℝ) := by
    dsimp only [t, D13, S20]; push_cast; ring
  constructor
  · dsimp only [cosInit20]
    have hcl := le_divCeil (n * n * S20) D13 hD
    have hd := div_le_div_of_nonneg_right hcl (le_of_lt hS)
    have heq : ((S20 - divCeil (n * n * S20) D13 - 150 : Int) : ℝ) / (S20 : ℝ) =
        1 - (divCeil (n * n * S20) D13 : ℝ) / (S20 : ℝ) - (150 : ℝ) / (S20 : ℝ) := by
      push_cast; field_simp [ne_of_gt hS]
    rw [heq]; linarith
  · dsimp only [cosInit20]
    have hfl := divFloor_le (n * n * S20) D13 hD
    have hd := div_le_div_of_nonneg_right hfl (le_of_lt hS)
    have heq : ((S20 - divFloor (n * n * S20) D13 + 150 : Int) : ℝ) / (S20 : ℝ) =
        1 - (divFloor (n * n * S20) D13 : ℝ) / (S20 : ℝ) + (150 : ℝ) / (S20 : ℝ) := by
      push_cast; field_simp [ne_of_gt hS]
    rw [heq]; linarith

/-- **8-Digit Pure-Kernel Bound on `τ_3 = arccos(5/6)`:**
For any `τ ∈ [0, π]` with `Real.cos τ = 5 / 6`, `58568554 / 10^8 < τ < 58568555 / 10^8`! -/
theorem tau3_bounds_8d {τ : ℝ} (h0 : 0 ≤ τ) (hpi : τ ≤ Real.pi) (hcos : Real.cos τ = 5 / 6) :
    (58568554 : ℝ) / 100000000 < τ ∧ τ < (58568555 : ℝ) / 100000000 := by
  have hS := S20_pos
  have hchk := tau3_8d_kernel_ok
  dsimp only [checkTau3_8d] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hnn1, hnn2⟩, hgt5⟩, hlt5⟩
  have hinit1 := cosInit20_sound (n := 58568554) (by decide) (by decide)
  have hinit2 := cosInit20_sound (n := 58568555) (by decide) (by decide)
  have h1 := dblCos20Iter_sound 13 (cosInit20 58568554)
    ((58568554 : ℝ) / (8192 * 100000000 : ℝ)) hnn1 hinit1.1 hinit1.2
  have h2 := dblCos20Iter_sound 13 (cosInit20 58568555)
    ((58568555 : ℝ) / (8192 * 100000000 : ℝ)) hnn2 hinit2.1 hinit2.2
  have heq1 : (2 : ℝ) ^ 13 * ((58568554 : ℝ) / (8192 * 100000000 : ℝ)) =
      (58568554 : ℝ) / 100000000 := by norm_num
  have heq2 : (2 : ℝ) ^ 13 * ((58568555 : ℝ) / (8192 * 100000000 : ℝ)) =
      (58568555 : ℝ) / 100000000 := by norm_num
  rw [heq1] at h1; rw [heq2] at h2
  have hgt5R : (5 : ℝ) * (S20 : ℝ) < 6 * ((dblCos20Iter 13 (cosInit20 58568554)).1 : ℝ) := by
    exact_mod_cast hgt5
  have hlt5R : 6 * ((dblCos20Iter 13 (cosInit20 58568555)).2 : ℝ) < (5 : ℝ) * (S20 : ℝ) := by
    exact_mod_cast hlt5
  have hcos_gt : Real.cos τ < Real.cos ((58568554 : ℝ) / 100000000) := by
    have hdiv : (5 : ℝ) / 6 < ((dblCos20Iter 13 (cosInit20 58568554)).1 : ℝ) / (S20 : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hS]; linarith
    linarith [h1.1]
  have hcos_lt : Real.cos ((58568555 : ℝ) / 100000000) < Real.cos τ := by
    have hdiv : ((dblCos20Iter 13 (cosInit20 58568555)).2 : ℝ) / (S20 : ℝ) < (5 : ℝ) / 6 := by
      rw [div_lt_div_iff₀ hS (by norm_num)]; linarith
    linarith [h2.2]
  have hpi_gt := Real.pi_gt_d20
  constructor
  · by_contra hle; push Not at hle
    have hanti := Real.strictAntiOn_cos.antitoneOn ⟨h0, hpi⟩ ⟨by norm_num, by linarith⟩ hle
    linarith
  · by_contra hge; push Not at hge
    have hanti := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith⟩ ⟨h0, hpi⟩ hge
    linarith

/-! ### `memIv` Parameter Enclosures from `tau3_bounds_8d` + `Real.pi_gt_d20` / `Real.pi_lt_d20` -/

lemma memIv_remHi_of_le {τ3 x : ℝ} (hτ3 : (58568554 : ℝ) / 100000000 < τ3)
    (hx0 : 0 ≤ x) (hxs : x + τ3 ≤ Real.pi / 3) : memIv (0, remHi) x := by
  have hpi := Real.pi_lt_d20
  constructor
  · dsimp only [ivS]; norm_num; exact hx0
  · dsimp only [remHi, pi3Hi, iTau3, ivS]; norm_num at *; linarith

lemma memIv_iTau3_pi3Hi {τ3 x : ℝ} (hτ3 : (58568554 : ℝ) / 100000000 < τ3)
    (hlo : τ3 ≤ x) (hhi : x ≤ Real.pi / 3) : memIv (iTau3.1, pi3Hi) x := by
  have hpi := Real.pi_lt_d20
  constructor
  · dsimp only [iTau3, ivS]; norm_num at *; linarith
  · dsimp only [pi3Hi, ivS]; norm_num at *; linarith

lemma memIv_pm1_cert12b {τ3 x : ℝ} (hτ3 : (58568554 : ℝ) / 100000000 < τ3)
    (hlo : τ3 + 2 * Real.pi / 3 ≤ x) (hhi : x ≤ 2 * Real.pi) :
    memIv (iTau3.1 + 2 * pi3Lo, twoPiHi) x := by
  have hpi1 := Real.pi_gt_d20; have hpi2 := Real.pi_lt_d20
  constructor
  · dsimp only [iTau3, pi3Lo, ivS]; norm_num at *; linarith
  · dsimp only [twoPiHi, ivS]; norm_num at *; linarith

lemma memIv_r1_cert7 {τ3 x : ℝ} (hτ3 : (58568554 : ℝ) / 100000000 < τ3)
    (hlo : τ3 + 2 * Real.pi / 3 ≤ x) (hhi : x ≤ Real.pi) :
    memIv (r1Lo, r1Hi) x := by
  have hpi1 := Real.pi_gt_d20; have hpi2 := Real.pi_lt_d20
  constructor
  · dsimp only [r1Lo, ivS]; norm_num at *; linarith
  · dsimp only [r1Hi, ivS]; norm_num at *; linarith

lemma memIv_r1_cert12b {τ3 x : ℝ} (hτ3 : (58568554 : ℝ) / 100000000 < τ3)
    (hlo : τ3 + 2 * Real.pi / 3 ≤ x) (hhi : x ≤ Real.pi) :
    memIv (iTau3.1 + 2 * pi3Lo, ivPi.2) x := by
  have hpi1 := Real.pi_gt_d20; have hpi2 := Real.pi_lt_d20
  constructor
  · dsimp only [iTau3, pi3Lo, ivS]; norm_num at *; linarith
  · dsimp only [ivPi, ivS]; norm_num at *; linarith

lemma memIv_y_range {τ3 α : ℝ} (hτ3_hi : τ3 < (58568555 : ℝ) / 100000000)
    (hlo : 2 * Real.pi / 3 ≤ α) (hhi : α ≤ 2 * Real.pi / 3 + τ3 / 2) :
    memIv (yLo, yHi) α := by
  have hpi1 := Real.pi_gt_d20; have hpi2 := Real.pi_lt_d20
  constructor
  · dsimp only [yLo, ivS]; norm_num at *; linarith
  · dsimp only [yHi, ivS]; norm_num at *; linarith

lemma memIv_x1_range {τ3 α : ℝ}
    (hτ3_lo : (58568554 : ℝ) / 100000000 < τ3) (hτ3_hi : τ3 < (58568555 : ℝ) / 100000000)
    (hlo : 2 * Real.pi / 3 + τ3 / 2 ≤ α) (hhi : α ≤ 2 * Real.pi / 3 + τ3) :
    memIv (x1Lo, x1Hi) α := by
  have hpi1 := Real.pi_gt_d20; have hpi2 := Real.pi_lt_d20
  constructor
  · dsimp only [x1Lo, ivS]; norm_num at *; linarith
  · dsimp only [x1Hi, ivS]; norm_num at *; linarith

lemma memIv_y1_range {τ3 α : ℝ} (hτ3_hi : τ3 < (58568555 : ℝ) / 100000000)
    (hlo : Real.pi / 3 ≤ α) (hhi : α ≤ Real.pi / 3 + τ3 / 2) :
    memIv (y1Lo, y1Hi) α := by
  have hpi1 := Real.pi_gt_d20; have hpi2 := Real.pi_lt_d20
  constructor
  · dsimp only [y1Lo, ivS]; norm_num at *; linarith
  · dsimp only [y1Hi, ivS]; norm_num at *; linarith

/-! ## Section 2: Rigid `h = 2` Pinning & Exact Frame Coordinate Identities -/

/-- Rigid `h = 2` configuration (`h = 2, τ_2 = τ_4 = 0, s_2 r_3 ∈ E, s_2 t_1 ∈ E, r_3 t_3 ∈ E`). -/
def RigidH2Cfg {M : MinimalCounterexample} (B : StripBreakData M) : Prop :=
  B.hOpt = some 2 ∧ B.tau1 2 = 0 ∧ B.tau1 4 = 0 ∧
  dist (B.sPt 2) (B.rPt 3) = 1 ∧ dist (B.sPt 2) (B.tPt 1) = 1 ∧ dist (B.rPt 3) (B.tPt 3) = 1

/-- Rigid `h = 2` with `τ_5 = 0` (`z_2 = z_4 = z_5 = 1`, zero-parameter Lemma D2 core frame). -/
def RigidH2Flat5Cfg {M : MinimalCounterexample} (B : StripBreakData M) : Prop :=
  RigidH2Cfg B ∧ B.tau1 5 = 0

/-- Helper: `rMulC rOmega v = rot60 v` for any `v : Plane`. -/
lemma rMulC_rOmega_eq_rot60 (v : Plane) : rMulC rOmega v = rot60 v := by
  ext c; fin_cases c
  · simp only [rMulC, rOmega, rot60, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · simp only [rMulC, rOmega, rot60, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero]; ring

/-- Helper: `rMulC rOmega (polarVec θ) = polarVec (θ + π/3)`. -/
lemma rMulC_rOmega_polarVec (θ : ℝ) : rMulC rOmega (polarVec θ) = polarVec (θ + Real.pi / 3) := by
  ext c; fin_cases c
  · simp only [rMulC, rOmega, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  · simp only [rMulC, rOmega, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

/-- Helper: `rMulC (polarVec α) (polarVec β) = polarVec (α + β)`. -/
lemma rMulC_polarVec (α β : ℝ) : rMulC (polarVec α) (polarVec β) = polarVec (α + β) := by
  ext c; fin_cases c
  · simp only [rMulC, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [Real.cos_add]
  · simp only [rMulC, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [Real.sin_add]; ring

/-- Helper: `toFrame (p_k) (e_k) (p_{j+1}) = toFrame (p_k) (e_k) (p_j) + polarVec (phiCum k - phiCum j)`. -/
lemma toFrame_pPt_step {M : MinimalCounterexample} (B : StripBreakData M) {k j : Nat}
    (hk : k ≤ 7) (hj : j ≤ 7) :
    toFrame (B.pPt (k : Int)) (B.eVec k) (B.pPt (((j + 1 : Nat) : Int))) =
      toFrame (B.pPt (k : Int)) (B.eVec k) (B.pPt (j : Int)) + polarVec (phiCum B.A k - phiCum B.A j) := by
  have h := toFrame_pPt_sub_eq_sum B.A (k := k) (a := j) (b := j + 1) hk (by omega) (by omega)
  rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at h
  rw [← h]; abel

/-- Helper: `toFrame (p_3) (e_3) (latPt (p_3) (e_3) (r, s)) = rLat r s`. -/
lemma toFrame_latPt_eq_rLat {M : MinimalCounterexample} (B : StripBreakData M) (r s : Int) :
    toFrame (B.pPt 3) (B.eVec 3) (latPt (B.pPt 3) (B.eVec 3) (r, s)) = rLat r s := by
  rw [toFrame_latPt (eVec_unit B.A (by omega : 3 ≤ 7))]
  ext c; fin_cases c
  · simp only [rLat, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
  · simp only [rLat, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; ring

/-- Pin `s_2 = latPt p_1 e_1 (1, 2)` and `r_3 = latPt p_3 e_3 (-1, 2)` under `RigidH2Cfg B`,
and deduce exact algebraic break angle `cos τ_3 = 5 / 6`, `sin τ_3 = √11 / 6`, `polarVec τ_3 = rE2`. -/
theorem rigid_h2_pin_tau3 {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B) :
    B.sPt 2 = latPt (B.pPt 1) (B.eVec 1) (1, 2) ∧
    B.rPt 3 = latPt (B.pPt 3) (B.eVec 3) (-1, 2) ∧
    Real.cos (B.tau1 3) = 5 / 6 ∧
    Real.sin (B.tau1 3) = Real.sqrt 11 / 6 ∧
    polarVec (B.tau1 3) = rE2 ∧
    (58568554 : ℝ) / 100000000 < B.tau1 3 ∧ B.tau1 3 < (58568555 : ℝ) / 100000000 := by
  rcases hR with ⟨hbrk, hτ2, hτ4, hsr, hst, hrt⟩
  have hpi := Real.pi_pos
  have he1 := eVec_unit B.A (by omega : 1 ≤ 7)
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  have hfr12 : IsFlatRun B 1 2 := ⟨by omega, by omega, fun j hj1 hj2 => by
    have hj : j = 2 := by omega
    rw [hj]; exact hτ2⟩
  have hfr34 : IsFlatRun B 3 4 := ⟨by omega, by omega, fun j hj1 hj2 => by
    have hj : j = 4 := by omega
    rw [hj]; exact hτ4⟩
  -- 1. Pin `s_2 = latPt p_1 e_1 (1, 2)` via `common_unit_circle_other` on `(q_2, t_1)`
  have hq1 : B.qPt 1 = latPt (B.pPt 1) (B.eVec 1) (0, 1) := by
    simpa using isFlatRun_qPt_eq_latPt B hfr12 (k := 1) (by omega) (by omega)
  have hq2 : B.qPt 2 = latPt (B.pPt 1) (B.eVec 1) (1, 1) := by
    simpa using isFlatRun_qPt_eq_latPt B hfr12 (k := 2) (by omega) (by omega)
  have ht1 : B.tPt 1 = latPt (B.pPt 1) (B.eVec 1) (0, 2) := by
    simpa using isFlatRun_tPt_eq_latPt B hfr12 (k := 1) (by omega) (by omega)
  have hq2_ne_t1 : B.qPt 2 ≠ B.tPt 1 := by
    rw [hq2, ht1]; intro h; have h1 := dist_latPt_sq (B.pPt 1) he1 (1, 1) (0, 2)
    rw [h, dist_self] at h1; norm_num [eisNorm2] at h1
  have hq2_q1 : dist (B.qPt 2) (B.qPt 1) = 1 := by
    rw [hq2, hq1, dist_latPt_eq_one_iff (B.pPt 1) he1]; decide
  have ht1_q1 : dist (B.tPt 1) (B.qPt 1) = 1 := by
    rw [ht1, hq1, dist_latPt_eq_one_iff (B.pPt 1) he1]; decide
  have hs2_ne_q1 : B.sPt 2 ≠ B.qPt 1 :=
    (sPt_ne_all_pq B (h := 2) (by omega) (by omega)).2 1 (by omega)
  have hs2_eq := common_unit_circle_other hq2_ne_t1 hq2_q1 ht1_q1 (B.sPt_dist (by omega) (by omega))
    (by rw [dist_comm]; exact hst) hs2_ne_q1
  have hs2_lat : B.sPt 2 = latPt (B.pPt 1) (B.eVec 1) (1, 2) := by
    apply toFrame_inj (o := B.pPt 1) he1
    rw [hs2_eq, hq2, ht1, hq1]
    have hlin : toFrame (B.pPt 1) (B.eVec 1)
        (latPt (B.pPt 1) (B.eVec 1) (1, 1) + latPt (B.pPt 1) (B.eVec 1) (0, 2) - latPt (B.pPt 1) (B.eVec 1) (0, 1)) =
        toFrame (B.pPt 1) (B.eVec 1) (latPt (B.pPt 1) (B.eVec 1) (1, 1)) +
        toFrame (B.pPt 1) (B.eVec 1) (latPt (B.pPt 1) (B.eVec 1) (0, 2)) -
        toFrame (B.pPt 1) (B.eVec 1) (latPt (B.pPt 1) (B.eVec 1) (0, 1)) := by
      unfold toFrame; rw [← rotBack_add, ← rotBack_sub]; congr 1; abel
    rw [hlin, toFrame_latPt he1, toFrame_latPt he1, toFrame_latPt he1, toFrame_latPt he1]
    ext c; fin_cases c <;> (simp only [PiLp.add_apply, PiLp.sub_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one, Int.cast_ofNat]; ring)
  -- 2. Pin `r_3 = latPt p_3 e_3 (-1, 2)` via `common_unit_circle_other` on `(q_3, t_3)`
  have hq3 : B.qPt 3 = latPt (B.pPt 3) (B.eVec 3) (0, 1) := by
    simpa using isFlatRun_qPt_eq_latPt B hfr34 (k := 3) (by omega) (by omega)
  have hq4 : B.qPt 4 = latPt (B.pPt 3) (B.eVec 3) (1, 1) := by
    simpa using isFlatRun_qPt_eq_latPt B hfr34 (k := 4) (by omega) (by omega)
  have ht3 : B.tPt 3 = latPt (B.pPt 3) (B.eVec 3) (0, 2) := by
    simpa using isFlatRun_tPt_eq_latPt B hfr34 (k := 3) (by omega) (by omega)
  have hq3_ne_t3 : B.qPt 3 ≠ B.tPt 3 := by
    rw [hq3, ht3]; intro h; have h1 := dist_latPt_sq (B.pPt 3) he3 (0, 1) (0, 2)
    rw [h, dist_self] at h1; norm_num [eisNorm2] at h1
  have hq3_q4 : dist (B.qPt 3) (B.qPt 4) = 1 := by
    rw [hq3, hq4, dist_latPt_eq_one_iff (B.pPt 3) he3]; decide
  have ht3_q4 : dist (B.tPt 3) (B.qPt 4) = 1 := by
    rw [ht3, hq4, dist_latPt_eq_one_iff (B.pPt 3) he3]; decide
  have hr3_ne_q4 : B.rPt 3 ≠ B.qPt 4 := by
    have hout := (Finset.mem_filter.mp (B.rPt_mem_outNbs (i := 3) (by omega) (by omega))).2
    exact hout.2.2.2
  have hr3_eq := common_unit_circle_other hq3_ne_t3 hq3_q4 ht3_q4 (B.rPt_dist (by omega) (by omega))
    (by rw [dist_comm]; exact hrt) hr3_ne_q4
  have hr3_lat : B.rPt 3 = latPt (B.pPt 3) (B.eVec 3) (-1, 2) := by
    apply toFrame_inj (o := B.pPt 3) he3
    rw [hr3_eq, hq3, ht3, hq4]
    have hlin : toFrame (B.pPt 3) (B.eVec 3)
        (latPt (B.pPt 3) (B.eVec 3) (0, 1) + latPt (B.pPt 3) (B.eVec 3) (0, 2) - latPt (B.pPt 3) (B.eVec 3) (1, 1)) =
        toFrame (B.pPt 3) (B.eVec 3) (latPt (B.pPt 3) (B.eVec 3) (0, 1)) +
        toFrame (B.pPt 3) (B.eVec 3) (latPt (B.pPt 3) (B.eVec 3) (0, 2)) -
        toFrame (B.pPt 3) (B.eVec 3) (latPt (B.pPt 3) (B.eVec 3) (1, 1)) := by
      unfold toFrame; rw [← rotBack_add, ← rotBack_sub]; congr 1; abel
    rw [hlin, toFrame_latPt he3, toFrame_latPt he3, toFrame_latPt he3, toFrame_latPt he3]
    ext c; fin_cases c <;> (simp only [PiLp.add_apply, PiLp.sub_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_zero,
      Int.cast_one, Int.cast_ofNat]; ring)
  -- 3. Compute `toFrame (p_3) (e_3) s_2 = (-√3 sin τ_3, √3 cos τ_3)` and `toFrame (p_3) (e_3) r_3 = (0, √3)`
  have hr3_f : toFrame (B.pPt 3) (B.eVec 3) (B.rPt 3) = !₂[0, Real.sqrt 3] := by
    rw [hr3_lat, toFrame_latPt he3]
    ext c; fin_cases c <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat]; ring)
  have he1_eq_e2 : B.eVec 2 = B.eVec 1 := isFlatRun_eVec_eq B hfr12 (by omega) (by omega)
  have hphi31 : phiCum B.A 3 - phiCum B.A 1 = B.tau1 3 := by
    have h1 := phiCum_succ B.A 1; have h2 := phiCum_succ B.A 2
    change phiCum B.A 3 - phiCum B.A 1 = tau1 B.A 3
    have hτ2' : tau1 B.A 2 = 0 := hτ2
    linarith
  have hp3_lat1 : B.pPt 3 = latPt (B.pPt 1) (B.eVec 1) (2, 0) := by
    apply toFrame_inj (o := B.pPt 1) he1
    have hp := isFlatRun_toFrame_pPt B hfr12 (k := 3) (by omega) (by omega)
    rw [toFrame_latPt he1]; simpa using hp
  have hs2_f : toFrame (B.pPt 3) (B.eVec 3) (B.sPt 2) =
      !₂[-(Real.sqrt 3 * Real.sin (B.tau1 3)), Real.sqrt 3 * Real.cos (B.tau1 3)] := by
    have hsub1 : toFrame (B.pPt 1) (B.eVec 1) (B.sPt 2) - toFrame (B.pPt 1) (B.eVec 1) (B.pPt 3) =
        !₂[0, Real.sqrt 3] := by
      rw [hs2_lat, hp3_lat1, toFrame_latPt he1, toFrame_latPt he1]
      ext c; fin_cases c <;> (simp only [PiLp.sub_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one, Int.cast_ofNat]; ring)
    have hrot : toFrame (B.pPt 3) (B.eVec 3) (B.sPt 2) =
        rotFromX (polarVec (phiCum B.A 3 - phiCum B.A 1))
          (rotBack (B.eVec 1) (B.sPt 2 - B.pPt 3)) := by
      unfold toFrame; rw [rotBack_via (e₂ := B.eVec 1) he1, rotBack_eVec_eq B.A (by omega) (by omega)]
    rw [hrot, ← toFrame_sub (B.pPt 1) (B.eVec 1) (B.sPt 2) (B.pPt 3), hsub1, hphi31]
    ext c; fin_cases c
    · simp only [rotFromX, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · simp only [rotFromX, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  -- 4. Solve `dist s_2 r_3 = 1` ⇒ `cos τ_3 = 5 / 6`, `sin τ_3 = √11 / 6`!
  have hcos : Real.cos (B.tau1 3) = 5 / 6 := by
    have hsq : dist (toFrame (B.pPt 3) (B.eVec 3) (B.sPt 2)) (toFrame (B.pPt 3) (B.eVec 3) (B.rPt 3)) ^ 2 = 1 := by
      rw [toFrame_dist (o := B.pPt 3) he3, hsr]; norm_num
    rw [hs2_f, hr3_f, plane_dist_sq] at hsq
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hsq
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsc := Real.sin_sq_add_cos_sq (B.tau1 3)
    have hcalc : (-(Real.sqrt 3 * Real.sin (B.tau1 3))) ^ 2 +
        (Real.sqrt 3 * Real.cos (B.tau1 3) - Real.sqrt 3) ^ 2 =
        6 - 6 * Real.cos (B.tau1 3) := by
      linear_combination (Real.sin (B.tau1 3) ^ 2 + (Real.cos (B.tau1 3) - 1) ^ 2) * h3 + 3 * hsc
    linarith
  have hτ3_pos : 0 < B.tau1 3 := (B.break_turn_sum (i := 2) (by omega) (by omega) hbrk).2
  have hτ3_lt : B.tau1 3 < Real.pi / 3 := by
    have h1 := phiCum_succ B.A 2; have h2 := phiCum_nonneg B.A 2; have h3 := phiCum_lt B.A (by omega : 3 ≤ 7)
    change tau1 B.A 3 < Real.pi / 3; linarith
  have hsin_pos : 0 < Real.sin (B.tau1 3) := Real.sin_pos_of_pos_of_lt_pi hτ3_pos (by linarith)
  have hsin : Real.sin (B.tau1 3) = Real.sqrt 11 / 6 := by
    have hsc := Real.sin_sq_add_cos_sq (B.tau1 3)
    have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
    have hsq : Real.sin (B.tau1 3) ^ 2 = (Real.sqrt 11 / 6) ^ 2 := by
      rw [hcos] at hsc; linear_combination -(1 / 36) * h11 + hsc
    have hs11_pos : 0 < Real.sqrt 11 / 6 := by positivity
    nlinarith
  have he2_eq : polarVec (B.tau1 3) = rE2 := by
    ext c; fin_cases c
    · change Real.cos (B.tau1 3) = 5 / 6; exact hcos
    · change Real.sin (B.tau1 3) = Real.sqrt 11 / 6; exact hsin
  have h8d := tau3_bounds_8d (le_of_lt hτ3_pos) (by linarith) hcos
  exact ⟨hs2_lat, hr3_lat, hcos, hsin, he2_eq, h8d.1, h8d.2⟩

/-- Exact coordinates of all core rigid `h = 2` vertices in frame `(p_3, e_3)`. -/
theorem rigid_h2_core_coords {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B) :
    toFrame (B.pPt 3) (B.eVec 3) (B.pPt 1) = rP1 ∧
    toFrame (B.pPt 3) (B.eVec 3) (B.pPt 2) = rP2 ∧
    toFrame (B.pPt 3) (B.eVec 3) (B.pPt 3) = rP3 ∧
    toFrame (B.pPt 3) (B.eVec 3) (B.pPt 4) = rP4 ∧
    toFrame (B.pPt 3) (B.eVec 3) (B.qPt 1) = rQ1 ∧
    toFrame (B.pPt 3) (B.eVec 3) (B.qPt 2) = rQ2 ∧
    toFrame (B.pPt 3) (B.eVec 3) (B.qPt 3) = rQ3 ∧
    toFrame (B.pPt 3) (B.eVec 3) (B.qPt 4) = rQ4 ∧
    toFrame (B.pPt 3) (B.eVec 3) (B.tPt 1) = rT1 ∧
    toFrame (B.pPt 3) (B.eVec 3) (B.sPt 2) = rS2 ∧
    toFrame (B.pPt 3) (B.eVec 3) (B.rPt 3) = rR3 ∧
    toFrame (B.pPt 3) (B.eVec 3) (B.tPt 3) = rT3 := by
  obtain ⟨hs2_lat, hr3_lat, _, _, he2_pol, _, _⟩ := rigid_h2_pin_tau3 B hR
  rcases hR with ⟨_, hτ2, hτ4, _, _, _⟩
  have he1 := eVec_unit B.A (by omega : 1 ≤ 7)
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  have hfr12 : IsFlatRun B 1 2 := ⟨by omega, by omega, fun j hj1 hj2 => by
    have hj : j = 2 := by omega
    rw [hj]; exact hτ2⟩
  have hfr34 : IsFlatRun B 3 4 := ⟨by omega, by omega, fun j hj1 hj2 => by
    have hj : j = 4 := by omega
    rw [hj]; exact hτ4⟩
  have hphi32 : phiCum B.A 3 - phiCum B.A 2 = B.tau1 3 := by
    have h := phiCum_succ B.A 2; change phiCum B.A 3 - phiCum B.A 2 = tau1 B.A 3; linarith
  have hphi31 : phiCum B.A 3 - phiCum B.A 1 = B.tau1 3 := by
    have h1 := phiCum_succ B.A 1; have h2 := phiCum_succ B.A 2
    have hτ2' : tau1 B.A 2 = 0 := hτ2; change phiCum B.A 3 - phiCum B.A 1 = tau1 B.A 3; linarith
  have hphi34 : phiCum B.A 3 - phiCum B.A 4 = 0 := by
    have h := phiCum_succ B.A 3; have hτ4' : tau1 B.A 4 = 0 := hτ4; linarith
  have hp3 : toFrame (B.pPt 3) (B.eVec 3) (B.pPt 3) = rP3 := toFrame_self _ _
  have hp4 : toFrame (B.pPt 3) (B.eVec 3) (B.pPt 4) = rP4 := by
    simpa [rP4] using isFlatRun_toFrame_pPt B hfr34 (k := 4) (by omega) (by omega)
  have hp2 : toFrame (B.pPt 3) (B.eVec 3) (B.pPt 2) = rP2 := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.pPt 3) =
        toFrame (B.pPt 3) (B.eVec 3) (B.pPt 2) + polarVec (phiCum B.A 3 - phiCum B.A 2) := by
      simpa using toFrame_pPt_step B (k := 3) (j := 2) (by omega) (by omega)
    rw [hp3, hphi32, he2_pol] at h
    dsimp only [rP2]; rw [h]; abel
  have hp1 : toFrame (B.pPt 3) (B.eVec 3) (B.pPt 1) = rP1 := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.pPt 2) =
        toFrame (B.pPt 3) (B.eVec 3) (B.pPt 1) + polarVec (phiCum B.A 3 - phiCum B.A 1) := by
      simpa using toFrame_pPt_step B (k := 3) (j := 1) (by omega) (by omega)
    rw [hp2, hphi31, he2_pol] at h
    dsimp only [rP1]; rw [h]; abel
  have hq3 : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 3) = rQ3 := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 3) =
        toFrame (B.pPt 3) (B.eVec 3) (B.pPt 3) + polarVec (phiCum B.A 3 - phiCum B.A 3 + Real.pi / 3) := by
      simpa using toFrame_qPt_eq B.A (k := 3) (j := 3) (by omega) (by omega)
    rw [hp3, sub_self, zero_add] at h
    rw [h]; ext c; fin_cases c
    · simp [rP3, rQ3, rOmega, polarVec, Real.cos_pi_div_three]
    · simp [rP3, rQ3, rOmega, polarVec, Real.sin_pi_div_three]
  have hq4 : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 4) = rQ4 := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 4) =
        toFrame (B.pPt 3) (B.eVec 3) (B.pPt 4) + polarVec (phiCum B.A 3 - phiCum B.A 4 + Real.pi / 3) := by
      simpa using toFrame_qPt_eq B.A (k := 3) (j := 4) (by omega) (by omega)
    rw [hp4, hphi34, zero_add] at h
    rw [h]; ext c; fin_cases c
    · simp [rQ4, rOmega, polarVec, Real.cos_pi_div_three]
    · simp [rQ4, rOmega, polarVec, Real.sin_pi_div_three]
  have hq2 : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 2) = rQ2 := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 2) =
        toFrame (B.pPt 3) (B.eVec 3) (B.pPt 2) + polarVec (phiCum B.A 3 - phiCum B.A 2 + Real.pi / 3) := by
      simpa using toFrame_qPt_eq B.A (k := 3) (j := 2) (by omega) (by omega)
    rw [hp2, hphi32, ← rMulC_rOmega_polarVec, he2_pol] at h; exact h
  have hq1 : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 1) = rQ1 := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 1) =
        toFrame (B.pPt 3) (B.eVec 3) (B.pPt 1) + polarVec (phiCum B.A 3 - phiCum B.A 1 + Real.pi / 3) := by
      simpa using toFrame_qPt_eq B.A (k := 3) (j := 1) (by omega) (by omega)
    rw [hp1, hphi31, ← rMulC_rOmega_polarVec, he2_pol] at h; exact h
  have ht1 : toFrame (B.pPt 3) (B.eVec 3) (B.tPt 1) = rT1 := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.tPt 1) =
        toFrame (B.pPt 3) (B.eVec 3) (B.qPt 1) + polarVec (phiCum B.A 3 - phiCum B.A 2 + Real.pi / 3) := by
      simpa using toFrame_tPt_eq B.A (k := 3) (j := 1) (by omega) (by omega)
    rw [hq1, hphi32, ← rMulC_rOmega_polarVec, he2_pol] at h; exact h
  have hs2 : toFrame (B.pPt 3) (B.eVec 3) (B.sPt 2) = rS2 := by
    have hq2_lat : B.qPt 2 = latPt (B.pPt 1) (B.eVec 1) (1, 1) := by
      simpa using isFlatRun_qPt_eq_latPt B hfr12 (k := 2) (by omega) (by omega)
    have hsub1 : B.sPt 2 - B.qPt 2 = rot60 (B.eVec 1) := by
      apply toFrame_inj (o := B.pPt 1) he1
      have h1 : toFrame (B.pPt 1) (B.eVec 1) (B.sPt 2) - toFrame (B.pPt 1) (B.eVec 1) (B.qPt 2) =
          rotBack (B.eVec 1) (B.sPt 2 - B.qPt 2) := toFrame_sub _ _ _ _
      rw [hs2_lat, hq2_lat, toFrame_latPt he1, toFrame_latPt he1] at h1
      have hr : rotBack (B.eVec 1) (rot60 (B.eVec 1)) = !₂[1 / 2, Real.sqrt 3 / 2] := by
        rw [rotBack_rot60, rotBack_self he1]
        ext c; fin_cases c <;> simp [rot60]
      have hrb : rotBack (B.eVec 1) (B.sPt 2 - B.qPt 2) = rotBack (B.eVec 1) (rot60 (B.eVec 1)) := by
        rw [hs2_lat, hq2_lat, ← h1, hr]; ext c; fin_cases c <;> (simp only [PiLp.sub_apply, Fin.zero_eta, Fin.mk_one,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_ofNat]; ring)
      have h2 := congrArg (rotFromX (B.eVec 1)) hrb
      rw [rotFromX_rotBack he1, rotFromX_rotBack he1] at h2; rw [h2]
    have hdiff : toFrame (B.pPt 3) (B.eVec 3) (B.sPt 2) - toFrame (B.pPt 3) (B.eVec 3) (B.qPt 2) =
        rMulC rOmega rE2 := by
      rw [toFrame_sub, hsub1, rotBack_rot60, rotBack_eVec_eq B.A (by omega) (by omega),
          hphi31, he2_pol, ← rMulC_rOmega_eq_rot60]
    dsimp only [rS2]; rw [← hq2, ← hdiff]; abel
  have hr3 : toFrame (B.pPt 3) (B.eVec 3) (B.rPt 3) = rR3 := by
    rw [hr3_lat, toFrame_latPt he3]
    ext c; fin_cases c <;> (simp only [rR3, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat]; ring)
  have ht3 : toFrame (B.pPt 3) (B.eVec 3) (B.tPt 3) = rT3 := by
    have ht : B.tPt 3 = latPt (B.pPt 3) (B.eVec 3) (0, 2) := by
      simpa using isFlatRun_tPt_eq_latPt B hfr34 (k := 3) (by omega) (by omega)
    rw [ht, toFrame_latPt he3]
    ext c; fin_cases c <;> (simp only [rT3, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_ofNat]; ring)
  exact ⟨hp1, hp2, hp3, hp4, hq1, hq2, hq3, hq4, ht1, hs2, hr3, ht3⟩

/-- Additional exact coordinates when `τ_5 = 0` (`RigidH2Flat5Cfg B`): `p_5, p_6, q_5, t_4` (and `s_5` when `τ_6 = 0`). -/
theorem rigid_h2_flat5_coords {M : MinimalCounterexample} (B : StripBreakData M) (hF : RigidH2Flat5Cfg B) :
    toFrame (B.pPt 3) (B.eVec 3) (B.pPt 5) = rP5 ∧
    toFrame (B.pPt 3) (B.eVec 3) (B.pPt 6) = rP6 ∧
    toFrame (B.pPt 3) (B.eVec 3) (B.qPt 5) = rQ5 ∧
    toFrame (B.pPt 3) (B.eVec 3) (B.tPt 4) = rT4 ∧
    (B.tau1 6 = 0 → toFrame (B.pPt 3) (B.eVec 3) (B.sPt 5) = rS5) := by
  rcases hF with ⟨hR, hτ5⟩
  have hτ4 := hR.2.2.1
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  have hfr35 : IsFlatRun B 3 5 := ⟨by omega, by omega, fun j hj1 hj2 => by
    have : j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl <;> assumption⟩
  have hp5 : toFrame (B.pPt 3) (B.eVec 3) (B.pPt 5) = rP5 := by
    simpa [rP5] using isFlatRun_toFrame_pPt B hfr35 (k := 5) (by omega) (by omega)
  have hp6 : toFrame (B.pPt 3) (B.eVec 3) (B.pPt 6) = rP6 := by
    simpa [rP6] using isFlatRun_toFrame_pPt B hfr35 (k := 6) (by omega) (by omega)
  have hq5 : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 5) = rQ5 := by
    have h : B.qPt 5 = latPt (B.pPt 3) (B.eVec 3) (2, 1) := by
      simpa using isFlatRun_qPt_eq_latPt B hfr35 (k := 5) (by omega) (by omega)
    rw [h, toFrame_latPt he3]
    ext c; fin_cases c
    · simp only [rQ5, rP5, rOmega, PiLp.add_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Int.cast_one, Int.cast_ofNat]
    · simp only [rQ5, rP5, rOmega, PiLp.add_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero, Int.cast_one, Int.cast_ofNat]; ring
  have ht4 : toFrame (B.pPt 3) (B.eVec 3) (B.tPt 4) = rT4 := by
    have h : B.tPt 4 = latPt (B.pPt 3) (B.eVec 3) (1, 2) := by
      simpa using isFlatRun_tPt_eq_latPt B hfr35 (k := 4) (by omega) (by omega)
    rw [h, toFrame_latPt he3]
    ext c; fin_cases c
    · simp only [rT4, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Int.cast_one, Int.cast_ofNat]; ring
    · simp only [rT4, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Int.cast_one, Int.cast_ofNat]; ring
  refine ⟨hp5, hp6, hq5, ht4, ?_⟩
  intro hτ6
  have hs_bd := B.qOutAngle_s_bounds (i := 5) (by omega) (by omega)
  have hθs : thetaS B 5 = Real.pi / 3 := by
    unfold thetaS; linarith
  have hphi35 : phiCum B.A 3 - phiCum B.A 5 = 0 := by
    have h := isFlatRun_phiCum_eq B hfr35 (j := 5) (by omega) (by omega); linarith
  have hs5 : toFrame (B.pPt 3) (B.eVec 3) (B.sPt 5) =
      toFrame (B.pPt 3) (B.eVec 3) (B.qPt 5) + polarVec (phiCum B.A 3 - phiCum B.A 5 + thetaS B 5) := by
    simpa using toFrame_sPt_eq B (k := 3) (h := 5) (by omega) (by omega) (by omega)
  rw [hq5, hphi35, zero_add, hθs] at hs5
  rw [hs5]
  ext c; fin_cases c
  · simp [rQ5, rP5, rOmega, rS5, polarVec, Real.cos_pi_div_three]; ring
  · simp [rQ5, rP5, rOmega, rS5, polarVec, Real.sin_pi_div_three]

/-- Exact left-end strip coordinates `(p_0, q_0, p_{-1}, r_1)` in frame `(p_3, e_3)` under `RigidH2Cfg B`,
together with exact `memIv` enclosures matching Cert 7 and Cert 12b. -/
theorem rigid_h2_left_end_coords {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B) :
    ∃ αe0 αpm1 αr1 : ℝ,
      memIv (iTau3.1, pi3Hi) αe0 ∧
      memIv (iTau3.1 + 2 * pi3Lo, twoPiHi) αpm1 ∧
      memIv (iTau3.1 + 2 * pi3Lo, ivPi.2) αr1 ∧
      memIv (r1Lo, r1Hi) αr1 ∧
      toFrame (B.pPt 3) (B.eVec 3) (B.pPt 0) = rP1 - polarVec αe0 ∧
      toFrame (B.pPt 3) (B.eVec 3) (B.qPt 0) = (rP1 - polarVec αe0) + rMulC rOmega (polarVec αe0) ∧
      toFrame (B.pPt 3) (B.eVec 3) (B.pPt (-1)) = (rP1 - polarVec αe0) + polarVec αpm1 ∧
      toFrame (B.pPt 3) (B.eVec 3) (B.rPt 1) = rQ1 + polarVec αr1 := by
  have hpi := Real.pi_pos
  have he0 := eVec_unit B.A (by omega : 0 ≤ 7)
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, _, _, _, hτ3_lo, _⟩ := rigid_h2_pin_tau3 B hR
  obtain ⟨hp1, _, _, _, hq1, _, _, _, _, _, _, _⟩ := rigid_h2_core_coords B hR
  have hτ2 := hR.2.1
  have hτ1_nn : 0 ≤ B.tau1 1 := tau1_nonneg B.A 1
  set αe0 : ℝ := B.tau1 1 + B.tau1 3
  have hphi30 : phiCum B.A 3 - phiCum B.A 0 = αe0 := by
    have h0 := phiCum_zero B.A
    have h1 := phiCum_succ B.A 0; have h2 := phiCum_succ B.A 1; have h3 := phiCum_succ B.A 2
    have hτ2' : tau1 B.A 2 = 0 := hτ2
    dsimp only [αe0]; change phiCum B.A 3 - phiCum B.A 0 = tau1 B.A 1 + tau1 B.A 3; linarith
  have hαe0_lt : αe0 < Real.pi / 3 := by
    have h0 := phiCum_zero B.A; have hlt := phiCum_lt B.A (by omega : 3 ≤ 7); linarith
  have hp0 : toFrame (B.pPt 3) (B.eVec 3) (B.pPt 0) = rP1 - polarVec αe0 := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.pPt 1) =
        toFrame (B.pPt 3) (B.eVec 3) (B.pPt 0) + polarVec (phiCum B.A 3 - phiCum B.A 0) := by
      simpa using toFrame_pPt_step B (k := 3) (j := 0) (by omega) (by omega)
    rw [hp1, hphi30] at h; rw [h]; abel
  have hq0 : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 0) = (rP1 - polarVec αe0) + rMulC rOmega (polarVec αe0) := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 0) =
        toFrame (B.pPt 3) (B.eVec 3) (B.pPt 0) + polarVec (phiCum B.A 3 - phiCum B.A 0 + Real.pi / 3) := by
      simpa using toFrame_qPt_eq B.A (k := 3) (j := 0) (by omega) (by omega)
    rw [hp0, hphi30, ← rMulC_rOmega_polarVec] at h; exact h
  -- Express `p_{-1} - p_0` in frame `e_0` (`unitAngle ∈ [2π/3, 5π/3]`), then rotate by `+αe0`!
  set v0 : Plane := rotBack (B.eVec 0) (B.pPt (-1) - B.pPt 0)
  have hpm1_d : dist (B.pPt (-1)) (B.pPt 0) = 1 := pPt_neg1_p0_dist B.A
  have hv0_u : v0 0 ^ 2 + v0 1 ^ 2 = 1 := by
    have hsq := plane_dist_sq (B.pPt (-1)) (B.pPt 0); rw [hpm1_d] at hsq
    exact rotBack_unit he0 (by simp only [PiLp.sub_apply]; linarith)
  set β : ℝ := unitAngle v0
  have hβ_mem := unitAngle_mem_Ico hv0_u
  have hv0_pol : v0 = polarVec β := by
    ext c; fin_cases c
    · exact (cos_unitAngle hv0_u).symm
    · exact (sin_unitAngle hv0_u).symm
  -- `dist p_{-1} p_1 ≥ 1` and `dist p_{-1} q_0 ≥ 1` give `2π/3 ≤ β ≤ 5π/3`!
  have hd_p1 : 1 ≤ dist (polarVec β) (polarVec 0) := by
    have h0_p1 : rotBack (B.eVec 0) (B.pPt 1 - B.pPt 0) = polarVec 0 := by
      have h : toFrame (B.pPt 0) (B.eVec 0) (B.pPt 1) =
          toFrame (B.pPt 0) (B.eVec 0) (B.pPt 0) + polarVec (phiCum B.A 0 - phiCum B.A 0) := by
        simpa using toFrame_pPt_step B (k := 0) (j := 0) (by omega) (by omega)
      rw [toFrame_self, sub_self] at h
      have h0add : (!₂[(0 : ℝ), 0] : Plane) + polarVec 0 = polarVec 0 := by ext c; fin_cases c <;> simp
      rw [h0add] at h; exact h
    rw [← hv0_pol, ← h0_p1]; dsimp only [v0]
    rw [rotBack_dist he0, dist_sub_right]
    have hsep : 1 < dist (B.pPt (-1)) (B.pPt 1) :=
      B.baseSepPQT_sound (u := .p (-1)) (v := .p 1) rfl (by simp [StripBreakData.baseEmb]) (by simp [StripBreakData.baseEmb])
    linarith
  have hd_q0 : 1 ≤ dist (polarVec β) (polarVec (Real.pi / 3)) := by
    have h0_q0 : rotBack (B.eVec 0) (B.qPt 0 - B.pPt 0) = polarVec (Real.pi / 3) := by
      have h : toFrame (B.pPt 0) (B.eVec 0) (B.qPt 0) =
          toFrame (B.pPt 0) (B.eVec 0) (B.pPt 0) + polarVec (phiCum B.A 0 - phiCum B.A 0 + Real.pi / 3) := by
        simpa using toFrame_qPt_eq B.A (k := 0) (j := 0) (by omega) (by omega)
      rw [toFrame_self, sub_self, zero_add] at h
      have h0add : (!₂[(0 : ℝ), 0] : Plane) + polarVec (Real.pi / 3) = polarVec (Real.pi / 3) := by
        ext c; fin_cases c <;> simp
      rw [h0add] at h; exact h
    rw [← hv0_pol, ← h0_q0]; dsimp only [v0]
    rw [rotBack_dist he0, dist_sub_right]
    have hne : B.pPt (-1) ≠ B.qPt 0 := by
      intro heq
      have h : dist (B.pPt 1) (B.qPt 0) = 1 := by simpa using (qPt_dists B.A (by omega : 0 ≤ 7)).2
      rw [← heq, dist_comm] at h
      have hsep : 1 < dist (B.pPt (-1)) (B.pPt 1) :=
        B.baseSepPQT_sound (u := .p (-1)) (v := .p 1) rfl (by simp [StripBreakData.baseEmb]) (by simp [StripBreakData.baseEmb])
      linarith
    exact M.hX (pPt_mem B.A (by omega) (by omega)) (qPt_mem B.A (by omega)) hne
  have hβ_lo : 2 * Real.pi / 3 ≤ β := by
    have h1 := abs_sub_ge_pi_div_three_of_dist_ge_one hd_p1
    rw [sub_zero, abs_of_nonneg hβ_mem.1] at h1
    have h2 := abs_sub_ge_pi_div_three_of_dist_ge_one hd_q0
    rcases le_or_gt β (Real.pi / 3) with hle | hgt
    · rw [abs_of_nonpos (by linarith)] at h2; linarith
    · rw [abs_of_pos (by linarith)] at h2; linarith
  have hβ_hi : β ≤ 5 * Real.pi / 3 := by
    have hd' : 1 ≤ dist (polarVec β) (polarVec (2 * Real.pi)) := by
      rw [show polarVec (2 * Real.pi) = polarVec 0 by simpa using polarVec_add_two_pi 0]; exact hd_p1
    have h1 := abs_sub_ge_pi_div_three_of_dist_ge_one hd'
    rw [abs_of_neg (by linarith [hβ_mem.2])] at h1; linarith
  set αpm1 : ℝ := αe0 + β
  have hpm1 : toFrame (B.pPt 3) (B.eVec 3) (B.pPt (-1)) = (rP1 - polarVec αe0) + polarVec αpm1 := by
    have hrot : toFrame (B.pPt 3) (B.eVec 3) (B.pPt (-1)) - toFrame (B.pPt 3) (B.eVec 3) (B.pPt 0) =
        polarVec αpm1 := by
      rw [toFrame_sub, rotBack_via (e₂ := B.eVec 0) he0, rotBack_eVec_eq B.A (by omega) (by omega),
          hphi30]
      change rotFromX (polarVec αe0) v0 = polarVec αpm1
      rw [hv0_pol, rotFromX_polarVec]
    rw [← hp0, ← hrot]; abel
  -- Express `r_1 - q_1` in frame `(p_3, e_3)`:
  have hphi31 : phiCum B.A 3 - phiCum B.A 1 = B.tau1 3 := by
    have h1 := phiCum_succ B.A 1; have h2 := phiCum_succ B.A 2
    have hτ2' : tau1 B.A 2 = 0 := hτ2; change phiCum B.A 3 - phiCum B.A 1 = tau1 B.A 3; linarith
  set αr1 : ℝ := B.tau1 3 - Real.pi / 3 + qOutAngle B.A 1 (B.rPt 1)
  have hr1_bd := B.qOutAngle_r_bounds (i := 1) (by omega) (by omega)
  have hr1 : toFrame (B.pPt 3) (B.eVec 3) (B.rPt 1) = rQ1 + polarVec αr1 := by
    have hq_p2 : dist (B.qPt 1) (B.pPt 2) = 1 := by
      rw [dist_comm]; exact (qPt_dists B.A (by omega : 1 ≤ 7)).2
    have hqr := B.rPt_dist (i := 1) (by omega) (by omega)
    have hu_p2 := dirVec_unit (dist_ne_zero.mp (by rw [hq_p2]; norm_num))
    have hu_r := dirVec_unit (dist_ne_zero.mp (by rw [hqr]; norm_num))
    have hsub_p2 : toFrame (B.pPt 3) (B.eVec 3) (B.pPt 2) - toFrame (B.pPt 3) (B.eVec 3) (B.qPt 1) =
        polarVec (phiCum B.A 3 - phiCum B.A 1 - Real.pi / 3) := by
      simpa using toFrame_pPt_succ_sub_qPt B.A (k := 3) (j := 1) (by omega) (by omega)
    have hu_diff : (toFrame (B.pPt 3) (B.eVec 3) (B.rPt 1) -
        toFrame (B.pPt 3) (B.eVec 3) (B.qPt 1)) 0 ^ 2 +
        (toFrame (B.pPt 3) (B.eVec 3) (B.rPt 1) -
        toFrame (B.pPt 3) (B.eVec 3) (B.qPt 1)) 1 ^ 2 = 1 := by
      rw [toFrame_sub, ← dirVec_of_dist_one hqr]; exact rotBack_unit he3 hu_r
    have hccw : ccwAngle (polarVec (phiCum B.A 3 - phiCum B.A 1 - Real.pi / 3))
        (toFrame (B.pPt 3) (B.eVec 3) (B.rPt 1) - toFrame (B.pPt 3) (B.eVec 3) (B.qPt 1)) =
        qOutAngle B.A 1 (B.rPt 1) := by
      rw [← hsub_p2, toFrame_sub, toFrame_sub, ← dirVec_of_dist_one hq_p2, ← dirVec_of_dist_one hqr,
          ccwAngle_rotBack he3 hu_p2 hu_r]; rfl
    have hdiff := unit_eq_polarVec_add_ccwAngle (α := phiCum B.A 3 - phiCum B.A 1 - Real.pi / 3) hu_diff
    rw [hccw, hphi31] at hdiff
    rw [← hq1, ← hdiff]; abel
  refine ⟨αe0, αpm1, αr1,
    memIv_iTau3_pi3Hi hτ3_lo (by dsimp only [αe0]; linarith) (le_of_lt hαe0_lt),
    memIv_pm1_cert12b hτ3_lo (by dsimp only [αpm1, αe0]; linarith) (by dsimp only [αpm1]; linarith),
    memIv_r1_cert12b hτ3_lo (by dsimp only [αr1]; linarith [hr1_bd.1]) (by dsimp only [αr1]; linarith [hr1_bd.2, hαe0_lt]),
    memIv_r1_cert7 hτ3_lo (by dsimp only [αr1]; linarith [hr1_bd.1]) (by dsimp only [αr1]; linarith [hr1_bd.2, hαe0_lt]),
    hp0, hq0, hpm1, hr1⟩

/-- Exact right-end strip coordinates `(p_7, q_6, p_8, q_7, s_5)` in frame `(p_3, e_3)` under
`RigidH2Flat5Cfg B`, together with exact `memIv` enclosures matching Cert 12c. -/
theorem rigid_h2_right_end_coords {M : MinimalCounterexample} (B : StripBreakData M) (hF : RigidH2Flat5Cfg B) :
    ∃ τ6 φ αs5 : ℝ,
      memIv (0, remHi) τ6 ∧ memIv (0, remHi) φ ∧ memIv (iTau3.1, pi3Hi) αs5 ∧
      toFrame (B.pPt 3) (B.eVec 3) (B.pPt 7) = rP6 + polarVec (-τ6) ∧
      toFrame (B.pPt 3) (B.eVec 3) (B.qPt 6) = rP6 + rMulC rOmega (polarVec (-τ6)) ∧
      toFrame (B.pPt 3) (B.eVec 3) (B.pPt 8) = (rP6 + polarVec (-τ6)) + polarVec (-φ) ∧
      toFrame (B.pPt 3) (B.eVec 3) (B.qPt 7) = (rP6 + polarVec (-τ6)) + rMulC rOmega (polarVec (-φ)) ∧
      toFrame (B.pPt 3) (B.eVec 3) (B.sPt 5) = rQ5 + polarVec αs5 := by
  obtain ⟨_, _, _, _, _, hτ3_lo, _⟩ := rigid_h2_pin_tau3 B hF.1
  obtain ⟨_, hp6, hq5, _, _⟩ := rigid_h2_flat5_coords B hF
  have hτ4 := hF.1.2.2.1; have hτ5 := hF.2
  have hτ6_nn : 0 ≤ B.tau1 6 := tau1_nonneg B.A 6
  have hτ7_nn : 0 ≤ B.tau1 7 := tau1_nonneg B.A 7
  set τ6 := B.tau1 6
  set φ := B.tau1 6 + B.tau1 7
  set αs5 := thetaS B 5
  have hphi35 : phiCum B.A 3 - phiCum B.A 5 = 0 := by
    have h4 := phiCum_succ B.A 3; have h5 := phiCum_succ B.A 4
    have hτ4' : tau1 B.A 4 = 0 := hτ4; have hτ5' : tau1 B.A 5 = 0 := hτ5; linarith
  have hphi36 : phiCum B.A 3 - phiCum B.A 6 = -τ6 := by
    have h6 := phiCum_succ B.A 5; dsimp only [τ6]; change phiCum B.A 3 - phiCum B.A 6 = -tau1 B.A 6; linarith
  have hphi37 : phiCum B.A 3 - phiCum B.A 7 = -φ := by
    have h7 := phiCum_succ B.A 6; dsimp only [φ, τ6]
    change phiCum B.A 3 - phiCum B.A 7 = -(tau1 B.A 6 + tau1 B.A 7); linarith
  have hsum_lt : φ + B.tau1 3 < Real.pi / 3 := by
    have h2 := phiCum_nonneg B.A 2; have h3 := phiCum_succ B.A 2
    have h7 := phiCum_lt B.A (by omega : 7 ≤ 7)
    dsimp only [φ]; change tau1 B.A 6 + tau1 B.A 7 + tau1 B.A 3 < Real.pi / 3; linarith
  have hp7 : toFrame (B.pPt 3) (B.eVec 3) (B.pPt 7) = rP6 + polarVec (-τ6) := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.pPt 7) =
        toFrame (B.pPt 3) (B.eVec 3) (B.pPt 6) + polarVec (phiCum B.A 3 - phiCum B.A 6) := by
      simpa using toFrame_pPt_step B (k := 3) (j := 6) (by omega) (by omega)
    rw [hp6, hphi36] at h; exact h
  have hq6 : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 6) = rP6 + rMulC rOmega (polarVec (-τ6)) := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 6) =
        toFrame (B.pPt 3) (B.eVec 3) (B.pPt 6) + polarVec (phiCum B.A 3 - phiCum B.A 6 + Real.pi / 3) := by
      simpa using toFrame_qPt_eq B.A (k := 3) (j := 6) (by omega) (by omega)
    rw [hp6, hphi36, ← rMulC_rOmega_polarVec] at h; exact h
  have hp8 : toFrame (B.pPt 3) (B.eVec 3) (B.pPt 8) = (rP6 + polarVec (-τ6)) + polarVec (-φ) := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.pPt 8) =
        toFrame (B.pPt 3) (B.eVec 3) (B.pPt 7) + polarVec (phiCum B.A 3 - phiCum B.A 7) := by
      simpa using toFrame_pPt_step B (k := 3) (j := 7) (by omega) (by omega)
    rw [hp7, hphi37] at h; exact h
  have hq7 : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 7) = (rP6 + polarVec (-τ6)) + rMulC rOmega (polarVec (-φ)) := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 7) =
        toFrame (B.pPt 3) (B.eVec 3) (B.pPt 7) + polarVec (phiCum B.A 3 - phiCum B.A 7 + Real.pi / 3) := by
      simpa using toFrame_qPt_eq B.A (k := 3) (j := 7) (by omega) (by omega)
    rw [hp7, hphi37, ← rMulC_rOmega_polarVec] at h; exact h
  have hs5 : toFrame (B.pPt 3) (B.eVec 3) (B.sPt 5) = rQ5 + polarVec αs5 := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.sPt 5) =
        toFrame (B.pPt 3) (B.eVec 3) (B.qPt 5) + polarVec (phiCum B.A 3 - phiCum B.A 5 + thetaS B 5) := by
      simpa using toFrame_sPt_eq B (k := 3) (h := 5) (by omega) (by omega) (by omega)
    rw [hq5, hphi35, zero_add] at h; exact h
  have hs_bd := B.qOutAngle_s_bounds (i := 5) (by omega) (by omega)
  have hαs5_lo : B.tau1 3 ≤ αs5 := by
    dsimp only [αs5]; unfold thetaS; linarith [hs_bd.1]
  have hαs5_hi : αs5 ≤ Real.pi / 3 := by
    dsimp only [αs5]; unfold thetaS; linarith [hs_bd.2]
  exact ⟨τ6, φ, αs5,
    memIv_remHi_of_le hτ3_lo hτ6_nn (by linarith),
    memIv_remHi_of_le hτ3_lo (by dsimp only [φ]; linarith) (le_of_lt hsum_lt),
    memIv_iTau3_pi3Hi hτ3_lo hαs5_lo hαs5_hi,
    hp7, hq6, hp8, hq7, hs5⟩

/-! ## Section 3: Lemma 4.1 (Lemma C) Arbitrary-Frame Lift -/

/-- **Lemma 4.1 (Lemma C — Arbitrary-Frame Pair Overlap Theorem on `StripBreakData M`):**
Under `RigidH2Cfg B`, for ALL `τ_5, τ_6` with `τ_3 + τ_5 + τ_6 < π/3`,
`|(unitNbs M.X t_3 \ {q_3, q_4, r_3, t_4}) ∪ (unitNbs M.X t_4 \ {q_4, q_5, t_3, s_5})| ≤ 3`! -/
theorem lemma_4_1_pair_overlap {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B) :
    ((unitNbs M.X (B.tPt 3) \ {B.qPt 3, B.qPt 4, B.rPt 3, B.tPt 4}) ∪
     (unitNbs M.X (B.tPt 4) \ {B.qPt 4, B.qPt 5, B.tPt 3, B.sPt 5})).card ≤ 3 := by
  classical
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  have he4 := eVec_unit B.A (by omega : 4 ≤ 7)
  obtain ⟨_, hr3_lat, _, _, _, hτ3_lo, _⟩ := rigid_h2_pin_tau3 B hR
  obtain ⟨_, _, _, hp4, _, _, hq3, hq4, _, _, hr3, ht3⟩ := rigid_h2_core_coords B hR
  have hτ4 := hR.2.2.1
  have hfr34 : IsFlatRun B 3 4 := ⟨by omega, by omega, fun j hj1 hj2 => by
    have hj : j = 4 := by omega
    rw [hj]; exact hτ4⟩
  have he4_eq_e3 : B.eVec 4 = B.eVec 3 := isFlatRun_eVec_eq B hfr34 (by omega) (by omega)
  -- Transfer frame `(p_3, e_3)` → `(p_4, e_4)`: simply subtract `(1, 0)`!
  have hshift : ∀ x : Plane, toFrame (B.pPt 4) (B.eVec 4) x =
      toFrame (B.pPt 3) (B.eVec 3) x - !₂[1, 0] := by
    intro x; rw [he4_eq_e3]
    change toFrame (B.pPt 4) (B.eVec 3) x = toFrame (B.pPt 3) (B.eVec 3) x - rP4
    rw [← hp4, toFrame_sub]; rfl
  have hq3_4 : toFrame (B.pPt 4) (B.eVec 4) (B.qPt 3) = lcQ3 := by
    rw [hshift, hq3]; ext c; fin_cases c
    · simp [lcQ3, rQ3, rOmega]; ring
    · simp [lcQ3, rQ3, rOmega]
  have hq4_4 : toFrame (B.pPt 4) (B.eVec 4) (B.qPt 4) = lcQ4 := by
    rw [hshift, hq4]; ext c; fin_cases c <;> simp [lcQ4, rQ4, rP4, rOmega]
  have ht3_4 : toFrame (B.pPt 4) (B.eVec 4) (B.tPt 3) = lcT3 := by
    rw [hshift, ht3]; ext c; fin_cases c
    · simp [lcT3, rT3, rOmega]; ring
    · simp [lcT3, rT3, rOmega]
  have hr3_4 : toFrame (B.pPt 4) (B.eVec 4) (B.rPt 3) = lcR3 := by
    rw [hshift, hr3]; ext c; fin_cases c
    · simp [lcR3, rR3, rOmega]; ring
    · simp [lcR3, rR3, rOmega]
  set τ5 := B.tau1 5
  have hτ5_nn : 0 ≤ τ5 := tau1_nonneg B.A 5
  have hτ6_nn : 0 ≤ B.tau1 6 := tau1_nonneg B.A 6
  have hphi45 : phiCum B.A 4 - phiCum B.A 5 = -τ5 := by
    have h := phiCum_succ B.A 4; dsimp only [τ5]; change phiCum B.A 4 - phiCum B.A 5 = -tau1 B.A 5; linarith
  have hp5_4 : toFrame (B.pPt 4) (B.eVec 4) (B.pPt 5) = !₂[1, 0] := by
    have h : toFrame (B.pPt 4) (B.eVec 4) (B.pPt 5) =
        toFrame (B.pPt 4) (B.eVec 4) (B.pPt 4) + polarVec (phiCum B.A 4 - phiCum B.A 4) := by
      simpa using toFrame_pPt_step B (k := 4) (j := 4) (by omega) (by omega)
    rw [toFrame_self, sub_self] at h
    rw [h]; ext c; fin_cases c <;> simp [polarVec]
  have hq5_4 : toFrame (B.pPt 4) (B.eVec 4) (B.qPt 5) = lcQ5 τ5 := by
    have h : toFrame (B.pPt 4) (B.eVec 4) (B.qPt 5) =
        toFrame (B.pPt 4) (B.eVec 4) (B.pPt 5) + polarVec (phiCum B.A 4 - phiCum B.A 5 + Real.pi / 3) := by
      simpa using toFrame_qPt_eq B.A (k := 4) (j := 5) (by omega) (by omega)
    rw [hp5_4, hphi45, ← rMulC_rOmega_polarVec] at h; exact h
  have ht4_4 : toFrame (B.pPt 4) (B.eVec 4) (B.tPt 4) = lcT4 τ5 := by
    have h : toFrame (B.pPt 4) (B.eVec 4) (B.tPt 4) =
        toFrame (B.pPt 4) (B.eVec 4) (B.qPt 4) + polarVec (phiCum B.A 4 - phiCum B.A 5 + Real.pi / 3) := by
      simpa using toFrame_tPt_eq B.A (k := 4) (j := 4) (by omega) (by omega)
    rw [hq4_4, hphi45, ← rMulC_rOmega_polarVec] at h; exact h
  set θs5 := -τ5 + thetaS B 5
  have hs5_4 : toFrame (B.pPt 4) (B.eVec 4) (B.sPt 5) = lcS5 τ5 θs5 := by
    have h : toFrame (B.pPt 4) (B.eVec 4) (B.sPt 5) =
        toFrame (B.pPt 4) (B.eVec 4) (B.qPt 5) + polarVec (phiCum B.A 4 - phiCum B.A 5 + thetaS B 5) := by
      simpa using toFrame_sPt_eq B (k := 4) (h := 5) (by omega) (by omega) (by omega)
    rw [hq5_4, hphi45] at h; exact h
  have hsum_lt : B.tau1 3 + τ5 + B.tau1 6 < Real.pi / 3 := by
    have h2 := phiCum_nonneg B.A 2; have h3 := phiCum_succ B.A 2
    have h4 := phiCum_succ B.A 3; have h5 := phiCum_succ B.A 4; have h6 := phiCum_succ B.A 5
    have hlt := phiCum_lt B.A (by omega : 6 ≤ 7)
    have hτ4' : tau1 B.A 4 = 0 := hτ4
    dsimp only [τ5]; change tau1 B.A 3 + tau1 B.A 5 + tau1 B.A 6 < Real.pi / 3; linarith
  have hs_bd := B.qOutAngle_s_bounds (i := 5) (by omega) (by omega)
  have hτ5_iv : memIv (0, remHi) τ5 := memIv_remHi_of_le hτ3_lo hτ5_nn (by linarith)
  have hθs5_iv : memIv (iTau3.1, pi3Hi) θs5 :=
    memIv_iTau3_pi3Hi hτ3_lo (by dsimp only [θs5]; unfold thetaS; linarith [hs_bd.1])
      (by dsimp only [θs5]; unfold thetaS; linarith [hs_bd.2])
  -- Push `E1, E2` through `f := toFrame (B.pPt 4) (B.eVec 4)` and invoke `cert10_lemma_C_pair_overlap`!
  let f : Plane → Plane := toFrame (B.pPt 4) (B.eVec 4)
  have hf_inj : Function.Injective f := toFrame_inj (o := B.pPt 4) he4
  set E1 := unitNbs M.X (B.tPt 3) \ {B.qPt 3, B.qPt 4, B.rPt 3, B.tPt 4}
  set E2 := unitNbs M.X (B.tPt 4) \ {B.qPt 4, B.qPt 5, B.tPt 3, B.sPt 5}
  have hcard : (E1 ∪ E2).card = (E1.image f ∪ E2.image f).card := by
    rw [← Finset.image_union, Finset.card_image_of_injective _ hf_inj]
  rw [hcard]
  have ht3_mem : B.tPt 3 ∈ M.X := B.tPt_mem_of_nonbreak (by omega) (by omega) (by rw [hR.1]; simp)
  have ht4_mem : B.tPt 4 ∈ M.X := B.tPt_mem_of_nonbreak (by omega) (by omega) (by rw [hR.1]; simp)
  refine cert10_lemma_C_pair_overlap hτ5_iv hθs5_iv ?_ ?_ ?_ ?_ ?_
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← ht3_4, toFrame_dist (o := B.pPt 4) he4]
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  · intro u hu b hb; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    have hwX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).1
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · rw [← hq3_4, toFrame_dist (o := B.pPt 4) he4]; exact M.hX hwX (qPt_mem B.A (by omega)) hnot.1
    · rw [← hq4_4, toFrame_dist (o := B.pPt 4) he4]; exact M.hX hwX (qPt_mem B.A (by omega)) hnot.2.1
    · rw [← hr3_4, toFrame_dist (o := B.pPt 4) he4]; exact M.hX hwX (B.rPt_mem (by omega) (by omega)) hnot.2.2.1
    · rw [← ht4_4, toFrame_dist (o := B.pPt 4) he4]; exact M.hX hwX ht4_mem hnot.2.2.2
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← ht4_4, toFrame_dist (o := B.pPt 4) he4]
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  · intro u hu b hb; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    have hwX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).1
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · rw [← hq4_4, toFrame_dist (o := B.pPt 4) he4]; exact M.hX hwX (qPt_mem B.A (by omega)) hnot.1
    · rw [← hq5_4, toFrame_dist (o := B.pPt 4) he4]; exact M.hX hwX (qPt_mem B.A (by omega)) hnot.2.1
    · rw [← ht3_4, toFrame_dist (o := B.pPt 4) he4]; exact M.hX hwX ht3_mem hnot.2.2.1
    · rw [← hs5_4, toFrame_dist (o := B.pPt 4) he4]; exact M.hX hwX (B.sPt_mem (by omega) (by omega)) hnot.2.2.2
  · intro u hu v hv huv
    rw [Finset.mem_coe, ← Finset.image_union, Finset.mem_image] at hu hv
    obtain ⟨wu, hwu, rfl⟩ := hu; obtain ⟨wv, hwv, rfl⟩ := hv
    have hwuX : wu ∈ M.X := by
      rcases Finset.mem_union.mp hwu with h | h <;> exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
    have hwvX : wv ∈ M.X := by
      rcases Finset.mem_union.mp hwv with h | h <;> exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
    rw [toFrame_dist (o := B.pPt 4) he4]
    exact M.hX hwuX hwvX (fun h => huv (congrArg f h))

/-! ## Section 4: Lemma 4.2 (Lemma D2) — Pinning, Angle Enclosures, `deg(L_{-1,3}) ≤ 5`, & Certs 1–9 -/

/-- Outward equilateral apex `w*` above `s_2 r_3` in the arbitrary strip frame `(p_3, e_3)`. -/
noncomputable def wStarPt {M : MinimalCounterexample} (B : StripBreakData M) : Plane :=
  fromFrame (B.pPt 3) (B.eVec 3) rWstar

/-- Pinned Y2b / Ztb neighbor `x_1` of `s_2` and `w*` in the arbitrary strip frame `(p_3, e_3)`. -/
noncomputable def x1PinPt {M : MinimalCounterexample} (B : StripBreakData M) : Plane :=
  fromFrame (B.pPt 3) (B.eVec 3) rX1pin

lemma toFrame_wStarPt {M : MinimalCounterexample} (B : StripBreakData M) :
    toFrame (B.pPt 3) (B.eVec 3) (wStarPt B) = rWstar :=
  toFrame_fromFrame (eVec_unit B.A (by omega : 3 ≤ 7))

lemma toFrame_x1PinPt {M : MinimalCounterexample} (B : StripBreakData M) :
    toFrame (B.pPt 3) (B.eVec 3) (x1PinPt B) = rX1pin :=
  toFrame_fromFrame (eVec_unit B.A (by omega : 3 ≤ 7))

/-- Helper: exact half-angle values `cos(τ/2) = √33 / 6` and `sin(τ/2) = √3 / 6` when `cos τ = 5/6`. -/
lemma half_tau3_cos_sin {τ : ℝ} (h0 : 0 < τ) (hlt : τ < Real.pi / 3) (hcos : Real.cos τ = 5 / 6) :
    Real.cos (τ / 2) = Real.sqrt 33 / 6 ∧ Real.sin (τ / 2) = Real.sqrt 3 / 6 := by
  have hpi := Real.pi_pos
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have h2 := Real.cos_two_mul (τ / 2)
  rw [show 2 * (τ / 2) = τ by ring, hcos] at h2
  have hc_pos : 0 < Real.cos (τ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs_pos : 0 < Real.sin (τ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc_sq : Real.cos (τ / 2) ^ 2 = (Real.sqrt 33 / 6) ^ 2 := by
    linear_combination -(1 / 2) * h2 - (1 / 36) * h33
  have hc : Real.cos (τ / 2) = Real.sqrt 33 / 6 := by
    nlinarith [Real.sqrt_nonneg 33]
  have hs_sq : Real.sin (τ / 2) ^ 2 = (Real.sqrt 3 / 6) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (τ / 2)
    linear_combination hsc - hc_sq - (1 / 36) * h33 - (1 / 36) * h3
  have hs : Real.sin (τ / 2) = Real.sqrt 3 / 6 := by
    nlinarith [Real.sqrt_nonneg 3]
  exact ⟨hc, hs⟩

/-- Helper: exact algebraic coordinate equality `rS2 = !₂[-(√33 / 6), 5 * √3 / 6]`. -/
lemma rS2_explicit : rS2 = !₂[-(Real.sqrt 33 / 6), 5 * Real.sqrt 3 / 6] := by
  have h3_11 : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  ext c; fin_cases c
  · change (0 - 5 / 6) + (1 / 2 * (5 / 6) - Real.sqrt 3 / 2 * (Real.sqrt 11 / 6)) +
        (1 / 2 * (5 / 6) - Real.sqrt 3 / 2 * (Real.sqrt 11 / 6)) = -(Real.sqrt 33 / 6)
    linear_combination -(1 / 6) * h3_11
  · change (0 - Real.sqrt 11 / 6) + (1 / 2 * (Real.sqrt 11 / 6) + Real.sqrt 3 / 2 * (5 / 6)) +
        (1 / 2 * (Real.sqrt 11 / 6) + Real.sqrt 3 / 2 * (5 / 6)) = 5 * Real.sqrt 3 / 6
    ring

/-- Helper: exact polar identities around `rR3` and `rS2` in the rigid `h = 2` frame. -/
lemma rigid_h2_polar_vectors {τ : ℝ} (h0 : 0 < τ) (hlt : τ < Real.pi / 3)
    (hcos : Real.cos τ = 5 / 6) (hsin : Real.sin τ = Real.sqrt 11 / 6) :
    rS2 - rR3 = polarVec (Real.pi + τ / 2) ∧
    rR3 - rS2 = polarVec (τ / 2) ∧
    rWstar - rS2 = polarVec (Real.pi / 3 + τ / 2) ∧
    rWstar - rR3 = polarVec (2 * Real.pi / 3 + τ / 2) ∧
    rX1pin - rS2 = polarVec (2 * Real.pi / 3 + τ / 2) ∧
    rQ3 - rR3 = polarVec (5 * Real.pi / 3) ∧
    rT3 - rR3 = polarVec 0 ∧
    rLm13 - rR3 = polarVec (Real.pi / 3) ∧
    rQ2 - rS2 = polarVec (4 * Real.pi / 3 + τ) ∧
    rT1 - rS2 = polarVec (Real.pi + τ) := by
  obtain ⟨hc2, hs2⟩ := half_tau3_cos_sin h0 hlt hcos
  have hS2 := rS2_explicit
  have hRS : rR3 - rS2 = polarVec (τ / 2) := by
    rw [hS2]; ext c; fin_cases c
    · simp only [PiLp.sub_apply, rR3, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, hc2]; ring
    · simp only [PiLp.sub_apply, rR3, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero, hs2]; ring
  have hSR : rS2 - rR3 = polarVec (Real.pi + τ / 2) := by
    rw [hS2]; ext c; fin_cases c
    · simp only [PiLp.sub_apply, rR3, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [add_comm Real.pi (τ / 2), Real.cos_add_pi, hc2]; ring
    · simp only [PiLp.sub_apply, rR3, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [add_comm Real.pi (τ / 2), Real.sin_add_pi, hs2]; ring
  have hWS : rWstar - rS2 = polarVec (Real.pi / 3 + τ / 2) := by
    have h : rWstar - rS2 = rMulC (rR3 - rS2) rOmega := by dsimp only [rWstar]; abel
    rw [h, hRS]
    have hc : rMulC (polarVec (τ / 2)) rOmega = rMulC rOmega (polarVec (τ / 2)) := by
      ext c; fin_cases c <;> simp [rMulC] <;> ring
    rw [hc, rMulC_rOmega_polarVec]; congr 1; ring
  have hWR : rWstar - rR3 = polarVec (2 * Real.pi / 3 + τ / 2) := by
    have h : rWstar - rR3 = (rWstar - rS2) - (rR3 - rS2) := by abel
    rw [h, hWS, hRS]
    have h23 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    ext c; fin_cases c
    · simp only [PiLp.sub_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [Real.cos_add (Real.pi / 3), Real.cos_add (2 * Real.pi / 3), h23,
          Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    · simp only [PiLp.sub_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Real.sin_add (Real.pi / 3), Real.sin_add (2 * Real.pi / 3), h23,
          Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hXS : rX1pin - rS2 = polarVec (2 * Real.pi / 3 + τ / 2) := by
    have h : rX1pin - rS2 = rMulC (rWstar - rS2) rOmega := by dsimp only [rX1pin]; abel
    rw [h, hWS]
    have hc : rMulC (polarVec (Real.pi / 3 + τ / 2)) rOmega =
        rMulC rOmega (polarVec (Real.pi / 3 + τ / 2)) := by
      ext c; fin_cases c <;> simp [rMulC] <;> ring
    rw [hc, rMulC_rOmega_polarVec]; congr 1; ring
  have hQ3R : rQ3 - rR3 = polarVec (5 * Real.pi / 3) := by
    have h53 : (5 * Real.pi / 3 : ℝ) = 2 * Real.pi - Real.pi / 3 := by ring
    ext c; fin_cases c
    · simp only [PiLp.sub_apply, rQ3, rR3, rOmega, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [h53, Real.cos_two_pi_sub, Real.cos_pi_div_three]; ring
    · simp only [PiLp.sub_apply, rQ3, rR3, rOmega, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [h53, Real.sin_two_pi_sub, Real.sin_pi_div_three]; ring
  have hT3R : rT3 - rR3 = polarVec 0 := by
    ext c; fin_cases c <;> simp [rT3, rR3, polarVec]
  have hLmR : rLm13 - rR3 = polarVec (Real.pi / 3) := by
    ext c; fin_cases c
    · simp [rLm13, rLat, rR3, polarVec, Real.cos_pi_div_three]; ring
    · simp [rLm13, rLat, rR3, polarVec, Real.sin_pi_div_three]; ring
  have he2 : rE2 = polarVec τ := by
    ext c; fin_cases c
    · change 5 / 6 = Real.cos τ; exact hcos.symm
    · change Real.sqrt 11 / 6 = Real.sin τ; exact hsin.symm
  have hQ2S : rQ2 - rS2 = polarVec (4 * Real.pi / 3 + τ) := by
    have h : rQ2 - rS2 = -(rMulC rOmega rE2) := by dsimp only [rS2]; abel
    rw [h, he2, rMulC_rOmega_polarVec]
    ext c; fin_cases c
    · simp only [PiLp.neg_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [show 4 * Real.pi / 3 + τ = (τ + Real.pi / 3) + Real.pi by ring, Real.cos_add_pi]
    · simp only [PiLp.neg_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show 4 * Real.pi / 3 + τ = (τ + Real.pi / 3) + Real.pi by ring, Real.sin_add_pi]
  have hT1S : rT1 - rS2 = polarVec (Real.pi + τ) := by
    have h : rT1 - rS2 = -rE2 := by
      dsimp only [rT1, rS2, rQ1, rQ2, rP1]; abel
    rw [h, he2]
    ext c; fin_cases c
    · simp only [PiLp.neg_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [add_comm Real.pi τ, Real.cos_add_pi]
    · simp only [PiLp.neg_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [add_comm Real.pi τ, Real.sin_add_pi]
  exact ⟨hSR, hRS, hWS, hWR, hXS, hQ3R, hT3R, hLmR, hQ2S, hT1S⟩

/-- Helper: `dist (polarVec α) (polarVec β) ^ 2 = 2 - 2 * cos (α - β)`. -/
lemma dist_polarVec_sq (α β : ℝ) :
    dist (polarVec α) (polarVec β) ^ 2 = 2 - 2 * Real.cos (α - β) := by
  rw [plane_dist_sq]
  simp only [polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination Real.sin_sq_add_cos_sq α + Real.sin_sq_add_cos_sq β + 2 * Real.cos_sub α β

/-- Helper: on `[0, π]`, `dist (polarVec α) (polarVec β) = 1` pins `β - α = π / 3`. -/
lemma sub_eq_pi_div_three_of_dist_polarVec_eq_one {α β : ℝ}
    (h0 : 0 ≤ β - α) (hpi : β - α ≤ Real.pi)
    (hd : dist (polarVec α) (polarVec β) = 1) : β - α = Real.pi / 3 := by
  have hsq : dist (polarVec α) (polarVec β) ^ 2 = 1 := by rw [hd]; norm_num
  rw [dist_polarVec_sq] at hsq
  have hcos : Real.cos (β - α) = Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three, ← Real.cos_neg (β - α), show -(β - α) = α - β by ring]; linarith
  exact Real.strictAntiOn_cos.injOn ⟨h0, hpi⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos

/-- Helper: exact unit distances `dist rWstar rS2 = 1`, `dist rWstar rR3 = 1`, `dist rX1pin rWstar = 1`,
and reflection identity `rS2 + rR3 - rWstar = rWother`. -/
lemma dist_rWstar_rS2_rR3_x1 :
    dist rWstar rS2 = 1 ∧ dist rWstar rR3 = 1 ∧ dist rX1pin rWstar = 1 ∧
    rS2 + rR3 - rWstar = rWother := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hrot60_sq : ∀ u : Plane, (rMulC u rOmega) 0 ^ 2 + (rMulC u rOmega) 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    intro u; simp only [rMulC, rOmega, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (u 0 ^ 2 + u 1 ^ 2) / 4 * h3
  have hsub_rot_sq : ∀ u : Plane, (rMulC u rOmega - u) 0 ^ 2 + (rMulC u rOmega - u) 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    intro u; simp only [PiLp.sub_apply, rMulC, rOmega, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (u 0 ^ 2 + u 1 ^ 2) / 4 * h3
  have hsr_sq : (rR3 - rS2) 0 ^ 2 + (rR3 - rS2) 1 ^ 2 = 1 := by
    rw [rS2_explicit]; simp only [PiLp.sub_apply, rR3, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 / 36) * h33 + (1 / 36) * h3
  have hws_sq : dist rWstar rS2 ^ 2 = 1 := by
    rw [plane_dist_sq]
    have h : rWstar - rS2 = rMulC (rR3 - rS2) rOmega := by dsimp only [rWstar]; abel
    have h0 := plane_eq_0 h; have h1 := plane_eq_1 h
    simp only [PiLp.sub_apply] at h0 h1
    rw [h0, h1, hrot60_sq, hsr_sq]
  have hwr_sq : dist rWstar rR3 ^ 2 = 1 := by
    rw [plane_dist_sq]
    have h : rWstar - rR3 = rMulC (rR3 - rS2) rOmega - (rR3 - rS2) := by dsimp only [rWstar]; abel
    have h0 := plane_eq_0 h; have h1 := plane_eq_1 h
    change (rWstar - rR3) 0 ^ 2 + (rWstar - rR3) 1 ^ 2 = 1
    rw [h0, h1, hsub_rot_sq, hsr_sq]
  have hxw_sq : dist rX1pin rWstar ^ 2 = 1 := by
    rw [plane_dist_sq]
    have h : rX1pin - rWstar = rMulC (rWstar - rS2) rOmega - (rWstar - rS2) := by dsimp only [rX1pin]; abel
    have h0 := plane_eq_0 h; have h1 := plane_eq_1 h
    have hu : (rWstar - rS2) 0 ^ 2 + (rWstar - rS2) 1 ^ 2 = 1 := by
      rw [plane_dist_sq] at hws_sq; simpa only [PiLp.sub_apply] using hws_sq
    change (rX1pin - rWstar) 0 ^ 2 + (rX1pin - rWstar) 1 ^ 2 = 1
    rw [h0, h1, hsub_rot_sq, hu]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [hws_sq, dist_nonneg (x := rWstar) (y := rS2)]
  · nlinarith only [hwr_sq, dist_nonneg (x := rWstar) (y := rR3)]
  · nlinarith only [hxw_sq, dist_nonneg (x := rX1pin) (y := rWstar)]
  · ext c; fin_cases c
    · simp only [PiLp.add_apply, PiLp.sub_apply, rWstar, rWother, rMulC, rOmega, rOmegaConj,
        Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, rWstar, rWother, rMulC, rOmega, rOmegaConj,
        Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; ring

/-- Helper: `1 < dist rS2 rLm13` strictly (used to show `L_{-1,3} ≁ s_2`). -/
lemma dist_rS2_rLm13_gt_one : 1 < dist rS2 rLm13 := by
  have hsq : 1 < dist rS2 rLm13 ^ 2 := by
    rw [rS2_explicit, plane_dist_sq]
    change 1 < (-(Real.sqrt 33 / 6) - ((-1 : Int) + (3 : Int) / 2)) ^ 2 +
        (5 * Real.sqrt 3 / 6 - (3 : Int) * Real.sqrt 3 / 2) ^ 2
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    have hs33 : (0 : ℝ) ≤ Real.sqrt 33 := Real.sqrt_nonneg 33
    push_cast
    nlinarith [h3, h33, hs33]
  nlinarith [dist_nonneg (x := rS2) (y := rLm13)]

/-- **Lemma 4.2(1) Arbitrary-Frame Lift (`deg(L_{-1,3}) ≤ 5` whenever `w*` exists):** -/
theorem lemma_4_2_1_deg_Lm13_le_five_strip {M : MinimalCounterexample} (B : StripBreakData M)
    (hR : RigidH2Cfg B) (hw_mem : wStarPt B ∈ M.X) :
    (unitNbs M.X (latPt (B.pPt 3) (B.eVec 3) (-1, 3))).card ≤ 5 := by
  classical
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hr3, _⟩ := rigid_h2_core_coords B hR
  let f : Plane → Plane := toFrame (B.pPt 3) (B.eVec 3)
  have hf_inj : Function.Injective f := toFrame_inj (o := B.pPt 3) he3
  set Lm13 := latPt (B.pPt 3) (B.eVec 3) (-1, 3)
  have hLm13_f : f Lm13 = !₂[(1 / 2 : ℝ), 3 * Real.sqrt 3 / 2] := by
    dsimp only [f, Lm13]; rw [toFrame_latPt_eq_rLat]
    ext c; fin_cases c
    · simp [rLat]; ring
    · simp [rLat]
  have hcard : (unitNbs M.X Lm13).card =
      ((M.X.image f).filter (fun w => dist w (!₂[(1 / 2 : ℝ), 3 * Real.sqrt 3 / 2] : Plane) = 1)).card := by
    have heq : (unitNbs M.X Lm13).image f =
        (M.X.image f).filter (fun w => dist w (!₂[(1 / 2 : ℝ), 3 * Real.sqrt 3 / 2] : Plane) = 1) := by
      ext u; simp only [Finset.mem_image, Finset.mem_filter, unitNbs]
      constructor
      · rintro ⟨w, ⟨hwX, hdw⟩, rfl⟩
        refine ⟨⟨w, hwX, rfl⟩, ?_⟩
        rw [← hLm13_f, dist_comm, toFrame_dist (o := B.pPt 3) he3]; exact hdw
      · rintro ⟨⟨w, hwX, rfl⟩, hdu⟩
        refine ⟨w, ⟨hwX, ?_⟩, rfl⟩
        rw [← hLm13_f, dist_comm, toFrame_dist (o := B.pPt 3) he3] at hdu; exact hdu
    rw [← heq, Finset.card_image_of_injective _ hf_inj]
  rw [hcard]
  have hw_eq : rWstar =
      (let r3 : Plane := !₂[0, Real.sqrt 3]
       let s2 : Plane := !₂[-(Real.sqrt 33 / 6), 5 * Real.sqrt 3 / 6]
       let dx := r3 0 - s2 0
       let dy := r3 1 - s2 1
       (!₂[s2 0 + (dx / 2 - Real.sqrt 3 * dy / 2),
           s2 1 + (Real.sqrt 3 * dx / 2 + dy / 2)] : Plane)) := by
    dsimp only [rWstar, rMulC, rOmega, rR3]
    rw [rS2_explicit]
    ext c; fin_cases c
    · simp only [PiLp.add_apply, PiLp.sub_apply, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  refine lemma_4_2_1_deg_Lm13_le_five (M.X.image f) ?_ ?_ ?_
  · intro u hu v hv huv
    obtain ⟨wu, hwu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨wv, hwv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [toFrame_dist (o := B.pPt 3) he3]
    exact M.hX hwu hwv (fun h => huv (congrArg f h))
  · exact Finset.mem_image.mpr ⟨B.rPt 3, B.rPt_mem (by omega) (by omega), hr3⟩
  · exact Finset.mem_image.mpr ⟨wStarPt B, hw_mem, by rw [← hw_eq]; exact toFrame_wStarPt B⟩

/-- **Lemma 4.2(2) Angle Enclosure for `y ∈ unitNbs M.X (B.rPt 3) \ {q_3, t_3, s_2, L_{-1,3}}`:**
Every such `y` satisfies `toFrame (p_3) (e_3) y = rR3 + polarVec αy` with
`2π/3 ≤ αy ≤ 2π/3 + τ_3/2` (`memIv (yLo, yHi) αy`), and `dist y (B.sPt 2) = 1 ↔ y = wStarPt B`! -/
theorem d2_y_angle_enclosure {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B)
    (hLm13_mem : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ M.X)
    {y : Plane} (hy : y ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2, latPt (B.pPt 3) (B.eVec 3) (-1, 3)}) :
    ∃ αy : ℝ,
      2 * Real.pi / 3 ≤ αy ∧ αy ≤ 2 * Real.pi / 3 + B.tau1 3 / 2 ∧
      memIv (yLo, yHi) αy ∧
      toFrame (B.pPt 3) (B.eVec 3) y = rR3 + polarVec αy ∧
      (dist y (B.sPt 2) = 1 ↔ y = wStarPt B) := by
  have hpi := Real.pi_pos
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, hcos, hsin, _, _, hτ3_hi⟩ := rigid_h2_pin_tau3 B hR
  obtain ⟨_, _, _, _, _, _, hq3, _, _, hs2, hr3, ht3⟩ := rigid_h2_core_coords B hR
  have hτ3_pos : 0 < B.tau1 3 := (B.break_turn_sum (i := 2) (by omega) (by omega) hR.1).2
  have hτ3_lt : B.tau1 3 < Real.pi / 3 := by
    have h1 := phiCum_succ B.A 2; have h2 := phiCum_nonneg B.A 2; have h3 := phiCum_lt B.A (by omega : 3 ≤ 7)
    change tau1 B.A 3 < Real.pi / 3; linarith
  obtain ⟨hSR, _, _, hWR, _, hQ3R, hT3R, hLmR, _, _⟩ := rigid_h2_polar_vectors hτ3_pos hτ3_lt hcos hsin
  set Lm13 := latPt (B.pPt 3) (B.eVec 3) (-1, 3)
  have hLm13_f : toFrame (B.pPt 3) (B.eVec 3) Lm13 = rLm13 := toFrame_latPt_eq_rLat B (-1) 3
  have hy_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1
  have hnot := (Finset.mem_sdiff.mp hy).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  set v : Plane := toFrame (B.pPt 3) (B.eVec 3) y - rR3
  have hv_u : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have hsq : dist (toFrame (B.pPt 3) (B.eVec 3) y) (toFrame (B.pPt 3) (B.eVec 3) (B.rPt 3)) ^ 2 = 1 := by
      rw [toFrame_dist (o := B.pPt 3) he3, dist_comm, hy_nb.2]; norm_num
    rw [hr3, plane_dist_sq] at hsq; simpa only [v, PiLp.sub_apply] using hsq
  set αy := unitAngle v
  have hmem := unitAngle_mem_Ico hv_u
  have hv_pol : v = polarVec αy := by
    ext c; fin_cases c
    · exact (cos_unitAngle hv_u).symm
    · exact (sin_unitAngle hv_u).symm
  have ht3_mem : B.tPt 3 ∈ M.X := B.tPt_mem_of_nonbreak (by omega) (by omega) (by rw [hR.1]; simp)
  have hd_t3 : 1 ≤ dist (polarVec αy) (polarVec 0) := by
    rw [← hv_pol, ← hT3R]; dsimp only [v]; rw [← ht3, dist_sub_right, toFrame_dist (o := B.pPt 3) he3]
    exact M.hX hy_nb.1 ht3_mem hnot.2.1
  have hd_q3 : 1 ≤ dist (polarVec αy) (polarVec (5 * Real.pi / 3)) := by
    rw [← hv_pol, ← hQ3R]; dsimp only [v]; rw [← hq3, dist_sub_right, toFrame_dist (o := B.pPt 3) he3]
    exact M.hX hy_nb.1 (qPt_mem B.A (by omega)) hnot.1
  have hd_Lm : 1 ≤ dist (polarVec αy) (polarVec (Real.pi / 3)) := by
    rw [← hv_pol, ← hLmR]; dsimp only [v]; rw [← hLm13_f, dist_sub_right, toFrame_dist (o := B.pPt 3) he3]
    exact M.hX hy_nb.1 hLm13_mem hnot.2.2.2
  have hd_s2 : 1 ≤ dist (polarVec αy) (polarVec (Real.pi + B.tau1 3 / 2)) := by
    rw [← hv_pol, ← hSR]; dsimp only [v]; rw [← hs2, dist_sub_right, toFrame_dist (o := B.pPt 3) he3]
    exact M.hX hy_nb.1 (B.sPt_mem (by omega) (by omega)) hnot.2.2.1
  have h1 : Real.pi / 3 ≤ αy := by
    have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd_t3
    rw [sub_zero, abs_of_nonneg hmem.1] at h; exact h
  have h2 : αy ≤ 5 * Real.pi / 3 := by
    have hd' : 1 ≤ dist (polarVec αy) (polarVec (2 * Real.pi)) := by
      rw [show polarVec (2 * Real.pi) = polarVec 0 by simpa using polarVec_add_two_pi 0]; exact hd_t3
    have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd'
    rw [abs_of_neg (by linarith [hmem.2])] at h; exact by linarith
  have h3 : αy ≤ 4 * Real.pi / 3 := by
    have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd_q3
    rw [abs_of_nonpos (by linarith)] at h; linarith
  have h4 : 2 * Real.pi / 3 ≤ αy := by
    have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd_Lm
    rcases le_or_gt αy (Real.pi / 3) with hle | hgt
    · rw [abs_of_nonpos (by linarith)] at h; linarith
    · rw [abs_of_pos (by linarith)] at h; linarith
  have h5 : αy ≤ 2 * Real.pi / 3 + B.tau1 3 / 2 := by
    have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd_s2
    rcases le_or_gt αy (Real.pi + B.tau1 3 / 2) with hle | hgt
    · rw [abs_of_nonpos (by linarith)] at h; linarith
    · rw [abs_of_pos (by linarith)] at h; linarith
  have hy_eq : toFrame (B.pPt 3) (B.eVec 3) y = rR3 + polarVec αy := by
    rw [← hv_pol]; dsimp only [v]; abel
  refine ⟨αy, h4, h5, memIv_y_range hτ3_hi h4 h5, hy_eq, ?_⟩
  constructor
  · intro hys
    have hdp : dist (polarVec αy) (polarVec (Real.pi + B.tau1 3 / 2)) = 1 := by
      rw [← hv_pol, ← hSR]; dsimp only [v]; rw [← hs2, dist_sub_right, toFrame_dist (o := B.pPt 3) he3]; exact hys
    have hsub := sub_eq_pi_div_three_of_dist_polarVec_eq_one (by linarith) (by linarith) hdp
    have hα_eq : αy = 2 * Real.pi / 3 + B.tau1 3 / 2 := by linarith
    apply toFrame_inj (o := B.pPt 3) he3
    rw [hy_eq, hα_eq, ← hWR, toFrame_wStarPt]; abel
  · intro heq; rw [heq, ← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt, hs2]
    exact dist_rWstar_rS2_rR3_x1.1

/-- **Lemma 4.2(2) Angle Enclosure for `x_1 ∈ unitNbs M.X (B.sPt 2) \ {q_2, t_1, r_3, w*}`:**
Every such `x_1` satisfies `toFrame (p_3) (e_3) x_1 = rS2 + polarVec αx` with
`2π/3 + τ_3/2 ≤ αx ≤ 2π/3 + τ_3` (`memIv (x1Lo, x1Hi) αx`), and `dist x_1 (wStarPt B) = 1 ↔ x_1 = x1PinPt B`! -/
theorem d2_x1_angle_enclosure {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B)
    (hw_mem : wStarPt B ∈ M.X)
    {x1 : Plane} (hx1 : x1 ∈ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3, wStarPt B}) :
    ∃ αx : ℝ,
      2 * Real.pi / 3 + B.tau1 3 / 2 ≤ αx ∧ αx ≤ 2 * Real.pi / 3 + B.tau1 3 ∧
      memIv (x1Lo, x1Hi) αx ∧
      toFrame (B.pPt 3) (B.eVec 3) x1 = rS2 + polarVec αx ∧
      (dist x1 (wStarPt B) = 1 ↔ x1 = x1PinPt B) := by
  have hpi := Real.pi_pos
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, hcos, hsin, _, hτ3_lo, hτ3_hi⟩ := rigid_h2_pin_tau3 B hR
  obtain ⟨_, _, _, _, _, hq2, _, _, ht1, hs2, hr3, _⟩ := rigid_h2_core_coords B hR
  have hτ3_pos : 0 < B.tau1 3 := (B.break_turn_sum (i := 2) (by omega) (by omega) hR.1).2
  have hτ3_lt : B.tau1 3 < Real.pi / 3 := by
    have h1 := phiCum_succ B.A 2; have h2 := phiCum_nonneg B.A 2; have h3 := phiCum_lt B.A (by omega : 3 ≤ 7)
    change tau1 B.A 3 < Real.pi / 3; linarith
  obtain ⟨_, hRS, hWS, _, hXS, _, _, _, hQ2S, hT1S⟩ := rigid_h2_polar_vectors hτ3_pos hτ3_lt hcos hsin
  have hx_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1).1
  have hnot := (Finset.mem_sdiff.mp hx1).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  set v : Plane := toFrame (B.pPt 3) (B.eVec 3) x1 - rS2
  have hv_u : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have hsq : dist (toFrame (B.pPt 3) (B.eVec 3) x1) (toFrame (B.pPt 3) (B.eVec 3) (B.sPt 2)) ^ 2 = 1 := by
      rw [toFrame_dist (o := B.pPt 3) he3, dist_comm, hx_nb.2]; norm_num
    rw [hs2, plane_dist_sq] at hsq; simpa only [v, PiLp.sub_apply] using hsq
  set αx := unitAngle v
  have hmem := unitAngle_mem_Ico hv_u
  have hv_pol : v = polarVec αx := by
    ext c; fin_cases c
    · exact (cos_unitAngle hv_u).symm
    · exact (sin_unitAngle hv_u).symm
  have ht1_mem : B.tPt 1 ∈ M.X := B.tPt_mem_of_nonbreak (by omega) (by omega) (by rw [hR.1]; simp)
  have hd_r3 : 1 ≤ dist (polarVec αx) (polarVec (B.tau1 3 / 2)) := by
    rw [← hv_pol, ← hRS]; dsimp only [v]; rw [← hr3, dist_sub_right, toFrame_dist (o := B.pPt 3) he3]
    exact M.hX hx_nb.1 (B.rPt_mem (by omega) (by omega)) hnot.2.2.1
  have hd_w : 1 ≤ dist (polarVec αx) (polarVec (Real.pi / 3 + B.tau1 3 / 2)) := by
    rw [← hv_pol, ← hWS]; dsimp only [v]; rw [← toFrame_wStarPt B, dist_sub_right, toFrame_dist (o := B.pPt 3) he3]
    exact M.hX hx_nb.1 hw_mem hnot.2.2.2
  have hd_t1 : 1 ≤ dist (polarVec αx) (polarVec (Real.pi + B.tau1 3)) := by
    rw [← hv_pol, ← hT1S]; dsimp only [v]; rw [← ht1, dist_sub_right, toFrame_dist (o := B.pPt 3) he3]
    exact M.hX hx_nb.1 ht1_mem hnot.2.1
  have hd_q2 : 1 ≤ dist (polarVec αx) (polarVec (4 * Real.pi / 3 + B.tau1 3)) := by
    rw [← hv_pol, ← hQ2S]; dsimp only [v]; rw [← hq2, dist_sub_right, toFrame_dist (o := B.pPt 3) he3]
    exact M.hX hx_nb.1 (qPt_mem B.A (by omega)) hnot.1
  have h1 : Real.pi / 3 + B.tau1 3 / 2 ≤ αx := by
    have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd_r3
    rcases le_or_gt αx (B.tau1 3 / 2) with hle | hgt
    · rw [abs_of_nonpos (by linarith)] at h; linarith [hmem.1]
    · rw [abs_of_pos (by linarith)] at h; linarith
  have h2 : αx ≤ 5 * Real.pi / 3 + B.tau1 3 / 2 := by
    have hd' : 1 ≤ dist (polarVec αx) (polarVec (B.tau1 3 / 2 + 2 * Real.pi)) := by
      rw [polarVec_add_two_pi]; exact hd_r3
    have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd'
    rw [abs_of_neg (by linarith [hmem.2])] at h; linarith
  have h3 : 2 * Real.pi / 3 + B.tau1 3 / 2 ≤ αx := by
    have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd_w
    rcases le_or_gt αx (Real.pi / 3 + B.tau1 3 / 2) with hle | hgt
    · rw [abs_of_nonpos (by linarith)] at h; linarith
    · rw [abs_of_pos (by linarith)] at h; linarith
  have h4 : αx ≤ Real.pi + B.tau1 3 := by
    have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd_q2
    rcases le_or_gt αx (4 * Real.pi / 3 + B.tau1 3) with hle | hgt
    · rw [abs_of_nonpos (by linarith)] at h; linarith
    · rw [abs_of_pos (by linarith)] at h; linarith
  have h5 : αx ≤ 2 * Real.pi / 3 + B.tau1 3 := by
    have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd_t1
    rw [abs_of_nonpos (by linarith)] at h; linarith
  have hx_eq : toFrame (B.pPt 3) (B.eVec 3) x1 = rS2 + polarVec αx := by
    rw [← hv_pol]; dsimp only [v]; abel
  refine ⟨αx, h3, h5, memIv_x1_range hτ3_lo hτ3_hi h3 h5, hx_eq, ?_⟩
  constructor
  · intro hxw
    have hdp : dist (polarVec (Real.pi / 3 + B.tau1 3 / 2)) (polarVec αx) = 1 := by
      rw [dist_comm, ← hv_pol, ← hWS]; dsimp only [v]
      rw [← toFrame_wStarPt B, dist_sub_right, toFrame_dist (o := B.pPt 3) he3]; exact hxw
    have hsub := sub_eq_pi_div_three_of_dist_polarVec_eq_one (by linarith) (by linarith) hdp
    have hα_eq : αx = 2 * Real.pi / 3 + B.tau1 3 / 2 := by linarith
    apply toFrame_inj (o := B.pPt 3) he3
    rw [hx_eq, hα_eq, ← hXS, toFrame_x1PinPt]; abel
  · intro heq; rw [heq, ← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt, toFrame_wStarPt]
    exact dist_rWstar_rS2_rR3_x1.2.2.1

/-- **Cert 1 Arbitrary-Frame Lift (`D2-Y1`):** `|(unitNbs M.X s_2) \ {q_2, t_1, r_3}| ≤ 1`. -/
theorem d2_Y1_s2_cap {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B)
    (hLm13_mem : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ M.X)
    {y : Plane} (hy : y ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2, latPt (B.pPt 3) (B.eVec 3) (-1, 3)})
    (hy_ns2 : dist y (B.sPt 2) ≠ 1) :
    (unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3}).card ≤ 1 := by
  classical
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, _, _, _, hq2, _, _, ht1, hs2, hr3, _⟩ := rigid_h2_core_coords B hR
  obtain ⟨αy, _, _, hαy_iv, hy_f, _⟩ := d2_y_angle_enclosure B hR hLm13_mem hy
  set Lm13 := latPt (B.pPt 3) (B.eVec 3) (-1, 3)
  have hLm13_f : toFrame (B.pPt 3) (B.eVec 3) Lm13 = rLm13 := toFrame_latPt_eq_rLat B (-1) 3
  have ht1_mem : B.tPt 1 ∈ M.X := B.tPt_mem_of_nonbreak (by omega) (by omega) (by rw [hR.1]; simp)
  have hy_mem : y ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1
  let f : Plane → Plane := toFrame (B.pPt 3) (B.eVec 3)
  set E := unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3}
  rw [← Finset.card_image_of_injective E (toFrame_inj (o := B.pPt 3) he3)]
  refine cert1_D2_Y1_s2_cap hαy_iv ?_ ?_ ?_
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← hs2, toFrame_dist (o := B.pPt 3) he3]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  · intro u hu v hv huv
    obtain ⟨wu, hwu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨wv, hwv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [toFrame_dist (o := B.pPt 3) he3]
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwu).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwv).1).1 (fun h => huv (congrArg f h))
  · intro u hu b hb; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    have hw_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · rw [← hq2, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (qPt_mem B.A (by omega)) hnot.1
    · rw [← ht1, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 ht1_mem hnot.2.1
    · rw [← hr3, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (B.rPt_mem (by omega) (by omega)) hnot.2.2
    · rw [← hLm13_f, toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ Lm13 := fun h => by
        rw [h, ← toFrame_dist (o := B.pPt 3) he3, hs2, hLm13_f] at hw_nb; linarith [dist_rS2_rLm13_gt_one]
      exact M.hX hw_nb.1 hLm13_mem hne
    · rw [← show toFrame (B.pPt 3) (B.eVec 3) y = rR3 + !₂[Real.cos αy, Real.sin αy] from hy_f,
          toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ y := fun h => hy_ns2 (by rw [dist_comm, ← h]; exact hw_nb.2)
      exact M.hX hw_nb.1 hy_mem hne

/-- **Cert 2 Arbitrary-Frame Lift (`D2-Y1`):** `|(unitNbs M.X L_{-1,3}) \ {r_3, t_3, L_{0,3}, L_{-1,4}, y}| ≤ 1`. -/
theorem d2_Y1_Lm13_cap {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B)
    (hLm13_mem : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ M.X)
    (hL03_mem : latPt (B.pPt 3) (B.eVec 3) (0, 3) ∈ M.X)
    (hLm14_mem : latPt (B.pPt 3) (B.eVec 3) (-1, 4) ∈ M.X)
    {y : Plane} (hy : y ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2, latPt (B.pPt 3) (B.eVec 3) (-1, 3)}) :
    (unitNbs M.X (latPt (B.pPt 3) (B.eVec 3) (-1, 3)) \
      {B.rPt 3, B.tPt 3, latPt (B.pPt 3) (B.eVec 3) (0, 3), latPt (B.pPt 3) (B.eVec 3) (-1, 4), y}).card ≤ 1 := by
  classical
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, _, _, _, _, _, _, _, hs2, hr3, ht3⟩ := rigid_h2_core_coords B hR
  obtain ⟨αy, _, _, hαy_iv, hy_f, _⟩ := d2_y_angle_enclosure B hR hLm13_mem hy
  set Lm13 := latPt (B.pPt 3) (B.eVec 3) (-1, 3)
  set L03 := latPt (B.pPt 3) (B.eVec 3) (0, 3)
  set Lm14 := latPt (B.pPt 3) (B.eVec 3) (-1, 4)
  have hLm13_f : toFrame (B.pPt 3) (B.eVec 3) Lm13 = rLm13 := toFrame_latPt_eq_rLat B (-1) 3
  have hL03_f : toFrame (B.pPt 3) (B.eVec 3) L03 = rL03 := toFrame_latPt_eq_rLat B 0 3
  have hLm14_f : toFrame (B.pPt 3) (B.eVec 3) Lm14 = rLm14 := toFrame_latPt_eq_rLat B (-1) 4
  have ht3_mem : B.tPt 3 ∈ M.X := B.tPt_mem_of_nonbreak (by omega) (by omega) (by rw [hR.1]; simp)
  have hy_mem : y ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1
  let f : Plane → Plane := toFrame (B.pPt 3) (B.eVec 3)
  set E := unitNbs M.X Lm13 \ {B.rPt 3, B.tPt 3, L03, Lm14, y}
  rw [← Finset.card_image_of_injective E (toFrame_inj (o := B.pPt 3) he3)]
  refine cert2_D2_Y1_Lm13_cap hαy_iv ?_ ?_ ?_
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← hLm13_f, toFrame_dist (o := B.pPt 3) he3]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  · intro u hu v hv huv
    obtain ⟨wu, hwu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨wv, hwv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [toFrame_dist (o := B.pPt 3) he3]
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwu).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwv).1).1 (fun h => huv (congrArg f h))
  · intro u hu b hb; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    have hw_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← hr3, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (B.rPt_mem (by omega) (by omega)) hnot.1
    · rw [← ht3, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 ht3_mem hnot.2.1
    · rw [← hL03_f, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 hL03_mem hnot.2.2.1
    · rw [← hLm14_f, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 hLm14_mem hnot.2.2.2.1
    · rw [← hs2, toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ B.sPt 2 := fun h => by
        rw [h, ← toFrame_dist (o := B.pPt 3) he3, hLm13_f, hs2, dist_comm] at hw_nb; linarith [dist_rS2_rLm13_gt_one]
      exact M.hX hw_nb.1 (B.sPt_mem (by omega) (by omega)) hne
    · rw [← show toFrame (B.pPt 3) (B.eVec 3) y = rR3 + !₂[Real.cos αy, Real.sin αy] from hy_f,
          toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 hy_mem hnot.2.2.2.2

/-- **Cert 3 Arbitrary-Frame Lift (`D2-Y2a / Zt_a`, before `L_{-2,4}`):**
`|(unitNbs M.X (wStarPt B)) \ {s_2, r_3}| ≤ 2`. -/
theorem d2_Y2a_wstar_before_cap {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B)
    (hw_mem : wStarPt B ∈ M.X)
    (hLm13_mem : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ M.X)
    {x1 : Plane} (hx1 : x1 ∈ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3, wStarPt B})
    (hx1_nw : dist x1 (wStarPt B) ≠ 1) :
    (unitNbs M.X (wStarPt B) \ {B.sPt 2, B.rPt 3}).card ≤ 2 := by
  classical
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, _, _, _, _, _, _, _, hs2, hr3, _⟩ := rigid_h2_core_coords B hR
  obtain ⟨αx, _, _, hαx_iv, hx1_f, _⟩ := d2_x1_angle_enclosure B hR hw_mem hx1
  set Lm13 := latPt (B.pPt 3) (B.eVec 3) (-1, 3)
  have hLm13_f : toFrame (B.pPt 3) (B.eVec 3) Lm13 = rLm13 := toFrame_latPt_eq_rLat B (-1) 3
  have hx1_mem : x1 ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1).1).1
  have hsep_Lm13 : 1 < dist rWstar rLm13 :=
    cert12a_wstar_sep rLm13 (List.mem_append_right _ (List.mem_map.mpr ⟨(-1, 3), by decide, rfl⟩))
  let f : Plane → Plane := toFrame (B.pPt 3) (B.eVec 3)
  set E := unitNbs M.X (wStarPt B) \ {B.sPt 2, B.rPt 3}
  rw [← Finset.card_image_of_injective E (toFrame_inj (o := B.pPt 3) he3)]
  refine cert3_D2_Y2a_wstar_before hαx_iv ?_ ?_ ?_
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← toFrame_wStarPt B, toFrame_dist (o := B.pPt 3) he3]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  · intro u hu v hv huv
    obtain ⟨wu, hwu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨wv, hwv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [toFrame_dist (o := B.pPt 3) he3]
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwu).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwv).1).1 (fun h => huv (congrArg f h))
  · intro u hu b hb; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    have hw_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · rw [← hs2, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (B.sPt_mem (by omega) (by omega)) hnot.1
    · rw [← hr3, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (B.rPt_mem (by omega) (by omega)) hnot.2
    · rw [← hLm13_f, toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ Lm13 := fun h => by
        rw [h, ← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hLm13_f] at hw_nb; linarith
      exact M.hX hw_nb.1 hLm13_mem hne
    · rw [← show toFrame (B.pPt 3) (B.eVec 3) x1 = rS2 + !₂[Real.cos αx, Real.sin αx] from hx1_f,
          toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ x1 := fun h => hx1_nw (by rw [dist_comm, ← h]; exact hw_nb.2)
      exact M.hX hw_nb.1 hx1_mem hne

/-- **Cert 4 Arbitrary-Frame Lift (`D2-Y2a / Zt_a`, after `L_{-2,4}`):**
`|(unitNbs M.X (wStarPt B)) \ {s_2, r_3}| ≤ 1`. -/
theorem d2_Y2a_wstar_after_cap {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B)
    (hw_mem : wStarPt B ∈ M.X)
    (hLm13_mem : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ M.X)
    (hLm24_mem : latPt (B.pPt 3) (B.eVec 3) (-2, 4) ∈ M.X)
    {x1 : Plane} (hx1 : x1 ∈ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3, wStarPt B})
    (hx1_nw : dist x1 (wStarPt B) ≠ 1) :
    (unitNbs M.X (wStarPt B) \ {B.sPt 2, B.rPt 3}).card ≤ 1 := by
  classical
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, _, _, _, _, _, _, _, hs2, hr3, _⟩ := rigid_h2_core_coords B hR
  obtain ⟨αx, _, _, hαx_iv, hx1_f, _⟩ := d2_x1_angle_enclosure B hR hw_mem hx1
  set Lm13 := latPt (B.pPt 3) (B.eVec 3) (-1, 3)
  set Lm24 := latPt (B.pPt 3) (B.eVec 3) (-2, 4)
  have hLm13_f : toFrame (B.pPt 3) (B.eVec 3) Lm13 = rLm13 := toFrame_latPt_eq_rLat B (-1) 3
  have hLm24_f : toFrame (B.pPt 3) (B.eVec 3) Lm24 = rLm24 := toFrame_latPt_eq_rLat B (-2) 4
  have hx1_mem : x1 ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1).1).1
  have hsep_Lm13 : 1 < dist rWstar rLm13 :=
    cert12a_wstar_sep rLm13 (List.mem_append_right _ (List.mem_map.mpr ⟨(-1, 3), by decide, rfl⟩))
  have hsep_Lm24 : 1 < dist rWstar rLm24 :=
    cert12a_wstar_sep rLm24 (List.mem_append_right _ (List.mem_map.mpr ⟨(-2, 4), by decide, rfl⟩))
  let f : Plane → Plane := toFrame (B.pPt 3) (B.eVec 3)
  set E := unitNbs M.X (wStarPt B) \ {B.sPt 2, B.rPt 3}
  rw [← Finset.card_image_of_injective E (toFrame_inj (o := B.pPt 3) he3)]
  refine cert4_D2_Y2a_wstar_after hαx_iv ?_ ?_ ?_
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← toFrame_wStarPt B, toFrame_dist (o := B.pPt 3) he3]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  · intro u hu v hv huv
    obtain ⟨wu, hwu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨wv, hwv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [toFrame_dist (o := B.pPt 3) he3]
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwu).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwv).1).1 (fun h => huv (congrArg f h))
  · intro u hu b hb; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    have hw_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · rw [← hs2, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (B.sPt_mem (by omega) (by omega)) hnot.1
    · rw [← hr3, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (B.rPt_mem (by omega) (by omega)) hnot.2
    · rw [← hLm13_f, toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ Lm13 := fun h => by
        rw [h, ← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hLm13_f] at hw_nb; linarith
      exact M.hX hw_nb.1 hLm13_mem hne
    · rw [← hLm24_f, toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ Lm24 := fun h => by
        rw [h, ← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hLm24_f] at hw_nb; linarith
      exact M.hX hw_nb.1 hLm24_mem hne
    · rw [← show toFrame (B.pPt 3) (B.eVec 3) x1 = rS2 + !₂[Real.cos αx, Real.sin αx] from hx1_f,
          toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ x1 := fun h => hx1_nw (by rw [dist_comm, ← h]; exact hw_nb.2)
      exact M.hX hw_nb.1 hx1_mem hne

/-- **Cert 5 Arbitrary-Frame Lift (`D2-Y2b / Zt_b`):** `|(unitNbs M.X (x1PinPt B)) \ {s_2, w*}| ≤ 3`. -/
theorem d2_Y2b_x1_cap {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B)
    (hw_mem : wStarPt B ∈ M.X) :
    (unitNbs M.X (x1PinPt B) \ {B.sPt 2, wStarPt B}).card ≤ 3 := by
  classical
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, _, _, _, hq2, _, _, ht1, hs2, hr3, _⟩ := rigid_h2_core_coords B hR
  have ht1_mem : B.tPt 1 ∈ M.X := B.tPt_mem_of_nonbreak (by omega) (by omega) (by rw [hR.1]; simp)
  have hsep_t1 : 1 < dist rX1pin rT1 := cert12a_x1pin_sep rT1 (by simp)
  have hsep_q2 : 1 < dist rX1pin rQ2 := cert12a_x1pin_sep rQ2 (by simp)
  have hsep_r3 : 1 < dist rX1pin rR3 := cert12a_x1pin_sep rR3 (by simp)
  let f : Plane → Plane := toFrame (B.pPt 3) (B.eVec 3)
  set E := unitNbs M.X (x1PinPt B) \ {B.sPt 2, wStarPt B}
  rw [← Finset.card_image_of_injective E (toFrame_inj (o := B.pPt 3) he3)]
  refine cert5_D2_Y2b_x1_cap ?_ ?_ ?_
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← toFrame_x1PinPt B, toFrame_dist (o := B.pPt 3) he3]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  · intro u hu v hv huv
    obtain ⟨wu, hwu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨wv, hwv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [toFrame_dist (o := B.pPt 3) he3]
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwu).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwv).1).1 (fun h => huv (congrArg f h))
  · intro u hu b hb; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    have hw_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · rw [← hs2, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (B.sPt_mem (by omega) (by omega)) hnot.1
    · rw [← toFrame_wStarPt B, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 hw_mem hnot.2
    · rw [← ht1, toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ B.tPt 1 := fun h => by
        rw [h, ← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, ht1] at hw_nb; linarith
      exact M.hX hw_nb.1 ht1_mem hne
    · rw [← hq2, toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ B.qPt 2 := fun h => by
        rw [h, ← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, hq2] at hw_nb; linarith
      exact M.hX hw_nb.1 (qPt_mem B.A (by omega)) hne
    · rw [← hr3, toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ B.rPt 3 := fun h => by
        rw [h, ← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, hr3] at hw_nb; linarith
      exact M.hX hw_nb.1 (B.rPt_mem (by omega) (by omega)) hne

/-- **Cert 6a Arbitrary-Frame Lift (`D2-Y2b / Zt_b`, before `L_{-2,4}`):**
`|(unitNbs M.X (wStarPt B)) \ {s_2, r_3, x1PinPt B}| ≤ 2`. -/
theorem d2_Y2b_wstar_before_cap {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B)
    (hx1_mem : x1PinPt B ∈ M.X)
    (hLm13_mem : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ M.X) :
    (unitNbs M.X (wStarPt B) \ {B.sPt 2, B.rPt 3, x1PinPt B}).card ≤ 2 := by
  classical
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, _, _, _, _, _, _, _, hs2, hr3, _⟩ := rigid_h2_core_coords B hR
  set Lm13 := latPt (B.pPt 3) (B.eVec 3) (-1, 3)
  have hLm13_f : toFrame (B.pPt 3) (B.eVec 3) Lm13 = rLm13 := toFrame_latPt_eq_rLat B (-1) 3
  have hsep_Lm13 : 1 < dist rWstar rLm13 :=
    cert12a_wstar_sep rLm13 (List.mem_append_right _ (List.mem_map.mpr ⟨(-1, 3), by decide, rfl⟩))
  let f : Plane → Plane := toFrame (B.pPt 3) (B.eVec 3)
  set E := unitNbs M.X (wStarPt B) \ {B.sPt 2, B.rPt 3, x1PinPt B}
  rw [← Finset.card_image_of_injective E (toFrame_inj (o := B.pPt 3) he3)]
  refine cert6_D2_Y2b_wstar_before ?_ ?_ ?_
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← toFrame_wStarPt B, toFrame_dist (o := B.pPt 3) he3]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  · intro u hu v hv huv
    obtain ⟨wu, hwu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨wv, hwv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [toFrame_dist (o := B.pPt 3) he3]
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwu).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwv).1).1 (fun h => huv (congrArg f h))
  · intro u hu b hb; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    have hw_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · rw [← hs2, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (B.sPt_mem (by omega) (by omega)) hnot.1
    · rw [← hr3, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (B.rPt_mem (by omega) (by omega)) hnot.2.1
    · rw [← toFrame_x1PinPt B, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 hx1_mem hnot.2.2
    · rw [← hLm13_f, toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ Lm13 := fun h => by
        rw [h, ← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hLm13_f] at hw_nb; linarith
      exact M.hX hw_nb.1 hLm13_mem hne

/-- **Cert 6b Arbitrary-Frame Lift (`D2-Y2b / Zt_b`, after `L_{-2,4}`):**
`|(unitNbs M.X (wStarPt B)) \ {s_2, r_3, x1PinPt B}| ≤ 1`. -/
theorem d2_Y2b_wstar_after_cap {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B)
    (hx1_mem : x1PinPt B ∈ M.X)
    (hLm13_mem : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ M.X)
    (hLm24_mem : latPt (B.pPt 3) (B.eVec 3) (-2, 4) ∈ M.X) :
    (unitNbs M.X (wStarPt B) \ {B.sPt 2, B.rPt 3, x1PinPt B}).card ≤ 1 := by
  classical
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, _, _, _, _, _, _, _, hs2, hr3, _⟩ := rigid_h2_core_coords B hR
  set Lm13 := latPt (B.pPt 3) (B.eVec 3) (-1, 3)
  set Lm24 := latPt (B.pPt 3) (B.eVec 3) (-2, 4)
  have hLm13_f : toFrame (B.pPt 3) (B.eVec 3) Lm13 = rLm13 := toFrame_latPt_eq_rLat B (-1) 3
  have hLm24_f : toFrame (B.pPt 3) (B.eVec 3) Lm24 = rLm24 := toFrame_latPt_eq_rLat B (-2) 4
  have hsep_Lm13 : 1 < dist rWstar rLm13 :=
    cert12a_wstar_sep rLm13 (List.mem_append_right _ (List.mem_map.mpr ⟨(-1, 3), by decide, rfl⟩))
  have hsep_Lm24 : 1 < dist rWstar rLm24 :=
    cert12a_wstar_sep rLm24 (List.mem_append_right _ (List.mem_map.mpr ⟨(-2, 4), by decide, rfl⟩))
  let f : Plane → Plane := toFrame (B.pPt 3) (B.eVec 3)
  set E := unitNbs M.X (wStarPt B) \ {B.sPt 2, B.rPt 3, x1PinPt B}
  rw [← Finset.card_image_of_injective E (toFrame_inj (o := B.pPt 3) he3)]
  refine cert6_D2_Y2b_wstar_after ?_ ?_ ?_
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← toFrame_wStarPt B, toFrame_dist (o := B.pPt 3) he3]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  · intro u hu v hv huv
    obtain ⟨wu, hwu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨wv, hwv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [toFrame_dist (o := B.pPt 3) he3]
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwu).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwv).1).1 (fun h => huv (congrArg f h))
  · intro u hu b hb; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    have hw_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · rw [← hs2, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (B.sPt_mem (by omega) (by omega)) hnot.1
    · rw [← hr3, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (B.rPt_mem (by omega) (by omega)) hnot.2.1
    · rw [← toFrame_x1PinPt B, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 hx1_mem hnot.2.2
    · rw [← hLm13_f, toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ Lm13 := fun h => by
        rw [h, ← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hLm13_f] at hw_nb; linarith
      exact M.hX hw_nb.1 hLm13_mem hne
    · rw [← hLm24_f, toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ Lm24 := fun h => by
        rw [h, ← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hLm24_f] at hw_nb; linarith
      exact M.hX hw_nb.1 hLm24_mem hne

/-- **Cert 7 Arbitrary-Frame Lift (`D2-Y2b / Zt_b`):**
`|(unitNbs M.X (B.tPt 1)) \ {q_1, q_2, r_1, s_2}| ≤ 1` over ALL `(τ_1, θ_{r_1})`. -/
theorem d2_Y2b_t1_cap {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B)
    (hw_mem : wStarPt B ∈ M.X) (hx1_mem : x1PinPt B ∈ M.X) :
    (unitNbs M.X (B.tPt 1) \ {B.qPt 1, B.qPt 2, B.rPt 1, B.sPt 2}).card ≤ 1 := by
  classical
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, _, _, hq1, hq2, _, _, ht1, hs2, _, _⟩ := rigid_h2_core_coords B hR
  obtain ⟨_, _, αr1, _, _, _, hαr1_iv, _, _, _, hr1_f⟩ := rigid_h2_left_end_coords B hR
  have hsep_x1 : 1 < dist rX1pin rT1 := cert12a_x1pin_sep rT1 (by simp)
  have hsep_w : 1 < dist rWstar rT1 := cert12a_wstar_sep rT1 (by simp)
  let f : Plane → Plane := toFrame (B.pPt 3) (B.eVec 3)
  set E := unitNbs M.X (B.tPt 1) \ {B.qPt 1, B.qPt 2, B.rPt 1, B.sPt 2}
  rw [← Finset.card_image_of_injective E (toFrame_inj (o := B.pPt 3) he3)]
  refine cert7_D2_Y2b_t1_cap hαr1_iv ?_ ?_ ?_
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← ht1, toFrame_dist (o := B.pPt 3) he3]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  · intro u hu v hv huv
    obtain ⟨wu, hwu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨wv, hwv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [toFrame_dist (o := B.pPt 3) he3]
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwu).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwv).1).1 (fun h => huv (congrArg f h))
  · intro u hu b hb; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    have hw_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← hq1, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (qPt_mem B.A (by omega)) hnot.1
    · rw [← hq2, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (qPt_mem B.A (by omega)) hnot.2.1
    · rw [← show toFrame (B.pPt 3) (B.eVec 3) (B.rPt 1) = rQ1 + !₂[Real.cos αr1, Real.sin αr1] from hr1_f,
          toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (B.rPt_mem (by omega) (by omega)) hnot.2.2.1
    · rw [← hs2, toFrame_dist (o := B.pPt 3) he3]; exact M.hX hw_nb.1 (B.sPt_mem (by omega) (by omega)) hnot.2.2.2
    · rw [← toFrame_x1PinPt B, toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ x1PinPt B := fun h => by
        rw [h, ← toFrame_dist (o := B.pPt 3) he3, ht1, toFrame_x1PinPt B, dist_comm] at hw_nb; linarith
      exact M.hX hw_nb.1 hx1_mem hne
    · rw [← toFrame_wStarPt B, toFrame_dist (o := B.pPt 3) he3]
      have hne : w ≠ wStarPt B := fun h => by
        rw [h, ← toFrame_dist (o := B.pPt 3) he3, ht1, toFrame_wStarPt B, dist_comm] at hw_nb; linarith
      exact M.hX hw_nb.1 hw_mem hne

end Erdos1066.Lower5_19.ClassII

