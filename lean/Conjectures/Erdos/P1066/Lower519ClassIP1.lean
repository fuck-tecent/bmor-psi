import Conjectures.Erdos.P1066.Lower519StripBreak


section

/-!
# Pillar II (Class I Analytic Lemmas on `StripBreakData M`)

This module proves all Class I boundary-limiting analytic lemmas of `docs/PROOF_5_19.md`
directly on any `B : StripBreakData M`, with **ZERO `sorri`**, **ZERO `hostDecide`**,
and standard kernel axyms only:
1. **Section 1 (Flat-Substrip Eisenstein Lattice, `pinL`/`pinR`, and `reflectX`):**
   - `IsFlatRun B L R` (`L < R ≤ 7` and `τ_{L+1} = ... = τ_R = 0`): exact identities
     `latPt (p_L) (e_L) (k - L, 0) = p_k`, `(k - L, 1) = q_k`, `(k - L, 2) = t_k`.
   - `dist_latPt_sq`: `dist (latPt o e c₁) (latPt o e c₂) ^ 2 = (eisNorm2 c₁ c₂ : ℝ)`.
   - `pinL_sep_q`, `pinR_sep_q`: exact 3-line proofs that `dist (latPt p_{h+1} e_{h+1} (-1, 2)) q_h > 1`
     and `dist (latPt p_L e_L (h - L, 2)) q_{h+1} > 1` for every break `h ∈ {1..4}`.
   - `reflectX`: Euclidean horizontal reflection isometry on `Plane`.
2. **Section 2 (Lemma 3.1 / Super-Lemma 3.5 — Unconditional Cap on Every `t_i`):**
   - `lemma_3_1_tPt_ext_le_two`: for every defined `t_i` (`1 ≤ i ≤ 4`, `B.hOpt ≠ some i`),
     `|(unitNbs M.X (B.tPt i)) \ {B.qPt i, B.qPt (i+1), B.rPt i, B.sPt (i+1)}| ≤ 2`.
3. **Section 3 (Lemma 3.3 — `B-sep`, `Re-sep`, and `flatSepNonflat_sound`):**
   - Exact strict break angle bounds `π/3 - τ_{h+1} < θ_s ≤ π/3 + τ_h` and
     `2π/3 - τ_{h+1} - τ_{h+2} ≤ θ_r < 2π/3` (`h ∈ {2, 3}`, `B.hOpt = some h`).
   - `re_sep_sh`, `re_sep_rhp1`: exact Euclidean real-part separation of `s_h` and `r_{h+1}`
     from all right/left flat-patch vertices (matching `reSepOne` in `Lower5_19_Cert.lean` 1-to-1).
   - `B_sep_sh`, `B_sep_rhp1`: exact separation of `s_h` (resp. `r_{h+1}`) from all base strip
     vertices `p_{-1}..p_8`, `q_j` (`j ≠ h`, resp. `j ≠ h+1`), `t_k` (`k ≠ h-1`, resp. `k ≠ h+1`).
   - `flatSepNonflat_sound`: exact soundness of `StripState.flatSepNonflat L R c nv` for every
     flat substrip `[L, R]` and every base `p/q/t` vertex `nv`.
4. **Section 4 (Lemma 3.2 — Break-Pair Degree-Cap Lemma `ext(s_h), ext(r_{h+1}) ≤ 2`):**
   - Deriv-free `cos`-quasiconvexity on `(0, 2π)` (`dist_polarVec_arc_le`, `dist_polarVec_arc_lt`,
     `dist_polarVec_rightHalf_le`), all four corner bounds, three strict `cross2 > 0` semicircle
     orderings, and `reflectX` symmetry lift from `s_h` to `r_{h+1}`.
5. **Section 5 (Lemma 3.4 / Lemma D1 — Rigid `h = 3` Pinning, `|r_4 - L*| > 1`, `ext(r_4) ≤ 1`):**
   - Exact pinning of `s_3 = latPt p_L e_L (3 - L, 2)`, `L* = latPt p_L e_L (3 - L, 3)`,
     `r_4 = q_4 + rot60 (t_4 - q_4)`, strict separation `dist r_4 L* > 1`, and
     `|(unitNbs M.X (B.rPt 4)) \ {B.qPt 4, B.tPt 4, B.sPt 3}| ≤ 1` over ALL `τ_5 ∈ [0, π/3)`.
-/

namespace Erdos1066.Lower5_19.ClassI

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower5_19.StripBreak

/-! ## Section 1: Flat-Substrip Eisenstein Coordinates, `pinL`/`pinR`, and `reflectX` -/

/-- Horizontal reflection `(x, y) ↦ (-x, y)` on `Plane`. -/
def reflectX (p : Plane) : Plane := !₂[-p 0, p 1]

lemma reflectX_invol (p : Plane) : reflectX (reflectX p) = p := by
  ext i; fin_cases i
  · change -(-p 0) = p 0; ring
  · rfl

lemma reflectX_add (p q : Plane) : reflectX (p + q) = reflectX p + reflectX q := by
  ext i; fin_cases i
  · change -(p 0 + q 0) = -p 0 + -q 0; ring
  · rfl

lemma reflectX_sub (p q : Plane) : reflectX (p - q) = reflectX p - reflectX q := by
  ext i; fin_cases i
  · change -(p 0 - q 0) = -p 0 - -q 0; ring
  · rfl

lemma reflectX_dist (p q : Plane) : dist (reflectX p) (reflectX q) = dist p q := by
  have hsq : dist (reflectX p) (reflectX q) ^ 2 = dist p q ^ 2 := by
    rw [plane_dist_sq, plane_dist_sq]
    change (-p 0 - -q 0) ^ 2 + (p 1 - q 1) ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2
    ring
  nlinarith [dist_nonneg (x := reflectX p) (y := reflectX q), dist_nonneg (x := p) (y := q)]

lemma reflectX_polarVec (θ : ℝ) : reflectX (polarVec θ) = polarVec (Real.pi - θ) := by
  ext i; fin_cases i
  · change -Real.cos θ = Real.cos (Real.pi - θ); rw [Real.cos_pi_sub]
  · change Real.sin θ = Real.sin (Real.pi - θ); rw [Real.sin_pi_sub]

/-- Squared distance between two Eisenstein lattice points equals `(eisNorm2 c₁ c₂ : ℝ)`. -/
lemma dist_latPt_sq (o : Plane) {e : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) (c₁ c₂ : Int × Int) :
    dist (latPt o e c₁) (latPt o e c₂) ^ 2 = (eisNorm2 c₁ c₂ : ℝ) := by
  rw [← toFrame_dist (o := o) he, plane_dist_sq, toFrame_latPt he c₁, toFrame_latPt he c₂]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  change (((c₁.1 : ℝ) + (c₁.2 : ℝ) / 2) - ((c₂.1 : ℝ) + (c₂.2 : ℝ) / 2)) ^ 2 +
      ((c₁.2 : ℝ) * (Real.sqrt 3 / 2) - (c₂.2 : ℝ) * (Real.sqrt 3 / 2)) ^ 2 =
      (eisNorm2 c₁ c₂ : ℝ)
  unfold eisNorm2
  push_cast
  linear_combination ((c₁.2 : ℝ) - (c₂.2 : ℝ)) ^ 2 / 4 * h3

lemma dist_latPt_eq_one_iff (o : Plane) {e : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) (c₁ c₂ : Int × Int) :
    dist (latPt o e c₁) (latPt o e c₂) = 1 ↔ eisNorm2 c₁ c₂ = 1 := by
  constructor
  · intro h
    have hsq := dist_latPt_sq o he c₁ c₂
    rw [h] at hsq
    have h1 : (eisNorm2 c₁ c₂ : ℝ) = 1 := by linarith
    exact_mod_cast h1
  · intro h
    have hsq := dist_latPt_sq o he c₁ c₂
    rw [h] at hsq
    have h1 : dist (latPt o e c₁) (latPt o e c₂) ^ 2 = 1 := by simpa using hsq
    nlinarith [dist_nonneg (x := latPt o e c₁) (y := latPt o e c₂)]

lemma dist_latPt_gt_one_of_gt (o : Plane) {e : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) {c₁ c₂ : Int × Int}
    (h : 1 < eisNorm2 c₁ c₂) : 1 < dist (latPt o e c₁) (latPt o e c₂) := by
  have hsq := dist_latPt_sq o he c₁ c₂
  have hR : (1 : ℝ) < (eisNorm2 c₁ c₂ : ℝ) := by exact_mod_cast h
  nlinarith [dist_nonneg (x := latPt o e c₁) (y := latPt o e c₂)]

lemma dist_latPt_gt_two_of_ge_five (o : Plane) {e : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) {c₁ c₂ : Int × Int}
    (h : 5 ≤ eisNorm2 c₁ c₂) : 2 < dist (latPt o e c₁) (latPt o e c₂) := by
  have hsq := dist_latPt_sq o he c₁ c₂
  have hR : (5 : ℝ) ≤ (eisNorm2 c₁ c₂ : ℝ) := by exact_mod_cast h
  nlinarith [dist_nonneg (x := latPt o e c₁) (y := latPt o e c₂)]

/-- Flat substrip predicate matching `initState`'s `frOk` check 1-to-1. -/
def IsFlatRun {M : MinimalCounterexample} (B : StripBreakData M) (L R : Nat) : Prop :=
  L < R ∧ R ≤ 7 ∧ ∀ j : Nat, L < j → j ≤ R → B.tau1 j = 0

section FlatRunProps
variable {M : MinimalCounterexample} (B : StripBreakData M)

lemma isFlatRun_phiCum_eq {L R : Nat} (hfr : IsFlatRun B L R) {j : Nat}
    (hjL : L ≤ j) (hjR : j ≤ R) : phiCum B.A j = phiCum B.A L := by
  induction j with
  | zero =>
    have : L = 0 := by omega
    rw [this]
  | succ m ih =>
    by_cases hL : L = m + 1
    · rw [hL]
    · rw [phiCum_succ B.A m, ih (by omega) (by omega)]
      have h0 : tau1 B.A (m + 1) = 0 := hfr.2.2 (m + 1) (by omega) hjR
      linarith

lemma isFlatRun_eVec_eq {L R : Nat} (hfr : IsFlatRun B L R) {j : Nat}
    (hjL : L ≤ j) (hjR : j ≤ R) : B.eVec j = B.eVec L := by
  rcases hfr with ⟨hLR, hR7, hflat⟩
  have heL := eVec_unit B.A (by omega : L ≤ 7)
  have h := rotBack_eVec_eq B.A (k := L) (j := j) (by omega) (by omega)
  rw [isFlatRun_phiCum_eq B ⟨hLR, hR7, hflat⟩ hjL hjR, sub_self] at h
  have h1 : rotBack (B.eVec L) (B.eVec j) = !₂[(1 : ℝ), 0] := by
    rw [h]; ext c; fin_cases c <;> simp [polarVec]
  have h2 := congrArg (rotFromX (B.eVec L)) h1
  rw [rotFromX_rotBack heL] at h2
  rw [h2]; ext c; fin_cases c <;> simp [rotFromX]

lemma isFlatRun_toFrame_pPt {L R : Nat} (hfr : IsFlatRun B L R) {k : Nat}
    (hkL : L ≤ k) (hkR : k ≤ R + 1) :
    toFrame (B.pPt L) (B.eVec L) (B.pPt (k : Int)) = !₂[((k - L : Nat) : ℝ), 0] := by
  rcases hfr with ⟨hLR, hR7, hflat⟩
  have hsum := toFrame_pPt_sub_eq_sum B.A (k := L) (a := L) (b := k) (by omega) hkL (by omega)
  rw [toFrame_self] at hsum
  have hzero : ∀ x : Plane, x - !₂[(0 : ℝ), 0] = x := fun x => by
    ext c; fin_cases c <;> simp
  rw [hzero] at hsum
  have hterm : ∀ j ∈ Finset.Ico L k,
      polarVec (phiCum B.A L - phiCum B.A j) = !₂[(1 : ℝ), 0] := by
    intro j hj
    have hj_mem := Finset.mem_Ico.mp hj
    rw [isFlatRun_phiCum_eq B ⟨hLR, hR7, hflat⟩ hj_mem.1 (by omega), sub_self]
    ext c; fin_cases c <;> simp [polarVec]
  rw [hsum, Finset.sum_congr rfl hterm]
  ext c; fin_cases c
  · rw [plane_sum_apply]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, mul_one]
  · rw [plane_sum_apply]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Finset.sum_const_zero]

lemma isFlatRun_pPt_eq_latPt {L R : Nat} (hfr : IsFlatRun B L R) {k : Nat}
    (hkL : L ≤ k) (hkR : k ≤ R + 1) :
    B.pPt (k : Int) = latPt (B.pPt L) (B.eVec L) ((k : Int) - (L : Int), 0) := by
  have hLR := hfr.1; have hR7 := hfr.2.1
  have heL := eVec_unit B.A (by omega : L ≤ 7)
  apply toFrame_inj (o := B.pPt L) heL
  rw [isFlatRun_toFrame_pPt B hfr hkL hkR, toFrame_latPt heL]
  ext c; fin_cases c
  · simp only [Int.cast_sub, Int.cast_natCast, Int.cast_zero, zero_div, add_zero]
    rw [Nat.cast_sub hkL]; rfl
  · simp

lemma isFlatRun_qPt_eq_latPt {L R : Nat} (hfr : IsFlatRun B L R) {k : Nat}
    (hkL : L ≤ k) (hkR : k ≤ R) :
    B.qPt k = latPt (B.pPt L) (B.eVec L) ((k : Int) - (L : Int), 1) := by
  have hLR := hfr.1; have hR7 := hfr.2.1
  have heL := eVec_unit B.A (by omega : L ≤ 7)
  apply toFrame_inj (o := B.pPt L) heL
  have hq := toFrame_qPt_eq B.A (k := L) (j := k) (by omega) (by omega)
  rw [isFlatRun_phiCum_eq B hfr hkL hkR, sub_self, zero_add] at hq
  rw [hq, isFlatRun_toFrame_pPt B hfr hkL (by omega), toFrame_latPt heL]
  ext c; fin_cases c
  · simp only [PiLp.add_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Real.cos_pi_div_three, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [Nat.cast_sub hkL]
  · simp only [PiLp.add_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, Real.sin_pi_div_three, Int.cast_one, zero_add, one_mul]

lemma isFlatRun_tPt_eq_latPt {L R : Nat} (hfr : IsFlatRun B L R) {k : Nat}
    (hkL : L ≤ k) (hkR : k < R) :
    B.tPt k = latPt (B.pPt L) (B.eVec L) ((k : Int) - (L : Int), 2) := by
  have hLR := hfr.1; have hR7 := hfr.2.1
  have heL := eVec_unit B.A (by omega : L ≤ 7)
  apply toFrame_inj (o := B.pPt L) heL
  have ht := toFrame_tPt_eq B.A (k := L) (j := k) (by omega) (by omega)
  rw [isFlatRun_phiCum_eq B hfr (j := k + 1) (by omega) (by omega), sub_self, zero_add] at ht
  rw [ht]
  have hq := toFrame_qPt_eq B.A (k := L) (j := k) (by omega) (by omega)
  rw [isFlatRun_phiCum_eq B hfr (j := k) hkL (by omega), sub_self, zero_add] at hq
  rw [hq, isFlatRun_toFrame_pPt B hfr hkL (by omega), toFrame_latPt heL]
  ext c; fin_cases c
  · simp only [PiLp.add_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Real.cos_pi_div_three, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    rw [Nat.cast_sub hkL]; ring
  · simp only [PiLp.add_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, Real.sin_pi_div_three, Int.cast_ofNat, zero_add]
    ring

/-- **Break-Pinning Separation `pinL`:** For every break `h ∈ {1..4}` (`τ_{h+1} > 0`),
the Eisenstein site `(-1, 2)` in frame `(p_{h+1}, e_{h+1})` lies strictly `> 1` from `q_h`! -/
theorem pinL_sep_q {h : Nat} (h1 : 1 ≤ h) (h4 : h ≤ 4) (hbrk : B.hOpt = some h) :
    1 < dist (latPt (B.pPt ((h + 1 : Nat) : Int)) (B.eVec (h + 1)) (-1, 2)) (B.qPt h) := by
  have he := eVec_unit B.A (by omega : h + 1 ≤ 7)
  have hτ_pos : 0 < B.tau1 (h + 1) := (B.break_turn_sum h1 h4 hbrk).2
  have hτ_lt : B.tau1 (h + 1) < Real.pi / 3 := tau1_lt B.A (by omega) (by omega)
  have hsq : 1 < dist (latPt (B.pPt ((h + 1 : Nat) : Int)) (B.eVec (h + 1)) (-1, 2)) (B.qPt h) ^ 2 := by
    rw [← toFrame_dist he, plane_dist_sq, toFrame_latPt he]
    have hq := toFrame_qPt_sub_pPt_succ B.A (k := h + 1) (j := h) (by omega) (by omega)
    rw [toFrame_self] at hq
    have hd : phiCum B.A (h + 1) - phiCum B.A h = B.tau1 (h + 1) := by
      change phiCum B.A (h + 1) - phiCum B.A h = tau1 B.A (h + 1); rw [phiCum_succ B.A h]; ring
    rw [hd] at hq
    have hq0 := plane_eq_0 hq; have hq1 := plane_eq_1 hq
    simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hq0 hq1
    change (((( -1 : Int) : ℝ) + ((2 : Int) : ℝ) / 2) - toFrame _ _ (StripBreak.qPt B.A h) 0) ^ 2 +
        (((2 : Int) : ℝ) * (Real.sqrt 3 / 2) - toFrame _ _ (StripBreak.qPt B.A h) 1) ^ 2 > 1
    rw [hq0, hq1]
    simp only [polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat]
    have hsc := Real.sin_sq_add_cos_sq (B.tau1 (h + 1) + 2 * Real.pi / 3)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsin : Real.sin (B.tau1 (h + 1) + 2 * Real.pi / 3) =
        Real.sqrt 3 / 2 * Real.cos (B.tau1 (h + 1)) - 1 / 2 * Real.sin (B.tau1 (h + 1)) := by
      rw [Real.sin_add, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
          Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]; ring
    have hcos_lt : Real.cos (B.tau1 (h + 1)) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_refl 0, by linarith [Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩ hτ_pos
    have hsin_pos : 0 < Real.sin (B.tau1 (h + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi hτ_pos (by linarith [Real.pi_pos])
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hval : ((-(1 : ℝ) + 2 / 2) - Real.cos (B.tau1 (h + 1) + 2 * Real.pi / 3)) ^ 2 +
        (2 * (Real.sqrt 3 / 2) - Real.sin (B.tau1 (h + 1) + 2 * Real.pi / 3)) ^ 2 =
        4 - 3 * Real.cos (B.tau1 (h + 1)) + Real.sqrt 3 * Real.sin (B.tau1 (h + 1)) := by
      linear_combination hsc + h3 - 2 * Real.sqrt 3 * hsin - Real.cos (B.tau1 (h + 1)) * h3
    rw [hval]; nlinarith
  nlinarith [dist_nonneg (x := latPt (B.pPt ((h + 1 : Nat) : Int)) (B.eVec (h + 1)) (-1, 2)) (y := B.qPt h)]

/-- **Break-Pinning Separation `pinR`:** For every break `h ∈ {1..4}` (`τ_{h+1} > 0`) and
any flat substrip `[L, h]`, the Eisenstein site `(h - L, 2)` lies strictly `> 1` from `q_{h+1}`! -/
theorem pinR_sep_q {L h : Nat} (h1 : 1 ≤ h) (h4 : h ≤ 4) (hbrk : B.hOpt = some h)
    (hfr : IsFlatRun B L h) :
    1 < dist (latPt (B.pPt (L : Int)) (B.eVec L) ((h : Int) - (L : Int), 2)) (B.qPt (h + 1)) := by
  have hLR := hfr.1; have hR7 := hfr.2.1
  have heL := eVec_unit B.A (by omega : L ≤ 7)
  have hτ_pos : 0 < B.tau1 (h + 1) := (B.break_turn_sum h1 h4 hbrk).2
  have hτ_lt : B.tau1 (h + 1) < Real.pi / 3 := tau1_lt B.A (by omega) (by omega)
  have hsq : 1 < dist (latPt (B.pPt (L : Int)) (B.eVec L) ((h : Int) - (L : Int), 2)) (B.qPt (h + 1)) ^ 2 := by
    rw [← toFrame_dist (o := B.pPt (L : Int)) heL, plane_dist_sq, toFrame_latPt heL]
    have hq := toFrame_qPt_eq B.A (k := L) (j := h + 1) (by omega) (by omega)
    have hphi : phiCum B.A L - phiCum B.A (h + 1) = -(B.tau1 (h + 1)) := by
      rw [phiCum_succ B.A h, isFlatRun_phiCum_eq B hfr (by omega) (le_refl h)]
      change phiCum B.A L - (phiCum B.A L + tau1 B.A (h + 1)) = -tau1 B.A (h + 1); ring
    rw [hphi] at hq
    have hp := isFlatRun_toFrame_pPt B hfr (k := h + 1) (by omega) (le_refl (h + 1))
    change _ = _ at hq
    have hq0 : toFrame (B.pPt L) (B.eVec L) (B.qPt (h + 1)) 0 =
        ((h + 1 - L : Nat) : ℝ) + Real.cos (Real.pi / 3 - B.tau1 (h + 1)) := by
      have h0 := plane_eq_0 hq; rw [hp] at h0
      simpa [polarVec, sub_eq_add_neg, add_comm] using h0
    have hq1 : toFrame (B.pPt L) (B.eVec L) (B.qPt (h + 1)) 1 =
        Real.sin (Real.pi / 3 - B.tau1 (h + 1)) := by
      have h1' := plane_eq_1 hq; rw [hp] at h1'
      simpa [polarVec, sub_eq_add_neg, add_comm] using h1'
    change ((((h : Int) - (L : Int) : Int) : ℝ) + ((2 : Int) : ℝ) / 2 - toFrame _ _ (B.qPt (h + 1)) 0) ^ 2 +
        (((2 : Int) : ℝ) * (Real.sqrt 3 / 2) - toFrame _ _ (B.qPt (h + 1)) 1) ^ 2 > 1
    rw [hq0, hq1]
    have hcast : (((h : Int) - (L : Int) : Int) : ℝ) + (2 : ℝ) / 2 - ((h + 1 - L : Nat) : ℝ) = 0 := by
      have hL : L ≤ h := le_of_lt hfr.1
      push_cast; rw [Nat.cast_sub (by omega : L ≤ h + 1)]; push_cast; ring
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 3 - B.tau1 (h + 1))
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsin : Real.sin (Real.pi / 3 - B.tau1 (h + 1)) =
        Real.sqrt 3 / 2 * Real.cos (B.tau1 (h + 1)) - 1 / 2 * Real.sin (B.tau1 (h + 1)) := by
      rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    have hcos_lt : Real.cos (B.tau1 (h + 1)) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_refl 0, by linarith [Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩ hτ_pos
    have hsin_pos : 0 < Real.sin (B.tau1 (h + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi hτ_pos (by linarith [Real.pi_pos])
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hval : ((((h : Int) - (L : Int) : Int) : ℝ) + ((2 : Int) : ℝ) / 2 -
        (((h + 1 - L : Nat) : ℝ) + Real.cos (Real.pi / 3 - B.tau1 (h + 1)))) ^ 2 +
        (((2 : Int) : ℝ) * (Real.sqrt 3 / 2) - Real.sin (Real.pi / 3 - B.tau1 (h + 1))) ^ 2 =
        4 - 3 * Real.cos (B.tau1 (h + 1)) + Real.sqrt 3 * Real.sin (B.tau1 (h + 1)) := by
      have hc : ((((h : Int) - (L : Int) : Int) : ℝ) + ((2 : Int) : ℝ) / 2 -
          (((h + 1 - L : Nat) : ℝ) + Real.cos (Real.pi / 3 - B.tau1 (h + 1)))) =
          -Real.cos (Real.pi / 3 - B.tau1 (h + 1)) := by
        push_cast at hcast ⊢; linarith
      rw [hc]; push_cast
      linear_combination hsc + h3 - 2 * Real.sqrt 3 * hsin - Real.cos (B.tau1 (h + 1)) * h3
    rw [hval]; nlinarith
  nlinarith [dist_nonneg (x := latPt (B.pPt (L : Int)) (B.eVec L) ((h : Int) - (L : Int), 2)) (y := B.qPt (h + 1))]

end FlatRunProps

/-! ## Section 2: Lemma 3.1 (Super-Lemma 3.5 — Unconditional `ext(t_i) ≤ 2`) -/

/-- **Lemma 3.1 (Super-Lemma 3.5 — Unconditional Cap on Every `t_i`):**
For every defined `t_i` (`1 ≤ i ≤ 4`, `B.hOpt ≠ some i`),
`|(unitNbs M.X (B.tPt i)) \ {B.qPt i, B.qPt (i + 1), B.rPt i, B.sPt (i + 1)}| ≤ 2`! -/
theorem lemma_3_1_tPt_ext_le_two {M : MinimalCounterexample} (B : StripBreakData M)
    {i : Nat} (h1 : 1 ≤ i) (h4 : i ≤ 4) (hnb : B.hOpt ≠ some i) :
    (unitNbs M.X (B.tPt i) \ {B.qPt i, B.qPt (i + 1), B.rPt i, B.sPt (i + 1)}).card ≤ 2 := by
  classical
  have ht_dists := tPt_dists B.A (by omega : i ≤ 6)
  have ht_q0 : dist (B.tPt i) (B.qPt i) = 1 := by rw [dist_comm]; exact ht_dists.1
  have ht_q1 : dist (B.tPt i) (B.qPt (i + 1)) = 1 := by rw [dist_comm]; exact ht_dists.2
  -- Frame centered at `t_i` with x-axis along `e0 := q_{i+1} - t_i`:
  set e0 : Plane := B.qPt (i + 1) - B.tPt i
  have he0 : e0 0 ^ 2 + e0 1 ^ 2 = 1 := by
    have hsq := plane_dist_sq (B.qPt (i + 1)) (B.tPt i)
    rw [dist_comm, ht_q1] at hsq; simpa [e0, PiLp.sub_apply] using hsq.symm
  have he1 := eVec_unit B.A (by omega : i + 1 ≤ 7)
  -- Express `q_{i+1} - t_i` and `q_i - t_i` in frame `(p_{i+1}, e_{i+1})`:
  have hrot_q1 : rotBack (B.eVec (i + 1)) (B.qPt (i + 1) - B.tPt i) =
      polarVec (B.tau1 (i + 1) + 5 * Real.pi / 3) := by
    have h := toFrame_qPt_succ_sub_tPt B.A (k := i + 1) (j := i) (by omega) (by omega)
    rw [toFrame_sub] at h
    have hd : phiCum B.A (i + 1) - phiCum B.A i = B.tau1 (i + 1) := by
      change phiCum B.A (i + 1) - phiCum B.A i = tau1 B.A (i + 1); rw [phiCum_succ B.A i]; ring
    rw [hd] at h
    rw [h, ← polarVec_add_two_pi]; congr 1; ring
  have hrot_q0 : rotBack (B.eVec (i + 1)) (B.qPt i - B.tPt i) = polarVec (4 * Real.pi / 3) := by
    have ht := toFrame_tPt_eq B.A (k := i + 1) (j := i) (by omega) (by omega)
    have hsub : toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt i) -
        toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.tPt i) =
        -(polarVec (Real.pi / 3)) := by
      change toFrame _ _ (StripBreak.qPt B.A i) - toFrame _ _ (StripBreak.tPt B.A i) = _
      rw [ht, sub_self, zero_add]; abel
    rw [toFrame_sub, polarVec_neg] at hsub
    rw [hsub]; congr 1; ring
  -- Exact CCW angle around `t_i` from `q_{i+1}` to `q_i` is `5π/3 - τ_{i+1}`:
  have hu_q1 : (dirVec (B.tPt i) (B.qPt (i + 1))) 0 ^ 2 + (dirVec (B.tPt i) (B.qPt (i + 1))) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [ht_q1]; norm_num))
  have hu_q0 : (dirVec (B.tPt i) (B.qPt i)) 0 ^ 2 + (dirVec (B.tPt i) (B.qPt i)) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [ht_q0]; norm_num))
  have hccw_q1_q0 : ccwAngle (dirVec (B.tPt i) (B.qPt (i + 1))) (dirVec (B.tPt i) (B.qPt i)) =
      5 * Real.pi / 3 - B.tau1 (i + 1) := by
    rw [← ccwAngle_rotBack he1 hu_q1 hu_q0, dirVec_of_dist_one ht_q1, dirVec_of_dist_one ht_q0,
        hrot_q1, hrot_q0]
    have h2pi : polarVec (4 * Real.pi / 3) = polarVec (4 * Real.pi / 3 + 2 * Real.pi) :=
      (polarVec_add_two_pi _).symm
    rw [h2pi, ccwAngle_polarVec_eq]
    · ring
    · linarith [tau1_lt B.A (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ 7), Real.pi_pos]
    · linarith [tau1_nonneg B.A (i + 1), Real.pi_pos]
  -- Exact CCW angles around `q_i` (`t_i → r_i`) and `q_{i+1}` (`s_{i+1} → t_i`):
  have hnonbrk := B.nonbreak_eq_tPt h1 h4 hnb
  have ht_ang := qOutAngle_tPt B.A h1 h4
  have hbd_ri := B.qOutAngle_r_bounds h1 (by omega)
  have hbd_sp := B.qOutAngle_s_bounds (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ 5)
  have hccw_qi_t_r : ccwAngle (dirVec (B.qPt i) (B.tPt i)) (dirVec (B.qPt i) (B.rPt i)) ≤
      Real.pi / 3 + B.tau1 i + B.tau1 (i + 1) := by
    have hq_p1 : dist (B.qPt i) (B.pPt (((i + 1 : Nat) : Int))) = 1 := by
      rw [dist_comm]; exact (qPt_dists B.A (by omega)).2
    have hp1u := dirVec_unit (dist_ne_zero.mp (by rw [hq_p1]; norm_num))
    have htu := dirVec_unit (dist_ne_zero.mp (by rw [ht_dists.1]; norm_num))
    have hru := dirVec_unit (dist_ne_zero.mp (by rw [B.rPt_dist h1 (by omega)]; norm_num))
    have hle : qOutAngle B.A i (B.tPt i) ≤ qOutAngle B.A i (B.rPt i) := by
      have hg := B.outAngle_gap ⟨i - 1, by omega⟩
      rw [show i - 1 + 1 = i by omega] at hg
      rw [← B.sPt_eq h1 (by omega), ← B.rPt_eq h1 (by omega), hnonbrk.1] at hg
      linarith [Real.pi_pos]
    have hadd := ccwAngle_add hp1u htu hru hle
    change qOutAngle B.A i (B.tPt i) + ccwAngle (dirVec (B.qPt i) (B.tPt i)) (dirVec (B.qPt i) (B.rPt i)) =
        qOutAngle B.A i (B.rPt i) at hadd
    rw [ht_ang.1] at hadd; change _ ≤ Real.pi / 3 + tau1 B.A i + tau1 B.A (i + 1); linarith [hbd_ri.2]
  have hccw_qp_s_t : ccwAngle (dirVec (B.qPt (i + 1)) (B.sPt (i + 1))) (dirVec (B.qPt (i + 1)) (B.tPt i)) ≤
      Real.pi / 3 + B.tau1 (i + 1) + B.tau1 (i + 2) := by
    have hq_p2 : dist (B.qPt (i + 1)) (B.pPt (((i + 1 + 1 : Nat) : Int))) = 1 := by
      rw [dist_comm]; exact (qPt_dists B.A (by omega : i + 1 ≤ 7)).2
    have hp2u := dirVec_unit (dist_ne_zero.mp (by rw [hq_p2]; norm_num))
    have hsu := dirVec_unit (dist_ne_zero.mp (by rw [B.sPt_dist (i := i + 1) (by omega) (by omega)]; norm_num))
    have htu := dirVec_unit (dist_ne_zero.mp (by rw [ht_dists.2]; norm_num))
    have hle : qOutAngle B.A (i + 1) (B.sPt (i + 1)) ≤ qOutAngle B.A (i + 1) (B.tPt i) := by
      have hidx : (⟨i, by omega⟩ : Fin 5) = ⟨i + 1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hs' : B.sPt (i + 1) = B.sFin ⟨i, by omega⟩ := by rw [B.sPt_eq (i := i + 1) (by omega) (by omega), ← hidx]
      have hr' : B.rPt (i + 1) = B.rFin ⟨i, by omega⟩ := by rw [B.rPt_eq (i := i + 1) (by omega) (by omega), ← hidx]
      have hg2 := B.outAngle_gap ⟨i, by omega⟩
      dsimp only at hg2
      rw [← hs', ← hr', hnonbrk.2] at hg2
      linarith [Real.pi_pos]
    have hadd := ccwAngle_add hp2u hsu htu hle
    change qOutAngle B.A (i + 1) (B.sPt (i + 1)) +
        ccwAngle (dirVec (B.qPt (i + 1)) (B.sPt (i + 1))) (dirVec (B.qPt (i + 1)) (B.tPt i)) =
        qOutAngle B.A (i + 1) (B.tPt i) at hadd
    rw [ht_ang.2] at hadd; change _ ≤ Real.pi / 3 + tau1 B.A (i + 1) + tau1 B.A (i + 2); linarith [hbd_sp.1]
  -- Now map `E := unitNbs M.X (B.tPt i) \ {q_i, q_{i+1}, r_i, s_{i+1}}` via `w ↦ rotBack e0 (w - t_i)` and apply `lemma_3_1_extra_neighbors_le_two`!
  set E : Finset Plane := unitNbs M.X (B.tPt i) \ {B.qPt i, B.qPt (i + 1), B.rPt i, B.sPt (i + 1)}
  let f : Plane → Plane := fun w => rotBack e0 (w - B.tPt i)
  have hf_inj : Function.Injective f := fun x y hxy => by
    have h1' := congrArg (rotFromX e0) hxy
    dsimp only [f] at h1'
    rw [rotFromX_rotBack he0, rotFromX_rotBack he0] at h1'
    exact sub_left_inj.mp h1'
  have hcard_eq : (E.image f).card = E.card := Finset.card_image_of_injective E hf_inj
  rw [← hcard_eq]
  -- Apply `lemma_3_1_extra_neighbors_le_two` centered at `0`!
  refine lemma_3_1_extra_neighbors_le_two (v := !₂[(0 : ℝ), 0]) (E := E.image f)
    (a := Real.pi / 3 - B.tau1 (i + 1) - B.tau1 (i + 2))
    (b := 4 * Real.pi / 3 + B.tau1 i) ?_ ?_ ?_ ?_
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    have htw : dist (B.tPt i) w = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
    change dist (rotBack e0 (w - B.tPt i)) !₂[(0 : ℝ), 0] = 1
    have h0 : !₂[(0 : ℝ), 0] = rotBack e0 (B.tPt i - B.tPt i) := by
      rw [sub_self]; ext c; fin_cases c <;> simp [rotBack]
    rw [h0, rotBack_dist he0, dist_sub_right, dist_comm, htw]
  · intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hxy : x ≠ y := fun h => huv (by rw [h])
    change 1 ≤ dist (rotBack e0 (x - B.tPt i)) (rotBack e0 (y - B.tPt i))
    rw [rotBack_dist he0, dist_sub_right]
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1 hxy
  · have hsum_lt : B.tau1 i + B.tau1 (i + 1) + B.tau1 (i + 2) < Real.pi / 3 := by
      have hi_eq : (i - 1) + 1 = i := by omega
      have ha := phiCum_succ B.A (i - 1); rw [hi_eq] at ha
      have hb := phiCum_succ B.A i
      have hc := phiCum_succ B.A (i + 1)
      change tau1 B.A i + tau1 B.A (i + 1) + tau1 B.A (i + 2) < Real.pi / 3
      linarith [phiCum_nonneg B.A (i - 1), phiCum_lt B.A (by omega : i + 2 ≤ 7)]
    linarith
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    have hw_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1
    have hwX : w ∈ M.X := hw_nb.1
    have htw : dist (B.tPt i) w = 1 := hw_nb.2
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨hne_q0, hne_q1, hne_ri, hne_sp⟩
    have hw_q0 : 1 ≤ dist w (B.qPt i) := M.hX hwX (qPt_mem B.A (by omega)) hne_q0
    have hw_q1 : 1 ≤ dist w (B.qPt (i + 1)) := M.hX hwX (qPt_mem B.A (by omega)) hne_q1
    have hw_ri : 1 ≤ dist w (B.rPt i) := M.hX hwX (B.rPt_mem h1 (by omega)) hne_ri
    have hw_sp : 1 ≤ dist w (B.sPt (i + 1)) := M.hX hwX (B.sPt_mem (by omega) (by omega)) hne_sp
    have hwu : (w - B.tPt i) 0 ^ 2 + (w - B.tPt i) 1 ^ 2 = 1 := by
      have hsq := plane_dist_sq w (B.tPt i); rw [dist_comm, htw] at hsq
      simpa [PiLp.sub_apply] using hsq.symm
    have hsub0 : f w - !₂[(0 : ℝ), 0] = f w := by ext c; fin_cases c <;> simp
    rw [hsub0]
    have hang_eq : unitAngle (f w) = ccwAngle (dirVec (B.tPt i) (B.qPt (i + 1))) (dirVec (B.tPt i) w) := by
      dsimp only [f]
      rw [unitAngle_rotBack he0 hwu, dirVec_of_dist_one ht_q1, dirVec_of_dist_one htw]
    rw [hang_eq]
    -- Lower bound: Directed Lemma A.2 on `(t_i, q_{i+1})` with `(w, s_{i+1})`!
    have hlo : 2 * Real.pi / 3 - B.tau1 (i + 1) - B.tau1 (i + 2) ≤
        ccwAngle (dirVec (B.tPt i) (B.qPt (i + 1))) (dirVec (B.tPt i) w) := by
      have hsp_t : 1 ≤ dist (B.sPt (i + 1)) (B.tPt i) := by
        rw [← hnonbrk.2]; exact M.hX (B.sPt_mem (by omega) (by omega)) (B.rPt_mem (by omega) (by omega))
          (B.sPt_ne_rPt (by omega) (by omega))
      have hA2 := directed_lemma_A_2_plane ht_q1 htw (B.sPt_dist (by omega) (by omega))
        hw_q1 hsp_t hw_sp
      linarith
    -- Upper bound: Directed Lemma A.2 on `(q_i, t_i)` with `(r_i, w)`!
    have hhi : ccwAngle (dirVec (B.tPt i) (B.qPt (i + 1))) (dirVec (B.tPt i) w) ≤ Real.pi + B.tau1 i := by
      have hri_t : 1 ≤ dist (B.rPt i) (B.tPt i) := by
        rw [← hnonbrk.1]; exact M.hX (B.rPt_mem h1 (by omega)) (B.sPt_mem h1 (by omega))
          (B.sPt_ne_rPt h1 (by omega)).symm
      have hA2 := directed_lemma_A_2_plane ht_dists.1 (B.rPt_dist h1 (by omega)) htw
        hri_t hw_q0 (by rwa [dist_comm])
      -- Additivity around `t_i`: `ccw(q_{i+1}→w) + ccw(w→q_i) = ccw(q_{i+1}→q_i) = 5π/3 - τ_{i+1}`!
      have hbd_q1 := ccwAngle_unit_nb_bounds ht_q1 htw (by rwa [dist_comm])
      have hbd_q0 := ccwAngle_unit_nb_bounds htw ht_q0 hw_q0
      have hle_q : ccwAngle (dirVec (B.tPt i) (B.qPt (i + 1))) (dirVec (B.tPt i) w) ≤
          ccwAngle (dirVec (B.tPt i) (B.qPt (i + 1))) (dirVec (B.tPt i) (B.qPt i)) := by
        rw [hccw_q1_q0]
        by_contra hgt; push Not at hgt
        -- If `5π/3 - τ_{i+1} < ccw(q_{i+1}→w) ≤ 5π/3`, then `w` lies in the narrow inward sector `q_i → q_{i+1}` of width `π/3 + τ_{i+1} < 2π/3`, violating `≥ π/3` from both!
        have hu_w := dirVec_unit (dist_ne_zero.mp (by rw [htw]; norm_num))
        have hadd' := ccwAngle_add hu_q1 hu_q0 hu_w (le_of_lt (by rw [hccw_q1_q0]; exact hgt))
        have hbd_qw := ccwAngle_unit_nb_bounds ht_q0 htw (by rwa [dist_comm])
        rw [hccw_q1_q0] at hadd'
        linarith [hbd_q1.2, hbd_qw.1, tau1_lt B.A (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ 7)]
      have hu_w := dirVec_unit (dist_ne_zero.mp (by rw [htw]; norm_num))
      have hadd := ccwAngle_add hu_q1 hu_w hu_q0 hle_q
      rw [hccw_q1_q0] at hadd
      linarith
    constructor <;> linarith

/-! ## Section 3: Lemma 3.3 (`B-sep`, `Re-sep`, and `flatSepNonflat_sound`) -/

section BreakCoords
variable {M : MinimalCounterexample} (B : StripBreakData M)

/-- Normalized polar angle `θ_s` of `s_h - q_h` in frame `(q_h, e_h)` (`θ_s = qOutAngle h s_h - π/3`). -/
noncomputable def thetaS (h : Nat) : ℝ := qOutAngle B.A h (B.sPt h) - Real.pi / 3

/-- Normalized polar angle `θ_r` of `r_{h+1} - q_{h+1}` in frame `(q_h, e_h)`. -/
noncomputable def thetaR (h : Nat) : ℝ := qOutAngle B.A (h + 1) (B.rPt (h + 1)) - Real.pi / 3 - B.tau1 (h + 1)

/-- Strict angle bounds for `θ_s` and `θ_r` at any break `h ∈ {1..4}` (Lemma 3.2 Step 1). -/
lemma break_theta_bounds {h : Nat} (h1 : 1 ≤ h) (h4 : h ≤ 4) (hbrk : B.hOpt = some h) :
    Real.pi / 3 - B.tau1 (h + 1) < thetaS B h ∧ thetaS B h ≤ Real.pi / 3 + B.tau1 h ∧
    2 * Real.pi / 3 - B.tau1 (h + 1) - B.tau1 (h + 2) ≤ thetaR B h ∧ thetaR B h < 2 * Real.pi / 3 := by
  have hcross := B.break_strict_cross h1 h4 hbrk
  have hs_bd := B.qOutAngle_s_bounds h1 (by omega)
  have hr_bd := B.qOutAngle_r_bounds (by omega : 1 ≤ h + 1) (by omega : h + 1 ≤ 5)
  have hq_p1 : dist (B.qPt h) (B.pPt (((h + 1 : Nat) : Int))) = 1 := by
    rw [dist_comm]; exact (qPt_dists B.A (by omega)).2
  have hs_p1 : 1 ≤ dist (B.sPt h) (B.pPt (((h + 1 : Nat) : Int))) :=
    M.hX (B.sPt_mem h1 (by omega)) (pPt_mem B.A (by omega) (by omega))
      (Finset.mem_filter.mp (B.sPt_mem_outNbs h1 (by omega))).2.2.1
  have hqq : 1 ≤ dist (B.qPt (h + 1)) (B.qPt h) := by
    have hg := dist_q_prev_ge_one B.A (i := h + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hg; rwa [dist_comm]
  have hA2_s := directed_lemma_A_2_plane_strict hq_p1 (B.sPt_dist h1 (by omega))
    (qPt_dists B.A (by omega : h + 1 ≤ 7)).1 hs_p1 hqq hcross.1
  have hang := ccwAngle_p_q_qprev B.A (i := h + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hang
  rw [hang] at hA2_s
  have hθs_gt : Real.pi / 3 - B.tau1 (h + 1) < thetaS B h := by
    unfold thetaS; change Real.pi / 3 - tau1 B.A (h + 1) < qOutAngle B.A h (B.sPt h) - Real.pi / 3
    change Real.pi < qOutAngle B.A h (B.sPt h) + (Real.pi / 3 + tau1 B.A (h + 1)) at hA2_s
    linarith
  have hp1_q1 : dist (B.pPt (((h + 1 : Nat) : Int))) (B.qPt (h + 1)) = 1 :=
    (qPt_dists B.A (by omega : h + 1 ≤ 7)).1
  have hr_p1 : 1 ≤ dist (B.rPt (h + 1)) (B.pPt (((h + 1 : Nat) : Int))) :=
    M.hX (B.rPt_mem (by omega) (by omega)) (pPt_mem B.A (by omega) (by omega))
      (Finset.mem_filter.mp (B.rPt_mem_outNbs (by omega) (by omega))).2.1
  have hA2_r := directed_lemma_A_2_plane_strict hp1_q1 (qPt_dists B.A (by omega : h ≤ 7)).2
    (B.rPt_dist (by omega) (by omega)) (by rwa [dist_comm]) hr_p1 (by rw [dist_comm]; exact hcross.2)
  rw [hang] at hA2_r
  have hu_p2 := dirVec_unit (dist_ne_zero.mp (by rw [dist_comm, (qPt_dists B.A (by omega : h + 1 ≤ 7)).2]; norm_num))
  have hu_r := dirVec_unit (dist_ne_zero.mp (by rw [B.rPt_dist (i := h + 1) (by omega) (by omega)]; norm_num))
  have hu_p1 := dirVec_unit (dist_ne_zero.mp (by rw [dist_comm, hp1_q1]; norm_num))
  have hr_p2 : 1 ≤ dist (B.rPt (h + 1)) (B.pPt (((h + 1 + 1 : Nat) : Int))) :=
    M.hX (B.rPt_mem (by omega) (by omega)) (pPt_mem B.A (by omega) (by omega))
      (Finset.mem_filter.mp (B.rPt_mem_outNbs (by omega) (by omega))).2.2.1
  have hbd_p2 := ccwAngle_unit_nb_bounds (by rw [dist_comm]; exact (qPt_dists B.A (by omega : h + 1 ≤ 7)).2)
    (B.rPt_dist (by omega) (by omega)) (by rwa [dist_comm])
  have hle_r : ccwAngle (dirVec (B.qPt (h + 1)) (B.pPt (((h + 1 + 1 : Nat) : Int)))) (dirVec (B.qPt (h + 1)) (B.rPt (h + 1))) ≤
      ccwAngle (dirVec (B.qPt (h + 1)) (B.pPt (((h + 1 + 1 : Nat) : Int)))) (dirVec (B.qPt (h + 1)) (B.pPt (((h + 1 : Nat) : Int)))) := by
    rw [ccwAngle_q_pnext_p B.A (by omega : h + 1 ≤ 7)]; exact hbd_p2.2
  have hadd_r := ccwAngle_add hu_p2 hu_r hu_p1 hle_r
  rw [ccwAngle_q_pnext_p B.A (by omega : h + 1 ≤ 7)] at hadd_r
  have hθr_lt : thetaR B h < 2 * Real.pi / 3 := by
    unfold thetaR
    change qOutAngle B.A (h + 1) (B.rPt (h + 1)) - Real.pi / 3 - tau1 B.A (h + 1) < 2 * Real.pi / 3
    change qOutAngle B.A (h + 1) (B.rPt (h + 1)) + _ = 5 * Real.pi / 3 at hadd_r
    linarith
  exact ⟨hθs_gt, by unfold thetaS; linarith [hs_bd.2], by unfold thetaR; linarith [hr_bd.1], hθr_lt⟩

/-- Exact coordinates of `s_h` in frame `(p_k, e_k)` (`k ≤ 7`):
`toFrame (p_k) (e_k) s_h = toFrame (p_k) (e_k) q_h + polarVec (φ_k - φ_h + θ_s)`. -/
lemma toFrame_sPt_eq {k h : Nat} (hk : k ≤ 7) (h1 : 1 ≤ h) (h5 : h ≤ 5) :
    toFrame (B.pPt (k : Int)) (B.eVec k) (B.sPt h) =
      toFrame (B.pPt (k : Int)) (B.eVec k) (B.qPt h) + polarVec (phiCum B.A k - phiCum B.A h + thetaS B h) := by
  have hek := eVec_unit B.A hk
  have hq_p1 : dist (B.qPt h) (B.pPt (((h + 1 : Nat) : Int))) = 1 := by
    rw [dist_comm]; exact (qPt_dists B.A (by omega)).2
  have hqs := B.sPt_dist h1 h5
  have hu_p1 := dirVec_unit (dist_ne_zero.mp (by rw [hq_p1]; norm_num))
  have hu_s := dirVec_unit (dist_ne_zero.mp (by rw [hqs]; norm_num))
  have hsub_p1 := toFrame_pPt_succ_sub_qPt B.A (k := k) (j := h) hk (by omega)
  have hu_diff : (toFrame (B.pPt (k : Int)) (B.eVec k) (B.sPt h) -
      toFrame (B.pPt (k : Int)) (B.eVec k) (B.qPt h)) 0 ^ 2 +
      (toFrame (B.pPt (k : Int)) (B.eVec k) (B.sPt h) -
      toFrame (B.pPt (k : Int)) (B.eVec k) (B.qPt h)) 1 ^ 2 = 1 := by
    rw [toFrame_sub, ← dirVec_of_dist_one hqs]; exact rotBack_unit hek hu_s
  have hccw : ccwAngle (polarVec (phiCum B.A k - phiCum B.A h - Real.pi / 3))
      (toFrame (B.pPt (k : Int)) (B.eVec k) (B.sPt h) - toFrame (B.pPt (k : Int)) (B.eVec k) (B.qPt h)) =
      qOutAngle B.A h (B.sPt h) := by
    rw [← hsub_p1, toFrame_sub, toFrame_sub, ← dirVec_of_dist_one hq_p1, ← dirVec_of_dist_one hqs,
        ccwAngle_rotBack hek hu_p1 hu_s]; rfl
  have hdiff := unit_eq_polarVec_add_ccwAngle (α := phiCum B.A k - phiCum B.A h - Real.pi / 3) hu_diff
  rw [hccw] at hdiff
  have hsum : toFrame (B.pPt (k : Int)) (B.eVec k) (B.sPt h) =
      toFrame (B.pPt (k : Int)) (B.eVec k) (B.qPt h) +
      (toFrame (B.pPt (k : Int)) (B.eVec k) (B.sPt h) - toFrame (B.pPt (k : Int)) (B.eVec k) (B.qPt h)) := by abel
  rw [hsum, hdiff]; congr 2; unfold thetaS; ring

/-- Exact coordinates of `r_{h+1}` in frame `(p_k, e_k)` (`k ≤ 7`):
`toFrame (p_k) (e_k) r_{h+1} = toFrame (p_k) (e_k) q_{h+1} + polarVec (φ_k - φ_h + θ_r)`. -/
lemma toFrame_rPt_succ_eq {k h : Nat} (hk : k ≤ 7) (h1 : 1 ≤ h) (h4 : h ≤ 4) :
    toFrame (B.pPt (k : Int)) (B.eVec k) (B.rPt (h + 1)) =
      toFrame (B.pPt (k : Int)) (B.eVec k) (B.qPt (h + 1)) + polarVec (phiCum B.A k - phiCum B.A h + thetaR B h) := by
  have hek := eVec_unit B.A hk
  have hq_p2 : dist (B.qPt (h + 1)) (B.pPt (((h + 1 + 1 : Nat) : Int))) = 1 := by
    rw [dist_comm]; exact (qPt_dists B.A (by omega : h + 1 ≤ 7)).2
  have hqr := B.rPt_dist (by omega) (by omega : h + 1 ≤ 5)
  have hu_p2 := dirVec_unit (dist_ne_zero.mp (by rw [hq_p2]; norm_num))
  have hu_r := dirVec_unit (dist_ne_zero.mp (by rw [hqr]; norm_num))
  have hsub_p2 := toFrame_pPt_succ_sub_qPt B.A (k := k) (j := h + 1) hk (by omega)
  have hu_diff : (toFrame (B.pPt (k : Int)) (B.eVec k) (B.rPt (h + 1)) -
      toFrame (B.pPt (k : Int)) (B.eVec k) (B.qPt (h + 1))) 0 ^ 2 +
      (toFrame (B.pPt (k : Int)) (B.eVec k) (B.rPt (h + 1)) -
      toFrame (B.pPt (k : Int)) (B.eVec k) (B.qPt (h + 1))) 1 ^ 2 = 1 := by
    rw [toFrame_sub, ← dirVec_of_dist_one hqr]; exact rotBack_unit hek hu_r
  have hccw : ccwAngle (polarVec (phiCum B.A k - phiCum B.A (h + 1) - Real.pi / 3))
      (toFrame (B.pPt (k : Int)) (B.eVec k) (B.rPt (h + 1)) - toFrame (B.pPt (k : Int)) (B.eVec k) (B.qPt (h + 1))) =
      qOutAngle B.A (h + 1) (B.rPt (h + 1)) := by
    rw [← hsub_p2, toFrame_sub, toFrame_sub, ← dirVec_of_dist_one hq_p2, ← dirVec_of_dist_one hqr,
        ccwAngle_rotBack hek hu_p2 hu_r]; rfl
  have hdiff := unit_eq_polarVec_add_ccwAngle (α := phiCum B.A k - phiCum B.A (h + 1) - Real.pi / 3) hu_diff
  rw [hccw] at hdiff
  have hsum : toFrame (B.pPt (k : Int)) (B.eVec k) (B.rPt (h + 1)) =
      toFrame (B.pPt (k : Int)) (B.eVec k) (B.qPt (h + 1)) +
      (toFrame (B.pPt (k : Int)) (B.eVec k) (B.rPt (h + 1)) - toFrame (B.pPt (k : Int)) (B.eVec k) (B.qPt (h + 1))) := by abel
  rw [hsum, hdiff]; congr 2; unfold thetaR
  change phiCum B.A k - phiCum B.A (h + 1) - Real.pi / 3 + qOutAngle B.A (h + 1) (B.rPt (h + 1)) =
      phiCum B.A k - phiCum B.A h + (qOutAngle B.A (h + 1) (B.rPt (h + 1)) - Real.pi / 3 - tau1 B.A (h + 1))
  rw [phiCum_succ B.A h]; ring

set_option maxHeartbeats 1600000 in
/-- Helper: `Re < 0` and `Im > 0` for `s_h` in frame `(p_{h+1}, e_{h+1})`, plus rotation bound for ALL `L ≥ h + 1`! -/
lemma re_im_sh_frame_hp1 {h : Nat} (h1 : 1 ≤ h) (h4 : h ≤ 4) (hbrk : B.hOpt = some h) :
    toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.sPt h) 0 < 0 ∧
    0 < toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.sPt h) 1 ∧
    ∀ L : Nat, h + 1 ≤ L → L ≤ 7 →
      toFrame (B.pPt (L : Int)) (B.eVec L) (B.sPt h) 0 < -((L - (h + 1) : Nat) : ℝ) / 2 := by
  have hθ := break_theta_bounds B h1 h4 hbrk
  have hτ1_pos : 0 < B.tau1 (h + 1) := (B.break_turn_sum h1 h4 hbrk).2
  have hsum_lt : B.tau1 h + B.tau1 (h + 1) < Real.pi / 3 := by
    have hhi : (h - 1) + 1 = h := by omega
    have ha := phiCum_succ B.A (h - 1); rw [hhi] at ha
    have hb := phiCum_succ B.A h
    change tau1 B.A h + tau1 B.A (h + 1) < Real.pi / 3
    linarith [phiCum_nonneg B.A (h - 1), phiCum_lt B.A (by omega : h + 1 ≤ 7)]
  have hcore := lemma_3_3_re_sep (τ_h := B.tau1 h) (τ_hp1 := B.tau1 (h + 1)) (τ_hp2 := B.tau1 (h + 2))
    (θ_s := thetaS B h) (tau1_nonneg B.A h) hτ1_pos (tau1_nonneg B.A (h + 2))
    hsum_lt (tau1_lt B.A (by omega) (by omega)) hθ.1 hθ.2.1
  -- Show `toFrame (p_{h+1}) (e_{h+1}) s_h` matches `lemma_3_3_re_sep`'s `s_h` identically!
  have hs_eq : toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.sPt h) =
      !₂[Real.cos (2 * Real.pi / 3 + B.tau1 (h + 1)) + Real.cos (thetaS B h + B.tau1 (h + 1)),
         Real.sin (2 * Real.pi / 3 + B.tau1 (h + 1)) + Real.sin (thetaS B h + B.tau1 (h + 1))] := by
    rw [toFrame_sPt_eq B (by omega) h1 (by omega)]
    have hq := toFrame_qPt_sub_pPt_succ B.A (k := h + 1) (j := h) (by omega) (by omega)
    rw [toFrame_self] at hq
    have hd : phiCum B.A (h + 1) - phiCum B.A h = B.tau1 (h + 1) := by
      change phiCum B.A (h + 1) - phiCum B.A h = tau1 B.A (h + 1); rw [phiCum_succ B.A h]; ring
    rw [hd] at hq ⊢
    have hq0 := plane_eq_0 hq; have hq1 := plane_eq_1 hq
    simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hq0 hq1
    ext c; fin_cases c
    · simp only [PiLp.add_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [hq0]; simp only [polarVec, Fin.isValue, Matrix.cons_val_zero]
      rw [add_comm (B.tau1 (h + 1)) (2 * Real.pi / 3), add_comm (B.tau1 (h + 1)) (thetaS B h)]
    · simp only [PiLp.add_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hq1]; simp only [polarVec, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [add_comm (B.tau1 (h + 1)) (2 * Real.pi / 3), add_comm (B.tau1 (h + 1)) (thetaS B h)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hs_eq]; exact hcore.1
  · rw [hs_eq]; exact hcore.2.1
  · intro L hL1 hL7
    have he1 := eVec_unit B.A (by omega : h + 1 ≤ 7)
    have heL := eVec_unit B.A hL7
    -- Decompose `toFrame (p_L) (e_L) s_h = rotBack e_L (s_h - p_{h+1}) - (toFrame (p_L) (e_L) p_L - toFrame (p_L) (e_L) p_{h+1})`!
    have hdecomp : toFrame (B.pPt (L : Int)) (B.eVec L) (B.sPt h) =
        rotBack (B.eVec L) (B.sPt h - B.pPt (((h + 1 : Nat) : Int))) -
        (toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (L : Int)) -
         toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (((h + 1 : Nat) : Int)))) := by
      rw [toFrame_sub]; unfold toFrame
      rw [show B.sPt h - B.pPt (L : Int) = (B.sPt h - B.pPt (((h + 1 : Nat) : Int))) -
          (B.pPt (L : Int) - B.pPt (((h + 1 : Nat) : Int))) by abel, rotBack_sub]
    have hrot_step : rotBack (B.eVec L) (B.sPt h - B.pPt (((h + 1 : Nat) : Int))) =
        rotFromX (polarVec (phiCum B.A L - phiCum B.A (h + 1)))
          (toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.sPt h)) := by
      rw [rotBack_via (e₂ := B.eVec (h + 1)) he1, rotBack_eVec_eq B.A hL7 (by omega)]; rfl
    have hΔ0 : 0 ≤ phiCum B.A L - phiCum B.A (h + 1) := by linarith [phiCum_mono B.A hL1]
    have hΔlt : phiCum B.A L - phiCum B.A (h + 1) < Real.pi / 3 := by
      linarith [phiCum_nonneg B.A (h + 1), phiCum_lt B.A hL7]
    have hrot_neg : (rotBack (B.eVec L) (B.sPt h - B.pPt (((h + 1 : Nat) : Int)))) 0 < 0 := by
      rw [hrot_step, hs_eq]
      change Real.cos (phiCum B.A L - phiCum B.A (h + 1)) * _ -
          Real.sin (phiCum B.A L - phiCum B.A (h + 1)) * _ < 0
      exact hcore.2.2.2.2 _ hΔ0 hΔlt
    have hp_diff : ((L - (h + 1) : Nat) : ℝ) / 2 ≤
        (toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (L : Int))) 0 -
        (toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (((h + 1 : Nat) : Int)))) 0 := by
      exact re_pPt_diff_gt_half_mul B.A hL7 hL1 (by omega)
    have h0 := plane_eq_0 hdecomp
    simp only [PiLp.sub_apply] at h0
    linarith

set_option maxHeartbeats 8000000 in
/-- Mirror helper: `Re > 0` and `Im > 0` for `r_{h+1}` in frame `(p_{h+1}, e_h)`, plus rotation bound for ALL `R ≤ h`! -/
lemma re_im_rhp1_frame_h {h : Nat} (h1 : 1 ≤ h) (h4 : h ≤ 4) (hbrk : B.hOpt = some h) :
    0 < toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec h) (B.rPt (h + 1)) 0 ∧
    0 < toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec h) (B.rPt (h + 1)) 1 ∧
    ∀ L R : Nat, IsFlatRun B L R → R ≤ h →
      ((R + 1 - L : Nat) : ℝ) + ((h - R : Nat) : ℝ) / 2 <
        toFrame (B.pPt (L : Int)) (B.eVec L) (B.rPt (h + 1)) 0 := by
  have hθ := break_theta_bounds B h1 h4 hbrk
  have hτ1_pos : 0 < B.tau1 (h + 1) := (B.break_turn_sum h1 h4 hbrk).2
  have hsum_lt : B.tau1 (h + 2) + B.tau1 (h + 1) < Real.pi / 3 := by
    have ha := phiCum_succ B.A h
    have hb := phiCum_succ B.A (h + 1)
    change tau1 B.A (h + 2) + tau1 B.A (h + 1) < Real.pi / 3
    linarith [phiCum_nonneg B.A h, phiCum_lt B.A (by omega : h + 2 ≤ 7)]
  have hcore := lemma_3_3_re_sep (τ_h := B.tau1 (h + 2)) (τ_hp1 := B.tau1 (h + 1)) (τ_hp2 := B.tau1 h)
    (θ_s := (Real.pi - thetaR B h - B.tau1 (h + 1))) (tau1_nonneg B.A (h + 2)) hτ1_pos (tau1_nonneg B.A h)
    hsum_lt (tau1_lt B.A h1 (by omega)) (by linarith [hθ.2.2.2])
    (by linarith [hθ.2.2.1])
  -- Compute `reflectX (toFrame (p_{h+1}) (e_h) r_{h+1})` = `lemma_3_3_re_sep`'s `s_h`!
  -- Compute `reflectX (toFrame (p_{h+1}) (e_h) r_{h+1})` = `lemma_3_3_re_sep`'s `s_h`!
  have hr_eq : reflectX (toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec h) (B.rPt (h + 1))) =
      polarVec (2 * Real.pi / 3 + B.tau1 (h + 1)) + polarVec (Real.pi - thetaR B h) := by
    have hshift : toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec h) (B.rPt (h + 1)) =
        toFrame (B.pPt (h : Int)) (B.eVec h) (B.rPt (h + 1)) -
        toFrame (B.pPt (h : Int)) (B.eVec h) (B.pPt (((h + 1 : Nat) : Int))) := by
      rw [toFrame_sub]; rfl
    rw [hshift, toFrame_rPt_succ_eq B (by omega) h1 h4, sub_self, zero_add]
    have hq := toFrame_qPt_eq B.A (k := h) (j := h + 1) (by omega) (by omega)
    have hd : phiCum B.A h - phiCum B.A (h + 1) = -(B.tau1 (h + 1)) := by
      change phiCum B.A h - phiCum B.A (h + 1) = -tau1 B.A (h + 1); rw [phiCum_succ B.A h]; ring
    rw [hd] at hq
    have hqsub : toFrame (B.pPt (h : Int)) (B.eVec h) (B.qPt (h + 1)) + polarVec (thetaR B h) -
        toFrame (B.pPt (h : Int)) (B.eVec h) (B.pPt (((h + 1 : Nat) : Int))) =
        polarVec (Real.pi / 3 - B.tau1 (h + 1)) + polarVec (thetaR B h) := by
      change toFrame _ _ (StripBreak.qPt B.A (h + 1)) + _ - _ = _
      rw [hq]; have : -(B.tau1 (h + 1)) + Real.pi / 3 = Real.pi / 3 - B.tau1 (h + 1) := by ring
      rw [this]; abel
    rw [hqsub, reflectX_add, reflectX_polarVec, reflectX_polarVec]
    congr 1
    rw [show Real.pi - (Real.pi / 3 - B.tau1 (h + 1)) = 2 * Real.pi / 3 + B.tau1 (h + 1) by ring]
  have hcos_red : (Real.pi - thetaR B h - B.tau1 (h + 1)) + B.tau1 (h + 1) = Real.pi - thetaR B h := by ring
  have hcore1 : Real.cos (2 * Real.pi / 3 + B.tau1 (h + 1)) + Real.cos (Real.pi - thetaR B h) < 0 := by
    simpa [hcos_red] using hcore.1
  have hcore2 : 0 < Real.sin (2 * Real.pi / 3 + B.tau1 (h + 1)) + Real.sin (Real.pi - thetaR B h) := by
    simpa [hcos_red] using hcore.2.1
  have hre_pos : 0 < toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec h) (B.rPt (h + 1)) 0 := by
    have h0 := plane_eq_0 hr_eq
    simp only [PiLp.add_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at h0
    change -(toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec h) (B.rPt (h + 1)) 0) =
        Real.cos (2 * Real.pi / 3 + B.tau1 (h + 1)) + Real.cos (Real.pi - thetaR B h) at h0
    linarith
  have him_pos : 0 < toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec h) (B.rPt (h + 1)) 1 := by
    have h1' := plane_eq_1 hr_eq
    simp only [PiLp.add_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h1'
    change toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec h) (B.rPt (h + 1)) 1 =
        Real.sin (2 * Real.pi / 3 + B.tau1 (h + 1)) + Real.sin (Real.pi - thetaR B h) at h1'
    linarith

  refine ⟨hre_pos, him_pos, ?_⟩
  intro L R hfr hRh
  have hLR := hfr.1; have hR7 := hfr.2.1
  have heh := eVec_unit B.A (by omega : h ≤ 7)
  have heL := eVec_unit B.A (by omega : L ≤ 7)
  have heR_eq : B.eVec L = B.eVec R := (isFlatRun_eVec_eq B hfr (le_of_lt hfr.1) (le_refl R)).symm
  -- Decompose `toFrame (p_L) (e_L) r_{h+1} = toFrame (p_L) (e_L) p_{R+1} + (toFrame (p_L) (e_L) p_{h+1} - toFrame (p_L) (e_L) p_{R+1}) + rotBack e_L (r_{h+1} - p_{h+1})`!
  have hdecomp : toFrame (B.pPt (L : Int)) (B.eVec L) (B.rPt (h + 1)) =
      toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (((R + 1 : Nat) : Int))) +
      (toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (((h + 1 : Nat) : Int))) -
       toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (((R + 1 : Nat) : Int)))) +
      rotBack (B.eVec L) (B.rPt (h + 1) - B.pPt (((h + 1 : Nat) : Int))) := by
    rw [toFrame_sub]; unfold toFrame
    rw [← rotBack_add, ← rotBack_add]; congr 1; abel
  have hrot_step : rotBack (B.eVec L) (B.rPt (h + 1) - B.pPt (((h + 1 : Nat) : Int))) =
      rotFromX (polarVec (phiCum B.A L - phiCum B.A h))
        (toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec h) (B.rPt (h + 1))) := by
    rw [rotBack_via (e₂ := B.eVec h) heh, rotBack_eVec_eq B.A (by omega) (by omega)]; rfl
  set Δ := phiCum B.A h - phiCum B.A L
  have hΔ0 : 0 ≤ Δ := by dsimp only [Δ]; linarith [phiCum_mono B.A (show L ≤ h by omega)]
  have hΔlt : Δ < Real.pi / 3 := by
    dsimp only [Δ]; linarith [phiCum_nonneg B.A L, phiCum_lt B.A (by omega : h ≤ 7)]
  have hrot_pos : 0 < (rotBack (B.eVec L) (B.rPt (h + 1) - B.pPt (((h + 1 : Nat) : Int)))) 0 := by
    rw [hrot_step]
    have hcosΔ : 0 < Real.cos Δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsinΔ : 0 ≤ Real.sin Δ := Real.sin_nonneg_of_mem_Icc ⟨hΔ0, by linarith [Real.pi_pos]⟩
    change 0 < Real.cos (phiCum B.A L - phiCum B.A h) *
        toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec h) (B.rPt (h + 1)) 0 -
        Real.sin (phiCum B.A L - phiCum B.A h) *
        toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec h) (B.rPt (h + 1)) 1
    have hneg : phiCum B.A L - phiCum B.A h = -Δ := by dsimp only [Δ]; ring
    rw [hneg, Real.cos_neg, Real.sin_neg]
    nlinarith
  have hpR := isFlatRun_toFrame_pPt B hfr (k := R + 1) (by omega) (le_refl (R + 1))
  have hp_diff : ((h - R : Nat) : ℝ) / 2 ≤
      (toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (((h + 1 : Nat) : Int))) -
       toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (((R + 1 : Nat) : Int)))) 0 := by
    have hp' := re_pPt_diff_gt_half_mul B.A (k := L) (a := R + 1) (b := h + 1) (by omega) (by omega) (by omega)
    simpa [show h + 1 - (R + 1) = h - R by omega] using hp'
  have h0 := plane_eq_0 hdecomp
  simp only [PiLp.add_apply] at h0
  have hpR0 := plane_eq_0 hpR
  simp only [Fin.isValue, Matrix.cons_val_zero] at hpR0
  linarith

/-- **Lemma 3.3 (`Re-sep` for `s_h`, matching `reSepOne` in `Lower5_19_Cert.lean` 1-to-1):** -/
theorem re_sep_sh {h L R : Nat} (h1 : 1 ≤ h) (h4 : h ≤ 4) (hbrk : B.hOpt = some h)
    (hfr : IsFlatRun B L R) (c : Int × Int)
    (hcond : (L = h + 1 ∧ 2 ≤ twoRe c) ∨ (h + 1 < L ∧ 5 - ((L : Int) - (h : Int)) ≤ twoRe c)) :
    1 < dist (latPt (B.pPt (L : Int)) (B.eVec L) c) (B.sPt h) := by
  have hLR := hfr.1; have hR7 := hfr.2.1
  have heL := eVec_unit B.A (by omega : L ≤ 7)
  rw [← toFrame_dist (o := B.pPt (L : Int)) heL]
  apply plane_dist_gt_one_of_coord0_rev
  rw [toFrame_latPt heL]
  have hre_lat : (!₂[(c.1 : ℝ) + (c.2 : ℝ) / 2, (c.2 : ℝ) * (Real.sqrt 3 / 2)] : Plane) 0 = (twoRe c : ℝ) / 2 := by
    change (c.1 : ℝ) + (c.2 : ℝ) / 2 = ((2 * c.1 + c.2 : Int) : ℝ) / 2; push_cast; ring
  rw [hre_lat]
  rcases hcond with ⟨rfl, hc⟩ | ⟨hgt, hc⟩
  · have hs := (re_im_sh_frame_hp1 B h1 h4 hbrk).1
    have hcR : (2 : ℝ) ≤ (twoRe c : ℝ) := by exact_mod_cast hc
    linarith
  · have hs := (re_im_sh_frame_hp1 B h1 h4 hbrk).2.2 L (by omega) (by omega)
    have hcR : (5 : ℝ) - ((L : ℝ) - (h : ℝ)) ≤ (twoRe c : ℝ) := by exact_mod_cast hc
    have hsub : ((L - (h + 1) : Nat) : ℝ) = (L : ℝ) - (h : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub] at hs
    linarith

/-- **Lemma 3.3 (`Re-sep` for `r_{h+1}`, matching `reSepOne` in `Lower5_19_Cert.lean` 1-to-1):** -/
theorem re_sep_rhp1 {h L R : Nat} (h1 : 1 ≤ h) (h4 : h ≤ 4) (hbrk : B.hOpt = some h)
    (hfr : IsFlatRun B L R) (c : Int × Int)
    (hcond : (R = h ∧ twoRe c ≤ 2 * ((R : Int) - (L : Int))) ∨
      (R < h ∧ 3 ≤ 2 * ((R : Int) - (L : Int)) + ((h : Int) + 1 - (R : Int)) - twoRe c)) :
    1 < dist (latPt (B.pPt (L : Int)) (B.eVec L) c) (B.rPt (h + 1)) := by
  have hLR := hfr.1; have hR7 := hfr.2.1
  have heL := eVec_unit B.A (by omega : L ≤ 7)
  rw [← toFrame_dist (o := B.pPt (L : Int)) heL]
  apply plane_dist_gt_one_of_coord0
  rw [toFrame_latPt heL]
  have hre_lat : (!₂[(c.1 : ℝ) + (c.2 : ℝ) / 2, (c.2 : ℝ) * (Real.sqrt 3 / 2)] : Plane) 0 = (twoRe c : ℝ) / 2 := by
    change (c.1 : ℝ) + (c.2 : ℝ) / 2 = ((2 * c.1 + c.2 : Int) : ℝ) / 2; push_cast; ring
  rw [hre_lat]
  rcases hcond with ⟨rfl, hc⟩ | ⟨hlt, hc⟩
  · have hr := (re_im_rhp1_frame_h B h1 h4 hbrk).2.2 L R hfr (le_refl R)
    have hcR : (twoRe c : ℝ) ≤ 2 * ((R : ℝ) - (L : ℝ)) := by exact_mod_cast hc
    have hcast : ((R + 1 - L : Nat) : ℝ) = (R : ℝ) - (L : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : L ≤ R + 1)]; push_cast; ring
    rw [hcast, Nat.sub_self, Nat.cast_zero, zero_div, add_zero] at hr
    linarith
  · have hr := (re_im_rhp1_frame_h B h1 h4 hbrk).2.2 L R hfr (le_of_lt hlt)
    have hcR : (3 : ℝ) ≤ 2 * ((R : ℝ) - (L : ℝ)) + ((h : ℝ) + 1 - (R : ℝ)) - (twoRe c : ℝ) := by
      exact_mod_cast hc
    have hcast1 : ((R + 1 - L : Nat) : ℝ) = (R : ℝ) - (L : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : L ≤ R + 1)]; push_cast; ring
    have hcast2 : ((h - R : Nat) : ℝ) = (h : ℝ) - (R : ℝ) := Nat.cast_sub (le_of_lt hlt)
    rw [hcast1, hcast2] at hr
    linarith

/-- Helper: `s_h` (`1 ≤ h ≤ 5`) is distinct from EVERY `p_k` (`-1 ≤ k ≤ 8`) and `q_j` (`0 ≤ j ≤ 7`). -/
lemma sPt_ne_all_pq {h : Nat} (h1 : 1 ≤ h) (h5 : h ≤ 5) :
    (∀ k : Int, -1 ≤ k → k ≤ 8 → B.sPt h ≠ B.pPt k) ∧
    (∀ j : Nat, j ≤ 7 → B.sPt h ≠ B.qPt j) := by
  have hout := (Finset.mem_filter.mp (B.sPt_mem_outNbs h1 h5)).2
  have hqs := B.sPt_dist h1 h5
  constructor
  · intro k hk1 hk8 heq
    by_cases hkm : k = -1
    · subst hkm; have hsep := sep_pm1_q B.A h1 (by omega : h ≤ 7)
      rw [heq, dist_comm] at hqs; linarith
    · have hk_eq : ((k.toNat : Nat) : Int) = k := by omega
      by_cases hkh : k.toNat = h
      · exact hout.1 (by rw [heq, ← hk_eq, hkh])
      · by_cases hkh1 : k.toNat = h + 1
        · exact hout.2.1 (by rw [heq, ← hk_eq, hkh1])
        · have hsep := sep_p_q B.A (a := k.toNat) (b := h) (by omega) (by omega) hkh hkh1
          rw [hk_eq] at hsep; rw [heq, dist_comm] at hqs; linarith
  · intro j hj7 heq
    by_cases hjh : j = h
    · subst hjh; rw [heq, dist_self] at hqs; norm_num at hqs
    · by_cases hjm : j = h - 1
      · exact hout.2.2.1 (by rw [heq, hjm])
      · by_cases hjp : j = h + 1
        · exact hout.2.2.2 (by rw [heq, hjp])
        · by_cases hlt : j < h
          · have hsep := sep_q_q B.A (a := j) (b := h) (by omega) (by omega)
            rw [heq, dist_comm] at hqs; linarith
          · have hsep := sep_q_q B.A (a := h) (b := j) (by omega) hj7
            rw [heq] at hqs; linarith

/-- Mirror helper: `r_h` (`1 ≤ h ≤ 5`) is distinct from EVERY `p_k` (`-1 ≤ k ≤ 8`) and `q_j` (`0 ≤ j ≤ 7`). -/
lemma rPt_ne_all_pq {h : Nat} (h1 : 1 ≤ h) (h5 : h ≤ 5) :
    (∀ k : Int, -1 ≤ k → k ≤ 8 → B.rPt h ≠ B.pPt k) ∧
    (∀ j : Nat, j ≤ 7 → B.rPt h ≠ B.qPt j) := by
  have hout := (Finset.mem_filter.mp (B.rPt_mem_outNbs h1 h5)).2
  have hqr := B.rPt_dist h1 h5
  constructor
  · intro k hk1 hk8 heq
    by_cases hkm : k = -1
    · subst hkm; have hsep := sep_pm1_q B.A h1 (by omega : h ≤ 7)
      rw [heq, dist_comm] at hqr; linarith
    · have hk_eq : ((k.toNat : Nat) : Int) = k := by omega
      by_cases hkh : k.toNat = h
      · exact hout.1 (by rw [heq, ← hk_eq, hkh])
      · by_cases hkh1 : k.toNat = h + 1
        · exact hout.2.1 (by rw [heq, ← hk_eq, hkh1])
        · have hsep := sep_p_q B.A (a := k.toNat) (b := h) (by omega) (by omega) hkh hkh1
          rw [hk_eq] at hsep; rw [heq, dist_comm] at hqr; linarith
  · intro j hj7 heq
    by_cases hjh : j = h
    · subst hjh; rw [heq, dist_self] at hqr; norm_num at hqr
    · by_cases hjm : j = h - 1
      · exact hout.2.2.1 (by rw [heq, hjm])
      · by_cases hjp : j = h + 1
        · exact hout.2.2.2 (by rw [heq, hjp])
        · by_cases hlt : j < h
          · have hsep := sep_q_q B.A (a := j) (b := h) (by omega) (by omega)
            rw [heq, dist_comm] at hqr; linarith
          · have hsep := sep_q_q B.A (a := h) (b := j) (by omega) hj7
            rw [heq] at hqr; linarith

/-- **Lemma 3.3 (`B-sep` for `s_h`, `h ∈ {2, 3}`):**
`s_h` is strictly separated (`dist > 1`) from ALL `p_{-1}..p_8`, ALL `q_j` (`j ≠ h`), and ALL `t_k` (`k ≠ h - 1, k ≠ h`). -/
theorem B_sep_sh {h : Nat} (hh : h = 2 ∨ h = 3) (hbrk : B.hOpt = some h) :
    (∀ k : Int, -1 ≤ k → k ≤ 8 → 1 < dist (B.sPt h) (B.pPt k)) ∧
    (∀ j : Nat, j ≤ 7 → j ≠ h → 1 < dist (B.sPt h) (B.qPt j)) ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 4 → k ≠ h - 1 → k ≠ h → 1 < dist (B.sPt h) (B.tPt k)) := by
  have h1 : 1 ≤ h := by omega
  have h4 : h ≤ 4 := by omega
  have hθ := break_theta_bounds B h1 h4 hbrk
  have hne := sPt_ne_all_pq B h1 (by omega)
  have hsh_re_hp1 := (re_im_sh_frame_hp1 B h1 h4 hbrk).1
  have heh := eVec_unit B.A (by omega : h ≤ 7)
  have hehp1 := eVec_unit B.A (by omega : h + 1 ≤ 7)
  have he0 := eVec_unit B.A (by omega : 0 ≤ 7)
  -- Helper: `Re_{e_h}(s_h) > 0` in frame `(p_h, e_h)`:
  have hsh_re_h : toFrame (B.pPt (h : Int)) (B.eVec h) (B.sPt h) 0 = 1 / 2 + Real.cos (thetaS B h) := by
    rw [toFrame_sPt_eq B (by omega) h1 (by omega), sub_self, zero_add]
    have hq := toFrame_qPt_eq B.A (k := h) (j := h) (by omega) (by omega)
    rw [toFrame_self, sub_self, zero_add] at hq
    change (toFrame _ _ (StripBreak.qPt B.A h) + polarVec (thetaS B h)) 0 = _
    rw [hq]; change (0 + Real.cos (Real.pi / 3)) + Real.cos (thetaS B h) = _
    rw [Real.cos_pi_div_three]; ring
  have hsh_re_h_pos : 0 < toFrame (B.pPt (h : Int)) (B.eVec h) (B.sPt h) 0 := by
    rw [hsh_re_h]
    have hcos_gt : -(1 / 2) < Real.cos (thetaS B h) := by
      have h23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
        rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
            Real.cos_pi_sub, Real.cos_pi_div_three]
      rw [← h23]
      exact Real.strictAntiOn_cos ⟨by linarith [tau1_lt B.A (by omega : 1 ≤ h + 1) (by omega : h + 1 ≤ 7), Real.pi_pos],
          by linarith [tau1_lt B.A h1 (by omega), Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith [tau1_lt B.A h1 (by omega), Real.pi_pos])
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `p_k` (`-1 ≤ k ≤ 8`)
    intro k hk1 hk8
    by_cases hkm : k = -1
    · subst hkm
      rw [← toFrame_dist he0]; apply plane_dist_gt_one_of_coord0_rev
      have hpm := re_pm1_lt_half B.A
      rw [toFrame_sPt_eq B (by omega) h1 (by omega)]
      have hq := toFrame_qPt_eq B.A (k := 0) (j := h) (by omega) (by omega)
      have hp0 := re_pPt_diff_gt_half_mul B.A (k := 0) (a := 0) (b := h) (by omega) (by omega) (by omega)
      rw [toFrame_self] at hp0
      have hre_q : toFrame (B.pPt 0) (B.eVec 0) (B.qPt h) 0 ≥ ((h : ℝ) + 1) / 2 := by
        have h0 := plane_eq_0 hq; simp only [PiLp.add_apply] at h0
        have hp0' : ((h : ℝ)) / 2 ≤ toFrame (B.pPt 0) (B.eVec 0) (B.pPt (h : Int)) 0 := by
          simpa [Nat.sub_zero] using hp0
        have hcos : 1 / 2 ≤ Real.cos (phiCum B.A 0 - phiCum B.A h + Real.pi / 3) :=
          cos_ge_half_of_Icc (by rw [phiCum_zero]; linarith [phiCum_lt B.A (by omega : h ≤ 7), Real.pi_pos])
            (by rw [phiCum_zero]; linarith [phiCum_nonneg B.A h])
        change _ ≥ _; rw [show toFrame (B.pPt 0) (B.eVec 0) (B.qPt h) 0 = _ from h0]
        change _ + Real.cos _ ≥ _; linarith
      have hcos_s : 1 / 2 ≤ Real.cos (phiCum B.A 0 - phiCum B.A h + thetaS B h) := by
        apply cos_ge_half_of_Icc
        · rw [phiCum_zero]; have h1' := phiCum_succ B.A h
          linarith [phiCum_lt B.A (by omega : h + 1 ≤ 7), hθ.1, Real.pi_pos]
        · rw [phiCum_zero]
          have hhi : (h - 1) + 1 = h := by omega
          have h2' := phiCum_succ B.A (h - 1); rw [hhi] at h2'
          linarith [phiCum_nonneg B.A (h - 1), hθ.2.1]
      change 1 < (toFrame (B.pPt 0) (B.eVec 0) (B.qPt h) 0 + Real.cos (phiCum B.A 0 - phiCum B.A h + thetaS B h)) -
          toFrame (B.pPt 0) (B.eVec 0) (B.pPt (-1)) 0
      have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 2 ≤ h by omega)
      linarith
    · by_cases hk8' : k = 8
      · subst hk8'
        rw [← toFrame_dist hehp1]; apply plane_dist_gt_one_of_coord0
        have hp := re_pPt_diff_gt_half_mul B.A (k := h + 1) (a := h + 1) (b := 8) (by omega) (by omega) (by omega)
        rw [toFrame_self] at hp
        have hp0 : ((8 - (h + 1) : Nat) : ℝ) / 2 ≤ toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.pPt 8) 0 := by
          simpa using hp
        have hge4 : (4 : ℝ) ≤ ((8 - (h + 1) : Nat) : ℝ) := by exact_mod_cast (show 4 ≤ 8 - (h + 1) by omega)
        linarith
      · -- `0 ≤ k ≤ 7`: `unitNbs_p0` / `unitNbs_pi` + `sPt_ne_all_pq`!
        have hge : 1 ≤ dist (B.sPt h) (B.pPt k) := M.hX (B.sPt_mem h1 (by omega)) (pPt_mem B.A hk1 hk8) (hne.1 k hk1 hk8)
        refine lt_of_le_of_ne hge (fun heq => ?_)
        have hmem_nb : B.sPt h ∈ unitNbs M.X (B.pPt k) :=
          Finset.mem_filter.mpr ⟨B.sPt_mem h1 (by omega), by rw [dist_comm]; exact heq.symm⟩
        by_cases hk0 : k = 0
        · subst hk0; rw [show B.pPt 0 = StripBreak.pPt B.A 0 from rfl, unitNbs_p0 B.A] at hmem_nb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_nb
          rcases hmem_nb with h0 | h1' | h2
          · exact hne.1 (-1) (by omega) (by omega) h0
          · exact hne.1 1 (by omega) (by omega) h1'
          · exact hne.2 0 (by omega) h2
        · have hk_eq : ((k.toNat : Nat) : Int) = k := by omega
          rw [← hk_eq] at hmem_nb
          change B.sPt h ∈ unitNbs M.X (StripBreak.pPt B.A (k.toNat : Int)) at hmem_nb
          rw [unitNbs_pi B.A (i := k.toNat) (by omega) (by omega)] at hmem_nb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_nb
          rcases hmem_nb with h0 | h1' | h2 | h3
          · exact hne.1 (((k.toNat - 1 : Nat) : Int)) (by omega) (by omega) h0
          · exact hne.1 (((k.toNat + 1 : Nat) : Int)) (by omega) (by omega) h1'
          · exact hne.2 (k.toNat - 1) (by omega) h2
          · exact hne.2 k.toNat (by omega) h3
  · -- Part 2: `q_j` (`j ≤ 7, j ≠ h`)
    intro j hj7 hjne
    by_cases hj_next : j = h + 1
    · subst hj_next; exact (B.break_strict_cross h1 h4 hbrk).1
    · by_cases hj_prev : j = h - 1
      · -- `q_{h-1}` in frame `(p_h, e_h)`: `Re(s_h) - Re(q_{h-1}) ≥ 1/2 + cos τ_h > 1`!
        subst hj_prev
        rw [← toFrame_dist heh]; apply plane_dist_gt_one_of_coord0_rev
        have hq := toFrame_qPt_sub_pPt_succ B.A (k := h) (j := h - 1) (by omega) (by omega)
        have hhi : (h - 1) + 1 = h := by omega
        rw [hhi, toFrame_self] at hq
        have hd : phiCum B.A h - phiCum B.A (h - 1) = B.tau1 h := by
          change phiCum B.A h - phiCum B.A (h - 1) = tau1 B.A h
          have := phiCum_succ B.A (h - 1); rw [hhi] at this; linarith
        rw [hd] at hq
        have hq0 := plane_eq_0 hq
        simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, sub_zero] at hq0
        have hcos_s : Real.cos (Real.pi / 3 + B.tau1 h) ≤ Real.cos (thetaS B h) :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith [tau1_lt B.A (by omega : 1 ≤ h + 1) (by omega : h + 1 ≤ 7), Real.pi_pos],
             by linarith [tau1_lt B.A h1 (by omega), Real.pi_pos]⟩
            ⟨by linarith [tau1_nonneg B.A h, Real.pi_pos], by linarith [tau1_lt B.A h1 (by omega), Real.pi_pos]⟩
            hθ.2.1
        have hdiff_cos : Real.cos (Real.pi / 3 + B.tau1 h) - Real.cos (B.tau1 h + 2 * Real.pi / 3) =
            Real.cos (B.tau1 h) := by
          rw [Real.cos_add, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three,
              show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
              Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
        have hcos_τ : 1 / 2 < Real.cos (B.tau1 h) :=
          cos_gt_half_of_abs_lt_pi_div_three (by rw [abs_of_nonneg (tau1_nonneg B.A h)]; exact tau1_lt B.A h1 (by omega))
        rw [hsh_re_h]
        change 1 < (1 / 2 + Real.cos (thetaS B h)) - toFrame _ _ (StripBreak.qPt B.A (h - 1)) 0
        rw [hq0]; change 1 < (1 / 2 + Real.cos (thetaS B h)) - Real.cos (B.tau1 h + 2 * Real.pi / 3)
        linarith
      · by_cases hlt : j < h
        · -- `j ≤ h - 2`: in frame `(p_h, e_h)`, `Re(q_j) ≤ -(h - j)/2 ≤ -1 < 0 < Re(s_h)`!
          rw [← toFrame_dist heh]; apply plane_dist_gt_one_of_coord0_rev
          have hq := toFrame_qPt_sub_pPt_succ B.A (k := h) (j := j) (by omega) (by omega)
          have hp := re_pPt_diff_gt_half_mul B.A (k := h) (a := j + 1) (b := h) (by omega) (by omega) (by omega)
          rw [toFrame_self] at hp
          have hcos_q : Real.cos (phiCum B.A h - phiCum B.A j + 2 * Real.pi / 3) ≤ -(1 / 2) := by
            have h23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
              rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
                  Real.cos_pi_sub, Real.cos_pi_div_three]
            rw [← h23]
            exact Real.strictAntiOn_cos.antitoneOn
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [phiCum_mono B.A (le_of_lt hlt), Real.pi_pos],
               by linarith [phiCum_nonneg B.A j, phiCum_lt B.A (by omega : h ≤ 7), Real.pi_pos]⟩
              (by linarith [phiCum_mono B.A (le_of_lt hlt)])
          have hq0 := plane_eq_0 hq
          simp only [PiLp.sub_apply, polarVec, Fin.isValue, Matrix.cons_val_zero] at hq0 hp
          have hge1 : (1 : ℝ) ≤ ((h - (j + 1) : Nat) : ℝ) := by exact_mod_cast (show 1 ≤ h - (j + 1) by omega)
          change 1 < toFrame (B.pPt (h : Int)) (B.eVec h) (B.sPt h) 0 -
              toFrame (B.pPt (h : Int)) (B.eVec h) (StripBreak.qPt B.A j) 0
          linarith
        · -- `j ≥ h + 2`: in frame `(p_{h+1}, e_{h+1})`, `Re(q_j) ≥ (j - (h+1))/2 + 1/2 ≥ 1 > 0 > Re(s_h)`!
          rw [← toFrame_dist hehp1]; apply plane_dist_gt_one_of_coord0
          have hq := toFrame_qPt_eq B.A (k := h + 1) (j := j) (by omega) hj7
          have hp := re_pPt_diff_gt_half_mul B.A (k := h + 1) (a := h + 1) (b := j) (by omega) (by omega) (by omega)
          rw [toFrame_self] at hp
          have hcos_q : 1 / 2 ≤ Real.cos (phiCum B.A (h + 1) - phiCum B.A j + Real.pi / 3) :=
            cos_ge_half_of_Icc
              (by linarith [phiCum_nonneg B.A (h + 1), phiCum_lt B.A hj7, Real.pi_pos])
              (by linarith [phiCum_mono B.A (show h + 1 ≤ j by omega)])
          have hq0 := plane_eq_0 hq
          simp only [PiLp.add_apply, polarVec, Fin.isValue, Matrix.cons_val_zero] at hq0 hp
          have hge1 : (1 : ℝ) ≤ ((j - (h + 1) : Nat) : ℝ) := by exact_mod_cast (show 1 ≤ j - (h + 1) by omega)
          change 1 < toFrame _ _ (StripBreak.qPt B.A j) 0 - toFrame _ _ (B.sPt h) 0
          linarith
  · -- Part 3: `t_k` (`1 ≤ k ≤ 4, k ≠ h - 1, k ≠ h`)
    intro k hk1 hk4 hkne1 hkne2
    by_cases hlt : k < h - 1
    · -- `k ≤ h - 2`: in frame `(p_h, e_h)`, `Re(t_k) ≤ -1 < 0 < Re(s_h)`!
      rw [← toFrame_dist heh]; apply plane_dist_gt_one_of_coord0_rev
      have ht := toFrame_tPt_sub_qPt_succ B.A (k := h) (j := k) (by omega) (by omega)
      have hq := toFrame_qPt_sub_pPt_succ B.A (k := h) (j := k + 1) (by omega) (by omega)
      have hp := re_pPt_diff_gt_half_mul B.A (k := h) (a := k + 2) (b := h) (by omega) (by omega) (by omega)
      rw [toFrame_self] at hp
      have hcos_le : ∀ j : Nat, j ≤ h → Real.cos (phiCum B.A h - phiCum B.A j + 2 * Real.pi / 3) ≤ -(1 / 2) := by
        intro j hj
        have h23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
          rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
              Real.cos_pi_sub, Real.cos_pi_div_three]
        rw [← h23]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [phiCum_mono B.A hj, Real.pi_pos],
           by linarith [phiCum_nonneg B.A j, phiCum_lt B.A (by omega : h ≤ 7), Real.pi_pos]⟩
          (by linarith [phiCum_mono B.A hj])
      have ht0 := plane_eq_0 ht; have hq0 := plane_eq_0 hq
      simp only [PiLp.sub_apply, polarVec, Fin.isValue, Matrix.cons_val_zero] at ht0 hq0 hp
      have hnn : (0 : ℝ) ≤ ((h - (k + 2) : Nat) : ℝ) / 2 := by positivity
      change 1 < toFrame _ _ (B.sPt h) 0 - toFrame _ _ (StripBreak.tPt B.A k) 0
      linarith [hcos_le k (by omega), hcos_le (k + 1) (by omega)]
    · -- `k ≥ h + 1`: in frame `(p_{h+1}, e_{h+1})`, `Re(t_k) ≥ 1 > 0 > Re(s_h)`!
      rw [← toFrame_dist hehp1]; apply plane_dist_gt_one_of_coord0
      have ht := toFrame_tPt_eq B.A (k := h + 1) (j := k) (by omega) (by omega)
      have hq := toFrame_qPt_eq B.A (k := h + 1) (j := k) (by omega) (by omega)
      have hp := re_pPt_diff_gt_half_mul B.A (k := h + 1) (a := h + 1) (b := k) (by omega) (by omega) (by omega)
      rw [toFrame_self] at hp
      have hcos_ge : ∀ j : Nat, h + 1 ≤ j → j ≤ 7 →
          1 / 2 ≤ Real.cos (phiCum B.A (h + 1) - phiCum B.A j + Real.pi / 3) := by
        intro j hj1 hj7
        exact cos_ge_half_of_Icc
          (by linarith [phiCum_nonneg B.A (h + 1), phiCum_lt B.A hj7, Real.pi_pos])
          (by linarith [phiCum_mono B.A hj1])
      have ht0 := plane_eq_0 ht; have hq0 := plane_eq_0 hq
      simp only [PiLp.add_apply, polarVec, Fin.isValue, Matrix.cons_val_zero] at ht0 hq0 hp
      have hnn : (0 : ℝ) ≤ ((k - (h + 1) : Nat) : ℝ) / 2 := by positivity
      change 1 < toFrame _ _ (StripBreak.tPt B.A k) 0 - toFrame _ _ (B.sPt h) 0
      linarith [hcos_ge k (by omega) (by omega), hcos_ge (k + 1) (by omega) (by omega)]

/-- **Lemma 3.3 (`B-sep` for `r_{h+1}`, `h ∈ {2, 3}`):**
`r_{h+1}` is strictly separated (`dist > 1`) from ALL `p_{-1}..p_8`, ALL `q_j` (`j ≠ h + 1`),
and ALL `t_k` (`k ≠ h, k ≠ h + 1`). -/
theorem B_sep_rhp1 {h : Nat} (hh : h = 2 ∨ h = 3) (hbrk : B.hOpt = some h) :
    (∀ k : Int, -1 ≤ k → k ≤ 8 → 1 < dist (B.rPt (h + 1)) (B.pPt k)) ∧
    (∀ j : Nat, j ≤ 7 → j ≠ h + 1 → 1 < dist (B.rPt (h + 1)) (B.qPt j)) ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 4 → k ≠ h → k ≠ h + 1 → 1 < dist (B.rPt (h + 1)) (B.tPt k)) := by
  have h1 : 1 ≤ h := by omega
  have h4 : h ≤ 4 := by omega
  have hθ := break_theta_bounds B h1 h4 hbrk
  have hne := rPt_ne_all_pq B (by omega : 1 ≤ h + 1) (by omega : h + 1 ≤ 5)
  have hrh_re_h := (re_im_rhp1_frame_h B h1 h4 hbrk).1
  have heh := eVec_unit B.A (by omega : h ≤ 7)
  have hehp1 := eVec_unit B.A (by omega : h + 1 ≤ 7)
  have he0 := eVec_unit B.A (by omega : 0 ≤ 7)
  -- Helper: `Re_{e_{h+1}}(r_{h+1} - p_{h+1}) = 1/2 + cos(θ_r + τ_{h+1}) < 1` in frame `(p_{h+1}, e_{h+1})`:
  have hrh_re_hp1 : toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.rPt (h + 1)) 0 =
      1 / 2 + Real.cos (B.tau1 (h + 1) + thetaR B h) := by
    rw [toFrame_rPt_succ_eq B (by omega) h1 h4]
    have hd : phiCum B.A (h + 1) - phiCum B.A h = B.tau1 (h + 1) := by
      change phiCum B.A (h + 1) - phiCum B.A h = tau1 B.A (h + 1); rw [phiCum_succ B.A h]; ring
    rw [hd]
    have hq := toFrame_qPt_eq B.A (k := h + 1) (j := h + 1) (by omega) (by omega)
    rw [toFrame_self, sub_self, zero_add] at hq
    change (toFrame _ _ (StripBreak.qPt B.A (h + 1)) + polarVec (B.tau1 (h + 1) + thetaR B h)) 0 = _
    rw [hq]; simp only [PiLp.add_apply, polarVec, Fin.isValue, Matrix.cons_val_zero, zero_add,
      Real.cos_pi_div_three]
  have hrh_re_hp1_lt1 : toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.rPt (h + 1)) 0 < 1 := by
    rw [hrh_re_hp1]
    have hcos_lt : Real.cos (B.tau1 (h + 1) + thetaR B h) < 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [tau1_lt B.A (by omega : 1 ≤ h + 2) (by omega : h + 2 ≤ 7), hθ.2.2.1, Real.pi_pos],
         by linarith [tau1_lt B.A (by omega : 1 ≤ h + 1) (by omega : h + 1 ≤ 7), hθ.2.2.2, Real.pi_pos]⟩
        (by linarith [tau1_lt B.A (by omega : 1 ≤ h + 2) (by omega : h + 2 ≤ 7), hθ.2.2.1, Real.pi_pos])
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `p_k` (`-1 ≤ k ≤ 8`)
    intro k hk1 hk8
    by_cases hkm : k = -1
    · subst hkm
      rw [← toFrame_dist he0]; apply plane_dist_gt_one_of_coord0_rev
      have hpm := re_pm1_lt_half B.A
      have hdecomp : toFrame (B.pPt 0) (B.eVec 0) (B.rPt (h + 1)) =
          toFrame (B.pPt 0) (B.eVec 0) (B.pPt (((h + 1 : Nat) : Int))) +
          rotBack (B.eVec 0) (B.rPt (h + 1) - B.pPt (((h + 1 : Nat) : Int))) := by
        unfold toFrame; rw [← rotBack_add]; congr 1; abel
      have hrot_step : rotBack (B.eVec 0) (B.rPt (h + 1) - B.pPt (((h + 1 : Nat) : Int))) =
          rotFromX (polarVec (phiCum B.A 0 - phiCum B.A h))
            (toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec h) (B.rPt (h + 1))) := by
        rw [rotBack_via (e₂ := B.eVec h) heh, rotBack_eVec_eq B.A (by omega) (by omega)]; rfl
      have hrot_pos : 0 < (rotBack (B.eVec 0) (B.rPt (h + 1) - B.pPt (((h + 1 : Nat) : Int)))) 0 := by
        rw [hrot_step, phiCum_zero, zero_sub]
        have hcos : 0 < Real.cos (phiCum B.A h) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [phiCum_nonneg B.A h, Real.pi_pos],
            by linarith [phiCum_lt B.A (by omega : h ≤ 7), Real.pi_pos]⟩
        have hsin : 0 ≤ Real.sin (phiCum B.A h) :=
          Real.sin_nonneg_of_mem_Icc ⟨phiCum_nonneg B.A h, by linarith [phiCum_lt B.A (by omega : h ≤ 7), Real.pi_pos]⟩
        change 0 < Real.cos (-phiCum B.A h) * _ - Real.sin (-phiCum B.A h) * _
        rw [Real.cos_neg, Real.sin_neg]
        nlinarith [hrh_re_h, (re_im_rhp1_frame_h B h1 h4 hbrk).2.1]
      have hp := re_pPt_diff_gt_half_mul B.A (k := 0) (a := 0) (b := h + 1) (by omega) (by omega) (by omega)
      rw [toFrame_self] at hp
      have hp0 : ((h + 1 : Nat) : ℝ) / 2 ≤ toFrame (B.pPt 0) (B.eVec 0) (B.pPt (((h + 1 : Nat) : Int))) 0 := by
        simpa [Nat.sub_zero] using hp
      have h0 := plane_eq_0 hdecomp; simp only [PiLp.add_apply] at h0
      have hge3 : (3 : ℝ) ≤ ((h + 1 : Nat) : ℝ) := by exact_mod_cast (show 3 ≤ h + 1 by omega)
      linarith
    · by_cases hk8' : k = 8
      · subst hk8'
        rw [← toFrame_dist hehp1]; apply plane_dist_gt_one_of_coord0
        have hp := re_pPt_diff_gt_half_mul B.A (k := h + 1) (a := h + 1) (b := 8) (by omega) (by omega) (by omega)
        rw [toFrame_self] at hp
        have hp0 : ((8 - (h + 1) : Nat) : ℝ) / 2 ≤ toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.pPt 8) 0 := by
          simpa using hp
        have hge4 : (4 : ℝ) ≤ ((8 - (h + 1) : Nat) : ℝ) := by exact_mod_cast (show 4 ≤ 8 - (h + 1) by omega)
        -- `Re(p_8) > 4/2 = 2` STRICTLY since `8 > h + 1`!
        have hp_str := re_pPt_diff_strict_gt_half_mul B.A (k := h + 1) (a := h + 1) (b := 8) (by omega) (by omega) (by omega)
        rw [toFrame_self] at hp_str
        have hp0s : ((8 - (h + 1) : Nat) : ℝ) / 2 < toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.pPt 8) 0 := by
          simpa using hp_str
        linarith
      · have hge : 1 ≤ dist (B.rPt (h + 1)) (B.pPt k) :=
          M.hX (B.rPt_mem (by omega) (by omega)) (pPt_mem B.A hk1 hk8) (hne.1 k hk1 hk8)
        refine lt_of_le_of_ne hge (fun heq => ?_)
        have hmem_nb : B.rPt (h + 1) ∈ unitNbs M.X (B.pPt k) :=
          Finset.mem_filter.mpr ⟨B.rPt_mem (by omega) (by omega), by rw [dist_comm]; exact heq.symm⟩
        by_cases hk0 : k = 0
        · subst hk0; rw [show B.pPt 0 = StripBreak.pPt B.A 0 from rfl, unitNbs_p0 B.A] at hmem_nb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_nb
          rcases hmem_nb with h0 | h1' | h2
          · exact hne.1 (-1) (by omega) (by omega) h0
          · exact hne.1 1 (by omega) (by omega) h1'
          · exact hne.2 0 (by omega) h2
        · have hk_eq : ((k.toNat : Nat) : Int) = k := by omega
          rw [← hk_eq] at hmem_nb
          change B.rPt (h + 1) ∈ unitNbs M.X (StripBreak.pPt B.A (k.toNat : Int)) at hmem_nb
          rw [unitNbs_pi B.A (i := k.toNat) (by omega) (by omega)] at hmem_nb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_nb
          rcases hmem_nb with h0 | h1' | h2 | h3
          · exact hne.1 (((k.toNat - 1 : Nat) : Int)) (by omega) (by omega) h0
          · exact hne.1 (((k.toNat + 1 : Nat) : Int)) (by omega) (by omega) h1'
          · exact hne.2 (k.toNat - 1) (by omega) h2
          · exact hne.2 k.toNat (by omega) h3
  · -- Part 2: `q_j` (`j ≤ 7, j ≠ h + 1`)
    intro j hj7 hjne
    by_cases hj_prev : j = h
    · subst hj_prev; exact (B.break_strict_cross h1 h4 hbrk).2
    · by_cases hj_next : j = h + 2
      · -- `q_{h+2}` in frame `(p_{h+1}, e_{h+1})`: `Re(q_{h+2}) - Re(r_{h+1}) ≥ 1/2 + cos τ_{h+2} > 1`!
        subst hj_next
        rw [← toFrame_dist hehp1]; apply plane_dist_gt_one_of_coord0
        have hq := toFrame_qPt_eq B.A (k := h + 1) (j := h + 2) (by omega) (by omega)
        have hp := toFrame_pPt_diff_succ B.A (k := h + 1) (j := h + 1) (by omega) (by omega)
        rw [toFrame_self, sub_self] at hp
        have hd : phiCum B.A (h + 1) - phiCum B.A (h + 2) = -(B.tau1 (h + 2)) := by
          change phiCum B.A (h + 1) - phiCum B.A (h + 2) = -tau1 B.A (h + 2); rw [phiCum_succ B.A (h + 1)]; ring
        rw [hd] at hq
        have hp0 := plane_eq_0 hp; have hq0 := plane_eq_0 hq
        simp only [PiLp.sub_apply, PiLp.add_apply, Fin.isValue, Matrix.cons_val_zero, sub_zero, polarVec, Real.cos_zero] at hp0 hq0
        have hcos_r : Real.cos (B.tau1 (h + 1) + thetaR B h) ≤ Real.cos (2 * Real.pi / 3 - B.tau1 (h + 2)) :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith [tau1_lt B.A (by omega : 1 ≤ h + 2) (by omega : h + 2 ≤ 7), Real.pi_pos],
             by linarith [tau1_nonneg B.A (h + 2), Real.pi_pos]⟩
            ⟨by linarith [tau1_lt B.A (by omega : 1 ≤ h + 2) (by omega : h + 2 ≤ 7), hθ.2.2.1, Real.pi_pos],
             by linarith [tau1_lt B.A (by omega : 1 ≤ h + 1) (by omega : h + 1 ≤ 7), hθ.2.2.2, Real.pi_pos]⟩
            (by linarith [hθ.2.2.1])
        have hdiff_cos : Real.cos (Real.pi / 3 - B.tau1 (h + 2)) - Real.cos (2 * Real.pi / 3 - B.tau1 (h + 2)) =
            Real.cos (B.tau1 (h + 2)) := by
          rw [Real.cos_sub, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three,
              show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
              Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
        have hcos_τ : 1 / 2 < Real.cos (B.tau1 (h + 2)) :=
          cos_gt_half_of_abs_lt_pi_div_three (by rw [abs_of_nonneg (tau1_nonneg B.A (h + 2))]; exact tau1_lt B.A (by omega) (by omega))
        rw [hrh_re_hp1]
        have harg : -B.tau1 (h + 2) + Real.pi / 3 = Real.pi / 3 - B.tau1 (h + 2) := by ring
        rw [harg, hp0] at hq0
        change 1 < toFrame _ _ (StripBreak.qPt B.A (h + 2)) 0 - _
        linarith
      · by_cases hlt : j < h
        · -- `j ≤ h - 1`: in frame `(p_{h+1}, e_h)`, `Re(q_j) ≤ -1 < 0 < Re(r_{h+1})`!
          rw [← toFrame_dist heh]; apply plane_dist_gt_one_of_coord0_rev
          -- Shift origin from `p_{h+1}` to `p_h`: `Re_{p_{h+1}}(q_j) = Re_{p_h}(q_j) - 1`!
          have hshift : toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec h) (B.qPt j) =
              toFrame (B.pPt (h : Int)) (B.eVec h) (B.qPt j) -
              toFrame (B.pPt (h : Int)) (B.eVec h) (B.pPt (((h + 1 : Nat) : Int))) := by
            rw [toFrame_sub]; rfl
          have hp_step := toFrame_pPt_diff_succ B.A (k := h) (j := h) (by omega) (by omega)
          rw [toFrame_self, sub_self] at hp_step
          have hq := toFrame_qPt_sub_pPt_succ B.A (k := h) (j := j) (by omega) (by omega)
          have hp := re_pPt_diff_gt_half_mul B.A (k := h) (a := j + 1) (b := h) (by omega) (by omega) (by omega)
          rw [toFrame_self] at hp
          have hcos_q : Real.cos (phiCum B.A h - phiCum B.A j + 2 * Real.pi / 3) ≤ -(1 / 2) := by
            have h23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
              rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
                  Real.cos_pi_sub, Real.cos_pi_div_three]
            rw [← h23]
            exact Real.strictAntiOn_cos.antitoneOn
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [phiCum_mono B.A (le_of_lt hlt), Real.pi_pos],
               by linarith [phiCum_nonneg B.A j, phiCum_lt B.A (by omega : h ≤ 7), Real.pi_pos]⟩
              (by linarith [phiCum_mono B.A (le_of_lt hlt)])
          have hs0 := plane_eq_0 hshift; have hps0 := plane_eq_0 hp_step; have hq0 := plane_eq_0 hq
          simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, sub_zero, polarVec, Real.cos_zero] at hs0 hps0 hq0 hp
          have hnn : (0 : ℝ) ≤ ((h - (j + 1) : Nat) : ℝ) / 2 := by positivity
          change 1 < toFrame _ _ (B.rPt (h + 1)) 0 - toFrame _ _ (B.qPt j) 0
          linarith
        · -- `j ≥ h + 3`: in frame `(p_{h+1}, e_{h+1})`, `Re(q_j) ≥ 1 + 1/2 + 1/2 = 2 > 1 > Re(r_{h+1})`!
          rw [← toFrame_dist hehp1]; apply plane_dist_gt_one_of_coord0
          have hq := toFrame_qPt_eq B.A (k := h + 1) (j := j) (by omega) hj7
          have hp := re_pPt_diff_gt_half_mul B.A (k := h + 1) (a := h + 2) (b := j) (by omega) (by omega) (by omega)
          have hstep := toFrame_pPt_diff_succ B.A (k := h + 1) (j := h + 1) (by omega) (by omega)
          rw [toFrame_self, sub_self] at hstep
          have hcos_q : 1 / 2 ≤ Real.cos (phiCum B.A (h + 1) - phiCum B.A j + Real.pi / 3) :=
            cos_ge_half_of_Icc
              (by linarith [phiCum_nonneg B.A (h + 1), phiCum_lt B.A hj7, Real.pi_pos])
              (by linarith [phiCum_mono B.A (show h + 1 ≤ j by omega)])
          have hq0 := plane_eq_0 hq; have hs0 := plane_eq_0 hstep
          simp only [PiLp.add_apply, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, sub_zero, polarVec, Real.cos_zero] at hq0 hs0 hp
          have hge1 : (1 : ℝ) ≤ ((j - (h + 2) : Nat) : ℝ) := by exact_mod_cast (show 1 ≤ j - (h + 2) by omega)
          change 1 < toFrame _ _ (StripBreak.qPt B.A j) 0 - toFrame _ _ (B.rPt (h + 1)) 0
          linarith
  · -- Part 3: `t_k` (`1 ≤ k ≤ 4, k ≠ h, k ≠ h + 1`)
    intro k hk1 hk4 hkne1 hkne2
    by_cases hlt : k < h
    · -- `k ≤ h - 1`: in frame `(p_{h+1}, e_h)`, `Re(t_k) ≤ -1 < 0 < Re(r_{h+1})`!
      rw [← toFrame_dist heh]; apply plane_dist_gt_one_of_coord0_rev
      have hshift : toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec h) (B.tPt k) =
          toFrame (B.pPt (h : Int)) (B.eVec h) (B.tPt k) -
          toFrame (B.pPt (h : Int)) (B.eVec h) (B.pPt (((h + 1 : Nat) : Int))) := by
        rw [toFrame_sub]; rfl
      have hstep := toFrame_pPt_diff_succ B.A (k := h) (j := h) (by omega) (by omega)
      rw [toFrame_self, sub_self] at hstep
      have ht := toFrame_tPt_sub_qPt_succ B.A (k := h) (j := k) (by omega) (by omega)
      have hq := toFrame_qPt_eq B.A (k := h) (j := k + 1) (by omega) (by omega)
      have hp := re_pPt_diff_gt_half_mul B.A (k := h) (a := k + 1) (b := h) (by omega) (by omega) (by omega)
      rw [toFrame_self] at hp
      have hcos_t : Real.cos (phiCum B.A h - phiCum B.A k + 2 * Real.pi / 3) ≤ -(1 / 2) := by
        have h23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
          rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
              Real.cos_pi_sub, Real.cos_pi_div_three]
        rw [← h23]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [phiCum_mono B.A (le_of_lt hlt), Real.pi_pos],
           by linarith [phiCum_nonneg B.A k, phiCum_lt B.A (by omega : h ≤ 7), Real.pi_pos]⟩
          (by linarith [phiCum_mono B.A (le_of_lt hlt)])
      have hcos_q : Real.cos (phiCum B.A h - phiCum B.A (k + 1) + Real.pi / 3) ≤ 1 / 2 := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [phiCum_mono B.A (show k + 1 ≤ h by omega), Real.pi_pos],
           by linarith [phiCum_nonneg B.A (k + 1), phiCum_lt B.A (by omega : h ≤ 7), Real.pi_pos]⟩
          (by linarith [phiCum_mono B.A (show k + 1 ≤ h by omega)])
      have hs0 := plane_eq_0 hshift; have hst0 := plane_eq_0 hstep
      have ht0 := plane_eq_0 ht; have hq0 := plane_eq_0 hq
      simp only [PiLp.sub_apply, PiLp.add_apply, Fin.isValue, Matrix.cons_val_zero, sub_zero, polarVec, Real.cos_zero] at hs0 hst0 ht0 hq0 hp
      have hnn : (0 : ℝ) ≤ ((h - (k + 1) : Nat) : ℝ) / 2 := by positivity
      change 1 < toFrame _ _ (B.rPt (h + 1)) 0 - toFrame _ _ (B.tPt k) 0
      linarith
    · -- `k ≥ h + 2`: in frame `(p_{h+1}, e_{h+1})`, `Re(t_k) ≥ 1 + 1/2 + 1/2 = 2 > 1 > Re(r_{h+1})`!
      rw [← toFrame_dist hehp1]; apply plane_dist_gt_one_of_coord0
      have ht := toFrame_tPt_eq B.A (k := h + 1) (j := k) (by omega) (by omega)
      have hq := toFrame_qPt_eq B.A (k := h + 1) (j := k) (by omega) (by omega)
      have hp := re_pPt_diff_gt_half_mul B.A (k := h + 1) (a := h + 2) (b := k) (by omega) (by omega) (by omega)
      have hstep := toFrame_pPt_diff_succ B.A (k := h + 1) (j := h + 1) (by omega) (by omega)
      rw [toFrame_self, sub_self] at hstep
      have hcos_ge : ∀ j : Nat, h + 1 ≤ j → j ≤ 7 →
          1 / 2 ≤ Real.cos (phiCum B.A (h + 1) - phiCum B.A j + Real.pi / 3) := fun j hj1 hj7 =>
        cos_ge_half_of_Icc
          (by linarith [phiCum_nonneg B.A (h + 1), phiCum_lt B.A hj7, Real.pi_pos])
          (by linarith [phiCum_mono B.A hj1])
      have ht0 := plane_eq_0 ht; have hq0 := plane_eq_0 hq; have hs0 := plane_eq_0 hstep
      simp only [PiLp.add_apply, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, sub_zero, polarVec, Real.cos_zero] at ht0 hq0 hs0 hp
      have hnn : (0 : ℝ) ≤ ((k - (h + 2) : Nat) : ℝ) / 2 := by positivity
      change 1 < toFrame _ _ (StripBreak.tPt B.A k) 0 - toFrame _ _ (B.rPt (h + 1)) 0
      linarith [hcos_ge k (by omega) (by omega), hcos_ge (k + 1) (by omega) (by omega)]

/-- **Lemma 3.3(2) (Soundness of `StripState.flatSepNonflat`):**
For every flat substrip `[L, R]`, every Eisenstein coordinate `c`, and every base `p/q/t` vertex `nv`,
if `flatSepNonflat L R c nv = true`, then `1 < dist (latPt (p_L) (e_L) c) y`! -/
theorem flatSepNonflat_sound {L R : Nat} (hfr : IsFlatRun B L R) (c : Int × Int)
    {nv : VId} {y : Plane} (hfnf : StripState.flatSepNonflat L R c nv = true)
    (hy : B.baseEmb nv = some y) :
    1 < dist (latPt (B.pPt (L : Int)) (B.eVec L) c) y := by
  have hLR := hfr.1; have hR7 := hfr.2.1
  have heL := eVec_unit B.A (by omega : L ≤ 7)
  have hre_lat : toFrame (B.pPt (L : Int)) (B.eVec L) (latPt (B.pPt (L : Int)) (B.eVec L) c) 0 =
      (twoRe c : ℝ) / 2 := by
    rw [toFrame_latPt heL]; change (c.1 : ℝ) + (c.2 : ℝ) / 2 = ((2 * c.1 + c.2 : Int) : ℝ) / 2
    push_cast; ring
  have hcos_left : ∀ j : Nat, j ≤ L → Real.cos (phiCum B.A L - phiCum B.A j + 2 * Real.pi / 3) ≤ -(1 / 2) := by
    intro j hj
    have h23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [← h23]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [phiCum_mono B.A hj, Real.pi_pos],
       by linarith [phiCum_nonneg B.A j, phiCum_lt B.A (by omega : L ≤ 7), Real.pi_pos]⟩
      (by linarith [phiCum_mono B.A hj])
  have hcos_right : ∀ j : Nat, L ≤ j → j ≤ 7 → 1 / 2 ≤ Real.cos (phiCum B.A L - phiCum B.A j + Real.pi / 3) := by
    intro j hj1 hj7
    exact cos_ge_half_of_Icc
      (by linarith [phiCum_nonneg B.A L, phiCum_lt B.A hj7, Real.pi_pos])
      (by linarith [phiCum_mono B.A hj1])
  cases nv with
  | p idx =>
    simp only [StripBreakData.baseEmb] at hy; split_ifs at hy with hidx
    cases Option.some.inj hy
    unfold StripState.flatSepNonflat at hfnf
    dsimp only at hfnf
    by_cases hneg : idx = -1
    · subst hneg
      simp only [beq_self_eq_true, ↓reduceIte] at hfnf
      by_cases hL0 : L = 0
      · subst hL0
        simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hfnf
        rw [← toFrame_dist (o := B.pPt ((0 : Nat) : Int)) heL]; apply plane_dist_gt_one_of_coord0_rev
        rw [hre_lat]; have hpm := re_pm1_lt_half B.A
        have hcR : (4 : ℝ) ≤ (twoRe c : ℝ) := by exact_mod_cast hfnf
        simp only [Nat.cast_zero] at *
        linarith
      · have hL0b : (L == 0) = false := by simp [hL0]
        rw [hL0b] at hfnf
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Int.ofNat_eq_natCast] at hfnf
        rw [← toFrame_dist (o := B.pPt (L : Int)) heL]; apply plane_dist_gt_one_of_coord0_rev
        rw [hre_lat]
        -- `Re_{e_L}(p_{-1}) ≤ Re_{e_L}(p_0) + 1 < 1 - L / 2`!
        have hp0 := re_pPt_diff_strict_gt_half_mul B.A (k := L) (a := 0) (b := L) (by omega) (by omega) (by omega)
        rw [toFrame_self] at hp0
        have hdist_m : dist (toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (-1)))
            (toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt 0)) = 1 := by
          rw [toFrame_dist (o := B.pPt (L : Int)) heL]
          exact pPt_neg1_p0_dist B.A
        have hre_diff : toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (-1)) 0 -
            toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt 0) 0 ≤ 1 := by
          have hsq := plane_dist_sq (toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (-1)))
            (toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt 0))
          rw [hdist_m] at hsq; nlinarith [sq_nonneg (toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (-1)) 1 -
            toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt 0) 1)]
        have hcR : (5 : ℝ) - (L : ℝ) ≤ (twoRe c : ℝ) := by exact_mod_cast hfnf
        simp only [Fin.isValue, Matrix.cons_val_zero, zero_sub, Nat.sub_zero] at hp0
        linarith
    · have hnb : (idx == -1) = false := by simp [hneg]
      rw [hnb] at hfnf
      simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] at hfnf
      split_ifs at hfnf with hlt hgt
      · simp only [decide_eq_true_eq] at hfnf
        have hidx_eq : ((idx.toNat : Nat) : Int) = idx := by omega
        rw [← toFrame_dist (o := B.pPt (L : Int)) heL]; apply plane_dist_gt_one_of_coord0_rev
        rw [hre_lat, ← hidx_eq]
        have hp := re_pPt_diff_strict_gt_half_mul B.A (k := L) (a := idx.toNat) (b := L) (by omega) (by omega) (by omega)
        rw [toFrame_self] at hp
        simp only [Fin.isValue, Matrix.cons_val_zero, zero_sub] at hp
        have hcast : ((L - idx.toNat : Nat) : ℝ) = (L : ℝ) - (idx : ℝ) := by
          rw [Nat.cast_sub (by omega : idx.toNat ≤ L)]; exact_mod_cast (by omega : (L : Int) - (idx.toNat : Int) = L - idx)
        have hcR : (3 : ℝ) - ((L : ℝ) - (idx : ℝ)) ≤ (twoRe c : ℝ) := by exact_mod_cast hfnf
        linarith
      · simp only [decide_eq_true_eq] at hfnf
        have hidx_eq : ((idx.toNat : Nat) : Int) = idx := by omega
        rw [← toFrame_dist (o := B.pPt (L : Int)) heL]; apply plane_dist_gt_one_of_coord0
        rw [hre_lat, ← hidx_eq]
        have hpR := isFlatRun_toFrame_pPt B hfr (k := R + 1) (by omega) (le_refl (R + 1))
        have hp := re_pPt_diff_strict_gt_half_mul B.A (k := L) (a := R + 1) (b := idx.toNat) (by omega) (by omega) (by omega)
        have hpR0 := plane_eq_0 hpR
        simp only [Fin.isValue, Matrix.cons_val_zero] at hp hpR0
        have hcast1 : ((R + 1 - L : Nat) : ℝ) = (R : ℝ) + 1 - (L : ℝ) := by
          rw [Nat.cast_sub (by omega : L ≤ R + 1)]; push_cast; ring
        have hcast2 : ((idx.toNat - (R + 1) : Nat) : ℝ) = (idx : ℝ) - (R : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : R + 1 ≤ idx.toNat)]; push_cast
          have : (idx.toNat : ℝ) = (idx : ℝ) := by exact_mod_cast hidx_eq
          linarith
        have hcR : (3 : ℝ) ≤ 2 * ((R : ℝ) + 1 - (L : ℝ)) + ((idx : ℝ) - (R : ℝ) - 1) - (twoRe c : ℝ) := by
          exact_mod_cast hfnf
        linarith
  | q idxN =>
    simp only [StripBreakData.baseEmb] at hy; split_ifs at hy with hidx
    cases Option.some.inj hy
    unfold StripState.flatSepNonflat at hfnf
    simp only [Int.ofNat_eq_natCast] at hfnf
    split_ifs at hfnf with hlt hgt
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfnf
      rcases hfnf with hre | ⟨heq, hnorm⟩
      · rw [← toFrame_dist (o := B.pPt (L : Int)) heL]; apply plane_dist_gt_one_of_coord0_rev
        rw [hre_lat]
        have hq := toFrame_qPt_sub_pPt_succ B.A (k := L) (j := idxN) (by omega) hidx
        have hp := re_pPt_diff_gt_half_mul B.A (k := L) (a := idxN + 1) (b := L) (by omega) (by omega) (by omega)
        rw [toFrame_self] at hp
        have hq0 := plane_eq_0 hq
        simp only [PiLp.sub_apply, polarVec, Fin.isValue, Matrix.cons_val_zero, zero_sub] at hq0 hp
        have hcast : ((L - (idxN + 1) : Nat) : ℝ) = (L : ℝ) - (idxN : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hcR : (3 : ℝ) - ((L : ℝ) - (idxN : ℝ)) ≤ (twoRe c : ℝ) := by exact_mod_cast hre
        have hcl := hcos_left idxN (by omega)
        change 1 < (twoRe c : ℝ) / 2 - toFrame _ _ (StripBreak.qPt B.A idxN) 0
        linarith
      · -- Reverse triangle inequality: `dist c p_L > 2` and `dist q_{L-1} p_L = 1`!
        have hgt2 := dist_latPt_gt_two_of_ge_five (B.pPt (L : Int)) heL hnorm
        have hpL : latPt (B.pPt (L : Int)) (B.eVec L) (0, 0) = B.pPt (L : Int) := by
          simpa using (isFlatRun_pPt_eq_latPt B hfr (k := L) (le_refl L) (by omega)).symm
        rw [hpL] at hgt2
        have hqp : dist (B.pPt (L : Int)) (B.qPt idxN) = 1 := by
          have := (qPt_dists B.A hidx).2
          rwa [show ((idxN + 1 : Nat) : Int) = (L : Int) by omega] at this
        have htri := dist_triangle (latPt (B.pPt (L : Int)) (B.eVec L) c) (B.qPt idxN) (B.pPt (L : Int))
        rw [dist_comm (B.qPt idxN) (B.pPt (L : Int)), hqp] at htri
        linarith
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfnf
      rcases hfnf with hre | ⟨heq, hnorm⟩
      · rw [← toFrame_dist (o := B.pPt (L : Int)) heL]; apply plane_dist_gt_one_of_coord0
        rw [hre_lat]
        have hq := toFrame_qPt_eq B.A (k := L) (j := idxN) (by omega) hidx
        have hpR := isFlatRun_toFrame_pPt B hfr (k := R + 1) (by omega) (le_refl (R + 1))
        have hp := re_pPt_diff_gt_half_mul B.A (k := L) (a := R + 1) (b := idxN) (by omega) (by omega) (by omega)
        have hq0 := plane_eq_0 hq; have hpR0 := plane_eq_0 hpR
        simp only [PiLp.add_apply, polarVec, Fin.isValue, Matrix.cons_val_zero] at hq0 hpR0 hp
        have hcast1 : ((R + 1 - L : Nat) : ℝ) = (R : ℝ) + 1 - (L : ℝ) := by
          rw [Nat.cast_sub (by omega : L ≤ R + 1)]; push_cast; ring
        have hcast2 : ((idxN - (R + 1) : Nat) : ℝ) = (idxN : ℝ) - (R : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hcR : (3 : ℝ) ≤ 2 * ((R : ℝ) + 1 - (L : ℝ)) + ((idxN : ℝ) - (R : ℝ)) - (twoRe c : ℝ) := by
          exact_mod_cast hre
        have hcr := hcos_right idxN (by omega) hidx
        change 1 < toFrame _ _ (StripBreak.qPt B.A idxN) 0 - (twoRe c : ℝ) / 2
        linarith
      · have hgt2 := dist_latPt_gt_two_of_ge_five (B.pPt (L : Int)) heL hnorm
        have hpR : latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) + 1 - (L : Int), 0) = B.pPt (((R + 1 : Nat) : Int)) := by
          have := (isFlatRun_pPt_eq_latPt B hfr (k := R + 1) (by omega) (le_refl (R + 1))).symm
          simpa [Int.cast_add] using this
        rw [hpR] at hgt2
        have hqp : dist (B.pPt (((R + 1 : Nat) : Int))) (B.qPt idxN) = 1 := by
          have := (qPt_dists B.A hidx).1
          rwa [show (idxN : Int) = ((R + 1 : Nat) : Int) by omega] at this
        have htri := dist_triangle (latPt (B.pPt (L : Int)) (B.eVec L) c) (B.qPt idxN) (B.pPt (((R + 1 : Nat) : Int)))
        rw [dist_comm (B.qPt idxN) _, hqp] at htri
        linarith
  | t idxN =>
    simp only [StripBreakData.baseEmb, isTDef, Bool.and_eq_true, decide_eq_true_eq] at hy
    split_ifs at hy with hidx
    cases Option.some.inj hy
    unfold StripState.flatSepNonflat at hfnf
    simp only [Int.ofNat_eq_natCast] at hfnf
    split_ifs at hfnf with hlt hge
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfnf
      rcases hfnf with hre | ⟨heq, hnorm⟩
      · rw [← toFrame_dist (o := B.pPt (L : Int)) heL]; apply plane_dist_gt_one_of_coord0_rev
        rw [hre_lat]
        have ht := toFrame_tPt_eq B.A (k := L) (j := idxN) (by omega) (by omega)
        have hq := toFrame_qPt_sub_pPt_succ B.A (k := L) (j := idxN) (by omega) (by omega)
        have hp := re_pPt_diff_gt_half_mul B.A (k := L) (a := idxN + 1) (b := L) (by omega) (by omega) (by omega)
        rw [toFrame_self] at hp
        have hcos_t : Real.cos (phiCum B.A L - phiCum B.A (idxN + 1) + Real.pi / 3) ≤ 1 / 2 := by
          rw [← Real.cos_pi_div_three]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [phiCum_mono B.A (show idxN + 1 ≤ L by omega), Real.pi_pos],
             by linarith [phiCum_nonneg B.A (idxN + 1), phiCum_lt B.A (by omega : L ≤ 7), Real.pi_pos]⟩
            (by linarith [phiCum_mono B.A (show idxN + 1 ≤ L by omega)])
        have ht0 := plane_eq_0 ht; have hq0 := plane_eq_0 hq
        simp only [PiLp.add_apply, PiLp.sub_apply, polarVec, Fin.isValue, Matrix.cons_val_zero, zero_sub] at ht0 hq0 hp
        have hcast : ((L - (idxN + 1) : Nat) : ℝ) = (L : ℝ) - (idxN : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hcR : (3 : ℝ) - ((L : ℝ) - (idxN : ℝ) - 1) ≤ (twoRe c : ℝ) := by exact_mod_cast hre
        have hcl := hcos_left idxN (by omega)
        change 1 < (twoRe c : ℝ) / 2 - toFrame _ _ (StripBreak.tPt B.A idxN) 0
        linarith
      · have hgt2 := dist_latPt_gt_two_of_ge_five (B.pPt (L : Int)) heL hnorm
        have hqL : latPt (B.pPt (L : Int)) (B.eVec L) (0, 1) = B.qPt L := by
          simpa using (isFlatRun_qPt_eq_latPt B hfr (k := L) (le_refl L) (by omega)).symm
        rw [hqL] at hgt2
        have htq : dist (B.qPt L) (B.tPt idxN) = 1 := by
          have := (tPt_dists B.A (by omega : idxN ≤ 6)).2
          rwa [show idxN + 1 = L by omega] at this
        have htri := dist_triangle (latPt (B.pPt (L : Int)) (B.eVec L) c) (B.tPt idxN) (B.qPt L)
        rw [dist_comm (B.tPt idxN) _, htq] at htri
        linarith
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfnf
      rcases hfnf with hre | ⟨heq, hnorm⟩
      · rw [← toFrame_dist (o := B.pPt (L : Int)) heL]; apply plane_dist_gt_one_of_coord0
        rw [hre_lat]
        have ht := toFrame_tPt_eq B.A (k := L) (j := idxN) (by omega) (by omega)
        have hq := toFrame_qPt_eq B.A (k := L) (j := idxN) (by omega) (by omega)
        have hpR := isFlatRun_toFrame_pPt B hfr (k := R) (by omega) (by omega)
        have hp := re_pPt_diff_gt_half_mul B.A (k := L) (a := R) (b := idxN) (by omega) (by omega) (by omega)
        have ht0 := plane_eq_0 ht; have hq0 := plane_eq_0 hq; have hpR0 := plane_eq_0 hpR
        simp only [PiLp.add_apply, polarVec, Fin.isValue, Matrix.cons_val_zero] at ht0 hq0 hpR0 hp
        have hcast1 : ((R - L : Nat) : ℝ) = (R : ℝ) - (L : ℝ) := Nat.cast_sub (le_of_lt hfr.1)
        have hcast2 : ((idxN - R : Nat) : ℝ) = (idxN : ℝ) - (R : ℝ) := Nat.cast_sub (by omega)
        have hcR : (3 : ℝ) ≤ 2 * ((R : ℝ) - (L : ℝ)) + ((idxN : ℝ) - (R : ℝ)) + 2 - (twoRe c : ℝ) := by
          exact_mod_cast hre
        have hcr1 := hcos_right idxN (by omega) (by omega)
        have hcr2 := hcos_right (idxN + 1) (by omega) (by omega)
        change 1 < toFrame _ _ (StripBreak.tPt B.A idxN) 0 - (twoRe c : ℝ) / 2
        linarith
      · have hgt2 := dist_latPt_gt_two_of_ge_five (B.pPt (L : Int)) heL hnorm
        have hqR : latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int), 1) = B.qPt R :=
          (isFlatRun_qPt_eq_latPt B hfr (k := R) (le_of_lt hfr.1) (le_refl R)).symm
        rw [hqR] at hgt2
        have htq : dist (B.qPt R) (B.tPt idxN) = 1 := by
          have := (tPt_dists B.A (by omega : idxN ≤ 6)).1
          have hEq : idxN = R := by omega
          subst hEq; exact this
        have htri := dist_triangle (latPt (B.pPt (L : Int)) (B.eVec L) c) (B.tPt idxN) (B.qPt R)
        rw [dist_comm (B.tPt idxN) _, htq] at htri
        linarith
  | _ => simp [StripState.flatSepNonflat] at hfnf

end BreakCoords

/-! ## Section 4: Lemma 3.2 (Break-Pair Degree-Cap Lemma `ext(s_h), ext(r_{h+1}) ≤ 2`) -/

section Lemma32

/-- Helper: `dist (O + polarVec θ) P ^ 2` expanded via polar coordinates of `O - P`. -/
lemma dist_polarVec_sq_eq (O P : Plane) (θ : ℝ) :
    dist (O + polarVec θ) P ^ 2 =
      ((O - P) 0 ^ 2 + (O - P) 1 ^ 2 + 1) +
        2 * ((O - P) 0 * Real.cos θ + (O - P) 1 * Real.sin θ) := by
  rw [plane_dist_sq]
  have hsc := Real.sin_sq_add_cos_sq θ
  change ((O 0 + Real.cos θ) - P 0) ^ 2 + ((O 1 + Real.sin θ) - P 1) ^ 2 = _
  simp only [PiLp.sub_apply]
  linear_combination hsc

/-- **Deriv-free `cos`-quasiconvexity (upper half-plane):**
If `(O - P) 1 < 0` and `0 ≤ a ≤ θ ≤ b ≤ π`, then
`dist (O + polarVec θ) P ≤ max (dist (O + polarVec a) P) (dist (O + polarVec b) P)`. -/
lemma dist_polarVec_upper_le {O P : Plane} (hneg : (O - P) 1 < 0)
    {a θ b : ℝ} (ha0 : 0 ≤ a) (haθ : a ≤ θ) (hθb : θ ≤ b) (hbpi : b ≤ Real.pi) :
    dist (O + polarVec θ) P ≤ max (dist (O + polarVec a) P) (dist (O + polarVec b) P) := by
  set v : Plane := O - P
  have hr2_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by nlinarith [sq_nonneg (v 0)]
  set r : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Real.sq_sqrt (le_of_lt hr2_pos)
  set u : Plane := !₂[v 0 / r, v 1 / r]
  have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    change (v 0 / r) ^ 2 + (v 1 / r) ^ 2 = 1
    have hne : r ≠ 0 := ne_of_gt hr_pos
    field_simp [hne]; linarith
  set φ : ℝ := unitAngle u
  have hφ_mem := unitAngle_mem_Ico hu
  have hcos_φ : Real.cos φ = v 0 / r := cos_unitAngle hu
  have hsin_φ : Real.sin φ = v 1 / r := sin_unitAngle hu
  have hsin_neg : Real.sin φ < 0 := by rw [hsin_φ]; exact div_neg_of_neg_of_pos hneg hr_pos
  have hφ_gt : Real.pi < φ := by
    by_contra hle; push Not at hle
    have hnn := Real.sin_nonneg_of_mem_Icc ⟨hφ_mem.1, hle⟩
    linarith
  set δ : ℝ := φ - Real.pi
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < Real.pi := by dsimp only [δ]; linarith [hφ_mem.2]
  have hdot : ∀ t : ℝ, v 0 * Real.cos t + v 1 * Real.sin t = -(r * Real.cos (t - δ)) := by
    intro t
    have hv0 : v 0 = r * Real.cos φ := by rw [hcos_φ]; field_simp [ne_of_gt hr_pos]
    have hv1 : v 1 = r * Real.sin φ := by rw [hsin_φ]; field_simp [ne_of_gt hr_pos]
    rw [hv0, hv1]
    have hsub : Real.cos (t - φ) = Real.cos t * Real.cos φ + Real.sin t * Real.sin φ := Real.cos_sub t φ
    have hpi : t - φ = (t - δ) - Real.pi := by dsimp only [δ]; ring
    rw [hpi, Real.cos_sub_pi] at hsub
    linear_combination -r * hsub
  have hcos_ge : min (Real.cos (a - δ)) (Real.cos (b - δ)) ≤ Real.cos (θ - δ) := by
    by_cases hθδ : θ ≤ δ
    · have h1 : Real.cos (δ - a) ≤ Real.cos (δ - θ) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      rw [← Real.cos_neg (a - δ), ← Real.cos_neg (θ - δ)]
      have he1 : -(a - δ) = δ - a := by ring
      have he2 : -(θ - δ) = δ - θ := by ring
      rw [he1, he2]; exact le_trans (min_le_left _ _) h1
    · push Not at hθδ
      have h1 : Real.cos (b - δ) ≤ Real.cos (θ - δ) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      exact le_trans (min_le_right _ _) h1
  rcases le_or_gt (Real.cos (a - δ)) (Real.cos (b - δ)) with hmin | hmin
  · have hcle : Real.cos (a - δ) ≤ Real.cos (θ - δ) := by rwa [min_eq_left hmin] at hcos_ge
    have hsq : dist (O + polarVec θ) P ^ 2 ≤ dist (O + polarVec a) P ^ 2 := by
      rw [dist_polarVec_sq_eq, dist_polarVec_sq_eq, hdot θ, hdot a]; nlinarith
    have hle : dist (O + polarVec θ) P ≤ dist (O + polarVec a) P := by
      nlinarith [dist_nonneg (x := O + polarVec θ) (y := P), dist_nonneg (x := O + polarVec a) (y := P)]
    exact le_trans hle (le_max_left _ _)
  · have hcle : Real.cos (b - δ) ≤ Real.cos (θ - δ) := by rwa [min_eq_right (le_of_lt hmin)] at hcos_ge
    have hsq : dist (O + polarVec θ) P ^ 2 ≤ dist (O + polarVec b) P ^ 2 := by
      rw [dist_polarVec_sq_eq, dist_polarVec_sq_eq, hdot θ, hdot b]; nlinarith
    have hle : dist (O + polarVec θ) P ≤ dist (O + polarVec b) P := by
      nlinarith [dist_nonneg (x := O + polarVec θ) (y := P), dist_nonneg (x := O + polarVec b) (y := P)]
    exact le_trans hle (le_max_right _ _)

/-- **Strict interior `cos`-quasiconvexity (upper half-plane):**
If `(O - P) 1 < 0` and `0 ≤ a < θ < b ≤ π`, then
`dist (O + polarVec θ) P < max (dist (O + polarVec a) P) (dist (O + polarVec b) P)` strictly! -/
lemma dist_polarVec_upper_lt {O P : Plane} (hneg : (O - P) 1 < 0)
    {a θ b : ℝ} (ha0 : 0 ≤ a) (haθ : a < θ) (hθb : θ < b) (hbpi : b ≤ Real.pi) :
    dist (O + polarVec θ) P < max (dist (O + polarVec a) P) (dist (O + polarVec b) P) := by
  set v : Plane := O - P
  have hr2_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by nlinarith [sq_nonneg (v 0)]
  set r : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Real.sq_sqrt (le_of_lt hr2_pos)
  set u : Plane := !₂[v 0 / r, v 1 / r]
  have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    change (v 0 / r) ^ 2 + (v 1 / r) ^ 2 = 1
    have hne : r ≠ 0 := ne_of_gt hr_pos
    field_simp [hne]; linarith
  set φ : ℝ := unitAngle u
  have hφ_mem := unitAngle_mem_Ico hu
  have hcos_φ : Real.cos φ = v 0 / r := cos_unitAngle hu
  have hsin_φ : Real.sin φ = v 1 / r := sin_unitAngle hu
  have hsin_neg : Real.sin φ < 0 := by rw [hsin_φ]; exact div_neg_of_neg_of_pos hneg hr_pos
  have hφ_gt : Real.pi < φ := by
    by_contra hle; push Not at hle
    have hnn := Real.sin_nonneg_of_mem_Icc ⟨hφ_mem.1, hle⟩
    linarith
  set δ : ℝ := φ - Real.pi
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < Real.pi := by dsimp only [δ]; linarith [hφ_mem.2]
  have hdot : ∀ t : ℝ, v 0 * Real.cos t + v 1 * Real.sin t = -(r * Real.cos (t - δ)) := by
    intro t
    have hv0 : v 0 = r * Real.cos φ := by rw [hcos_φ]; field_simp [ne_of_gt hr_pos]
    have hv1 : v 1 = r * Real.sin φ := by rw [hsin_φ]; field_simp [ne_of_gt hr_pos]
    rw [hv0, hv1]
    have hsub : Real.cos (t - φ) = Real.cos t * Real.cos φ + Real.sin t * Real.sin φ := Real.cos_sub t φ
    have hpi : t - φ = (t - δ) - Real.pi := by dsimp only [δ]; ring
    rw [hpi, Real.cos_sub_pi] at hsub
    linear_combination -r * hsub
  by_cases hθδ : θ ≤ δ
  · have h1 : Real.cos (δ - a) < Real.cos (δ - θ) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hclt : Real.cos (a - δ) < Real.cos (θ - δ) := by
      rw [← Real.cos_neg (a - δ), ← Real.cos_neg (θ - δ)]
      have he1 : -(a - δ) = δ - a := by ring
      have he2 : -(θ - δ) = δ - θ := by ring
      rwa [he1, he2]
    have hsq : dist (O + polarVec θ) P ^ 2 < dist (O + polarVec a) P ^ 2 := by
      rw [dist_polarVec_sq_eq, dist_polarVec_sq_eq, hdot θ, hdot a]; nlinarith
    have hlt : dist (O + polarVec θ) P < dist (O + polarVec a) P := by
      nlinarith [dist_nonneg (x := O + polarVec θ) (y := P), dist_nonneg (x := O + polarVec a) (y := P)]
    exact lt_of_lt_of_le hlt (le_max_left _ _)
  · push Not at hθδ
    have hclt : Real.cos (b - δ) < Real.cos (θ - δ) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hsq : dist (O + polarVec θ) P ^ 2 < dist (O + polarVec b) P ^ 2 := by
      rw [dist_polarVec_sq_eq, dist_polarVec_sq_eq, hdot θ, hdot b]; nlinarith
    have hlt : dist (O + polarVec θ) P < dist (O + polarVec b) P := by
      nlinarith [dist_nonneg (x := O + polarVec θ) (y := P), dist_nonneg (x := O + polarVec b) (y := P)]
    exact lt_of_lt_of_le hlt (le_max_right _ _)

/-- **Deriv-free `cos`-quasiconvexity (right half-plane):**
If `(O - P) 0 < 0` and `-π/2 ≤ a ≤ θ ≤ b ≤ π/2`, then
`dist (O + polarVec θ) P ≤ max (dist (O + polarVec a) P) (dist (O + polarVec b) P)`. -/
lemma dist_polarVec_rightHalf_le {O P : Plane} (hneg : (O - P) 0 < 0)
    {a θ b : ℝ} (ha : -(Real.pi / 2) ≤ a) (haθ : a ≤ θ) (hθb : θ ≤ b) (hb : b ≤ Real.pi / 2) :
    dist (O + polarVec θ) P ≤ max (dist (O + polarVec a) P) (dist (O + polarVec b) P) := by
  let rot90 : Plane → Plane := fun x => !₂[-x 1, x 0]
  have hrot_dist : ∀ x y : Plane, dist (rot90 x) (rot90 y) = dist x y := fun x y => by
    have hsq : dist (rot90 x) (rot90 y) ^ 2 = dist x y ^ 2 := by
      rw [plane_dist_sq, plane_dist_sq]
      change (-x 1 - -y 1) ^ 2 + (x 0 - y 0) ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2; ring
    nlinarith [dist_nonneg (x := rot90 x) (y := rot90 y), dist_nonneg (x := x) (y := y)]
  have hrot_p : ∀ t : ℝ, rot90 (O + polarVec t) = rot90 O + polarVec (t + Real.pi / 2) := by
    intro t; ext c; fin_cases c
    · simp only [rot90, PiLp.add_apply, polarVec, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_add_pi_div_two]; ring
    · simp only [rot90, PiLp.add_apply, polarVec, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_zero, Real.sin_add_pi_div_two]
  have hneg' : (rot90 O - rot90 P) 1 < 0 := by
    simp only [PiLp.sub_apply, rot90, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp only [PiLp.sub_apply] at hneg
    linarith
  have h := dist_polarVec_upper_le hneg' (a := a + Real.pi / 2) (θ := θ + Real.pi / 2) (b := b + Real.pi / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [← hrot_p θ, ← hrot_p a, ← hrot_p b, hrot_dist, hrot_dist, hrot_dist] at h
  exact h

/-- Helper: `dist (polarVec a) (polarVec b) ^ 2 = 2 - 2 cos (a - b)`. -/
lemma dist_polarVec_polarVec_sq (a b : ℝ) :
    dist (polarVec a) (polarVec b) ^ 2 = 2 - 2 * Real.cos (a - b) := by
  rw [plane_dist_sq]
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  have hsub := Real.cos_sub a b
  change (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 = _
  linear_combination h1 + h2 + 2 * hsub
end Lemma32

end Erdos1066.Lower5_19.ClassI

