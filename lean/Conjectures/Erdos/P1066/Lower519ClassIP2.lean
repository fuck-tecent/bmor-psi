import Conjectures.Erdos.P1066.Lower519StripBreak
import Conjectures.Erdos.P1066.Lower519ClassIP1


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
section Lemma32

/-- Shared exact helper for Lemma 3.2 Corner `(1,1)` right endpoint AND Step 4(1) top endpoint:
`|polarVec τ_h + polarVec (2π/3) - polarVec (π/3 - τ_1)| < 1` for `0 ≤ τ_h, 0 < τ_1, τ_h + τ_1 < π/3`. -/
lemma lemma_3_2_shared_triple_lt_one {τ_h τ_1 : ℝ}
    (hτh : 0 ≤ τ_h) (hτ1 : 0 < τ_1) (hsum : τ_h + τ_1 < Real.pi / 3) :
    dist (polarVec τ_h) (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1)) < 1 := by
  have hpi := Real.pi_pos
  set L : ℝ := 2 * Real.cos (Real.pi / 3 - τ_h / 2)
  set β : ℝ := τ_h / 2 + τ_1
  have hL_pos : 0 < L := by
    dsimp only [L]
    have hc : 0 < Real.cos (Real.pi / 3 - τ_h / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    linarith
  have hcos_lt : Real.cos (Real.pi / 3 - τ_h / 2) < Real.cos β :=
    Real.strictAntiOn_cos ⟨by dsimp only [β]; linarith, by dsimp only [β]; linarith⟩
      ⟨by linarith, by linarith⟩ (by dsimp only [β]; linarith)
  have hsum_vec : polarVec τ_h - polarVec (-(Real.pi / 3)) =
      !₂[L * Real.cos (Real.pi / 3 + τ_h / 2), L * Real.sin (Real.pi / 3 + τ_h / 2)] := by
    have hneg : -(polarVec (-(Real.pi / 3))) = polarVec (2 * Real.pi / 3) := by
      rw [polarVec_neg]; congr 1; ring
    have hadd : polarVec τ_h - polarVec (-(Real.pi / 3)) = polarVec τ_h + polarVec (2 * Real.pi / 3) := by
      rw [sub_eq_add_neg, hneg]
    rw [hadd]
    ext c; fin_cases c
    · simp only [PiLp.add_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      have hc := Real.cos_add_cos (2 * Real.pi / 3) τ_h
      rw [show (2 * Real.pi / 3 + τ_h) / 2 = Real.pi / 3 + τ_h / 2 by ring,
          show (2 * Real.pi / 3 - τ_h) / 2 = Real.pi / 3 - τ_h / 2 by ring] at hc
      dsimp only [L]; linarith
    · simp only [PiLp.add_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hs := Real.sin_add_sin (2 * Real.pi / 3) τ_h
      rw [show (2 * Real.pi / 3 + τ_h) / 2 = Real.pi / 3 + τ_h / 2 by ring,
          show (2 * Real.pi / 3 - τ_h) / 2 = Real.pi / 3 - τ_h / 2 by ring] at hs
      dsimp only [L]; linarith
  have hsq : dist (polarVec τ_h) (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1)) ^ 2 < 1 := by
    have hdiff : polarVec τ_h - (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1)) =
        (polarVec τ_h - polarVec (-(Real.pi / 3))) - polarVec (Real.pi / 3 - τ_1) := by abel
    have hd_eq : dist (polarVec τ_h) (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1)) ^ 2 =
        (polarVec τ_h - (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1))) 0 ^ 2 +
        (polarVec τ_h - (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1))) 1 ^ 2 := by
      rw [plane_dist_sq]; simp only [PiLp.sub_apply]
    rw [hd_eq, hdiff, hsum_vec]
    simp only [PiLp.sub_apply, polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := Real.sin_sq_add_cos_sq (Real.pi / 3 + τ_h / 2)
    have h2 := Real.sin_sq_add_cos_sq (Real.pi / 3 - τ_1)
    have hsub := Real.cos_sub (Real.pi / 3 + τ_h / 2) (Real.pi / 3 - τ_1)
    rw [show Real.pi / 3 + τ_h / 2 - (Real.pi / 3 - τ_1) = β by dsimp only [β]; ring] at hsub
    have hid : (L * Real.cos (Real.pi / 3 + τ_h / 2) - Real.cos (Real.pi / 3 - τ_1)) ^ 2 +
        (L * Real.sin (Real.pi / 3 + τ_h / 2) - Real.sin (Real.pi / 3 - τ_1)) ^ 2 =
        1 + L * (L - 2 * Real.cos β) := by
      linear_combination L ^ 2 * h1 + h2 + 2 * L * hsub
    rw [hid]; nlinarith
  nlinarith [dist_nonneg (x := polarVec τ_h) (y := polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1))]

/-- Helper: `q_1 = polarVec (-π/3) + polarVec (π/3 - τ_1) = 2 cos (π/3 - τ_1/2) * polarVec (-τ_1/2)`. -/
lemma q1_polar_form (τ_1 : ℝ) :
    polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) =
      !₂[2 * Real.cos (Real.pi / 3 - τ_1 / 2) * Real.cos (-(τ_1 / 2)),
         2 * Real.cos (Real.pi / 3 - τ_1 / 2) * Real.sin (-(τ_1 / 2))] := by
  ext c; fin_cases c
  · simp only [PiLp.add_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    have hc := Real.cos_add_cos (Real.pi / 3 - τ_1) (-(Real.pi / 3))
    rw [show (Real.pi / 3 - τ_1 + -(Real.pi / 3)) / 2 = -(τ_1 / 2) by ring,
        show (Real.pi / 3 - τ_1 - -(Real.pi / 3)) / 2 = Real.pi / 3 - τ_1 / 2 by ring] at hc
    linarith
  · simp only [PiLp.add_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hs := Real.sin_add_sin (Real.pi / 3 - τ_1) (-(Real.pi / 3))
    rw [show (Real.pi / 3 - τ_1 + -(Real.pi / 3)) / 2 = -(τ_1 / 2) by ring,
        show (Real.pi / 3 - τ_1 - -(Real.pi / 3)) / 2 = Real.pi / 3 - τ_1 / 2 by ring] at hs
    linarith

/-- Helper: `x + y ≥ 2L + π/3` from `1 ≤ (2 cos L - cos y - cos x)^2 + (sin y - sin x)^2`
(standalone copy of `break_xy_lower` for coordinate-space Lemma 3.2). -/
lemma break_xy_lower_aux {L x y : ℝ}
    (hL1 : Real.pi / 6 < L) (hL2 : L ≤ Real.pi / 3)
    (hx : L < x) (hy : L < y)
    (hdist : 1 ≤ (2 * Real.cos L - Real.cos y - Real.cos x) ^ 2 + (Real.sin y - Real.sin x) ^ 2) :
    2 * L + Real.pi / 3 ≤ x + y := by
  by_contra hlt; push Not at hlt
  set u := (x + y) / 2
  set v := (x - y) / 2
  have hu1 : L < u := by dsimp only [u]; linarith
  have hu2 : u < L + Real.pi / 6 := by dsimp only [u]; linarith
  have hv_le : |v| ≤ u - L := by
    dsimp only [u, v]; rw [abs_le]; constructor <;> linarith
  have hcos_u_pos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_L_pos : 0 < Real.cos L :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_v : Real.cos (u - L) ≤ Real.cos v := by
    have h1 := Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg v, by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith [Real.pi_pos]⟩ hv_le
    rwa [Real.cos_abs] at h1
  have hid1 : (2 * Real.cos L - Real.cos y - Real.cos x) ^ 2 + (Real.sin y - Real.sin x) ^ 2 =
      4 * Real.cos L ^ 2 + 4 * Real.cos u ^ 2 - 8 * Real.cos L * Real.cos u * Real.cos v := by
    have hx_eq : x = u + v := by dsimp only [u, v]; ring
    have hy_eq : y = u - v := by dsimp only [u, v]; ring
    rw [hx_eq, hy_eq, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    have hsc_v := Real.sin_sq_add_cos_sq v
    linear_combination 4 * Real.cos u ^ 2 * hsc_v
  have hsq_lt : (2 * Real.cos L - Real.cos y - Real.cos x) ^ 2 + (Real.sin y - Real.sin x) ^ 2 < 1 := by
    rw [hid1]
    have hle1 : 4 * Real.cos L ^ 2 + 4 * Real.cos u ^ 2 - 8 * Real.cos L * Real.cos u * Real.cos v ≤
        4 * Real.cos L ^ 2 + 4 * Real.cos u ^ 2 - 8 * Real.cos L * Real.cos u * Real.cos (u - L) := by
      nlinarith [mul_pos hcos_L_pos hcos_u_pos]
    have hid2 : 4 * Real.cos L ^ 2 + 4 * Real.cos u ^ 2 - 8 * Real.cos L * Real.cos u * Real.cos (u - L) =
        4 * Real.sin (u - L) ^ 2 := by
      have hsc_u := Real.sin_sq_add_cos_sq u
      have hsc_L := Real.sin_sq_add_cos_sq L
      rw [Real.cos_sub u L, Real.sin_sub u L]
      linear_combination -4 * Real.cos u ^ 2 * hsc_L - 4 * Real.cos L ^ 2 * hsc_u
    have hsin_lt : Real.sin (u - L) < 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    have hsin_pos : 0 < Real.sin (u - L) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    nlinarith
  linarith

/-- Helper: Lemma 3.2 Corner `(1, 0)` (`θ_s = π/3 + τ_h, θ_r = 2π/3`). -/
lemma lemma_3_2_corner10 {τ_h τ_1 : ℝ}
    (hτh : 0 ≤ τ_h) (hτ1 : 0 < τ_1) (hsum : τ_h + τ_1 < Real.pi / 3) :
    dist (polarVec (Real.pi / 3 + τ_h) + polarVec τ_h) (polarVec (Real.pi / 3 - τ_1)) < 1 := by
  have hpi := Real.pi_pos
  set δs := τ_h + τ_1
  have heτ : (polarVec τ_h) 0 ^ 2 + (polarVec τ_h) 1 ^ 2 = 1 := by
    change Real.cos τ_h ^ 2 + Real.sin τ_h ^ 2 = 1; linarith [Real.sin_sq_add_cos_sq τ_h]
  have hsq : dist (polarVec (Real.pi / 3 + τ_h) + polarVec τ_h) (polarVec (Real.pi / 3 - τ_1)) ^ 2 < 1 := by
    rw [← rotBack_dist heτ, plane_dist_sq]
    have h1 : rotBack (polarVec τ_h) (polarVec (Real.pi / 3 + τ_h) + polarVec τ_h) =
        polarVec (Real.pi / 3) + polarVec 0 := by
      rw [rotBack_add, rotBack_polarVec, rotBack_polarVec]
      rw [show Real.pi / 3 + τ_h - τ_h = Real.pi / 3 by ring, sub_self]
    have h2 : rotBack (polarVec τ_h) (polarVec (Real.pi / 3 - τ_1)) =
        polarVec (Real.pi / 3 - δs) := by
      rw [rotBack_polarVec]; congr 1; dsimp only [δs]; ring
    rw [h1, h2]
    simp only [PiLp.add_apply, polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_zero, Real.sin_zero, add_zero]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 3 - δs)
    have hcc : Real.cos (Real.pi / 3 - δs) = 1 / 2 * Real.cos δs + Real.sqrt 3 / 2 * Real.sin δs := by
      rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hss : Real.sin (Real.pi / 3 - δs) = Real.sqrt 3 / 2 * Real.cos δs - 1 / 2 * Real.sin δs := by
      rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    have hcos_sh : Real.cos (δs - Real.pi / 6) = Real.sqrt 3 / 2 * Real.cos δs + 1 / 2 * Real.sin δs := by
      rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
    have hcos_gt : Real.sqrt 3 / 2 < Real.cos (δs - Real.pi / 6) := by
      rw [← Real.cos_pi_div_six, ← Real.cos_abs (δs - Real.pi / 6)]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _, by rw [abs_le]; constructor <;> linarith⟩
        ⟨by linarith, by linarith⟩ (by rw [abs_lt]; constructor <;> dsimp only [δs] <;> linarith)
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hid : (1 / 2 + 1 - Real.cos (Real.pi / 3 - δs)) ^ 2 +
        (Real.sqrt 3 / 2 - Real.sin (Real.pi / 3 - δs)) ^ 2 =
        4 - 2 * Real.sqrt 3 * Real.cos (δs - Real.pi / 6) := by
      linear_combination hsc + (1 / 4) * h3 - 3 * hcc - Real.sqrt 3 * hss +
        2 * Real.sqrt 3 * hcos_sh + (1 / 2) * Real.cos δs * h3
    rw [hid]; nlinarith
  nlinarith [dist_nonneg (x := polarVec (Real.pi / 3 + τ_h) + polarVec τ_h) (y := polarVec (Real.pi / 3 - τ_1))]

/-- Helper: Lemma 3.2 Corner `(0, 1)` (`θ_s = π/3 - τ_1, θ_r = 2π/3 - τ_1 - τ_2`). -/
lemma lemma_3_2_corner01 {τ_h τ_1 τ_2 : ℝ}
    (hτh : 0 ≤ τ_h) (hτ1 : 0 < τ_1) (hτ2 : 0 ≤ τ_2) (hsum : τ_h + τ_1 + τ_2 < Real.pi / 3) :
    dist (polarVec (Real.pi / 3 - τ_1) + polarVec τ_h)
      (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1 - τ_2)) < 1 := by
  have hpi := Real.pi_pos
  set δr := τ_1 + τ_2
  have hdiff : (polarVec (Real.pi / 3 - τ_1) + polarVec τ_h) -
      (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1 - τ_2)) =
      polarVec τ_h + polarVec (2 * Real.pi / 3) - polarVec (2 * Real.pi / 3 - δr) := by
    have hneg := polarVec_neg (-(Real.pi / 3))
    rw [show -(Real.pi / 3) + Real.pi = 2 * Real.pi / 3 by ring] at hneg
    dsimp only [δr]
    rw [show 2 * Real.pi / 3 - τ_1 - τ_2 = 2 * Real.pi / 3 - (τ_1 + τ_2) by ring, ← hneg]; abel
  have hsq : dist (polarVec (Real.pi / 3 - τ_1) + polarVec τ_h)
      (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1 - τ_2)) ^ 2 < 1 := by
    have hd : dist (polarVec (Real.pi / 3 - τ_1) + polarVec τ_h)
        (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1 - τ_2)) ^ 2 =
        ((polarVec (Real.pi / 3 - τ_1) + polarVec τ_h) -
          (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1 - τ_2))) 0 ^ 2 +
        ((polarVec (Real.pi / 3 - τ_1) + polarVec τ_h) -
          (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1 - τ_2))) 1 ^ 2 := by
      rw [plane_dist_sq]; simp only [PiLp.sub_apply]
    rw [hd, hdiff]
    simp only [PiLp.add_apply, PiLp.sub_apply, polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := Real.sin_sq_add_cos_sq τ_h
    have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi / 3)
    have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi / 3 - δr)
    have hc1 := Real.cos_sub (2 * Real.pi / 3) τ_h
    have hc2 := Real.cos_sub (2 * Real.pi / 3 - δr) τ_h
    have hc3 := Real.cos_sub (2 * Real.pi / 3) (2 * Real.pi / 3 - δr)
    rw [show 2 * Real.pi / 3 - (2 * Real.pi / 3 - δr) = δr by ring] at hc3
    have hcd := Real.cos_sub_cos (2 * Real.pi / 3 - τ_h) (2 * Real.pi / 3 - δr - τ_h)
    rw [show (2 * Real.pi / 3 - τ_h + (2 * Real.pi / 3 - δr - τ_h)) / 2 = 2 * Real.pi / 3 - τ_h - δr / 2 by ring,
        show (2 * Real.pi / 3 - τ_h - (2 * Real.pi / 3 - δr - τ_h)) / 2 = δr / 2 by ring] at hcd
    have hcosδ : Real.cos δr = 1 - 2 * Real.sin (δr / 2) ^ 2 := by
      have := Real.cos_two_mul' (δr / 2); rw [show 2 * (δr / 2) = δr by ring] at this
      linarith [Real.sin_sq_add_cos_sq (δr / 2)]
    have hid : (Real.cos τ_h + Real.cos (2 * Real.pi / 3) - Real.cos (2 * Real.pi / 3 - δr)) ^ 2 +
        (Real.sin τ_h + Real.sin (2 * Real.pi / 3) - Real.sin (2 * Real.pi / 3 - δr)) ^ 2 =
        1 + 4 * Real.sin (δr / 2) * (Real.sin (δr / 2) - Real.sin (2 * Real.pi / 3 - τ_h - δr / 2)) := by
      linear_combination h1 + h2 + h3 - 2 * hc1 + 2 * hc2 + 2 * hc3 + 2 * hcd - 2 * hcosδ
    rw [hid]
    have hsin1 : 0 < Real.sin (δr / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by dsimp only [δr]; linarith) (by dsimp only [δr]; linarith)
    have hlt_sin : Real.sin (δr / 2) < Real.sin (2 * Real.pi / 3 - τ_h - δr / 2) := by
      by_cases hle : 2 * Real.pi / 3 - τ_h - δr / 2 ≤ Real.pi / 2
      · exact Real.strictMonoOn_sin ⟨by dsimp only [δr]; linarith, by dsimp only [δr]; linarith⟩
          ⟨by linarith, hle⟩ (by dsimp only [δr]; linarith)
      · push Not at hle
        rw [← Real.sin_pi_sub (2 * Real.pi / 3 - τ_h - δr / 2)]
        exact Real.strictMonoOn_sin ⟨by dsimp only [δr]; linarith, by dsimp only [δr]; linarith⟩
          ⟨by linarith, by linarith⟩ (by dsimp only [δr]; linarith)
    nlinarith
  nlinarith [dist_nonneg (x := polarVec (Real.pi / 3 - τ_1) + polarVec τ_h)
    (y := polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1 - τ_2))]

/-- Helper: Lemma 3.2 Corner `(1, 1)` `τ_2 = 0` endpoint (`θ_s = π/3 + τ_h, θ_r = 2π/3 - τ_1`). -/
lemma lemma_3_2_corner11_hi {τ_h τ_1 : ℝ}
    (hτh : 0 ≤ τ_h) (hτ1 : 0 < τ_1) (hsum : τ_h + τ_1 < Real.pi / 3) :
    dist (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1))
      (polarVec (Real.pi / 3 + τ_h) + polarVec τ_h) < 1 := by
  have hpi := Real.pi_pos
  set σ := τ_h + τ_1
  set R := 2 * Real.sqrt 3 * Real.sin (Real.pi / 6 - σ / 2)
  set α := Real.pi / 6 + (τ_h - τ_1) / 2
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hR_pos : 0 < R := by
    dsimp only [R]
    have := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 6 - σ / 2)
      (by dsimp only [σ]; linarith) (by dsimp only [σ]; linarith)
    positivity
  have hvec : (polarVec (Real.pi / 3 + τ_h) + polarVec τ_h) -
      (polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1)) =
      !₂[R * Real.cos (-(Real.pi / 6) + (τ_h - τ_1) / 2), R * Real.sin (-(Real.pi / 6) + (τ_h - τ_1) / 2)] := by
    have hsum1 : polarVec (Real.pi / 3 + τ_h) + polarVec τ_h =
        !₂[Real.sqrt 3 * Real.cos (Real.pi / 6 + τ_h), Real.sqrt 3 * Real.sin (Real.pi / 6 + τ_h)] := by
      ext c; fin_cases c
      · simp only [PiLp.add_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        have hc := Real.cos_add_cos (Real.pi / 3 + τ_h) τ_h
        rw [show (Real.pi / 3 + τ_h + τ_h) / 2 = Real.pi / 6 + τ_h by ring,
            show (Real.pi / 3 + τ_h - τ_h) / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six] at hc
        linarith
      · simp only [PiLp.add_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hs := Real.sin_add_sin (Real.pi / 3 + τ_h) τ_h
        rw [show (Real.pi / 3 + τ_h + τ_h) / 2 = Real.pi / 6 + τ_h by ring,
            show (Real.pi / 3 + τ_h - τ_h) / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six] at hs
        linarith
    have hsum2 : polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1) =
        !₂[Real.sqrt 3 * Real.cos (Real.pi / 2 - τ_1), Real.sqrt 3 * Real.sin (Real.pi / 2 - τ_1)] := by
      ext c; fin_cases c
      · simp only [PiLp.add_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        have hc := Real.cos_add_cos (2 * Real.pi / 3 - τ_1) (Real.pi / 3 - τ_1)
        rw [show (2 * Real.pi / 3 - τ_1 + (Real.pi / 3 - τ_1)) / 2 = Real.pi / 2 - τ_1 by ring,
            show (2 * Real.pi / 3 - τ_1 - (Real.pi / 3 - τ_1)) / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six] at hc
        linarith
      · simp only [PiLp.add_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hs := Real.sin_add_sin (2 * Real.pi / 3 - τ_1) (Real.pi / 3 - τ_1)
        rw [show (2 * Real.pi / 3 - τ_1 + (Real.pi / 3 - τ_1)) / 2 = Real.pi / 2 - τ_1 by ring,
            show (2 * Real.pi / 3 - τ_1 - (Real.pi / 3 - τ_1)) / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six] at hs
        linarith
    rw [hsum1, hsum2]
    ext c; fin_cases c
    · simp only [PiLp.sub_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      have hc := Real.cos_sub_cos (Real.pi / 6 + τ_h) (Real.pi / 2 - τ_1)
      rw [show (Real.pi / 6 + τ_h + (Real.pi / 2 - τ_1)) / 2 = Real.pi / 3 + (τ_h - τ_1) / 2 by ring,
          show (Real.pi / 6 + τ_h - (Real.pi / 2 - τ_1)) / 2 = -(Real.pi / 6 - σ / 2) by dsimp only [σ]; ring,
          Real.sin_neg] at hc
      have hsc : Real.sin (Real.pi / 3 + (τ_h - τ_1) / 2) = Real.cos (-(Real.pi / 6) + (τ_h - τ_1) / 2) := by
        rw [show Real.pi / 3 + (τ_h - τ_1) / 2 = (-(Real.pi / 6) + (τ_h - τ_1) / 2) + Real.pi / 2 by ring,
            Real.sin_add_pi_div_two]
      rw [hsc] at hc; dsimp only [R]; linear_combination Real.sqrt 3 * hc
    · simp only [PiLp.sub_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hs := Real.sin_sub_sin (Real.pi / 6 + τ_h) (Real.pi / 2 - τ_1)
      rw [show (Real.pi / 6 + τ_h + (Real.pi / 2 - τ_1)) / 2 = Real.pi / 3 + (τ_h - τ_1) / 2 by ring,
          show (Real.pi / 6 + τ_h - (Real.pi / 2 - τ_1)) / 2 = -(Real.pi / 6 - σ / 2) by dsimp only [σ]; ring,
          Real.sin_neg] at hs
      have hcs : Real.cos (Real.pi / 3 + (τ_h - τ_1) / 2) = -(Real.sin (-(Real.pi / 6) + (τ_h - τ_1) / 2)) := by
        rw [show Real.pi / 3 + (τ_h - τ_1) / 2 = (-(Real.pi / 6) + (τ_h - τ_1) / 2) + Real.pi / 2 by ring,
            Real.cos_add_pi_div_two]
      rw [hcs] at hs; dsimp only [R]; linear_combination Real.sqrt 3 * hs
  have hsq : dist (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1))
      (polarVec (Real.pi / 3 + τ_h) + polarVec τ_h) ^ 2 < 1 := by
    rw [dist_comm]
    have hdiff : (polarVec (Real.pi / 3 + τ_h) + polarVec τ_h) -
        (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1)) =
        ((polarVec (Real.pi / 3 + τ_h) + polarVec τ_h) - (polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1))) -
        polarVec (-(Real.pi / 3)) := by abel
    have hd : dist (polarVec (Real.pi / 3 + τ_h) + polarVec τ_h)
        (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1)) ^ 2 =
        ((polarVec (Real.pi / 3 + τ_h) + polarVec τ_h) -
          (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1))) 0 ^ 2 +
        ((polarVec (Real.pi / 3 + τ_h) + polarVec τ_h) -
          (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1))) 1 ^ 2 := by
      rw [plane_dist_sq]; simp only [PiLp.sub_apply]
    rw [hd, hdiff, hvec]
    simp only [PiLp.sub_apply, polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := Real.sin_sq_add_cos_sq (-(Real.pi / 6) + (τ_h - τ_1) / 2)
    have h2 := Real.sin_sq_add_cos_sq (-(Real.pi / 3))
    have hsub := Real.cos_sub (-(Real.pi / 6) + (τ_h - τ_1) / 2) (-(Real.pi / 3))
    rw [show -(Real.pi / 6) + (τ_h - τ_1) / 2 - -(Real.pi / 3) = α by dsimp only [α]; ring] at hsub
    have hid : (R * Real.cos (-(Real.pi / 6) + (τ_h - τ_1) / 2) - Real.cos (-(Real.pi / 3))) ^ 2 +
        (R * Real.sin (-(Real.pi / 6) + (τ_h - τ_1) / 2) - Real.sin (-(Real.pi / 3))) ^ 2 =
        1 + R * (R - 2 * Real.cos α) := by
      linear_combination R ^ 2 * h1 + h2 + 2 * R * hsub
    rw [hid]
    have hcos_ge : Real.cos (Real.pi / 6 + σ / 2) ≤ Real.cos α :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by dsimp only [α]; linarith, by dsimp only [α]; linarith⟩
        ⟨by dsimp only [σ]; linarith, by dsimp only [σ]; linarith⟩
        (by dsimp only [α, σ]; linarith)
    have hdiff_R : R - 2 * Real.cos (Real.pi / 6 + σ / 2) = -(2 * Real.sin (σ / 2)) := by
      dsimp only [R]
      rw [Real.sin_sub, Real.cos_add, Real.sin_pi_div_six, Real.cos_pi_div_six]
      linear_combination -(Real.sin (σ / 2)) * h3
    have hsinσ : 0 < Real.sin (σ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by dsimp only [σ]; linarith) (by dsimp only [σ]; linarith)
    nlinarith
  nlinarith [dist_nonneg (x := polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3 - τ_1))
    (y := polarVec (Real.pi / 3 + τ_h) + polarVec τ_h)]

/-- **Lemma 3.2 Step 3:** On the half-open parameter box, the top endpoint `x* = polarVec θ_s + polarVec τ_h`
satisfies `dist x* r_1 < 1` strictly! -/
lemma lemma_3_2_top_lt_one {τ_h τ_1 τ_2 θ_s θ_r : ℝ}
    (hτh : 0 ≤ τ_h) (hτ1 : 0 < τ_1) (hτ2 : 0 ≤ τ_2)
    (hsum : τ_h + τ_1 + τ_2 < Real.pi / 3)
    (hθs_lo : Real.pi / 3 - τ_1 < θ_s) (hθs_hi : θ_s ≤ Real.pi / 3 + τ_h)
    (hθr_lo : 2 * Real.pi / 3 - τ_1 - τ_2 ≤ θ_r) (hθr_hi : θ_r < 2 * Real.pi / 3) :
    let q1 : Plane := polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1)
    dist (polarVec θ_s + polarVec τ_h) (q1 + polarVec θ_r) < 1 := by
  have hpi := Real.pi_pos
  set q1 : Plane := polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1)
  set c1 : Plane := polarVec τ_h
  have hq1_im_neg : q1 1 < 0 := by
    change Real.sin (-(Real.pi / 3)) + Real.sin (Real.pi / 3 - τ_1) < 0
    rw [Real.sin_neg]
    have hlt : Real.sin (Real.pi / 3 - τ_1) < Real.sin (Real.pi / 3) :=
      Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    linarith
  have hsin_r_ge : ∀ t : ℝ, Real.pi / 3 < t → t ≤ 2 * Real.pi / 3 → Real.sqrt 3 / 2 ≤ Real.sin t := by
    intro t ht1 ht2
    by_cases hle : t ≤ Real.pi / 2
    · rw [← Real.sin_pi_div_three]
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hle⟩ (le_of_lt ht1)
    · push Not at hle
      rw [← Real.sin_pi_div_three, ← Real.sin_pi_sub t]
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hc1_neg : ∀ t : ℝ, Real.pi / 3 < t → t ≤ 2 * Real.pi / 3 → (c1 - (q1 + polarVec t)) 1 < 0 := by
    intro t ht1 ht2
    have hsr := hsin_r_ge t ht1 ht2
    have hsin_lt : Real.sin τ_h < Real.sin (Real.pi / 3 - τ_1) :=
      Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    change Real.sin τ_h - (Real.sin (-(Real.pi / 3)) + Real.sin (Real.pi / 3 - τ_1) + Real.sin t) < 0
    rw [Real.sin_neg, Real.sin_pi_div_three]; linarith
  have hqx_neg : ∀ s : ℝ, 0 < s → s < 2 * Real.pi / 3 → (q1 - (polarVec s + c1)) 1 < 0 := by
    intro s hs1 hs2
    have hss : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs1 (by linarith)
    have hst : 0 ≤ Real.sin τ_h := Real.sin_nonneg_of_mem_Icc ⟨hτh, by linarith⟩
    change q1 1 - (Real.sin s + Real.sin τ_h) < 0; linarith
  have hr_max : q1 + polarVec (2 * Real.pi / 3) = polarVec (Real.pi / 3 - τ_1) := by
    have hcancel : polarVec (-(Real.pi / 3)) + polarVec (2 * Real.pi / 3) = !₂[0, 0] := by
      have hneg := polarVec_neg (-(Real.pi / 3))
      rw [show -(Real.pi / 3) + Real.pi = 2 * Real.pi / 3 by ring] at hneg
      rw [← hneg]; ext c; fin_cases c <;> simp
    dsimp only [q1]
    calc polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3)
        = (polarVec (-(Real.pi / 3)) + polarVec (2 * Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) := by abel
      _ = !₂[0, 0] + polarVec (Real.pi / 3 - τ_1) := by rw [hcancel]
      _ = polarVec (Real.pi / 3 - τ_1) := by ext c; fin_cases c <;> simp
  have hc00 : dist (polarVec (Real.pi / 3 - τ_1) + c1) (q1 + polarVec (2 * Real.pi / 3)) = 1 := by
    rw [hr_max]
    have hsq : dist (polarVec (Real.pi / 3 - τ_1) + c1) (polarVec (Real.pi / 3 - τ_1)) ^ 2 = 1 := by
      rw [plane_dist_sq]
      simp only [PiLp.add_apply, add_sub_cancel_left]
      change Real.cos τ_h ^ 2 + Real.sin τ_h ^ 2 = 1; linarith [Real.sin_sq_add_cos_sq τ_h]
    nlinarith [dist_nonneg (x := polarVec (Real.pi / 3 - τ_1) + c1) (y := polarVec (Real.pi / 3 - τ_1))]
  have hc10 : dist (polarVec (Real.pi / 3 + τ_h) + c1) (q1 + polarVec (2 * Real.pi / 3)) < 1 := by
    rw [hr_max]; exact lemma_3_2_corner10 hτh hτ1 (by linarith)
  have hc01 : dist (polarVec (Real.pi / 3 - τ_1) + c1) (q1 + polarVec (2 * Real.pi / 3 - τ_1 - τ_2)) < 1 :=
    lemma_3_2_corner01 hτh hτ1 hτ2 hsum
  have hc11 : dist (polarVec (Real.pi / 3 + τ_h) + c1) (q1 + polarVec (2 * Real.pi / 3 - τ_1 - τ_2)) < 1 := by
    have hbound := dist_polarVec_upper_le (O := q1) (P := polarVec (Real.pi / 3 + τ_h) + c1)
      (hqx_neg (Real.pi / 3 + τ_h) (by linarith) (by linarith))
      (a := Real.pi / 3 + τ_h) (θ := 2 * Real.pi / 3 - τ_1 - τ_2) (b := 2 * Real.pi / 3 - τ_1)
      (by linarith) (by linarith) (by linarith) (by linarith)
    rw [dist_comm]
    have hend_lo : dist (q1 + polarVec (Real.pi / 3 + τ_h)) (polarVec (Real.pi / 3 + τ_h) + c1) < 1 := by
      rw [dist_comm, add_comm q1 (polarVec (Real.pi / 3 + τ_h)), dist_add_left]
      exact lemma_3_2_shared_triple_lt_one hτh hτ1 (by linarith)
    have hend_hi : dist (q1 + polarVec (2 * Real.pi / 3 - τ_1)) (polarVec (Real.pi / 3 + τ_h) + c1) < 1 :=
      lemma_3_2_corner11_hi hτh hτ1 (by linarith)
    exact lt_of_le_of_lt hbound (max_lt hend_lo hend_hi)
  have hstep_s : dist (polarVec θ_s + c1) (q1 + polarVec θ_r) ≤
      max (dist (polarVec (Real.pi / 3 - τ_1) + c1) (q1 + polarVec θ_r))
          (dist (polarVec (Real.pi / 3 + τ_h) + c1) (q1 + polarVec θ_r)) := by
    have h := dist_polarVec_upper_le (O := c1) (P := q1 + polarVec θ_r)
      (hc1_neg θ_r (by linarith) (le_of_lt hθr_hi))
      (a := Real.pi / 3 - τ_1) (θ := θ_s) (b := Real.pi / 3 + τ_h)
      (by linarith) (le_of_lt hθs_lo) hθs_hi (by linarith)
    simpa only [add_comm c1] using h
  have hmax_s : dist (polarVec (Real.pi / 3 + τ_h) + c1) (q1 + polarVec θ_r) < 1 := by
    rw [dist_comm]
    have h := dist_polarVec_upper_le (O := q1) (P := polarVec (Real.pi / 3 + τ_h) + c1)
      (hqx_neg (Real.pi / 3 + τ_h) (by linarith) (by linarith))
      (a := 2 * Real.pi / 3 - τ_1 - τ_2) (θ := θ_r) (b := 2 * Real.pi / 3)
      (by linarith) hθr_lo (le_of_lt hθr_hi) (by linarith)
    rw [dist_comm (q1 + polarVec (2 * Real.pi / 3 - τ_1 - τ_2)),
        dist_comm (q1 + polarVec (2 * Real.pi / 3))] at h
    exact lt_of_le_of_lt h (max_lt hc11 hc10)
  have hmin_s : dist (polarVec (Real.pi / 3 - τ_1) + c1) (q1 + polarVec θ_r) < 1 := by
    by_cases heq : θ_r = 2 * Real.pi / 3 - τ_1 - τ_2
    · rw [heq]; exact hc01
    · have hgt : 2 * Real.pi / 3 - τ_1 - τ_2 < θ_r := lt_of_le_of_ne hθr_lo (Ne.symm heq)
      rw [dist_comm]
      have h := dist_polarVec_upper_lt (O := q1) (P := polarVec (Real.pi / 3 - τ_1) + c1)
        (hqx_neg (Real.pi / 3 - τ_1) (by linarith) (by linarith))
        (a := 2 * Real.pi / 3 - τ_1 - τ_2) (θ := θ_r) (b := 2 * Real.pi / 3)
        (by linarith) hgt hθr_hi (by linarith)
      rw [dist_comm (q1 + polarVec (2 * Real.pi / 3 - τ_1 - τ_2)),
          dist_comm (q1 + polarVec (2 * Real.pi / 3))] at h
      exact lt_of_lt_of_le h (max_le (le_of_lt hc01) (le_of_eq hc00))
  exact lt_of_le_of_lt hstep_s (max_lt hmin_s hmax_s)

/-- Helper: Lemma 3.2 Step 4(2) `b = |s_h - r_1| < √3` via 4-corner quasiconvexity. -/
lemma lemma_3_2_b_lt_sqrt3 {τ_h τ_1 τ_2 θ_s θ_r : ℝ}
    (hτh : 0 ≤ τ_h) (hτ1 : 0 < τ_1) (hτ2 : 0 ≤ τ_2)
    (hsum : τ_h + τ_1 + τ_2 < Real.pi / 3)
    (hθs_lo : Real.pi / 3 - τ_1 < θ_s) (hθs_hi : θ_s ≤ Real.pi / 3 + τ_h)
    (hθr_lo : 2 * Real.pi / 3 - τ_1 - τ_2 ≤ θ_r) (hθr_hi : θ_r < 2 * Real.pi / 3) :
    dist (polarVec θ_s) (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec θ_r) < Real.sqrt 3 := by
  have hpi := Real.pi_pos
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set q1 : Plane := polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1)
  set sh : Plane := polarVec θ_s
  set r1 : Plane := q1 + polarVec θ_r
  have hq1_im_neg : q1 1 < 0 := by
    change Real.sin (-(Real.pi / 3)) + Real.sin (Real.pi / 3 - τ_1) < 0
    rw [Real.sin_neg]
    have hlt : Real.sin (Real.pi / 3 - τ_1) < Real.sin (Real.pi / 3) :=
      Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    linarith
  have hsin_r_ge : ∀ t : ℝ, Real.pi / 3 < t → t ≤ 2 * Real.pi / 3 → Real.sqrt 3 / 2 ≤ Real.sin t := by
    intro t ht1 ht2
    by_cases hle : t ≤ Real.pi / 2
    · rw [← Real.sin_pi_div_three]
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hle⟩ (le_of_lt ht1)
    · push Not at hle
      rw [← Real.sin_pi_div_three, ← Real.sin_pi_sub t]
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have h0r_neg : ((!₂[0, 0] : Plane) - r1) 1 < 0 := by
    have hsr := hsin_r_ge θ_r (by linarith) (le_of_lt hθr_hi)
    have hsp : 0 < Real.sin (Real.pi / 3 - τ_1) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    change 0 - (Real.sin (-(Real.pi / 3)) + Real.sin (Real.pi / 3 - τ_1) + Real.sin θ_r) < 0
    rw [Real.sin_neg, Real.sin_pi_div_three]; linarith
  have hqs_neg : ∀ s : ℝ, 0 < s → s < 2 * Real.pi / 3 → (q1 - polarVec s) 1 < 0 := by
    intro s hs1 hs2
    have hss : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs1 (by linarith)
    change q1 1 - Real.sin s < 0; linarith
  have hstep_s : dist sh r1 ≤
      max (dist (polarVec (Real.pi / 3 - τ_1)) r1) (dist (polarVec (Real.pi / 3 + τ_h)) r1) := by
    have h := dist_polarVec_upper_le (O := !₂[0, 0]) (P := r1) h0r_neg
      (a := Real.pi / 3 - τ_1) (θ := θ_s) (b := Real.pi / 3 + τ_h)
      (by linarith) (le_of_lt hθs_lo) hθs_hi (by linarith)
    have hza : ∀ t : ℝ, (!₂[0, 0] : Plane) + polarVec t = polarVec t := fun t => by
      ext c; fin_cases c <;> simp
    simpa only [hza] using h
  have hr_max : q1 + polarVec (2 * Real.pi / 3) = polarVec (Real.pi / 3 - τ_1) := by
    have hcancel : polarVec (-(Real.pi / 3)) + polarVec (2 * Real.pi / 3) = !₂[0, 0] := by
      have hneg := polarVec_neg (-(Real.pi / 3))
      rw [show -(Real.pi / 3) + Real.pi = 2 * Real.pi / 3 by ring] at hneg
      rw [← hneg]; ext c; fin_cases c <;> simp
    dsimp only [q1]
    calc polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec (2 * Real.pi / 3)
        = (polarVec (-(Real.pi / 3)) + polarVec (2 * Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) := by abel
      _ = !₂[0, 0] + polarVec (Real.pi / 3 - τ_1) := by rw [hcancel]
      _ = polarVec (Real.pi / 3 - τ_1) := by ext c; fin_cases c <;> simp
  have hb_min : dist (polarVec (Real.pi / 3 - τ_1)) r1 < Real.sqrt 3 := by
    rw [dist_comm]
    have h := dist_polarVec_upper_le (O := q1) (P := polarVec (Real.pi / 3 - τ_1))
      (hqs_neg (Real.pi / 3 - τ_1) (by linarith) (by linarith))
      (a := 2 * Real.pi / 3 - τ_1 - τ_2) (θ := θ_r) (b := 2 * Real.pi / 3)
      (by linarith) hθr_lo (le_of_lt hθr_hi) (by linarith)
    have h00 : dist (q1 + polarVec (2 * Real.pi / 3)) (polarVec (Real.pi / 3 - τ_1)) < Real.sqrt 3 := by
      rw [hr_max, dist_self]; exact hs3_pos
    have h01 : dist (q1 + polarVec (2 * Real.pi / 3 - τ_1 - τ_2)) (polarVec (Real.pi / 3 - τ_1)) < Real.sqrt 3 := by
      have hsq : dist (q1 + polarVec (2 * Real.pi / 3 - τ_1 - τ_2)) (polarVec (Real.pi / 3 - τ_1)) ^ 2 < 3 := by
        have hd_eq : (q1 + polarVec (2 * Real.pi / 3 - τ_1 - τ_2)) - polarVec (Real.pi / 3 - τ_1) =
            polarVec (2 * Real.pi / 3 - τ_1 - τ_2) - polarVec (2 * Real.pi / 3) := by
          have hneg := polarVec_neg (-(Real.pi / 3))
          rw [show -(Real.pi / 3) + Real.pi = 2 * Real.pi / 3 by ring] at hneg
          dsimp only [q1]; rw [← hneg]; abel
        have hdsq : dist (q1 + polarVec (2 * Real.pi / 3 - τ_1 - τ_2)) (polarVec (Real.pi / 3 - τ_1)) ^ 2 =
            dist (polarVec (2 * Real.pi / 3 - τ_1 - τ_2)) (polarVec (2 * Real.pi / 3)) ^ 2 := by
          rw [plane_dist_sq, plane_dist_sq]
          have h0 := plane_eq_0 hd_eq; have h1 := plane_eq_1 hd_eq
          simp only [PiLp.sub_apply] at h0 h1; rw [h0, h1]
        rw [hdsq, dist_polarVec_polarVec_sq]
        have hge : 1 / 2 < Real.cos (2 * Real.pi / 3 - τ_1 - τ_2 - 2 * Real.pi / 3) := by
          rw [show 2 * Real.pi / 3 - τ_1 - τ_2 - 2 * Real.pi / 3 = -(τ_1 + τ_2) by ring, Real.cos_neg]
          rw [← Real.cos_pi_div_three]
          exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        linarith
      nlinarith [dist_nonneg (x := q1 + polarVec (2 * Real.pi / 3 - τ_1 - τ_2)) (y := polarVec (Real.pi / 3 - τ_1))]
    exact lt_of_le_of_lt h (max_lt h01 h00)
  have hb_max : dist (polarVec (Real.pi / 3 + τ_h)) r1 < Real.sqrt 3 := by
    rw [dist_comm]
    have h := dist_polarVec_upper_le (O := q1) (P := polarVec (Real.pi / 3 + τ_h))
      (hqs_neg (Real.pi / 3 + τ_h) (by linarith) (by linarith))
      (a := Real.pi / 3 + τ_h) (θ := θ_r) (b := 2 * Real.pi / 3)
      (by linarith) (by linarith) (le_of_lt hθr_hi) (by linarith)
    have hlo : dist (q1 + polarVec (Real.pi / 3 + τ_h)) (polarVec (Real.pi / 3 + τ_h)) < Real.sqrt 3 := by
      have hsq : dist (q1 + polarVec (Real.pi / 3 + τ_h)) (polarVec (Real.pi / 3 + τ_h)) ^ 2 < 3 := by
        rw [plane_dist_sq]
        simp only [PiLp.add_apply, add_sub_cancel_right]
        dsimp only [q1]; rw [q1_polar_form τ_1]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsc := Real.sin_sq_add_cos_sq (-(τ_1 / 2))
        have hcos_lt : Real.cos (Real.pi / 3 - τ_1 / 2) < Real.sqrt 3 / 2 := by
          rw [← Real.cos_pi_div_six]
          exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        have hcos_pos : 0 < Real.cos (Real.pi / 3 - τ_1 / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        have hid : (2 * Real.cos (Real.pi / 3 - τ_1 / 2) * Real.cos (-(τ_1 / 2))) ^ 2 +
            (2 * Real.cos (Real.pi / 3 - τ_1 / 2) * Real.sin (-(τ_1 / 2))) ^ 2 =
            4 * Real.cos (Real.pi / 3 - τ_1 / 2) ^ 2 := by
          linear_combination 4 * Real.cos (Real.pi / 3 - τ_1 / 2) ^ 2 * hsc
        rw [hid]; nlinarith [h3]
      nlinarith [dist_nonneg (x := q1 + polarVec (Real.pi / 3 + τ_h)) (y := polarVec (Real.pi / 3 + τ_h))]
    have hhi : dist (q1 + polarVec (2 * Real.pi / 3)) (polarVec (Real.pi / 3 + τ_h)) < Real.sqrt 3 := by
      rw [hr_max]
      have hsq : dist (polarVec (Real.pi / 3 - τ_1)) (polarVec (Real.pi / 3 + τ_h)) ^ 2 < 3 := by
        rw [dist_polarVec_polarVec_sq, show Real.pi / 3 - τ_1 - (Real.pi / 3 + τ_h) = -(τ_h + τ_1) by ring, Real.cos_neg]
        have hc : 1 / 2 < Real.cos (τ_h + τ_1) := by
          rw [← Real.cos_pi_div_three]
          exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        linarith
      nlinarith [dist_nonneg (x := polarVec (Real.pi / 3 - τ_1)) (y := polarVec (Real.pi / 3 + τ_h))]
    exact lt_of_le_of_lt h (max_lt hlo hhi)
  exact lt_of_le_of_lt hstep_s (max_lt hb_min hb_max)

/-- **Lemma 3.2 Step 4 (`a = |s_h - q_1| ∈ (1, 2)` and `b = |s_h - r_1| < √3`, plus bottom endpoint `|x_bot - q_1| < 1`):** -/
lemma lemma_3_2_step4_bounds {τ_h τ_1 τ_2 θ_s θ_r : ℝ}
    (hτh : 0 ≤ τ_h) (hτ1 : 0 < τ_1) (hτ2 : 0 ≤ τ_2)
    (hsum : τ_h + τ_1 + τ_2 < Real.pi / 3)
    (hθs_lo : Real.pi / 3 - τ_1 < θ_s) (hθs_hi : θ_s ≤ Real.pi / 3 + τ_h)
    (hθr_lo : 2 * Real.pi / 3 - τ_1 - τ_2 ≤ θ_r) (hθr_hi : θ_r < 2 * Real.pi / 3) :
    let q1 : Plane := polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1)
    let sh : Plane := polarVec θ_s
    let r1 : Plane := q1 + polarVec θ_r
    dist (sh + polarVec (θ_s - 2 * Real.pi / 3)) q1 < 1 ∧
      1 < dist sh q1 ∧ dist sh q1 < 2 ∧ dist sh r1 < Real.sqrt 3 := by
  have hpi := Real.pi_pos
  set q1 : Plane := polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1)
  set sh : Plane := polarVec θ_s
  set r1 : Plane := q1 + polarVec θ_r
  -- (1) Bottom endpoint: `sh + polarVec (θ_s - 2π/3) = polarVec (θ_s - π/3)`:
  have hxbot : dist (sh + polarVec (θ_s - 2 * Real.pi / 3)) q1 < 1 := by
    have hsum_bot : sh + polarVec (θ_s - 2 * Real.pi / 3) = !₂[0, 0] + polarVec (θ_s - Real.pi / 3) := by
      ext c; fin_cases c
      · simp only [PiLp.add_apply, polarVec, sh, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, zero_add]
        have hc := Real.cos_add_cos θ_s (θ_s - 2 * Real.pi / 3)
        rw [show (θ_s + (θ_s - 2 * Real.pi / 3)) / 2 = θ_s - Real.pi / 3 by ring,
            show (θ_s - (θ_s - 2 * Real.pi / 3)) / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three] at hc
        linarith
      · simp only [PiLp.add_apply, polarVec, sh, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_zero, zero_add]
        have hs := Real.sin_add_sin θ_s (θ_s - 2 * Real.pi / 3)
        rw [show (θ_s + (θ_s - 2 * Real.pi / 3)) / 2 = θ_s - Real.pi / 3 by ring,
            show (θ_s - (θ_s - 2 * Real.pi / 3)) / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three] at hs
        linarith
    rw [hsum_bot]
    have hq1_re_pos : 0 < q1 0 := by
      change 0 < Real.cos (-(Real.pi / 3)) + Real.cos (Real.pi / 3 - τ_1)
      rw [Real.cos_neg, Real.cos_pi_div_three]
      have hc : 1 / 2 < Real.cos (Real.pi / 3 - τ_1) := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      linarith
    have hneg0 : ((!₂[0, 0] : Plane) - q1) 0 < 0 := by
      simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero]; linarith
    have hbd := dist_polarVec_rightHalf_le hneg0 (a := -τ_1) (θ := θ_s - Real.pi / 3) (b := τ_h)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hzero_add : ∀ t : ℝ, (!₂[0, 0] : Plane) + polarVec t = polarVec t := fun t => by
      ext c; fin_cases c <;> simp
    simp only [hzero_add] at hbd ⊢
    have hlo : dist (polarVec (-τ_1)) q1 < 1 := by
      have hv : polarVec (-τ_1) - q1 = polarVec (-(Real.pi / 3) - τ_1) - polarVec (-(Real.pi / 3)) := by
        have htri : polarVec (-τ_1) - polarVec (Real.pi / 3 - τ_1) = polarVec (-(Real.pi / 3) - τ_1) := by
          ext c; fin_cases c
          · simp only [PiLp.sub_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
              Real.cos_sub, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
          · simp only [PiLp.sub_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
              Matrix.cons_val_zero, Real.sin_sub, Real.cos_neg, Real.sin_neg,
              Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
        dsimp only [q1]
        calc polarVec (-τ_1) - (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1))
            = (polarVec (-τ_1) - polarVec (Real.pi / 3 - τ_1)) - polarVec (-(Real.pi / 3)) := by abel
          _ = polarVec (-(Real.pi / 3) - τ_1) - polarVec (-(Real.pi / 3)) := by rw [htri]
      have hsq : dist (polarVec (-τ_1)) q1 ^ 2 < 1 := by
        have hd : dist (polarVec (-τ_1)) q1 ^ 2 =
            dist (polarVec (-(Real.pi / 3) - τ_1)) (polarVec (-(Real.pi / 3))) ^ 2 := by
          rw [plane_dist_sq, plane_dist_sq]
          have h0 := plane_eq_0 hv; have h1 := plane_eq_1 hv
          simp only [PiLp.sub_apply] at h0 h1; rw [h0, h1]
        rw [hd, dist_polarVec_polarVec_sq, show -(Real.pi / 3) - τ_1 - -(Real.pi / 3) = -τ_1 by ring, Real.cos_neg]
        have hc : 1 / 2 < Real.cos τ_1 := by
          rw [← Real.cos_pi_div_three]
          exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        linarith
      nlinarith [dist_nonneg (x := polarVec (-τ_1)) (y := q1)]
    have hhi : dist (polarVec τ_h) q1 < 1 := lemma_3_2_shared_triple_lt_one hτh hτ1 (by linarith)
    exact lt_of_le_of_lt hbd (max_lt hlo hhi)
  -- (2) `1 < dist sh q1` and `dist sh q1 < 2`:
  have ha_gt : 1 < dist sh q1 := by
    have hsq : 1 < dist sh q1 ^ 2 := by
      dsimp only [sh, q1]
      rw [plane_dist_sq, q1_polar_form τ_1]
      set c := Real.cos (Real.pi / 3 - τ_1 / 2)
      have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      change 1 < (Real.cos θ_s - 2 * c * Real.cos (-(τ_1 / 2))) ^ 2 +
          (Real.sin θ_s - 2 * c * Real.sin (-(τ_1 / 2))) ^ 2
      have h1 := Real.sin_sq_add_cos_sq θ_s
      have h2 := Real.sin_sq_add_cos_sq (-(τ_1 / 2))
      have hsub := Real.cos_sub θ_s (-(τ_1 / 2))
      rw [show θ_s - -(τ_1 / 2) = θ_s + τ_1 / 2 by ring] at hsub
      have hid : (Real.cos θ_s - 2 * c * Real.cos (-(τ_1 / 2))) ^ 2 +
          (Real.sin θ_s - 2 * c * Real.sin (-(τ_1 / 2))) ^ 2 =
          1 + 4 * c * (c - Real.cos (θ_s + τ_1 / 2)) := by
        linear_combination h1 + 4 * c ^ 2 * h2 + 4 * c * hsub
      rw [hid]
      have hclt : Real.cos (θ_s + τ_1 / 2) < c :=
        Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      nlinarith
    nlinarith [dist_nonneg (x := sh) (y := q1)]
  have ha_lt : dist sh q1 < 2 := by
    have htri := dist_triangle sh (polarVec (Real.pi / 3 - τ_1)) q1
    have hd1 : dist sh (polarVec (Real.pi / 3 - τ_1)) < 1 := by
      have hsq : dist sh (polarVec (Real.pi / 3 - τ_1)) ^ 2 < 1 := by
        dsimp only [sh]; rw [dist_polarVec_polarVec_sq]
        have hc : 1 / 2 < Real.cos (θ_s - (Real.pi / 3 - τ_1)) := by
          rw [← Real.cos_pi_div_three]
          exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        linarith
      nlinarith [dist_nonneg (x := sh) (y := polarVec (Real.pi / 3 - τ_1))]
    have hd2 : dist (polarVec (Real.pi / 3 - τ_1)) q1 = 1 := by
      have hsq : dist (polarVec (Real.pi / 3 - τ_1)) q1 ^ 2 = 1 := by
        rw [plane_dist_sq]; dsimp only [q1]
        simp only [PiLp.add_apply, polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h := Real.sin_sq_add_cos_sq (-(Real.pi / 3))
        linear_combination h
      nlinarith [dist_nonneg (x := polarVec (Real.pi / 3 - τ_1)) (y := q1)]
    linarith
  exact ⟨hxbot, ha_gt, ha_lt, lemma_3_2_b_lt_sqrt3 hτh hτ1 hτ2 hsum hθs_lo hθs_hi hθr_lo hθr_hi⟩

/-- Helper: The three strict semicircle positivity signs for `vQ, vR` in frame `(sh, -sh)`. -/
lemma lemma_3_2_cross_pos {τ_h τ_1 τ_2 θ_s θ_r : ℝ}
    (hτh : 0 ≤ τ_h) (hτ1 : 0 < τ_1) (hτ2 : 0 ≤ τ_2)
    (hsum : τ_h + τ_1 + τ_2 < Real.pi / 3)
    (hθs_lo : Real.pi / 3 - τ_1 < θ_s) (hθs_hi : θ_s ≤ Real.pi / 3 + τ_h)
    (hθr_lo : 2 * Real.pi / 3 - τ_1 - τ_2 ≤ θ_r) (hθr_hi : θ_r < 2 * Real.pi / 3)
    (hdist_sr : 1 ≤ dist (polarVec θ_s) (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec θ_r)) :
    let q1 : Plane := polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1)
    let sh : Plane := polarVec θ_s
    let r1 : Plane := q1 + polarVec θ_r
    let eRef : Plane := polarVec (θ_s - Real.pi)
    0 < (rotBack eRef (q1 - sh)) 1 ∧
      0 < (rotBack eRef (r1 - sh)) 1 ∧
      0 < cross2 (rotBack eRef (q1 - sh)) (rotBack eRef (r1 - sh)) := by
  have hpi := Real.pi_pos
  set q1 : Plane := polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1)
  set sh : Plane := polarVec θ_s
  set r1 : Plane := q1 + polarVec θ_r
  set eRef : Plane := polarVec (θ_s - Real.pi)
  have heRef : eRef 0 ^ 2 + eRef 1 ^ 2 = 1 := by
    change Real.cos (θ_s - Real.pi) ^ 2 + Real.sin (θ_s - Real.pi) ^ 2 = 1
    linarith [Real.sin_sq_add_cos_sq (θ_s - Real.pi)]
  set L := Real.pi / 3 - τ_1 / 2
  set d := 2 * Real.cos L
  set x := θ_s + τ_1 / 2
  set y := Real.pi - θ_r - τ_1 / 2
  have hL1 : Real.pi / 6 < L := by dsimp only [L]; linarith
  have hL2 : L < Real.pi / 3 := by dsimp only [L]; linarith
  have hx1 : L < x := by dsimp only [L, x]; linarith
  have hx2 : x < Real.pi - L := by dsimp only [L, x]; linarith
  have hy1 : L < y := by dsimp only [L, y]; linarith
  have hy2 : y < Real.pi - L := by dsimp only [L, y]; linarith
  have heτ : (polarVec (-(τ_1 / 2))) 0 ^ 2 + (polarVec (-(τ_1 / 2))) 1 ^ 2 = 1 := by
    change Real.cos (-(τ_1 / 2)) ^ 2 + Real.sin (-(τ_1 / 2)) ^ 2 = 1
    linarith [Real.sin_sq_add_cos_sq (-(τ_1 / 2))]
  have hrot_sh : rotBack (polarVec (-(τ_1 / 2))) sh = polarVec x := by
    dsimp only [sh]; rw [rotBack_polarVec]; congr 1; dsimp only [x]; ring
  have hrot_q1 : rotBack (polarVec (-(τ_1 / 2))) q1 = !₂[d, 0] := by
    dsimp only [q1]; rw [q1_polar_form τ_1]
    ext c; fin_cases c
    · simp only [rotBack, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsc := Real.sin_sq_add_cos_sq (-(τ_1 / 2))
      dsimp only [d, L]; linear_combination 2 * Real.cos L * hsc
    · simp only [rotBack, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have hrot_r1 : rotBack (polarVec (-(τ_1 / 2))) r1 = !₂[d - Real.cos y, Real.sin y] := by
    dsimp only [r1]; rw [rotBack_add, hrot_q1, rotBack_polarVec]
    ext c; fin_cases c
    · simp only [PiLp.add_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [show θ_r - -(τ_1 / 2) = Real.pi - y by dsimp only [y]; ring, Real.cos_pi_sub]; ring
    · simp only [PiLp.add_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, zero_add]
      rw [show θ_r - -(τ_1 / 2) = Real.pi - y by dsimp only [y]; ring, Real.sin_pi_sub]
  have hdist_xy : 1 ≤ (2 * Real.cos L - Real.cos y - Real.cos x) ^ 2 + (Real.sin y - Real.sin x) ^ 2 := by
    have hsq : 1 ≤ dist (rotBack (polarVec (-(τ_1 / 2))) r1) (rotBack (polarVec (-(τ_1 / 2))) sh) ^ 2 := by
      rw [rotBack_dist heτ, dist_comm]; nlinarith [hdist_sr]
    rw [hrot_r1, hrot_sh, plane_dist_sq] at hsq
    simpa only [polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_sub] using hsq
  have hxy_ge : 2 * L + Real.pi / 3 ≤ x + y := break_xy_lower_aux hL1 (le_of_lt hL2) hx1 hy1 hdist_xy
  have hxy_lt : x + y < Real.pi := by dsimp only [x, y]; linarith
  have hd_pos : 0 < d := by
    dsimp only [d]; have := Real.cos_pos_of_mem_Ioo (x := L) ⟨by linarith, by linarith⟩; linarith
  have hsin_gt_L : ∀ t : ℝ, L < t → t < Real.pi - L → Real.sin L < Real.sin t := by
    intro t ht1 ht2
    by_cases hle : t ≤ Real.pi / 2
    · exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, hle⟩ ht1
    · push Not at hle
      rw [← Real.sin_pi_sub t]
      exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hsin_xy_le : Real.sin (x + y) ≤ Real.sin τ_1 := by
    rw [← Real.sin_pi_sub (x + y)]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by dsimp only [L] at hxy_ge; linarith)
  have hd_sinL_gt : Real.sin τ_1 < d * Real.sin L := by
    have h2L : d * Real.sin L = Real.sin (Real.pi / 3 + τ_1) := by
      dsimp only [d, L]
      rw [show 2 * Real.cos (Real.pi / 3 - τ_1 / 2) * Real.sin (Real.pi / 3 - τ_1 / 2) =
          Real.sin (2 * (Real.pi / 3 - τ_1 / 2)) by rw [Real.sin_two_mul]; ring]
      rw [← Real.sin_pi_sub (2 * (Real.pi / 3 - τ_1 / 2))]; congr 1; ring
    rw [h2L]
    have hdiff := Real.sin_sub_sin (Real.pi / 3 + τ_1) τ_1
    rw [show (Real.pi / 3 + τ_1 + τ_1) / 2 = Real.pi / 6 + τ_1 by ring,
        show (Real.pi / 3 + τ_1 - τ_1) / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six] at hdiff
    have hcos_pos : 0 < Real.cos (Real.pi / 6 + τ_1) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    linarith
  have hc1_pos : 0 < d * Real.sin x := mul_pos hd_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hc2_pos : 0 < d * Real.sin x - Real.sin (x + y) := by
    have := hsin_gt_L x hx1 hx2; nlinarith
  have hc3_pos : 0 < d * Real.sin y - Real.sin (x + y) := by
    have := hsin_gt_L y hy1 hy2; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have hvQ1 : (rotBack eRef (q1 - sh)) 1 = d * Real.sin x := by
      dsimp only [eRef, q1, sh]; rw [q1_polar_form τ_1]
      simp only [rotBack, PiLp.sub_apply, polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_sub_pi, Real.sin_sub_pi]
      have hs := Real.sin_sub θ_s (-(τ_1 / 2))
      rw [show θ_s - -(τ_1 / 2) = x by dsimp only [x]; ring] at hs
      dsimp only [d, L]; linear_combination -2 * Real.cos L * hs
    linarith
  · have hvR1 : (rotBack eRef (r1 - sh)) 1 = d * Real.sin x - Real.sin (x + y) := by
      dsimp only [eRef, r1, q1, sh]; rw [q1_polar_form τ_1]
      simp only [rotBack, PiLp.add_apply, PiLp.sub_apply, polarVec, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.cos_sub_pi, Real.sin_sub_pi]
      have hs1 := Real.sin_sub θ_s (-(τ_1 / 2))
      rw [show θ_s - -(τ_1 / 2) = x by dsimp only [x]; ring] at hs1
      have hs2 := Real.sin_sub θ_r θ_s
      rw [show θ_r - θ_s = Real.pi - (x + y) by dsimp only [x, y]; ring, Real.sin_pi_sub] at hs2
      dsimp only [d, L]; linear_combination -2 * Real.cos L * hs1 + hs2
    linarith
  · have hcr : cross2 (rotBack eRef (q1 - sh)) (rotBack eRef (r1 - sh)) = d * Real.sin y - Real.sin (x + y) := by
      have hdet : cross2 (rotBack eRef (q1 - sh)) (rotBack eRef (r1 - sh)) = cross2 (q1 - sh) (r1 - sh) := by
        dsimp only [cross2]
        simp only [rotBack, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination ((q1 - sh) 0 * (r1 - sh) 1 - (q1 - sh) 1 * (r1 - sh) 0) * heRef
      have hdet2 : cross2 (q1 - sh) (r1 - sh) =
          cross2 (rotBack (polarVec (-(τ_1 / 2))) (q1 - sh)) (rotBack (polarVec (-(τ_1 / 2))) (r1 - sh)) := by
        dsimp only [cross2]
        simp only [rotBack, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -(((q1 - sh) 0 * (r1 - sh) 1 - (q1 - sh) 1 * (r1 - sh) 0) * heτ)
      rw [hdet, hdet2, rotBack_sub, rotBack_sub, hrot_q1, hrot_r1, hrot_sh]
      dsimp only [cross2]
      simp only [PiLp.sub_apply, polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hs := Real.sin_add x y
      linear_combination hs
    linarith

/-- Helper: On `(0, π)`, `dist (polarVec α) v < 1 ↔ |α - φ| < h` where
`v = (r cos φ, r sin φ)` and `cos h = r / 2`. -/
lemma dist_polarVec_lt_one_iff {v : Plane} {r φ h : ℝ}
    (hr_pos : 0 < r) (hh_pos : 0 < h) (hh_lt : h < Real.pi) (hcos_h : Real.cos h = r / 2)
    (hφ1 : 0 < φ) (hφ2 : φ < Real.pi)
    (hv0 : v 0 = r * Real.cos φ) (hv1 : v 1 = r * Real.sin φ)
    {α : ℝ} (hα1 : 0 < α) (hα2 : α < Real.pi) :
    dist (polarVec α) v < 1 ↔ |α - φ| < h := by
  have hsq_eq : dist (polarVec α) v ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos (α - φ) := by
    rw [plane_dist_sq, hv0, hv1]
    simp only [polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs1 := Real.sin_sq_add_cos_sq α
    have hs2 := Real.sin_sq_add_cos_sq φ
    have hsub := Real.cos_sub α φ
    linear_combination hs1 + r ^ 2 * hs2 + 2 * r * hsub
  constructor
  · intro hd
    have hlt1 : 1 + r ^ 2 - 2 * r * Real.cos (α - φ) < 1 := by
      rw [← hsq_eq]; nlinarith [dist_nonneg (x := polarVec α) (y := v)]
    have hcgt : Real.cos h < Real.cos |α - φ| := by
      rw [Real.cos_abs, hcos_h]; nlinarith
    by_contra hge; push Not at hge
    have hle := Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hh_pos, le_of_lt hh_lt⟩
      ⟨abs_nonneg _, by rw [abs_le]; constructor <;> linarith⟩ hge
    linarith
  · intro habs
    have hcgt : Real.cos h < Real.cos |α - φ| :=
      Real.strictAntiOn_cos ⟨abs_nonneg _, by rw [abs_le]; constructor <;> linarith⟩
        ⟨le_of_lt hh_pos, le_of_lt hh_lt⟩ habs
    rw [Real.cos_abs, hcos_h] at hcgt
    have hsq : dist (polarVec α) v ^ 2 < 1 := by rw [hsq_eq]; nlinarith
    nlinarith [dist_nonneg (x := polarVec α) (y := v)]

/-- Helper: In a triangle with sides `(a, b, 1)` where `1 < a < 2` and `1 ≤ b < √3`,
the angle `γ ∈ (0, π)` opposite side `1` satisfies `γ < arccos(a/2) + arccos(b/2)`! -/
lemma arc_gap_lt_sum_arccos {a b γ : ℝ}
    (ha_gt : 1 < a) (ha_lt : a < 2) (hb_ge : 1 ≤ b) (hb_lt : b < Real.sqrt 3)
    (hγ1 : 0 < γ) (hγ2 : γ < Real.pi)
    (hcos_γ : Real.cos γ = (a ^ 2 + b ^ 2 - 1) / (2 * a * b)) :
    γ < Real.arccos (a / 2) + Real.arccos (b / 2) := by
  have hpi := Real.pi_pos
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  set hq := Real.arccos (a / 2)
  set hr := Real.arccos (b / 2)
  have hhq_pos : 0 < hq := Real.arccos_pos.mpr (by linarith)
  have hhq_lt : hq < Real.pi / 3 := by
    rw [show Real.pi / 3 = Real.arccos (1 / 2) by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith) (by linarith)]]
    exact Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hhr_pos : 0 < hr := Real.arccos_pos.mpr (by nlinarith [h3])
  have hhr_le : hr ≤ Real.pi / 3 := by
    rw [show Real.pi / 3 = Real.arccos (1 / 2) by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith) (by linarith)]]
    exact Real.arccos_le_arccos (by linarith)
  have hcos_hq : Real.cos hq = a / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hcos_hr : Real.cos hr = b / 2 := Real.cos_arccos (by linarith) (by nlinarith [h3])
  have hsin_hq_nn : 0 ≤ Real.sin hq := Real.sin_nonneg_of_mem_Icc ⟨le_of_lt hhq_pos, by linarith⟩
  have hsin_hr_nn : 0 ≤ Real.sin hr := Real.sin_nonneg_of_mem_Icc ⟨le_of_lt hhr_pos, by linarith⟩
  have hprod_lt : (a ^ 2 - 2) * (b ^ 2 - 2) < 2 := by
    by_cases ha2 : a ^ 2 ≤ 2
    · by_cases hb2 : b ^ 2 ≤ 2 <;> nlinarith [ha_gt, hb_ge]
    · push Not at ha2
      by_cases hb2 : b ^ 2 ≤ 2
      · nlinarith [ha_gt, hb_ge]
      · push Not at hb2
        have ha_sq : a ^ 2 < 4 := by nlinarith
        have hb_sq : b ^ 2 < 3 := by nlinarith [h3]
        nlinarith
  have hcos_gt : Real.cos (hq + hr) < Real.cos γ := by
    rw [Real.cos_add, hcos_hq, hcos_hr, hcos_γ]
    have hab_pos : 0 < 2 * a * b := by positivity
    have hfrac : a * b / 4 < (a ^ 2 + b ^ 2 - 1) / (2 * a * b) := by
      rw [div_lt_div_iff₀ (by norm_num) hab_pos]; nlinarith
    nlinarith [mul_nonneg hsin_hq_nn hsin_hr_nn]
  by_contra hge; push Not at hge
  have hle := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hge
  linarith

/-- Pure-geometry helper factoring the `whnf`-heavy ball-covering argument out of `lemma_3_2_arc_cover`. -/
lemma arc_cover_two_balls {vQ vR : Plane} {a b α0 α1 : ℝ}
    (ha_gt : 1 < a) (ha_lt : a < 2) (hb_ge : 1 ≤ b) (hb_lt : b < Real.sqrt 3)
    (hvQ_sq : vQ 0 ^ 2 + vQ 1 ^ 2 = a ^ 2) (hvR_sq : vR 0 ^ 2 + vR 1 ^ 2 = b ^ 2)
    (hvQ1_pos : 0 < vQ 1) (hvR1_pos : 0 < vR 1) (hcross_QR_pos : 0 < cross2 vQ vR)
    (hdist_qr : dist vQ vR ^ 2 = 1)
    (hα0_pos : 0 < α0) (hα0_le : α0 ≤ α1) (hα1_lt : α1 < Real.pi)
    (hbot : dist (polarVec α0) vQ < 1) (htop : dist (polarVec α1) vR < 1) :
    ∀ α : ℝ, α0 ≤ α → α ≤ α1 → dist (polarVec α) vQ < 1 ∨ dist (polarVec α) vR < 1 := by
  have hpi := Real.pi_pos
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  set uQ : Plane := !₂[vQ 0 / a, vQ 1 / a]
  set uR : Plane := !₂[vR 0 / b, vR 1 / b]
  have huQ : uQ 0 ^ 2 + uQ 1 ^ 2 = 1 := by
    change (vQ 0 / a) ^ 2 + (vQ 1 / a) ^ 2 = 1; field_simp [ne_of_gt ha_pos]; linarith
  have huR : uR 0 ^ 2 + uR 1 ^ 2 = 1 := by
    change (vR 0 / b) ^ 2 + (vR 1 / b) ^ 2 = 1; field_simp [ne_of_gt hb_pos]; linarith
  set φq := unitAngle uQ
  set φr := unitAngle uR
  have hφq_mem := unitAngle_mem_Ico huQ
  have hφr_mem := unitAngle_mem_Ico huR
  have hcos_q : Real.cos φq = vQ 0 / a := cos_unitAngle huQ
  have hsin_q : Real.sin φq = vQ 1 / a := sin_unitAngle huQ
  have hcos_r : Real.cos φr = vR 0 / b := cos_unitAngle huR
  have hsin_r : Real.sin φr = vR 1 / b := sin_unitAngle huR
  have hφq_Ioo : 0 < φq ∧ φq < Real.pi := by
    have hsin_pos : 0 < Real.sin φq := by rw [hsin_q]; exact div_pos hvQ1_pos ha_pos
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      have : φq = 0 := le_antisymm hle hφq_mem.1; rw [this, Real.sin_zero] at hsin_pos; linarith
    · by_contra hge; push Not at hge
      have h := Real.sin_nonneg_of_mem_Icc ⟨(by linarith : 0 ≤ φq - Real.pi), (by linarith [hφq_mem.2] : φq - Real.pi ≤ Real.pi)⟩
      rw [Real.sin_sub_pi] at h; linarith
  have hφr_Ioo : 0 < φr ∧ φr < Real.pi := by
    have hsin_pos : 0 < Real.sin φr := by rw [hsin_r]; exact div_pos hvR1_pos hb_pos
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      have : φr = 0 := le_antisymm hle hφr_mem.1; rw [this, Real.sin_zero] at hsin_pos; linarith
    · by_contra hge; push Not at hge
      have h := Real.sin_nonneg_of_mem_Icc ⟨(by linarith : 0 ≤ φr - Real.pi), (by linarith [hφr_mem.2] : φr - Real.pi ≤ Real.pi)⟩
      rw [Real.sin_sub_pi] at h; linarith
  have hφq_lt_φr : φq < φr := by
    have hsin_diff : Real.sin (φr - φq) = cross2 vQ vR / (a * b) := by
      rw [Real.sin_sub, hsin_r, hcos_q, hcos_r, hsin_q]; dsimp only [cross2]; ring
    have hpos : 0 < Real.sin (φr - φq) := by rw [hsin_diff]; exact div_pos hcross_QR_pos (mul_pos ha_pos hb_pos)
    by_contra hle; push Not at hle
    have hnn := Real.sin_nonneg_of_mem_Icc ⟨(by linarith : 0 ≤ φq - φr), (by linarith : φq - φr ≤ Real.pi)⟩
    rw [show φq - φr = -(φr - φq) by ring, Real.sin_neg] at hnn; linarith
  have hcos_diff : Real.cos (φr - φq) = (a ^ 2 + b ^ 2 - 1) / (2 * a * b) := by
    rw [Real.cos_sub, hcos_r, hcos_q, hsin_r, hsin_q]; rw [plane_dist_sq] at hdist_qr
    field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]; linarith [hvQ_sq, hvR_sq, hdist_qr]
  set hq := Real.arccos (a / 2)
  set hr := Real.arccos (b / 2)
  have hgap_lt : φr - φq < hq + hr :=
    arc_gap_lt_sum_arccos ha_gt ha_lt hb_ge hb_lt (by linarith only [hφq_lt_φr])
      (by linarith only [hφq_Ioo.1, hφr_Ioo.2]) hcos_diff
  have hhq_pos : 0 < hq := Real.arccos_pos.mpr (by linarith only [ha_lt])
  have hhr_pos : 0 < hr := Real.arccos_pos.mpr (by nlinarith only [hb_lt, h3])
  have hhq_lt : hq < Real.pi := Real.arccos_lt_pi.mpr (by linarith only [ha_gt])
  have hhr_lt : hr < Real.pi := Real.arccos_lt_pi.mpr (by linarith only [hb_ge])
  have hcos_hq : Real.cos hq = a / 2 := Real.cos_arccos (by linarith only [ha_gt]) (by linarith only [ha_lt])
  have hcos_hr : Real.cos hr = b / 2 := Real.cos_arccos (by linarith only [hb_ge]) (by nlinarith only [hb_lt, h3])
  have hvQ0 : vQ 0 = a * Real.cos φq := by rw [hcos_q]; field_simp [ne_of_gt ha_pos]
  have hvQ1' : vQ 1 = a * Real.sin φq := by rw [hsin_q]; field_simp [ne_of_gt ha_pos]
  have hvR0 : vR 0 = b * Real.cos φr := by rw [hcos_r]; field_simp [ne_of_gt hb_pos]
  have hvR1' : vR 1 = b * Real.sin φr := by rw [hsin_r]; field_simp [ne_of_gt hb_pos]
  have hbot_in : |α0 - φq| < hq :=
    (dist_polarVec_lt_one_iff ha_pos hhq_pos hhq_lt hcos_hq hφq_Ioo.1 hφq_Ioo.2 hvQ0 hvQ1'
      hα0_pos (by linarith only [hα0_le, hα1_lt])).mp hbot
  have htop_in : |α1 - φr| < hr :=
    (dist_polarVec_lt_one_iff hb_pos hhr_pos hhr_lt hcos_hr hφr_Ioo.1 hφr_Ioo.2 hvR0 hvR1'
      (by linarith only [hα0_pos, hα0_le]) hα1_lt).mp htop
  rw [abs_lt] at hbot_in htop_in
  intro α hα1 hα2
  have ha1 : 0 < α := by linarith only [hα0_pos, hα1]
  have ha2 : α < Real.pi := by linarith only [hα2, hα1_lt]
  by_cases hmid : α < φq + hq
  · left; exact (dist_polarVec_lt_one_iff ha_pos hhq_pos hhq_lt hcos_hq hφq_Ioo.1 hφq_Ioo.2
      hvQ0 hvQ1' ha1 ha2).mpr (abs_lt.mpr ⟨by linarith only [hα1, hbot_in.1], by linarith only [hmid]⟩)
  · right; exact (dist_polarVec_lt_one_iff hb_pos hhr_pos hhr_lt hcos_hr hφr_Ioo.1 hφr_Ioo.2
      hvR0 hvR1' ha1 ha2).mpr (abs_lt.mpr ⟨by linarith only [hmid, hgap_lt], by linarith only [hα2, htop_in.2]⟩)

/-- **Lemma 3.2 Core Arc-Covering Theorem (Steps 3–4 combined):**
Every unit point `sh + polarVec ψ` with `ψ ∈ [θ_s - 2π/3, τ_h]` lies strictly inside
`B_1(q_1) ∪ B_1(r_1)` whenever `1 ≤ dist sh r_1`! -/
theorem lemma_3_2_arc_cover {τ_h τ_1 τ_2 θ_s θ_r : ℝ}
    (hτh : 0 ≤ τ_h) (hτ1 : 0 < τ_1) (hτ2 : 0 ≤ τ_2)
    (hsum : τ_h + τ_1 + τ_2 < Real.pi / 3)
    (hθs_lo : Real.pi / 3 - τ_1 < θ_s) (hθs_hi : θ_s ≤ Real.pi / 3 + τ_h)
    (hθr_lo : 2 * Real.pi / 3 - τ_1 - τ_2 ≤ θ_r) (hθr_hi : θ_r < 2 * Real.pi / 3)
    (hdist_sr : 1 ≤ dist (polarVec θ_s) (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec θ_r)) :
    let q1 : Plane := polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1)
    let sh : Plane := polarVec θ_s
    let r1 : Plane := q1 + polarVec θ_r
    ∀ ψ : ℝ, θ_s - 2 * Real.pi / 3 ≤ ψ → ψ ≤ τ_h →
      dist (sh + polarVec ψ) q1 < 1 ∨ dist (sh + polarVec ψ) r1 < 1 := by
  have hpi := Real.pi_pos
  set q1 : Plane := polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1)
  set sh : Plane := polarVec θ_s
  set r1 : Plane := q1 + polarVec θ_r
  have htop := lemma_3_2_top_lt_one hτh hτ1 hτ2 hsum hθs_lo hθs_hi hθr_lo hθr_hi
  obtain ⟨hbot, ha_gt, ha_lt, hb_lt⟩ := lemma_3_2_step4_bounds hτh hτ1 hτ2 hsum hθs_lo hθs_hi hθr_lo hθr_hi
  set eRef : Plane := polarVec (θ_s - Real.pi)
  have heRef : eRef 0 ^ 2 + eRef 1 ^ 2 = 1 := by
    change Real.cos (θ_s - Real.pi) ^ 2 + Real.sin (θ_s - Real.pi) ^ 2 = 1
    linarith [Real.sin_sq_add_cos_sq (θ_s - Real.pi)]
  set vQ : Plane := rotBack eRef (q1 - sh)
  set vR : Plane := rotBack eRef (r1 - sh)
  obtain ⟨hvQ1_pos, hvR1_pos, hcross_QR_pos⟩ :=
    lemma_3_2_cross_pos hτh hτ1 hτ2 hsum hθs_lo hθs_hi hθr_lo hθr_hi hdist_sr
  have hrot_dist : ∀ (ψ : ℝ) (p : Plane),
      dist (polarVec (ψ - (θ_s - Real.pi))) (rotBack eRef (p - sh)) = dist (sh + polarVec ψ) p := by
    intro ψ p
    have h1 : polarVec (ψ - (θ_s - Real.pi)) = rotBack eRef ((sh + polarVec ψ) - sh) := by
      rw [add_sub_cancel_left]; dsimp only [eRef]; rw [rotBack_polarVec]
    rw [h1, rotBack_dist heRef, dist_sub_right]
  have hvQ_sq : vQ 0 ^ 2 + vQ 1 ^ 2 = dist sh q1 ^ 2 := by
    have hd : dist vQ !₂[0, 0] = dist sh q1 := by
      have h0 : !₂[(0 : ℝ), 0] = rotBack eRef (sh - sh) := by rw [sub_self]; ext c; fin_cases c <;> simp [rotBack]
      dsimp only [vQ]; rw [h0, rotBack_dist heRef, dist_sub_right, dist_comm]
    have h := plane_dist_sq vQ !₂[0, 0]; rw [hd] at h
    simpa only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] using h.symm
  have hvR_sq : vR 0 ^ 2 + vR 1 ^ 2 = dist sh r1 ^ 2 := by
    have hd : dist vR !₂[0, 0] = dist sh r1 := by
      have h0 : !₂[(0 : ℝ), 0] = rotBack eRef (sh - sh) := by rw [sub_self]; ext c; fin_cases c <;> simp [rotBack]
      dsimp only [vR]; rw [h0, rotBack_dist heRef, dist_sub_right, dist_comm]
    have h := plane_dist_sq vR !₂[0, 0]; rw [hd] at h
    simpa only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] using h.symm
  have hdist_qr : dist vQ vR ^ 2 = 1 := by
    dsimp only [vQ, vR]; rw [rotBack_dist heRef, dist_sub_right, plane_dist_sq]; dsimp only [r1]
    simp only [PiLp.add_apply, polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination Real.sin_sq_add_cos_sq θ_r
  have hbot' : dist (polarVec ((θ_s - 2 * Real.pi / 3) - (θ_s - Real.pi))) vQ < 1 := by
    dsimp only [vQ]; rw [hrot_dist]; exact hbot
  have htop' : dist (polarVec (τ_h - (θ_s - Real.pi))) vR < 1 := by
    dsimp only [vR]; rw [hrot_dist]; exact htop
  have hcov := arc_cover_two_balls ha_gt ha_lt hdist_sr hb_lt hvQ_sq hvR_sq
    hvQ1_pos hvR1_pos hcross_QR_pos hdist_qr (by linarith) (by linarith) (by linarith) hbot' htop'
  dsimp only
  intro ψ hψ1 hψ2
  rcases hcov (ψ - (θ_s - Real.pi)) (by linarith) (by linarith) with hq | hr
  · left; dsimp only [vQ] at hq; rwa [hrot_dist] at hq
  · right; dsimp only [vR] at hr; rwa [hrot_dist] at hr

/-- Helper: Directed Lemma A.2 upper angle bound `unitAngle (rotBack (polarVec (θ_s - π)) (w - sh)) ≤ 5π/3 - θ_s + τ_h`. -/
lemma lemma_3_2_upper_angle {τ_h θ_s : ℝ} {w : Plane}
    (_hτh : 0 ≤ τ_h) (hτh_lt : τ_h < Real.pi / 3)
    (hθs_pos : 0 < θ_s) (hθs_hi : θ_s ≤ Real.pi / 3 + τ_h)
    (hw1 : dist (polarVec θ_s) w = 1)
    (hq0 : 1 ≤ dist w !₂[0, 0])
    (ht : 1 ≤ dist w (polarVec (2 * Real.pi / 3 + τ_h))) :
    let eRef : Plane := polarVec (θ_s - Real.pi)
    Real.pi / 3 ≤ unitAngle (rotBack eRef (w - polarVec θ_s)) ∧
      unitAngle (rotBack eRef (w - polarVec θ_s)) ≤ 5 * Real.pi / 3 - θ_s + τ_h := by
  have hpi := Real.pi_pos
  set sh : Plane := polarVec θ_s
  set tm1 : Plane := polarVec (2 * Real.pi / 3 + τ_h)
  set eRef : Plane := polarVec (θ_s - Real.pi)
  have heRef : eRef 0 ^ 2 + eRef 1 ^ 2 = 1 := by
    change Real.cos (θ_s - Real.pi) ^ 2 + Real.sin (θ_s - Real.pi) ^ 2 = 1
    linarith [Real.sin_sq_add_cos_sq (θ_s - Real.pi)]
  have hws : (w - sh) 0 ^ 2 + (w - sh) 1 ^ 2 = 1 := by
    have hsq := plane_dist_sq w sh; rw [dist_comm, hw1] at hsq
    simp only [PiLp.sub_apply]; linarith
  have hu1 : (rotBack eRef (w - sh)) 0 ^ 2 + (rotBack eRef (w - sh)) 1 ^ 2 = 1 :=
    rotBack_unit heRef hws
  have hmem := unitAngle_mem_Ico hu1
  have h0_rot : rotBack eRef (!₂[0, 0] - sh) = polarVec 0 := by
    have hneg : (!₂[(0 : ℝ), 0] : Plane) - sh = polarVec (θ_s - Real.pi) := by
      ext c; fin_cases c
      · simp only [PiLp.sub_apply, polarVec, sh, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          zero_sub, Real.cos_sub_pi]
      · simp only [PiLp.sub_apply, polarVec, sh, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_zero, zero_sub, Real.sin_sub_pi]
    rw [hneg]; dsimp only [eRef]; rw [rotBack_polarVec, sub_self]
  have hq0_lo : Real.pi / 3 ≤ unitAngle (rotBack eRef (w - sh)) := by
    have hdist0 : 1 ≤ dist (rotBack eRef (w - sh)) (polarVec 0) := by
      rw [← h0_rot, rotBack_dist heRef, dist_sub_right]; exact hq0
    have hcos_le : Real.cos (unitAngle (rotBack eRef (w - sh))) ≤ 1 / 2 := by
      have hsq : 1 ≤ dist (rotBack eRef (w - sh)) (polarVec 0) ^ 2 := by nlinarith
      rw [plane_dist_sq] at hsq
      simp only [polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_zero, Real.sin_zero, sub_zero] at hsq
      have hc := cos_unitAngle hu1; nlinarith [hu1]
    by_contra hlt; push Not at hlt
    have := Real.strictAntiOn_cos ⟨hmem.1, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
    rw [Real.cos_pi_div_three] at this; linarith
  have h0s : dist (!₂[0, 0] : Plane) sh = 1 := by
    have hsq : dist (!₂[0, 0] : Plane) sh ^ 2 = 1 := by
      rw [plane_dist_sq]; dsimp only [sh]
      simp only [polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, neg_sq]
      linarith [Real.sin_sq_add_cos_sq θ_s]
    nlinarith [dist_nonneg (x := (!₂[0, 0] : Plane)) (y := sh)]
  have h0t : dist (!₂[0, 0] : Plane) tm1 = 1 := by
    have hsq : dist (!₂[0, 0] : Plane) tm1 ^ 2 = 1 := by
      rw [plane_dist_sq]; dsimp only [tm1]
      simp only [polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, neg_sq]
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi / 3 + τ_h)]
    nlinarith [dist_nonneg (x := (!₂[0, 0] : Plane)) (y := tm1)]
  have hts : 1 ≤ dist tm1 sh := by
    have hsq : 1 ≤ dist tm1 sh ^ 2 := by
      dsimp only [tm1, sh]; rw [dist_polarVec_polarVec_sq]
      have hc : Real.cos (2 * Real.pi / 3 + τ_h - θ_s) ≤ 1 / 2 := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ (by linarith)
      linarith
    nlinarith [dist_nonneg (x := tm1) (y := sh)]
  have hA2 := directed_lemma_A_2_plane h0s h0t hw1 hts hq0 (by rw [dist_comm]; exact ht)
  have hccw1 : ccwAngle (dirVec !₂[0, 0] sh) (dirVec !₂[0, 0] tm1) = 2 * Real.pi / 3 + τ_h - θ_s := by
    rw [dirVec_of_dist_one h0s, dirVec_of_dist_one h0t]
    have hs0 : sh - !₂[0, 0] = polarVec θ_s := by ext c; fin_cases c <;> simp [sh]
    have ht0 : tm1 - !₂[0, 0] = polarVec (2 * Real.pi / 3 + τ_h) := by ext c; fin_cases c <;> simp [tm1]
    rw [hs0, ht0, ccwAngle_polarVec_eq (by linarith) (by linarith)]
  have hccw2 : ccwAngle (dirVec sh w) (dirVec sh !₂[0, 0]) = 2 * Real.pi - unitAngle (rotBack eRef (w - sh)) := by
    have hu_w := dirVec_unit (dist_ne_zero.mp (by rw [hw1]; norm_num))
    have hu_0 := dirVec_unit (dist_ne_zero.mp (by rw [dist_comm, h0s]; norm_num))
    rw [← ccwAngle_rotBack heRef hu_w hu_0, dirVec_of_dist_one hw1,
        dirVec_of_dist_one (by rw [dist_comm]; exact h0s), h0_rot]
    have hfw : rotBack eRef (w - sh) = polarVec (unitAngle (rotBack eRef (w - sh))) := by
      ext c; fin_cases c
      · exact (cos_unitAngle hu1).symm
      · exact (sin_unitAngle hu1).symm
    conv_lhs => rw [hfw, ← polarVec_add_two_pi 0]
    rw [zero_add, ccwAngle_polarVec_eq (by linarith [hmem.2]) (by linarith)]
  rw [hccw1, hccw2] at hA2
  exact ⟨hq0_lo, by linarith⟩

/-- **Coordinate-space Lemma 3.2 Cap (shared by BOTH `s_h` and `r_{h+1}` via `reflectX`):**
In the normalized frame `q_h = 0, e_h = (1, 0)`, ANY finite set `E` of unit neighbors of `sh` at
pairwise distances `≥ 1` that are separated by `≥ 1` from `0, t_{h-1}, q_1, r_1` has `E.card ≤ 2`! -/
theorem lemma_3_2_plane_cap {τ_h τ_1 τ_2 θ_s θ_r : ℝ}
    (hτh : 0 ≤ τ_h) (hτ1 : 0 < τ_1) (hτ2 : 0 ≤ τ_2)
    (hsum : τ_h + τ_1 + τ_2 < Real.pi / 3)
    (hθs_lo : Real.pi / 3 - τ_1 < θ_s) (hθs_hi : θ_s ≤ Real.pi / 3 + τ_h)
    (hθr_lo : 2 * Real.pi / 3 - τ_1 - τ_2 ≤ θ_r) (hθr_hi : θ_r < 2 * Real.pi / 3)
    (hdist_sr : 1 ≤ dist (polarVec θ_s) (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec θ_r))
    (E : Finset Plane)
    (hunit : ∀ w ∈ E, dist (polarVec θ_s) w = 1)
    (hpw : (E : Set Plane).Pairwise (fun u v => 1 ≤ dist u v))
    (hq0 : ∀ w ∈ E, 1 ≤ dist w !₂[0, 0])
    (ht : ∀ w ∈ E, 1 ≤ dist w (polarVec (2 * Real.pi / 3 + τ_h)))
    (hq1 : ∀ w ∈ E, 1 ≤ dist w (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1)))
    (hr1 : ∀ w ∈ E, 1 ≤ dist w (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - τ_1) + polarVec θ_r)) :
    E.card ≤ 2 := by
  classical
  have hpi := Real.pi_pos
  set sh : Plane := polarVec θ_s
  set eRef : Plane := polarVec (θ_s - Real.pi)
  have heRef : eRef 0 ^ 2 + eRef 1 ^ 2 = 1 := by
    change Real.cos (θ_s - Real.pi) ^ 2 + Real.sin (θ_s - Real.pi) ^ 2 = 1
    linarith [Real.sin_sq_add_cos_sq (θ_s - Real.pi)]
  let f : Plane → Plane := fun w => rotBack eRef (w - sh)
  have hf_inj : Function.Injective f := fun x y hxy => by
    have h1 := congrArg (rotFromX eRef) hxy
    dsimp only [f] at h1
    rw [rotFromX_rotBack heRef, rotFromX_rotBack heRef] at h1
    exact sub_left_inj.mp h1
  set S : Finset Plane := E.image f
  have hScard : S.card = E.card := Finset.card_image_of_injective E hf_inj
  rw [← hScard]
  by_cases hSne : S.Nonempty
  · have hSunit : ∀ u ∈ S, u 0 ^ 2 + u 1 ^ 2 = 1 := by
      intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      have hw1 : (w - sh) 0 ^ 2 + (w - sh) 1 ^ 2 = 1 := by
        have hsq := plane_dist_sq w sh; rw [dist_comm, hunit w hw] at hsq
        simp only [PiLp.sub_apply]; linarith
      exact rotBack_unit heRef hw1
    have hSpw : (S : Set Plane).Pairwise (fun u v => 1 ≤ dist u v) := by
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have hxy : x ≠ y := fun h => huv (by rw [h])
      change 1 ≤ dist (rotBack eRef (x - sh)) (rotBack eRef (y - sh))
      rw [rotBack_dist heRef, dist_sub_right]; exact hpw hx hy hxy
    have hSarc : ∀ u ∈ S, Real.pi - θ_s + τ_h < unitAngle u ∧ unitAngle u ≤ 5 * Real.pi / 3 - θ_s + τ_h := by
      intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      have hu1 := hSunit (f w) hu
      have hup := lemma_3_2_upper_angle hτh (by linarith) (by linarith) hθs_hi
        (hunit w hw) (hq0 w hw) (ht w hw)
      have hw_polar : w = sh + polarVec (θ_s - Real.pi + unitAngle (f w)) := by
        have hf_eq : f w = polarVec (unitAngle (f w)) := by
          ext c; fin_cases c
          · exact (cos_unitAngle hu1).symm
          · exact (sin_unitAngle hu1).symm
        have hrot : w - sh = rotFromX eRef (polarVec (unitAngle (f w))) := by
          rw [← hf_eq]; dsimp only [f]; exact (rotFromX_rotBack (u := w - sh) heRef).symm
        have hadd : rotFromX eRef (polarVec (unitAngle (f w))) = polarVec (θ_s - Real.pi + unitAngle (f w)) := by
          dsimp only [eRef]; exact rotFromX_polarVec (θ_s - Real.pi) (unitAngle (f w))
        rw [hadd] at hrot
        calc w = sh + (w - sh) := by abel
          _ = sh + polarVec (θ_s - Real.pi + unitAngle (f w)) := by rw [hrot]
      have hlo : Real.pi - θ_s + τ_h < unitAngle (f w) := by
        by_contra hle; push Not at hle
        have hcov := lemma_3_2_arc_cover hτh hτ1 hτ2 hsum hθs_lo hθs_hi hθr_lo hθr_hi hdist_sr
          (θ_s - Real.pi + unitAngle (f w)) (by linarith [hup.1]) (by linarith)
        rw [← hw_polar] at hcov
        rcases hcov with hq | hr
        · linarith [hq1 w hw]
        · linarith [hr1 w hw]
      exact ⟨hlo, hup.2⟩
    set A : Finset ℝ := S.image unitAngle
    have hAne : A.Nonempty := hSne.image unitAngle
    set m : ℝ := A.min' hAne
    have hm_gt : Real.pi - θ_s + τ_h < m := by
      have hm_mem : m ∈ A := Finset.min'_mem A hAne
      obtain ⟨u0, hu0, hu0_eq⟩ := Finset.mem_image.mp hm_mem
      rw [← hu0_eq]; exact (hSarc u0 hu0).1
    have hpack := unit_circle_arc_packing S hSne hSunit hSpw (a := m) (b := 5 * Real.pi / 3 - θ_s + τ_h)
      (fun u hu => ⟨Finset.min'_le A (unitAngle u) (Finset.mem_image_of_mem unitAngle hu), (hSarc u hu).2⟩)
    by_contra hgt; push Not at hgt
    have hge2 : (2 : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ S.card - 1 by omega)
    nlinarith
  · have hE : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    rw [hE, Finset.card_empty]; exact Nat.zero_le 2

/-- **Lemma 3.2 (Break-Pair Degree-Cap Lemma for `s_h`, `h ∈ {2, 3}`):**
`|(unitNbs M.X (B.sPt h)) \ {B.qPt h, B.tPt (h - 1), B.rPt (h + 1)}| ≤ 2`! -/
theorem lemma_3_2_sh_ext_le_two {M : MinimalCounterexample} (B : StripBreakData M)
    {h : Nat} (hh : h = 2 ∨ h = 3) (hbrk : B.hOpt = some h) :
    (unitNbs M.X (B.sPt h) \ {B.qPt h, B.tPt (h - 1), B.rPt (h + 1)}).card ≤ 2 := by
  classical
  have h1 : 1 ≤ h := by omega
  have h4 : h ≤ 4 := by omega
  have hθ := break_theta_bounds B h1 h4 hbrk
  have hτ1_pos : 0 < B.tau1 (h + 1) := (B.break_turn_sum h1 h4 hbrk).2
  have hsum : B.tau1 h + B.tau1 (h + 1) + B.tau1 (h + 2) < Real.pi / 3 := by
    have hhi : (h - 1) + 1 = h := by omega
    have ha := phiCum_succ B.A (h - 1); rw [hhi] at ha
    have hb := phiCum_succ B.A h
    have hc := phiCum_succ B.A (h + 1)
    change tau1 B.A h + tau1 B.A (h + 1) + tau1 B.A (h + 2) < Real.pi / 3
    linarith [phiCum_nonneg B.A (h - 1), phiCum_lt B.A (by omega : h + 2 ≤ 7)]
  have heh := eVec_unit B.A (by omega : h ≤ 7)
  let g : Plane → Plane := toFrame (B.qPt h) (B.eVec h)
  have hg_inj : Function.Injective g := fun x y hxy => toFrame_inj (o := B.qPt h) heh hxy
  -- Exact coordinates of `q_h, t_{h-1}, q_{h+1}, s_h, r_{h+1}` under `g = toFrame (q_h) (e_h)`:
  have hg_qh : g (B.qPt h) = !₂[0, 0] := toFrame_self (B.qPt h) (B.eVec h)
  have hg_tm1 : g (B.tPt (h - 1)) = polarVec (2 * Real.pi / 3 + B.tau1 h) := by
    dsimp only [g]
    have ht := toFrame_tPt_sub_qPt_succ B.A (k := h) (j := h - 1) (by omega) (by omega)
    have hhi : (h - 1) + 1 = h := by omega
    rw [hhi, toFrame_sub] at ht
    have hd : phiCum B.A h - phiCum B.A (h - 1) = B.tau1 h := by
      change phiCum B.A h - phiCum B.A (h - 1) = tau1 B.A h
      have := phiCum_succ B.A (h - 1); rw [hhi] at this; linarith
    rw [hd] at ht; exact ht.trans (by congr 1; ring)
  have hg_q1 : g (B.qPt (h + 1)) = polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - B.tau1 (h + 1)) := by
    dsimp only [g]
    have hp1 := toFrame_pPt_succ_sub_qPt B.A (k := h) (j := h) (by omega) (by omega)
    rw [sub_self, zero_sub, toFrame_sub] at hp1
    have hq1 := toFrame_qPt_eq B.A (k := h) (j := h + 1) (by omega) (by omega)
    have hd : phiCum B.A h - phiCum B.A (h + 1) = -(B.tau1 (h + 1)) := by
      change phiCum B.A h - phiCum B.A (h + 1) = -tau1 B.A (h + 1); rw [phiCum_succ B.A h]; ring
    rw [hd] at hq1
    have hsub : toFrame (B.qPt h) (B.eVec h) (B.qPt (h + 1)) =
        rotBack (B.eVec h) (B.pPt (((h + 1 : Nat) : Int)) - B.qPt h) +
        (toFrame (B.pPt (h : Int)) (B.eVec h) (B.qPt (h + 1)) -
         toFrame (B.pPt (h : Int)) (B.eVec h) (B.pPt (((h + 1 : Nat) : Int)))) := by
      rw [toFrame_sub]; unfold toFrame; rw [← rotBack_add]; congr 1; abel
    rw [hsub, hp1, hq1, add_sub_cancel_left]; congr 2; ring
  have hg_sh : g (B.sPt h) = polarVec (thetaS B h) := by
    dsimp only [g]
    have hs := toFrame_sPt_eq B (k := h) (h := h) (by omega) h1 (by omega)
    rw [sub_self, zero_add] at hs
    have hsub : toFrame (B.qPt h) (B.eVec h) (B.sPt h) =
        toFrame (B.pPt (h : Int)) (B.eVec h) (B.sPt h) - toFrame (B.pPt (h : Int)) (B.eVec h) (B.qPt h) := by
      rw [toFrame_sub]; rfl
    rw [hsub, hs, add_sub_cancel_left]
  have hg_r1 : g (B.rPt (h + 1)) =
      polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - B.tau1 (h + 1)) + polarVec (thetaR B h) := by
    dsimp only [g] at hg_q1 ⊢
    have hr := toFrame_rPt_succ_eq B (k := h) (h := h) (by omega) h1 h4
    rw [sub_self, zero_add] at hr
    have hsub : toFrame (B.qPt h) (B.eVec h) (B.rPt (h + 1)) =
        toFrame (B.qPt h) (B.eVec h) (B.qPt (h + 1)) +
        (toFrame (B.pPt (h : Int)) (B.eVec h) (B.rPt (h + 1)) -
         toFrame (B.pPt (h : Int)) (B.eVec h) (B.qPt (h + 1))) := by
      rw [toFrame_sub]; unfold toFrame; rw [← rotBack_add]; congr 1; abel
    rw [hsub, hg_q1, hr, add_sub_cancel_left]
  set E := unitNbs M.X (B.sPt h) \ {B.qPt h, B.tPt (h - 1), B.rPt (h + 1)}
  have hcard : (E.image g).card = E.card := Finset.card_image_of_injective E hg_inj
  rw [← hcard]
  have hne_sr : B.sPt h ≠ B.rPt (h + 1) := fun heq => by
    have hcross := (B.break_strict_cross h1 h4 hbrk).1
    rw [heq, dist_comm, B.rPt_dist (i := h + 1) (by omega) (by omega)] at hcross; linarith
  have hdist_sr : 1 ≤ dist (polarVec (thetaS B h))
      (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - B.tau1 (h + 1)) + polarVec (thetaR B h)) := by
    rw [← hg_sh, ← hg_r1, toFrame_dist (o := B.qPt h) heh]
    exact M.hX (B.sPt_mem h1 (by omega)) (B.rPt_mem (by omega) (by omega)) hne_sr
  refine lemma_3_2_plane_cap (tau1_nonneg B.A h) hτ1_pos (tau1_nonneg B.A (h + 2)) hsum
    hθ.1 hθ.2.1 hθ.2.2.1 hθ.2.2.2 hdist_sr (E.image g) ?_ ?_ ?_ ?_ ?_ ?_
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← hg_sh, toFrame_dist (o := B.qPt h) heh]
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  · intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [toFrame_dist (o := B.qPt h) heh]
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1 (fun h => huv (by rw [h]))
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← hg_qh, toFrame_dist (o := B.qPt h) heh]
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).1 (qPt_mem B.A (by omega)) hnot.1
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← hg_tm1, toFrame_dist (o := B.qPt h) heh]
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have htm_mem : B.tPt (h - 1) ∈ M.X := by
      have hnb := (B.nonbreak_eq_tPt (i := h - 1) (by omega) (by omega) (by rw [hbrk]; simp; omega)).1
      rw [← hnb]; exact B.sPt_mem (by omega) (by omega)
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).1 htm_mem hnot.2.1
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← hg_q1, toFrame_dist (o := B.qPt h) heh]
    have hw_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1
    have hne : w ≠ B.qPt (h + 1) := fun heq => by
      have hcross := (B.break_strict_cross h1 h4 hbrk).1
      rw [heq] at hw_nb; linarith [hw_nb.2]
    exact M.hX hw_nb.1 (qPt_mem B.A (by omega)) hne
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← hg_r1, toFrame_dist (o := B.qPt h) heh]
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).1 (B.rPt_mem (by omega) (by omega)) hnot.2.2

/-- **Lemma 3.2 (Break-Pair Degree-Cap Lemma for `r_{h+1}`, `h ∈ {2, 3}` — via `reflectX` symmetry):**
`|(unitNbs M.X (B.rPt (h + 1))) \ {B.qPt (h + 1), B.tPt (h + 1), B.sPt h}| ≤ 2`! -/
theorem lemma_3_2_rhp1_ext_le_two {M : MinimalCounterexample} (B : StripBreakData M)
    {h : Nat} (hh : h = 2 ∨ h = 3) (hbrk : B.hOpt = some h) :
    (unitNbs M.X (B.rPt (h + 1)) \ {B.qPt (h + 1), B.tPt (h + 1), B.sPt h}).card ≤ 2 := by
  classical
  have h1 : 1 ≤ h := by omega
  have h4 : h ≤ 4 := by omega
  have hθ := break_theta_bounds B h1 h4 hbrk
  have hτ1_pos : 0 < B.tau1 (h + 1) := (B.break_turn_sum h1 h4 hbrk).2
  have hsum : B.tau1 (h + 2) + B.tau1 (h + 1) + B.tau1 h < Real.pi / 3 := by
    have hhi : (h - 1) + 1 = h := by omega
    have ha := phiCum_succ B.A (h - 1); rw [hhi] at ha
    have hb := phiCum_succ B.A h
    have hc := phiCum_succ B.A (h + 1)
    change tau1 B.A (h + 2) + tau1 B.A (h + 1) + tau1 B.A h < Real.pi / 3
    linarith [phiCum_nonneg B.A (h - 1), phiCum_lt B.A (by omega : h + 2 ≤ 7)]
  have he1 := eVec_unit B.A (by omega : h + 1 ≤ 7)
  let g : Plane → Plane := fun p => reflectX (toFrame (B.qPt (h + 1)) (B.eVec (h + 1)) p)
  have hg_dist : ∀ x y : Plane, dist (g x) (g y) = dist x y := fun x y => by
    dsimp only [g]; rw [reflectX_dist, toFrame_dist (o := B.qPt (h + 1)) he1]
  have hg_inj : Function.Injective g := fun x y hxy => by
    have hd := hg_dist x y; rw [hxy, dist_self] at hd; exact dist_eq_zero.mp hd.symm
  set θs' : ℝ := Real.pi - thetaR B h - B.tau1 (h + 1)
  set θr' : ℝ := Real.pi - thetaS B h - B.tau1 (h + 1)
  -- Exact reflected coordinates under `g = reflectX ∘ toFrame (q_{h+1}) (e_{h+1})`:
  have hg_q1 : g (B.qPt (h + 1)) = !₂[0, 0] := by
    dsimp only [g]; rw [toFrame_self]; ext c; fin_cases c <;> simp [reflectX]
  have hg_tp1 : g (B.tPt (h + 1)) = polarVec (2 * Real.pi / 3 + B.tau1 (h + 2)) := by
    dsimp only [g]
    have ht := toFrame_tPt_eq B.A (k := h + 1) (j := h + 1) (by omega) (by omega)
    have hd : phiCum B.A (h + 1) - phiCum B.A (h + 1 + 1) = -(B.tau1 (h + 2)) := by
      change phiCum B.A (h + 1) - phiCum B.A (h + 2) = -tau1 B.A (h + 2); rw [phiCum_succ B.A (h + 1)]; ring
    rw [hd] at ht
    have hsub : toFrame (B.qPt (h + 1)) (B.eVec (h + 1)) (B.tPt (h + 1)) =
        toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.tPt (h + 1)) -
        toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.qPt (h + 1)) := by
      rw [toFrame_sub]; rfl
    rw [hsub, ht, add_sub_cancel_left, reflectX_polarVec]; congr 1; ring
  have hg_qh : g (B.qPt h) = polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - B.tau1 (h + 1)) := by
    dsimp only [g]
    have hp1 := toFrame_qPt_eq B.A (k := h + 1) (j := h + 1) (by omega) (by omega)
    rw [toFrame_self, sub_self, zero_add] at hp1
    have hq0 := toFrame_qPt_sub_pPt_succ B.A (k := h + 1) (j := h) (by omega) (by omega)
    rw [toFrame_self] at hq0
    have hd : phiCum B.A (h + 1) - phiCum B.A h = B.tau1 (h + 1) := by
      change phiCum B.A (h + 1) - phiCum B.A h = tau1 B.A (h + 1); rw [phiCum_succ B.A h]; ring
    rw [hd] at hq0
    have hsub : toFrame (B.qPt (h + 1)) (B.eVec (h + 1)) (B.qPt h) =
        toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.qPt h) -
        toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.qPt (h + 1)) := by
      rw [toFrame_sub]; rfl
    have hq0' : toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.qPt h) =
        polarVec (B.tau1 (h + 1) + 2 * Real.pi / 3) := by
      have := hq0; ext c; fin_cases c
      · have h0 := plane_eq_0 this; simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, sub_zero] at h0; exact h0
      · have h1 := plane_eq_1 this; simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] at h1; exact h1
    have hp1' : toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.qPt (h + 1)) =
        polarVec (Real.pi / 3) := by
      have := hp1; ext c; fin_cases c
      · have h0 := plane_eq_0 this; simp only [PiLp.add_apply, Fin.isValue, Matrix.cons_val_zero, zero_add] at h0; exact h0
      · have h1 := plane_eq_1 this; simp only [PiLp.add_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, zero_add] at h1; exact h1
    rw [hsub, hq0', hp1', reflectX_sub, reflectX_polarVec, reflectX_polarVec]
    have hneg : -(polarVec (Real.pi - Real.pi / 3)) = polarVec (-(Real.pi / 3)) := by
      rw [polarVec_neg, ← polarVec_add_two_pi (-(Real.pi / 3))]; congr 1; ring
    rw [sub_eq_add_neg, hneg, add_comm]; congr 2; ring
  have hg_r1 : g (B.rPt (h + 1)) = polarVec θs' := by
    dsimp only [g]
    have hr := toFrame_rPt_succ_eq B (k := h + 1) (h := h) (by omega) h1 h4
    have hd : phiCum B.A (h + 1) - phiCum B.A h = B.tau1 (h + 1) := by
      change phiCum B.A (h + 1) - phiCum B.A h = tau1 B.A (h + 1); rw [phiCum_succ B.A h]; ring
    rw [hd] at hr
    have hsub : toFrame (B.qPt (h + 1)) (B.eVec (h + 1)) (B.rPt (h + 1)) =
        toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.rPt (h + 1)) -
        toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.qPt (h + 1)) := by
      rw [toFrame_sub]; rfl
    rw [hsub, hr, add_sub_cancel_left, reflectX_polarVec]; congr 1; dsimp only [θs']; ring
  have hg_sh : g (B.sPt h) =
      polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - B.tau1 (h + 1)) + polarVec θr' := by
    dsimp only [g] at hg_qh ⊢
    have hs := toFrame_sPt_eq B (k := h + 1) (h := h) (by omega) h1 (by omega)
    have hd : phiCum B.A (h + 1) - phiCum B.A h = B.tau1 (h + 1) := by
      change phiCum B.A (h + 1) - phiCum B.A h = tau1 B.A (h + 1); rw [phiCum_succ B.A h]; ring
    rw [hd] at hs
    have hsub : toFrame (B.qPt (h + 1)) (B.eVec (h + 1)) (B.sPt h) =
        toFrame (B.qPt (h + 1)) (B.eVec (h + 1)) (B.qPt h) +
        (toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.sPt h) -
         toFrame (B.pPt (((h + 1 : Nat) : Int))) (B.eVec (h + 1)) (B.qPt h)) := by
      rw [toFrame_sub]; unfold toFrame; rw [← rotBack_add]; congr 1; abel
    rw [hsub, reflectX_add, hg_qh, hs, add_sub_cancel_left, reflectX_polarVec]; congr 2; dsimp only [θr']; ring
  set E := unitNbs M.X (B.rPt (h + 1)) \ {B.qPt (h + 1), B.tPt (h + 1), B.sPt h}
  have hcard : (E.image g).card = E.card := Finset.card_image_of_injective E hg_inj
  rw [← hcard]
  have hne_rs : B.rPt (h + 1) ≠ B.sPt h := fun heq => by
    have hcross := (B.break_strict_cross h1 h4 hbrk).1
    rw [← heq, dist_comm, B.rPt_dist (i := h + 1) (by omega) (by omega)] at hcross; linarith
  have hdist_rs : 1 ≤ dist (polarVec θs')
      (polarVec (-(Real.pi / 3)) + polarVec (Real.pi / 3 - B.tau1 (h + 1)) + polarVec θr') := by
    rw [← hg_r1, ← hg_sh, hg_dist]
    exact M.hX (B.rPt_mem (by omega) (by omega)) (B.sPt_mem h1 (by omega)) hne_rs
  refine lemma_3_2_plane_cap (tau1_nonneg B.A (h + 2)) hτ1_pos (tau1_nonneg B.A h) hsum
    (by dsimp only [θs']; linarith [hθ.2.2.2]) (by dsimp only [θs']; linarith [hθ.2.2.1])
    (by dsimp only [θr']; linarith [hθ.2.1]) (by dsimp only [θr']; linarith [hθ.1])
    hdist_rs (E.image g) ?_ ?_ ?_ ?_ ?_ ?_
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← hg_r1, hg_dist]
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  · intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [hg_dist]
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1 (fun h => huv (by rw [h]))
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← hg_q1, hg_dist]
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).1 (qPt_mem B.A (by omega)) hnot.1
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← hg_tp1, hg_dist]
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have htp_mem : B.tPt (h + 1) ∈ M.X := by
      have hnb := (B.nonbreak_eq_tPt (i := h + 1) (by omega) (by omega) (by rw [hbrk]; simp)).1
      rw [← hnb]; exact B.sPt_mem (by omega) (by omega)
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).1 htp_mem hnot.2.1
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← hg_qh, hg_dist]
    have hw_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1
    have hne : w ≠ B.qPt h := fun heq => by
      have hcross := (B.break_strict_cross h1 h4 hbrk).2
      rw [heq] at hw_nb; linarith [hw_nb.2]
    exact M.hX hw_nb.1 (qPt_mem B.A (by omega)) hne
  · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [← hg_sh, hg_dist]
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).1 (B.sPt_mem h1 (by omega)) hnot.2.2

end Lemma32

/-! ## Section 5: Lemma 3.4 (Lemma D1 — Rigid `h = 3` Pinning, `|r_4 - L*| > 1`, `ext(r_4) ≤ 1`) -/

section Lemma34

/-- Helper: If `1 ≤ dist (polarVec θ) (polarVec α)` with `|θ - α| ≤ π`, then `π/3 ≤ |θ - α|`. -/
lemma abs_sub_ge_pi_div_three_of_dist_ge_one {θ α : ℝ}
    (hdist : 1 ≤ dist (polarVec θ) (polarVec α)) :
    Real.pi / 3 ≤ |θ - α| := by
  have hpi := Real.pi_pos
  by_contra hlt; push Not at hlt
  have hcos : 1 / 2 < Real.cos (θ - α) := by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs (θ - α)]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
  have hsq : dist (polarVec θ) (polarVec α) ^ 2 < 1 := by
    rw [dist_polarVec_polarVec_sq]; linarith
  nlinarith [dist_nonneg (x := polarVec θ) (y := polarVec α)]

/-- **Rigid `h = 3` Left Pinning (`s_3`):**
When `B.hOpt = some 3`, `B.tau1 3 = 0`, and `dist (B.sPt 3) (B.tPt 2) = 1`:
1. `B.sPt 3 = latPt (B.pPt 2) (B.eVec 2) (1, 2)`,
2. `toFrame (B.pPt 4) (B.eVec 3) (B.sPt 3) = !₂[0, √3]`,
3. for EVERY flat run `[L, 3]` (`L ≤ 2`), `B.sPt 3 = latPt (B.pPt L) (B.eVec L) (3 - L, 2)`! -/
theorem rigid_h3_pin_s3 {M : MinimalCounterexample} (B : StripBreakData M)
    (hτ3 : B.tau1 3 = 0) (hst : dist (B.sPt 3) (B.tPt 2) = 1) :
    B.sPt 3 = latPt (B.pPt 2) (B.eVec 2) (1, 2) ∧
      toFrame (B.pPt 4) (B.eVec 3) (B.sPt 3) = !₂[0, Real.sqrt 3] ∧
      ∀ L : Nat, IsFlatRun B L 3 →
        B.sPt 3 = latPt (B.pPt (L : Int)) (B.eVec L) (3 - (L : Int), 2) := by
  have hfr23 : IsFlatRun B 2 3 := ⟨by omega, by omega, fun j hj1 hj2 => by
    have : j = 3 := by omega
    subst this; exact hτ3⟩
  have he2 := eVec_unit B.A (by omega : 2 ≤ 7)
  have he3_eq : B.eVec 3 = B.eVec 2 := isFlatRun_eVec_eq B hfr23 (by omega) (le_refl 3)
  have hq2 : B.qPt 2 = latPt (B.pPt 2) (B.eVec 2) (0, 1) := by
    simpa using isFlatRun_qPt_eq_latPt B hfr23 (k := 2) (by omega) (by omega)
  have hq3 : B.qPt 3 = latPt (B.pPt 2) (B.eVec 2) (1, 1) := by
    simpa using isFlatRun_qPt_eq_latPt B hfr23 (k := 3) (by omega) (by omega)
  have ht2 : B.tPt 2 = latPt (B.pPt 2) (B.eVec 2) (0, 2) := by
    simpa using isFlatRun_tPt_eq_latPt B hfr23 (k := 2) (by omega) (by omega)
  have hp4 : B.pPt 4 = latPt (B.pPt 2) (B.eVec 2) (2, 0) := by
    simpa using isFlatRun_pPt_eq_latPt B hfr23 (k := 4) (by omega) (by omega)
  have hq3_ne_t2 : B.qPt 3 ≠ B.tPt 2 := by
    have hd : dist (B.qPt 3) (B.tPt 2) = 1 := by
      rw [hq3, ht2, dist_latPt_eq_one_iff (B.pPt 2) he2]; decide
    exact dist_ne_zero.mp (by rw [hd]; norm_num)
  have hq3_q2 : dist (B.qPt 3) (B.qPt 2) = 1 := by
    rw [hq3, hq2, dist_latPt_eq_one_iff (B.pPt 2) he2]; decide
  have ht2_q2 : dist (B.tPt 2) (B.qPt 2) = 1 := by
    rw [ht2, hq2, dist_latPt_eq_one_iff (B.pPt 2) he2]; decide
  have hs3_ne_q2 : B.sPt 3 ≠ B.qPt 2 := (sPt_ne_all_pq B (by omega) (by omega)).2 2 (by omega)
  have hs3_eq : B.sPt 3 = B.qPt 3 + B.tPt 2 - B.qPt 2 :=
    common_unit_circle_other hq3_ne_t2 hq3_q2 ht2_q2
      (B.sPt_dist (i := 3) (by omega) (by omega)) (by rw [dist_comm]; exact hst) hs3_ne_q2
  have hs3_lat2 : B.sPt 3 = latPt (B.pPt 2) (B.eVec 2) (1, 2) := by
    apply toFrame_inj (o := B.pPt 2) he2
    have htf : toFrame (B.pPt 2) (B.eVec 2) (B.qPt 3 + B.tPt 2 - B.qPt 2) =
        toFrame (B.pPt 2) (B.eVec 2) (B.qPt 3) + toFrame (B.pPt 2) (B.eVec 2) (B.tPt 2) -
        toFrame (B.pPt 2) (B.eVec 2) (B.qPt 2) := by
      unfold toFrame
      rw [show B.qPt 3 + B.tPt 2 - B.qPt 2 - B.pPt 2 =
          (B.qPt 3 - B.pPt 2) + (B.tPt 2 - B.pPt 2) - (B.qPt 2 - B.pPt 2) by abel,
          rotBack_sub, rotBack_add]
    rw [hs3_eq, htf, hq3, ht2, hq2, toFrame_latPt he2, toFrame_latPt he2,
        toFrame_latPt he2, toFrame_latPt he2]
    ext c; fin_cases c <;> (simp only [PiLp.add_apply, PiLp.sub_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one, Int.cast_ofNat]; ring)
  have hs3_fr4 : toFrame (B.pPt 4) (B.eVec 3) (B.sPt 3) = !₂[0, Real.sqrt 3] := by
    rw [he3_eq, hs3_lat2, hp4]
    have hsub : toFrame (latPt (B.pPt 2) (B.eVec 2) (2, 0)) (B.eVec 2) (latPt (B.pPt 2) (B.eVec 2) (1, 2)) =
        toFrame (B.pPt 2) (B.eVec 2) (latPt (B.pPt 2) (B.eVec 2) (1, 2)) -
        toFrame (B.pPt 2) (B.eVec 2) (latPt (B.pPt 2) (B.eVec 2) (2, 0)) := by
      rw [toFrame_sub]; rfl
    rw [hsub, toFrame_latPt he2, toFrame_latPt he2]
    ext c; fin_cases c <;> (simp only [PiLp.sub_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one, Int.cast_ofNat]; ring)
  refine ⟨hs3_lat2, hs3_fr4, ?_⟩
  intro L hfr
  have hLR := hfr.1; have hR7 := hfr.2.1
  have heL := eVec_unit B.A (by omega : L ≤ 7)
  have heL2 : B.eVec 2 = B.eVec L := isFlatRun_eVec_eq B hfr (by omega) (by omega)
  have hp2 : toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt 2) = !₂[((2 - L : Nat) : ℝ), 0] := by
    simpa using isFlatRun_toFrame_pPt B hfr (k := 2) (by omega) (by omega)
  apply toFrame_inj (o := B.pPt (L : Int)) heL
  have hshift : toFrame (B.pPt (L : Int)) (B.eVec L) (B.sPt 3) =
      toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt 2) +
      toFrame (B.pPt 2) (B.eVec L) (B.sPt 3) := by
    unfold toFrame; rw [← rotBack_add]; congr 1; abel
  have h2s : toFrame (B.pPt 2) (B.eVec L) (B.sPt 3) = !₂[(1 : ℝ) + (2 : ℝ) / 2, (2 : ℝ) * (Real.sqrt 3 / 2)] := by
    rw [← heL2, hs3_lat2, toFrame_latPt he2]
    simp only [Int.cast_one, Int.cast_ofNat]
  rw [hshift, hp2, h2s, toFrame_latPt heL]
  ext c; fin_cases c
  · simp only [PiLp.add_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Int.cast_sub, Int.cast_ofNat, Int.cast_natCast]
    rw [Nat.cast_sub (by omega : L ≤ 2)]; push_cast; ring
  · simp only [PiLp.add_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Int.cast_ofNat, zero_add]

/-- Helper: `dist (polarVec (π/3 - τ4) + polarVec (-Φ)) (polarVec (-τ4) + polarVec (π/3 - Φ)) < 1`
for `0 ≤ τ5 < π/3`, ruling out the inward equilateral apex `w_in` in `rigid_h3_pin_r4`. -/
lemma rigid_h3_wIn_dist_q5_lt_one {τ4 τ5 : ℝ} (hτ5_nn : 0 ≤ τ5) (hτ5_lt : τ5 < Real.pi / 3) :
    let Φ := τ4 + τ5
    dist (polarVec (Real.pi / 3 - τ4) + polarVec (-Φ)) (polarVec (-τ4) + polarVec (Real.pi / 3 - Φ)) < 1 := by
  set Φ := τ4 + τ5
  have h23 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  have ht1 : polarVec (Real.pi / 3 - τ4) - polarVec (-τ4) = polarVec (2 * Real.pi / 3 - τ4) := by
    ext c; fin_cases c
    · simp only [PiLp.sub_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [Real.cos_sub, Real.cos_sub, Real.cos_neg, h23, Real.cos_pi_sub, Real.sin_pi_sub,
          Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    · simp only [PiLp.sub_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Real.sin_sub, Real.sin_sub, Real.sin_neg, h23, Real.cos_pi_sub, Real.sin_pi_sub,
          Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have ht2 : polarVec (-Φ) - polarVec (Real.pi / 3 - Φ) = -(polarVec (2 * Real.pi / 3 - Φ)) := by
    ext c; fin_cases c
    · simp only [PiLp.sub_apply, PiLp.neg_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [Real.cos_sub, Real.cos_sub, Real.cos_neg, h23, Real.cos_pi_sub, Real.sin_pi_sub,
          Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    · simp only [PiLp.sub_apply, PiLp.neg_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Real.sin_sub, Real.sin_sub, Real.sin_neg, h23, Real.cos_pi_sub, Real.sin_pi_sub,
          Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hv : (polarVec (Real.pi / 3 - τ4) + polarVec (-Φ)) - (polarVec (-τ4) + polarVec (Real.pi / 3 - Φ)) =
      polarVec (2 * Real.pi / 3 - τ4) - polarVec (2 * Real.pi / 3 - Φ) := by
    calc polarVec (Real.pi / 3 - τ4) + polarVec (-Φ) - (polarVec (-τ4) + polarVec (Real.pi / 3 - Φ))
        = (polarVec (Real.pi / 3 - τ4) - polarVec (-τ4)) + (polarVec (-Φ) - polarVec (Real.pi / 3 - Φ)) := by abel
      _ = polarVec (2 * Real.pi / 3 - τ4) - polarVec (2 * Real.pi / 3 - Φ) := by rw [ht1, ht2]; abel
  have hsq : dist (polarVec (Real.pi / 3 - τ4) + polarVec (-Φ)) (polarVec (-τ4) + polarVec (Real.pi / 3 - Φ)) ^ 2 < 1 := by
    have hd : dist (polarVec (Real.pi / 3 - τ4) + polarVec (-Φ)) (polarVec (-τ4) + polarVec (Real.pi / 3 - Φ)) ^ 2 =
        dist (polarVec (2 * Real.pi / 3 - τ4)) (polarVec (2 * Real.pi / 3 - Φ)) ^ 2 := by
      rw [plane_dist_sq, plane_dist_sq]
      have h0 := plane_eq_0 hv; have h1 := plane_eq_1 hv
      simp only [PiLp.sub_apply] at h0 h1; rw [h0, h1]
    rw [hd, dist_polarVec_polarVec_sq, show 2 * Real.pi / 3 - τ4 - (2 * Real.pi / 3 - Φ) = τ5 by dsimp only [Φ]; ring]
    have hcos : 1 / 2 < Real.cos τ5 :=
      cos_gt_half_of_abs_lt_pi_div_three (by rw [abs_of_nonneg hτ5_nn]; exact hτ5_lt)
    linarith
  nlinarith [dist_nonneg (x := polarVec (Real.pi / 3 - τ4) + polarVec (-Φ))
    (y := polarVec (-τ4) + polarVec (Real.pi / 3 - Φ))]

/-- **Rigid `h = 3` Right Pinning (`r_4`):**
When `B.hOpt = some 3` and `dist (B.rPt 4) (B.tPt 4) = 1`:
`toFrame (B.pPt 4) (B.eVec 3) (B.rPt 4) = !₂[cos (π/3 - τ_4) + cos (2π/3 - (τ_4 + τ_5)), sin (π/3 - τ_4) + sin (2π/3 - (τ_4 + τ_5))]`! -/
theorem rigid_h3_pin_r4 {M : MinimalCounterexample} (B : StripBreakData M)
    (hbrk : B.hOpt = some 3) (hrt : dist (B.rPt 4) (B.tPt 4) = 1) :
    toFrame (B.pPt 4) (B.eVec 3) (B.rPt 4) =
      !₂[Real.cos (Real.pi / 3 - B.tau1 4) + Real.cos (2 * Real.pi / 3 - (B.tau1 4 + B.tau1 5)),
         Real.sin (Real.pi / 3 - B.tau1 4) + Real.sin (2 * Real.pi / 3 - (B.tau1 4 + B.tau1 5))] := by
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  set τ4 := B.tau1 4
  set τ5 := B.tau1 5
  set Φ := τ4 + τ5
  have hphi4 : phiCum B.A 3 - phiCum B.A 4 = -τ4 := by
    change phiCum B.A 3 - phiCum B.A 4 = -tau1 B.A 4; rw [phiCum_succ B.A 3]; ring
  have hphi5 : phiCum B.A 3 - phiCum B.A 5 = -Φ := by
    change phiCum B.A 3 - phiCum B.A 5 = -(tau1 B.A 4 + tau1 B.A 5)
    rw [phiCum_succ B.A 4, phiCum_succ B.A 3]; ring
  have hq4 : toFrame (B.pPt 4) (B.eVec 3) (B.qPt 4) = polarVec (Real.pi / 3 - τ4) := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 4) = toFrame (B.pPt 3) (B.eVec 3) (B.pPt 4) + polarVec (-τ4 + Real.pi / 3) := by
      simpa [hphi4] using toFrame_qPt_eq B.A (k := 3) (j := 4) (by omega) (by omega)
    have hsub : toFrame (B.pPt 4) (B.eVec 3) (B.qPt 4) =
        toFrame (B.pPt 3) (B.eVec 3) (B.qPt 4) - toFrame (B.pPt 3) (B.eVec 3) (B.pPt 4) := by
      rw [toFrame_sub]; rfl
    rw [hsub, h, add_sub_cancel_left]; congr 1; ring
  have ht4 : toFrame (B.pPt 4) (B.eVec 3) (B.tPt 4) = polarVec (Real.pi / 3 - τ4) + polarVec (Real.pi / 3 - Φ) := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.tPt 4) = toFrame (B.pPt 3) (B.eVec 3) (B.qPt 4) + polarVec (-Φ + Real.pi / 3) := by
      simpa [hphi5] using toFrame_tPt_eq B.A (k := 3) (j := 4) (by omega) (by omega)
    have hsub : toFrame (B.pPt 4) (B.eVec 3) (B.tPt 4) =
        toFrame (B.pPt 4) (B.eVec 3) (B.qPt 4) +
        (toFrame (B.pPt 3) (B.eVec 3) (B.tPt 4) - toFrame (B.pPt 3) (B.eVec 3) (B.qPt 4)) := by
      rw [toFrame_sub]; unfold toFrame; rw [← rotBack_add]; congr 1; abel
    rw [hsub, hq4, h, add_sub_cancel_left]; congr 2; ring
  have hq5 : toFrame (B.pPt 4) (B.eVec 3) (B.qPt 5) = polarVec (-τ4) + polarVec (Real.pi / 3 - Φ) := by
    have hp : toFrame (B.pPt 3) (B.eVec 3) (B.pPt 5) - toFrame (B.pPt 3) (B.eVec 3) (B.pPt 4) = polarVec (-τ4) := by
      simpa [hphi4] using toFrame_pPt_diff_succ B.A (k := 3) (j := 4) (by omega) (by omega)
    have hq : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 5) = toFrame (B.pPt 3) (B.eVec 3) (B.pPt 5) + polarVec (-Φ + Real.pi / 3) := by
      simpa [hphi5] using toFrame_qPt_eq B.A (k := 3) (j := 5) (by omega) (by omega)
    have hsub : toFrame (B.pPt 4) (B.eVec 3) (B.qPt 5) =
        (toFrame (B.pPt 3) (B.eVec 3) (B.pPt 5) - toFrame (B.pPt 3) (B.eVec 3) (B.pPt 4)) +
        (toFrame (B.pPt 3) (B.eVec 3) (B.qPt 5) - toFrame (B.pPt 3) (B.eVec 3) (B.pPt 5)) := by
      rw [toFrame_sub, toFrame_sub]; unfold toFrame; rw [← rotBack_add]; congr 1; abel
    rw [hsub, hp, hq, add_sub_cancel_left]; congr 2; ring
  set q4F := polarVec (Real.pi / 3 - τ4)
  set t4F := polarVec (Real.pi / 3 - τ4) + polarVec (Real.pi / 3 - Φ)
  set wIn := polarVec (Real.pi / 3 - τ4) + polarVec (-Φ)
  have hqt : q4F ≠ t4F := by
    have hd : dist q4F t4F = 1 := by
      rw [← hq4, ← ht4, toFrame_dist (o := B.pPt 4) he3]; exact (tPt_dists B.A (by omega : 4 ≤ 6)).1
    exact dist_ne_zero.mp (by rw [hd]; norm_num)
  have hqw : dist q4F wIn = 1 := by
    have hsq : dist q4F wIn ^ 2 = 1 := by
      rw [dist_comm, plane_dist_sq]; dsimp only [wIn, q4F]
      simp only [PiLp.add_apply, add_sub_cancel_left, polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [Real.sin_sq_add_cos_sq (-Φ)]
    nlinarith [dist_nonneg (x := q4F) (y := wIn)]
  have htw : dist t4F wIn = 1 := by
    have hsq : dist t4F wIn ^ 2 = 1 := by
      rw [dist_comm]; dsimp only [wIn, t4F]; rw [dist_add_left, dist_polarVec_polarVec_sq,
          show -Φ - (Real.pi / 3 - Φ) = -(Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]; ring
    nlinarith [dist_nonneg (x := t4F) (y := wIn)]
  have hr4_ne_wIn : toFrame (B.pPt 4) (B.eVec 3) (B.rPt 4) ≠ wIn := by
    intro heq
    have hsep := (B_sep_rhp1 B (Or.inr rfl) hbrk).2.1 5 (by omega) (by omega)
    rw [← toFrame_dist (o := B.pPt 4) he3, heq, hq5] at hsep
    have hlt := rigid_h3_wIn_dist_q5_lt_one (τ4 := τ4) (tau1_nonneg B.A 5) (tau1_lt B.A (by omega) (by omega))
    linarith
  have hqr4 : dist q4F (toFrame (B.pPt 4) (B.eVec 3) (B.rPt 4)) = 1 := by
    rw [← hq4, toFrame_dist (o := B.pPt 4) he3]; exact B.rPt_dist (i := 4) (by omega) (by omega)
  have htr4 : dist t4F (toFrame (B.pPt 4) (B.eVec 3) (B.rPt 4)) = 1 := by
    rw [← ht4, toFrame_dist (o := B.pPt 4) he3, dist_comm]; exact hrt
  have hpin := common_unit_circle_other hqt hqw htw hqr4 htr4 hr4_ne_wIn
  rw [hpin]
  have h23 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  ext c; fin_cases c
  · simp only [PiLp.add_apply, PiLp.sub_apply, q4F, t4F, wIn, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Real.cos_sub (Real.pi / 3) Φ, Real.cos_sub (2 * Real.pi / 3) Φ, Real.cos_neg,
        h23, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  · simp only [PiLp.add_apply, PiLp.sub_apply, q4F, t4F, wIn, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Real.sin_sub (Real.pi / 3) Φ, Real.sin_sub (2 * Real.pi / 3) Φ, Real.sin_neg,
        h23, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
end Lemma34

end Erdos1066.Lower5_19.ClassI

