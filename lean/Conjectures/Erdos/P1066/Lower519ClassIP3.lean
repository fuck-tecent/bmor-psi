import Conjectures.Erdos.P1066.Lower519StripBreak
import Conjectures.Erdos.P1066.Lower519ClassIP2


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
section Lemma34

/-- Helper: Coordinate-space Lemma 3.4 Part 2 cap (`ext(r_4) ≤ 1` when `r4F - s3F = polarVec ψ`, `L* = s3F + polarVec (π/3)`). -/
lemma lemma_3_4_D1_part2_cap {M : MinimalCounterexample} (B : StripBreakData M)
    (hbrk : B.hOpt = some 3)
    {ψ : ℝ} (hψ_lo : -(Real.pi / 6) < ψ) (hψ_neg : ψ < 0)
    (hΦ_ge : Real.pi / 6 ≤ B.tau1 4 + B.tau1 5) (hΦ_lt : B.tau1 4 + B.tau1 5 < Real.pi / 3)
    (hs3_fr4 : toFrame (B.pPt 4) (B.eVec 3) (B.sPt 3) = !₂[0, Real.sqrt 3])
    (hr4_fr4 : toFrame (B.pPt 4) (B.eVec 3) (B.rPt 4) =
      !₂[Real.cos (Real.pi / 3 - B.tau1 4) + Real.cos (2 * Real.pi / 3 - (B.tau1 4 + B.tau1 5)),
         Real.sin (Real.pi / 3 - B.tau1 4) + Real.sin (2 * Real.pi / 3 - (B.tau1 4 + B.tau1 5))])
    (hcos_ψ : Real.cos ψ = (toFrame (B.pPt 4) (B.eVec 3) (B.rPt 4) - toFrame (B.pPt 4) (B.eVec 3) (B.sPt 3)) 0)
    (hsin_ψ : Real.sin ψ = (toFrame (B.pPt 4) (B.eVec 3) (B.rPt 4) - toFrame (B.pPt 4) (B.eVec 3) (B.sPt 3)) 1)
    {Lstar : Plane} (hLstar_mem : Lstar ∈ M.X)
    (hLstar_fr4 : toFrame (B.pPt 4) (B.eVec 3) Lstar = !₂[1 / 2, 3 * Real.sqrt 3 / 2])
    (hr4_Lstar : 1 < dist (B.rPt 4) Lstar) :
    (unitNbs M.X (B.rPt 4) \ {B.qPt 4, B.tPt 4, B.sPt 3}).card ≤ 1 := by
  classical
  have hpi := Real.pi_pos
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  set τ4 := B.tau1 4
  set Φ := B.tau1 4 + B.tau1 5
  set r4F := toFrame (B.pPt 4) (B.eVec 3) (B.rPt 4)
  set s3F := toFrame (B.pPt 4) (B.eVec 3) (B.sPt 3)
  set E := unitNbs M.X (B.rPt 4) \ {B.qPt 4, B.tPt 4, B.sPt 3}
  have heΦ : (polarVec (-Φ)) 0 ^ 2 + (polarVec (-Φ)) 1 ^ 2 = 1 := by
    change Real.cos (-Φ) ^ 2 + Real.sin (-Φ) ^ 2 = 1; linarith [Real.sin_sq_add_cos_sq (-Φ)]
  let f : Plane → Plane := fun w => rotBack (polarVec (-Φ)) (toFrame (B.pPt 4) (B.eVec 3) w - r4F)
  have hf_dist : ∀ x y : Plane, dist (f x) (f y) = dist x y := fun x y => by
    dsimp only [f]; rw [rotBack_dist heΦ, dist_sub_right, toFrame_dist (o := B.pPt 4) he3]
  have hphi4 : phiCum B.A 3 - phiCum B.A 4 = -τ4 := by
    change phiCum B.A 3 - phiCum B.A 4 = -tau1 B.A 4; rw [phiCum_succ B.A 3]; ring
  have hphi5 : phiCum B.A 3 - phiCum B.A 5 = -Φ := by
    change phiCum B.A 3 - phiCum B.A 5 = -(tau1 B.A 4 + tau1 B.A 5)
    rw [phiCum_succ B.A 4, phiCum_succ B.A 3]; ring
  have hq4F : toFrame (B.pPt 4) (B.eVec 3) (B.qPt 4) = polarVec (Real.pi / 3 - τ4) := by
    have h : toFrame (B.pPt 3) (B.eVec 3) (B.qPt 4) = toFrame (B.pPt 3) (B.eVec 3) (B.pPt 4) + polarVec (-τ4 + Real.pi / 3) := by
      simpa [hphi4] using toFrame_qPt_eq B.A (k := 3) (j := 4) (by omega) (by omega)
    have hsub : toFrame (B.pPt 4) (B.eVec 3) (B.qPt 4) =
        toFrame (B.pPt 3) (B.eVec 3) (B.qPt 4) - toFrame (B.pPt 3) (B.eVec 3) (B.pPt 4) := by
      rw [toFrame_sub]; rfl
    rw [hsub, h, add_sub_cancel_left]; congr 1; ring
  have hf_t4 : f (B.tPt 4) = polarVec 0 := by
    have ht4F : toFrame (B.pPt 4) (B.eVec 3) (B.tPt 4) = polarVec (Real.pi / 3 - τ4) + polarVec (Real.pi / 3 - Φ) := by
      have ht : toFrame (B.pPt 3) (B.eVec 3) (B.tPt 4) = toFrame (B.pPt 3) (B.eVec 3) (B.qPt 4) + polarVec (-Φ + Real.pi / 3) := by
        simpa [hphi5] using toFrame_tPt_eq B.A (k := 3) (j := 4) (by omega) (by omega)
      have hsub : toFrame (B.pPt 4) (B.eVec 3) (B.tPt 4) =
          toFrame (B.pPt 4) (B.eVec 3) (B.qPt 4) +
          (toFrame (B.pPt 3) (B.eVec 3) (B.tPt 4) - toFrame (B.pPt 3) (B.eVec 3) (B.qPt 4)) := by
        rw [toFrame_sub]; unfold toFrame; rw [← rotBack_add]; congr 1; abel
      rw [hsub, hq4F, ht, add_sub_cancel_left]; congr 2; ring
    have h23 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    have hdiff_t : toFrame (B.pPt 4) (B.eVec 3) (B.tPt 4) - r4F = polarVec (-Φ) := by
      rw [ht4F, hr4_fr4]
      ext c; fin_cases c
      · simp only [PiLp.add_apply, PiLp.sub_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [Real.cos_sub (Real.pi / 3) Φ, Real.cos_sub (2 * Real.pi / 3) Φ, Real.cos_neg,
            h23, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
      · simp only [PiLp.add_apply, PiLp.sub_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [Real.sin_sub (Real.pi / 3) Φ, Real.sin_sub (2 * Real.pi / 3) Φ, Real.sin_neg,
            h23, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    dsimp only [f]; rw [hdiff_t, rotBack_polarVec, sub_self]
  have hf_q4 : f (B.qPt 4) = polarVec (5 * Real.pi / 3) := by
    have hdiff_q : toFrame (B.pPt 4) (B.eVec 3) (B.qPt 4) - r4F = polarVec (5 * Real.pi / 3 - Φ) := by
      rw [hq4F, hr4_fr4]
      ext c; fin_cases c
      · simp only [PiLp.sub_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        have hneg : -(Real.cos (2 * Real.pi / 3 - Φ)) = Real.cos (5 * Real.pi / 3 - Φ) := by
          rw [show 5 * Real.pi / 3 - Φ = (2 * Real.pi / 3 - Φ) + Real.pi by ring, Real.cos_add_pi]
        linarith
      · simp only [PiLp.sub_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hneg : -(Real.sin (2 * Real.pi / 3 - Φ)) = Real.sin (5 * Real.pi / 3 - Φ) := by
          rw [show 5 * Real.pi / 3 - Φ = (2 * Real.pi / 3 - Φ) + Real.pi by ring, Real.sin_add_pi]
        linarith
    dsimp only [f]; rw [hdiff_q, rotBack_polarVec]; congr 1; ring
  have hf_s3 : f (B.sPt 3) = polarVec (Real.pi + ψ + Φ) := by
    have hdiff_s : toFrame (B.pPt 4) (B.eVec 3) (B.sPt 3) - r4F = polarVec (Real.pi + ψ) := by
      simp only [PiLp.sub_apply] at hcos_ψ hsin_ψ
      ext c; fin_cases c
      · simp only [PiLp.sub_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [add_comm Real.pi ψ, Real.cos_add_pi, hcos_ψ]; dsimp only [r4F]; ring
      · simp only [PiLp.sub_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [add_comm Real.pi ψ, Real.sin_add_pi, hsin_ψ]; dsimp only [r4F]; ring
    dsimp only [f]; rw [hdiff_s, rotBack_polarVec]; congr 1; ring
  have hE_ang : ∀ w ∈ E, (f w) 0 ^ 2 + (f w) 1 ^ 2 = 1 ∧
      Real.pi / 3 ≤ unitAngle (f w) ∧ unitAngle (f w) ≤ 2 * Real.pi / 3 + ψ + Φ := by
    intro w hw
    have hw_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hfw_u : (f w) 0 ^ 2 + (f w) 1 ^ 2 = 1 := by
      have hsq : dist (f w) (f (B.rPt 4)) ^ 2 = 1 := by rw [hf_dist, dist_comm, hw_nb.2]; norm_num
      have h0 : f (B.rPt 4) = !₂[0, 0] := by dsimp only [f, r4F]; rw [sub_self]; ext c; fin_cases c <;> simp [rotBack]
      rw [h0, plane_dist_sq] at hsq
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hsq; linarith
    have hfw_p : f w = polarVec (unitAngle (f w)) := by
      ext c; fin_cases c
      · exact (cos_unitAngle hfw_u).symm
      · exact (sin_unitAngle hfw_u).symm
    have hmem := unitAngle_mem_Ico hfw_u
    have hd_t4 : 1 ≤ dist (polarVec (unitAngle (f w))) (polarVec 0) := by
      rw [← hfw_p, ← hf_t4, hf_dist]
      have ht4_mem : B.tPt 4 ∈ M.X := by
        have hnb := (B.nonbreak_eq_tPt (i := 4) (by omega) (by omega) (by rw [hbrk]; simp)).1
        rw [← hnb]; exact B.sPt_mem (by omega) (by omega)
      exact M.hX hw_nb.1 ht4_mem hnot.2.1
    have hd_q4 : 1 ≤ dist (polarVec (unitAngle (f w))) (polarVec (5 * Real.pi / 3)) := by
      rw [← hfw_p, ← hf_q4, hf_dist]; exact M.hX hw_nb.1 (qPt_mem B.A (by omega)) hnot.1
    have hd_s3 : 1 ≤ dist (polarVec (unitAngle (f w))) (polarVec (Real.pi + ψ + Φ)) := by
      rw [← hfw_p, ← hf_s3, hf_dist]; exact M.hX hw_nb.1 (B.sPt_mem (by omega) (by omega)) hnot.2.2
    have hlo : Real.pi / 3 ≤ unitAngle (f w) := by
      have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd_t4
      rw [sub_zero, abs_of_nonneg hmem.1] at h; exact h
    have hhi_t : unitAngle (f w) ≤ 5 * Real.pi / 3 := by
      have hd' : 1 ≤ dist (polarVec (unitAngle (f w))) (polarVec (2 * Real.pi)) := by
        rw [show polarVec (2 * Real.pi) = polarVec 0 by simpa using polarVec_add_two_pi 0]; exact hd_t4
      have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd'
      rw [abs_of_neg (by linarith [hmem.2])] at h; linarith
    have hhi_q : unitAngle (f w) ≤ 4 * Real.pi / 3 := by
      have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd_q4
      rw [abs_of_nonpos (by linarith)] at h; linarith
    have hhi_s : unitAngle (f w) ≤ 2 * Real.pi / 3 + ψ + Φ := by
      have h := abs_sub_ge_pi_div_three_of_dist_ge_one hd_s3
      rcases le_or_gt (unitAngle (f w)) (Real.pi + ψ + Φ) with hle | hgt
      · rw [abs_of_nonpos (by linarith)] at h; linarith
      · rw [abs_of_pos (by linarith)] at h; linarith
    exact ⟨hfw_u, hlo, hhi_s⟩
  by_contra hgt; push Not at hgt
  obtain ⟨w1, hw1, w2, hw2, hne⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨hu1, hlo1, hhi1⟩ := hE_ang w1 hw1
  obtain ⟨hu2, hlo2, hhi2⟩ := hE_ang w2 hw2
  have hdist12 : 1 ≤ dist (f w1) (f w2) := by
    rw [hf_dist]
    exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw1).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw2).1).1 hne
  have hpick : ∃ w ∈ E, 2 * Real.pi / 3 ≤ unitAngle (f w) ∧ unitAngle (f w) ≤ 2 * Real.pi / 3 + ψ + Φ := by
    rcases le_or_gt (unitAngle (f w1)) (unitAngle (f w2)) with hle | hgt'
    · have hgap := (unitAngle_gap_ge_pi_div_three hu1 hu2 hdist12 hle).1
      exact ⟨w2, hw2, by linarith, hhi2⟩
    · have hgap := (unitAngle_gap_ge_pi_div_three hu2 hu1 (by rwa [dist_comm]) (le_of_lt hgt')).1
      exact ⟨w1, hw1, by linarith, hhi1⟩
  obtain ⟨w, hw, hθ_lo, hθ_hi⟩ := hpick
  obtain ⟨huw, _, _⟩ := hE_ang w hw
  set δ : ℝ := unitAngle (f w) - Φ - Real.pi / 3
  have hpart2 := (lemma_3_4_D1_part2 (δ := δ) hψ_lo hψ_neg hΦ_ge (by dsimp only [δ]; linarith) (by dsimp only [δ]; linarith)).2
  have hw_frame : toFrame (B.pPt 4) (B.eVec 3) w - r4F = polarVec (Real.pi / 3 + δ) := by
    have hfw_p : f w = polarVec (unitAngle (f w)) := by
      ext c; fin_cases c
      · exact (cos_unitAngle huw).symm
      · exact (sin_unitAngle huw).symm
    have h1 := rotFromX_rotBack (u := toFrame (B.pPt 4) (B.eVec 3) w - r4F) heΦ
    change rotFromX (polarVec (-Φ)) (f w) = _ at h1
    rw [hfw_p] at h1
    have h2 := rotFromX_polarVec (-Φ) (unitAngle (f w))
    rw [h2] at h1
    rw [← h1]; congr 1; dsimp only [δ]; ring
  have hdist_wL_sq : dist w Lstar ^ 2 < 1 := by
    rw [← toFrame_dist (o := B.pPt 4) he3, plane_dist_sq]
    have hdiff_eq : toFrame (B.pPt 4) (B.eVec 3) w - toFrame (B.pPt 4) (B.eVec 3) Lstar =
        (r4F - s3F) + (toFrame (B.pPt 4) (B.eVec 3) w - r4F) - (toFrame (B.pPt 4) (B.eVec 3) Lstar - s3F) := by abel
    have hL_sub : toFrame (B.pPt 4) (B.eVec 3) Lstar - s3F = polarVec (Real.pi / 3) := by
      rw [hLstar_fr4, hs3_fr4]
      ext c; fin_cases c
      · simp only [PiLp.sub_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          Real.cos_pi_div_three, sub_zero]
      · simp only [PiLp.sub_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_zero, Real.sin_pi_div_three]; ring
    have h0 := plane_eq_0 hdiff_eq; have h1 := plane_eq_1 hdiff_eq
    rw [hw_frame, hL_sub] at h0 h1
    simp only [PiLp.add_apply, PiLp.sub_apply, polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 hcos_ψ hsin_ψ
    change (toFrame (B.pPt 4) (B.eVec 3) w 0 - toFrame (B.pPt 4) (B.eVec 3) Lstar 0) ^ 2 +
        (toFrame (B.pPt 4) (B.eVec 3) w 1 - toFrame (B.pPt 4) (B.eVec 3) Lstar 1) ^ 2 < 1
    rw [h0, h1, ← hcos_ψ, ← hsin_ψ]
    exact hpart2
  have hw_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1
  have hw_ne_L : w ≠ Lstar := fun heq => by rw [heq] at hw_nb; linarith [hw_nb.2]
  have hge1 : 1 ≤ dist w Lstar := M.hX hw_nb.1 hLstar_mem hw_ne_L
  nlinarith

/-- **Lemma 3.4 (Lemma D1 — Complete Rigid `h = 3` Theorem over ALL `τ_5 ∈ [0, π/3)`):**
For `B : StripBreakData M` with `B.hOpt = some 3`, `B.tau1 3 = 0`, `s_3 r_4 ∈ E`, `s_3 t_2 ∈ E`, `r_4 t_4 ∈ E`,
setting `Lstar := B.sPt 3 + rotFromX (B.eVec 3) (polarVec (π/3))`:
1. For every flat run `[L, 3]`, `Lstar = latPt (B.pPt L) (B.eVec L) (3 - L, 3)`;
2. `1 < dist (B.rPt 4) Lstar` strictly;
3. If `Lstar ∈ M.X`, then `|(unitNbs M.X (B.rPt 4)) \ {B.qPt 4, B.tPt 4, B.sPt 3}| ≤ 1`! -/
theorem lemma_3_4_D1_rigid_h3 {M : MinimalCounterexample} (B : StripBreakData M)
    (hbrk : B.hOpt = some 3) (hτ3 : B.tau1 3 = 0)
    (hsr : dist (B.sPt 3) (B.rPt 4) = 1)
    (hst : dist (B.sPt 3) (B.tPt 2) = 1)
    (hrt : dist (B.rPt 4) (B.tPt 4) = 1) :
    let Lstar : Plane := B.sPt 3 + rotFromX (B.eVec 3) (polarVec (Real.pi / 3))
    (∀ L : Nat, IsFlatRun B L 3 → Lstar = latPt (B.pPt (L : Int)) (B.eVec L) (3 - (L : Int), 3)) ∧
    1 < dist (B.rPt 4) Lstar ∧
    (Lstar ∈ M.X → (unitNbs M.X (B.rPt 4) \ {B.qPt 4, B.tPt 4, B.sPt 3}).card ≤ 1) := by
  have hpi := Real.pi_pos
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  set Lstar : Plane := B.sPt 3 + rotFromX (B.eVec 3) (polarVec (Real.pi / 3))
  obtain ⟨_, hs3_fr4, hs3_all⟩ := rigid_h3_pin_s3 B hτ3 hst
  have hr4_fr4 := rigid_h3_pin_r4 B hbrk hrt
  set τ4 := B.tau1 4
  set τ5 := B.tau1 5
  set Φ := τ4 + τ5
  have hτ4_pos : 0 < τ4 := (B.break_turn_sum (i := 3) (by omega) (by omega) hbrk).2
  have hτ5_nn : 0 ≤ τ5 := tau1_nonneg B.A 5
  have hΦ_lt : Φ < Real.pi / 3 := by
    have ha := phiCum_succ B.A 3; have hb := phiCum_succ B.A 4
    change tau1 B.A 4 + tau1 B.A 5 < Real.pi / 3
    linarith [phiCum_nonneg B.A 3, phiCum_lt B.A (by omega : 5 ≤ 7)]
  have hΦ_ge : Real.pi / 6 ≤ Φ := by
    have hts := (B.break_turn_sum (i := 3) (by omega) (by omega) hbrk).1
    change Real.pi / 3 ≤ B.tau1 3 + 2 * τ4 + τ5 at hts
    rw [hτ3] at hts; dsimp only [Φ]; linarith
  have hLstar_fr4 : toFrame (B.pPt 4) (B.eVec 3) Lstar = !₂[1 / 2, 3 * Real.sqrt 3 / 2] := by
    have hadd : toFrame (B.pPt 4) (B.eVec 3) Lstar =
        toFrame (B.pPt 4) (B.eVec 3) (B.sPt 3) + polarVec (Real.pi / 3) := by
      dsimp only [Lstar]; unfold toFrame
      rw [show B.sPt 3 + rotFromX (B.eVec 3) (polarVec (Real.pi / 3)) - B.pPt 4 =
          (B.sPt 3 - B.pPt 4) + rotFromX (B.eVec 3) (polarVec (Real.pi / 3)) by abel,
          rotBack_add, rotBack_rotFromX he3]
    rw [hadd, hs3_fr4]
    ext c; fin_cases c
    · simp only [PiLp.add_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Real.cos_pi_div_three, zero_add]
    · simp only [PiLp.add_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero, Real.sin_pi_div_three]; ring
  have hLstar_lat : ∀ L : Nat, IsFlatRun B L 3 →
      Lstar = latPt (B.pPt (L : Int)) (B.eVec L) (3 - (L : Int), 3) := by
    intro L hfr
    have hLR := hfr.1; have hR7 := hfr.2.1
    have heL := eVec_unit B.A (by omega : L ≤ 7)
    have he3L : B.eVec 3 = B.eVec L := isFlatRun_eVec_eq B hfr (by omega) (le_refl 3)
    apply toFrame_inj (o := B.pPt (L : Int)) heL
    have hadd : toFrame (B.pPt (L : Int)) (B.eVec L) Lstar =
        toFrame (B.pPt (L : Int)) (B.eVec L) (B.sPt 3) + polarVec (Real.pi / 3) := by
      dsimp only [Lstar]; rw [he3L]; unfold toFrame
      rw [show B.sPt 3 + rotFromX (B.eVec L) (polarVec (Real.pi / 3)) - B.pPt (L : Int) =
          (B.sPt 3 - B.pPt (L : Int)) + rotFromX (B.eVec L) (polarVec (Real.pi / 3)) by abel,
          rotBack_add, rotBack_rotFromX heL]
    rw [hadd, hs3_all L hfr, toFrame_latPt heL, toFrame_latPt heL]
    ext c; fin_cases c
    · simp only [PiLp.add_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Real.cos_pi_div_three, Int.cast_ofNat]; ring
    · simp only [PiLp.add_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero, Real.sin_pi_div_three, Int.cast_ofNat]; ring
  have hunit_sr : (Real.cos (Real.pi / 3 - τ4) + Real.cos (2 * Real.pi / 3 - Φ)) ^ 2 +
      (Real.sin (Real.pi / 3 - τ4) + Real.sin (2 * Real.pi / 3 - Φ) - Real.sqrt 3) ^ 2 = 1 := by
    have hsq : dist (toFrame (B.pPt 4) (B.eVec 3) (B.rPt 4)) (toFrame (B.pPt 4) (B.eVec 3) (B.sPt 3)) ^ 2 = 1 := by
      rw [toFrame_dist (o := B.pPt 4) he3, dist_comm, hsr]; norm_num
    rw [hr4_fr4, hs3_fr4, plane_dist_sq] at hsq
    simpa only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] using hsq
  have hp1 := lemma_3_4_D1_part1 hτ4_pos hτ5_nn hΦ_lt hunit_sr
  have hr4_Lstar : 1 < dist (B.rPt 4) Lstar := by
    rw [← toFrame_dist (o := B.pPt 4) he3, hr4_fr4, hLstar_fr4]; exact hp1.2.2.2.2
  refine ⟨hLstar_lat, hr4_Lstar, ?_⟩
  intro hLstar_mem
  set diffSR : Plane := toFrame (B.pPt 4) (B.eVec 3) (B.rPt 4) - toFrame (B.pPt 4) (B.eVec 3) (B.sPt 3)
  have hdiff_unit : diffSR 0 ^ 2 + diffSR 1 ^ 2 = 1 := by
    have hsq : dist (toFrame (B.pPt 4) (B.eVec 3) (B.rPt 4)) (toFrame (B.pPt 4) (B.eVec 3) (B.sPt 3)) ^ 2 = 1 := by
      rw [toFrame_dist (o := B.pPt 4) he3, dist_comm, hsr]; norm_num
    rw [plane_dist_sq] at hsq; simpa only [diffSR, PiLp.sub_apply] using hsq
  set ψ : ℝ := unitAngle diffSR - 2 * Real.pi
  have hmem_ψ := unitAngle_mem_Ico hdiff_unit
  have hcos_ψ : Real.cos ψ = diffSR 0 := by
    dsimp only [ψ]; rw [Real.cos_sub_two_pi]; exact cos_unitAngle hdiff_unit
  have hsin_ψ : Real.sin ψ = diffSR 1 := by
    dsimp only [ψ]; rw [Real.sin_sub_two_pi]; exact sin_unitAngle hdiff_unit
  have hdiff0_pos : 0 < diffSR 0 := by
    dsimp only [diffSR]; rw [hr4_fr4, hs3_fr4]
    simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, sub_zero]; exact hp1.2.1
  have hdiff1_neg : diffSR 1 < 0 := by
    have hr4_1_lt : Real.sin (Real.pi / 3 - τ4) + Real.sin (2 * Real.pi / 3 - Φ) < Real.sqrt 3 := hp1.2.2.1
    dsimp only [diffSR]; rw [hr4_fr4, hs3_fr4]
    simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hr4_1_lt]
  have hdiff1_lo : -(1 / (2 * Real.sqrt 3)) ≤ diffSR 1 := by
    dsimp only [diffSR]; rw [hr4_fr4, hs3_fr4]
    simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; exact hp1.2.2.2.1
  have hψ_neg : ψ < 0 := by dsimp only [ψ]; linarith [hmem_ψ.2]
  have hψ_gt_half : -(Real.pi / 2) < ψ := by
    by_contra hle; push Not at hle
    have hcos_np : Real.cos ψ ≤ 0 := by
      have h1 : Real.pi / 2 ≤ -ψ := by linarith
      have h2 : -ψ ≤ 3 * Real.pi / 2 := by
        by_contra hgt; push Not at hgt
        have hsin_nn : 0 ≤ Real.sin ψ := by
          rw [show ψ = (ψ + 2 * Real.pi) - 2 * Real.pi by ring, Real.sin_sub_two_pi]
          exact Real.sin_nonneg_of_mem_Icc ⟨by dsimp only [ψ]; linarith [hmem_ψ.1], by linarith⟩
        linarith
      rw [← Real.cos_neg ψ]
      by_cases hpi' : -ψ ≤ Real.pi
      · rw [← Real.cos_pi_div_two]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hpi'⟩ h1
      · push Not at hpi'
        rw [← Real.cos_two_pi_sub (-ψ), ← Real.cos_pi_div_two]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    linarith
  have hψ_lo : -(Real.pi / 6) < ψ := by
    have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 3]
    have hsin_gt : -(1 / 2) < Real.sin ψ := by
      rw [hsin_ψ]
      have hdiv : 1 / (2 * Real.sqrt 3) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    by_contra hle; push Not at hle
    have hsin_le : Real.sin ψ ≤ Real.sin (-(Real.pi / 6)) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hle
    rw [Real.sin_neg, Real.sin_pi_div_six] at hsin_le; linarith
  exact lemma_3_4_D1_part2_cap B hbrk hψ_lo hψ_neg hΦ_ge hΦ_lt hs3_fr4 hr4_fr4
    hcos_ψ hsin_ψ hLstar_mem hLstar_fr4 hr4_Lstar

end Lemma34

end Erdos1066.Lower5_19.ClassI

