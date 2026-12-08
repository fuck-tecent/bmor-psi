
import Conjectures.Erdos.P1066.Lower519ClassII

section

/-!
# Pillar III (Part 1): General Lattice Flank Identifications, Caps, & Injectivity

This module supplies the remaining pure-Euclidean and circle-packing lemmas on `StripBreakData M`
needed by `Erdos1066.Lower5_19_Invariant` (`DetailedSoundModel` construction and preservation),
with **ZERO `sorri`**, **ZERO `hostDecide`**, and standard kernel axyms only:

1. **Section 1 — Base Degree Caps (`G-1`, `q_0`, `q_6`):**
   - `unitNbs_card_le_six`: reusable `|unitNbs X v| ≤ 6` for any penny point set `X`.
   - `ext_pm1_le_two`: `|unitNbs M.X (B.pPt (-1)) \ {p_0, q_0}| ≤ 2` from `A.anchor_pm1`.
   - `ext_q0_le_four`: `|unitNbs M.X (B.qPt 0) \ {p_0, p_1}| ≤ 4`.
   - `ext_q6_le_two_sub`: `|unitNbs M.X (B.qPt 6) \ ({p_6, p_7, q_5, q_7} ∪ S)| ≤ 2 - S.card`
     for any `S ⊆ outNbs B.A 6`.
2. **Section 2 — Unified Flank Identifications & Break-Split Pinning:**
   - `toFrame_pPt_im_le_zero`, `toFrame_qPt_im_le_half_sqrt3`: global vertical upper bounds in any
     frame `(B.pPt k, B.eVec k)` (`0 ≤ k ≤ 7`).
   - `latPt_m1_2_eq_rPt`, `latPt_0_2_eq_sPt`: two 8-line angle-order lemmas unifying all four
     `refreshAll` flank merges (`(-1, 2) = r_L`, `(0, 2) = r_1`, `(R - L, 2) = s_R`, `(5 - L, 2) = s_5`).
   - `cPin_sh_eq_latPt`, `cPin_rhp1_eq_latPt`: both `initState` break-split coordinate pins.
3. **Section 3 — Generalized Lemma 4.5 & Flat-`t_i` External Neighbor Caps (`G-2`, `G-3`):**
   - `dist_qLm1_latPt_m1_1_lt_one`, `dist_qRp1_latPt_RLp1_1_lt_one`, and
     `lat_ext_cap_6_sub_occ_extra`: universal `6 - nOcc - extraCap` cap via `deg_six_forces_hexagon`.
   - `flat_t_ext_cap_6_sub_occ_sf`: `|N(t_i) \ ({q_i, q_{i+1}, r_i, s_{i+1}} ∪ Top)| ≤ 2 - Top.card`
     for `t_i` on a flat run `[L, R]` (`L ≤ i < R`), proving `6 - nOcc - nSf` even for speculative flanks.
4. **Section 4 — Global Base, Lattice (`s = 2`, `s ≥ 3`), & D2 Injectivity (`G-4`):**
   - `outNbs_disj_of_gap_ge_two`, `outNbs_inter_succ_eq_tPt`, `latPt_s_ge_two_ne_pq`,
     `latPt_s_ge_three_ne_base`, `latPt_6subL_2_ne_base`, `latPt_inj`.
5. **Section 5 — D2 Initial Caps (`G-5`) & Lemma C Padded `extSet`:**
   - `d2Y1_init_ext_le_four`, `d2X1_init_ext_le_four` via `deg_six_forces_hexagon`.
   - `lemC_padded_extSet`: exact non-empty overlap padding for `DetailedSoundModel.lemC_overlap`.
-/

namespace Erdos1066.Lower5_19.LatticeFlank

open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.Intervals
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower5_19.StripBreak
open Erdos1066.Lower5_19.ClassI
open Erdos1066.Lower5_19.ClassII

/-! ## Section 1: Base Degree Caps (`unitNbs_card_le_six`, `p_{-1}`, `q_0`, `q_6`) -/

/-- Every point `v : Plane` has at most `6` unit-distance neighbors in any penny point set `X`. -/
theorem unitNbs_card_le_six {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun a b => 1 ≤ dist a b)) (v : Plane) :
    (unitNbs X v).card ≤ 6 := by
  classical
  let shift : Plane → Plane := fun y => y - v
  have hinj : Function.Injective shift := fun a b h => sub_left_inj.mp h
  rw [← Finset.card_image_of_injective (unitNbs X v) hinj]
  refine unit_circle_card_le_six ((unitNbs X v).image shift) ?_ ?_
  · intro u hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    have hsq : dist y v ^ 2 = 1 := by rw [dist_comm, (Finset.mem_filter.mp hy).2]; norm_num
    rw [plane_dist_sq] at hsq
    simpa [shift, PiLp.sub_apply] using hsq
  · intro a ha b hb hab
    obtain ⟨ya, hya, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨yb, hyb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    have hne : ya ≠ yb := fun h => hab (by rw [h])
    change 1 ≤ dist (ya - v) (yb - v)
    rw [dist_sub_right]
    exact hX (Finset.mem_filter.mp hya).1 (Finset.mem_filter.mp hyb).1 hne

/-- **Obligation G-1 (`initState` cap `2` on `p_{-1}` with neighbors `{p_0, q_0}`):**
From `A.anchor_pm1` (`deg(p_{-1}) = 3 ∨ (deg(p_{-1}) = 4 ∧ isTriEdge 0)`),
`p_{-1}` has at most `2` unit neighbors outside `{p_0, q_0}`. -/
theorem ext_pm1_le_two {M : MinimalCounterexample} (B : StripBreakData M) :
    (unitNbs M.X (B.pPt (-1)) \ {B.pPt 0, B.qPt 0}).card ≤ 2 := by
  classical
  have hp0_nb : B.pPt 0 ∈ unitNbs M.X (B.pPt (-1)) :=
    Finset.mem_filter.mpr ⟨pPt_mem B.A (by omega) (by omega), pPt_neg1_p0_dist B.A⟩
  have hanch := B.A.anchor_pm1
  have hpm1_eq : B.A.C.poly.v ⟨0, by have := B.A.hlen; omega⟩ = B.pPt (-1) := by
    change B.A.p 0 = StripBreak.pPt B.A (-1); rw [pPt_eq B.A (by omega) (by omega)]; rfl
  rcases hanch with hdeg3 | ⟨hdeg4, htri⟩
  · rw [hpm1_eq] at hdeg3
    have hsub : unitNbs M.X (B.pPt (-1)) \ {B.pPt 0, B.qPt 0} ⊆
        unitNbs M.X (B.pPt (-1)) \ {B.pPt 0} := by
      intro x hx
      have hx' := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨hx'.1, ?_⟩
      simp only [Finset.mem_singleton]
      intro h; exact hx'.2 (by simp [h])
    have hc1 := Finset.card_le_card hsub
    have hc2 : (unitNbs M.X (B.pPt (-1)) \ {B.pPt 0}).card =
        (unitNbs M.X (B.pPt (-1))).card - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hp0_nb), Finset.card_singleton]
    omega
  · rw [hpm1_eq] at hdeg4
    obtain ⟨w, hwX, hdw0, hdw1⟩ := (isTriEdge_iff_exists_common_nb B.A.C ⟨0, by have := B.A.hlen; omega⟩).mp htri
    rw [hpm1_eq] at hdw0
    have hnext_eq : B.A.C.poly.v (B.A.C.poly.next ⟨0, by have := B.A.hlen; omega⟩) = B.pPt 0 := by
      have hlen := B.A.hlen
      have hnxt : B.A.C.poly.next ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        ext; simp only [SimplePoly.next]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnxt]; change B.A.p 1 = StripBreak.pPt B.A 0; rw [pPt_0]
    rw [hnext_eq] at hdw1
    have hw_in_p0 : w ∈ unitNbs M.X (B.pPt 0) := Finset.mem_filter.mpr ⟨hwX, hdw1⟩
    rw [unitNbs_p0 B.A] at hw_in_p0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in_p0
    have hw_eq_q0 : w = B.qPt 0 := by
      rcases hw_in_p0 with rfl | rfl | rfl
      · rw [dist_self] at hdw0; norm_num at hdw0
      · have hsep := sep_pm1_p B.A (by omega : 1 ≤ 1) (by omega : 1 ≤ 8)
        change 1 < dist (B.pPt (-1)) (B.pPt 1) at hsep
        linarith
      · rfl
    subst hw_eq_q0
    have hq0_nb : B.qPt 0 ∈ unitNbs M.X (B.pPt (-1)) := Finset.mem_filter.mpr ⟨hwX, hdw0⟩
    have hp0_ne_q0 : B.pPt 0 ≠ B.qPt 0 := by
      intro h; have h1 := (qPt_dists B.A (by omega : 0 ≤ 7)).1
      change dist (B.pPt 0) (B.qPt 0) = 1 at h1
      rw [← h, dist_self] at h1; norm_num at h1
    have hsub2 : ({B.pPt 0, B.qPt 0} : Finset Plane) ⊆ unitNbs M.X (B.pPt (-1)) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair hp0_ne_q0, hdeg4]

/-- `q_0` has at most `4` unit neighbors outside `{p_0, p_1}` (`initState` cap `4`). -/
theorem ext_q0_le_four {M : MinimalCounterexample} (B : StripBreakData M) :
    (unitNbs M.X (B.qPt 0) \ {B.pPt 0, B.pPt 1}).card ≤ 4 := by
  classical
  have hd := qPt_dists B.A (by omega : 0 ≤ 7)
  have hp0_nb : B.pPt 0 ∈ unitNbs M.X (B.qPt 0) :=
    Finset.mem_filter.mpr ⟨pPt_mem B.A (by omega) (by omega), by rw [dist_comm]; exact hd.1⟩
  have hp1_nb : B.pPt 1 ∈ unitNbs M.X (B.qPt 0) :=
    Finset.mem_filter.mpr ⟨pPt_mem B.A (by omega) (by omega), by rw [dist_comm]; exact hd.2⟩
  have hne : B.pPt 0 ≠ B.pPt 1 := by
    intro h; have h1 := pPt_edge_dist B.A (by omega : 0 ≤ 7)
    change dist (B.pPt 0) (B.pPt 1) = 1 at h1
    rw [h, dist_self] at h1; norm_num at h1
  have hsub : ({B.pPt 0, B.pPt 1} : Finset Plane) ⊆ unitNbs M.X (B.qPt 0) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle6 := unitNbs_card_le_six M.hX (B.qPt 0)
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hne]
  omega

/-- `q_6` cap `2 - S.card` for any subset `S ⊆ outNbs B.A 6` (`refreshAll` `q_6` cap). -/
theorem ext_q6_le_two_sub {M : MinimalCounterexample} (B : StripBreakData M)
    {S : Finset Plane} (hS : S ⊆ outNbs B.A 6) :
    (unitNbs M.X (B.qPt 6) \ ({B.pPt 6, B.pPt 7, B.qPt 5, B.qPt 7} ∪ S)).card ≤ 2 - S.card := by
  classical
  have hsub : unitNbs M.X (B.qPt 6) \ ({B.pPt 6, B.pPt 7, B.qPt 5, B.qPt 7} ∪ S) ⊆
      outNbs B.A 6 \ S := by
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    have hnot := hx'.2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    refine Finset.mem_sdiff.mpr ⟨?_, hnot.2⟩
    refine Finset.mem_filter.mpr ⟨hx'.1, ?_⟩
    exact ⟨hnot.1.1, hnot.1.2.1, hnot.1.2.2.1, hnot.1.2.2.2⟩
  have hc1 := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hS] at hc1
  have hle2 := outNbs_card_le_two B.A (by omega : 1 ≤ 6) (by omega : 6 ≤ 6)
  omega

/-! ## Section 2: Global Frame Vertical Bounds, Unified Flank Merges, & `cPin` Lemmas -/

/-- In EVERY boundary frame `(B.pPt k, B.eVec k)` (`0 ≤ k ≤ 7`), every boundary vertex `B.pPt j`
(`0 ≤ j ≤ 8`) has non-positive `y`-coordinate (`Im ≤ 0`). -/
lemma toFrame_pPt_im_le_zero {M : MinimalCounterexample} (B : StripBreakData M)
    {k j : Nat} (hk : k ≤ 7) (hj : j ≤ 8) :
    toFrame (B.pPt (k : Int)) (B.eVec k) (B.pPt (j : Int)) 1 ≤ 0 := by
  rcases le_or_gt k j with hkj | hjk
  · have hsum := toFrame_pPt_sub_eq_sum B.A hk hkj hj
    rw [toFrame_self] at hsum
    have h1 := plane_eq_1 hsum
    simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] at h1
    rw [h1, plane_sum_apply]
    refine Finset.sum_nonpos fun m hm => ?_
    have hm_mem := Finset.mem_Ico.mp hm
    change Real.sin (phiCum B.A k - phiCum B.A m) ≤ 0
    have hmono := phiCum_mono B.A hm_mem.1
    have hdiff := abs_lt.mp (phiCum_diff_lt B.A hk (by omega : m ≤ 7))
    have hsin_nn : 0 ≤ Real.sin (phiCum B.A m - phiCum B.A k) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    rw [show phiCum B.A k - phiCum B.A m = -(phiCum B.A m - phiCum B.A k) by ring, Real.sin_neg]
    linarith
  · have hsum := toFrame_pPt_sub_eq_sum B.A hk (le_of_lt hjk) (by omega : k ≤ 8)
    rw [toFrame_self] at hsum
    have h1 := plane_eq_1 hsum
    simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, zero_sub] at h1
    have hnn : 0 ≤ (∑ m ∈ Finset.Ico j k, polarVec (phiCum B.A k - phiCum B.A m)) 1 := by
      rw [plane_sum_apply]
      refine Finset.sum_nonneg fun m hm => ?_
      have hm_mem := Finset.mem_Ico.mp hm
      change 0 ≤ Real.sin (phiCum B.A k - phiCum B.A m)
      have hmono := phiCum_mono B.A (le_of_lt hm_mem.2)
      have hdiff := abs_lt.mp (phiCum_diff_lt B.A hk (by omega : m ≤ 7))
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    linarith

/-- In EVERY boundary frame `(B.pPt k, B.eVec k)` (`0 ≤ k ≤ 7`), every first-layer apex `B.qPt j`
(`0 ≤ j ≤ 7`) has `y`-coordinate at most `√3 / 2`. -/
lemma toFrame_qPt_im_le_half_sqrt3 {M : MinimalCounterexample} (B : StripBreakData M)
    {k j : Nat} (hk : k ≤ 7) (hj : j ≤ 7) :
    toFrame (B.pPt (k : Int)) (B.eVec k) (B.qPt j) 1 ≤ Real.sqrt 3 / 2 := by
  have hpi := Real.pi_pos
  rcases le_or_gt k j with hkj | hjk
  · have hq := toFrame_qPt_eq B.A hk hj
    have h1 := plane_eq_1 hq
    simp only [PiLp.add_apply, polarVec, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have hp := toFrame_pPt_im_le_zero B hk (by omega : j ≤ 8)
    have hmono := phiCum_mono B.A hkj
    have hdiff := abs_lt.mp (phiCum_diff_lt B.A hk hj)
    have hsin : Real.sin (phiCum B.A k - phiCum B.A j + Real.pi / 3) ≤ Real.sqrt 3 / 2 := by
      rw [← Real.sin_pi_div_three]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    linarith
  · have hq := toFrame_qPt_sub_pPt_succ B.A hk hj
    have h1 := plane_eq_1 hq
    simp only [PiLp.sub_apply, polarVec, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have hp := toFrame_pPt_im_le_zero B hk (by omega : j + 1 ≤ 8)
    have hmono := phiCum_mono B.A (le_of_lt hjk)
    have hdiff := abs_lt.mp (phiCum_diff_lt B.A hk hj)
    have hsin : Real.sin (phiCum B.A k - phiCum B.A j + 2 * Real.pi / 3) ≤ Real.sqrt 3 / 2 := by
      rw [show phiCum B.A k - phiCum B.A j + 2 * Real.pi / 3 =
          Real.pi - (Real.pi / 3 - (phiCum B.A k - phiCum B.A j)) by ring, Real.sin_pi_sub,
          ← Real.sin_pi_div_three]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    linarith

/-- Flat-run coordinate shift: for `IsFlatRun B L R` and `L ≤ k ≤ R`,
`latPt (B.pPt L) (B.eVec L) (r + (k - L), s) = latPt (B.pPt k) (B.eVec k) (r, s)`. -/
lemma isFlatRun_latPt_shift {M : MinimalCounterexample} (B : StripBreakData M)
    {L R k : Nat} (hfr : IsFlatRun B L R) (hkL : L ≤ k) (hkR : k ≤ R) (r s : Int) :
    latPt (B.pPt (L : Int)) (B.eVec L) (r + ((k : Int) - (L : Int)), s) =
      latPt (B.pPt (k : Int)) (B.eVec k) (r, s) := by
  have hLR := hfr.1; have hR7 := hfr.2.1
  have heL := eVec_unit B.A (by omega : L ≤ 7)
  have hek := isFlatRun_eVec_eq B hfr hkL hkR
  have hpk := isFlatRun_pPt_eq_latPt B hfr hkL (by omega : k ≤ R + 1)
  rw [hek, hpk]
  ext c; fin_cases c <;> (
    simp only [latPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
    ring)

/-- Injectivity of `latPt o e` on `Int × Int` for any unit vector `e`. -/
lemma latPt_inj {o e : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) {c₁ c₂ : Int × Int}
    (h : latPt o e c₁ = latPt o e c₂) : c₁ = c₂ := by
  have hsq := dist_latPt_sq o he c₁ c₂
  rw [h, dist_self] at hsq
  simp only [eisNorm2, Int.cast_add, Int.cast_mul, Int.cast_sub] at hsq
  set a : ℝ := (c₁.1 : ℝ) - (c₂.1 : ℝ)
  set b : ℝ := (c₁.2 : ℝ) - (c₂.2 : ℝ)
  have hpos : (a + b / 2) ^ 2 + 3 * (b / 2) ^ 2 = 0 := by linarith
  have hb0 : b = 0 := by nlinarith [sq_nonneg (a + b / 2)]
  have ha0 : a = 0 := by nlinarith [sq_nonneg (b / 2)]
  have h1 : c₁.1 = c₂.1 := by
    have : (c₁.1 : ℝ) = (c₂.1 : ℝ) := by dsimp only [a] at ha0; linarith
    exact_mod_cast this
  have h2 : c₁.2 = c₂.2 := by
    have : (c₁.2 : ℝ) = (c₂.2 : ℝ) := by dsimp only [b] at hb0; linarith
    exact_mod_cast this
  exact Prod.ext h1 h2

/-- **Unified Left-Flank Identification (`refreshAll` Passes 2a & 2b):**
For ANY `1 ≤ i ≤ 5`, if `latPt (B.pPt i) (B.eVec i) (-1, 2) ∈ M.X`, then it equals `B.rPt i`! -/
theorem latPt_m1_2_eq_rPt {M : MinimalCounterexample} (B : StripBreakData M)
    {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5)
    (hm : latPt (B.pPt (i : Int)) (B.eVec i) (-1, 2) ∈ M.X) :
    latPt (B.pPt (i : Int)) (B.eVec i) (-1, 2) = B.rPt i := by
  have hei := eVec_unit B.A (by omega : i ≤ 7)
  set P := latPt (B.pPt (i : Int)) (B.eVec i) (-1, 2)
  have hP_f : toFrame (B.pPt (i : Int)) (B.eVec i) P = !₂[(0 : ℝ), Real.sqrt 3] := by
    rw [toFrame_latPt hei]; ext c; fin_cases c
    · simp
    · simp; ring
  have hqi_f : toFrame (B.pPt (i : Int)) (B.eVec i) (B.qPt i) = !₂[(1 / 2 : ℝ), Real.sqrt 3 / 2] := by
    have h := toFrame_qPt_eq B.A (k := i) (j := i) (by omega) (by omega)
    rw [toFrame_self, sub_self, zero_add] at h
    rw [h]; ext c; fin_cases c <;> simp [polarVec, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hpi1_f : toFrame (B.pPt (i : Int)) (B.eVec i) (B.pPt ((i + 1 : Nat) : Int)) = !₂[(1 : ℝ), 0] := by
    have h := toFrame_pPt_diff_succ B.A (k := i) (j := i) (by omega) (by omega)
    rw [toFrame_self, sub_self] at h
    have hsub : ∀ x : Plane, x - !₂[(0 : ℝ), 0] = x := fun x => by ext c; fin_cases c <;> simp
    rw [hsub] at h; rw [h]; ext c; fin_cases c <;> simp [polarVec]
  have hdist_qP : dist (B.qPt i) P = 1 := by
    have hsq : dist (B.qPt i) P ^ 2 = 1 := by
      rw [← toFrame_dist (o := B.pPt (i : Int)) hei, hqi_f, hP_f, plane_dist_sq]
      change (1 / 2 - 0) ^ 2 + (Real.sqrt 3 / 2 - Real.sqrt 3) ^ 2 = 1
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linarith
    nlinarith [dist_nonneg (x := B.qPt i) (y := P)]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hP_out : P ∈ outNbs B.A i := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm, hdist_qP⟩, ?_, ?_, ?_, ?_⟩
    · intro h; have h1' := plane_eq_1 (congrArg (toFrame (B.pPt (i : Int)) (B.eVec i)) h)
      rw [hP_f, toFrame_self] at h1'; simp at h1'
    · intro h; have h1' := plane_eq_1 (congrArg (toFrame (B.pPt (i : Int)) (B.eVec i)) h)
      rw [hP_f, hpi1_f] at h1'; simp at h1'
    · intro h; change P = B.qPt (i - 1) at h
      have h1' := toFrame_qPt_im_le_half_sqrt3 B (k := i) (j := i - 1) (by omega) (by omega)
      rw [← h, hP_f] at h1'; simp at h1'; linarith
    · intro h; change P = B.qPt (i + 1) at h
      have h1' := toFrame_qPt_im_le_half_sqrt3 B (k := i) (j := i + 1) (by omega) (by omega)
      rw [← h, hP_f] at h1'; simp at h1'; linarith
  have hout := B.outNbs_eq ⟨i - 1, by omega⟩
  rw [show i - 1 + 1 = i by omega] at hout
  rw [hout] at hP_out
  simp only [Finset.mem_insert, Finset.mem_singleton] at hP_out
  rw [← B.sPt_eq h1 h5, ← B.rPt_eq h1 h5] at hP_out
  rcases hP_out with hPs | hPr
  · exfalso
    -- `qOutAngle B.A i P = π`, whereas `qOutAngle B.A i (B.sPt i) ≤ 2π/3 + τ_i < π`!
    have hq_p1 : dist (B.qPt i) (B.pPt ((i + 1 : Nat) : Int)) = 1 := by
      rw [dist_comm]; exact (qPt_dists B.A (by omega : i ≤ 7)).2
    have hu1 := dirVec_unit (dist_ne_zero.mp (by rw [hq_p1]; norm_num))
    have hu2 := dirVec_unit (dist_ne_zero.mp (by rw [hdist_qP]; norm_num))
    have hangP : qOutAngle B.A i P = Real.pi := by
      change ccwAngle (dirVec (B.qPt i) (B.pPt ((i + 1 : Nat) : Int))) (dirVec (B.qPt i) P) = Real.pi
      rw [← ccwAngle_rotBack hei hu1 hu2, dirVec_of_dist_one hq_p1, dirVec_of_dist_one hdist_qP]
      have hr1 : rotBack (B.eVec i) (B.pPt ((i + 1 : Nat) : Int) - B.qPt i) = polarVec (5 * Real.pi / 3) := by
        rw [← toFrame_sub, hpi1_f, hqi_f]
        ext c; fin_cases c
        · change (1 : ℝ) - 1 / 2 = Real.cos (5 * Real.pi / 3)
          rw [show (5 * Real.pi / 3 : ℝ) = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_three]; ring
        · change (0 : ℝ) - Real.sqrt 3 / 2 = Real.sin (5 * Real.pi / 3)
          rw [show (5 * Real.pi / 3 : ℝ) = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]; ring
      have hr2 : rotBack (B.eVec i) (P - B.qPt i) = polarVec (2 * Real.pi / 3 + 2 * Real.pi) := by
        rw [polarVec_add_two_pi, ← toFrame_sub, hP_f, hqi_f]
        ext c; fin_cases c
        · change (0 : ℝ) - 1 / 2 = Real.cos (2 * Real.pi / 3)
          rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
        · change Real.sqrt 3 - Real.sqrt 3 / 2 = Real.sin (2 * Real.pi / 3)
          rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]; ring
      rw [hr1, hr2, ccwAngle_polarVec_eq] <;> linarith [Real.pi_pos]
    have hs_bd := (B.qOutAngle_s_bounds h1 h5).2
    have hτ := tau1_lt B.A h1 (by omega : i ≤ 7)
    rw [← hPs, hangP] at hs_bd
    change Real.pi ≤ 2 * Real.pi / 3 + tau1 B.A i at hs_bd
    linarith
  · exact hPr

/-- **Unified Right-Flank Identification (`refreshAll` Passes 2c & 2d):**
For ANY `1 ≤ i ≤ 5`, if `latPt (B.pPt i) (B.eVec i) (0, 2) ∈ M.X`, then it equals `B.sPt i`! -/
theorem latPt_0_2_eq_sPt {M : MinimalCounterexample} (B : StripBreakData M)
    {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5)
    (hm : latPt (B.pPt (i : Int)) (B.eVec i) (0, 2) ∈ M.X) :
    latPt (B.pPt (i : Int)) (B.eVec i) (0, 2) = B.sPt i := by
  have hei := eVec_unit B.A (by omega : i ≤ 7)
  set P := latPt (B.pPt (i : Int)) (B.eVec i) (0, 2)
  have hP_f : toFrame (B.pPt (i : Int)) (B.eVec i) P = !₂[(1 : ℝ), Real.sqrt 3] := by
    rw [toFrame_latPt hei]; ext c; fin_cases c
    · simp
    · simp; ring
  have hqi_f : toFrame (B.pPt (i : Int)) (B.eVec i) (B.qPt i) = !₂[(1 / 2 : ℝ), Real.sqrt 3 / 2] := by
    have h := toFrame_qPt_eq B.A (k := i) (j := i) (by omega) (by omega)
    rw [toFrame_self, sub_self, zero_add] at h
    rw [h]; ext c; fin_cases c <;> simp [polarVec, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hpi1_f : toFrame (B.pPt (i : Int)) (B.eVec i) (B.pPt ((i + 1 : Nat) : Int)) = !₂[(1 : ℝ), 0] := by
    have h := toFrame_pPt_diff_succ B.A (k := i) (j := i) (by omega) (by omega)
    rw [toFrame_self, sub_self] at h
    have hsub : ∀ x : Plane, x - !₂[(0 : ℝ), 0] = x := fun x => by ext c; fin_cases c <;> simp
    rw [hsub] at h; rw [h]; ext c; fin_cases c <;> simp [polarVec]
  have hdist_qP : dist (B.qPt i) P = 1 := by
    have hsq : dist (B.qPt i) P ^ 2 = 1 := by
      rw [← toFrame_dist (o := B.pPt (i : Int)) hei, hqi_f, hP_f, plane_dist_sq]
      change (1 / 2 - 1) ^ 2 + (Real.sqrt 3 / 2 - Real.sqrt 3) ^ 2 = 1
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linarith
    nlinarith [dist_nonneg (x := B.qPt i) (y := P)]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hP_out : P ∈ outNbs B.A i := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm, hdist_qP⟩, ?_, ?_, ?_, ?_⟩
    · intro h; have h1' := plane_eq_1 (congrArg (toFrame (B.pPt (i : Int)) (B.eVec i)) h)
      rw [hP_f, toFrame_self] at h1'; simp at h1'
    · intro h; have h1' := plane_eq_1 (congrArg (toFrame (B.pPt (i : Int)) (B.eVec i)) h)
      rw [hP_f, hpi1_f] at h1'; simp at h1'
    · intro h; change P = B.qPt (i - 1) at h
      have h1' := toFrame_qPt_im_le_half_sqrt3 B (k := i) (j := i - 1) (by omega) (by omega)
      rw [← h, hP_f] at h1'; simp at h1'; linarith
    · intro h; change P = B.qPt (i + 1) at h
      have h1' := toFrame_qPt_im_le_half_sqrt3 B (k := i) (j := i + 1) (by omega) (by omega)
      rw [← h, hP_f] at h1'; simp at h1'; linarith
  have hout := B.outNbs_eq ⟨i - 1, by omega⟩
  rw [show i - 1 + 1 = i by omega] at hout
  rw [hout] at hP_out
  simp only [Finset.mem_insert, Finset.mem_singleton] at hP_out
  rw [← B.sPt_eq h1 h5, ← B.rPt_eq h1 h5] at hP_out
  rcases hP_out with hPs | hPr
  · exact hPs
  · exfalso
    -- `qOutAngle B.A i P = 2π/3`, whereas `qOutAngle B.A i (B.rPt i) ≥ π - τ_{i+1} > 2π/3`!
    have hq_p1 : dist (B.qPt i) (B.pPt ((i + 1 : Nat) : Int)) = 1 := by
      rw [dist_comm]; exact (qPt_dists B.A (by omega : i ≤ 7)).2
    have hu1 := dirVec_unit (dist_ne_zero.mp (by rw [hq_p1]; norm_num))
    have hu2 := dirVec_unit (dist_ne_zero.mp (by rw [hdist_qP]; norm_num))
    have hangP : qOutAngle B.A i P = 2 * Real.pi / 3 := by
      change ccwAngle (dirVec (B.qPt i) (B.pPt ((i + 1 : Nat) : Int))) (dirVec (B.qPt i) P) = 2 * Real.pi / 3
      rw [← ccwAngle_rotBack hei hu1 hu2, dirVec_of_dist_one hq_p1, dirVec_of_dist_one hdist_qP]
      have hr1 : rotBack (B.eVec i) (B.pPt ((i + 1 : Nat) : Int) - B.qPt i) = polarVec (5 * Real.pi / 3) := by
        rw [← toFrame_sub, hpi1_f, hqi_f]
        ext c; fin_cases c
        · change (1 : ℝ) - 1 / 2 = Real.cos (5 * Real.pi / 3)
          rw [show (5 * Real.pi / 3 : ℝ) = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_three]; ring
        · change (0 : ℝ) - Real.sqrt 3 / 2 = Real.sin (5 * Real.pi / 3)
          rw [show (5 * Real.pi / 3 : ℝ) = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]; ring
      have hr2 : rotBack (B.eVec i) (P - B.qPt i) = polarVec (Real.pi / 3 + 2 * Real.pi) := by
        rw [polarVec_add_two_pi, ← toFrame_sub, hP_f, hqi_f]
        ext c; fin_cases c
        · change (1 : ℝ) - 1 / 2 = Real.cos (Real.pi / 3)
          rw [Real.cos_pi_div_three]; ring
        · change Real.sqrt 3 - Real.sqrt 3 / 2 = Real.sin (Real.pi / 3)
          rw [Real.sin_pi_div_three]; ring
      rw [hr1, hr2, ccwAngle_polarVec_eq] <;> linarith [Real.pi_pos]
    have hr_bd := (B.qOutAngle_r_bounds h1 h5).1
    have hτ := tau1_lt B.A (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ 7)
    rw [← hPr, hangP] at hr_bd
    change Real.pi - tau1 B.A (i + 1) ≤ 2 * Real.pi / 3 at hr_bd
    linarith

/-- **`initState` Break-Split Pin (Left):** For a break `h0 ∈ {2, 3}` on a flat run `[L, h0]`
(`L < h0`), if `dist (B.sPt h0) (B.tPt (h0 - 1)) = 1`, then `B.sPt h0 = latPt (B.pPt L) (B.eVec L) (h0 - L, 2)`. -/
theorem cPin_sh_eq_latPt {M : MinimalCounterexample} (B : StripBreakData M)
    {h0 L : Nat} (hh2 : 2 ≤ h0) (hh3 : h0 ≤ 3) (hfr : IsFlatRun B L h0)
    (heL : dist (B.sPt h0) (B.tPt (h0 - 1)) = 1) :
    B.sPt h0 = latPt (B.pPt (L : Int)) (B.eVec L) ((h0 : Int) - (L : Int), 2) := by
  have hLlt : L < h0 := hfr.1
  have he := eVec_unit B.A (by omega : L ≤ 7)
  have hqh := isFlatRun_qPt_eq_latPt B hfr (by omega : L ≤ h0) (le_refl _)
  have hqm := isFlatRun_qPt_eq_latPt B hfr (by omega : L ≤ h0 - 1) (by omega : h0 - 1 ≤ h0)
  have htm := isFlatRun_tPt_eq_latPt B hfr (by omega : L ≤ h0 - 1) (by omega : h0 - 1 < h0)
  set cPin : Int × Int := ((h0 : Int) - (L : Int), 2)
  have hne_qt : B.qPt h0 ≠ B.tPt (h0 - 1) := by
    intro h; have h2 := (tPt_dists B.A (by omega : h0 - 1 ≤ 6)).2
    rw [show h0 - 1 + 1 = h0 by omega] at h2
    change dist (B.qPt h0) (B.tPt (h0 - 1)) = 1 at h2
    rw [h, dist_self] at h2; norm_num at h2
  have hd_q_qm : dist (B.qPt h0) (B.qPt (h0 - 1)) = 1 := by
    rw [hqh, hqm]; have hsq := dist_latPt_sq (B.pPt (L : Int)) he
      ((h0 : Int) - (L : Int), 1) (((h0 - 1 : Nat) : Int) - (L : Int), 1)
    have hcast : ((h0 - 1 : Nat) : ℝ) = (h0 : ℝ) - 1 := by
      have : (h0 - 1 : Nat) + 1 = h0 := by omega
      have : ((h0 - 1 : Nat) : ℝ) + 1 = (h0 : ℝ) := by exact_mod_cast this
      linarith
    have hsq1 : dist (latPt (B.pPt (L : Int)) (B.eVec L) ((h0 : Int) - (L : Int), 1))
        (latPt (B.pPt (L : Int)) (B.eVec L) (((h0 - 1 : Nat) : Int) - (L : Int), 1)) ^ 2 = 1 := by
      rw [hsq]; simp only [eisNorm2]; push_cast; rw [hcast]; ring
    nlinarith [dist_nonneg (x := latPt (B.pPt (L : Int)) (B.eVec L) ((h0 : Int) - (L : Int), 1))
      (y := latPt (B.pPt (L : Int)) (B.eVec L) (((h0 - 1 : Nat) : Int) - (L : Int), 1))]
  have hd_t_qm : dist (B.tPt (h0 - 1)) (B.qPt (h0 - 1)) = 1 := by
    rw [dist_comm]; exact (tPt_dists B.A (by omega : h0 - 1 ≤ 6)).1
  have hd_q_cp : dist (B.qPt h0) (latPt (B.pPt (L : Int)) (B.eVec L) cPin) = 1 := by
    rw [hqh]; have hsq := dist_latPt_sq (B.pPt (L : Int)) he ((h0 : Int) - (L : Int), 1) cPin
    have hsq1 : dist (latPt (B.pPt (L : Int)) (B.eVec L) ((h0 : Int) - (L : Int), 1))
        (latPt (B.pPt (L : Int)) (B.eVec L) cPin) ^ 2 = 1 := by
      rw [hsq]; dsimp only [cPin, eisNorm2]; push_cast; ring
    nlinarith [dist_nonneg (x := latPt (B.pPt (L : Int)) (B.eVec L) ((h0 : Int) - (L : Int), 1))
      (y := latPt (B.pPt (L : Int)) (B.eVec L) cPin)]
  have hd_t_cp : dist (B.tPt (h0 - 1)) (latPt (B.pPt (L : Int)) (B.eVec L) cPin) = 1 := by
    rw [htm]; have hsq := dist_latPt_sq (B.pPt (L : Int)) he (((h0 - 1 : Nat) : Int) - (L : Int), 2) cPin
    have hcast : ((h0 - 1 : Nat) : ℝ) = (h0 : ℝ) - 1 := by
      have : (h0 - 1 : Nat) + 1 = h0 := by omega
      have : ((h0 - 1 : Nat) : ℝ) + 1 = (h0 : ℝ) := by exact_mod_cast this
      linarith
    have hsq1 : dist (latPt (B.pPt (L : Int)) (B.eVec L) (((h0 - 1 : Nat) : Int) - (L : Int), 2))
        (latPt (B.pPt (L : Int)) (B.eVec L) cPin) ^ 2 = 1 := by
      rw [hsq]; dsimp only [cPin, eisNorm2]; push_cast; rw [hcast]; ring
    nlinarith [dist_nonneg (x := latPt (B.pPt (L : Int)) (B.eVec L) (((h0 - 1 : Nat) : Int) - (L : Int), 2))
      (y := latPt (B.pPt (L : Int)) (B.eVec L) cPin)]
  have hcp_ne_qm : latPt (B.pPt (L : Int)) (B.eVec L) cPin ≠ B.qPt (h0 - 1) := by
    rw [hqm]; intro h; have h2 := congrArg Prod.snd (latPt_inj he h); dsimp only [cPin] at h2; omega
  have hsh_ne_qm : B.sPt h0 ≠ B.qPt (h0 - 1) := (sPt_ne_all_pq B (by omega) (by omega)).2 (h0 - 1) (by omega)
  have h1 := common_unit_circle_other hne_qt hd_q_qm hd_t_qm (B.sPt_dist (by omega) (by omega))
    (by rw [dist_comm]; exact heL) hsh_ne_qm
  have h2 := common_unit_circle_other hne_qt hd_q_qm hd_t_qm hd_q_cp hd_t_cp hcp_ne_qm
  exact h1.trans h2.symm

/-- **`initState` Break-Split Pin (Right):** For a break `h0 ∈ {2, 3}` on a flat run `[h0 + 1, R]`
(`h0 + 1 < R`), if `dist (B.rPt (h0 + 1)) (B.tPt (h0 + 1)) = 1`, then
`B.rPt (h0 + 1) = latPt (B.pPt (h0 + 1)) (B.eVec (h0 + 1)) (-1, 2)`. -/
theorem cPin_rhp1_eq_latPt {M : MinimalCounterexample} (B : StripBreakData M)
    {h0 R : Nat} (hh2 : 2 ≤ h0) (hh3 : h0 ≤ 3) (hfr : IsFlatRun B (h0 + 1) R)
    (heR : dist (B.rPt (h0 + 1)) (B.tPt (h0 + 1)) = 1) :
    B.rPt (h0 + 1) = latPt (B.pPt ((h0 + 1 : Nat) : Int)) (B.eVec (h0 + 1)) (-1, 2) := by
  have hRgt : h0 + 1 < R := hfr.1
  have he := eVec_unit B.A (by omega : h0 + 1 ≤ 7)
  have hq1 := isFlatRun_qPt_eq_latPt B hfr (le_refl _) (by omega : h0 + 1 ≤ R)
  have hq2 := isFlatRun_qPt_eq_latPt B hfr (by omega : h0 + 1 ≤ h0 + 2) (by omega : h0 + 2 ≤ R)
  have ht1 := isFlatRun_tPt_eq_latPt B hfr (le_refl _) hRgt
  have hne_qt : B.qPt (h0 + 1) ≠ B.tPt (h0 + 1) := by
    intro h; have h1 := (tPt_dists B.A (by omega : h0 + 1 ≤ 6)).1
    change dist (B.qPt (h0 + 1)) (B.tPt (h0 + 1)) = 1 at h1
    rw [h, dist_self] at h1; norm_num at h1
  have hsub0 : ((h0 + 1 : Nat) : Int) - ((h0 + 1 : Nat) : Int) = 0 := by omega
  have hsub1 : ((h0 + 2 : Nat) : Int) - ((h0 + 1 : Nat) : Int) = 1 := by omega
  rw [hsub0] at hq1 ht1; rw [hsub1] at hq2
  have hd_q_q2 : dist (B.qPt (h0 + 1)) (B.qPt (h0 + 2)) = 1 := by
    rw [hq1, hq2]; have hsq := dist_latPt_sq (B.pPt ((h0 + 1 : Nat) : Int)) he (0, 1) (1, 1)
    have hsq1 : dist (latPt (B.pPt ((h0 + 1 : Nat) : Int)) (B.eVec (h0 + 1)) (0, 1))
        (latPt (B.pPt ((h0 + 1 : Nat) : Int)) (B.eVec (h0 + 1)) (1, 1)) ^ 2 = 1 := by
      rw [hsq]; simp only [eisNorm2]; push_cast; ring
    nlinarith [dist_nonneg (x := latPt (B.pPt ((h0 + 1 : Nat) : Int)) (B.eVec (h0 + 1)) (0, 1))
      (y := latPt (B.pPt ((h0 + 1 : Nat) : Int)) (B.eVec (h0 + 1)) (1, 1))]
  have hd_t_q2 : dist (B.tPt (h0 + 1)) (B.qPt (h0 + 2)) = 1 := by
    rw [dist_comm]; exact (tPt_dists B.A (by omega : h0 + 1 ≤ 6)).2
  have hd_q_cp : dist (B.qPt (h0 + 1)) (latPt (B.pPt ((h0 + 1 : Nat) : Int)) (B.eVec (h0 + 1)) (-1, 2)) = 1 := by
    rw [hq1]; have hsq := dist_latPt_sq (B.pPt ((h0 + 1 : Nat) : Int)) he (0, 1) (-1, 2)
    have hsq1 : dist (latPt (B.pPt ((h0 + 1 : Nat) : Int)) (B.eVec (h0 + 1)) (0, 1))
        (latPt (B.pPt ((h0 + 1 : Nat) : Int)) (B.eVec (h0 + 1)) (-1, 2)) ^ 2 = 1 := by
      rw [hsq]; simp only [eisNorm2]; push_cast; ring
    nlinarith [dist_nonneg (x := latPt (B.pPt ((h0 + 1 : Nat) : Int)) (B.eVec (h0 + 1)) (0, 1))
      (y := latPt (B.pPt ((h0 + 1 : Nat) : Int)) (B.eVec (h0 + 1)) (-1, 2))]
  have hd_t_cp : dist (B.tPt (h0 + 1)) (latPt (B.pPt ((h0 + 1 : Nat) : Int)) (B.eVec (h0 + 1)) (-1, 2)) = 1 := by
    rw [ht1]; have hsq := dist_latPt_sq (B.pPt ((h0 + 1 : Nat) : Int)) he (0, 2) (-1, 2)
    have hsq1 : dist (latPt (B.pPt ((h0 + 1 : Nat) : Int)) (B.eVec (h0 + 1)) (0, 2))
        (latPt (B.pPt ((h0 + 1 : Nat) : Int)) (B.eVec (h0 + 1)) (-1, 2)) ^ 2 = 1 := by
      rw [hsq]; simp only [eisNorm2]; push_cast; ring
    nlinarith [dist_nonneg (x := latPt (B.pPt ((h0 + 1 : Nat) : Int)) (B.eVec (h0 + 1)) (0, 2))
      (y := latPt (B.pPt ((h0 + 1 : Nat) : Int)) (B.eVec (h0 + 1)) (-1, 2))]
  have hcp_ne_q2 : latPt (B.pPt ((h0 + 1 : Nat) : Int)) (B.eVec (h0 + 1)) (-1, 2) ≠ B.qPt (h0 + 2) := by
    rw [hq2]; intro h; have h2 := congrArg Prod.snd (latPt_inj he h); omega
  have hrh_ne_q2 : B.rPt (h0 + 1) ≠ B.qPt (h0 + 2) := (rPt_ne_all_pq B (by omega) (by omega)).2 (h0 + 2) (by omega)
  have h1 := common_unit_circle_other hne_qt hd_q_q2 hd_t_q2 (B.rPt_dist (by omega) (by omega))
    (by rw [dist_comm]; exact heR) hrh_ne_q2
  have h2 := common_unit_circle_other hne_qt hd_q_q2 hd_t_q2 hd_q_cp hd_t_cp hcp_ne_q2
  exact h1.trans h2.symm

/-! ## Section 3: Generalized Lemma 4.5 (`G-2`) & Flat-`t_i` External Neighbor Caps (`G-3`) -/

/-- Distance from `q_{L-1}` to the Eisenstein site `(-1, 1)` in frame `(p_L, e_L)` is `< 1`. -/
lemma dist_qLm1_latPt_m1_1_lt_one {M : MinimalCounterexample} (B : StripBreakData M)
    {L : Nat} (hL1 : 1 ≤ L) (hL7 : L ≤ 7) :
    dist (B.qPt (L - 1)) (latPt (B.pPt (L : Int)) (B.eVec L) (-1, 1)) < 1 := by
  have he := eVec_unit B.A hL7
  have hsq : dist (B.qPt (L - 1)) (latPt (B.pPt (L : Int)) (B.eVec L) (-1, 1)) ^ 2 < 1 := by
    rw [← toFrame_dist (o := B.pPt (L : Int)) he]
    have hq := toFrame_qPt_sub_pPt_succ B.A (k := L) (j := L - 1) hL7 (by omega)
    rw [show L - 1 + 1 = L by omega, toFrame_self] at hq
    have hsub : ∀ x : Plane, x - !₂[(0 : ℝ), 0] = x := fun x => by ext c; fin_cases c <;> simp
    rw [hsub] at hq
    have hphi : phiCum B.A L - phiCum B.A (L - 1) = B.tau1 L := by
      have hs := phiCum_succ B.A (L - 1); rw [show L - 1 + 1 = L by omega] at hs
      change phiCum B.A L - phiCum B.A (L - 1) = tau1 B.A L; linarith
    rw [hphi] at hq
    have hlat : toFrame (B.pPt (L : Int)) (B.eVec L) (latPt (B.pPt (L : Int)) (B.eVec L) (-1, 1)) =
        polarVec (2 * Real.pi / 3) := by
      rw [toFrame_latPt he]; ext c; fin_cases c
      · simp only [polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Int.cast_neg, Int.cast_one]
        rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
      · simp only [polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_one]
        rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]; ring
    rw [hq, hlat, polarVec_sub_dist_sq]
    have hcos : 1 / 2 < Real.cos (B.tau1 L) :=
      cos_gt_half_of_abs_lt_pi_div_three (abs_lt.mpr
        ⟨by linarith [tau1_nonneg B.A L, Real.pi_pos], tau1_lt B.A hL1 hL7⟩)
    rw [show B.tau1 L + 2 * Real.pi / 3 - 2 * Real.pi / 3 = B.tau1 L by ring]
    linarith
  nlinarith [dist_nonneg (x := B.qPt (L - 1)) (y := latPt (B.pPt (L : Int)) (B.eVec L) (-1, 1))]

/-- Distance from `q_{R+1}` to the Eisenstein site `(R - L + 1, 1)` in frame `(p_L, e_L)` is `< 1`. -/
lemma dist_qRp1_latPt_RLp1_1_lt_one {M : MinimalCounterexample} (B : StripBreakData M)
    {L R : Nat} (hfr : IsFlatRun B L R) (hR6 : R + 1 ≤ 7) :
    dist (B.qPt (R + 1)) (latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int) + 1, 1)) < 1 := by
  have hLR := hfr.1
  have he := eVec_unit B.A (by omega : L ≤ 7)
  have hsq : dist (B.qPt (R + 1)) (latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int) + 1, 1)) ^ 2 < 1 := by
    rw [← toFrame_dist (o := B.pPt (L : Int)) he]
    have hq := toFrame_qPt_eq B.A (k := L) (j := R + 1) (by omega) hR6
    have hp := isFlatRun_toFrame_pPt B hfr (k := R + 1) (by omega) (le_refl _)
    have hphi : phiCum B.A L - phiCum B.A (R + 1) = -B.tau1 (R + 1) := by
      rw [phiCum_succ B.A R, isFlatRun_phiCum_eq B hfr (by omega : L ≤ R) (le_refl _)]
      change phiCum B.A L - (phiCum B.A L + tau1 B.A (R + 1)) = -tau1 B.A (R + 1); ring
    rw [hp, hphi] at hq
    have hsub : toFrame (B.pPt (L : Int)) (B.eVec L) (B.qPt (R + 1)) -
        toFrame (B.pPt (L : Int)) (B.eVec L) (latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int) + 1, 1)) =
        polarVec (Real.pi / 3 - B.tau1 (R + 1)) - polarVec (Real.pi / 3) := by
      rw [hq, toFrame_latPt he]
      have hcast : ((R + 1 - L : Nat) : ℝ) = (R : ℝ) - (L : ℝ) + 1 := by
        have : R + 1 - L + L = R + 1 := by omega
        have : ((R + 1 - L : Nat) : ℝ) + (L : ℝ) = (R : ℝ) + 1 := by exact_mod_cast this
        linarith
      ext c; fin_cases c
      · simp only [PiLp.sub_apply, PiLp.add_apply, polarVec, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one,
          Real.cos_pi_div_three]
        rw [show -B.tau1 (R + 1) + Real.pi / 3 = Real.pi / 3 - B.tau1 (R + 1) by ring]
        linarith [hcast]
      · simp only [PiLp.sub_apply, PiLp.add_apply, polarVec, Fin.mk_one, Fin.isValue,
          Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_one, one_mul, Real.sin_pi_div_three]
        rw [show -B.tau1 (R + 1) + Real.pi / 3 = Real.pi / 3 - B.tau1 (R + 1) by ring]; ring
    have hdist_eq : dist (toFrame (B.pPt (L : Int)) (B.eVec L) (B.qPt (R + 1)))
        (toFrame (B.pPt (L : Int)) (B.eVec L) (latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int) + 1, 1))) ^ 2 =
        dist (polarVec (Real.pi / 3 - B.tau1 (R + 1))) (polarVec (Real.pi / 3)) ^ 2 := by
      rw [plane_dist_sq, plane_dist_sq]
      have h0 := plane_eq_0 hsub; have h1 := plane_eq_1 hsub
      simp only [PiLp.sub_apply] at h0 h1; rw [h0, h1]
    rw [hdist_eq, polarVec_sub_dist_sq]
    have hcos : 1 / 2 < Real.cos (B.tau1 (R + 1)) :=
      cos_gt_half_of_abs_lt_pi_div_three (abs_lt.mpr
        ⟨by linarith [tau1_nonneg B.A (R + 1), Real.pi_pos], tau1_lt B.A (by omega) hR6⟩)
    rw [show Real.pi / 3 - B.tau1 (R + 1) - Real.pi / 3 = -B.tau1 (R + 1) by ring, Real.cos_neg]
    linarith
  nlinarith [dist_nonneg (x := B.qPt (R + 1)) (y := latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int) + 1, 1))]

/-- Helper: mapping an Eisenstein direction `d ∈ eisDirs` to its `Fin 6` index for `hexSite`. -/
private lemma eisDir_eq_hexSite {o e : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) (c : Int × Int)
    {d : Int × Int} (hd : d ∈ eisDirs) :
    ∃ k : Fin 6, latPt o e (c.1 + d.1, c.2 + d.2) = hexSite (latPt o e c) e k ∧
      dist (latPt o e c) (latPt o e (c.1 + d.1, c.2 + d.2)) = 1 := by
  have hstep : ∀ k : Fin 6, let dk := match k.1 with
      | 0 => ((1 : Int), (0 : Int)) | 1 => (0, 1) | 2 => (-1, 1)
      | 3 => (-1, 0) | 4 => (0, -1) | _ => (1, -1)
      latPt o e (c.1 + dk.1, c.2 + dk.2) = hexSite (latPt o e c) e k := by
    intro k
    have hcos : Real.cos ((k.1 : ℝ) * (Real.pi / 3)) =
        match k.1 with | 0 => 1 | 1 => 1/2 | 2 => -(1/2) | 3 => -1 | 4 => -(1/2) | _ => 1/2 := by
      fin_cases k
      · simp
      · simp [Real.cos_pi_div_three]
      · change Real.cos ((2 : ℝ) * (Real.pi / 3)) = -(1/2)
        rw [show (2 : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      · change Real.cos ((3 : ℝ) * (Real.pi / 3)) = -1
        rw [show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring, Real.cos_pi]
      · change Real.cos ((4 : ℝ) * (Real.pi / 3)) = -(1/2)
        rw [show (4 : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
      · change Real.cos ((5 : ℝ) * (Real.pi / 3)) = 1/2
        rw [show (5 : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_three]
    have hsin : Real.sin ((k.1 : ℝ) * (Real.pi / 3)) =
        match k.1 with | 0 => 0 | 1 => Real.sqrt 3 / 2 | 2 => Real.sqrt 3 / 2
                       | 3 => 0 | 4 => -(Real.sqrt 3 / 2) | _ => -(Real.sqrt 3 / 2) := by
      fin_cases k
      · simp
      · simp [Real.sin_pi_div_three]
      · change Real.sin ((2 : ℝ) * (Real.pi / 3)) = Real.sqrt 3 / 2
        rw [show (2 : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
      · change Real.sin ((3 : ℝ) * (Real.pi / 3)) = 0
        rw [show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring, Real.sin_pi]
      · change Real.sin ((4 : ℝ) * (Real.pi / 3)) = -(Real.sqrt 3 / 2)
        rw [show (4 : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
      · change Real.sin ((5 : ℝ) * (Real.pi / 3)) = -(Real.sqrt 3 / 2)
        rw [show (5 : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]
    fin_cases k <;> (
      ext i; fin_cases i <;> (
        simp only [latPt, hexSite, rotFromX, hcos, hsin,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Int.cast_add, Int.cast_one, Int.cast_zero, Int.cast_neg,
          Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring))
  simp only [eisDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨0, hstep 0, ?_⟩; rw [show latPt o e (c.1 + 1, c.2 + 0) = hexSite (latPt o e c) e 0 from hstep 0, dist_comm]; exact latPt_dir_dist_eq_one o e he c 0
  · refine ⟨1, hstep 1, ?_⟩; rw [show latPt o e (c.1 + 0, c.2 + 1) = hexSite (latPt o e c) e 1 from hstep 1, dist_comm]; exact latPt_dir_dist_eq_one o e he c 1
  · refine ⟨2, hstep 2, ?_⟩; rw [show latPt o e (c.1 + -1, c.2 + 1) = hexSite (latPt o e c) e 2 from hstep 2, dist_comm]; exact latPt_dir_dist_eq_one o e he c 2
  · refine ⟨3, hstep 3, ?_⟩; rw [show latPt o e (c.1 + -1, c.2 + 0) = hexSite (latPt o e c) e 3 from hstep 3, dist_comm]; exact latPt_dir_dist_eq_one o e he c 3
  · refine ⟨4, hstep 4, ?_⟩; rw [show latPt o e (c.1 + 0, c.2 + -1) = hexSite (latPt o e c) e 4 from hstep 4, dist_comm]; exact latPt_dir_dist_eq_one o e he c 4
  · refine ⟨5, hstep 5, ?_⟩; rw [show latPt o e (c.1 + 1, c.2 + -1) = hexSite (latPt o e c) e 5 from hstep 5, dist_comm]; exact latPt_dir_dist_eq_one o e he c 5

private lemma hexSite_rot {v e : Plane} (_he : e 0 ^ 2 + e 1 ^ 2 = 1) (k₀ j : Fin 6) :
    hexSite v (hexSite v e k₀ - v) j = hexSite v e ⟨(k₀.1 + j.1) % 6, Nat.mod_lt _ (by omega)⟩ := by
  set α : ℝ := (k₀.1 : ℝ) * (Real.pi / 3)
  set β : ℝ := (j.1 : ℝ) * (Real.pi / 3)
  set γ : ℝ := (((k₀.1 + j.1) % 6 : ℕ) : ℝ) * (Real.pi / 3)
  have hangle : Real.cos (α + β) = Real.cos γ ∧ Real.sin (α + β) = Real.sin γ := by
    by_cases hlt : k₀.1 + j.1 < 6
    · have hmod : (k₀.1 + j.1) % 6 = k₀.1 + j.1 := Nat.mod_eq_of_lt hlt
      have hγ : γ = α + β := by dsimp only [γ, α, β]; rw [hmod]; push_cast; ring
      rw [hγ]; exact ⟨rfl, rfl⟩
    · have hmod : (k₀.1 + j.1) % 6 + 6 = k₀.1 + j.1 := by omega
      have hγ : α + β = γ + 2 * Real.pi := by
        dsimp only [γ, α, β]
        have hm : (((k₀.1 + j.1) % 6 : ℕ) : ℝ) + 6 = (k₀.1 : ℝ) + (j.1 : ℝ) := by exact_mod_cast hmod
        rw [← add_mul, ← hm]; ring
      rw [hγ, Real.cos_add_two_pi, Real.sin_add_two_pi]; exact ⟨rfl, rfl⟩
  have hca := Real.cos_add α β; have hsa := Real.sin_add α β
  ext i; fin_cases i
  · simp only [hexSite, rotFromX, PiLp.add_apply, PiLp.sub_apply]
    change v 0 + ((v 0 + (e 0 * Real.cos α - e 1 * Real.sin α) - v 0) * Real.cos β -
      (v 1 + (e 1 * Real.cos α + e 0 * Real.sin α) - v 1) * Real.sin β) =
      v 0 + (e 0 * Real.cos γ - e 1 * Real.sin γ)
    rw [← hangle.1, ← hangle.2, hca, hsa]; ring
  · simp only [hexSite, rotFromX, PiLp.add_apply, PiLp.sub_apply]
    change v 1 + ((v 1 + (e 1 * Real.cos α + e 0 * Real.sin α) - v 1) * Real.cos β +
      (v 0 + (e 0 * Real.cos α - e 1 * Real.sin α) - v 0) * Real.sin β) =
      v 1 + (e 1 * Real.cos γ + e 0 * Real.sin γ)
    rw [← hangle.1, ← hangle.2, hca, hsa]; ring

/-- **Obligation G-2 (Generalized Lemma 4.5 `6 - nOcc - extraCap`):**
Let `cw : Int × Int` have `x = latPt o e cw ∈ M.X`, let `O ⊆ eisDirs` be a non-empty set of occupied
Eisenstein directions (`∀ d ∈ O, latPt o e (cw + d) ∈ M.X`), and let `d_bad ∈ eisDirs \ O` be an
empty Eisenstein direction whose lattice site `S_bad = latPt o e (cw + d_bad)` lies at distance `< 1`
from a point `q_bad ∈ M.X`. Then:
`|(unitNbs M.X x) \ ({latPt o e (cw + d) | d ∈ O} ∪ {q_bad})| ≤ 6 - O.card - 1`! -/
theorem lat_ext_cap_6_sub_occ_extra {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun a b => 1 ≤ dist a b))
    {o e : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) (cw : Int × Int)
    {O : Finset (Int × Int)} (hO_sub : ∀ d ∈ O, d ∈ eisDirs) (hO_ne : O.Nonempty)
    (hO_mem : ∀ d ∈ O, latPt o e (cw.1 + d.1, cw.2 + d.2) ∈ X)
    {d_bad : Int × Int} (hd_bad_dir : d_bad ∈ eisDirs) (hd_bad_not : d_bad ∉ O)
    {q_bad : Plane} (hq_mem : q_bad ∈ X)
    (hq_close : dist q_bad (latPt o e (cw.1 + d_bad.1, cw.2 + d_bad.2)) < 1) :
    (unitNbs X (latPt o e cw) \
      (O.image (fun d => latPt o e (cw.1 + d.1, cw.2 + d.2)) ∪ {q_bad})).card ≤ 5 - O.card := by
  classical
  set x := latPt o e cw
  set O_pts := O.image (fun d => latPt o e (cw.1 + d.1, cw.2 + d.2))
  have hO_inj : Function.Injective (fun d : Int × Int => latPt o e (cw.1 + d.1, cw.2 + d.2)) := by
    intro d₁ d₂ h
    have hEq := latPt_inj he h
    have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
    exact Prod.ext (by omega) (by omega)
  have hO_card : O_pts.card = O.card := Finset.card_image_of_injective O hO_inj
  have hO_sub_nbs : O_pts ⊆ unitNbs X x := by
    intro y hy; obtain ⟨d, hdO, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_, _, hdist⟩ := eisDir_eq_hexSite he cw (hO_sub d hdO)
    exact Finset.mem_filter.mpr ⟨hO_mem d hdO, hdist⟩
  have hq_not_O : q_bad ∉ O_pts := by
    intro hqO; obtain ⟨d, hdO, hdq⟩ := Finset.mem_image.mp hqO
    have hd_ne : d ≠ d_bad := fun h => hd_bad_not (h ▸ hdO)
    have hsq := dist_latPt_sq o he (cw.1 + d.1, cw.2 + d.2) (cw.1 + d_bad.1, cw.2 + d_bad.2)
    have hnorm_ge : (1 : ℝ) ≤ (eisNorm2 (cw.1 + d.1, cw.2 + d.2) (cw.1 + d_bad.1, cw.2 + d_bad.2) : ℝ) := by
      dsimp only [eisNorm2]
      have ha : (cw.1 + d.1) - (cw.1 + d_bad.1) = d.1 - d_bad.1 := by omega
      have hb : (cw.2 + d.2) - (cw.2 + d_bad.2) = d.2 - d_bad.2 := by omega
      rw [ha, hb]
      set p : Int := d.1 - d_bad.1; set q : Int := d.2 - d_bad.2
      have hne0 : p ≠ 0 ∨ q ≠ 0 := by by_contra h; push Not at h; exact hd_ne (Prod.ext (by omega) (by omega))
      have hint : (1 : Int) ≤ p * p + p * q + q * q := by
        have h2 : 2 * (p * p + p * q + q * q) = p * p + q * q + (p + q) * (p + q) := by ring
        rcases hne0 with hp | hq
        · have : 1 ≤ p * p := by rcases lt_or_gt_of_ne hp with h | h <;> nlinarith
          nlinarith [sq_nonneg q, sq_nonneg (p + q)]
        · have : 1 ≤ q * q := by rcases lt_or_gt_of_ne hq with h | h <;> nlinarith
          nlinarith [sq_nonneg p, sq_nonneg (p + q)]
      exact_mod_cast hint
    rw [hdq] at hsq
    nlinarith [dist_nonneg (x := q_bad) (y := latPt o e (cw.1 + d_bad.1, cw.2 + d_bad.2))]
  by_cases hq_adj : dist x q_bad = 1
  · have hq_nb : q_bad ∈ unitNbs X x := Finset.mem_filter.mpr ⟨hq_mem, hq_adj⟩
    have hsub : O_pts ∪ {q_bad} ⊆ unitNbs X x := Finset.union_subset hO_sub_nbs (Finset.singleton_subset_iff.mpr hq_nb)
    have hle6 := unitNbs_card_le_six hX x
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hq_not_O),
      Finset.card_singleton, hO_card]
    omega
  · -- If `q_bad` is NOT a unit neighbor of `x`, then `|unitNbs X x| ≤ 5` (otherwise `deg_six_forces_hexagon`
    -- puts `latPt o e (cw + d_bad) ∈ X`, colliding with `q_bad`!).
    have hle5 : (unitNbs X x).card ≤ 5 := by
      have hle6 := unitNbs_card_le_six hX x
      by_contra hgt5
      have hdeg6 : (unitNbs X x).card = 6 := by omega
      obtain ⟨d₀, hd₀O⟩ := hO_ne
      obtain ⟨k₀, hk₀_eq, hk₀_dist⟩ := eisDir_eq_hexSite he cw (hO_sub d₀ hd₀O)
      obtain ⟨k_bad, hkb_eq, _⟩ := eisDir_eq_hexSite he cw hd_bad_dir
      have hw₀_nb : latPt o e (cw.1 + d₀.1, cw.2 + d₀.2) ∈ unitNbs X x :=
        Finset.mem_filter.mpr ⟨hO_mem d₀ hd₀O, hk₀_dist⟩
      have hhex := deg_six_forces_hexagon hdeg6 hw₀_nb
        (fun w hw => by rw [dist_comm]; exact (Finset.mem_filter.mp hw).2)
        (fun a ha b hb hab => hX (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab)
      set j : Fin 6 := ⟨(k_bad.1 + 6 - k₀.1) % 6, Nat.mod_lt _ (by omega)⟩
      have hmod : (⟨(k₀.1 + j.1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = k_bad := by
        apply Fin.ext; dsimp only [j]; omega
      have hmem := hhex j
      rw [hk₀_eq, hexSite_rot he k₀ j, hmod, ← hkb_eq] at hmem
      have hs_nb := Finset.mem_filter.mp hmem
      by_cases hEq : q_bad = latPt o e (cw.1 + d_bad.1, cw.2 + d_bad.2)
      · exact hq_adj (hEq ▸ hs_nb.2)
      · have hge1 := hX hq_mem hs_nb.1 hEq
        linarith
    have hsub : unitNbs X x \ (O_pts ∪ {q_bad}) ⊆ unitNbs X x \ O_pts :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hO_sub_nbs, hO_card] at hc
    omega

/-- Notice `(-1, 1)` and `(R - L + 1, 1)` cannot both be Eisenstein-adjacent to the same `cw` when `L < R`. -/
lemma not_both_extraCap_dirs {L R : Nat} (hLR : L < R) (cw : Int × Int) :
    ¬ (eisNorm2 cw (-1, 1) = 1 ∧ eisNorm2 cw ((R : Int) - (L : Int) + 1, 1) = 1) := by
  rintro ⟨h1, h2⟩
  dsimp only [eisNorm2] at h1 h2
  set a : Int := cw.1 + 1
  set b : Int := cw.2 - 1
  set D : Int := (R : Int) - (L : Int) + 2
  have hD : 3 ≤ D := by omega
  have h1' : a * a + a * b + b * b = 1 := by
    have : cw.1 - -1 = a := by omega
    rw [this] at h1; exact h1
  have h2' : (a - D) * (a - D) + (a - D) * b + b * b = 1 := by
    have : cw.1 - ((R : Int) - (L : Int) + 1) = a - D := by omega
    rw [this] at h2; exact h2
  -- `a^2 + ab + b^2 = 1` implies `|a| ≤ 1`, while `(a - D)^2 + (a - D)b + b^2 = 1` implies `|a - D| ≤ 1`,
  -- contradicting `D ≥ 3`!
  have ha_bd : a * a ≤ 1 := by nlinarith [sq_nonneg (a + 2 * b)]
  have had_bd : (a - D) * (a - D) ≤ 1 := by nlinarith [sq_nonneg ((a - D) + 2 * b)]
  have ha1 : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have had1 : -1 ≤ a - D ∧ a - D ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  omega

/-- **Obligation G-3 (`refreshAll` `isT` cap `6 - nOcc - nSf`):**
For any non-break `t_i` on a flat run `[L, R]` (`1 ≤ i ≤ 4`, `L ≤ i < R`, so `τ_{i+1} = 0` and
`B.hOpt ≠ some i`), letting `topR = latPt (p_L) (e_L) (i - L, 3)` and
`topL = latPt (p_L) (e_L) (i - L - 1, 3)` be the two upper Eisenstein neighbors of `t_i`:
for any subset `T ⊆ {topR, topL}` of occupied top neighbors (`T ⊆ M.X`),
`|(unitNbs M.X (B.tPt i)) \ ({q_i, q_{i+1}, r_i, s_{i+1}} ∪ T)| ≤ 2 - T.card`! -/
theorem flat_t_ext_cap_two_sub_top {M : MinimalCounterexample} (B : StripBreakData M)
    {L R i : Nat} (hfr : IsFlatRun B L R) (h1 : 1 ≤ i) (h4 : i ≤ 4) (hiL : L ≤ i) (hiR : i < R)
    {T : Finset Plane}
    (hT_sub : T ⊆ {latPt (B.pPt (L : Int)) (B.eVec L) ((i : Int) - (L : Int), 3),
                   latPt (B.pPt (L : Int)) (B.eVec L) ((i : Int) - (L : Int) - 1, 3)})
    (hT_mem : T ⊆ M.X) :
    (unitNbs M.X (B.tPt i) \ ({B.qPt i, B.qPt (i + 1), B.rPt i, B.sPt (i + 1)} ∪ T)).card ≤
      2 - T.card := by
  classical
  have hR7 := hfr.2.1
  have hτip1 : B.tau1 (i + 1) = 0 := hfr.2.2 (i + 1) (by omega) (by omega)
  have hnb : B.hOpt ≠ some i := by
    intro hbrk; have := (B.break_turn_sum h1 h4 hbrk).2; linarith
  have hle2 := lemma_3_1_tPt_ext_le_two B h1 h4 hnb
  by_cases hT0 : T.card = 0
  · rw [hT0, Nat.sub_zero]
    exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left)).trans hle2
  -- Frame centered at `t_i` with x-axis along `e0 := q_{i+1} - t_i` (angle `-π/3` in `(p_L, e_L)`):
  have heL := eVec_unit B.A (by omega : L ≤ 7)
  have ht_eq := isFlatRun_tPt_eq_latPt B hfr hiL hiR
  have hq0_eq := isFlatRun_qPt_eq_latPt B hfr hiL (by omega : i ≤ R)
  have hq1_eq := isFlatRun_qPt_eq_latPt B hfr (by omega : L ≤ i + 1) (by omega : i + 1 ≤ R)
  set topR := latPt (B.pPt (L : Int)) (B.eVec L) ((i : Int) - (L : Int), 3)
  set topL := latPt (B.pPt (L : Int)) (B.eVec L) ((i : Int) - (L : Int) - 1, 3)
  have htop_ne : topR ≠ topL := by intro h; have h1 := congrArg Prod.fst (latPt_inj heL h); omega
  have hdist_topR : dist (B.tPt i) topR = 1 := by
    rw [ht_eq]; have hsq := dist_latPt_sq (B.pPt (L : Int)) heL ((i : Int) - (L : Int), 2) ((i : Int) - (L : Int), 3)
    have hsq1 : dist (latPt (B.pPt (L : Int)) (B.eVec L) ((i : Int) - (L : Int), 2)) topR ^ 2 = 1 := by
      rw [hsq]; simp only [eisNorm2]; push_cast; ring
    nlinarith [dist_nonneg (x := latPt (B.pPt (L : Int)) (B.eVec L) ((i : Int) - (L : Int), 2)) (y := topR)]
  have hdist_topL : dist (B.tPt i) topL = 1 := by
    rw [ht_eq]; have hsq := dist_latPt_sq (B.pPt (L : Int)) heL ((i : Int) - (L : Int), 2) ((i : Int) - (L : Int) - 1, 3)
    have hsq1 : dist (latPt (B.pPt (L : Int)) (B.eVec L) ((i : Int) - (L : Int), 2)) topL ^ 2 = 1 := by
      rw [hsq]; simp only [eisNorm2]; push_cast; ring
    nlinarith [dist_nonneg (x := latPt (B.pPt (L : Int)) (B.eVec L) ((i : Int) - (L : Int), 2)) (y := topL)]
  -- Express every `w ∈ E` in frame `(p_L, e_L)` shifted by `t_i`:
  -- `topR - t_i = polarVec(π/3)`, `topL - t_i = polarVec(2π/3)`, `q_{i+1} - t_i = polarVec(5π/3)`, `q_i - t_i = polarVec(4π/3)`.
  have hrot_q1 : rotBack (B.eVec L) (B.qPt (i + 1) - B.tPt i) = polarVec (5 * Real.pi / 3) := by
    rw [← toFrame_sub, hq1_eq, ht_eq, toFrame_latPt heL, toFrame_latPt heL]
    ext c; fin_cases c
    · simp only [PiLp.sub_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
      rw [show (5 * Real.pi / 3 : ℝ) = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_three]
      push_cast; ring
    · simp only [PiLp.sub_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Int.cast_one, Int.cast_ofNat]
      rw [show (5 * Real.pi / 3 : ℝ) = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]; ring
  have hrot_topR : rotBack (B.eVec L) (topR - B.tPt i) = polarVec (Real.pi / 3) := by
    rw [← toFrame_sub, ht_eq, toFrame_latPt heL, toFrame_latPt heL]
    ext c; fin_cases c
    · simp only [PiLp.sub_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, Real.cos_pi_div_three]; ring
    · simp only [PiLp.sub_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Int.cast_ofNat, Real.sin_pi_div_three]; ring
  have hrot_topL : rotBack (B.eVec L) (topL - B.tPt i) = polarVec (2 * Real.pi / 3) := by
    rw [← toFrame_sub, ht_eq, toFrame_latPt heL, toFrame_latPt heL]
    ext c; fin_cases c
    · simp only [PiLp.sub_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    · simp only [PiLp.sub_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Int.cast_ofNat]
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]; ring
  -- Re-derive the exact angle interval in `(p_L, e_L)` for any `w ∈ unitNbs M.X (B.tPt i) \ {q_i, q_{i+1}, r_i, s_{i+1}}`:
  -- `rotBack e_L (w - t_i) = polarVec θ` with `θ ∈ [π/3 - τ_{i+2}, 2π/3 + τ_i]`!
  have hangle_in : ∀ w ∈ unitNbs M.X (B.tPt i) \ {B.qPt i, B.qPt (i + 1), B.rPt i, B.sPt (i + 1)},
      ∃ θ : ℝ, Real.pi / 3 - B.tau1 (i + 2) ≤ θ ∧ θ ≤ 2 * Real.pi / 3 + B.tau1 i ∧
        rotBack (B.eVec L) (w - B.tPt i) = polarVec θ := by
    intro w hw
    have hw_nb := Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨hne_q0, hne_q1, hne_ri, hne_sp⟩
    have ht_dists := tPt_dists B.A (by omega : i ≤ 6)
    have ht_q0 : dist (B.tPt i) (B.qPt i) = 1 := by rw [dist_comm]; exact ht_dists.1
    have ht_q1 : dist (B.tPt i) (B.qPt (i + 1)) = 1 := by rw [dist_comm]; exact ht_dists.2
    have hnonbrk := B.nonbreak_eq_tPt h1 h4 hnb
    have ht_ang := qOutAngle_tPt B.A h1 h4
    have hbd_ri := B.qOutAngle_r_bounds h1 (by omega)
    have hbd_sp := B.qOutAngle_s_bounds (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ 5)
    have hccw_qi_t_r : ccwAngle (dirVec (B.qPt i) (B.tPt i)) (dirVec (B.qPt i) (B.rPt i)) ≤
        Real.pi / 3 + B.tau1 i := by
      have hq_p1 : dist (B.qPt i) (B.pPt ((i + 1 : Nat) : Int)) = 1 := by
        rw [dist_comm]; exact (qPt_dists B.A (by omega)).2
      have hp1u := dirVec_unit (dist_ne_zero.mp (by rw [hq_p1]; norm_num))
      have htu := dirVec_unit (dist_ne_zero.mp (by rw [ht_dists.1]; norm_num))
      have hru := dirVec_unit (dist_ne_zero.mp (by rw [B.rPt_dist h1 (by omega)]; norm_num))
      have hle : qOutAngle B.A i (B.tPt i) ≤ qOutAngle B.A i (B.rPt i) := by
        have hg := B.outAngle_gap ⟨i - 1, by omega⟩
        rw [show i - 1 + 1 = i by omega, ← B.sPt_eq h1 (by omega), ← B.rPt_eq h1 (by omega), hnonbrk.1] at hg
        linarith [Real.pi_pos]
      have hadd := ccwAngle_add hp1u htu hru hle
      change qOutAngle B.A i (B.tPt i) + ccwAngle (dirVec (B.qPt i) (B.tPt i)) (dirVec (B.qPt i) (B.rPt i)) =
          qOutAngle B.A i (B.rPt i) at hadd
      rw [ht_ang.1] at hadd; change _ ≤ Real.pi / 3 + tau1 B.A i
      have hτ0 : StripBreak.tau1 B.A (i + 1) = 0 := hτip1
      linarith [hbd_ri.2]
    have hccw_qp_s_t : ccwAngle (dirVec (B.qPt (i + 1)) (B.sPt (i + 1))) (dirVec (B.qPt (i + 1)) (B.tPt i)) ≤
        Real.pi / 3 + B.tau1 (i + 2) := by
      have hq_p2 : dist (B.qPt (i + 1)) (B.pPt ((i + 1 + 1 : Nat) : Int)) = 1 := by
        rw [dist_comm]; exact (qPt_dists B.A (by omega : i + 1 ≤ 7)).2
      have hp2u := dirVec_unit (dist_ne_zero.mp (by rw [hq_p2]; norm_num))
      have hsu := dirVec_unit (dist_ne_zero.mp (by rw [B.sPt_dist (i := i + 1) (by omega) (by omega)]; norm_num))
      have htu := dirVec_unit (dist_ne_zero.mp (by rw [ht_dists.2]; norm_num))
      have hle : qOutAngle B.A (i + 1) (B.sPt (i + 1)) ≤ qOutAngle B.A (i + 1) (B.tPt i) := by
        have hidx : (⟨i, by omega⟩ : Fin 5) = ⟨i + 1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hs' : B.sPt (i + 1) = B.sFin ⟨i, by omega⟩ := by rw [B.sPt_eq (i := i + 1) (by omega) (by omega), ← hidx]
        have hr' : B.rPt (i + 1) = B.rFin ⟨i, by omega⟩ := by rw [B.rPt_eq (i := i + 1) (by omega) (by omega), ← hidx]
        have hg2 := B.outAngle_gap ⟨i, by omega⟩; dsimp only at hg2
        rw [← hs', ← hr', hnonbrk.2] at hg2; linarith [Real.pi_pos]
      have hadd := ccwAngle_add hp2u hsu htu hle
      change qOutAngle B.A (i + 1) (B.sPt (i + 1)) +
          ccwAngle (dirVec (B.qPt (i + 1)) (B.sPt (i + 1))) (dirVec (B.qPt (i + 1)) (B.tPt i)) =
          qOutAngle B.A (i + 1) (B.tPt i) at hadd
      rw [ht_ang.2] at hadd; change _ ≤ Real.pi / 3 + tau1 B.A (i + 2)
      have hτ0 : StripBreak.tau1 B.A (i + 1) = 0 := hτip1
      linarith [hbd_sp.1]
    have hsp_t : 1 ≤ dist (B.sPt (i + 1)) (B.tPt i) := by
      rw [← hnonbrk.2]; exact M.hX (B.sPt_mem (by omega) (by omega)) (B.rPt_mem (by omega) (by omega))
        (B.sPt_ne_rPt (by omega) (by omega))
    have hri_t : 1 ≤ dist (B.rPt i) (B.tPt i) := by
      rw [← hnonbrk.1]; exact M.hX (B.rPt_mem h1 (by omega)) (B.sPt_mem h1 (by omega))
        (B.sPt_ne_rPt h1 (by omega)).symm
    have hw_q0 : 1 ≤ dist w (B.qPt i) := M.hX hw_nb.1 (qPt_mem B.A (by omega)) hne_q0
    have hw_q1 : 1 ≤ dist w (B.qPt (i + 1)) := M.hX hw_nb.1 (qPt_mem B.A (by omega)) hne_q1
    have hw_ri : 1 ≤ dist w (B.rPt i) := M.hX hw_nb.1 (B.rPt_mem h1 (by omega)) hne_ri
    have hw_sp : 1 ≤ dist w (B.sPt (i + 1)) := M.hX hw_nb.1 (B.sPt_mem (by omega) (by omega)) hne_sp
    have hlo := directed_lemma_A_2_plane ht_q1 hw_nb.2 (B.sPt_dist (by omega) (by omega)) hw_q1 hsp_t hw_sp
    have hhi_w := directed_lemma_A_2_plane ht_dists.1 (B.rPt_dist h1 (by omega)) hw_nb.2 hri_t hw_q0 (by rwa [dist_comm])
    have hu_q1 := dirVec_unit (dist_ne_zero.mp (by rw [ht_q1]; norm_num))
    have hu_q0 := dirVec_unit (dist_ne_zero.mp (by rw [ht_q0]; norm_num))
    have hu_w := dirVec_unit (dist_ne_zero.mp (by rw [hw_nb.2]; norm_num))
    have hrot_q0 : rotBack (B.eVec L) (B.qPt i - B.tPt i) = polarVec (4 * Real.pi / 3) := by
      rw [← toFrame_sub, hq0_eq, ht_eq, toFrame_latPt heL, toFrame_latPt heL]
      ext c; fin_cases c
      · simp only [PiLp.sub_apply, polarVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
        rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
      · simp only [PiLp.sub_apply, polarVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
          Int.cast_one, Int.cast_ofNat]
        rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]; ring
    have hccw_q1_q0 : ccwAngle (dirVec (B.tPt i) (B.qPt (i + 1))) (dirVec (B.tPt i) (B.qPt i)) = 5 * Real.pi / 3 := by
      rw [← ccwAngle_rotBack heL hu_q1 hu_q0, dirVec_of_dist_one ht_q1, dirVec_of_dist_one ht_q0, hrot_q1, hrot_q0]
      rw [show polarVec (4 * Real.pi / 3) = polarVec (4 * Real.pi / 3 + 2 * Real.pi) from (polarVec_add_two_pi _).symm,
          ccwAngle_polarVec_eq] <;> linarith [Real.pi_pos]
    have hbd_q1 := ccwAngle_unit_nb_bounds ht_q1 hw_nb.2 (by rwa [dist_comm])
    have hbd_q0 := ccwAngle_unit_nb_bounds hw_nb.2 ht_q0 hw_q0
    have hle_q : ccwAngle (dirVec (B.tPt i) (B.qPt (i + 1))) (dirVec (B.tPt i) w) ≤
        ccwAngle (dirVec (B.tPt i) (B.qPt (i + 1))) (dirVec (B.tPt i) (B.qPt i)) := by
      rw [hccw_q1_q0]; by_contra hgt; push Not at hgt
      have hadd' := ccwAngle_add hu_q1 hu_q0 hu_w (le_of_lt (by rw [hccw_q1_q0]; exact hgt))
      have hbd_qw := ccwAngle_unit_nb_bounds ht_q0 hw_nb.2 (by rwa [dist_comm])
      rw [hccw_q1_q0] at hadd'; linarith [hbd_q1.2, hbd_qw.1]
    have hadd := ccwAngle_add hu_q1 hu_w hu_q0 hle_q
    rw [hccw_q1_q0] at hadd
    set φ := ccwAngle (dirVec (B.tPt i) (B.qPt (i + 1))) (dirVec (B.tPt i) w)
    have hφ_lo : 2 * Real.pi / 3 - B.tau1 (i + 2) ≤ φ := by linarith
    have hφ_hi : φ ≤ Real.pi + B.tau1 i := by linarith
    refine ⟨φ - Real.pi / 3, by linarith, by linarith, ?_⟩
    have hpol := unit_eq_polarVec_add_ccwAngle (α := 5 * Real.pi / 3)
      (v := rotBack (B.eVec L) (w - B.tPt i))
      (by
        have hsq := plane_dist_sq w (B.tPt i); rw [dist_comm, hw_nb.2] at hsq
        have hwu : (w - B.tPt i) 0 ^ 2 + (w - B.tPt i) 1 ^ 2 = 1 := by simpa [PiLp.sub_apply] using hsq.symm
        have hr := rotBack_dot2 (u := w - B.tPt i) (v := w - B.tPt i) heL
        simp only [dot2] at hr
        nlinarith only [hr, hwu])
    have hccw_eq : ccwAngle (polarVec (5 * Real.pi / 3)) (rotBack (B.eVec L) (w - B.tPt i)) = φ := by
      dsimp only [φ]; rw [← hrot_q1, ← dirVec_of_dist_one ht_q1, ← dirVec_of_dist_one hw_nb.2, ccwAngle_rotBack heL hu_q1 hu_w]
    rw [hccw_eq] at hpol
    rw [hpol, show 5 * Real.pi / 3 + φ = (φ - Real.pi / 3) + 2 * Real.pi by ring, polarVec_add_two_pi]
  -- Now finish cleanly by inspecting `T ⊆ {topR, topL}`!
  have hτi_lt : B.tau1 i < Real.pi / 3 := tau1_lt B.A h1 (by omega : i ≤ 7)
  have hτip2_lt : B.tau1 (i + 2) < Real.pi / 3 := tau1_lt B.A (by omega : 1 ≤ i + 2) (by omega : i + 2 ≤ 7)
  set E := unitNbs M.X (B.tPt i) \ ({B.qPt i, B.qPt (i + 1), B.rPt i, B.sPt (i + 1)} ∪ T)
  have hE_sub : E ⊆ unitNbs M.X (B.tPt i) \ {B.qPt i, B.qPt (i + 1), B.rPt i, B.sPt (i + 1)} :=
    Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
  have hdist_rot : ∀ x y : Plane,
      dist (rotBack (B.eVec L) (x - B.tPt i)) (rotBack (B.eVec L) (y - B.tPt i)) = dist x y := by
    intro x y; rw [rotBack_dist heL, dist_sub_right]
  have htopR_elim : topR ∈ T → topR ∈ M.X → ∀ w ∈ E,
      ∃ θ : ℝ, 2 * Real.pi / 3 ≤ θ ∧ θ ≤ 2 * Real.pi / 3 + B.tau1 i ∧
        rotBack (B.eVec L) (w - B.tPt i) = polarVec θ := by
    intro hTR hTR_X w hwE
    obtain ⟨θ, hlo, hhi, hpol⟩ := hangle_in w (hE_sub hwE)
    have hw_ne : w ≠ topR := fun h => (Finset.mem_sdiff.mp hwE).2 (Finset.mem_union_right _ (h ▸ hTR))
    have hwX : w ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwE).1).1
    have hd : 1 ≤ dist (polarVec θ) (polarVec (Real.pi / 3)) := by
      rw [← hpol, ← hrot_topR, hdist_rot]; exact M.hX hwX hTR_X hw_ne
    have habs := abs_sub_ge_pi_div_three_of_dist_ge_one hd
    rcases le_or_gt θ (Real.pi / 3) with hle | hgt
    · rw [abs_of_nonpos (by linarith)] at habs; linarith
    · rw [abs_of_pos (by linarith)] at habs; exact ⟨θ, by linarith, hhi, hpol⟩
  have htopL_elim : topL ∈ T → topL ∈ M.X → ∀ w ∈ E,
      ∃ θ : ℝ, Real.pi / 3 - B.tau1 (i + 2) ≤ θ ∧ θ ≤ Real.pi / 3 ∧
        rotBack (B.eVec L) (w - B.tPt i) = polarVec θ := by
    intro hTL hTL_X w hwE
    obtain ⟨θ, hlo, hhi, hpol⟩ := hangle_in w (hE_sub hwE)
    have hw_ne : w ≠ topL := fun h => (Finset.mem_sdiff.mp hwE).2 (Finset.mem_union_right _ (h ▸ hTL))
    have hwX : w ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwE).1).1
    have hd : 1 ≤ dist (polarVec θ) (polarVec (2 * Real.pi / 3)) := by
      rw [← hpol, ← hrot_topL, hdist_rot]; exact M.hX hwX hTL_X hw_ne
    have habs := abs_sub_ge_pi_div_three_of_dist_ge_one hd
    rcases le_or_gt θ (2 * Real.pi / 3) with hle | hgt
    · rw [abs_of_nonpos (by linarith)] at habs; exact ⟨θ, hlo, by linarith, hpol⟩
    · rw [abs_of_pos (by linarith)] at habs; linarith
  -- Helper: any Finset `E` whose elements map to `polarVec θ` inside an interval `[a, b]` of width `< π/3`
  -- has `E.card ≤ 1`!
  have hcard_le_one_of_narrow : ∀ (a b : ℝ), b - a < Real.pi / 3 →
      (∀ w ∈ E, ∃ θ : ℝ, a ≤ θ ∧ θ ≤ b ∧ rotBack (B.eVec L) (w - B.tPt i) = polarVec θ) →
      E.card ≤ 1 := by
    intro a b hwid hE
    refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
    by_contra hne
    obtain ⟨θ₁, ha₁, hb₁, hp₁⟩ := hE w₁ hw₁
    obtain ⟨θ₂, ha₂, hb₂, hp₂⟩ := hE w₂ hw₂
    have hw₁X : w₁ ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₁).1).1
    have hw₂X : w₂ ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₂).1).1
    have hd : 1 ≤ dist (polarVec θ₁) (polarVec θ₂) := by
      rw [← hp₁, ← hp₂, hdist_rot]; exact M.hX hw₁X hw₂X hne
    have habs := abs_sub_ge_pi_div_three_of_dist_ge_one hd
    have hlt : |θ₁ - θ₂| < Real.pi / 3 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hT_le2 : T.card ≤ 2 := by
    calc T.card ≤ ({topR, topL} : Finset Plane).card := Finset.card_le_card hT_sub
      _ = 2 := Finset.card_pair htop_ne
  by_cases hTR : topR ∈ T
  · by_cases hTL : topL ∈ T
    · -- Both `topR` and `topL` are in `T` → `T.card = 2` and `E = ∅`!
      have hE0 : E.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨θ₁, h1lo, _, hp₁⟩ := htopR_elim hTR (hT_mem hTR) w hw
        obtain ⟨θ₂, _, h2hi, hp₂⟩ := htopL_elim hTL (hT_mem hTL) w hw
        have heq_pol : polarVec θ₁ = polarVec θ₂ := hp₁.symm.trans hp₂
        have hd0 : dist (polarVec θ₁) (polarVec θ₂) = 0 := by rw [heq_pol, dist_self]
        -- `θ₁ ∈ [2π/3, 2π/3 + τ_i]` and `θ₂ ∈ [π/3 - τ_{i+2}, π/3]` ⇒ `π/3 ≤ θ₁ - θ₂ < π`, so `dist ≥ 1`!
        have hgap : Real.pi / 3 ≤ θ₁ - θ₂ ∧ θ₁ - θ₂ < Real.pi := by
          have ht1 := tau1_lt B.A h1 (by omega : i ≤ 7)
          have ht2 := tau1_lt B.A (by omega : 1 ≤ i + 2) (by omega : i + 2 ≤ 7)
          exact ⟨by linarith, by linarith⟩
        have hcos_le : Real.cos (θ₁ - θ₂) ≤ 1 / 2 := by
          rw [← Real.cos_pi_div_three]
          exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith⟩ hgap.1
        have hsq := polarVec_sub_dist_sq θ₁ θ₂
        rw [hd0] at hsq; linarith
      omega
    · -- Only `topR ∈ T` → `T.card = 1` and `E.card ≤ 1`!
      have hT_eq : T = {topR} := by
        ext x; constructor
        · intro hx
          have := hT_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl
          · rfl
          · exact (hTL hx).elim
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact hTR
      rw [hT_eq, Finset.card_singleton]
      exact hcard_le_one_of_narrow (2 * Real.pi / 3) (2 * Real.pi / 3 + B.tau1 i)
        (by linarith) (htopR_elim hTR (hT_mem hTR))
  · by_cases hTL : topL ∈ T
    · -- Only `topL ∈ T` → `T.card = 1` and `E.card ≤ 1`!
      have hT_eq : T = {topL} := by
        ext x; constructor
        · intro hx
          have := hT_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl
          · exact (hTR hx).elim
          · rfl
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact hTL
      rw [hT_eq, Finset.card_singleton]
      exact hcard_le_one_of_narrow (Real.pi / 3 - B.tau1 (i + 2)) (Real.pi / 3)
        (by linarith) (htopL_elim hTL (hT_mem hTL))
    · exfalso
      have hTe : T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx; have := hT_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hTR hx
        · exact hTL hx
      rw [hTe, Finset.card_empty] at hT0; exact hT0 rfl

/-! ## Section 4: Global Base, Lattice (`s = 2`, `s ≥ 3`), & D2 Injectivity (`G-4`) -/

/-- Outward neighbor sets `outNbs B.A i` and `outNbs B.A j` are disjoint whenever `j ≥ i + 2`. -/
theorem outNbs_disj_of_gap_ge_two {M : MinimalCounterexample} (B : StripBreakData M)
    {i j : Nat} (hi1 : 1 ≤ i) (hij : i + 2 ≤ j) (hj5 : j ≤ 5) :
    Disjoint (outNbs B.A i) (outNbs B.A j) := by
  refine Finset.disjoint_left.mpr fun w hwi hwj => ?_
  have he := eVec_unit B.A (by omega : i + 1 ≤ 7)
  have hdi : dist (B.qPt i) w = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hwi).1).2
  have hdj : dist (B.qPt j) w = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hwj).1).2
  -- Look in frame `(B.pPt (i + 1), B.eVec (i + 1))`!
  have hqi_eq : toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt i) =
      polarVec (B.tau1 (i + 1) + 2 * Real.pi / 3) := by
    have h := toFrame_qPt_sub_pPt_succ B.A (k := i + 1) (j := i) (by omega) (by omega)
    rw [toFrame_self] at h
    have hsub : ∀ x : Plane, x - !₂[(0 : ℝ), 0] = x := fun x => by ext c; fin_cases c <;> simp
    rw [hsub] at h
    have hd : phiCum B.A (i + 1) - phiCum B.A i = B.tau1 (i + 1) := by
      change phiCum B.A (i + 1) - phiCum B.A i = tau1 B.A (i + 1); rw [phiCum_succ B.A i]; ring
    rw [hd] at h; exact h
  have hqi_re : toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt i) 0 ≤ -(1 / 2 : ℝ) := by
    rw [hqi_eq]; change Real.cos (B.tau1 (i + 1) + 2 * Real.pi / 3) ≤ -(1 / 2)
    have h1 : -(1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [h1]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [tau1_nonneg B.A (i + 1), Real.pi_pos],
       by linarith [tau1_lt B.A (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ 7), Real.pi_pos]⟩
      (by linarith [tau1_nonneg B.A (i + 1)])
  have hqj_eq := toFrame_qPt_eq B.A (k := i + 1) (j := j) (by omega) (by omega)
  have hqj_step_cos : (1 / 2 : ℝ) ≤ Real.cos (phiCum B.A (i + 1) - phiCum B.A j + Real.pi / 3) := by
    have hmono := phiCum_mono B.A (by omega : i + 1 ≤ j)
    have hdiff := abs_lt.mp (phiCum_diff_lt B.A (by omega : i + 1 ≤ 7) (by omega : j ≤ 7))
    exact cos_ge_half_of_Icc (by linarith [Real.pi_pos]) (by linarith)
  have htri : dist (toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt i))
      (toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt j)) ≤ 2 := by
    rw [toFrame_dist (o := B.pPt ((i + 1 : Nat) : Int)) he]
    calc dist (B.qPt i) (B.qPt j) ≤ dist (B.qPt i) w + dist w (B.qPt j) := dist_triangle _ _ _
      _ = 1 + 1 := by rw [hdi, dist_comm, hdj]
      _ = 2 := by norm_num
  have hdx_le2 : toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt j) 0 -
      toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt i) 0 ≤ 2 := by
    have hsq := plane_dist_sq (toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt j))
      (toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt i))
    rw [dist_comm] at hsq
    nlinarith [sq_nonneg (toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt j) 1 -
      toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt i) 1),
      dist_nonneg (x := toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt i))
        (y := toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt j))]
  by_cases hj2 : j = i + 2
  · subst hj2
    have hp2 : toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.pPt ((i + 2 : Nat) : Int)) = !₂[(1 : ℝ), 0] := by
      have h := toFrame_pPt_diff_succ B.A (k := i + 1) (j := i + 1) (by omega) (by omega)
      rw [toFrame_self, sub_self] at h
      have hsub : ∀ x : Plane, x - !₂[(0 : ℝ), 0] = x := fun x => by ext c; fin_cases c <;> simp
      rw [hsub] at h; rw [h]; ext c; fin_cases c <;> simp [polarVec]
    have hd2 : phiCum B.A (i + 1) - phiCum B.A (i + 2) = -B.tau1 (i + 2) := by
      have hs := phiCum_succ B.A (i + 1)
      change phiCum B.A (i + 1) - phiCum B.A (i + 2) = -tau1 B.A (i + 2); linarith
    rw [hp2, hd2] at hqj_eq
    have hqj_re_ge : (3 / 2 : ℝ) ≤ toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt (i + 2)) 0 := by
      have h0 := plane_eq_0 hqj_eq
      simp only [PiLp.add_apply, polarVec, Fin.isValue, Matrix.cons_val_zero] at h0
      have hc : (1 / 2 : ℝ) ≤ Real.cos (-B.tau1 (i + 2) + Real.pi / 3) :=
        cos_ge_half_of_Icc (by linarith [tau1_lt B.A (by omega : 1 ≤ i + 2) (by omega : i + 2 ≤ 7), Real.pi_pos])
          (by linarith [tau1_nonneg B.A (i + 2)])
      linarith
    -- Equality `Re(q_{i+2}) - Re(q_i) = 2` forces `τ_{i+1} = 0` and `τ_{i+2} = 0`!
    have hre_qi_eq : toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt i) 0 = -(1 / 2 : ℝ) := by linarith
    have hre_qj_eq : toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt (i + 2)) 0 = (3 / 2 : ℝ) := by linarith
    have hτ1_zero : B.tau1 (i + 1) = 0 := by
      have hc : Real.cos (B.tau1 (i + 1) + 2 * Real.pi / 3) = Real.cos (2 * Real.pi / 3) := by
        have h0 := plane_eq_0 hqi_eq; simp only [polarVec, Fin.isValue, Matrix.cons_val_zero] at h0
        change toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt i) 0 =
          Real.cos (B.tau1 (i + 1) + 2 * Real.pi / 3) at h0
        have h23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
          rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
        linarith only [h0, hre_qi_eq, h23]
      have hτ1_nn := tau1_nonneg B.A (i + 1)
      have hτ1_lt := tau1_lt B.A (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ 7)
      change 0 ≤ B.tau1 (i + 1) at hτ1_nn; change B.tau1 (i + 1) < Real.pi / 3 at hτ1_lt
      have hinj := Real.strictAntiOn_cos.injOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hc
      linarith
    have hτ2_zero : B.tau1 (i + 2) = 0 := by
      have hc : Real.cos (Real.pi / 3 - B.tau1 (i + 2)) = Real.cos (Real.pi / 3) := by
        have h0 := plane_eq_0 hqj_eq; simp only [PiLp.add_apply, polarVec, Fin.isValue, Matrix.cons_val_zero] at h0
        rw [Real.cos_pi_div_three, show Real.pi / 3 - B.tau1 (i + 2) = -B.tau1 (i + 2) + Real.pi / 3 by ring]; linarith
      have hτ2_nn := tau1_nonneg B.A (i + 2)
      have hτ2_lt := tau1_lt B.A (by omega : 1 ≤ i + 2) (by omega : i + 2 ≤ 7)
      change 0 ≤ B.tau1 (i + 2) at hτ2_nn; change B.tau1 (i + 2) < Real.pi / 3 at hτ2_lt
      have hinj := Real.strictAntiOn_cos.injOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hc
      linarith
    rw [hτ1_zero, zero_add] at hqi_eq
    rw [hτ2_zero, neg_zero, zero_add] at hqj_eq
    -- So `q_i = (-1/2, √3/2)` and `q_{i+2} = (3/2, √3/2)`, forcing `w = (1/2, √3/2) = q_{i+1}`, contradicting `w ∈ outNbs i`!
    set wF := toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) w
    have hw_di : dist wF (polarVec (2 * Real.pi / 3)) ^ 2 = 1 := by
      rw [← hqi_eq, toFrame_dist (o := B.pPt ((i + 1 : Nat) : Int)) he, dist_comm, hdi]; norm_num
    have hw_dj : dist wF (!₂[(1 : ℝ), 0] + polarVec (Real.pi / 3)) ^ 2 = 1 := by
      rw [← hqj_eq, toFrame_dist (o := B.pPt ((i + 1 : Nat) : Int)) he, dist_comm, hdj]; norm_num
    rw [plane_dist_sq] at hw_di hw_dj
    simp only [PiLp.add_apply, polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_pi_div_three, Real.sin_pi_div_three, zero_add] at hw_di hw_dj
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] at hw_di
    have hw0 : wF 0 = 1 / 2 := by linarith
    have hw1 : wF 1 = Real.sqrt 3 / 2 := by nlinarith [hw_di]
    have hq1_f : toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.qPt (i + 1)) =
        !₂[(1 / 2 : ℝ), Real.sqrt 3 / 2] := by
      have h := toFrame_qPt_eq B.A (k := i + 1) (j := i + 1) (by omega) (by omega)
      rw [toFrame_self, sub_self, zero_add] at h
      rw [h]; ext c; fin_cases c <;> simp [polarVec, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hw_eq_q1 : w = B.qPt (i + 1) := by
      apply toFrame_inj (o := B.pPt ((i + 1 : Nat) : Int)) he
      rw [hq1_f]; ext c; fin_cases c
      · exact hw0
      · exact hw1
    exact (Finset.mem_filter.mp hwi).2.2.2.2 hw_eq_q1
  · -- `j ≥ i + 3`: `Re(p_j) = 1 + Re(p_j - p_{i+2}) > 1 + 1/2`, so `Re(q_j) > 2`, giving `Re(q_j) - Re(q_i) > 2.5 > 2`!
    have hp12 : toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) (B.pPt ((i + 2 : Nat) : Int)) 0 = 1 := by
      have h := toFrame_pPt_diff_succ B.A (k := i + 1) (j := i + 1) (by omega) (by omega)
      rw [toFrame_self, sub_self] at h
      have h0 := plane_eq_0 h; simp [polarVec] at h0; exact h0
    have hp2j := re_pPt_diff_strict_gt_half_mul B.A (k := i + 1) (a := i + 2) (b := j) (by omega) (by omega) (by omega)
    have hcast : ((j - (i + 2) : Nat) : ℝ) ≥ 1 := by exact_mod_cast (show 1 ≤ j - (i + 2) by omega)
    have hqj0 := plane_eq_0 hqj_eq
    simp only [PiLp.add_apply, polarVec, Fin.isValue, Matrix.cons_val_zero] at hqj0
    linarith

/-- Any common point of `outNbs B.A i` and `outNbs B.A (i + 1)` (`1 ≤ i ≤ 4`) MUST equal `B.tPt i`
and forces `B.hOpt ≠ some i` (no break at `i`)! -/
theorem outNbs_inter_succ_eq_tPt {M : MinimalCounterexample} (B : StripBreakData M)
    {i : Nat} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) {w : Plane}
    (hwi : w ∈ outNbs B.A i) (hwi1 : w ∈ outNbs B.A (i + 1)) :
    w = B.tPt i ∧ B.hOpt ≠ some i := by
  have he := eVec_unit B.A (by omega : i + 1 ≤ 7)
  have hdi : dist (B.qPt i) w = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hwi).1).2
  have hdi1 : dist (B.qPt (i + 1)) w = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hwi1).1).2
  have hq_ne : B.qPt i ≠ B.qPt (i + 1) := by
    intro h
    have h0 := congrArg (fun p : Plane => toFrame (B.pPt ((i + 1 : Nat) : Int)) (B.eVec (i + 1)) p 0) h
    have hqi := toFrame_qPt_sub_pPt_succ B.A (k := i + 1) (j := i) (by omega) (by omega)
    rw [toFrame_self] at hqi
    have hsub : ∀ x : Plane, x - !₂[(0 : ℝ), 0] = x := fun x => by ext c; fin_cases c <;> simp
    rw [hsub] at hqi
    have hq1 := toFrame_qPt_eq B.A (k := i + 1) (j := i + 1) (by omega) (by omega)
    rw [toFrame_self, sub_self, zero_add] at hq1
    rw [hqi, hq1] at h0
    simp only [PiLp.add_apply, zero_add, polarVec, Fin.isValue, Matrix.cons_val_zero, Real.cos_pi_div_three] at h0
    have hcos_le : Real.cos (phiCum B.A (i + 1) - phiCum B.A i + 2 * Real.pi / 3) ≤ 0 := by
      have hd : phiCum B.A (i + 1) - phiCum B.A i = B.tau1 (i + 1) := by
        change phiCum B.A (i + 1) - phiCum B.A i = tau1 B.A (i + 1); rw [phiCum_succ B.A i]; ring
      rw [hd]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le
        (by linarith [tau1_nonneg B.A (i + 1), Real.pi_pos])
        (by linarith [tau1_lt B.A (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ 7), Real.pi_pos])
    linarith
  have hp_d1 : dist (B.qPt i) (B.pPt ((i + 1 : Nat) : Int)) = 1 := by
    rw [dist_comm]; exact (qPt_dists B.A (by omega : i ≤ 7)).2
  have hp_d2 : dist (B.qPt (i + 1)) (B.pPt ((i + 1 : Nat) : Int)) = 1 := by
    rw [dist_comm]; exact (qPt_dists B.A (by omega : i + 1 ≤ 7)).1
  have ht_d := tPt_dists B.A (by omega : i ≤ 6)
  have ht_ne_p : B.tPt i ≠ B.pPt ((i + 1 : Nat) : Int) := by
    intro h; have hsep := sep_p_t B.A (a := i + 1) (b := i) (by omega) (by omega)
    change 1 < dist (B.pPt ((i + 1 : Nat) : Int)) (B.tPt i) at hsep
    rw [h, dist_self] at hsep; norm_num at hsep
  have hw_ne_p : w ≠ B.pPt ((i + 1 : Nat) : Int) := (Finset.mem_filter.mp hwi).2.2.1
  have hw_eq : w = B.tPt i :=
    (common_unit_circle_other hq_ne hp_d1 hp_d2 hdi hdi1 hw_ne_p).trans
      (common_unit_circle_other hq_ne hp_d1 hp_d2 ht_d.1 ht_d.2 ht_ne_p).symm
  refine ⟨hw_eq, fun hbrk => ?_⟩
  have hcross := B.break_strict_cross hi1 hi4 hbrk
  have hout := B.outNbs_eq ⟨i - 1, by omega⟩
  rw [show i - 1 + 1 = i by omega] at hout
  rw [hout] at hwi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwi
  rw [← B.sPt_eq hi1 (by omega), ← B.rPt_eq hi1 (by omega)] at hwi
  rcases hwi with hws | hwr
  · rw [hws, dist_comm] at hdi1; linarith [hcross.1]
  · -- `w = B.rPt i = B.tPt i`, contradicting `qOutAngle(t_i) = 2π/3 - τ_{i+1} < π - τ_{i+1} ≤ qOutAngle(r_i)`!
    have ht_ang := (qOutAngle_tPt B.A hi1 hi4).1
    have hr_bd := (B.qOutAngle_r_bounds hi1 (by omega)).1
    rw [← hwr, hw_eq, ht_ang] at hr_bd
    change Real.pi - StripBreak.tau1 B.A (i + 1) ≤ 2 * Real.pi / 3 - StripBreak.tau1 B.A (i + 1) at hr_bd
    linarith [Real.pi_pos]

/-- Every Eisenstein site `(r, s)` with `s ≥ 2` in frame `(B.pPt L, B.eVec L)` (`L ≤ 7`) is distinct
from EVERY boundary vertex `B.pPt k` (`-1 ≤ k ≤ 8`) and EVERY first-layer apex `B.qPt j` (`0 ≤ j ≤ 7`). -/
theorem latPt_s_ge_two_ne_pq {M : MinimalCounterexample} (B : StripBreakData M)
    {L : Nat} (hL7 : L ≤ 7) {r s : Int} (hs : 2 ≤ s) :
    (∀ k : Int, -1 ≤ k → k ≤ 8 → latPt (B.pPt (L : Int)) (B.eVec L) (r, s) ≠ B.pPt k) ∧
    (∀ j : Nat, j ≤ 7 → latPt (B.pPt (L : Int)) (B.eVec L) (r, s) ≠ B.qPt j) := by
  have he := eVec_unit B.A hL7
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hlat_im : Real.sqrt 3 ≤ toFrame (B.pPt (L : Int)) (B.eVec L) (latPt (B.pPt (L : Int)) (B.eVec L) (r, s)) 1 := by
    rw [toFrame_latPt he]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hsc : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    nlinarith
  constructor
  · intro k hk1 hk8 heq
    by_cases hkm : k = -1
    · subst hkm
      have hp0_im := toFrame_pPt_im_le_zero B hL7 (by omega : 0 ≤ 8)
      have hd1 : dist (toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (-1)))
          (toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt 0)) = 1 := by
        rw [toFrame_dist (o := B.pPt (L : Int)) he]; exact pPt_neg1_p0_dist B.A
      have hsq := plane_dist_sq (toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (-1)))
        (toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt 0))
      rw [hd1] at hsq
      have him_le1 : toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (-1)) 1 ≤ 1 := by
        have hsq1 : (toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (-1)) 1 -
            toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt 0) 1) ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg (toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt (-1)) 0 -
            toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt 0) 0)]
        have hp0' : toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt 0) 1 ≤ 0 := by simpa using hp0_im
        nlinarith
      rw [heq] at hlat_im; linarith
    · have hk_eq : ((k.toNat : Nat) : Int) = k := by omega
      have hp_im := toFrame_pPt_im_le_zero B hL7 (by omega : k.toNat ≤ 8)
      rw [hk_eq, ← heq] at hp_im; linarith
  · intro j hj7 heq
    have hq_im := toFrame_qPt_im_le_half_sqrt3 B hL7 hj7
    rw [← heq] at hq_im; linarith

/-- Every Eisenstein site `(r, s)` with `s ≥ 3` in frame `(B.pPt L, B.eVec L)` (`L ≤ 7`) is distinct
from EVERY base strip vertex (`p_{-1}..p_8`, `q_0..q_7`, `r_1..r_5`, `s_1..s_5`, `t_1..t_4`)! -/
theorem latPt_s_ge_three_ne_base {M : MinimalCounterexample} (B : StripBreakData M)
    {L : Nat} (hL7 : L ≤ 7) {r s : Int} (hs : 3 ≤ s) :
    (∀ k : Int, -1 ≤ k → k ≤ 8 → latPt (B.pPt (L : Int)) (B.eVec L) (r, s) ≠ B.pPt k) ∧
    (∀ j : Nat, j ≤ 7 → latPt (B.pPt (L : Int)) (B.eVec L) (r, s) ≠ B.qPt j) ∧
    (∀ i : Nat, 1 ≤ i → i ≤ 5 → latPt (B.pPt (L : Int)) (B.eVec L) (r, s) ≠ B.rPt i) ∧
    (∀ i : Nat, 1 ≤ i → i ≤ 5 → latPt (B.pPt (L : Int)) (B.eVec L) (r, s) ≠ B.sPt i) ∧
    (∀ i : Nat, 1 ≤ i → i ≤ 4 → latPt (B.pPt (L : Int)) (B.eVec L) (r, s) ≠ B.tPt i) := by
  have hpq := latPt_s_ge_two_ne_pq B hL7 (r := r) (s := s) (by omega : 2 ≤ s)
  have he := eVec_unit B.A hL7
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hlat_im : 3 * (Real.sqrt 3 / 2) ≤
      toFrame (B.pPt (L : Int)) (B.eVec L) (latPt (B.pPt (L : Int)) (B.eVec L) (r, s)) 1 := by
    rw [toFrame_latPt he]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hsc : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    nlinarith
  have hne_of_q_nb : ∀ (j : Nat) (hj : j ≤ 7) (v : Plane), dist (B.qPt j) v = 1 →
      latPt (B.pPt (L : Int)) (B.eVec L) (r, s) ≠ v := by
    intro j hj v hdv heq
    have hq_im := toFrame_qPt_im_le_half_sqrt3 B hL7 hj
    have hd1 : dist (toFrame (B.pPt (L : Int)) (B.eVec L) v)
        (toFrame (B.pPt (L : Int)) (B.eVec L) (B.qPt j)) = 1 := by
      rw [toFrame_dist (o := B.pPt (L : Int)) he, dist_comm]; exact hdv
    have hsq := plane_dist_sq (toFrame (B.pPt (L : Int)) (B.eVec L) v)
      (toFrame (B.pPt (L : Int)) (B.eVec L) (B.qPt j))
    rw [hd1] at hsq
    have hv_im : toFrame (B.pPt (L : Int)) (B.eVec L) v 1 ≤ Real.sqrt 3 / 2 + 1 := by
      nlinarith [sq_nonneg (toFrame (B.pPt (L : Int)) (B.eVec L) v 0 -
        toFrame (B.pPt (L : Int)) (B.eVec L) (B.qPt j) 0)]
    rw [heq] at hlat_im; linarith
  refine ⟨hpq.1, hpq.2, ?_, ?_, ?_⟩
  · intro i h1 h5; exact hne_of_q_nb i (by omega) (B.rPt i) (B.rPt_dist h1 h5)
  · intro i h1 h5; exact hne_of_q_nb i (by omega) (B.sPt i) (B.sPt_dist h1 h5)
  · intro i h1 h4; exact hne_of_q_nb i (by omega) (B.tPt i) (tPt_dists B.A (by omega : i ≤ 6)).1

/-- Site `(6 - L, 2)` on a flat run `[L, R]` with `L ≤ 5` and `6 ≤ R` has `Re = 7 - L > 6.5 - L ≥ Re(v)`
for every `v ∈ {r_1..r_5, s_1..s_5, t_1..t_4}`, hence is distinct from EVERY base vertex! -/
theorem latPt_6subL_2_ne_base {M : MinimalCounterexample} (B : StripBreakData M)
    {L R : Nat} (hfr : IsFlatRun B L R) (hL5 : L ≤ 5) (hR6 : 6 ≤ R) :
    (∀ k : Int, -1 ≤ k → k ≤ 8 → latPt (B.pPt (L : Int)) (B.eVec L) (6 - (L : Int), 2) ≠ B.pPt k) ∧
    (∀ j : Nat, j ≤ 7 → latPt (B.pPt (L : Int)) (B.eVec L) (6 - (L : Int), 2) ≠ B.qPt j) ∧
    (∀ i : Nat, 1 ≤ i → i ≤ 5 → latPt (B.pPt (L : Int)) (B.eVec L) (6 - (L : Int), 2) ≠ B.rPt i) ∧
    (∀ i : Nat, 1 ≤ i → i ≤ 5 → latPt (B.pPt (L : Int)) (B.eVec L) (6 - (L : Int), 2) ≠ B.sPt i) ∧
    (∀ i : Nat, 1 ≤ i → i ≤ 4 → latPt (B.pPt (L : Int)) (B.eVec L) (6 - (L : Int), 2) ≠ B.tPt i) := by
  have hpq := latPt_s_ge_two_ne_pq B (by omega : L ≤ 7) (r := 6 - (L : Int)) (s := 2) (by omega)
  have he := eVec_unit B.A (by omega : L ≤ 7)
  have hlat_re : toFrame (B.pPt (L : Int)) (B.eVec L)
      (latPt (B.pPt (L : Int)) (B.eVec L) (6 - (L : Int), 2)) 0 = 7 - (L : ℝ) := by
    rw [toFrame_latPt he]
    simp only [Fin.isValue, Matrix.cons_val_zero, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast]; ring
  have hq_re_le : ∀ (j : Nat), 1 ≤ j → j ≤ 5 →
      toFrame (B.pPt (L : Int)) (B.eVec L) (B.qPt j) 0 ≤ (5 : ℝ) + 1 / 2 - (L : ℝ) := by
    intro j hj1 hj5
    rcases le_or_gt L j with hLj | hjL
    · have hq := isFlatRun_qPt_eq_latPt B hfr hLj (by omega : j ≤ R)
      rw [hq, toFrame_latPt he]
      simp only [Fin.isValue, Matrix.cons_val_zero, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      have hj_le : (j : ℝ) ≤ 5 := by exact_mod_cast hj5
      linarith
    · have hq := toFrame_qPt_sub_pPt_succ B.A (k := L) (j := j) (by omega) (by omega)
      have h0 := plane_eq_0 hq
      simp only [PiLp.sub_apply, polarVec, Fin.isValue, Matrix.cons_val_zero] at h0
      have hp_le : toFrame (B.pPt (L : Int)) (B.eVec L) (B.pPt ((j + 1 : Nat) : Int)) 0 ≤ 0 := by
        have hdiff := re_pPt_diff_gt_half_mul B.A (k := L) (a := j + 1) (b := L) (by omega) (by omega) (by omega)
        rw [toFrame_self] at hdiff
        simp only [Fin.isValue, Matrix.cons_val_zero] at hdiff
        have hnn : (0 : ℝ) ≤ ((L - (j + 1) : Nat) : ℝ) := Nat.cast_nonneg _
        linarith
      have hmono := phiCum_mono B.A (le_of_lt hjL)
      have hdiff := abs_lt.mp (phiCum_diff_lt B.A (by omega : L ≤ 7) (by omega : j ≤ 7))
      have hcos : Real.cos (phiCum B.A L - phiCum B.A j + 2 * Real.pi / 3) ≤ -(1 / 2 : ℝ) := by
        have h1 : -(1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) := by
          rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
        rw [h1]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
      have hL_le : (L : ℝ) ≤ 5 := by exact_mod_cast hL5
      linarith
  have hne_of_q_nb : ∀ (j : Nat), 1 ≤ j → j ≤ 5 → ∀ (v : Plane), dist (B.qPt j) v = 1 →
      latPt (B.pPt (L : Int)) (B.eVec L) (6 - (L : Int), 2) ≠ v := by
    intro j hj1 hj5 v hdv heq
    have hq_re := hq_re_le j hj1 hj5
    have hd1 : dist (toFrame (B.pPt (L : Int)) (B.eVec L) v)
        (toFrame (B.pPt (L : Int)) (B.eVec L) (B.qPt j)) = 1 := by
      rw [toFrame_dist (o := B.pPt (L : Int)) he, dist_comm]; exact hdv
    have hsq := plane_dist_sq (toFrame (B.pPt (L : Int)) (B.eVec L) v)
      (toFrame (B.pPt (L : Int)) (B.eVec L) (B.qPt j))
    rw [hd1] at hsq
    have hv_re : toFrame (B.pPt (L : Int)) (B.eVec L) v 0 ≤ (6 : ℝ) + 1 / 2 - (L : ℝ) := by
      nlinarith [sq_nonneg (toFrame (B.pPt (L : Int)) (B.eVec L) v 1 -
        toFrame (B.pPt (L : Int)) (B.eVec L) (B.qPt j) 1)]
    rw [heq] at hlat_re; linarith
  refine ⟨hpq.1, hpq.2, ?_, ?_, ?_⟩
  · intro i h1 h5; exact hne_of_q_nb i h1 h5 (B.rPt i) (B.rPt_dist h1 h5)
  · intro i h1 h5; exact hne_of_q_nb i h1 h5 (B.sPt i) (B.sPt_dist h1 h5)
  · intro i h1 h4; exact hne_of_q_nb i h1 (by omega) (B.tPt i) (tPt_dists B.A (by omega : i ≤ 6)).1

/-! ## Section 5: D2 Initial Caps (`G-5`), D2 Non-Equality Guards, & Lemma C Padding -/

/-- Helper: `hexSite v (u - v) 5` (rotating `u - v` by `-π/3` around `v`, or equivalently
`u + polarVec (α - π/3)` in a rotated frame) when `u - v = polarVec (α + π)` (i.e. `v - u = polarVec α`). -/
private lemma toFrame_hexSite_one {o e u v : Plane} (_he : e 0 ^ 2 + e 1 ^ 2 = 1) (α : ℝ)
    (hvu : toFrame o e v - toFrame o e u = polarVec α) :
    toFrame o e (hexSite v (u - v) 1) = toFrame o e u + polarVec (α - Real.pi / 3) := by
  have h1 : toFrame o e (hexSite v (u - v) 1) - toFrame o e v =
      rotFromX (toFrame o e u - toFrame o e v) !₂[Real.cos (Real.pi / 3), Real.sin (Real.pi / 3)] := by
    rw [toFrame_sub]
    have hhex : hexSite v (u - v) 1 - v = rotFromX (u - v) !₂[Real.cos (Real.pi / 3), Real.sin (Real.pi / 3)] := by
      simp [hexSite]
    rw [hhex]
    have hrb : ∀ a b : Plane, rotBack e (rotFromX a b) = rotFromX (rotBack e a) b := fun a b => by
      ext c; fin_cases c
      · simp only [rotBack, rotFromX, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · simp only [rotBack, rotFromX, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    rw [hrb, ← toFrame_sub]
  have huv : toFrame o e u - toFrame o e v = -(polarVec α) := by
    rw [← hvu]; abel
  rw [huv] at h1
  have hpol : polarVec α + rotFromX (-(polarVec α)) !₂[Real.cos (Real.pi / 3), Real.sin (Real.pi / 3)] =
      polarVec (α - Real.pi / 3) := by
    ext c; fin_cases c
    · simp only [PiLp.add_apply, rotFromX, PiLp.neg_apply, polarVec, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
    · simp only [PiLp.add_apply, rotFromX, PiLp.neg_apply, polarVec, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_zero, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
  have hcomb : toFrame o e (hexSite v (u - v) 1) =
      toFrame o e u + ((toFrame o e v - toFrame o e u) + (toFrame o e (hexSite v (u - v) 1) - toFrame o e v)) := by abel
  rw [hcomb, hvu, h1, hpol]

/-- **Obligation G-5a (`d2Y1` initial cap `4` on `y` with edges to `r_3` and `L_{-1,3}`):**
For `y ∈ unitNbs M.X (B.rPt 3) \ {q_3, t_3, s_2, L_{-1,3}}` with `dist y (B.sPt 2) ≠ 1`,
`|(unitNbs M.X y) \ {B.rPt 3, latPt (B.pPt 3) (B.eVec 3) (-1, 3)}| ≤ 4`! -/
theorem d2Y1_init_ext_le_four {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B)
    (hLm13_mem : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ M.X)
    {y : Plane} (hy : y ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2, latPt (B.pPt 3) (B.eVec 3) (-1, 3)}) :
    (unitNbs M.X y \ {B.rPt 3, latPt (B.pPt 3) (B.eVec 3) (-1, 3)}).card ≤ 4 := by
  classical
  set Lm13 := latPt (B.pPt 3) (B.eVec 3) (-1, 3)
  have hr3_nb : B.rPt 3 ∈ unitNbs M.X y :=
    Finset.mem_filter.mpr ⟨B.rPt_mem (by omega) (by omega), by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2⟩
  by_cases hLm_adj : dist y Lm13 = 1
  · have hLm_nb : Lm13 ∈ unitNbs M.X y := Finset.mem_filter.mpr ⟨hLm13_mem, hLm_adj⟩
    have hne : B.rPt 3 ≠ Lm13 := by
      have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hr3, _⟩ := rigid_h2_core_coords B hR
      intro h; have h0 := congrArg (fun p : Plane => toFrame (B.pPt 3) (B.eVec 3) p 1) h
      rw [hr3, toFrame_latPt he3] at h0
      simp only [rR3, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Int.cast_ofNat] at h0
      have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hsub : ({B.rPt 3, Lm13} : Finset Plane) ⊆ unitNbs M.X y := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle6 := unitNbs_card_le_six M.hX y
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hne]; omega
  · -- If `Lm13` is NOT a neighbor of `y`, then `|unitNbs M.X y| ≤ 5` (otherwise `deg_six_forces_hexagon`
    -- places `hexSite y (r_3 - y) 1 ∈ M.X` strictly within `< 1` of `Lm13`!).
    have hle5 : (unitNbs M.X y).card ≤ 5 := by
      have hle6 := unitNbs_card_le_six M.hX y
      by_contra hgt5
      have hdeg6 : (unitNbs M.X y).card = 6 := by omega
      have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
      obtain ⟨αy, hα_lo, hα_hi, _, hy_f, _⟩ := d2_y_angle_enclosure B hR hLm13_mem hy
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hr3, _⟩ := rigid_h2_core_coords B hR
      have hτ3_pos : 0 < B.tau1 3 := (B.break_turn_sum (i := 2) (by omega) (by omega) hR.1).2
      have hτ3_lt : B.tau1 3 < Real.pi / 3 := tau1_lt B.A (by omega) (by omega)
      have hLm_f : toFrame (B.pPt 3) (B.eVec 3) Lm13 = rR3 + polarVec (Real.pi / 3) := by
        rw [toFrame_latPt he3]
        ext c; fin_cases c
        · simp only [rR3, polarVec, PiLp.add_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
            Int.cast_neg, Int.cast_one, Int.cast_ofNat, Real.cos_pi_div_three]; ring
        · simp only [rR3, polarVec, PiLp.add_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
            Matrix.cons_val_zero, Int.cast_ofNat, Real.sin_pi_div_three]; ring
      have hα_gt : 2 * Real.pi / 3 < αy := by
        rcases lt_or_eq_of_le hα_lo with hlt | heq
        · exact hlt
        · exfalso; apply hLm_adj
          rw [← toFrame_dist (o := B.pPt 3) he3, hy_f, ← heq, hLm_f, dist_add_left]
          have hsq := polarVec_sub_dist_sq (2 * Real.pi / 3) (Real.pi / 3)
          rw [show 2 * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 by ring, Real.cos_pi_div_three] at hsq
          nlinarith only [hsq, dist_nonneg (x := polarVec (2 * Real.pi / 3)) (y := polarVec (Real.pi / 3))]
      have hhex := deg_six_forces_hexagon hdeg6 hr3_nb
        (fun w hw => by rw [dist_comm]; exact (Finset.mem_filter.mp hw).2)
        (fun a ha b hb hab => M.hX (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab)
      have hh_mem : hexSite y (B.rPt 3 - y) 1 ∈ M.X := (Finset.mem_filter.mp (hhex 1)).1
      have hh_f : toFrame (B.pPt 3) (B.eVec 3) (hexSite y (B.rPt 3 - y) 1) = rR3 + polarVec (αy - Real.pi / 3) := by
        have hsub : toFrame (B.pPt 3) (B.eVec 3) y - toFrame (B.pPt 3) (B.eVec 3) (B.rPt 3) = polarVec αy := by
          rw [hy_f, hr3]; abel
        rw [toFrame_hexSite_one he3 αy hsub, hr3]
      have hd_lt : dist (hexSite y (B.rPt 3 - y) 1) Lm13 < 1 := by
        have hsq : dist (hexSite y (B.rPt 3 - y) 1) Lm13 ^ 2 < 1 := by
          rw [← toFrame_dist (o := B.pPt 3) he3, hh_f, hLm_f, dist_add_left, polarVec_sub_dist_sq]
          have hcos : 1 / 2 < Real.cos (αy - Real.pi / 3 - Real.pi / 3) :=
            cos_gt_half_of_abs_lt_pi_div_three (abs_lt.mpr ⟨by linarith only [hα_gt, Real.pi_pos], by linarith only [hα_hi, hτ3_lt, Real.pi_pos]⟩)
          linarith only [hcos]
        nlinarith only [hsq, dist_nonneg (x := hexSite y (B.rPt 3 - y) 1) (y := Lm13)]
      have hh_ne : hexSite y (B.rPt 3 - y) 1 ≠ Lm13 := by
        intro h; exact hLm_adj (h ▸ (Finset.mem_filter.mp (hhex 1)).2)
      have hge1 := M.hX hh_mem hLm13_mem hh_ne
      linarith only [hd_lt, hge1]
    have hsub : unitNbs M.X y \ {B.rPt 3, Lm13} ⊆ unitNbs M.X y \ {B.rPt 3} :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr (by simp))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hr3_nb), Finset.card_singleton] at hc
    omega

/-- **Obligation G-5b (`installX1 false` initial cap `4` on `x_1` with edges to `s_2` and `t_1`):**
For `x_1 ∈ unitNbs M.X (B.sPt 2) \ {q_2, t_1, r_3, wStarPt B}` with `dist x_1 (wStarPt B) ≠ 1`,
`|(unitNbs M.X x_1) \ {B.sPt 2, B.tPt 1}| ≤ 4`! -/
theorem d2X1_init_ext_le_four {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B)
    (hw_mem : wStarPt B ∈ M.X)
    {x1 : Plane} (hx1 : x1 ∈ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3, wStarPt B})
    (hxw : dist x1 (wStarPt B) ≠ 1) :
    (unitNbs M.X x1 \ {B.sPt 2, B.tPt 1}).card ≤ 4 := by
  classical
  have hs2_nb : B.sPt 2 ∈ unitNbs M.X x1 :=
    Finset.mem_filter.mpr ⟨B.sPt_mem (by omega) (by omega), by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1).1).2⟩
  -- Prove `|unitNbs M.X x1| ≤ 5` unconditionally (since `deg = 6` places `hexSite x1 (s_2 - x1) 1` within `< 1` of `wStarPt B`!)
  have hle5 : (unitNbs M.X x1).card ≤ 5 := by
    have hle6 := unitNbs_card_le_six M.hX x1
    by_contra hgt5
    have hdeg6 : (unitNbs M.X x1).card = 6 := by omega
    have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
    obtain ⟨_, _, hcos, hsin, _, _, _⟩ := rigid_h2_pin_tau3 B hR
    obtain ⟨_, _, _, _, _, _, _, _, _, hs2, _, _⟩ := rigid_h2_core_coords B hR
    obtain ⟨αx, hα_lo, hα_hi, _, hx1_f, _⟩ := d2_x1_angle_enclosure B hR hw_mem hx1
    have hτ3_pos : 0 < B.tau1 3 := (B.break_turn_sum (i := 2) (by omega) (by omega) hR.1).2
    have hτ3_lt : B.tau1 3 < Real.pi / 3 := tau1_lt B.A (by omega) (by omega)
    have hWS : rWstar - rS2 = polarVec (Real.pi / 3 + B.tau1 3 / 2) := by
      have hsq1 : (Real.cos (B.tau1 3 / 2)) ^ 2 = 11 / 12 := by
        have h2 := Real.cos_two_mul (B.tau1 3 / 2)
        rw [show 2 * (B.tau1 3 / 2) = B.tau1 3 by ring, hcos] at h2; linarith only [h2]
      have hsq2 : (Real.sin (B.tau1 3 / 2)) ^ 2 = 1 / 12 := by
        have hsc := Real.sin_sq_add_cos_sq (B.tau1 3 / 2); linarith only [hsc, hsq1]
      have hc_pos : 0 < Real.cos (B.tau1 3 / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith only [hτ3_pos, Real.pi_pos], by linarith only [hτ3_lt, Real.pi_pos]⟩
      have hs_pos : 0 < Real.sin (B.tau1 3 / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith only [hτ3_pos]) (by linarith only [hτ3_lt, Real.pi_pos])
      have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hc_val : Real.cos (B.tau1 3 / 2) = Real.sqrt 33 / 6 := by
        nlinarith only [hsq1, h33, hc_pos, Real.sqrt_nonneg 33]
      have hs_val : Real.sin (B.tau1 3 / 2) = Real.sqrt 3 / 6 := by
        nlinarith only [hsq2, h3, hs_pos, Real.sqrt_nonneg 3]
      have h3_11 : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      ext c; fin_cases c
      · simp only [rWstar, rS2, rQ2, rP2, rP3, rR3, rMulC, rOmega, rE2, polarVec, PiLp.add_apply,
          PiLp.sub_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three, hc_val, hs_val]
        linear_combination (1 / 12) * h3_11
      · simp only [rWstar, rS2, rQ2, rP2, rP3, rR3, rMulC, rOmega, rE2, polarVec, PiLp.add_apply,
          PiLp.sub_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
          Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three, hc_val, hs_val]
        have h3_33 : Real.sqrt 3 * Real.sqrt 33 = 3 * Real.sqrt 11 := by
          rw [← Real.sqrt_mul (by norm_num), show (3 : ℝ) * 33 = 3 ^ 2 * 11 by norm_num,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        linear_combination (1 / 12) * Real.sqrt 11 * h3 - (1 / 12) * h3_33
    have hw_f : toFrame (B.pPt 3) (B.eVec 3) (wStarPt B) = rS2 + polarVec (Real.pi / 3 + B.tau1 3 / 2) := by
      rw [toFrame_wStarPt B, ← hWS]; abel
    have hα_gt : 2 * Real.pi / 3 + B.tau1 3 / 2 < αx := by
      rcases lt_or_eq_of_le hα_lo with hlt | heq
      · exact hlt
      · exfalso; apply hxw
        rw [← toFrame_dist (o := B.pPt 3) he3, hx1_f, ← heq, hw_f, dist_add_left]
        have hsq := polarVec_sub_dist_sq (2 * Real.pi / 3 + B.tau1 3 / 2) (Real.pi / 3 + B.tau1 3 / 2)
        rw [show 2 * Real.pi / 3 + B.tau1 3 / 2 - (Real.pi / 3 + B.tau1 3 / 2) = Real.pi / 3 by ring,
          Real.cos_pi_div_three] at hsq
        nlinarith only [hsq, dist_nonneg (x := polarVec (2 * Real.pi / 3 + B.tau1 3 / 2))
          (y := polarVec (Real.pi / 3 + B.tau1 3 / 2))]
    have hhex := deg_six_forces_hexagon hdeg6 hs2_nb
      (fun w hw => by rw [dist_comm]; exact (Finset.mem_filter.mp hw).2)
      (fun a ha b hb hab => M.hX (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab)
    have hh_mem : hexSite x1 (B.sPt 2 - x1) 1 ∈ M.X := (Finset.mem_filter.mp (hhex 1)).1
    have hh_f : toFrame (B.pPt 3) (B.eVec 3) (hexSite x1 (B.sPt 2 - x1) 1) = rS2 + polarVec (αx - Real.pi / 3) := by
      have hsub : toFrame (B.pPt 3) (B.eVec 3) x1 - toFrame (B.pPt 3) (B.eVec 3) (B.sPt 2) = polarVec αx := by
        rw [hx1_f, hs2]; abel
      rw [toFrame_hexSite_one he3 αx hsub, hs2]
    have hd_lt : dist (hexSite x1 (B.sPt 2 - x1) 1) (wStarPt B) < 1 := by
      have hsq : dist (hexSite x1 (B.sPt 2 - x1) 1) (wStarPt B) ^ 2 < 1 := by
        rw [← toFrame_dist (o := B.pPt 3) he3, hh_f, hw_f, dist_add_left, polarVec_sub_dist_sq]
        have hcos : 1 / 2 < Real.cos (αx - Real.pi / 3 - (Real.pi / 3 + B.tau1 3 / 2)) :=
          cos_gt_half_of_abs_lt_pi_div_three (abs_lt.mpr ⟨by linarith only [hα_gt, Real.pi_pos], by linarith only [hα_hi, hτ3_lt, Real.pi_pos]⟩)
        linarith only [hcos]
      nlinarith only [hsq, dist_nonneg (x := hexSite x1 (B.sPt 2 - x1) 1) (y := wStarPt B)]
    have hh_ne : hexSite x1 (B.sPt 2 - x1) 1 ≠ wStarPt B := by
      intro h; exact hxw (h ▸ (Finset.mem_filter.mp (hhex 1)).2)
    have hge1 := M.hX hh_mem hw_mem hh_ne
    linarith only [hd_lt, hge1]
  have hsub : unitNbs M.X x1 \ {B.sPt 2, B.tPt 1} ⊆ unitNbs M.X x1 \ {B.sPt 2} :=
    Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr (by simp))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hs2_nb), Finset.card_singleton] at hc
  omega

/-- **Lemma C Overlap Padding (`DetailedSoundModel.lemC_overlap`):**
Given `E3, E4 ⊆ X` with `E3.card ≤ 2`, `E4.card ≤ 2`, `(E3 ∪ E4).card ≤ 3`, and a witness `x₀ ∈ X`,
constructs padded sets `E3', E4' ⊆ X` with `E3 ⊆ E3'`, `E4 ⊆ E4'`, `E3'.card ≤ 2`, `E4'.card ≤ 2`,
and `(E3' ∩ E4').Nonempty`! -/
theorem lemC_padded_extSet {X E3 E4 : Finset Plane} {x₀ : Plane} (hx₀ : x₀ ∈ X)
    (hE3_sub : E3 ⊆ X) (hE4_sub : E4 ⊆ X)
    (hE3_card : E3.card ≤ 2) (hE4_card : E4.card ≤ 2) (hun : (E3 ∪ E4).card ≤ 3) :
    ∃ E3' E4' : Finset Plane,
      E3 ⊆ E3' ∧ E4 ⊆ E4' ∧ E3' ⊆ X ∧ E4' ⊆ X ∧
      E3'.card ≤ 2 ∧ E4'.card ≤ 2 ∧ (E3' ∩ E4').Nonempty := by
  classical
  by_cases hinter : (E3 ∩ E4).Nonempty
  · exact ⟨E3, E4, Finset.Subset.refl _, Finset.Subset.refl _, hE3_sub, hE4_sub, hE3_card, hE4_card, hinter⟩
  · have hinter_card : (E3 ∩ E4).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter)
    have hsum : E3.card + E4.card ≤ 3 := by
      have h := Finset.card_union_add_card_inter E3 E4; omega
    by_cases hE3_ne : E3.Nonempty
    · obtain ⟨a, ha3⟩ := hE3_ne
      by_cases hE4_le1 : E4.card ≤ 1
      · refine ⟨E3, insert a E4, Finset.Subset.refl _, Finset.subset_insert _ _, hE3_sub,
          Finset.insert_subset (hE3_sub ha3) hE4_sub, hE3_card,
          (Finset.card_insert_le _ _).trans (by omega), ⟨a, Finset.mem_inter.mpr ⟨ha3, Finset.mem_insert_self _ _⟩⟩⟩
      · have hE3_le1 : E3.card ≤ 1 := by omega
        have hE4_ne : E4.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨b, hb4⟩ := hE4_ne
        refine ⟨insert b E3, E4, Finset.subset_insert _ _, Finset.Subset.refl _,
          Finset.insert_subset (hE4_sub hb4) hE3_sub, hE4_sub,
          (Finset.card_insert_le _ _).trans (by omega), hE4_card,
          ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hb4⟩⟩⟩
    · have hE3_empty : E3 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE3_ne
      by_cases hE4_ne : E4.Nonempty
      · obtain ⟨b, hb4⟩ := hE4_ne
        refine ⟨{b}, E4, by rw [hE3_empty]; exact Finset.empty_subset _, Finset.Subset.refl _,
          Finset.singleton_subset_iff.mpr (hE4_sub hb4), hE4_sub, by simp, hE4_card,
          ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hb4⟩⟩⟩
      · have hE4_empty : E4 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE4_ne
        refine ⟨{x₀}, {x₀}, by rw [hE3_empty]; exact Finset.empty_subset _,
          by rw [hE4_empty]; exact Finset.empty_subset _,
          Finset.singleton_subset_iff.mpr hx₀, Finset.singleton_subset_iff.mpr hx₀,
          by simp, by simp, ⟨x₀, by simp⟩⟩

end Erdos1066.Lower5_19.LatticeFlank

