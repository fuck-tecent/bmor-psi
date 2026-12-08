import Conjectures.Erdos.P1066.Lower519Invariant
import Conjectures.Erdos.P1066.Lower519PreservationP2


section

/-!
# Pillar III (Part 3): Preservation of `GeoInv` / `PostMergeInv` across `initState`, `refreshAll`, `commitLatticeStep`, `applyD2Step`, & `replayRound`

This module establishes the full inductive preservation theorems for `PostMergeInv`
(`Lower5_19_Invariant.lean`) with **ZERO `sorri`**, **ZERO `hostDecide`**, and
standard kernel axyms only:

- **Section 1:** Atomic `GeoInv` / `PostMergeInv` mutators (`addEdge`, `minExt`, `setExt`, `mergeVert`,
  and pinned-break `removeEdge`).
- **Section 2:** `refreshAll_sound` (`GeoInv B b d2 st → PostMergeInv B b d2 st.refreshAll`).
- **Section 3:** `initState_sound` (`initState b leaf.z leaf.fr = some st0 → PostMergeInv B b d2 st0`).
- **Section 4:** `commitLatticeStep_sound` (`tight_six_forces_eisenstein_sites` + Phase-B commit).
- **Section 5:** `applyD2Step_sound` & `replayRound_sound`.
-/

namespace Erdos1066.Lower5_19.Preservation

open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.Intervals
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower5_19.StripBreak
open Erdos1066.Lower5_19.ClassI
open Erdos1066.Lower5_19.ClassII
open Erdos1066.Lower5_19.LatticeFlank
open Erdos1066.Lower5_19.Invariant

/-- Helper: `refreshAll` Stage 3 (D2 dynamic caps `st3`, `st4`, `hasY1nt`) preserves `PostMergeInv`. -/
lemma refreshAll_stage3 {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st2 : StripState} (P2 : PostMergeInv B b d2 st2) :
    let st3 :=
      if st2.hasY1 then
        let s := st2.minExt (VId.s 2) 1
        match s.getAtCoord (-1, 3), s.getAtCoord (-1, 4), s.getAtCoord (0, 3) with
        | some wm13, some _, some _ => s.minExt wm13 1
        | _, _, _ => s
      else st2
    let st4 :=
      if st3.hasWstar then
        let s := st3.minExt (VId.s 2) (if st3.hasX1 then 0 else 1)
        let s :=
          match s.getAtCoord (-1, 3), s.getAtCoord (0, 3) with
          | some wm13, some _ =>
            let occM13 := (eisDirs.filter (fun (dr, ds) => (s.getAtCoord (-1 + dr, 3 + ds)).isSome)).length
            s.minExt wm13 (5 - occM13)
          | _, _ => s
        if s.hasX1 then
          let s :=
            match s.getAtCoord (-2, 4), s.getAtCoord (-1, 3) with
            | some _, some _ => s.minExt (VId.d2 0) 1
            | none, some _   => s.minExt (VId.d2 0) 2
            | _, _ => s
          if s.rigidSub == RigidSub.Y2b || s.rigidSub == RigidSub.Ztb then s.minExt (VId.t 1) 1 else s
        else s
      else st3
    PostMergeInv B b d2 (if st4.hasY1nt then (st4.setExt (VId.t 3) 0).setExt (VId.r 3) 0 else st4) := by
  -- Helper: given `PostMergeInv` and `s.getAtCoord c = some w` with `s.flatRun = some (3, R)`, `latPt (p_3) (e_3) c ∈ M.X`!
  have hlat_mem_of_at : ∀ {s : StripState} (Ps : PostMergeInv B b d2 s) {R : Nat}
      (hfr3 : s.flatRun = some (3, R)) {c : Int × Int} {w : VId},
      s.getAtCoord c = some w → latPt (B.pPt 3) (B.eVec 3) c ∈ M.X := by
    intro s Ps R hfr3 c w hga
    have hwc := (getCoord_iff_getAtCoord Ps.hgeo.hstruct.v2c_nodup_fst Ps.hgeo.hstruct.v2c_nodup_snd w c).mpr hga
    obtain ⟨L', R', hfr', _, hwv, hlat⟩ := geoInv_coord_emb Ps.hgeo hwc
    rw [hfr3] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
    obtain ⟨p, hpX, hpe⟩ := Ps.hgeo.verts_mem w hwv
    rw [hlat] at hpe; exact Option.some.inj hpe ▸ hpX
  -- Helper: `{q_2, t_1, r_3} ⊆ embedVOf (s.neighbors (.s 2))` whenever `s.rigidSub ≠ .none`
  have hs2_cov : ∀ {s : StripState} (Ps : PostMergeInv B b d2 s), s.rigidSub ≠ .none →
      {B.qPt 2, B.tPt 1, B.rPt 3} ⊆ embedVOf (canonicalEmb B s.flatRun d2) (s.neighbors (.s 2)) := by
    intro s Ps hrne
    have hF : RigidH2Flat5Cfg B := Ps.hgeo.hb.hD2_cfg (Ps.hgeo.hspec.2.2.2.2.2 ▸ hrne)
    have hh2 : s.h = some 2 := (geoInv_h_eq Ps.hgeo).trans hF.1.1
    have hs2_hv : s.hasVert (.s 2) = true := (Ps.hgeo.hstruct.base_present.2.2.2.2 hrne).2
    obtain ⟨⟨ws, hws1, hws2, hws3, hws4, hws5⟩, _⟩ := Ps.hgeo.hess.brk_nbs 2 hh2 (Or.inl rfl)
    have hws_eq : ws = .s 2 := postMerge_verts_inj Ps ws (.s 2) (B.sPt 2) hws1 hs2_hv hws2 (by simp [canonicalEmb])
    subst hws_eq
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact (mem_embedVOf _ _ _).mpr ⟨.q 2, (mem_neighbors_iff _ _ _).mpr hws3, by simp [canonicalEmb]⟩
    · have htd1 : isTDef B.hOpt 1 = true := by rw [hF.1.1]; decide
      exact (mem_embedVOf _ _ _).mpr ⟨.t 1, (mem_neighbors_iff _ _ _).mpr (hws4 hF.1.2.2.2.2.1),
        by simp [canonicalEmb, htd1]⟩
    · obtain ⟨wr, hwr1, hwr2⟩ := hws5 hF.1.2.2.2.1
      exact (mem_embedVOf _ _ _).mpr ⟨wr, (mem_neighbors_iff _ _ _).mpr hwr1, hwr2⟩
  -- 1. `st3` (`hasY1`)
  let st3 :=
    if st2.hasY1 then
      let s := st2.minExt (VId.s 2) 1
      match s.getAtCoord (-1, 3), s.getAtCoord (-1, 4), s.getAtCoord (0, 3) with
      | some wm13, some _, some _ => s.minExt wm13 1
      | _, _, _ => s
    else st2
  have P3 : PostMergeInv B b d2 st3 := by
    dsimp only [st3]
    by_cases hy1 : st2.hasY1 = true
    · rw [ite_eq_left hy1]
      have hY1_sub : st2.rigidSub = .Y1 := P2.hgeo.hstruct.d2_flags_ok.1 hy1
      have hrne : st2.rigidSub ≠ .none := by rw [hY1_sub]; simp
      have hF : RigidH2Flat5Cfg B := P2.hgeo.hb.hD2_cfg (P2.hgeo.hspec.2.2.2.2.2 ▸ hrne)
      obtain ⟨R, hR5, hR7, hfr3⟩ := P2.hgeo.hstruct.d2_flags_ok.2.2.2.2 hrne
      obtain ⟨hLm13_mem, hy_sd, hy_ns2, _⟩ := P2.hgeo.hd2.hy1_ok hy1
      -- `s := st2.minExt (.s 2) 1`
      have Ps : PostMergeInv B b d2 (st2.minExt (.s 2) 1) := postMerge_minExt P2 (.s 2) 1 (fun _ x hx => by
        simp only [canonicalEmb, show 1 ≤ 2 ∧ 2 ≤ 5 by omega] at hx
        rw [← Option.some.inj hx]
        exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (hs2_cov P2 hrne))).trans
          (d2_Y1_s2_cap B hF.1 hLm13_mem hy_sd hy_ns2))
      set s := st2.minExt (.s 2) 1
      have hs_fr : s.flatRun = some (3, R) := hfr3
      cases hg1 : s.getAtCoord (-1, 3) with
      | none => exact Ps
      | some wm13 =>
        cases hg2 : s.getAtCoord (-1, 4) with
        | none => exact Ps
        | some wm14 =>
          cases hg3 : s.getAtCoord (0, 3) with
          | none => exact Ps
          | some w03 =>
            refine postMerge_minExt Ps wm13 1 ?_
            intro _ x hwx
            have hw_c := (getCoord_iff_getAtCoord Ps.hgeo.hstruct.v2c_nodup_fst Ps.hgeo.hstruct.v2c_nodup_snd wm13 (-1, 3)).mpr hg1
            have hw_m := (getCoord_eq_some_iff Ps.hgeo.hstruct.v2c_nodup_fst wm13 (-1, 3)).mp hw_c
            have hwm13_eq : wm13 = .lat (-1) 3 := geoInv_v2c_lat_ge3 Ps.hgeo hw_m (by omega)
            obtain ⟨L', R', hfr', _, _, hw_lat⟩ := geoInv_coord_emb Ps.hgeo hw_c
            rw [hs_fr] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
            rw [hw_lat] at hwx; rw [← Option.some.inj hwx]
            have hL03_mem := hlat_mem_of_at Ps hs_fr hg3
            have hLm14_mem := hlat_mem_of_at Ps hs_fr hg2
            have hsub : {B.rPt 3, B.tPt 3, latPt (B.pPt 3) (B.eVec 3) (0, 3),
                latPt (B.pPt 3) (B.eVec 3) (-1, 4), d2.yPt} ⊆
                embedVOf (canonicalEmb B s.flatRun d2) (s.neighbors wm13) := by
              intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              have hr3_c : s.getCoord (.r 3) = some (-1, 2) := (Ps.hgeo.hstruct.base_present.2.2.2.2 hrne).1
              have ht3_c : s.getCoord (.t 3) = some (0, 2) := by
                have htd3 : isTDef s.h 3 = true := by rw [(geoInv_h_eq Ps.hgeo).trans hF.1.1]; decide
                simpa using (Ps.hgeo.hstruct.flat_v2c_present 3 R hs_fr).2.2 3 htd3 (le_refl 3) (by omega)
              have hw03_c := (getCoord_iff_getAtCoord Ps.hgeo.hstruct.v2c_nodup_fst Ps.hgeo.hstruct.v2c_nodup_snd w03 (0, 3)).mpr hg3
              have hwm14_c := (getCoord_iff_getAtCoord Ps.hgeo.hstruct.v2c_nodup_fst Ps.hgeo.hstruct.v2c_nodup_snd wm14 (-1, 4)).mpr hg2
              rcases hy with rfl | rfl | rfl | rfl | rfl
              · exact (mem_embedVOf _ _ _).mpr ⟨.r 3, (mem_neighbors_iff _ _ _).mpr
                  (Ps.hlattice_nb wm13 (-1, 3) (.r 3) (-1, 2) hw_c hr3_c (by decide)), by simp [canonicalEmb]⟩
              · have htd3 : isTDef B.hOpt 3 = true := by rw [hF.1.1]; decide
                exact (mem_embedVOf _ _ _).mpr ⟨.t 3, (mem_neighbors_iff _ _ _).mpr
                  (Ps.hlattice_nb wm13 (-1, 3) (.t 3) (0, 2) hw_c ht3_c (by decide)), by simp [canonicalEmb, htd3]⟩
              · obtain ⟨L'', R'', hfr'', _, _, hlat03⟩ := geoInv_coord_emb Ps.hgeo hw03_c
                rw [hs_fr] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                exact (mem_embedVOf _ _ _).mpr ⟨w03, (mem_neighbors_iff _ _ _).mpr
                  (Ps.hlattice_nb wm13 (-1, 3) w03 (0, 3) hw_c hw03_c (by decide)), hlat03⟩
              · obtain ⟨L'', R'', hfr'', _, _, hlatm14⟩ := geoInv_coord_emb Ps.hgeo hwm14_c
                rw [hs_fr] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                exact (mem_embedVOf _ _ _).mpr ⟨wm14, (mem_neighbors_iff _ _ _).mpr
                  (Ps.hlattice_nb wm13 (-1, 3) wm14 (-1, 4) hw_c hwm14_c (by decide)), hlatm14⟩
              · have he := (Ps.hgeo.hess.d2_edges.1 hy1).2
                rw [hasEdge_symm, ← hwm13_eq] at he
                exact (mem_embedVOf _ _ _).mpr ⟨.d2 3, (mem_neighbors_iff _ _ _).mpr he, by simp [canonicalEmb]⟩
            exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hsub)).trans
              (d2_Y1_Lm13_cap B hF.1 hLm13_mem hL03_mem hLm14_mem hy_sd)
    · rw [ite_eq_right hy1]; exact P2
  -- 2. `st4` (`hasWstar`)
  let st4 :=
    if st3.hasWstar then
      let s := st3.minExt (VId.s 2) (if st3.hasX1 then 0 else 1)
      let s :=
        match s.getAtCoord (-1, 3), s.getAtCoord (0, 3) with
        | some wm13, some _ =>
          let occM13 := (eisDirs.filter (fun (dr, ds) => (s.getAtCoord (-1 + dr, 3 + ds)).isSome)).length
          s.minExt wm13 (5 - occM13)
        | _, _ => s
      if s.hasX1 then
        let s :=
          match s.getAtCoord (-2, 4), s.getAtCoord (-1, 3) with
          | some _, some _ => s.minExt (VId.d2 0) 1
          | none, some _   => s.minExt (VId.d2 0) 2
          | _, _ => s
        if s.rigidSub == RigidSub.Y2b || s.rigidSub == RigidSub.Ztb then s.minExt (VId.t 1) 1 else s
      else s
    else st3
  have P4 : PostMergeInv B b d2 st4 := by
    dsimp only [st4]
    by_cases hwst : st3.hasWstar = true
    · rw [ite_eq_left hwst]
      have hrm := P3.hgeo.hstruct.d2_flags_ok.2.1 hwst
      have hrne : st3.rigidSub ≠ .none := by intro h; rw [h] at hrm; simp at hrm
      have hF : RigidH2Flat5Cfg B := P3.hgeo.hb.hD2_cfg (P3.hgeo.hspec.2.2.2.2.2 ▸ hrne)
      obtain ⟨R, hR5, hR7, hfr3⟩ := P3.hgeo.hstruct.d2_flags_ok.2.2.2.2 hrne
      have hw_mem : wStarPt B ∈ M.X := P3.hgeo.hd2.hwstar hwst
      have hcore := dist_wStar_x1Pin_core B hF.1
      have hw_sep := d2_cert12_wstar_sep B hF
      -- Step 4a: `s_2` cap `if hasX1 then 0 else 1` via `lemma_3_2_sh_ext_le_two`!
      have PsA : PostMergeInv B b d2 (st3.minExt (.s 2) (if st3.hasX1 then 0 else 1)) := by
        refine postMerge_minExt P3 (.s 2) _ ?_
        intro _ x hx
        simp only [canonicalEmb, show 1 ≤ 2 ∧ 2 ≤ 5 by omega] at hx
        rw [← Option.some.inj hx]
        have hle2 := lemma_3_2_sh_ext_le_two B (Or.inl rfl) hF.1.1
        simp only [show 2 - 1 = 1 by rfl, show 2 + 1 = 3 by rfl] at hle2
        have hw_in_E : wStarPt B ∈ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3} := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hw_mem, by rw [dist_comm]; exact hcore.1⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => by have := hw_sep.1 (B.qPt 2) (by simp); rw [h, dist_self] at this; linarith,
            fun h => by have := hw_sep.1 (B.tPt 1) (by simp); rw [h, dist_self] at this; linarith,
            fun h => by have := hcore.2.1; rw [h, dist_self] at this; norm_num at this⟩
        have hw_cov : wStarPt B ∈ embedVOf (canonicalEmb B st3.flatRun d2) (st3.neighbors (.s 2)) :=
          (mem_embedVOf _ _ _).mpr ⟨.d2 0, (mem_neighbors_iff _ _ _).mpr (by rw [hasEdge_symm]; exact (P3.hgeo.hess.d2_edges.2.1 hwst).1), by simp [canonicalEmb]⟩
        by_cases hx1 : st3.hasX1 = true
        · rw [ite_eq_left hx1]
          obtain ⟨_, hx1_sd, _⟩ := P3.hgeo.hd2.hx1_ok hx1
          have hx1_in_E : d2.x1Pt ∈ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3} := by
            have hnot := (Finset.mem_sdiff.mp hx1_sd).2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx1_sd).1, by simp [hnot.1, hnot.2.1, hnot.2.2.1]⟩
          have hx1_ne_w : d2.x1Pt ≠ wStarPt B := by
            have hnot := (Finset.mem_sdiff.mp hx1_sd).2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot; exact hnot.2.2.2
          have hx1_cov : d2.x1Pt ∈ embedVOf (canonicalEmb B st3.flatRun d2) (st3.neighbors (.s 2)) :=
            (mem_embedVOf _ _ _).mpr ⟨.d2 1, (mem_neighbors_iff _ _ _).mpr (by rw [hasEdge_symm]; exact (P3.hgeo.hess.d2_edges.2.2.1 hx1).1), by simp [canonicalEmb]⟩
          have hsub : unitNbs M.X (B.sPt 2) \ embedVOf (canonicalEmb B st3.flatRun d2) (st3.neighbors (.s 2)) ⊆
              (unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3}) \ {wStarPt B, d2.x1Pt} := by
            intro y hy; rw [Finset.mem_sdiff] at hy ⊢
            refine ⟨Finset.mem_sdiff.mpr ⟨hy.1, fun hm => hy.2 (hs2_cov P3 hrne hm)⟩, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hy.2 (h ▸ hw_cov), fun h => hy.2 (h ▸ hx1_cov)⟩
          have hpair_sub : ({wStarPt B, d2.x1Pt} : Finset Plane) ⊆ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3} := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl <;> assumption
          have hc := Finset.card_le_card hsub
          rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hx1_ne_w.symm] at hc; omega
        · rw [ite_eq_right hx1]
          have hsub : unitNbs M.X (B.sPt 2) \ embedVOf (canonicalEmb B st3.flatRun d2) (st3.neighbors (.s 2)) ⊆
              (unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3}) \ {wStarPt B} := by
            intro y hy; rw [Finset.mem_sdiff] at hy ⊢
            exact ⟨Finset.mem_sdiff.mpr ⟨hy.1, fun hm => hy.2 (hs2_cov P3 hrne hm)⟩,
              fun h => hy.2 ((Finset.mem_singleton.mp h) ▸ hw_cov)⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hw_in_E), Finset.card_singleton] at hc; omega
      -- Step 4b: Lemma 4.2(1) `deg(L_{-1,3}) ≤ 5`
      set sA := st3.minExt (.s 2) (if st3.hasX1 then 0 else 1)
      have hsA_fr : sA.flatRun = some (3, R) := hfr3
      let sB :=
        match sA.getAtCoord (-1, 3), sA.getAtCoord (0, 3) with
        | some wm13, some _ =>
          let occM13 := (eisDirs.filter (fun (dr, ds) => (sA.getAtCoord (-1 + dr, 3 + ds)).isSome)).length
          sA.minExt wm13 (5 - occM13)
        | _, _ => sA
      have PsB : PostMergeInv B b d2 sB := by
        dsimp only [sB]
        cases hg1 : sA.getAtCoord (-1, 3) with
        | none => exact PsA
        | some wm13 =>
          cases hg2 : sA.getAtCoord (0, 3) with
          | none => exact PsA
          | some _ =>
            set occL := eisDirs.filter (fun (dr, ds) => (sA.getAtCoord (-1 + dr, 3 + ds)).isSome)
            refine postMerge_minExt PsA wm13 (5 - occL.length) ?_
            intro _ x hwx
            have hw_c := (getCoord_iff_getAtCoord PsA.hgeo.hstruct.v2c_nodup_fst PsA.hgeo.hstruct.v2c_nodup_snd wm13 (-1, 3)).mpr hg1
            obtain ⟨L', R', hfr', _, _, hw_lat⟩ := geoInv_coord_emb PsA.hgeo hw_c
            rw [hsA_fr] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
            rw [hw_lat] at hwx; rw [← Option.some.inj hwx]
            have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
            set O := occL.toFinset
            set Opts := O.image (fun d => latPt (B.pPt 3) (B.eVec 3) (-1 + d.1, 3 + d.2))
            have hOpts_card : Opts.card = occL.length := by
              rw [← List.toFinset_card_of_nodup (eisDirs_nodup.filter _)]
              refine Finset.card_image_of_injective O fun d₁ d₂ h => ?_
              have heq := latPt_inj he3 h
              exact Prod.ext (by have := congrArg Prod.fst heq; omega) (by have := congrArg Prod.snd heq; omega)
            have hOpts_sub : Opts ⊆ unitNbs M.X (latPt (B.pPt 3) (B.eVec 3) (-1, 3)) ∩
                embedVOf (canonicalEmb B sA.flatRun d2) (sA.neighbors wm13) := by
              intro y hy; obtain ⟨⟨dr, ds⟩, hdO, rfl⟩ := Finset.mem_image.mp hy
              have hm := List.mem_filter.mp (List.mem_toFinset.mp hdO)
              dsimp only at hm
              cases hgu : sA.getAtCoord (-1 + dr, 3 + ds) with
              | none => rw [hgu] at hm; simp at hm
              | some u =>
                have huc := (getCoord_iff_getAtCoord PsA.hgeo.hstruct.v2c_nodup_fst PsA.hgeo.hstruct.v2c_nodup_snd u _).mpr hgu
                obtain ⟨L'', R'', hfr'', _, huv, hulat⟩ := geoInv_coord_emb PsA.hgeo huc
                rw [hsA_fr] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                obtain ⟨p, hpX, hpe⟩ := PsA.hgeo.verts_mem u huv; rw [hulat] at hpe
                have hd1 : dist (latPt (B.pPt 3) (B.eVec 3) (-1, 3)) (latPt (B.pPt 3) (B.eVec 3) (-1 + dr, 3 + ds)) = 1 :=
                  (dist_latPt_eq_one_iff (B.pPt 3) he3 (-1, 3) _).mpr (eisNorm2_add_eisDir (-1, 3) (dr, ds) hm.1)
                exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Option.some.inj hpe ▸ hpX, hd1⟩,
                  (mem_embedVOf _ _ _).mpr ⟨u, (mem_neighbors_iff _ _ _).mpr
                    (PsA.hlattice_nb wm13 (-1, 3) u _ hw_c huc (eisNorm2_add_eisDir (-1, 3) (dr, ds) hm.1)), hulat⟩⟩
            have hc := Finset.card_le_card (Finset.sdiff_subset_sdiff
              (Finset.Subset.refl (unitNbs M.X (latPt (B.pPt 3) (B.eVec 3) (-1, 3)))) (hOpts_sub.trans Finset.inter_subset_right))
            rw [Finset.card_sdiff_of_subset (hOpts_sub.trans Finset.inter_subset_left), hOpts_card] at hc
            have hle5 := lemma_4_2_1_deg_Lm13_le_five_strip B hF.1 hw_mem
            change (unitNbs M.X (latPt (B.pPt 3) (B.eVec 3) (-1, 3)) \
              embedVOf (canonicalEmb B sA.flatRun d2) (sA.neighbors wm13)).card ≤ 5 - occL.length
            omega
      -- Step 4c: `if sB.hasX1`: `w*` before/after cap (`Certs 3, 4, 6a, 6b`) and `t_1` cap (`Cert 7`)!
      have hsB_fr : sB.flatRun = some (3, R) := by dsimp only [sB]; cases sA.getAtCoord (-1, 3) <;> cases sA.getAtCoord (0, 3) <;> exact hsA_fr
      have hsB_sub : sB.rigidSub = st3.rigidSub := by dsimp only [sB]; cases sA.getAtCoord (-1, 3) <;> cases sA.getAtCoord (0, 3) <;> rfl
      have hsB_w : sB.hasWstar = true := by dsimp only [sB]; cases sA.getAtCoord (-1, 3) <;> cases sA.getAtCoord (0, 3) <;> exact hwst
      by_cases hx1 : sB.hasX1 = true
      · rw [ite_eq_left hx1]
        obtain ⟨_, hx1_sd, hx1_br, _⟩ := PsB.hgeo.hd2.hx1_ok hx1
        have hw_cov_s2_r3 : {B.sPt 2, B.rPt 3} ⊆ embedVOf (canonicalEmb B sB.flatRun d2) (sB.neighbors (.d2 0)) := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          have hwe := PsB.hgeo.hess.d2_edges.2.1 hsB_w
          rcases hy with rfl | rfl
          · exact (mem_embedVOf _ _ _).mpr ⟨.s 2, (mem_neighbors_iff _ _ _).mpr hwe.1, by simp [canonicalEmb]⟩
          · exact (mem_embedVOf _ _ _).mpr ⟨.r 3, (mem_neighbors_iff _ _ _).mpr hwe.2, by simp [canonicalEmb]⟩
        let sC :=
          match sB.getAtCoord (-2, 4), sB.getAtCoord (-1, 3) with
          | some _, some _ => sB.minExt (VId.d2 0) 1
          | none, some _   => sB.minExt (VId.d2 0) 2
          | _, _ => sB
        have PsC : PostMergeInv B b d2 sC := by
          dsimp only [sC]
          cases hg24 : sB.getAtCoord (-2, 4) with
          | some w24 =>
            cases hg13 : sB.getAtCoord (-1, 3) with
            | none => exact PsB
            | some w13 =>
              refine postMerge_minExt PsB (.d2 0) 1 ?_
              intro _ x hx; simp only [canonicalEmb] at hx; rw [← Option.some.inj hx]
              have hLm13_mem := hlat_mem_of_at PsB hsB_fr hg13
              have hLm24_mem := hlat_mem_of_at PsB hsB_fr hg24
              by_cases hpin : (sB.rigidSub == .Y2b || sB.rigidSub == .Ztb) = true
              · rw [ite_eq_left hpin] at hx1_br
                have hx1_mem : x1PinPt B ∈ M.X := hx1_br ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1_sd).1).1
                have hw_x1_e : sB.hasEdge (.d2 0) (.d2 1) = true := by
                  have h := (PsB.hgeo.hess.d2_edges.2.2.1 hx1).2; rw [ite_eq_left hpin] at h; rw [hasEdge_symm]; exact h
                have hcov3 : {B.sPt 2, B.rPt 3, x1PinPt B} ⊆ embedVOf (canonicalEmb B sB.flatRun d2) (sB.neighbors (.d2 0)) := by
                  intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                  rcases hy with rfl | rfl | rfl
                  · exact hw_cov_s2_r3 (by simp)
                  · exact hw_cov_s2_r3 (by simp)
                  · exact (mem_embedVOf _ _ _).mpr ⟨.d2 1, (mem_neighbors_iff _ _ _).mpr hw_x1_e, by simp [canonicalEmb, hx1_br]⟩
                exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hcov3)).trans
                  (d2_Y2b_wstar_after_cap B hF.1 hx1_mem hLm13_mem hLm24_mem)
              · rw [ite_eq_right hpin] at hx1_br
                exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hw_cov_s2_r3)).trans
                  (d2_Y2a_wstar_after_cap B hF.1 hw_mem hLm13_mem hLm24_mem hx1_sd hx1_br)
          | none =>
            cases hg13 : sB.getAtCoord (-1, 3) with
            | none => exact PsB
            | some w13 =>
              refine postMerge_minExt PsB (.d2 0) 2 ?_
              intro _ x hx; simp only [canonicalEmb] at hx; rw [← Option.some.inj hx]
              have hLm13_mem := hlat_mem_of_at PsB hsB_fr hg13
              by_cases hpin : (sB.rigidSub == .Y2b || sB.rigidSub == .Ztb) = true
              · rw [ite_eq_left hpin] at hx1_br
                have hx1_mem : x1PinPt B ∈ M.X := hx1_br ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1_sd).1).1
                have hw_x1_e : sB.hasEdge (.d2 0) (.d2 1) = true := by
                  have h := (PsB.hgeo.hess.d2_edges.2.2.1 hx1).2; rw [ite_eq_left hpin] at h; rw [hasEdge_symm]; exact h
                have hcov3 : {B.sPt 2, B.rPt 3, x1PinPt B} ⊆ embedVOf (canonicalEmb B sB.flatRun d2) (sB.neighbors (.d2 0)) := by
                  intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                  rcases hy with rfl | rfl | rfl
                  · exact hw_cov_s2_r3 (by simp)
                  · exact hw_cov_s2_r3 (by simp)
                  · exact (mem_embedVOf _ _ _).mpr ⟨.d2 1, (mem_neighbors_iff _ _ _).mpr hw_x1_e, by simp [canonicalEmb, hx1_br]⟩
                exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hcov3)).trans
                  (d2_Y2b_wstar_before_cap B hF.1 hx1_mem hLm13_mem)
              · rw [ite_eq_right hpin] at hx1_br
                exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hw_cov_s2_r3)).trans
                  (d2_Y2a_wstar_before_cap B hF.1 hw_mem hLm13_mem hx1_sd hx1_br)
        -- Step 4d: `if sC.rigidSub == .Y2b || sC.rigidSub == .Ztb then sC.minExt (.t 1) 1` (`Cert 7`)!
        have hsC_sub : sC.rigidSub = sB.rigidSub := by dsimp only [sC]; cases sB.getAtCoord (-2, 4) <;> cases sB.getAtCoord (-1, 3) <;> rfl
        by_cases hpin : (sC.rigidSub == .Y2b || sC.rigidSub == .Ztb) = true
        · rw [ite_eq_left hpin]
          rw [hsC_sub] at hpin; rw [ite_eq_left hpin] at hx1_br
          have hx1_mem : x1PinPt B ∈ M.X := hx1_br ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1_sd).1).1
          refine postMerge_minExt PsC (.t 1) 1 ?_
          intro _ x hx
          have htd1 : isTDef B.hOpt 1 = true := by rw [hF.1.1]; decide
          simp only [canonicalEmb, htd1, ↓reduceIte] at hx; rw [← Option.some.inj hx]
          have ht1n := PsC.hgeo.hess.t_nbs 1 (by rw [(geoInv_h_eq PsC.hgeo).trans hF.1.1]; decide)
          have hsub : unitNbs M.X (B.tPt 1) \ embedVOf (canonicalEmb B sC.flatRun d2) (sC.neighbors (.t 1)) ⊆
              unitNbs M.X (B.tPt 1) \ {B.qPt 1, B.qPt 2, B.rPt 1, B.sPt 2} := by
            intro y hy; rw [Finset.mem_sdiff] at hy ⊢
            refine ⟨hy.1, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨?_, ?_, ?_, ?_⟩
            · rintro rfl; exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.q 1, (mem_neighbors_iff _ _ _).mpr ht1n.1, by simp [canonicalEmb]⟩)
            · rintro rfl; exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.q 2, (mem_neighbors_iff _ _ _).mpr ht1n.2.1, by simp [canonicalEmb]⟩)
            · rintro rfl
              obtain ⟨wr, hwr1, hwr2⟩ := ht1n.2.2.1 (Finset.mem_filter.mp hy.1).2
              exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨wr, (mem_neighbors_iff _ _ _).mpr hwr1, hwr2⟩)
            · rintro rfl
              obtain ⟨ws, hws1, hws2⟩ := ht1n.2.2.2 (by rw [dist_comm]; exact hF.1.2.2.2.2.1)
              exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨ws, (mem_neighbors_iff _ _ _).mpr hws1, hws2⟩)
          exact (Finset.card_le_card hsub).trans (d2_Y2b_t1_cap B hF.1 hw_mem hx1_mem)
        · rw [ite_eq_right hpin]; exact PsC
      · rw [ite_eq_right hx1]; exact PsB
    · rw [ite_eq_right hwst]; exact P3
  -- 3. `if st4.hasY1nt then (st4.setExt (.t 3) 0).setExt (.r 3) 0` (`Cert 9` + `r_3` full saturation)
  change PostMergeInv B b d2 (if st4.hasY1nt then (st4.setExt (.t 3) 0).setExt (.r 3) 0 else st4)
  by_cases hy1nt : st4.hasY1nt = true
  · rw [ite_eq_left hy1nt]
    obtain ⟨hwst4, hZnt4, h03_some⟩ := P4.hgeo.hstruct.d2_flags_ok.2.2.2.1 hy1nt
    have hrne : st4.rigidSub ≠ .none := by rw [hZnt4]; simp
    have hF : RigidH2Flat5Cfg B := P4.hgeo.hb.hD2_cfg (P4.hgeo.hspec.2.2.2.2.2 ▸ hrne)
    obtain ⟨R, hR5, hR7, hfr3⟩ := P4.hgeo.hstruct.d2_flags_ok.2.2.2.2 hrne
    obtain ⟨hw_mem, hL03_mem, hy1_sd, hy1_nt3, hy1_new, αy1, hlo, hhi, hy1_f⟩ := P4.hgeo.hd2.hy1nt_ok hy1nt
    obtain ⟨_, _, _, _, _, _, hτ3_hi⟩ := rigid_h2_pin_tau3 B hF.1
    have hαy1_iv : memIv (y1Lo, y1Hi) αy1 := memIv_y1_range hτ3_hi (le_of_lt hlo) hhi
    -- 3a: `setExt (.t 3) 0` via `d2_Znt_t3_zero` (`Cert 9`)!
    have P5 : PostMergeInv B b d2 (st4.setExt (.t 3) 0) := by
      refine postMerge_setExt P4 (.t 3) 0 ?_
      intro _ x hx
      have htd3 : isTDef B.hOpt 3 = true := by rw [hF.1.1]; decide
      have htd4 : isTDef B.hOpt 4 = true := by rw [hF.1.1]; decide
      simp only [canonicalEmb, htd3, ↓reduceIte] at hx; rw [← Option.some.inj hx]
      have ht3_c : st4.getCoord (.t 3) = some (0, 2) := by
        simpa using (P4.hgeo.hstruct.flat_v2c_present 3 R hfr3).2.2 3 (by rw [(geoInv_h_eq P4.hgeo).trans hF.1.1]; decide) (le_refl 3) (by omega)
      have ht4_c : st4.getCoord (.t 4) = some (1, 2) := by
        simpa using (P4.hgeo.hstruct.flat_v2c_present 3 R hfr3).2.2 4 (by rw [(geoInv_h_eq P4.hgeo).trans hF.1.1]; decide) (by omega) (by omega)
      have hq3_c : st4.getCoord (.q 3) = some (0, 1) := by
        simpa using (P4.hgeo.hstruct.flat_v2c_present 3 R hfr3).2.1 3 (le_refl 3) (by omega)
      have hq4_c : st4.getCoord (.q 4) = some (1, 1) := by
        simpa using (P4.hgeo.hstruct.flat_v2c_present 3 R hfr3).2.1 4 (by omega) (by omega)
      have hr3_c : st4.getCoord (.r 3) = some (-1, 2) := (P4.hgeo.hstruct.base_present.2.2.2.2 hrne).1
      have hcov5 : {B.qPt 3, B.qPt 4, B.rPt 3, B.tPt 4, latPt (B.pPt 3) (B.eVec 3) (0, 3)} ⊆
          embedVOf (canonicalEmb B st4.flatRun d2) (st4.neighbors (.t 3)) := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact (mem_embedVOf _ _ _).mpr ⟨.q 3, (mem_neighbors_iff _ _ _).mpr (P4.hlattice_nb (.t 3) (0, 2) (.q 3) (0, 1) ht3_c hq3_c (by decide)), by simp [canonicalEmb]⟩
        · exact (mem_embedVOf _ _ _).mpr ⟨.q 4, (mem_neighbors_iff _ _ _).mpr (P4.hlattice_nb (.t 3) (0, 2) (.q 4) (1, 1) ht3_c hq4_c (by decide)), by simp [canonicalEmb]⟩
        · exact (mem_embedVOf _ _ _).mpr ⟨.r 3, (mem_neighbors_iff _ _ _).mpr (P4.hlattice_nb (.t 3) (0, 2) (.r 3) (-1, 2) ht3_c hr3_c (by decide)), by simp [canonicalEmb]⟩
        · exact (mem_embedVOf _ _ _).mpr ⟨.t 4, (mem_neighbors_iff _ _ _).mpr (P4.hlattice_nb (.t 3) (0, 2) (.t 4) (1, 2) ht3_c ht4_c (by decide)), by simp [canonicalEmb, htd4]⟩
        · cases hg03 : st4.getAtCoord (0, 3) with
          | none => rw [hg03] at h03_some; simp at h03_some
          | some w03 =>
            have hw03_c := (getCoord_iff_getAtCoord P4.hgeo.hstruct.v2c_nodup_fst P4.hgeo.hstruct.v2c_nodup_snd w03 (0, 3)).mpr hg03
            obtain ⟨L'', R'', hfr'', _, _, hlat03⟩ := geoInv_coord_emb P4.hgeo hw03_c
            rw [hfr3] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
            exact (mem_embedVOf _ _ _).mpr ⟨w03, (mem_neighbors_iff _ _ _).mpr (P4.hlattice_nb (.t 3) (0, 2) w03 (0, 3) ht3_c hw03_c (by decide)), hlat03⟩
      have hzero := d2_Znt_t3_zero B hF hL03_mem (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1_sd).1).1 hαy1_iv hy1_f hy1_nt3
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hcov5)).trans (le_of_eq hzero)
    -- 3b: `setExt (.r 3) 0` via `lemma_3_2_rhp1_ext_le_two` + `{wStarPt B, d2.y1Pt}`!
    refine postMerge_setExt P5 (.r 3) 0 ?_
    intro _ x hx
    simp only [canonicalEmb, show 1 ≤ 3 ∧ 3 ≤ 5 by omega] at hx; rw [← Option.some.inj hx]
    change (unitNbs M.X (B.rPt 3) \ embedVOf (canonicalEmb B st4.flatRun d2) (st4.neighbors (.r 3))).card ≤ 0
    have hcore := dist_wStar_x1Pin_core B hF.1
    have hw_sep := d2_cert12_wstar_sep B hF
    have hle2 := lemma_3_2_rhp1_ext_le_two B (Or.inl rfl) hF.1.1
    have hw_in_E : wStarPt B ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hw_mem, by rw [dist_comm]; exact hcore.2.1⟩, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by have := hw_sep.1 (B.qPt 3) (by simp); rw [h, dist_self] at this; linarith,
        fun h => by have := hw_sep.1 (B.tPt 3) (by simp); rw [h, dist_self] at this; linarith,
        fun h => by have := hcore.1; rw [h, dist_self] at this; norm_num at this⟩
    have hy1_in_E : d2.y1Pt ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} := by
      have hnot := (Finset.mem_sdiff.mp hy1_sd).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy1_sd).1, by simp [hnot.1, hnot.2.1, hnot.2.2.1]⟩
    have hh2 : st4.h = some 2 := (geoInv_h_eq P4.hgeo).trans hF.1.1
    have hr3_hv : st4.hasVert (.r 3) = true := P4.hgeo.hstruct.v2c_sub (.r 3) (-1, 2)
      ((getCoord_eq_some_iff P4.hgeo.hstruct.v2c_nodup_fst _ _).mp (P4.hgeo.hstruct.base_present.2.2.2.2 hrne).1)
    obtain ⟨_, ⟨wr, hwr1, hwr2, hwr3, hwr4, hwr5⟩⟩ := P4.hgeo.hess.brk_nbs 2 hh2 (Or.inl rfl)
    have hwr_eq : wr = .r 3 := postMerge_verts_inj P4 wr (.r 3) (B.rPt 3) hwr1 hr3_hv hwr2 (by simp [canonicalEmb])
    subst hwr_eq
    have hsub : unitNbs M.X (B.rPt 3) \ embedVOf (canonicalEmb B st4.flatRun d2) (st4.neighbors (.r 3)) ⊆
        (unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2}) \ {wStarPt B, d2.y1Pt} := by
      intro y hy; rw [Finset.mem_sdiff] at hy ⊢
      refine ⟨Finset.mem_sdiff.mpr ⟨hy.1, ?_⟩, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl; exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.q 3, (mem_neighbors_iff _ _ _).mpr hwr3, by simp [canonicalEmb]⟩)
        · rintro rfl
          have htd3 : isTDef B.hOpt 3 = true := by rw [hF.1.1]; decide
          exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.t 3, (mem_neighbors_iff _ _ _).mpr (hwr4 hF.1.2.2.2.2.2), by simp [canonicalEmb, htd3]⟩)
        · rintro rfl
          obtain ⟨ws, hws1, hws2⟩ := hwr5 hF.1.2.2.2.1
          exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨ws, (mem_neighbors_iff _ _ _).mpr hws1, hws2⟩)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_⟩
        · rintro rfl
          exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.d2 0, (mem_neighbors_iff _ _ _).mpr (by rw [hasEdge_symm]; exact (P4.hgeo.hess.d2_edges.2.1 hwst4).2), by simp [canonicalEmb]⟩)
        · rintro rfl
          exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.d2 2, (mem_neighbors_iff _ _ _).mpr (by rw [hasEdge_symm]; exact P4.hgeo.hess.d2_edges.2.2.2 hy1nt), by simp [canonicalEmb]⟩)
    have hpair_sub : ({wStarPt B, d2.y1Pt} : Finset Plane) ⊆ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hy1_new.symm] at hc
    simp only [show 2 + 1 = 3 by rfl] at hle2; omega
  · rw [ite_eq_right hy1nt]; exact P4

def stage1Step (st : StripState) : StripState :=
  st.v2c.foldl (fun s1 (u, cu) =>
    s1.v2c.foldl (fun s2 (v, cv) =>
      if u != v && eisNorm2 cu cv == 1 then s2.addEdge u v else s2) s1) st

def stage2aStep (L R : Nat) (st1 : StripState) : StripState :=
  let Li : Int := Int.ofNat L; let Ri : Int := Int.ofNat R
  let s := if decide (1 ≤ L) && decide (L ≤ 5) && (L == 1 || st1.h == some (L - 1)) then
      match st1.getAtCoord (-1, 2) with | some w => st1.mergeVert (rName st1.h L) w | none => st1
    else st1
  let s := if L == 0 then
      match s.getAtCoord (0, 2) with | some w => s.mergeVert (VId.r 1) w | none => s
    else s
  let s := if decide (1 ≤ R) && decide (R ≤ 5) && !isTDef s.h R then
      match s.getAtCoord (Ri - Li, 2) with | some w => s.mergeVert (sName s.h R) w | none => s
    else s
  if decide (L ≤ 5) && decide (5 ≤ R) then
    match s.getAtCoord (5 - Li, 2) with | some w => s.mergeVert (VId.s 5) w | none => s
  else s

def stage2bStep (L R : Nat) (s : StripState) : StripState :=
  s.v2c.foldl (refreshV2cStep L R) s

def stage2cStep (L R : Nat) (s : StripState) : StripState :=
  let Li : Int := Int.ofNat L; let Ri : Int := Int.ofNat R
  match s.h, s.srAdj with
  | some h0, some sr =>
    if h0 == 2 || h0 == 3 then
      let s := if L == h0 + 1 then
          match s.getAtCoord (-1, 2) with
          | none => s
          | some w =>
            let s' := s.removeEdge w (VId.q h0)
            let extraK := ((s'.neighbors w).filter (fun u => u != VId.q (h0 + 1) && u != VId.t (h0 + 1) && u != VId.s h0)).length
            let nOcc := (eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (-1 + dr, 2 + ds)).isSome)).length
            let srC := if s'.hasEdge w (VId.s h0) then 1 else 0
            s'.setExt w (min (6 - nOcc - srC) (2 - extraK))
        else s
      let s := if R == h0 then
          match s.getAtCoord (Ri - Li, 2) with
          | none => s
          | some w =>
            let s' := s.removeEdge w (VId.q (h0 + 1))
            let extraK := ((s'.neighbors w).filter (fun u => u != VId.q h0 && u != VId.t (h0 - 1) && u != VId.r (h0 + 1))).length
            let nOcc := (eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (Ri - Li + dr, 2 + ds)).isSome)).length
            let srC := if s'.hasEdge w (VId.r (h0 + 1)) then 1 else 0
            s'.setExt w (min (6 - nOcc - srC) (2 - extraK))
        else s
      if h0 == 3 && sr && s.eL == some true && s.eR == some true && R == 3 &&
         (s.getAtCoord (3 - Li, 3)).isSome && s.hasVert (VId.r 4) then
        s.minExt (VId.r 4) 1
      else s
    else s
  | _, _ => s

def stage3Step (st2 : StripState) : StripState :=
  let st3 :=
    if st2.hasY1 then
      let s := st2.minExt (VId.s 2) 1
      match s.getAtCoord (-1, 3), s.getAtCoord (-1, 4), s.getAtCoord (0, 3) with
      | some wm13, some _, some _ => s.minExt wm13 1
      | _, _, _ => s
    else st2
  let st4 :=
    if st3.hasWstar then
      let s := st3.minExt (VId.s 2) (if st3.hasX1 then 0 else 1)
      let s :=
        match s.getAtCoord (-1, 3), s.getAtCoord (0, 3) with
        | some wm13, some _ =>
          let occM13 := (eisDirs.filter (fun (dr, ds) => (s.getAtCoord (-1 + dr, 3 + ds)).isSome)).length
          s.minExt wm13 (5 - occM13)
        | _, _ => s
      if s.hasX1 then
        let s :=
          match s.getAtCoord (-2, 4), s.getAtCoord (-1, 3) with
          | some _, some _ => s.minExt (VId.d2 0) 1
          | none, some _   => s.minExt (VId.d2 0) 2
          | _, _ => s
        if s.rigidSub == RigidSub.Y2b || s.rigidSub == RigidSub.Ztb then s.minExt (VId.t 1) 1 else s
      else s
    else st3
  if st4.hasY1nt then (st4.setExt (VId.t 3) 0).setExt (VId.r 3) 0 else st4

def stage2Step (st1 : StripState) : StripState :=
  match st1.flatRun with
  | none => st1
  | some (L, R) => stage2cStep L R (stage2bStep L R (stage2aStep L R st1))

/-- Combined Stage-2 preservation (`stage2a` + `stage2b` + `stage2c`) on `stage2Step st1`. -/
lemma refreshAll_stage2 {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st1 : StripState}
    (G1 : GeoInv B b d2 st1)
    (hl1 : ∀ u c₁ w c₂, st1.getCoord u = some c₁ → st1.getCoord w = some c₂ →
      eisNorm2 c₁ c₂ = 1 → st1.hasEdge u w = true) :
    PostMergeInv B b d2 (stage2Step st1) := by
  dsimp only [stage2Step]
  cases hfr : st1.flatRun with
  | none => exact ⟨G1, (fun L R h => by rw [hfr] at h; cases h), hl1⟩
  | some p =>
    rcases p with ⟨L, R⟩
    obtain ⟨P2a, hfr2a⟩ := refreshAll_stage2a G1 hl1 hfr
    change PostMergeInv B b d2 (stage2aStep L R st1) at P2a
    change (stage2aStep L R st1).flatRun = some (L, R) at hfr2a
    obtain ⟨P2b, hfr2b, _⟩ := refreshAll_stage2b P2a hfr2a
    change PostMergeInv B b d2 (stage2bStep L R (stage2aStep L R st1)) at P2b
    change (stage2bStep L R (stage2aStep L R st1)).flatRun = some (L, R) at hfr2b
    exact refreshAll_stage2c P2b hfr2b

lemma refreshAll_eq_stages (st : StripState) :
    st.refreshAll = stage3Step (stage2Step (stage1Step st)) := by
  unfold StripState.refreshAll
  extract_lets st1 st2 s3a st3 s4a occM s4b s4c st4
  have h1 : st1 = stage1Step st := rfl
  clear_value st1
  have h2 : st2 = stage2Step st1 := by
    cases hfr : st1.flatRun with
    | none =>
      dsimp (config := { zetaHave := false }) only [st2, stage2Step]
      rw [hfr]
    | some p =>
      rcases p with ⟨L, R⟩
      dsimp (config := { zetaHave := false }) only [st2, stage2Step]
      rw [hfr]
      dsimp (config := { zetaHave := false }) only
      extract_lets Li Ri sa sb sc sd se
      have hsd : sd = stage2aStep L R st1 := by
        unfold stage2aStep
        extract_lets sa' sb' sc'
        have ha : sa = sa' := rfl
        have hb : sb = sb' := by dsimp (config := { zetaHave := false }) only [sb, sb']; rw [ha]; rfl
        have hc : sc = sc' := by dsimp (config := { zetaHave := false }) only [sc, sc']; rw [hb]; rfl
        dsimp (config := { zetaHave := false }) only [sd]; rw [hc]; rfl
      clear_value sa sb sc sd
      have hse : se = stage2bStep L R sd := by
        dsimp (config := { zetaHave := false }) only [se, stage2bStep]
        refine congrArg (fun f => List.foldl f sd sd.v2c) ?_
        funext acc ⟨w, cw⟩
        dsimp (config := { zetaHave := false }) only [refreshV2cStep]
      clear_value se
      have h2c : (match se.h, se.srAdj with
          | some h0, some sr =>
            if h0 == 2 || h0 == 3 then
              have s := if L == h0 + 1 then
                  match se.getAtCoord (-1, 2) with
                  | none => se
                  | some w =>
                    have s' := se.removeEdge w (VId.q h0)
                    have extraK := ((s'.neighbors w).filter (fun u => u != VId.q (h0 + 1) && u != VId.t (h0 + 1) && u != VId.s h0)).length
                    have nOcc := (eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (-1 + dr, 2 + ds)).isSome)).length
                    have srC := if s'.hasEdge w (VId.s h0) then 1 else 0
                    s'.setExt w (min (6 - nOcc - srC) (2 - extraK))
                else se
              have s := if R == h0 then
                  match s.getAtCoord (Ri - Li, 2) with
                  | none => s
                  | some w =>
                    have s' := s.removeEdge w (VId.q (h0 + 1))
                    have extraK := ((s'.neighbors w).filter (fun u => u != VId.q h0 && u != VId.t (h0 - 1) && u != VId.r (h0 + 1))).length
                    have nOcc := (eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (Ri - Li + dr, 2 + ds)).isSome)).length
                    have srC := if s'.hasEdge w (VId.r (h0 + 1)) then 1 else 0
                    s'.setExt w (min (6 - nOcc - srC) (2 - extraK))
                else s
              if h0 == 3 && sr && s.eL == some true && s.eR == some true && R == 3 &&
                 (s.getAtCoord (3 - Li, 3)).isSome && s.hasVert (VId.r 4) then
                s.minExt (VId.r 4) 1
              else s
            else se
          | _, _ => se) = stage2cStep L R se := by
        unfold stage2cStep
        cases se.h <;> cases se.srAdj <;> rfl
      rw [← hsd, ← hse]
      exact h2c
  clear_value st2
  have h3a : s3a = st2.minExt (VId.s 2) 1 := rfl
  have hst3 : st3 = (if st2.hasY1 then
      let s := st2.minExt (VId.s 2) 1
      match s.getAtCoord (-1, 3), s.getAtCoord (-1, 4), s.getAtCoord (0, 3) with
      | some wm13, some _, some _ => s.minExt wm13 1
      | _, _, _ => s
    else st2) := by
    dsimp only [st3]; rw [h3a]; rfl
  clear_value s3a st3
  have hs4a : s4a = st3.minExt (VId.s 2) (if st3.hasX1 then 0 else 1) := rfl
  have hoccM : occM = (eisDirs.filter (fun (dr, ds) => (s4a.getAtCoord (-1 + dr, 3 + ds)).isSome)).length := rfl
  have hs4b : s4b = (match s4a.getAtCoord (-1, 3), s4a.getAtCoord (0, 3) with
      | some wm13, some _ =>
        let occM13 := (eisDirs.filter (fun (dr, ds) => (s4a.getAtCoord (-1 + dr, 3 + ds)).isSome)).length
        s4a.minExt wm13 (5 - occM13)
      | _, _ => s4a) := by
    dsimp only [s4b]; rw [hoccM]; cases s4a.getAtCoord (-1, 3) <;> cases s4a.getAtCoord (0, 3) <;> rfl
  clear_value occM
  have hs4c : s4c = (match s4b.getAtCoord (-2, 4), s4b.getAtCoord (-1, 3) with
      | some _, some _ => s4b.minExt (VId.d2 0) 1
      | none, some _   => s4b.minExt (VId.d2 0) 2
      | _, _ => s4b) := rfl
  have hst4 : st4 = (if st3.hasWstar then
      let s := st3.minExt (VId.s 2) (if st3.hasX1 then 0 else 1)
      let s := match s.getAtCoord (-1, 3), s.getAtCoord (0, 3) with
        | some wm13, some _ =>
          let occM13 := (eisDirs.filter (fun (dr, ds) => (s.getAtCoord (-1 + dr, 3 + ds)).isSome)).length
          s.minExt wm13 (5 - occM13)
        | _, _ => s
      if s.hasX1 then
        let s := match s.getAtCoord (-2, 4), s.getAtCoord (-1, 3) with
          | some _, some _ => s.minExt (VId.d2 0) 1
          | none, some _   => s.minExt (VId.d2 0) 2
          | _, _ => s
        if s.rigidSub == RigidSub.Y2b || s.rigidSub == RigidSub.Ztb then s.minExt (VId.t 1) 1 else s
      else s
    else st3) := by
    dsimp only [st4]; rw [hs4c, hs4b, hs4a]
  clear_value s4a s4b s4c st4
  rw [← h1, ← h2]
  dsimp only [stage3Step]
  rw [hst4, hst3]

/-- **Master `refreshAll` Soundness Theorem (`GeoInv → PostMergeInv`):**
Starting from ANY pre-merge state satisfying `GeoInv B b d2 st`, `st.refreshAll` satisfies the full
post-merge invariant `PostMergeInv B b d2 st.refreshAll`! -/
theorem refreshAll_sound {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st) :
    PostMergeInv B b d2 st.refreshAll := by
  rw [refreshAll_eq_stages st]
  obtain ⟨G1, _, _, _, hl1⟩ := refreshAll_stage1 G
  change GeoInv B b d2 (stage1Step st) at G1
  change ∀ u c₁ w c₂, (stage1Step st).getCoord u = some c₁ → (stage1Step st).getCoord w = some c₂ →
    eisNorm2 c₁ c₂ = 1 → (stage1Step st).hasEdge u w = true at hl1
  have P2 : PostMergeInv B b d2 (stage2Step (stage1Step st)) := refreshAll_stage2 G1 hl1
  exact refreshAll_stage3 P2

end Erdos1066.Lower5_19.Preservation

