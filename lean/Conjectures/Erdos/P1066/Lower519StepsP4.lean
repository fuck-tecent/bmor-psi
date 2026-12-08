import Conjectures.Erdos.P1066.Lower519Preservation
import Conjectures.Erdos.P1066.Lower519StepsP3


section

/-!
# Pillar III (Part 3b): Soundness of `initState`, `commitLatticeStep`, `applyD2Step`, & Trace Replay

This module establishes the step-level geometric preservation theorems on `ExistsPostMergeInv`:
1. **Section 1 (`BasicInv` & Atomic Mutator Calculus):** Combinatorial invariants (`Nodup`,
   subset, irreflexivity, `ext`/`v2c` keys) preserved across every atomic `StripState` mutator.
2. **Section 2 (`initState_sound`):** Proves that for any valid `(b, z, fr)` matching `BucketHyp B b`
   and `hrigid`, `StripState.initState b z fr = some st0` satisfies `ExistsPostMergeInv B b st0`
   (building `GeoInv` on the pre-refresh state and invoking `refreshAll_sound`).
3. **Section 3 (`commitLatticeStep_sound`):** Combines `tight_six_forces_eisenstein_sites`
   (`Lower5_19_Soundness.lean`) with single-site `geoInv_addLatSite` and `refreshAll_sound` to prove
   Phase-A + Phase-B soundness for arbitrary batches of `lattice_force` steps.
4. **Section 4 (`applyD2Step_sound`):** Proves existential preservation `∃ d2', PostMergeInv B b d2' st'`
   for all four Lemma D2 steps (`.d2Y1`, `.d2Wstar`, `.d2X1`, `.d2Z`), including automatic
   fresh-flag proofs (`hasY1 = false`, `hasWstar = false`), angle enclosures, and `d2StepGuard`.
5. **Section 5 (`checkRoundWF`, `verifyLeafWF`, & `leaf_wf_contradiction`):** Connects
   `verifyLeafWF b leaf = true ∧ verifyLeaf b leaf = true` via round-by-round induction to `False`
   using `DetailedSoundModel.detailed_final_contradiction` and `M.hmin_openNb`.
-/

namespace Erdos1066.Lower5_19.Steps

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.Intervals
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower5_19.StripBreak
open Erdos1066.Lower5_19.ClassI
open Erdos1066.Lower5_19.ClassII
open Erdos1066.Lower5_19.LatticeFlank
open Erdos1066.Lower5_19.Invariant
open Erdos1066.Lower5_19.Preservation

set_option maxHeartbeats 4000000 in
/-- **Master Lemma D2 Step Soundness Theorem (`applyD2Step_sound`):**
Every guarded D2 forcing step (`.d2Y1`, `.d2Wstar`, `.d2X1`, `.d2Z`) preserves `ExistsPostMergeInv B b`! -/
theorem applyD2Step_sound {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st st' : StripState} (P : PostMergeInv B b d2 st)
    {step : TraceStep}
    (hguard : (match step with
      | .d2Z _ true _ _ _ _ => (st.getAtCoord (0, 3)).isSome
      | .d2X1 _ _ _ => st.rigidSub != .Znt
      | _ => true) = true)
    (happ : st.applyD2Step step = some st') :
    ExistsPostMergeInv B b st' := by
  classical
  have G := P.hgeo
  cases step with
  | lattice _ _ _ _ _ => simp [StripState.applyD2Step] at happ
  | d2Y1 rd wS wN =>
    dsimp only [StripState.applyD2Step] at happ
    split_ifs at happ with hc
    injection happ with hst'_eq; subst hst'_eq
    simp only [Bool.and_eq_true, beq_iff_eq, rigidSub_beq_iff] at hc
    rcases hc with ⟨⟨⟨hrigY1, hLm_some⟩, hext_r3⟩, hchk⟩
    have hrig_ne : st.rigidSub ≠ .none := by rw [hrigY1]; decide
    obtain ⟨hF, hh2, hsr, heL, heR, ⟨R, hR5, hR7, hfr3⟩, hr3_v, hs2_v, hr3_c, hr3_cov, _⟩ :=
      postMerge_rigid_base_cov P hrig_ne
    have hws_f : st.hasWstar = false := by cases h : st.hasWstar; rfl; have := G.hstruct.d2_flags_ok.2.1 h; rw [hrigY1] at this; simp at this
    have hx1_f : st.hasX1 = false := by cases h : st.hasX1; rfl; have := (G.hstruct.d2_flags_ok.2.2.1 h).1; rw [hws_f] at this; cases this
    have hy1nt_f : st.hasY1nt = false := by cases h : st.hasY1nt; rfl; have := (G.hstruct.d2_flags_ok.2.2.2.1 h).1; rw [hws_f] at this; cases this
    obtain ⟨L', R', hfr', hLm_v, hLm_c, hLm_mem'⟩ := geoInv_atCoord_ge3 G (c := (-1, 3)) (by omega) hLm_some
    rw [hfr3] at hfr'; injection hfr' with hp; injection hp with hL3 _; subst hL3
    have hLm_mem : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ M.X := hLm_mem'
    have hLm_edge : st.hasEdge (.r 3) (.lat (-1) 3) = true :=
      P.hlattice_nb (.r 3) (-1, 2) (.lat (-1) 3) (-1, 3) hr3_c hLm_c (by decide)
    have hLm_cov : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3)) :=
      (mem_embedVOf ..).mpr ⟨.lat (-1) 3, (mem_neighbors_iff st _ _).mpr hLm_edge, by rw [hfr3]; simp [canonicalEmb]⟩
    -- Extract the forced neighbor `y ∈ M.extSet (.r 3)` via `detailed_force_exact_cover`
    have hforce := P.toDetailedSoundModel.detailed_force_exact_cover M.hmin_openNb hchk
    have hext_eq := postMerge_extSet_eq_base P (u := .r 3) (x := B.rPt 3)
      (fun h => VId.noConfusion h) (fun h => VId.noConfusion h) (by simp [canonicalEmb])
    have hext_card : (unitNbs M.X (B.rPt 3) \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3))).card = 1 := by
      rw [← hext_eq, hforce.2.2.2.1, hext_r3]
    obtain ⟨y, hy_mem_ext⟩ := Finset.card_pos.mp (by omega : 0 < (unitNbs M.X (B.rPt 3) \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3))).card)
    have hy_sdiff : y ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2, latPt (B.pPt 3) (B.eVec 3) (-1, 3)} := by
      rw [Finset.mem_sdiff] at hy_mem_ext ⊢
      refine ⟨hy_mem_ext.1, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hy_mem_ext.2 (h ▸ hr3_cov (by simp)),
        fun h => hy_mem_ext.2 (h ▸ hr3_cov (by simp)),
        fun h => hy_mem_ext.2 (h ▸ hr3_cov (by simp)),
        fun h => hy_mem_ext.2 (h ▸ hLm_cov)⟩
    -- Automatic `st.hasY1 = false`! (If `true`, `Lm13`, `d2.yPt`, and `y` would give 3 points in `unitNbs r_3 \ {q_3, t_3, s_2}`, contradicting `≤ 2`!)
    have hy1_f : st.hasY1 = false := by
      cases hy1_t : st.hasY1
      · rfl
      · exfalso
        have hy_old := G.hd2.hy1_ok hy1_t
        have hed := (hasEdge_symm st _ _).trans (G.hess.d2_edges.1 hy1_t).1
        have hy_old_cov : d2.yPt ∈ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3)) :=
          (mem_embedVOf ..).mpr ⟨.d2 3, (mem_neighbors_iff st _ _).mpr hed, by simp [canonicalEmb]⟩
        have hy_ne_old : y ≠ d2.yPt := fun h => (Finset.mem_sdiff.mp hy_mem_ext).2 (h ▸ hy_old_cov)
        have hLm_nb_r3 : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} := by
          have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
          have hdist_Lm : dist (B.rPt 3) (latPt (B.pPt 3) (B.eVec 3) (-1, 3)) = 1 := by
            have hr3_lat := (rigid_h2_pin_tau3 B hF.1).2.1
            rw [hr3_lat, dist_latPt_eq_one_iff (B.pPt 3) he3]; decide
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hLm_mem, hdist_Lm⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          have hfr34 : IsFlatRun B 3 4 := ⟨by omega, by omega, fun j hj1 hj2 => by have hj : j = 4 := (by omega); rw [hj]; exact hF.1.2.2.1⟩
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have hq3 := isFlatRun_qPt_eq_latPt B hfr34 (k := 3) (by omega) (by omega)
            rw [hq3] at h; have heq := latPt_inj he3 h; injection heq with _ h2; cases h2
          · have ht3 := isFlatRun_tPt_eq_latPt B hfr34 (k := 3) (by omega) (by omega)
            rw [ht3] at h; have heq := latPt_inj he3 h; injection heq with _ h2; cases h2
          · obtain ⟨_, _, _, _, _, _, _, _, _, hs2, _, _⟩ := rigid_h2_core_coords B hF.1
            have := congrArg (toFrame (B.pPt 3) (B.eVec 3)) h
            rw [toFrame_latPt_eq_rLat, hs2] at this
            have hd : 1 < dist rS2 (rLat (-1) 3) := dist_rS2_rLm13_gt_one
            rw [this, dist_self] at hd; linarith
        have hy_old_ne_Lm : d2.yPt ≠ latPt (B.pPt 3) (B.eVec 3) (-1, 3) := by
          have h := (Finset.mem_sdiff.mp hy_old.2.1).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h.2.2.2
        have hy_ne_Lm : y ≠ latPt (B.pPt 3) (B.eVec 3) (-1, 3) := by
          have h := (Finset.mem_sdiff.mp hy_sdiff).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h.2.2.2
        have hsub3 : ({y, d2.yPt, latPt (B.pPt 3) (B.eVec 3) (-1, 3)} : Finset Plane) ⊆
            unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy_sdiff).1, fun hm => (Finset.mem_sdiff.mp hy_sdiff).2 (by simp at hm ⊢; tauto)⟩
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy_old.2.1).1, fun hm => (Finset.mem_sdiff.mp hy_old.2.1).2 (by simp at hm ⊢; tauto)⟩
          · exact hLm_nb_r3
        have hcard3 : ({y, d2.yPt, latPt (B.pPt 3) (B.eVec 3) (-1, 3)} : Finset Plane).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hy_ne_old, hy_ne_Lm]), Finset.card_pair hy_old_ne_Lm]
        have hle2 : (unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2}).card ≤ 2 :=
          lemma_3_2_rhp1_ext_le_two B (Or.inl rfl) hF.1.1
        have := Finset.card_le_card hsub3; omega
    -- Enclose angle `αy` via `d2_y_angle_enclosure` and deduce `dist y s_2 ≠ 1` (since `wStarPt B ∉ M.X`)
    obtain ⟨αy, hα_lo, hα_hi, hα_iv, hy_f, hy_s2_iff⟩ := d2_y_angle_enclosure B hF.1 hLm_mem hy_sdiff
    have hy_memX : y ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy_sdiff).1).1
    have hy_ns2 : dist y (B.sPt 2) ≠ 1 := fun hd =>
      G.hb.hD2_Y1 (G.hspec.2.2.2.2.2.symm.trans hrigY1) (hy_s2_iff.mp hd ▸ hy_memX)
    have hnot_d23 : st.hasVert (.d2 3) = false := by
      cases hv : st.hasVert (.d2 3); rfl; have := G.hstruct.valid_vid (.d2 3) hv; simp [ValidVId, hy1_f] at this
    -- Build `GeoInv B b d2' s4` (before `refreshAll`) with `d2' := { d2 with yPt := y }`
    set d2' : ActiveD2Pts := { d2 with yPt := y }
    set s0 : StripState := { st with hasY1 := true }
    set s1 := s0.addVert (.d2 3) 4
    set s2 := s1.addEdge (.d2 3) (.r 3)
    set s3 := s2.addEdge (.d2 3) (.lat (-1) 3)
    set s4 := s3.addSel (.d2 3)
    rcases addVert_fields s0 (.d2 3) 4 with ⟨hf1_h, hf1_z, hf1_fr, hf1_sr, hf1_eL, hf1_eR, hf1_rig,
      hf1_y1, hf1_ws, hf1_x1, hf1_ynt, hf1_sel, hf1_edg, hf1_v2c⟩
    rcases addEdge_fields s1 (.d2 3) (.r 3) with ⟨hf2_h, hf2_z, hf2_fr, hf2_sr, hf2_eL, hf2_eR, hf2_rig,
      hf2_y1, hf2_ws, hf2_x1, hf2_ynt, hf2_v, hf2_sel, hf2_ext, hf2_v2c⟩
    rcases addEdge_fields s2 (.d2 3) (.lat (-1) 3) with ⟨hf3_h, hf3_z, hf3_fr, hf3_sr, hf3_eL, hf3_eR, hf3_rig,
      hf3_y1, hf3_ws, hf3_x1, hf3_ynt, hf3_v, hf3_sel, hf3_ext, hf3_v2c⟩
    rcases addSel_fields s3 (.d2 3) with ⟨hf4_h, hf4_z, hf4_fr, hf4_sr, hf4_eL, hf4_eR, hf4_rig,
      hf4_y1, hf4_ws, hf4_x1, hf4_ynt, hf4_v, hf4_edg, hf4_ext, hf4_v2c⟩
    let hB0 := StructInv.toBasic G.hstruct
    have hs0_B : BasicInv s0 := ⟨hB0.verts_nodup, hB0.sel_nodup, hB0.sel_sub, hB0.edges_sub, hB0.edges_irrefl,
      hB0.ext_nodup, hB0.ext_keys, hB0.v2c_nodup_fst, hB0.v2c_nodup_snd, hB0.v2c_sub⟩
    have hs1_v_d3 : s1.hasVert (.d2 3) = true := (hasVert_addVert s0 (.d2 3) 4 (.d2 3)).mpr (Or.inl rfl)
    have hs1_v_r3 : s1.hasVert (.r 3) = true := (hasVert_addVert s0 (.d2 3) 4 (.r 3)).mpr (Or.inr hr3_v)
    have hs1_v_Lm : s1.hasVert (.lat (-1) 3) = true := (hasVert_addVert s0 (.d2 3) 4 (.lat (-1) 3)).mpr (Or.inr hLm_v)
    have hs2_v_eq : s2.verts = s1.verts := hf2_v
    have hs3_v_eq : s3.verts = s1.verts := hf3_v.trans hf2_v
    have hs4_v_eq : s4.verts = s1.verts := hf4_v.trans hs3_v_eq
    have hs4_ext_eq : s4.ext = s1.ext := hf4_ext.trans (hf3_ext.trans hf2_ext)
    have hs3_sel_eq : s3.sel = st.sel := hf3_sel.trans (hf2_sel.trans hf1_sel)
    have hs4_v2c_eq : s4.v2c = st.v2c := hf4_v2c.trans (hf3_v2c.trans (hf2_v2c.trans hf1_v2c))
    have hs1_edg_eq : s1.edges = st.edges := hf1_edg
    have hs4_edg_eq : s4.edges = s3.edges := hf4_edg
    have hB1 : BasicInv s1 := basicInv_addVert hs0_B (.d2 3) 4
    have hB2 : BasicInv s2 := basicInv_addEdge hB1 hs1_v_d3 hs1_v_r3
    have hB3 : BasicInv s3 := basicInv_addEdge hB2 (by simpa only [StripState.hasVert, hs2_v_eq] using hs1_v_d3)
      (by simpa only [StripState.hasVert, hs2_v_eq] using hs1_v_Lm)
    have hB4 : BasicInv s4 := basicInv_addSel hB3 (by simpa only [StripState.hasVert, hs3_v_eq] using hs1_v_d3)
    have hm4 : s4.h = st.h ∧ s4.z = st.z ∧ s4.flatRun = st.flatRun ∧ s4.srAdj = st.srAdj ∧
        s4.eL = st.eL ∧ s4.eR = st.eR ∧ s4.rigidSub = st.rigidSub ∧
        s4.hasY1 = true ∧ s4.hasWstar = false ∧ s4.hasX1 = false ∧ s4.hasY1nt = false ∧
        s4.v2c = st.v2c :=
      ⟨hf4_h.trans (hf3_h.trans (hf2_h.trans hf1_h)),
       hf4_z.trans (hf3_z.trans (hf2_z.trans hf1_z)),
       hf4_fr.trans (hf3_fr.trans (hf2_fr.trans hf1_fr)),
       hf4_sr.trans (hf3_sr.trans (hf2_sr.trans hf1_sr)),
       hf4_eL.trans (hf3_eL.trans (hf2_eL.trans hf1_eL)),
       hf4_eR.trans (hf3_eR.trans (hf2_eR.trans hf1_eR)),
       hf4_rig.trans (hf3_rig.trans (hf2_rig.trans hf1_rig)),
       hf4_y1.trans (hf3_y1.trans (hf2_y1.trans hf1_y1)),
       hf4_ws.trans (hf3_ws.trans (hf2_ws.trans (hf1_ws.trans hws_f))),
       hf4_x1.trans (hf3_x1.trans (hf2_x1.trans (hf1_x1.trans hx1_f))),
       hf4_ynt.trans (hf3_ynt.trans (hf2_ynt.trans (hf1_ynt.trans hy1nt_f))),
       hs4_v2c_eq⟩
    have hs4_hv : ∀ u, s4.hasVert u = true ↔ u = .d2 3 ∨ st.hasVert u = true := fun u => by
      have : s4.hasVert u = s1.hasVert u := by simp only [StripState.hasVert, hs4_v_eq]
      rw [this, hasVert_addVert]; rfl
    have hs4_sel : ∀ u, s4.isSel u = true ↔ u = .d2 3 ∨ st.isSel u = true := fun u => by
      rw [isSel_addSel]; simp only [StripState.isSel, hs3_sel_eq]
    have hs4_he : ∀ u v, s4.hasEdge u v = true ↔
        ((u = .d2 3 ∧ v = .lat (-1) 3) ∨ (u = .lat (-1) 3 ∧ v = .d2 3)) ∨
        ((u = .d2 3 ∧ v = .r 3) ∨ (u = .r 3 ∧ v = .d2 3)) ∨
        st.hasEdge u v = true := fun u v => by
      have : s4.hasEdge u v = s3.hasEdge u v := by simp only [StripState.hasEdge, hs4_edg_eq]
      rw [this, hasEdge_addEdge, hasEdge_addEdge]
      have h1e : s1.hasEdge u v = st.hasEdge u v := by simp only [StripState.hasEdge, hs1_edg_eq]
      rw [h1e]
      constructor
      · rintro (⟨_, hp⟩ | ⟨_, hp⟩ | h0); exact Or.inl hp; exact Or.inr (Or.inl hp); exact Or.inr (Or.inr h0)
      · rintro (hp | hp | h0)
        · exact Or.inl ⟨fun h => VId.noConfusion h, hp⟩
        · exact Or.inr (Or.inl ⟨fun h => VId.noConfusion h, hp⟩)
        · exact Or.inr (Or.inr h0)
    have hs4_he_mono : ∀ u v, st.hasEdge u v = true → s4.hasEdge u v = true := fun u v h =>
      (hs4_he u v).mpr (Or.inr (Or.inr h))
    have hs4_ge : ∀ u, s4.hasVert u = true → s4.getExt u = if u = .d2 3 then 4 else st.getExt u := fun u hu => by
      have hu1 : s1.hasVert u = true := by simpa only [StripState.hasVert, hs4_v_eq] using hu
      have hge1 : s4.getExt u = s1.getExt u := by simp only [StripState.getExt, hs4_ext_eq]
      rw [hge1, getExt_addVert hs0_B.ext_nodup hs0_B.ext_keys (.d2 3) 4 u hu1]
      by_cases hu3 : u = .d2 3
      · rw [ite_eq_left hu3, ite_eq_left hu3, ite_eq_right (by show ¬st.hasVert (.d2 3) = true; rw [hnot_d23]; decide)]
      · rw [ite_eq_right hu3, ite_eq_right hu3]; rfl
    have hs4_gc : ∀ w, s4.getCoord w = st.getCoord w := fun w => by simp only [StripState.getCoord, hs4_v2c_eq]
    have hs4_ga : ∀ c, s4.getAtCoord c = st.getAtCoord c := fun c => by simp only [StripState.getAtCoord, hs4_v2c_eq]
    have hemb_old : ∀ u, st.hasVert u = true → canonicalEmb B st.flatRun d2' u = canonicalEmb B st.flatRun d2 u :=
      fun u hu => canonicalEmb_eq_of_d2_unused (d2 := d2) (d2' := d2') G (fun _ => rfl) (fun _ => rfl) (fun h => (by cases hy1_f.symm.trans h)) hu
    have hStruct4 : StructInv s4 := by
      refine ⟨hB4.verts_nodup, hB4.sel_nodup, hB4.sel_sub, hB4.edges_sub, hB4.edges_irrefl,
        hB4.ext_nodup, hB4.ext_keys, hB4.v2c_nodup_fst, hB4.v2c_nodup_snd, hB4.v2c_sub,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r s hv; rcases (hs4_hv (.lat r s)).mp hv with h | hv0; cases h; rw [hs4_gc]; exact G.hstruct.lat_in_v2c r s hv0
      · intro r s hv; rcases (hs4_hv (.lat r s)).mp hv with h | hv0; cases h
        obtain ⟨d, hd, hs⟩ := G.hstruct.lat_has_occ r s hv0; exact ⟨d, hd, by rw [hs4_ga]; exact hs⟩
      · intro u hu
        rcases (hs4_hv u).mp hu with rfl | hu0
        · exact hm4.2.2.2.2.2.2.2.1
        · have hv0 := G.hstruct.valid_vid u hu0
          cases u with
          | d2 k =>
            cases k with
            | zero => simp [ValidVId, hws_f] at hv0
            | succ k' => cases k' with
              | zero => simp [ValidVId, hx1_f] at hv0
              | succ k'' => cases k'' with
                | zero => simp [ValidVId, hy1nt_f] at hv0
                | succ k''' => cases k''' with
                  | zero => simp [ValidVId, hy1_f] at hv0
                  | succ _ => exact hv0
          | _ => simp only [ValidVId, allowedS2Bool, hm4.1, hm4.2.2.1, hm4.2.2.2.2.2.2.1] at hv0 ⊢; exact hv0
      · intro u hu
        rcases (hs4_sel u).mp hu with rfl | hu0
        · exact ⟨fun h => VId.noConfusion h, fun h => VId.noConfusion h, fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
        · have hsv := G.hstruct.sel_valid u hu0
          exact ⟨hsv.1, hsv.2.1, fun i hi => by rw [hm4.1]; exact hsv.2.2.1 i hi, fun i hi => by rw [hm4.1]; exact hsv.2.2.2 i hi⟩
      · intro w c hm hnl; rw [hs4_v2c_eq] at hm
        obtain ⟨L', R', hfr', hLR', hR7', hok⟩ := G.hstruct.v2c_base w c hm hnl
        refine ⟨L', R', hm4.2.2.1.trans hfr', hLR', hR7', ?_⟩
        cases w <;> simp only [hm4.1, hm4.2.2.2.2.1, hm4.2.2.2.2.2.1] at hok ⊢ <;> exact hok
      · intro r s c hm; rw [hs4_v2c_eq] at hm; exact G.hstruct.v2c_lat_self r s c hm
      · exact ⟨fun _ => hm4.2.2.2.2.2.2.1.trans hrigY1,
          fun h => (by cases hm4.2.2.2.2.2.2.2.2.1.symm.trans h),
          fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.1.symm.trans h),
          fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h),
          fun hr => let ⟨R', h5, h7, hf'⟩ := G.hstruct.d2_flags_ok.2.2.2.2 (hm4.2.2.2.2.2.2.1 ▸ hr)
            ⟨R', h5, h7, hm4.2.2.1.trans hf'⟩⟩
      · have hbp := G.hstruct.base_present
        exact ⟨fun k h1 h8 => (hs4_hv _).mpr (Or.inr (hbp.1 k h1 h8)),
          fun j hj => (hs4_hv _).mpr (Or.inr (hbp.2.1 j hj)),
          fun i htd => (hs4_hv _).mpr (Or.inr (hbp.2.2.1 i (hm4.1 ▸ htd))),
          fun h0 hh' h23 => ⟨fun L' R' hfr' hR => (hs4_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm4.1 ▸ hh') h23).1 L' R' (hm4.2.2.1 ▸ hfr') hR)),
            fun L' R' hfr' hL => (hs4_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm4.1 ▸ hh') h23).2 L' R' (hm4.2.2.1 ▸ hfr') hL))⟩,
          fun hr => let ⟨h1, h2⟩ := hbp.2.2.2.2 (hm4.2.2.2.2.2.2.1 ▸ hr)
            ⟨by rw [hs4_gc]; exact h1, (hs4_hv _).mpr (Or.inr h2)⟩⟩
      · intro L' R' hfr'
        have hfp := G.hstruct.flat_v2c_present L' R' (hm4.2.2.1 ▸ hfr')
        exact ⟨fun k h1 h2 => by rw [hs4_gc]; exact hfp.1 k h1 h2,
          fun j h1 h2 => by rw [hs4_gc]; exact hfp.2.1 j h1 h2,
          fun i htd h1 h2 => by rw [hs4_gc]; exact hfp.2.2 i (hm4.1 ▸ htd) h1 h2⟩
      · intro u i huv huRS hnone
        rcases (hs4_he u (.t i)).mp huv with (⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩) | h0
        · cases h
        · cases h
        · cases h
        · cases h
        · exact G.hstruct.rs_t_edge_ok u i h0 huRS (by rwa [← hs4_gc])
    have hGeo4 : GeoInv B b d2' s4 := by
      refine ⟨G.hb, hStruct4,
        ⟨hm4.1.trans G.hspec.1, hm4.2.1.trans G.hspec.2.1, hm4.2.2.2.1.trans G.hspec.2.2.1,
         hm4.2.2.2.2.1.trans G.hspec.2.2.2.1, hm4.2.2.2.2.2.1.trans G.hspec.2.2.2.2.1,
         hm4.2.2.2.2.2.2.1.trans G.hspec.2.2.2.2.2⟩,
        fun L' R' hfr' => G.hfr L' R' (hm4.2.2.1 ▸ hfr'),
        ⟨fun h => (by cases hm4.2.2.2.2.2.2.2.2.1.symm.trans h),
         fun _ => ⟨hLm_mem, hy_sdiff, hy_ns2, ⟨αy, hα_lo, hα_hi, hα_iv, hy_f⟩⟩,
         fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.1.symm.trans h),
         fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h)⟩,
        ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases (hs4_hv u).mp hu with rfl | hu0
        · exact ⟨y, hy_memX, by simp [d2', canonicalEmb]⟩
        · rw [hm4.2.2.1, hemb_old u hu0]; exact G.verts_mem u hu0
      · intro u v huv
        rcases (hs4_he u v).mp huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h0
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
        · exact Or.inl ⟨y, B.rPt 3, by simp [d2', canonicalEmb], by simp [canonicalEmb],
            by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy_sdiff).1).2⟩
        · exact Or.inl ⟨B.rPt 3, y, by simp [canonicalEmb], by simp [d2', canonicalEmb],
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy_sdiff).1).2⟩
        · have hu_v0 : st.hasVert u = true := by
            obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hasEdge_iff st u v).mp h0
            exact (G.hstruct.edges_sub e he).1; exact (G.hstruct.edges_sub e he).2
          have hv_v0 : st.hasVert v = true := by
            obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hasEdge_iff st u v).mp h0
            exact (G.hstruct.edges_sub e he).2; exact (G.hstruct.edges_sub e he).1
          rcases G.edge_spec u v h0 with ⟨x1, x2, hx1, hx2, hd⟩ | hsp
          · exact Or.inl ⟨x1, x2, by rw [hm4.2.2.1, hemb_old u hu_v0]; exact hx1,
              by rw [hm4.2.2.1, hemb_old v hv_v0]; exact hx2, hd⟩
          · right
            have lift : ∀ (a b : VId), st.hasVert a = true →
                ((a = .p (-1) ∧ b = .q 0) ∨
                 (∃ i, b = .t i ∧ isTDef st.h i = true ∧ (canonicalEmb B st.flatRun d2 a = some (B.rPt i) ∨ canonicalEmb B st.flatRun d2 a = some (B.sPt (i + 1)))) ∨
                 (∃ L' R' cw k, st.flatRun = some (L', R') ∧ isLat a = true ∧ st.getCoord a = some cw ∧ b = .q k ∧
                   ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                    (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
                 (a = .d2 1 ∧ b = .t 1) ∨ (a = .d2 3 ∧ b = .lat (-1) 3)) →
                ((a = .p (-1) ∧ b = .q 0) ∨
                 (∃ i, b = .t i ∧ isTDef s4.h i = true ∧ (canonicalEmb B s4.flatRun d2' a = some (B.rPt i) ∨ canonicalEmb B s4.flatRun d2' a = some (B.sPt (i + 1)))) ∨
                 (∃ L' R' cw k, s4.flatRun = some (L', R') ∧ isLat a = true ∧ s4.getCoord a = some cw ∧ b = .q k ∧
                   ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                    (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
                 (a = .d2 1 ∧ b = .t 1) ∨ (a = .d2 3 ∧ b = .lat (-1) 3)) := by
              intro a b ha h1'
              rcases h1' with h1' | ⟨i, h1', h2', h3'⟩ | ⟨L', R', cw, k, h1', h2', h3', h4', h5'⟩ | h1' | h1'
              · exact Or.inl h1'
              · exact Or.inr (Or.inl ⟨i, h1', by rw [hm4.1]; exact h2', by rw [hm4.2.2.1, hemb_old a ha]; exact h3'⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨L', R', cw, k, hm4.2.2.1.trans h1', h2', (hs4_gc a).trans h3', h4', h5'⟩))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h1')))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h1')))
            exact hsp.elim (fun h1' => Or.inl (lift u v hu_v0 h1')) (fun h1' => Or.inr (lift v u hv_v0 h1'))
      · intro u x husel huemb
        have huv := hB4.sel_sub u husel
        rw [hs4_ge u huv]
        rcases (hs4_sel u).mp husel with rfl | husel0
        · rw [ite_eq_left rfl]
          have hx : x = y := by simp [d2', canonicalEmb] at huemb; exact huemb.symm
          subst x
          have hsub : unitNbs M.X y \ embedVOf (canonicalEmb B s4.flatRun d2') (s4.neighbors (.d2 3)) ⊆
              unitNbs M.X y \ {B.rPt 3, latPt (B.pPt 3) (B.eVec 3) (-1, 3)} := by
            refine Finset.sdiff_subset_sdiff (Finset.Subset.refl _) fun w hw => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rw [mem_embedVOf]
            rcases hw with rfl | rfl
            · exact ⟨.r 3, (mem_neighbors_iff s4 _ _).mpr ((hs4_he _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))), by simp [canonicalEmb]⟩
            · exact ⟨.lat (-1) 3, (mem_neighbors_iff s4 _ _).mpr ((hs4_he _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))),
                by rw [hm4.2.2.1, hfr3]; simp [canonicalEmb]⟩
          exact (Finset.card_le_card hsub).trans (d2Y1_init_ext_le_four B hF.1 hLm_mem hy_sdiff)
        · have huv0 := G.hstruct.sel_sub u husel0
          have hne : u ≠ .d2 3 := fun h => by rw [h, hnot_d23] at huv0; cases huv0
          rw [ite_eq_right hne]
          have hsub : unitNbs M.X x \ embedVOf (canonicalEmb B s4.flatRun d2') (s4.neighbors u) ⊆
              unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors u) := by
            refine Finset.sdiff_subset_sdiff (Finset.Subset.refl _) fun w hw => ?_
            rw [mem_embedVOf] at hw ⊢
            obtain ⟨z, hz, hze⟩ := hw
            have hz_v0 : st.hasVert z = true := edge_snd_hasVert (StructInv.toBasic G.hstruct) ((mem_neighbors_iff st u z).mp hz)
            exact ⟨z, (mem_neighbors_iff s4 u z).mpr (hs4_he_mono u z ((mem_neighbors_iff st u z).mp hz)),
              by rw [hm4.2.2.1, hemb_old z hz_v0]; exact hze⟩
          exact (Finset.card_le_card hsub).trans (G.ext_bound u x husel0 (by rw [← hemb_old u huv0, ← hm4.2.2.1]; exact huemb))
      · have he := G.hess
        refine ⟨fun i h1 h5 => ?_, ?_, fun i htd => ?_, fun h0 hh' h23 => ?_, ?_⟩
        · have hq := he.q_nbs i h1 h5
          have hve : ∀ w, st.hasEdge (.q i) w = true → st.hasVert w = true := fun w hw => edge_snd_hasVert (StructInv.toBasic G.hstruct) hw
          exact ⟨hs4_he_mono _ _ hq.1, hs4_he_mono _ _ hq.2.1,
            fun hz => hs4_he_mono _ _ (hq.2.2.1 (hm4.2.1 ▸ hz)),
            fun hz => hs4_he_mono _ _ (hq.2.2.2.1 (hm4.2.1 ▸ hz)),
            (let ⟨ws, e1, e2⟩ := hq.2.2.2.2.1; ⟨ws, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1, hemb_old ws (hve ws e1)]; exact e2)⟩),
            (let ⟨wr, e1, e2⟩ := hq.2.2.2.2.2; ⟨wr, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1, hemb_old wr (hve wr e1)]; exact e2)⟩)⟩
        · have hq6 := he.q6_nbs
          exact ⟨hs4_he_mono _ _ hq6.1, hs4_he_mono _ _ hq6.2.1,
            fun hz => hs4_he_mono _ _ (hq6.2.2.1 (hm4.2.1 ▸ hz)),
            fun hz => hs4_he_mono _ _ (hq6.2.2.2 (hm4.2.1 ▸ hz))⟩
        · have ht := he.t_nbs i (hm4.1 ▸ htd)
          have hve : ∀ w, st.hasEdge (.t i) w = true → st.hasVert w = true := fun w hw => edge_snd_hasVert (StructInv.toBasic G.hstruct) hw
          exact ⟨hs4_he_mono _ _ ht.1, hs4_he_mono _ _ ht.2.1,
            fun hd => (let ⟨wr, h1, h2⟩ := ht.2.2.1 hd; ⟨wr, hs4_he_mono _ _ h1, (by rw [hm4.2.2.1, hemb_old wr (hve wr h1)]; exact h2)⟩),
            fun hd => (let ⟨ws, h1, h2⟩ := ht.2.2.2 hd; ⟨ws, hs4_he_mono _ _ h1, (by rw [hm4.2.2.1, hemb_old ws (hve ws h1)]; exact h2)⟩)⟩
        · have hb' := he.brk_nbs h0 (hm4.1 ▸ hh') h23
          refine ⟨?_, ?_⟩
          · obtain ⟨ws, h1, h2, h3, h4, h5⟩ := hb'.1
            exact ⟨ws, (hs4_hv _).mpr (Or.inr h1), (by rw [hm4.2.2.1, hemb_old ws h1]; exact h2), hs4_he_mono _ _ h3,
              fun hd => hs4_he_mono _ _ (h4 hd),
              fun hd => (let ⟨wr, e1, e2⟩ := h5 hd
                have hwr_v : st.hasVert wr = true := edge_snd_hasVert (StructInv.toBasic G.hstruct) e1
                ⟨wr, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1, hemb_old wr hwr_v]; exact e2)⟩)⟩
          · obtain ⟨wr, h1, h2, h3, h4, h5⟩ := hb'.2
            exact ⟨wr, (hs4_hv _).mpr (Or.inr h1), (by rw [hm4.2.2.1, hemb_old wr h1]; exact h2), hs4_he_mono _ _ h3,
              fun hd => hs4_he_mono _ _ (h4 hd),
              fun hd => (let ⟨ws, e1, e2⟩ := h5 hd
                have hws_v : st.hasVert ws = true := edge_snd_hasVert (StructInv.toBasic G.hstruct) e1
                ⟨ws, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1, hemb_old ws hws_v]; exact e2)⟩)⟩
        · refine ⟨fun _ => ⟨(hs4_he _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))),
              (hs4_he _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩,
            fun h => (by cases hm4.2.2.2.2.2.2.2.2.1.symm.trans h),
            fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.1.symm.trans h),
            fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h)⟩
    exact ⟨d2', refreshAll_sound hGeo4⟩
  | d2Wstar rd wS wN =>
    dsimp only [StripState.applyD2Step] at happ
    split_ifs at happ with hc
    injection happ with hst'_eq; subst hst'_eq
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, rigidSub_beq_iff] at hc
    rcases hc with ⟨⟨⟨hrigY2, hLm_some⟩, hext_r3⟩, hchk⟩
    have hrig_ne : st.rigidSub ≠ .none := by rcases hrigY2 with h | h <;> (rw [h]; decide)
    obtain ⟨hF, _, _, _, _, ⟨R, hR5, hR7, hfr3⟩, _, _, hr3_c, hr3_cov, _⟩ := postMerge_rigid_base_cov P hrig_ne
    have hw_mem : wStarPt B ∈ M.X := by
      rcases hrigY2 with h | h
      · exact (G.hb.hD2_Y2a (G.hspec.2.2.2.2.2.symm.trans h)).1
      · exact (G.hb.hD2_Y2b (G.hspec.2.2.2.2.2.symm.trans h)).1
    have hy1_f : st.hasY1 = false := by
      cases h : st.hasY1; rfl; have := G.hstruct.d2_flags_ok.1 h; rcases hrigY2 with h' | h' <;> (rw [h'] at this; cases this)
    -- Automatic `st.hasWstar = false` via `lemma_3_2_rhp1_ext_le_two` + `detailed_force_exact_cover`!
    have hws_f : st.hasWstar = false := by
      cases hws_t : st.hasWstar
      · rfl
      · exfalso
        obtain ⟨L', _, hfr', _, hLm_c, hLm_mem'⟩ := geoInv_atCoord_ge3 G (c := (-1, 3)) (by omega) hLm_some
        rw [hfr3] at hfr'; injection hfr' with hp; injection hp with hL3 _; subst hL3
        have hLm_edge : st.hasEdge (.r 3) (.lat (-1) 3) = true :=
          P.hlattice_nb (.r 3) (-1, 2) (.lat (-1) 3) (-1, 3) hr3_c hLm_c (by decide)
        have hLm_cov : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3)) :=
          (mem_embedVOf ..).mpr ⟨.lat (-1) 3, (mem_neighbors_iff st _ _).mpr hLm_edge, by rw [hfr3]; simp [canonicalEmb]⟩
        have hw_cov : wStarPt B ∈ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3)) :=
          (mem_embedVOf ..).mpr ⟨.d2 0, (mem_neighbors_iff st _ _).mpr ((hasEdge_symm st _ _).trans (G.hess.d2_edges.2.1 hws_t).2), by simp [canonicalEmb]⟩
        have hforce := P.toDetailedSoundModel.detailed_force_exact_cover M.hmin_openNb hchk
        have hext_eq := postMerge_extSet_eq_base P (u := .r 3) (x := B.rPt 3)
          (fun h => VId.noConfusion h) (fun h => VId.noConfusion h) (by simp [canonicalEmb])
        have hext_card : (unitNbs M.X (B.rPt 3) \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3))).card = 1 := by
          rw [← hext_eq, hforce.2.2.2.1, hext_r3]
        obtain ⟨y, hy_ext⟩ := Finset.card_pos.mp (by omega : 0 < (unitNbs M.X (B.rPt 3) \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3))).card)
        have hy_ne_w : y ≠ wStarPt B := fun h => (Finset.mem_sdiff.mp hy_ext).2 (h ▸ hw_cov)
        have hy_ne_Lm : y ≠ latPt (B.pPt 3) (B.eVec 3) (-1, 3) := fun h => (Finset.mem_sdiff.mp hy_ext).2 (h ▸ hLm_cov)
        have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
        have hw_ne_Lm : wStarPt B ≠ latPt (B.pPt 3) (B.eVec 3) (-1, 3) := fun h => by
          have hsep := (d2_cert12_wstar_sep B hF).2 (-1, 3) (by decide)
          rw [h, dist_self] at hsep; linarith
        have hLm_nb : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} := by
          have hd1 : dist (B.rPt 3) (latPt (B.pPt 3) (B.eVec 3) (-1, 3)) = 1 := by
            rw [(rigid_h2_pin_tau3 B hF.1).2.1, dist_latPt_eq_one_iff (B.pPt 3) he3]; decide
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hLm_mem', hd1⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          have hfr34 : IsFlatRun B 3 4 := ⟨by omega, by omega, fun j hj1 hj2 => by have hj : j = 4 := (by omega); rw [hj]; exact hF.1.2.2.1⟩
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · rw [isFlatRun_qPt_eq_latPt B hfr34 (k := 3) (by omega) (by omega)] at h
            have heq := latPt_inj he3 h; injection heq with _ h2; cases h2
          · rw [isFlatRun_tPt_eq_latPt B hfr34 (k := 3) (by omega) (by omega)] at h
            have heq := latPt_inj he3 h; injection heq with _ h2; cases h2
          · obtain ⟨_, _, _, _, _, _, _, _, _, hs2, _, _⟩ := rigid_h2_core_coords B hF.1
            have := congrArg (toFrame (B.pPt 3) (B.eVec 3)) h; rw [toFrame_latPt_eq_rLat, hs2] at this
            have hd : 1 < dist rS2 (rLat (-1) 3) := dist_rS2_rLm13_gt_one
            rw [this, dist_self] at hd; linarith
        have hw_nb : wStarPt B ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} := by
          have hdists := rigid_h2_wstar_x1_dists B hF.1
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hw_mem, by rw [dist_comm]; exact hdists.2.1⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have hsep := (d2_cert12_wstar_sep B hF).1 (B.qPt 3) (by simp); rw [h, dist_self] at hsep; linarith
          · have hsep := (d2_cert12_wstar_sep B hF).1 (B.tPt 3) (by simp); rw [h, dist_self] at hsep; linarith
          · have := hdists.1; rw [h, dist_self] at this; linarith
        have hsub3 : ({y, wStarPt B, latPt (B.pPt 3) (B.eVec 3) (-1, 3)} : Finset Plane) ⊆
            unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2} := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy_ext).1, fun hm => (Finset.mem_sdiff.mp hy_ext).2 (hr3_cov hm)⟩
          · exact hw_nb
          · exact hLm_nb
        have hcard3 : ({y, wStarPt B, latPt (B.pPt 3) (B.eVec 3) (-1, 3)} : Finset Plane).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hy_ne_w, hy_ne_Lm]), Finset.card_pair hw_ne_Lm]
        have hle2 : (unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2}).card ≤ 2 :=
          lemma_3_2_rhp1_ext_le_two B (Or.inl rfl) hF.1.1
        have := Finset.card_le_card hsub3; omega
    have hx1_f : st.hasX1 = false := by cases h : st.hasX1; rfl; have := (G.hstruct.d2_flags_ok.2.2.1 h).1; rw [hws_f] at this; cases this
    have hy1nt_f : st.hasY1nt = false := by cases h : st.hasY1nt; rfl; have := (G.hstruct.d2_flags_ok.2.2.2.1 h).1; rw [hws_f] at this; cases this
    have hrig_in : st.rigidSub ∈ [RigidSub.Y2a, RigidSub.Y2b, RigidSub.Znt, RigidSub.Zta, RigidSub.Ztb] := by
      rcases hrigY2 with h | h <;> simp [h]
    exact ⟨d2, refreshAll_sound (installWstar_geoInv G hws_f hy1_f hx1_f hy1nt_f hrig_in hw_mem).1⟩
  | d2X1 rd wS wN =>
    dsimp only [StripState.applyD2Step] at happ
    split_ifs at happ with hc
    injection happ with hst'_eq; subst hst'_eq
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨hws_t, hx1_f⟩, hext_s2⟩, hchk⟩
    have hnot_Znt : st.rigidSub ≠ .Znt := (rigidSub_bne_iff _ _).mp hguard
    have hrig_in5 := G.hstruct.d2_flags_ok.2.1 hws_t
    have hrig_in4 : st.rigidSub ∈ [RigidSub.Y2a, RigidSub.Y2b, RigidSub.Zta, RigidSub.Ztb] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrig_in5 ⊢
      rcases hrig_in5 with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact (hnot_Znt h).elim
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have hrig_ne : st.rigidSub ≠ .none := by intro h; rw [h] at hrig_in4; simp at hrig_in4
    have hy1_f : st.hasY1 = false := by cases h : st.hasY1; rfl; have := G.hstruct.d2_flags_ok.1 h; rw [this] at hrig_in4; simp at hrig_in4
    have hy1nt_f : st.hasY1nt = false := by cases h : st.hasY1nt; rfl; exact (hnot_Znt (G.hstruct.d2_flags_ok.2.2.2.1 h).2.1).elim
    obtain ⟨hF, hh2, _, _, _, ⟨R, _, _, hfr3⟩, _, hs2_v, _, _, hs2_cov⟩ := postMerge_rigid_base_cov P hrig_ne
    have hw_mem : wStarPt B ∈ M.X := G.hd2.hwstar hws_t
    have hdists := rigid_h2_wstar_x1_dists B hF.1
    have hw_cov : wStarPt B ∈ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.s 2)) :=
      (mem_embedVOf ..).mpr ⟨.d2 0, (mem_neighbors_iff st _ _).mpr ((hasEdge_symm st _ _).trans (G.hess.d2_edges.2.1 hws_t).1), by simp [canonicalEmb]⟩
    -- Extract the forced neighbor `x1 ∈ M.extSet (.s 2)` via `detailed_force_exact_cover`
    have hforce := P.toDetailedSoundModel.detailed_force_exact_cover M.hmin_openNb hchk
    have hext_eq := postMerge_extSet_eq_base P (u := .s 2) (x := B.sPt 2)
      (fun h => VId.noConfusion h) (fun h => VId.noConfusion h) (by simp [canonicalEmb])
    have hext_card : (unitNbs M.X (B.sPt 2) \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.s 2))).card = 1 := by
      rw [← hext_eq, hforce.2.2.2.1, hext_s2]
    obtain ⟨x1, hx1_ext⟩ := Finset.card_pos.mp (by omega : 0 < (unitNbs M.X (B.sPt 2) \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.s 2))).card)
    have hx1_sdiff : x1 ∈ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3, wStarPt B} := by
      rw [Finset.mem_sdiff] at hx1_ext ⊢
      refine ⟨hx1_ext.1, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hx1_ext.2 (h ▸ hs2_cov (by simp)),
        fun h => hx1_ext.2 (h ▸ hs2_cov (by simp)),
        fun h => hx1_ext.2 (h ▸ hs2_cov (by simp)),
        fun h => hx1_ext.2 (h ▸ hw_cov)⟩
    have hx1_memX : x1 ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1_sdiff).1).1
    obtain ⟨αx, hα_lo, hα_hi, hα_iv, hx1_f_eq, hx1_w_iff⟩ := d2_x1_angle_enclosure B hF.1 hw_mem hx1_sdiff
    set adjW := (st.rigidSub == RigidSub.Y2b || st.rigidSub == RigidSub.Ztb)
    -- Pin `x1 = x1PinPt B` if `adjW = true`, else `dist x1 (wStarPt B) ≠ 1`!
    have hx1_branch : if adjW = true then x1 = x1PinPt B else dist x1 (wStarPt B) ≠ 1 := by
      by_cases hadj : adjW = true
      · rw [ite_eq_left hadj]
        have hxpin_mem : x1PinPt B ∈ M.X := by
          simp only [adjW, Bool.or_eq_true, rigidSub_beq_iff] at hadj
          rcases hadj with h | h
          · exact (G.hb.hD2_Y2b (G.hspec.2.2.2.2.2.symm.trans h)).2
          · exact (G.hb.hD2_Ztb (G.hspec.2.2.2.2.2.symm.trans h)).2.2
        -- `{wStarPt B, x1PinPt B, x1} ⊆ unitNbs s_2 \ {q_2, t_1, r_3}` (`card ≤ 2`), and `x1 ≠ w*`, `x1PinPt ≠ w*` ⇒ `x1 = x1PinPt B`!
        by_contra hne_pin
        have hx1_ne_w : x1 ≠ wStarPt B := by
          have h := (Finset.mem_sdiff.mp hx1_sdiff).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h.2.2.2
        have hpin_ne_w : x1PinPt B ≠ wStarPt B := fun h => by have := hdists.2.2.2; rw [h, dist_self] at this; linarith
        have hw_in : wStarPt B ∈ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3} := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hw_mem, by rw [dist_comm]; exact hdists.1⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have hsep := (d2_cert12_wstar_sep B hF).1 (B.qPt 2) (by simp); rw [h, dist_self] at hsep; linarith
          · have hsep := (d2_cert12_wstar_sep B hF).1 (B.tPt 1) (by simp); rw [h, dist_self] at hsep; linarith
          · have := hdists.2.1; rw [h, dist_self] at this; linarith
        have hpin_in : x1PinPt B ∈ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3} := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxpin_mem, by rw [dist_comm]; exact hdists.2.2.1⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have hsep := (d2_cert12_x1pin_sep B hF).1 (B.qPt 2) (by simp); rw [h, dist_self] at hsep; linarith
          · have hsep := (d2_cert12_x1pin_sep B hF).1 (B.tPt 1) (by simp); rw [h, dist_self] at hsep; linarith
          · have hsep := (d2_cert12_x1pin_sep B hF).1 (B.rPt 3) (by simp); rw [h, dist_self] at hsep; linarith
        have hsub3 : ({x1, x1PinPt B, wStarPt B} : Finset Plane) ⊆ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3} := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx1_sdiff).1, fun hm => (Finset.mem_sdiff.mp hx1_sdiff).2 (by simp at hm ⊢; tauto)⟩
          · exact hpin_in
          · exact hw_in
        have hcard3 : ({x1, x1PinPt B, wStarPt B} : Finset Plane).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne_pin, hx1_ne_w]), Finset.card_pair hpin_ne_w]
        have hle2 : (unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3}).card ≤ 2 :=
          lemma_3_2_sh_ext_le_two B (Or.inl rfl) hF.1.1
        have := Finset.card_le_card hsub3; omega
      · rw [ite_eq_right hadj]
        have hxpin_out : x1PinPt B ∉ M.X := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrig_in4
          rcases hrig_in4 with h | h | h | h
          · exact (G.hb.hD2_Y2a (G.hspec.2.2.2.2.2.symm.trans h)).2
          · exact (hadj (by dsimp only [adjW]; rw [h]; decide)).elim
          · exact (G.hb.hD2_Zta (G.hspec.2.2.2.2.2.symm.trans h)).2.2
          · exact (hadj (by dsimp only [adjW]; rw [h]; decide)).elim
        exact fun hd => hxpin_out (hx1_w_iff.mp hd ▸ hx1_memX)
    -- Build `GeoInv B b d2' (st.installX1 adjW)` with `d2' := { d2 with x1Pt := x1 }`
    have hnot_d21 : st.hasVert (.d2 1) = false := by
      cases hv : st.hasVert (.d2 1); rfl; have := G.hstruct.valid_vid (.d2 1) hv; simp [ValidVId, hx1_f] at this
    have hd20_v : st.hasVert (.d2 0) = true :=
      edge_snd_hasVert (StructInv.toBasic G.hstruct) ((hasEdge_symm st _ _).trans (G.hess.d2_edges.2.1 hws_t).1)
    have ht1_v : st.hasVert (.t 1) = true := G.hstruct.base_present.2.2.1 1 (by rw [hh2]; decide)
    set d2' : ActiveD2Pts := { d2 with x1Pt := x1 }
    set s0 : StripState := { st with hasX1 := true }
    set s1 := s0.addVert (.d2 1) 4
    set s2 := s1.addEdge (.d2 1) (.s 2)
    set v2 := if adjW then VId.d2 0 else VId.t 1
    set s3 := s2.addEdge (.d2 1) v2
    set s4 := s3.addSel (.d2 1)
    have hinst_eq : st.installX1 adjW = s4 := by
      dsimp only [StripState.installX1, s4, s3, v2, s2, s1, s0]; cases adjW <;> rfl
    rw [hinst_eq]
    rcases addVert_fields s0 (.d2 1) 4 with ⟨hf1_h, hf1_z, hf1_fr, hf1_sr, hf1_eL, hf1_eR, hf1_rig,
      hf1_y1, hf1_ws, hf1_x1, hf1_ynt, hf1_sel, hf1_edg, hf1_v2c⟩
    rcases addEdge_fields s1 (.d2 1) (.s 2) with ⟨hf2_h, hf2_z, hf2_fr, hf2_sr, hf2_eL, hf2_eR, hf2_rig,
      hf2_y1, hf2_ws, hf2_x1, hf2_ynt, hf2_v, hf2_sel, hf2_ext, hf2_v2c⟩
    rcases addEdge_fields s2 (.d2 1) v2 with ⟨hf3_h, hf3_z, hf3_fr, hf3_sr, hf3_eL, hf3_eR, hf3_rig,
      hf3_y1, hf3_ws, hf3_x1, hf3_ynt, hf3_v, hf3_sel, hf3_ext, hf3_v2c⟩
    rcases addSel_fields s3 (.d2 1) with ⟨hf4_h, hf4_z, hf4_fr, hf4_sr, hf4_eL, hf4_eR, hf4_rig,
      hf4_y1, hf4_ws, hf4_x1, hf4_ynt, hf4_v, hf4_edg, hf4_ext, hf4_v2c⟩
    let hB0 := StructInv.toBasic G.hstruct
    have hs0_B : BasicInv s0 := ⟨hB0.verts_nodup, hB0.sel_nodup, hB0.sel_sub, hB0.edges_sub, hB0.edges_irrefl,
      hB0.ext_nodup, hB0.ext_keys, hB0.v2c_nodup_fst, hB0.v2c_nodup_snd, hB0.v2c_sub⟩
    have hs1_v_d1 : s1.hasVert (.d2 1) = true := (hasVert_addVert s0 (.d2 1) 4 (.d2 1)).mpr (Or.inl rfl)
    have hs1_v_s2 : s1.hasVert (.s 2) = true := (hasVert_addVert s0 (.d2 1) 4 (.s 2)).mpr (Or.inr hs2_v)
    have hs1_v_v2 : s1.hasVert v2 = true := (hasVert_addVert s0 (.d2 1) 4 v2).mpr (Or.inr (by dsimp only [v2]; split_ifs; exact hd20_v; exact ht1_v))
    have hs2_v_eq : s2.verts = s1.verts := hf2_v
    have hs3_v_eq : s3.verts = s1.verts := hf3_v.trans hf2_v
    have hs4_v_eq : s4.verts = s1.verts := hf4_v.trans hs3_v_eq
    have hs4_ext_eq : s4.ext = s1.ext := hf4_ext.trans (hf3_ext.trans hf2_ext)
    have hs3_sel_eq : s3.sel = st.sel := hf3_sel.trans (hf2_sel.trans hf1_sel)
    have hs4_v2c_eq : s4.v2c = st.v2c := hf4_v2c.trans (hf3_v2c.trans (hf2_v2c.trans hf1_v2c))
    have hs1_edg_eq : s1.edges = st.edges := hf1_edg
    have hs4_edg_eq : s4.edges = s3.edges := hf4_edg
    have hB1 : BasicInv s1 := basicInv_addVert hs0_B (.d2 1) 4
    have hB2 : BasicInv s2 := basicInv_addEdge hB1 hs1_v_d1 hs1_v_s2
    have hB3 : BasicInv s3 := basicInv_addEdge hB2 (by simpa only [StripState.hasVert, hs2_v_eq] using hs1_v_d1)
      (by simpa only [StripState.hasVert, hs2_v_eq] using hs1_v_v2)
    have hB4 : BasicInv s4 := basicInv_addSel hB3 (by simpa only [StripState.hasVert, hs3_v_eq] using hs1_v_d1)
    have hm4 : s4.h = st.h ∧ s4.z = st.z ∧ s4.flatRun = st.flatRun ∧ s4.srAdj = st.srAdj ∧
        s4.eL = st.eL ∧ s4.eR = st.eR ∧ s4.rigidSub = st.rigidSub ∧
        s4.hasY1 = false ∧ s4.hasWstar = true ∧ s4.hasX1 = true ∧ s4.hasY1nt = false ∧
        s4.v2c = st.v2c :=
      ⟨hf4_h.trans (hf3_h.trans (hf2_h.trans hf1_h)),
       hf4_z.trans (hf3_z.trans (hf2_z.trans hf1_z)),
       hf4_fr.trans (hf3_fr.trans (hf2_fr.trans hf1_fr)),
       hf4_sr.trans (hf3_sr.trans (hf2_sr.trans hf1_sr)),
       hf4_eL.trans (hf3_eL.trans (hf2_eL.trans hf1_eL)),
       hf4_eR.trans (hf3_eR.trans (hf2_eR.trans hf1_eR)),
       hf4_rig.trans (hf3_rig.trans (hf2_rig.trans hf1_rig)),
       hf4_y1.trans (hf3_y1.trans (hf2_y1.trans (hf1_y1.trans hy1_f))),
       hf4_ws.trans (hf3_ws.trans (hf2_ws.trans (hf1_ws.trans hws_t))),
       hf4_x1.trans (hf3_x1.trans (hf2_x1.trans hf1_x1)),
       hf4_ynt.trans (hf3_ynt.trans (hf2_ynt.trans (hf1_ynt.trans hy1nt_f))),
       hs4_v2c_eq⟩
    have hs4_hv : ∀ u, s4.hasVert u = true ↔ u = .d2 1 ∨ st.hasVert u = true := fun u => by
      have : s4.hasVert u = s1.hasVert u := by simp only [StripState.hasVert, hs4_v_eq]
      rw [this, hasVert_addVert]; rfl
    have hs4_sel : ∀ u, s4.isSel u = true ↔ u = .d2 1 ∨ st.isSel u = true := fun u => by
      rw [isSel_addSel]; simp only [StripState.isSel, hs3_sel_eq]
    have hd1_ne_v2 : VId.d2 1 ≠ v2 := by dsimp only [v2]; split_ifs <;> decide
    have hs4_he : ∀ u v, s4.hasEdge u v = true ↔
        ((u = .d2 1 ∧ v = v2) ∨ (u = v2 ∧ v = .d2 1)) ∨
        ((u = .d2 1 ∧ v = .s 2) ∨ (u = .s 2 ∧ v = .d2 1)) ∨
        st.hasEdge u v = true := fun u v => by
      have : s4.hasEdge u v = s3.hasEdge u v := by simp only [StripState.hasEdge, hs4_edg_eq]
      rw [this, hasEdge_addEdge, hasEdge_addEdge]
      have h1e : s1.hasEdge u v = st.hasEdge u v := by simp only [StripState.hasEdge, hs1_edg_eq]
      rw [h1e]
      constructor
      · rintro (⟨_, hp⟩ | ⟨_, hp⟩ | h0); exact Or.inl hp; exact Or.inr (Or.inl hp); exact Or.inr (Or.inr h0)
      · rintro (hp | hp | h0)
        · exact Or.inl ⟨hd1_ne_v2, hp⟩
        · exact Or.inr (Or.inl ⟨fun h => VId.noConfusion h, hp⟩)
        · exact Or.inr (Or.inr h0)
    have hs4_he_mono : ∀ u v, st.hasEdge u v = true → s4.hasEdge u v = true := fun u v h =>
      (hs4_he u v).mpr (Or.inr (Or.inr h))
    have hs4_ge : ∀ u, s4.hasVert u = true → s4.getExt u = if u = .d2 1 then 4 else st.getExt u := fun u hu => by
      have hu1 : s1.hasVert u = true := by simpa only [StripState.hasVert, hs4_v_eq] using hu
      have hge1 : s4.getExt u = s1.getExt u := by simp only [StripState.getExt, hs4_ext_eq]
      rw [hge1, getExt_addVert hs0_B.ext_nodup hs0_B.ext_keys (.d2 1) 4 u hu1]
      by_cases hu1' : u = .d2 1
      · rw [ite_eq_left hu1', ite_eq_left hu1', ite_eq_right (by show ¬st.hasVert (.d2 1) = true; rw [hnot_d21]; decide)]
      · rw [ite_eq_right hu1', ite_eq_right hu1']; rfl
    have hs4_gc : ∀ w, s4.getCoord w = st.getCoord w := fun w => by simp only [StripState.getCoord, hs4_v2c_eq]
    have hs4_ga : ∀ c, s4.getAtCoord c = st.getAtCoord c := fun c => by simp only [StripState.getAtCoord, hs4_v2c_eq]
    have hemb_old : ∀ u, st.hasVert u = true → canonicalEmb B st.flatRun d2' u = canonicalEmb B st.flatRun d2 u :=
      fun u hu => canonicalEmb_eq_of_d2_unused (d2 := d2) (d2' := d2') G (fun h => (by cases hx1_f.symm.trans h)) (fun _ => rfl) (fun _ => rfl) hu
    have hStruct4 : StructInv s4 := by
      refine ⟨hB4.verts_nodup, hB4.sel_nodup, hB4.sel_sub, hB4.edges_sub, hB4.edges_irrefl,
        hB4.ext_nodup, hB4.ext_keys, hB4.v2c_nodup_fst, hB4.v2c_nodup_snd, hB4.v2c_sub,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r s hv; rcases (hs4_hv (.lat r s)).mp hv with h | hv0; cases h; rw [hs4_gc]; exact G.hstruct.lat_in_v2c r s hv0
      · intro r s hv; rcases (hs4_hv (.lat r s)).mp hv with h | hv0; cases h
        obtain ⟨d, hd, hs⟩ := G.hstruct.lat_has_occ r s hv0; exact ⟨d, hd, by rw [hs4_ga]; exact hs⟩
      · intro u hu
        rcases (hs4_hv u).mp hu with rfl | hu0
        · exact hm4.2.2.2.2.2.2.2.2.2.1
        · have hv0 := G.hstruct.valid_vid u hu0
          cases u with
          | d2 k =>
            cases k with
            | zero => exact hm4.2.2.2.2.2.2.2.2.1
            | succ k' => cases k' with
              | zero => simp [ValidVId, hx1_f] at hv0
              | succ k'' => cases k'' with
                | zero => simp [ValidVId, hy1nt_f] at hv0
                | succ k''' => cases k''' with
                  | zero => simp [ValidVId, hy1_f] at hv0
                  | succ _ => exact hv0
          | _ => simp only [ValidVId, allowedS2Bool, hm4.1, hm4.2.2.1, hm4.2.2.2.2.2.2.1] at hv0 ⊢; exact hv0
      · intro u hu
        rcases (hs4_sel u).mp hu with rfl | hu0
        · exact ⟨fun h => VId.noConfusion h, fun h => VId.noConfusion h, fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
        · have hsv := G.hstruct.sel_valid u hu0
          exact ⟨hsv.1, hsv.2.1, fun i hi => by rw [hm4.1]; exact hsv.2.2.1 i hi, fun i hi => by rw [hm4.1]; exact hsv.2.2.2 i hi⟩
      · intro w c hm hnl; rw [hs4_v2c_eq] at hm
        obtain ⟨L', R', hfr', hLR', hR7', hok⟩ := G.hstruct.v2c_base w c hm hnl
        refine ⟨L', R', hm4.2.2.1.trans hfr', hLR', hR7', ?_⟩
        cases w <;> simp only [hm4.1, hm4.2.2.2.2.1, hm4.2.2.2.2.2.1] at hok ⊢ <;> exact hok
      · intro r s c hm; rw [hs4_v2c_eq] at hm; exact G.hstruct.v2c_lat_self r s c hm
      · exact ⟨fun h => (by cases hm4.2.2.2.2.2.2.2.1.symm.trans h),
          fun _ => hm4.2.2.2.2.2.2.1 ▸ hrig_in5,
          fun _ => ⟨hm4.2.2.2.2.2.2.2.2.1, hm4.2.2.2.2.2.2.1 ▸ hrig_in4⟩,
          fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h),
          fun hr => let ⟨R', h5, h7, hf'⟩ := G.hstruct.d2_flags_ok.2.2.2.2 (hm4.2.2.2.2.2.2.1 ▸ hr)
            ⟨R', h5, h7, hm4.2.2.1.trans hf'⟩⟩
      · have hbp := G.hstruct.base_present
        exact ⟨fun k h1 h8 => (hs4_hv _).mpr (Or.inr (hbp.1 k h1 h8)),
          fun j hj => (hs4_hv _).mpr (Or.inr (hbp.2.1 j hj)),
          fun i htd => (hs4_hv _).mpr (Or.inr (hbp.2.2.1 i (hm4.1 ▸ htd))),
          fun h0 hh' h23 => ⟨fun L' R' hfr' hR => (hs4_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm4.1 ▸ hh') h23).1 L' R' (hm4.2.2.1 ▸ hfr') hR)),
            fun L' R' hfr' hL => (hs4_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm4.1 ▸ hh') h23).2 L' R' (hm4.2.2.1 ▸ hfr') hL))⟩,
          fun hr => let ⟨h1, h2⟩ := hbp.2.2.2.2 (hm4.2.2.2.2.2.2.1 ▸ hr)
            ⟨by rw [hs4_gc]; exact h1, (hs4_hv _).mpr (Or.inr h2)⟩⟩
      · intro L' R' hfr'
        have hfp := G.hstruct.flat_v2c_present L' R' (hm4.2.2.1 ▸ hfr')
        exact ⟨fun k h1 h2 => by rw [hs4_gc]; exact hfp.1 k h1 h2,
          fun j h1 h2 => by rw [hs4_gc]; exact hfp.2.1 j h1 h2,
          fun i htd h1 h2 => by rw [hs4_gc]; exact hfp.2.2 i (hm4.1 ▸ htd) h1 h2⟩
      · intro u i huv huRS hnone
        rcases (hs4_he u (.t i)).mp huv with (⟨rfl, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩) | h0
        · dsimp only [v2] at h
          by_cases hadj : adjW = true
          · rw [ite_eq_left hadj] at h; cases h
          · rw [ite_eq_right hadj] at h; injection h with hi; subst hi; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · cases h
        · cases h
        · cases h
        · exact G.hstruct.rs_t_edge_ok u i h0 huRS (by rwa [← hs4_gc])
    have hGeo4 : GeoInv B b d2' s4 := by
      refine ⟨G.hb, hStruct4,
        ⟨hm4.1.trans G.hspec.1, hm4.2.1.trans G.hspec.2.1, hm4.2.2.2.1.trans G.hspec.2.2.1,
         hm4.2.2.2.2.1.trans G.hspec.2.2.2.1, hm4.2.2.2.2.2.1.trans G.hspec.2.2.2.2.1,
         hm4.2.2.2.2.2.2.1.trans G.hspec.2.2.2.2.2⟩,
        fun L' R' hfr' => G.hfr L' R' (hm4.2.2.1 ▸ hfr'),
        ⟨fun _ => hw_mem,
         fun h => (by cases hm4.2.2.2.2.2.2.2.1.symm.trans h),
         fun _ => ⟨hw_mem, hx1_sdiff, by rw [hm4.2.2.2.2.2.2.1]; exact hx1_branch, ⟨αx, hα_lo, hα_hi, hα_iv, hx1_f_eq⟩⟩,
         fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h)⟩,
        ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases (hs4_hv u).mp hu with rfl | hu0
        · exact ⟨x1, hx1_memX, by simp [d2', canonicalEmb]⟩
        · rw [hm4.2.2.1, hemb_old u hu0]; exact G.verts_mem u hu0
      · intro u v huv
        rcases (hs4_he u v).mp huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h0
        · by_cases hadj : adjW = true
          · have hxpin : x1 = x1PinPt B := by simpa [hadj] using hx1_branch
            have hv2 : v2 = .d2 0 := by simp [v2, hadj]
            rw [hv2]; exact Or.inl ⟨x1, wStarPt B, by simp [d2', canonicalEmb], by simp [canonicalEmb], hxpin ▸ hdists.2.2.2⟩
          · have hv2 : v2 = .t 1 := by simp [v2, hadj]
            rw [hv2]; exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        · by_cases hadj : adjW = true
          · have hxpin : x1 = x1PinPt B := by simpa [hadj] using hx1_branch
            have hv2 : v2 = .d2 0 := by simp [v2, hadj]
            rw [hv2]; exact Or.inl ⟨wStarPt B, x1, by simp [canonicalEmb], by simp [d2', canonicalEmb], by rw [dist_comm]; exact hxpin ▸ hdists.2.2.2⟩
          · have hv2 : v2 = .t 1 := by simp [v2, hadj]
            rw [hv2]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        · exact Or.inl ⟨x1, B.sPt 2, by simp [d2', canonicalEmb], by simp [canonicalEmb],
            by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1_sdiff).1).2⟩
        · exact Or.inl ⟨B.sPt 2, x1, by simp [canonicalEmb], by simp [d2', canonicalEmb],
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1_sdiff).1).2⟩
        · have hu_v0 : st.hasVert u = true := by
            obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hasEdge_iff st u v).mp h0
            exact (G.hstruct.edges_sub e he).1; exact (G.hstruct.edges_sub e he).2
          have hv_v0 : st.hasVert v = true := by
            obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hasEdge_iff st u v).mp h0
            exact (G.hstruct.edges_sub e he).2; exact (G.hstruct.edges_sub e he).1
          rcases G.edge_spec u v h0 with ⟨x1', x2', hx1', hx2', hd⟩ | hsp
          · exact Or.inl ⟨x1', x2', by rw [hm4.2.2.1, hemb_old u hu_v0]; exact hx1',
              by rw [hm4.2.2.1, hemb_old v hv_v0]; exact hx2', hd⟩
          · right
            have lift : ∀ (a b : VId), st.hasVert a = true →
                ((a = .p (-1) ∧ b = .q 0) ∨
                 (∃ i, b = .t i ∧ isTDef st.h i = true ∧ (canonicalEmb B st.flatRun d2 a = some (B.rPt i) ∨ canonicalEmb B st.flatRun d2 a = some (B.sPt (i + 1)))) ∨
                 (∃ L' R' cw k, st.flatRun = some (L', R') ∧ isLat a = true ∧ st.getCoord a = some cw ∧ b = .q k ∧
                   ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                    (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
                 (a = .d2 1 ∧ b = .t 1) ∨ (a = .d2 3 ∧ b = .lat (-1) 3)) →
                ((a = .p (-1) ∧ b = .q 0) ∨
                 (∃ i, b = .t i ∧ isTDef s4.h i = true ∧ (canonicalEmb B s4.flatRun d2' a = some (B.rPt i) ∨ canonicalEmb B s4.flatRun d2' a = some (B.sPt (i + 1)))) ∨
                 (∃ L' R' cw k, s4.flatRun = some (L', R') ∧ isLat a = true ∧ s4.getCoord a = some cw ∧ b = .q k ∧
                   ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                    (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
                 (a = .d2 1 ∧ b = .t 1) ∨ (a = .d2 3 ∧ b = .lat (-1) 3)) := by
              intro a b ha h1'
              rcases h1' with h1' | ⟨i, h1', h2', h3'⟩ | ⟨L', R', cw, k, h1', h2', h3', h4', h5'⟩ | h1' | h1'
              · exact Or.inl h1'
              · exact Or.inr (Or.inl ⟨i, h1', by rw [hm4.1]; exact h2', by rw [hm4.2.2.1, hemb_old a ha]; exact h3'⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨L', R', cw, k, hm4.2.2.1.trans h1', h2', (hs4_gc a).trans h3', h4', h5'⟩))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h1')))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h1')))
            exact hsp.elim (fun h1' => Or.inl (lift u v hu_v0 h1')) (fun h1' => Or.inr (lift v u hv_v0 h1'))
      · intro u x husel huemb
        have huv := hB4.sel_sub u husel
        rw [hs4_ge u huv]
        rcases (hs4_sel u).mp husel with rfl | husel0
        · rw [ite_eq_left rfl]
          have hx : x = x1 := by simp [d2', canonicalEmb] at huemb; exact huemb.symm
          subst x
          by_cases hadj : adjW = true
          · have hxpin : x1 = x1PinPt B := by simpa [hadj] using hx1_branch
            have hv2 : v2 = .d2 0 := by simp [v2, hadj]
            have hne_sw : B.sPt 2 ≠ wStarPt B := fun h => by have := hdists.1; rw [h, dist_self] at this; linarith
            have hsub : ({B.sPt 2, wStarPt B} : Finset Plane) ⊆
                unitNbs M.X x1 ∩ embedVOf (canonicalEmb B s4.flatRun d2') (s4.neighbors (.d2 1)) := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [Finset.mem_inter, mem_embedVOf]
              rcases hw with rfl | rfl
              · exact ⟨Finset.mem_filter.mpr ⟨B.sPt_mem (by omega) (by omega), hxpin ▸ hdists.2.2.1⟩,
                  ⟨.s 2, (mem_neighbors_iff s4 _ _).mpr ((hs4_he _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))), by simp [canonicalEmb]⟩⟩
              · exact ⟨Finset.mem_filter.mpr ⟨hw_mem, hxpin ▸ hdists.2.2.2⟩,
                  ⟨.d2 0, (mem_neighbors_iff s4 _ _).mpr ((hs4_he _ _).mpr (Or.inl (Or.inl ⟨rfl, hv2.symm⟩))), by simp [canonicalEmb]⟩⟩
            have hcard2 : 2 ≤ (unitNbs M.X x1 ∩ embedVOf (canonicalEmb B s4.flatRun d2') (s4.neighbors (.d2 1))).card := by
              calc 2 = ({B.sPt 2, wStarPt B} : Finset Plane).card := (Finset.card_pair hne_sw).symm
                _ ≤ _ := Finset.card_le_card hsub
            have hdeg6 := M.deg_le_six hx1_memX
            have hsdiff := Finset.card_sdiff_add_card_inter (unitNbs M.X x1)
              (embedVOf (canonicalEmb B s4.flatRun d2') (s4.neighbors (.d2 1)))
            omega
          · have hxw : dist x1 (wStarPt B) ≠ 1 := by simpa [hadj] using hx1_branch
            have hv2 : v2 = .t 1 := by simp [v2, hadj]
            have htd1 : isTDef B.hOpt 1 = true := by rw [hF.1.1]; decide
            have hsub : unitNbs M.X x1 \ embedVOf (canonicalEmb B s4.flatRun d2') (s4.neighbors (.d2 1)) ⊆
                unitNbs M.X x1 \ {B.sPt 2, B.tPt 1} := by
              refine Finset.sdiff_subset_sdiff (Finset.Subset.refl _) fun w hw => ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [mem_embedVOf]
              rcases hw with rfl | rfl
              · exact ⟨.s 2, (mem_neighbors_iff s4 _ _).mpr ((hs4_he _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))), by simp [canonicalEmb]⟩
              · exact ⟨.t 1, (mem_neighbors_iff s4 _ _).mpr ((hs4_he _ _).mpr (Or.inl (Or.inl ⟨rfl, hv2.symm⟩))), by simp [canonicalEmb, htd1]⟩
            exact (Finset.card_le_card hsub).trans (d2X1_init_ext_le_four B hF.1 hw_mem hx1_sdiff hxw)
        · have huv0 := G.hstruct.sel_sub u husel0
          have hne : u ≠ .d2 1 := fun h => by rw [h, hnot_d21] at huv0; cases huv0
          rw [ite_eq_right hne]
          have hsub : unitNbs M.X x \ embedVOf (canonicalEmb B s4.flatRun d2') (s4.neighbors u) ⊆
              unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors u) := by
            refine Finset.sdiff_subset_sdiff (Finset.Subset.refl _) fun w hw => ?_
            rw [mem_embedVOf] at hw ⊢
            obtain ⟨z, hz, hze⟩ := hw
            have hz_v0 : st.hasVert z = true := edge_snd_hasVert (StructInv.toBasic G.hstruct) ((mem_neighbors_iff st u z).mp hz)
            exact ⟨z, (mem_neighbors_iff s4 u z).mpr (hs4_he_mono u z ((mem_neighbors_iff st u z).mp hz)),
              by rw [hm4.2.2.1, hemb_old z hz_v0]; exact hze⟩
          exact (Finset.card_le_card hsub).trans (G.ext_bound u x husel0 (by rw [← hemb_old u huv0, ← hm4.2.2.1]; exact huemb))
      · have he := G.hess
        refine ⟨fun i h1 h5 => ?_, ?_, fun i htd => ?_, fun h0 hh' h23 => ?_, ?_⟩
        · have hq := he.q_nbs i h1 h5
          have hve : ∀ w, st.hasEdge (.q i) w = true → st.hasVert w = true := fun w hw => edge_snd_hasVert (StructInv.toBasic G.hstruct) hw
          exact ⟨hs4_he_mono _ _ hq.1, hs4_he_mono _ _ hq.2.1,
            fun hz => hs4_he_mono _ _ (hq.2.2.1 (hm4.2.1 ▸ hz)),
            fun hz => hs4_he_mono _ _ (hq.2.2.2.1 (hm4.2.1 ▸ hz)),
            (let ⟨ws, e1, e2⟩ := hq.2.2.2.2.1; ⟨ws, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1, hemb_old ws (hve ws e1)]; exact e2)⟩),
            (let ⟨wr, e1, e2⟩ := hq.2.2.2.2.2; ⟨wr, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1, hemb_old wr (hve wr e1)]; exact e2)⟩)⟩
        · have hq6 := he.q6_nbs
          exact ⟨hs4_he_mono _ _ hq6.1, hs4_he_mono _ _ hq6.2.1,
            fun hz => hs4_he_mono _ _ (hq6.2.2.1 (hm4.2.1 ▸ hz)),
            fun hz => hs4_he_mono _ _ (hq6.2.2.2 (hm4.2.1 ▸ hz))⟩
        · have ht := he.t_nbs i (hm4.1 ▸ htd)
          have hve : ∀ w, st.hasEdge (.t i) w = true → st.hasVert w = true := fun w hw => edge_snd_hasVert (StructInv.toBasic G.hstruct) hw
          exact ⟨hs4_he_mono _ _ ht.1, hs4_he_mono _ _ ht.2.1,
            fun hd => (let ⟨wr, h1, h2⟩ := ht.2.2.1 hd; ⟨wr, hs4_he_mono _ _ h1, (by rw [hm4.2.2.1, hemb_old wr (hve wr h1)]; exact h2)⟩),
            fun hd => (let ⟨ws, h1, h2⟩ := ht.2.2.2 hd; ⟨ws, hs4_he_mono _ _ h1, (by rw [hm4.2.2.1, hemb_old ws (hve ws h1)]; exact h2)⟩)⟩
        · have hb' := he.brk_nbs h0 (hm4.1 ▸ hh') h23
          refine ⟨?_, ?_⟩
          · obtain ⟨ws, h1, h2, h3, h4, h5⟩ := hb'.1
            exact ⟨ws, (hs4_hv _).mpr (Or.inr h1), (by rw [hm4.2.2.1, hemb_old ws h1]; exact h2), hs4_he_mono _ _ h3,
              fun hd => hs4_he_mono _ _ (h4 hd),
              fun hd => (let ⟨wr, e1, e2⟩ := h5 hd
                have hwr_v : st.hasVert wr = true := edge_snd_hasVert (StructInv.toBasic G.hstruct) e1
                ⟨wr, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1, hemb_old wr hwr_v]; exact e2)⟩)⟩
          · obtain ⟨wr, h1, h2, h3, h4, h5⟩ := hb'.2
            exact ⟨wr, (hs4_hv _).mpr (Or.inr h1), (by rw [hm4.2.2.1, hemb_old wr h1]; exact h2), hs4_he_mono _ _ h3,
              fun hd => hs4_he_mono _ _ (h4 hd),
              fun hd => (let ⟨ws, e1, e2⟩ := h5 hd
                have hws_v : st.hasVert ws = true := edge_snd_hasVert (StructInv.toBasic G.hstruct) e1
                ⟨ws, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1, hemb_old ws hws_v]; exact e2)⟩)⟩
        · refine ⟨fun h => (by cases hm4.2.2.2.2.2.2.2.1.symm.trans h),
            fun _ => ⟨hs4_he_mono _ _ (he.d2_edges.2.1 hws_t).1, hs4_he_mono _ _ (he.d2_edges.2.1 hws_t).2⟩,
            fun _ => ⟨(hs4_he _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))), ?_⟩,
            fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h)⟩
          rw [hm4.2.2.2.2.2.2.1]
          by_cases hadj : adjW = true
          · rw [ite_eq_left hadj]; exact (hs4_he _ _).mpr (Or.inl (Or.inl ⟨rfl, by simp [v2, hadj]⟩))
          · rw [ite_eq_right hadj]
            refine ⟨(hs4_he _ _).mpr (Or.inl (Or.inl ⟨rfl, by simp [v2, hadj]⟩)), ?_⟩
            cases hed : s4.hasEdge (.d2 1) (.d2 0)
            · rfl
            · exfalso
              have hv2 : v2 = .t 1 := by simp [v2, hadj]
              rcases (hs4_he (.d2 1) (.d2 0)).mp hed with (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩) | h0
              · rw [hv2] at h; cases h
              · rw [hv2] at h; cases h
              · cases h
              · cases h
              · have hv1 := edge_snd_hasVert (StructInv.toBasic G.hstruct) ((hasEdge_symm st _ _).trans h0)
                rw [hnot_d21] at hv1; cases hv1
    exact ⟨d2', refreshAll_sound hGeo4⟩
  | d2Z rd notouch wS_s2 wN_s2 wS_r3 wN_r3 =>
    dsimp only [StripState.applyD2Step] at happ
    have hc : (!st.hasWstar && st.getExt (VId.s 2) == 2 && st.getExt (VId.r 3) == 2 &&
        st.checkWitness wS_s2 wN_s2 false (some (VId.s 2)) &&
        st.checkWitness wS_r3 wN_r3 false (some (VId.r 3))) = true := by
      by_contra hnc; rw [ite_eq_right hnc] at happ; cases happ
    rw [ite_eq_left hc] at happ
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨hws_f, hext_s2⟩, hext_r3⟩, hchk_s2⟩, hchk_r3⟩
    have hx1_f : st.hasX1 = false := by cases h : st.hasX1; rfl; have := (G.hstruct.d2_flags_ok.2.2.1 h).1; rw [hws_f] at this; cases this
    have hy1nt_f : st.hasY1nt = false := by cases h : st.hasY1nt; rfl; have := (G.hstruct.d2_flags_ok.2.2.2.1 h).1; rw [hws_f] at this; cases this
    -- Determine `st.rigidSub` from `notouch`
    have hrig_eq_W : st.installWstar.rigidSub = st.rigidSub := by
      dsimp only [StripState.installWstar]
      have hf1 := addVert_fields { st with hasWstar := true } (.d2 0) 4
      have hf2 := addEdge_fields ({ st with hasWstar := true }.addVert (.d2 0) 4) (.d2 0) (.s 2)
      have hf3 := addEdge_fields (({ st with hasWstar := true }.addVert (.d2 0) 4).addEdge (.d2 0) (.s 2)) (.d2 0) (.r 3)
      have hf4 := addSel_fields ((({ st with hasWstar := true }.addVert (.d2 0) 4).addEdge (.d2 0) (.s 2)).addEdge (.d2 0) (.r 3)) (.d2 0)
      exact hf4.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.1))
    have hrig_case : if notouch then st.rigidSub = .Znt else st.rigidSub = .Zta ∨ st.rigidSub = .Ztb := by
      cases notouch
      · simp only [Bool.false_eq_true, ↓reduceIte] at happ ⊢
        by_cases hnt : (st.installWstar.rigidSub != RigidSub.Zta && st.installWstar.rigidSub != RigidSub.Ztb) = true
        · rw [ite_eq_left hnt] at happ; cases happ
        · rw [hrig_eq_W] at hnt
          simp only [Bool.and_eq_true, rigidSub_bne_iff, not_and_or, not_not] at hnt; exact hnt
      · simp only [↓reduceIte] at happ ⊢
        by_cases hnt : (st.installWstar.rigidSub != RigidSub.Znt) = true
        · rw [ite_eq_left hnt] at happ; cases happ
        · rw [hrig_eq_W] at hnt
          by_contra hne; exact hnt ((rigidSub_bne_iff _ _).mpr hne)
    have hrig_in5 : st.rigidSub ∈ [RigidSub.Y2a, RigidSub.Y2b, RigidSub.Znt, RigidSub.Zta, RigidSub.Ztb] := by
      cases notouch
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrig_case; rcases hrig_case with h | h <;> simp [h]
      · simp only [↓reduceIte] at hrig_case; simp [hrig_case]
    have hrig_ne : st.rigidSub ≠ .none := by intro h; rw [h] at hrig_in5; simp at hrig_in5
    have hy1_f : st.hasY1 = false := by cases h : st.hasY1; rfl; have := G.hstruct.d2_flags_ok.1 h; rw [this] at hrig_in5; simp at hrig_in5
    obtain ⟨hF, hh2, _, _, _, ⟨R, hR5, hR7, hfr3⟩, hr3_v, hs2_v, hr3_c, hr3_cov, hs2_cov⟩ := postMerge_rigid_base_cov P hrig_ne
    -- Apply `detailed_force_exact_cover` to BOTH `s_2` and `r_3`, then `d2_Z_forces_wstar_and_y1`!
    have hforce_s2 := P.toDetailedSoundModel.detailed_force_exact_cover M.hmin_openNb hchk_s2
    have hforce_r3 := P.toDetailedSoundModel.detailed_force_exact_cover M.hmin_openNb hchk_r3
    have hext_s2_eq := postMerge_extSet_eq_base P (u := .s 2) (x := B.sPt 2)
      (fun h => VId.noConfusion h) (fun h => VId.noConfusion h) (by simp [canonicalEmb])
    have hext_r3_eq := postMerge_extSet_eq_base P (u := .r 3) (x := B.rPt 3)
      (fun h => VId.noConfusion h) (fun h => VId.noConfusion h) (by simp [canonicalEmb])
    have hcard_s2 : (unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3}).card = 2 := by
      have hge2 : 2 ≤ (unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3}).card := by
        have hsub := Finset.sdiff_subset_sdiff (Finset.Subset.refl (unitNbs M.X (B.sPt 2))) hs2_cov
        have hc := Finset.card_le_card hsub
        rw [← hext_s2_eq, hforce_s2.2.2.2.1, hext_s2] at hc; exact hc
      have hle2 : (unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3}).card ≤ 2 :=
        lemma_3_2_sh_ext_le_two B (Or.inl rfl) hF.1.1
      omega
    have hcard_r3 : (unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2}).card = 2 := by
      have hge2 : 2 ≤ (unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2}).card := by
        have hsub := Finset.sdiff_subset_sdiff (Finset.Subset.refl (unitNbs M.X (B.rPt 3))) hr3_cov
        have hc := Finset.card_le_card hsub
        rw [← hext_r3_eq, hforce_r3.2.2.2.1, hext_r3] at hc; exact hc
      have hle2 : (unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2}).card ≤ 2 :=
        lemma_3_2_rhp1_ext_le_two B (Or.inl rfl) hF.1.1
      omega
    obtain ⟨hw_in_s2, _, y1, hy1_sdiff, αy1, hα_lo, hα_hi, _, hy1_f_eq, hy1_touch_iff, hy1_gt⟩ :=
      d2_Z_forces_wstar_and_y1 B hF.1 hcard_s2 hcard_r3
    have hw_mem : wStarPt B ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw_in_s2).1).1
    obtain ⟨GW, hmW⟩ := installWstar_geoInv G hws_f hy1_f hx1_f hy1nt_f hrig_in5 hw_mem
    generalize st.installWstar = stW at happ GW hmW
    cases notouch with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at happ hrig_case
      have hcond_f : (stW.rigidSub != RigidSub.Zta && stW.rigidSub != RigidSub.Ztb) = false := by
        rw [hmW.2.2.2.2.2.2.1]; rcases hrig_case with h | h <;> rw [h] <;> decide
      rw [ite_eq_right (by rw [hcond_f]; decide)] at happ
      injection happ with hst'_eq; subst hst'_eq
      have hLm_mem : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ M.X := by
        rcases hrig_case with h | h
        · exact (G.hb.hD2_Zta (G.hspec.2.2.2.2.2.symm.trans h)).2.1
        · exact (G.hb.hD2_Ztb (G.hspec.2.2.2.2.2.symm.trans h)).2.1
      have hocc_Lm : ∃ d ∈ eisDirs, (stW.getAtCoord (-1 + d.1, 3 + d.2)).isSome = true := by
        refine ⟨(0, -1), by decide, ?_⟩
        have hr3_cW : stW.getCoord (.r 3) = some (-1, 2) := by
          simp only [StripState.getCoord, hmW.2.2.2.2.2.2.2.2.2.2.2]; exact hr3_c
        have hga := (getCoord_iff_getAtCoord GW.hstruct.v2c_nodup_fst GW.hstruct.v2c_nodup_snd (.r 3) (-1, 2)).mp hr3_cW
        change (stW.getAtCoord (-1, 2)).isSome = true; rw [hga]; rfl
      have hadd := addLatSite_geoInv GW (hmW.2.2.1.trans hfr3) (-1, 3) hocc_Lm hLm_mem (Or.inr (by omega))
        (fun _ => by decide)
      exact ⟨d2, refreshAll_sound hadd.1⟩
    | true =>
      simp only [↓reduceIte] at happ hrig_case
      dsimp only at hguard
      have hrigZnt : st.rigidSub = .Znt := hrig_case
      have hcond_f : (stW.rigidSub != RigidSub.Znt) = false := by rw [hmW.2.2.2.2.2.2.1, hrigZnt]; decide
      rw [ite_eq_right (by rw [hcond_f]; decide)] at happ
      injection happ with hst'_eq; subst hst'_eq
      obtain ⟨L0, _, hfr0, _, _, hL03_mem'⟩ := geoInv_atCoord_ge3 G (c := (0, 3)) (by omega) hguard
      rw [hfr3] at hfr0; injection hfr0 with hp; injection hp with hL3 _; subst hL3
      have hL03_mem : latPt (B.pPt 3) (B.eVec 3) (0, 3) ∈ M.X := hL03_mem'
      have hLm_out : latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∉ M.X :=
        (G.hb.hD2_Znt (G.hspec.2.2.2.2.2.symm.trans hrigZnt)).2
      have hy1_memX : y1 ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1_sdiff).1).1
      have hy1_nt3 : dist y1 (B.tPt 3) ≠ 1 := fun hd => hLm_out (hy1_touch_iff.mp hd ▸ hy1_memX)
      have hα_gt : Real.pi / 3 < αy1 := hy1_gt hy1_nt3
      have hy1_ne_w : y1 ≠ wStarPt B := by
        have h := (Finset.mem_sdiff.mp hy1_sdiff).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h.2.2.2
      have hnot_d22 : stW.hasVert (.d2 2) = false := by
        cases hv : stW.hasVert (.d2 2); rfl; have := GW.hstruct.valid_vid (.d2 2) hv; simp [ValidVId, hmW.2.2.2.2.2.2.2.2.2.2.1] at this
      have hr3_vW : stW.hasVert (.r 3) = true := GW.hstruct.v2c_sub (.r 3) (-1, 2)
        ((getCoord_eq_some_iff GW.hstruct.v2c_nodup_fst _ _).mp (by simp only [StripState.getCoord, hmW.2.2.2.2.2.2.2.2.2.2.2]; exact hr3_c))
      -- Build `GeoInv B b d2' s3` with `d2' := { d2 with y1Pt := y1 }`
      set d2' : ActiveD2Pts := { d2 with y1Pt := y1 }
      set s0 : StripState := { stW with hasY1nt := true }
      set s1 := s0.addVert (.d2 2) 5
      set s2 := s1.addEdge (.d2 2) (.r 3)
      set s3 := s2.addSel (.d2 2)
      rcases addVert_fields s0 (.d2 2) 5 with ⟨hf1_h, hf1_z, hf1_fr, hf1_sr, hf1_eL, hf1_eR, hf1_rig,
        hf1_y1, hf1_ws, hf1_x1, hf1_ynt, hf1_sel, hf1_edg, hf1_v2c⟩
      rcases addEdge_fields s1 (.d2 2) (.r 3) with ⟨hf2_h, hf2_z, hf2_fr, hf2_sr, hf2_eL, hf2_eR, hf2_rig,
        hf2_y1, hf2_ws, hf2_x1, hf2_ynt, hf2_v, hf2_sel, hf2_ext, hf2_v2c⟩
      rcases addSel_fields s2 (.d2 2) with ⟨hf3_h, hf3_z, hf3_fr, hf3_sr, hf3_eL, hf3_eR, hf3_rig,
        hf3_y1, hf3_ws, hf3_x1, hf3_ynt, hf3_v, hf3_edg, hf3_ext, hf3_v2c⟩
      let hB0 := StructInv.toBasic GW.hstruct
      have hs0_B : BasicInv s0 := ⟨hB0.verts_nodup, hB0.sel_nodup, hB0.sel_sub, hB0.edges_sub, hB0.edges_irrefl,
        hB0.ext_nodup, hB0.ext_keys, hB0.v2c_nodup_fst, hB0.v2c_nodup_snd, hB0.v2c_sub⟩
      have hs1_v_d2 : s1.hasVert (.d2 2) = true := (hasVert_addVert s0 (.d2 2) 5 (.d2 2)).mpr (Or.inl rfl)
      have hs1_v_r3 : s1.hasVert (.r 3) = true := (hasVert_addVert s0 (.d2 2) 5 (.r 3)).mpr (Or.inr hr3_vW)
      have hs2_v_eq : s2.verts = s1.verts := hf2_v
      have hs3_v_eq : s3.verts = s1.verts := hf3_v.trans hf2_v
      have hs3_ext_eq : s3.ext = s1.ext := hf3_ext.trans hf2_ext
      have hs2_sel_eq : s2.sel = stW.sel := hf2_sel.trans hf1_sel
      have hs3_v2c_eq : s3.v2c = stW.v2c := hf3_v2c.trans (hf2_v2c.trans hf1_v2c)
      have hs1_edg_eq : s1.edges = stW.edges := hf1_edg
      have hs3_edg_eq : s3.edges = s2.edges := hf3_edg
      have hB1 : BasicInv s1 := basicInv_addVert hs0_B (.d2 2) 5
      have hB2 : BasicInv s2 := basicInv_addEdge hB1 hs1_v_d2 hs1_v_r3
      have hB3 : BasicInv s3 := basicInv_addSel hB2 (by simpa only [StripState.hasVert, hs2_v_eq] using hs1_v_d2)
      have hm3 : s3.h = stW.h ∧ s3.z = stW.z ∧ s3.flatRun = stW.flatRun ∧ s3.srAdj = stW.srAdj ∧
          s3.eL = stW.eL ∧ s3.eR = stW.eR ∧ s3.rigidSub = stW.rigidSub ∧
          s3.hasY1 = false ∧ s3.hasWstar = true ∧ s3.hasX1 = false ∧ s3.hasY1nt = true ∧
          s3.v2c = stW.v2c :=
        ⟨hf3_h.trans (hf2_h.trans hf1_h), hf3_z.trans (hf2_z.trans hf1_z), hf3_fr.trans (hf2_fr.trans hf1_fr),
         hf3_sr.trans (hf2_sr.trans hf1_sr), hf3_eL.trans (hf2_eL.trans hf1_eL), hf3_eR.trans (hf2_eR.trans hf1_eR),
         hf3_rig.trans (hf2_rig.trans hf1_rig),
         hf3_y1.trans (hf2_y1.trans (hf1_y1.trans hmW.2.2.2.2.2.2.2.1)),
         hf3_ws.trans (hf2_ws.trans (hf1_ws.trans hmW.2.2.2.2.2.2.2.2.1)),
         hf3_x1.trans (hf2_x1.trans (hf1_x1.trans hmW.2.2.2.2.2.2.2.2.2.1)),
         hf3_ynt.trans (hf2_ynt.trans hf1_ynt), hs3_v2c_eq⟩
      have hs3_hv : ∀ u, s3.hasVert u = true ↔ u = .d2 2 ∨ stW.hasVert u = true := fun u => by
        have : s3.hasVert u = s1.hasVert u := by simp only [StripState.hasVert, hs3_v_eq]
        rw [this, hasVert_addVert]; rfl
      have hs3_sel : ∀ u, s3.isSel u = true ↔ u = .d2 2 ∨ stW.isSel u = true := fun u => by
        rw [isSel_addSel]; simp only [StripState.isSel, hs2_sel_eq]
      have hs3_he : ∀ u v, s3.hasEdge u v = true ↔
          ((u = .d2 2 ∧ v = .r 3) ∨ (u = .r 3 ∧ v = .d2 2)) ∨ stW.hasEdge u v = true := fun u v => by
        have : s3.hasEdge u v = s2.hasEdge u v := by simp only [StripState.hasEdge, hs3_edg_eq]
        rw [this, hasEdge_addEdge]
        have h1e : s1.hasEdge u v = stW.hasEdge u v := by simp only [StripState.hasEdge, hs1_edg_eq]
        rw [h1e]
        constructor
        · rintro (⟨_, hp⟩ | h0); exact Or.inl hp; exact Or.inr h0
        · rintro (hp | h0); exact Or.inl ⟨fun h => VId.noConfusion h, hp⟩; exact Or.inr h0
      have hs3_he_mono : ∀ u v, stW.hasEdge u v = true → s3.hasEdge u v = true := fun u v h => (hs3_he u v).mpr (Or.inr h)
      have hs3_ge : ∀ u, s3.hasVert u = true → s3.getExt u = if u = .d2 2 then 5 else stW.getExt u := fun u hu => by
        have hu1 : s1.hasVert u = true := by simpa only [StripState.hasVert, hs3_v_eq] using hu
        have hge1 : s3.getExt u = s1.getExt u := by simp only [StripState.getExt, hs3_ext_eq]
        rw [hge1, getExt_addVert hs0_B.ext_nodup hs0_B.ext_keys (.d2 2) 5 u hu1]
        by_cases hu2 : u = .d2 2
        · rw [ite_eq_left hu2, ite_eq_left hu2, ite_eq_right (by show ¬stW.hasVert (.d2 2) = true; rw [hnot_d22]; decide)]
        · rw [ite_eq_right hu2, ite_eq_right hu2]; rfl
      have hs3_gc : ∀ w, s3.getCoord w = stW.getCoord w := fun w => by simp only [StripState.getCoord, hs3_v2c_eq]
      have hs3_ga : ∀ c, s3.getAtCoord c = stW.getAtCoord c := fun c => by simp only [StripState.getAtCoord, hs3_v2c_eq]
      have hemb_old : ∀ u, stW.hasVert u = true → canonicalEmb B stW.flatRun d2' u = canonicalEmb B stW.flatRun d2 u :=
        fun u hu => canonicalEmb_eq_of_d2_unused (d2 := d2) (d2' := d2') GW (fun _ => rfl) (fun h => (by cases hmW.2.2.2.2.2.2.2.2.2.2.1.symm.trans h)) (fun _ => rfl) hu
      have hStruct3 : StructInv s3 := by
        refine ⟨hB3.verts_nodup, hB3.sel_nodup, hB3.sel_sub, hB3.edges_sub, hB3.edges_irrefl,
          hB3.ext_nodup, hB3.ext_keys, hB3.v2c_nodup_fst, hB3.v2c_nodup_snd, hB3.v2c_sub,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r s hv; rcases (hs3_hv (.lat r s)).mp hv with h | hv0; cases h; rw [hs3_gc]; exact GW.hstruct.lat_in_v2c r s hv0
        · intro r s hv; rcases (hs3_hv (.lat r s)).mp hv with h | hv0; cases h
          obtain ⟨d, hd, hs⟩ := GW.hstruct.lat_has_occ r s hv0; exact ⟨d, hd, by rw [hs3_ga]; exact hs⟩
        · intro u hu
          rcases (hs3_hv u).mp hu with rfl | hu0
          · exact hm3.2.2.2.2.2.2.2.2.2.2.1
          · have hv0 := GW.hstruct.valid_vid u hu0
            cases u with
            | d2 k =>
              cases k with
              | zero => exact hm3.2.2.2.2.2.2.2.2.1
              | succ k' => cases k' with
                | zero => simp [ValidVId, hmW.2.2.2.2.2.2.2.2.2.1] at hv0
                | succ k'' => cases k'' with
                  | zero => simp [ValidVId, hmW.2.2.2.2.2.2.2.2.2.2.1] at hv0
                  | succ k''' => cases k''' with
                    | zero => simp [ValidVId, hmW.2.2.2.2.2.2.2.1] at hv0
                    | succ _ => exact hv0
            | _ => simp only [ValidVId, allowedS2Bool, hm3.1, hm3.2.2.1, hm3.2.2.2.2.2.2.1] at hv0 ⊢; exact hv0
        · intro u hu
          rcases (hs3_sel u).mp hu with rfl | hu0
          · exact ⟨fun h => VId.noConfusion h, fun h => VId.noConfusion h, fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
          · have hsv := GW.hstruct.sel_valid u hu0
            exact ⟨hsv.1, hsv.2.1, fun i hi => by rw [hm3.1]; exact hsv.2.2.1 i hi, fun i hi => by rw [hm3.1]; exact hsv.2.2.2 i hi⟩
        · intro w c hm hnl; rw [hs3_v2c_eq] at hm
          obtain ⟨L', R', hfr', hLR', hR7', hok⟩ := GW.hstruct.v2c_base w c hm hnl
          refine ⟨L', R', hm3.2.2.1.trans hfr', hLR', hR7', ?_⟩
          cases w <;> simp only [hm3.1, hm3.2.2.2.2.1, hm3.2.2.2.2.2.1] at hok ⊢ <;> exact hok
        · intro r s c hm; rw [hs3_v2c_eq] at hm; exact GW.hstruct.v2c_lat_self r s c hm
        · exact ⟨fun h => (by cases hm3.2.2.2.2.2.2.2.1.symm.trans h),
            fun _ => by rw [hm3.2.2.2.2.2.2.1, hmW.2.2.2.2.2.2.1, hrigZnt]; simp,
            fun h => (by cases hm3.2.2.2.2.2.2.2.2.2.1.symm.trans h),
            fun _ => ⟨hm3.2.2.2.2.2.2.2.2.1, hm3.2.2.2.2.2.2.1.trans (hmW.2.2.2.2.2.2.1.trans hrigZnt),
              by rw [hs3_ga]; simp only [StripState.getAtCoord, hmW.2.2.2.2.2.2.2.2.2.2.2]; exact hguard⟩,
            fun hr => let ⟨R', h5, h7, hf'⟩ := GW.hstruct.d2_flags_ok.2.2.2.2 (hm3.2.2.2.2.2.2.1 ▸ hr)
              ⟨R', h5, h7, hm3.2.2.1.trans hf'⟩⟩
        · have hbp := GW.hstruct.base_present
          exact ⟨fun k h1 h8 => (hs3_hv _).mpr (Or.inr (hbp.1 k h1 h8)),
            fun j hj => (hs3_hv _).mpr (Or.inr (hbp.2.1 j hj)),
            fun i htd => (hs3_hv _).mpr (Or.inr (hbp.2.2.1 i (hm3.1 ▸ htd))),
            fun h0 hh' h23 => ⟨fun L' R' hfr' hR => (hs3_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm3.1 ▸ hh') h23).1 L' R' (hm3.2.2.1 ▸ hfr') hR)),
              fun L' R' hfr' hL => (hs3_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm3.1 ▸ hh') h23).2 L' R' (hm3.2.2.1 ▸ hfr') hL))⟩,
            fun hr => let ⟨h1, h2⟩ := hbp.2.2.2.2 (hm3.2.2.2.2.2.2.1 ▸ hr)
              ⟨by rw [hs3_gc]; exact h1, (hs3_hv _).mpr (Or.inr h2)⟩⟩
        · intro L' R' hfr'
          have hfp := GW.hstruct.flat_v2c_present L' R' (hm3.2.2.1 ▸ hfr')
          exact ⟨fun k h1 h2 => by rw [hs3_gc]; exact hfp.1 k h1 h2,
            fun j h1 h2 => by rw [hs3_gc]; exact hfp.2.1 j h1 h2,
            fun i htd h1 h2 => by rw [hs3_gc]; exact hfp.2.2 i (hm3.1 ▸ htd) h1 h2⟩
        · intro u i huv huRS hnone
          rcases (hs3_he u (.t i)).mp huv with (⟨_, h⟩ | ⟨_, h⟩) | h0
          · cases h
          · cases h
          · exact GW.hstruct.rs_t_edge_ok u i h0 huRS (by rwa [← hs3_gc])
      have hGeo3 : GeoInv B b d2' s3 := by
        refine ⟨GW.hb, hStruct3,
          ⟨hm3.1.trans GW.hspec.1, hm3.2.1.trans GW.hspec.2.1, hm3.2.2.2.1.trans GW.hspec.2.2.1,
           hm3.2.2.2.2.1.trans GW.hspec.2.2.2.1, hm3.2.2.2.2.2.1.trans GW.hspec.2.2.2.2.1,
           hm3.2.2.2.2.2.2.1.trans GW.hspec.2.2.2.2.2⟩,
          fun L' R' hfr' => GW.hfr L' R' (hm3.2.2.1 ▸ hfr'),
          ⟨fun _ => hw_mem,
           fun h => (by cases hm3.2.2.2.2.2.2.2.1.symm.trans h),
           fun h => (by cases hm3.2.2.2.2.2.2.2.2.2.1.symm.trans h),
           fun _ => ⟨hw_mem, hL03_mem, hy1_sdiff, hy1_nt3, hy1_ne_w, ⟨αy1, hα_gt, hα_hi, hy1_f_eq⟩⟩⟩,
          ?_, ?_, ?_, ?_⟩
        · intro u hu
          rcases (hs3_hv u).mp hu with rfl | hu0
          · exact ⟨y1, hy1_memX, by simp [d2', canonicalEmb]⟩
          · rw [hm3.2.2.1, hemb_old u hu0]; exact GW.verts_mem u hu0
        · intro u v huv
          rcases (hs3_he u v).mp huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h0
          · exact Or.inl ⟨y1, B.rPt 3, by simp [d2', canonicalEmb], by simp [canonicalEmb],
              by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1_sdiff).1).2⟩
          · exact Or.inl ⟨B.rPt 3, y1, by simp [canonicalEmb], by simp [d2', canonicalEmb],
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1_sdiff).1).2⟩
          · have hu_v0 : stW.hasVert u = true := by
              obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hasEdge_iff stW u v).mp h0
              exact (GW.hstruct.edges_sub e he).1; exact (GW.hstruct.edges_sub e he).2
            have hv_v0 : stW.hasVert v = true := by
              obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hasEdge_iff stW u v).mp h0
              exact (GW.hstruct.edges_sub e he).2; exact (GW.hstruct.edges_sub e he).1
            rcases GW.edge_spec u v h0 with ⟨x1', x2', hx1', hx2', hd⟩ | hsp
            · exact Or.inl ⟨x1', x2', by rw [hm3.2.2.1, hemb_old u hu_v0]; exact hx1',
                by rw [hm3.2.2.1, hemb_old v hv_v0]; exact hx2', hd⟩
            · right
              have lift : ∀ (a b : VId), stW.hasVert a = true →
                  ((a = .p (-1) ∧ b = .q 0) ∨
                   (∃ i, b = .t i ∧ isTDef stW.h i = true ∧ (canonicalEmb B stW.flatRun d2 a = some (B.rPt i) ∨ canonicalEmb B stW.flatRun d2 a = some (B.sPt (i + 1)))) ∨
                   (∃ L' R' cw k, stW.flatRun = some (L', R') ∧ isLat a = true ∧ stW.getCoord a = some cw ∧ b = .q k ∧
                     ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                      (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
                   (a = .d2 1 ∧ b = .t 1) ∨ (a = .d2 3 ∧ b = .lat (-1) 3)) →
                  ((a = .p (-1) ∧ b = .q 0) ∨
                   (∃ i, b = .t i ∧ isTDef s3.h i = true ∧ (canonicalEmb B s3.flatRun d2' a = some (B.rPt i) ∨ canonicalEmb B s3.flatRun d2' a = some (B.sPt (i + 1)))) ∨
                   (∃ L' R' cw k, s3.flatRun = some (L', R') ∧ isLat a = true ∧ s3.getCoord a = some cw ∧ b = .q k ∧
                     ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                      (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
                   (a = .d2 1 ∧ b = .t 1) ∨ (a = .d2 3 ∧ b = .lat (-1) 3)) := by
                intro a b ha h1'
                rcases h1' with h1' | ⟨i, h1', h2', h3'⟩ | ⟨L', R', cw, k, h1', h2', h3', h4', h5'⟩ | h1' | h1'
                · exact Or.inl h1'
                · exact Or.inr (Or.inl ⟨i, h1', by rw [hm3.1]; exact h2', by rw [hm3.2.2.1, hemb_old a ha]; exact h3'⟩)
                · exact Or.inr (Or.inr (Or.inl ⟨L', R', cw, k, hm3.2.2.1.trans h1', h2', (hs3_gc a).trans h3', h4', h5'⟩))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h1')))
                · exact Or.inr (Or.inr (Or.inr (Or.inr h1')))
              exact hsp.elim (fun h1' => Or.inl (lift u v hu_v0 h1')) (fun h1' => Or.inr (lift v u hv_v0 h1'))
        · intro u x husel huemb
          have huv := hB3.sel_sub u husel
          rw [hs3_ge u huv]
          rcases (hs3_sel u).mp husel with rfl | husel0
          · rw [ite_eq_left rfl]
            have hx : x = y1 := by simp [d2', canonicalEmb] at huemb; exact huemb.symm
            subst x
            have hr3_in : B.rPt 3 ∈ unitNbs M.X y1 ∩ embedVOf (canonicalEmb B s3.flatRun d2') (s3.neighbors (.d2 2)) :=
              Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨B.rPt_mem (by omega) (by omega),
                  by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1_sdiff).1).2⟩,
                (mem_embedVOf ..).mpr ⟨.r 3, (mem_neighbors_iff s3 _ _).mpr ((hs3_he _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))), by simp [canonicalEmb]⟩⟩
            have hcard1 : 1 ≤ (unitNbs M.X y1 ∩ embedVOf (canonicalEmb B s3.flatRun d2') (s3.neighbors (.d2 2))).card :=
              Finset.card_pos.mpr ⟨B.rPt 3, hr3_in⟩
            have hdeg6 := M.deg_le_six hy1_memX
            have hsdiff := Finset.card_sdiff_add_card_inter (unitNbs M.X y1)
              (embedVOf (canonicalEmb B s3.flatRun d2') (s3.neighbors (.d2 2)))
            omega
          · have huv0 := GW.hstruct.sel_sub u husel0
            have hne : u ≠ .d2 2 := fun h => by rw [h, hnot_d22] at huv0; cases huv0
            rw [ite_eq_right hne]
            have hsub : unitNbs M.X x \ embedVOf (canonicalEmb B s3.flatRun d2') (s3.neighbors u) ⊆
                unitNbs M.X x \ embedVOf (canonicalEmb B stW.flatRun d2) (stW.neighbors u) := by
              refine Finset.sdiff_subset_sdiff (Finset.Subset.refl _) fun w hw => ?_
              rw [mem_embedVOf] at hw ⊢
              obtain ⟨z, hz, hze⟩ := hw
              have hz_v0 : stW.hasVert z = true := edge_snd_hasVert (StructInv.toBasic GW.hstruct) ((mem_neighbors_iff stW u z).mp hz)
              exact ⟨z, (mem_neighbors_iff s3 u z).mpr (hs3_he_mono u z ((mem_neighbors_iff stW u z).mp hz)),
                by rw [hm3.2.2.1, hemb_old z hz_v0]; exact hze⟩
            exact (Finset.card_le_card hsub).trans (GW.ext_bound u x husel0 (by rw [← hemb_old u huv0, ← hm3.2.2.1]; exact huemb))
        · have he := GW.hess
          refine ⟨fun i h1 h5 => ?_, ?_, fun i htd => ?_, fun h0 hh' h23 => ?_, ?_⟩
          · have hq := he.q_nbs i h1 h5
            have hve : ∀ w, stW.hasEdge (.q i) w = true → stW.hasVert w = true := fun w hw => edge_snd_hasVert (StructInv.toBasic GW.hstruct) hw
            exact ⟨hs3_he_mono _ _ hq.1, hs3_he_mono _ _ hq.2.1,
              fun hz => hs3_he_mono _ _ (hq.2.2.1 (hm3.2.1 ▸ hz)),
              fun hz => hs3_he_mono _ _ (hq.2.2.2.1 (hm3.2.1 ▸ hz)),
              (let ⟨ws, e1, e2⟩ := hq.2.2.2.2.1; ⟨ws, hs3_he_mono _ _ e1, (by rw [hm3.2.2.1, hemb_old ws (hve ws e1)]; exact e2)⟩),
              (let ⟨wr, e1, e2⟩ := hq.2.2.2.2.2; ⟨wr, hs3_he_mono _ _ e1, (by rw [hm3.2.2.1, hemb_old wr (hve wr e1)]; exact e2)⟩)⟩
          · have hq6 := he.q6_nbs
            exact ⟨hs3_he_mono _ _ hq6.1, hs3_he_mono _ _ hq6.2.1,
              fun hz => hs3_he_mono _ _ (hq6.2.2.1 (hm3.2.1 ▸ hz)),
              fun hz => hs3_he_mono _ _ (hq6.2.2.2 (hm3.2.1 ▸ hz))⟩
          · have ht := he.t_nbs i (hm3.1 ▸ htd)
            have hve : ∀ w, stW.hasEdge (.t i) w = true → stW.hasVert w = true := fun w hw => edge_snd_hasVert (StructInv.toBasic GW.hstruct) hw
            exact ⟨hs3_he_mono _ _ ht.1, hs3_he_mono _ _ ht.2.1,
              fun hd => (let ⟨wr, h1, h2⟩ := ht.2.2.1 hd; ⟨wr, hs3_he_mono _ _ h1, (by rw [hm3.2.2.1, hemb_old wr (hve wr h1)]; exact h2)⟩),
              fun hd => (let ⟨ws, h1, h2⟩ := ht.2.2.2 hd; ⟨ws, hs3_he_mono _ _ h1, (by rw [hm3.2.2.1, hemb_old ws (hve ws h1)]; exact h2)⟩)⟩
          · have hb' := he.brk_nbs h0 (hm3.1 ▸ hh') h23
            refine ⟨?_, ?_⟩
            · obtain ⟨ws, h1, h2, h3, h4, h5⟩ := hb'.1
              exact ⟨ws, (hs3_hv _).mpr (Or.inr h1), (by rw [hm3.2.2.1, hemb_old ws h1]; exact h2), hs3_he_mono _ _ h3,
                fun hd => hs3_he_mono _ _ (h4 hd),
                fun hd => (let ⟨wr, e1, e2⟩ := h5 hd
                  have hwr_v : stW.hasVert wr = true := edge_snd_hasVert (StructInv.toBasic GW.hstruct) e1
                  ⟨wr, hs3_he_mono _ _ e1, (by rw [hm3.2.2.1, hemb_old wr hwr_v]; exact e2)⟩)⟩
            · obtain ⟨wr, h1, h2, h3, h4, h5⟩ := hb'.2
              exact ⟨wr, (hs3_hv _).mpr (Or.inr h1), (by rw [hm3.2.2.1, hemb_old wr h1]; exact h2), hs3_he_mono _ _ h3,
                fun hd => hs3_he_mono _ _ (h4 hd),
                fun hd => (let ⟨ws, e1, e2⟩ := h5 hd
                  have hws_v : stW.hasVert ws = true := edge_snd_hasVert (StructInv.toBasic GW.hstruct) e1
                  ⟨ws, hs3_he_mono _ _ e1, (by rw [hm3.2.2.1, hemb_old ws hws_v]; exact e2)⟩)⟩
          · refine ⟨fun h => (by cases hm3.2.2.2.2.2.2.2.1.symm.trans h),
              fun _ => ⟨hs3_he_mono _ _ (he.d2_edges.2.1 hmW.2.2.2.2.2.2.2.2.1).1,
                hs3_he_mono _ _ (he.d2_edges.2.1 hmW.2.2.2.2.2.2.2.2.1).2⟩,
              fun h => (by cases hm3.2.2.2.2.2.2.2.2.2.1.symm.trans h),
              fun _ => (hs3_he _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩
      exact ⟨d2', refreshAll_sound hGeo3⟩

/-! ## Section 5: Round Replay, Trace Replay, & Master Leaf Contradiction -/

/-- **Master One-Round Soundness Theorem:**
If `ExistsPostMergeInv B b st` and `checkRoundWellFormed st rdSteps = some st'`, then
`replayRound st rdSteps = some st'` AND `ExistsPostMergeInv B b st'`! -/
theorem checkRoundWellFormed_sound {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {st st' : StripState} (hinv : ExistsPostMergeInv B b st) (rdSteps : List TraceStep)
    (hwf : checkRoundWellFormed st rdSteps = some st') :
    replayRound st rdSteps = some st' ∧ ExistsPostMergeInv B b st' := by
  obtain ⟨d2, P⟩ := hinv
  dsimp only [checkRoundWellFormed] at hwf
  dsimp only [replayRound]
  set latSteps := rdSteps.filter isLatticeStep
  set d2Steps := rdSteps.filter (fun s => !isLatticeStep s)
  split at hwf
  · cases hwf
  · rename_i acts hlat
    split at hwf
    · cases hwf
    · rename_i s1 hphaseB
      obtain ⟨hlat_rep, P1⟩ := round_latSteps_sound P latSteps hlat hphaseB
      -- Induction over `d2Steps`
      let d2g : StripState → TraceStep → Bool := fun s step =>
        match step with
        | .d2Z _ true _ _ _ _ => (s.getAtCoord (0, 3)).isSome
        | .d2X1 _ _ _ => s.rigidSub != .Znt
        | _ => true
      have hnone_d2 : ∀ (steps : List TraceStep),
          steps.foldl (fun (acc : Option StripState) step =>
            match acc with
            | none => none
            | some s => if d2g s step then s.applyD2Step step else none) none = none := by
        intro steps; induction steps with
        | nil => rfl
        | cons _ rest ih => simp only [List.foldl_cons]; exact ih
      have hfold_d2 : ∀ (steps : List TraceStep) (s s_out : StripState),
          ExistsPostMergeInv B b s →
          steps.foldl (fun (acc : Option StripState) step =>
            match acc with
            | none => none
            | some s => if d2g s step then s.applyD2Step step else none) (some s) = some s_out →
          steps.foldl (fun (acc : Option StripState) step =>
            match acc with | some s => s.applyD2Step step | none => none) (some s) = some s_out ∧
          ExistsPostMergeInv B b s_out := by
        intro steps; induction steps with
        | nil =>
          intro s s_out hs heq
          simp only [List.foldl_nil, Option.some.injEq] at heq ⊢
          subst heq; exact ⟨rfl, hs⟩
        | cons step rest ih =>
          intro s s_out hs heq
          simp only [List.foldl_cons] at heq ⊢
          by_cases hg : d2g s step = true
          · rw [ite_eq_left hg] at heq
            cases happ : s.applyD2Step step with
            | none => rw [happ] at heq; rw [hnone_d2] at heq; cases heq
            | some s_next =>
              rw [happ] at heq
              obtain ⟨d2s, Ps⟩ := hs
              exact ih s_next s_out (applyD2Step_sound Ps hg happ) heq
          · rw [ite_eq_right hg] at heq; rw [hnone_d2] at heq; cases heq
      split
      · rename_i hnone; exact absurd (hnone.symm.trans hlat_rep) (by simp)
      · rename_i acts' hsome
        have hacts_eq : acts' = acts := Option.some.inj (hsome.symm.trans hlat_rep)
        subst hacts_eq
        split
        · rename_i hnone2; exact absurd (hnone2.symm.trans hphaseB) (by simp)
        · rename_i s1' hsome2
          have hs1_eq : s1' = s1 := Option.some.inj (hsome2.symm.trans hphaseB)
          subst s1'
          exact hfold_d2 d2Steps s1 st' ⟨d2, P1⟩ hwf

/-- **Master Leaf Contradiction Theorem:**
Every well-formed, certificate-verified leaf `(b, leaf)` matching `BucketHyp B b` and `leaf.z = B.zMask`
yields an immediate `False` contradiction against `M.hmin_openNb`! -/
theorem leaf_wf_contradiction {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {leaf : LeafCert} (hb : BucketHyp B b) (hz : leaf.z = B.zMask)
    (hwf : verifyLeafWellFormed b leaf = true)
    (hver : verifyLeaf b leaf = true) : False := by
  unfold verifyLeafWellFormed at hwf
  set rigidOk : Bool :=
    if (bucketSpec b).2.2.2.2 == .none then true
    else match leaf.fr with
      | some (3, R) => decide (5 ≤ R) && decide (R ≤ 7)
      | _ => false
  have hrig_t : rigidOk = true := by
    cases hr : rigidOk
    · dsimp only at hwf; change (if !rigidOk then false else _) = true at hwf; rw [hr] at hwf; cases hwf
    · rfl
  dsimp only at hwf
  change (if !rigidOk then false else _) = true at hwf
  rw [hrig_t, Bool.not_true, ite_eq_right (by decide)] at hwf
  have hrigid : (bucketSpec b).2.2.2.2 ≠ .none → ∃ R, 5 ≤ R ∧ R ≤ 7 ∧ leaf.fr = some (3, R) := by
    intro hne
    have hneq_f : ((bucketSpec b).2.2.2.2 == .none) = false := by
      cases h : ((bucketSpec b).2.2.2.2 == .none); rfl; exact (hne ((rigidSub_beq_iff _ _).mp h)).elim
    dsimp only [rigidOk] at hrig_t
    rw [ite_eq_right (by rw [hneq_f]; decide)] at hrig_t
    cases hfr_c : leaf.fr with
    | none => rw [hfr_c] at hrig_t; cases hrig_t
    | some p =>
      rcases p with ⟨L, R⟩
      rw [hfr_c] at hrig_t
      cases L with
      | zero => cases hrig_t
      | succ L1 => cases L1 with
        | zero => cases hrig_t
        | succ L2 => cases L2 with
          | zero => cases hrig_t
          | succ L3 => cases L3 with
            | zero =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrig_t
              exact ⟨R, hrig_t.1, hrig_t.2, rfl⟩
            | succ _ => cases hrig_t
  cases hinit : StripState.initState b leaf.z leaf.fr with
  | none => rw [hinit] at hwf; cases hwf
  | some st0 =>
    rw [hinit] at hwf
    dsimp only at hwf
    have hinv0 : ExistsPostMergeInv B b st0 := initState_sound hb hz hrigid hinit
    dsimp only [verifyLeaf] at hver
    rw [hinit] at hver
    dsimp only at hver
    -- Show `∃ stEnd, replayTrace st0 leaf.trace = some stEnd ∧ ExistsPostMergeInv B b stEnd`
    have htrace : ∃ stEnd, replayTrace st0 leaf.trace = some stEnd ∧ ExistsPostMergeInv B b stEnd := by
      dsimp only [replayTrace]
      by_cases hemp : leaf.trace.isEmpty = true
      · rw [ite_eq_left hemp]; exact ⟨st0, rfl, hinv0⟩
      · rw [ite_eq_right hemp] at hwf ⊢
        set maxRd := leaf.trace.foldl (fun m s => max m (stepRound s)) 0
        have hnone_rd : ∀ (rds : List Nat),
            rds.foldl (fun (acc : Option StripState) rd =>
              match acc with
              | none => none
              | some s =>
                let rdSteps := leaf.trace.filter (fun stp => stepRound stp == rd)
                if rdSteps.isEmpty then some s else checkRoundWellFormed s rdSteps) none = none := by
          intro rds; induction rds with
          | nil => rfl
          | cons _ rest ih => simp only [List.foldl_cons]; exact ih
        have hfold_rd : ∀ (rds : List Nat) (s s_out : StripState),
            ExistsPostMergeInv B b s →
            rds.foldl (fun (acc : Option StripState) rd =>
              match acc with
              | none => none
              | some s =>
                let rdSteps := leaf.trace.filter (fun stp => stepRound stp == rd)
                if rdSteps.isEmpty then some s else checkRoundWellFormed s rdSteps) (some s) = some s_out →
            rds.foldl (fun (acc : Option StripState) rd =>
              match acc with
              | none => none
              | some s =>
                let rdSteps := leaf.trace.filter (fun stp => stepRound stp == rd)
                if rdSteps.isEmpty then some s else replayRound s rdSteps) (some s) = some s_out ∧
            ExistsPostMergeInv B b s_out := by
          intro rds; induction rds with
          | nil =>
            intro s s_out hs heq
            simp only [List.foldl_nil, Option.some.injEq] at heq ⊢
            subst heq; exact ⟨rfl, hs⟩
          | cons rd rest ih =>
            intro s s_out hs heq
            simp only [List.foldl_cons] at heq ⊢
            set rdSteps := leaf.trace.filter (fun stp => stepRound stp == rd)
            by_cases hr_emp : rdSteps.isEmpty = true
            · rw [ite_eq_left hr_emp] at heq ⊢; exact ih s s_out hs heq
            · rw [ite_eq_right hr_emp] at heq ⊢
              cases hcr : checkRoundWellFormed s rdSteps with
              | none => rw [hcr] at heq; rw [hnone_rd] at heq; cases heq
              | some s_next =>
                rw [hcr] at heq
                obtain ⟨hrep, hinv_next⟩ := checkRoundWellFormed_sound hs rdSteps hcr
                rw [hrep]
                exact ih s_next s_out hinv_next heq
        obtain ⟨stEnd, hwf_end⟩ := Option.isSome_iff_exists.mp hwf
        obtain ⟨hrep_end, hinv_end⟩ := hfold_rd (List.range (maxRd + 1)) st0 stEnd hinv0 hwf_end
        exact ⟨stEnd, hrep_end, hinv_end⟩
    obtain ⟨stEnd, hrep_eq, d2End, PEnd⟩ := htrace
    rw [hrep_eq] at hver
    dsimp only at hver
    exact PEnd.toDetailedSoundModel.detailed_final_contradiction M.hmin_openNb hver

end Erdos1066.Lower5_19.Steps

