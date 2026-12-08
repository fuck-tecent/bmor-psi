import Conjectures.Erdos.P1066.Lower519Preservation
import Conjectures.Erdos.P1066.Lower519StepsP2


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

/-- Helper: adding one verified lattice site `nc` (when unoccupied) preserves `GeoInv` and grows `v2c` monotonically. -/
lemma addLatSite_geoInv {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    {L R : Nat} (hfr : st.flatRun = some (L, R)) (nc : Int × Int)
    (hocc : ∃ d ∈ eisDirs, (st.getAtCoord (nc.1 + d.1, nc.2 + d.2)).isSome = true)
    (hmem : latPt (B.pPt (L : Int)) (B.eVec L) nc ∈ M.X)
    (hs2 : (nc.2 = 2 ∧ allowedS2Bool st nc.1 = true) ∨ 3 ≤ nc.2)
    (hd2 : st.rigidSub ≠ .none → nc ∈ allD2LatCoords) :
    let st' := if (st.getAtCoord nc).isSome then st
               else let nm := VId.lat nc.1 nc.2
                    ((st.addVert nm 6).addSel nm).regCoord nm nc
    GeoInv B b d2 st' ∧
    (st'.h = st.h ∧ st'.z = st.z ∧ st'.flatRun = st.flatRun ∧ st'.srAdj = st.srAdj ∧
     st'.eL = st.eL ∧ st'.eR = st.eR ∧ st'.rigidSub = st.rigidSub ∧
     st'.hasY1 = st.hasY1 ∧ st'.hasWstar = st.hasWstar ∧ st'.hasX1 = st.hasX1 ∧ st'.hasY1nt = st.hasY1nt ∧
     st'.edges = st.edges) ∧
    (∀ w c, (w, c) ∈ st.v2c → (w, c) ∈ st'.v2c) := by
  dsimp only
  by_cases hpres : (st.getAtCoord nc).isSome = true
  · rw [ite_eq_left hpres]
    exact ⟨G, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ h => h⟩
  · rw [ite_eq_right hpres]
    have hnone : st.getAtCoord nc = none := by
      cases h : st.getAtCoord nc; rfl; rw [h] at hpres; exact (hpres rfl).elim
    set nm := VId.lat nc.1 nc.2
    have hnot_v : st.hasVert nm = false := by
      cases hv : st.hasVert nm
      · rfl
      · exfalso
        have hgc := G.hstruct.lat_in_v2c nc.1 nc.2 hv
        have hga := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd nm nc).mp hgc
        rw [hnone] at hga; cases hga
    have hnot_v2c_w : ∀ c, (nm, c) ∉ st.v2c := fun c hm => by
      have hv := G.hstruct.v2c_sub nm c hm; rw [hnot_v] at hv; cases hv
    have hnot_v2c_c : ∀ w, (w, nc) ∉ st.v2c := fun w hm => by
      have hga := (getAtCoord_eq_some_iff G.hstruct.v2c_nodup_snd nc w).mpr hm
      rw [hnone] at hga; cases hga
    set s1 := st.addVert nm 6
    set s2 := s1.addSel nm
    set s3 := s2.regCoord nm nc
    rcases addVert_fields st nm 6 with ⟨hf1_h, hf1_z, hf1_fr, hf1_sr, hf1_eL, hf1_eR, hf1_rig,
      hf1_y1, hf1_ws, hf1_x1, hf1_ynt, hf1_sel, hf1_edg, hf1_v2c⟩
    rcases addSel_fields s1 nm with ⟨hf2_h, hf2_z, hf2_fr, hf2_sr, hf2_eL, hf2_eR, hf2_rig,
      hf2_y1, hf2_ws, hf2_x1, hf2_ynt, hf2_v, hf2_edg, hf2_ext, hf2_v2c⟩
    rcases regCoord_fields s2 nm nc with ⟨hf3_h, hf3_z, hf3_fr, hf3_sr, hf3_eL, hf3_eR, hf3_rig,
      hf3_y1, hf3_ws, hf3_x1, hf3_ynt, hf3_v, hf3_sel, hf3_edg, hf3_ext⟩
    have hs2_v_eq : s2.verts = s1.verts := hf2_v
    have hs3_v_eq : s3.verts = s1.verts := hf3_v.trans hf2_v
    have hs3_sel_eq : s3.sel = s2.sel := hf3_sel
    have hs1_sel_eq : s1.sel = st.sel := hf1_sel
    have hs3_ext_eq : s3.ext = s1.ext := hf3_ext.trans hf2_ext
    have hs1_v : s1.hasVert nm = true := (hasVert_addVert st nm 6 nm).mpr (Or.inl rfl)
    have hB1 : BasicInv s1 := basicInv_addVert (StructInv.toBasic G.hstruct) nm 6
    have hB2 : BasicInv s2 := basicInv_addSel hB1 hs1_v
    have hB3 : BasicInv s3 := basicInv_regCoord hB2 nc (by simpa only [StripState.hasVert, hs2_v_eq] using hs1_v)
    have hm3 : s3.h = st.h ∧ s3.z = st.z ∧ s3.flatRun = st.flatRun ∧ s3.srAdj = st.srAdj ∧
        s3.eL = st.eL ∧ s3.eR = st.eR ∧ s3.rigidSub = st.rigidSub ∧
        s3.hasY1 = st.hasY1 ∧ s3.hasWstar = st.hasWstar ∧ s3.hasX1 = st.hasX1 ∧ s3.hasY1nt = st.hasY1nt ∧
        s3.edges = st.edges :=
      ⟨hf3_h.trans (hf2_h.trans hf1_h),
       hf3_z.trans (hf2_z.trans hf1_z),
       hf3_fr.trans (hf2_fr.trans hf1_fr),
       hf3_sr.trans (hf2_sr.trans hf1_sr),
       hf3_eL.trans (hf2_eL.trans hf1_eL),
       hf3_eR.trans (hf2_eR.trans hf1_eR),
       hf3_rig.trans (hf2_rig.trans hf1_rig),
       hf3_y1.trans (hf2_y1.trans hf1_y1),
       hf3_ws.trans (hf2_ws.trans hf1_ws),
       hf3_x1.trans (hf2_x1.trans hf1_x1),
       hf3_ynt.trans (hf2_ynt.trans hf1_ynt),
       hf3_edg.trans (hf2_edg.trans hf1_edg)⟩
    have hs3_hv : ∀ u, s3.hasVert u = true ↔ u = nm ∨ st.hasVert u = true := fun u => by
      have : s3.hasVert u = s1.hasVert u := by simp only [StripState.hasVert, hs3_v_eq]
      rw [this, hasVert_addVert]
    have hs3_sel : ∀ u, s3.isSel u = true ↔ u = nm ∨ st.isSel u = true := fun u => by
      have : s3.isSel u = s2.isSel u := by simp only [StripState.isSel, hs3_sel_eq]
      rw [this, isSel_addSel]; simp only [StripState.isSel, hs1_sel_eq]
    have hs2_v2c_eq : s2.v2c = st.v2c := hf2_v2c.trans hf1_v2c
    have hs3_v2c : ∀ w c, (w, c) ∈ s3.v2c ↔ (w = nm ∧ c = nc) ∨ (w, c) ∈ st.v2c := fun w c => by
      rw [mem_v2c_regCoord, hs2_v2c_eq]
      constructor
      · rintro (h | ⟨hm, _, _⟩); exact Or.inl h; exact Or.inr hm
      · rintro (h | hm)
        · exact Or.inl h
        · exact Or.inr ⟨hm, fun heq => hnot_v2c_w c (heq ▸ hm), fun heq => hnot_v2c_c w (heq ▸ hm)⟩
    have hs3_v2c_mono : ∀ w c, (w, c) ∈ st.v2c → (w, c) ∈ s3.v2c := fun w c hm => (hs3_v2c w c).mpr (Or.inr hm)
    have hs3_gc_mono : ∀ w c, st.getCoord w = some c → s3.getCoord w = some c := fun w c hgc =>
      (getCoord_eq_some_iff hB3.v2c_nodup_fst w c).mpr
        (hs3_v2c_mono w c ((getCoord_eq_some_iff G.hstruct.v2c_nodup_fst w c).mp hgc))
    have hs3_ga_mono : ∀ c w, st.getAtCoord c = some w → s3.getAtCoord c = some w := fun c w hga =>
      (getAtCoord_eq_some_iff hB3.v2c_nodup_snd c w).mpr
        (hs3_v2c_mono w c ((getAtCoord_eq_some_iff G.hstruct.v2c_nodup_snd c w).mp hga))
    have hs3_ga_isSome : ∀ c, (st.getAtCoord c).isSome = true → (s3.getAtCoord c).isSome = true := fun c hs => by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
      rw [hs3_ga_mono c w hw]; rfl
    have hs3_he : ∀ u v, s3.hasEdge u v = st.hasEdge u v := fun u v => by simp only [StripState.hasEdge, hm3.2.2.2.2.2.2.2.2.2.2.2]
    have hs3_nb : ∀ u, s3.neighbors u = st.neighbors u := fun u => by simp only [StripState.neighbors, hm3.2.2.2.2.2.2.2.2.2.2.2]
    have hs3_ge : ∀ u, s3.hasVert u = true → s3.getExt u = if u = nm then 6 else st.getExt u := fun u hu => by
      have hu1 : s1.hasVert u = true := by simpa only [StripState.hasVert, hs3_v_eq] using hu
      have hge1 : s3.getExt u = s1.getExt u := by simp only [StripState.getExt, hs3_ext_eq]
      rw [hge1, getExt_addVert G.hstruct.ext_nodup G.hstruct.ext_keys nm 6 u hu1]
      by_cases hunm : u = nm
      · rw [ite_eq_left hunm, ite_eq_left hunm, ite_eq_right (by rw [hnot_v]; decide)]
      · rw [ite_eq_right hunm, ite_eq_right hunm]
    -- Build `StructInv s3`
    have hStruct3 : StructInv s3 := by
      refine ⟨hB3.verts_nodup, hB3.sel_nodup, hB3.sel_sub, hB3.edges_sub, hB3.edges_irrefl,
        hB3.ext_nodup, hB3.ext_keys, hB3.v2c_nodup_fst, hB3.v2c_nodup_snd, hB3.v2c_sub,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r s hv
        rcases (hs3_hv (.lat r s)).mp hv with heq | hv0
        · dsimp only [nm] at heq; injection heq with hr hs; subst hr; subst hs
          exact (getCoord_eq_some_iff hB3.v2c_nodup_fst (.lat nc.1 nc.2) nc).mpr ((hs3_v2c _ _).mpr (Or.inl ⟨rfl, rfl⟩))
        · exact hs3_gc_mono _ _ (G.hstruct.lat_in_v2c r s hv0)
      · intro r s hv
        rcases (hs3_hv (.lat r s)).mp hv with heq | hv0
        · dsimp only [nm] at heq; injection heq with hr hs; subst hr; subst hs
          obtain ⟨d, hd, hsome⟩ := hocc
          exact ⟨d, hd, hs3_ga_isSome _ hsome⟩
        · obtain ⟨d, hd, hsome⟩ := G.hstruct.lat_has_occ r s hv0
          exact ⟨d, hd, hs3_ga_isSome _ hsome⟩
      · intro u hu
        rcases (hs3_hv u).mp hu with rfl | hu0
        · refine ⟨by rw [hm3.2.2.1, hfr]; rfl, ?_, by rw [hm3.2.2.2.2.2.2.1]; exact hd2⟩
          rcases hs2 with ⟨h2, ha⟩ | h3
          · left; exact ⟨h2, by simpa only [allowedS2Bool, hm3.2.2.1, hm3.1] using ha⟩
          · exact Or.inr h3
        · have hv0 := G.hstruct.valid_vid u hu0
          cases u <;> simp only [ValidVId, allowedS2Bool, hm3.1, hm3.2.2.1, hm3.2.2.2.2.2.2.1,
            hm3.2.2.2.2.2.2.2.1, hm3.2.2.2.2.2.2.2.2.1, hm3.2.2.2.2.2.2.2.2.2.1,
            hm3.2.2.2.2.2.2.2.2.2.2.1] at hv0 ⊢ <;> exact hv0
      · intro u hu
        rcases (hs3_sel u).mp hu with rfl | hu0
        · exact ⟨fun h => VId.noConfusion h, fun h => VId.noConfusion h, fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
        · have hsv := G.hstruct.sel_valid u hu0
          exact ⟨hsv.1, hsv.2.1, fun i hi => by rw [hm3.1]; exact hsv.2.2.1 i hi, fun i hi => by rw [hm3.1]; exact hsv.2.2.2 i hi⟩
      · intro w c hm hnl
        rcases (hs3_v2c w c).mp hm with ⟨rfl, _⟩ | hm0
        · simp [nm, isLat] at hnl
        · obtain ⟨L', R', hfr', hLR', hR7', hok⟩ := G.hstruct.v2c_base w c hm0 hnl
          refine ⟨L', R', hm3.2.2.1.trans hfr', hLR', hR7', ?_⟩
          cases w <;> simp only [hm3.1, hm3.2.2.2.2.1, hm3.2.2.2.2.2.1] at hok ⊢ <;> exact hok
      · intro r s c hm
        rcases (hs3_v2c (.lat r s) c).mp hm with ⟨heq, rfl⟩ | hm0
        · dsimp only [nm] at heq; injection heq with hr hs; subst hr; subst hs; rfl
        · exact G.hstruct.v2c_lat_self r s c hm0
      · have hd := G.hstruct.d2_flags_ok
        exact ⟨fun h => hm3.2.2.2.2.2.2.1 ▸ hd.1 (hm3.2.2.2.2.2.2.2.1 ▸ h),
          fun h => hm3.2.2.2.2.2.2.1 ▸ hd.2.1 (hm3.2.2.2.2.2.2.2.2.1 ▸ h),
          fun h => let ⟨h1, h2⟩ := hd.2.2.1 (hm3.2.2.2.2.2.2.2.2.2.1 ▸ h)
            ⟨hm3.2.2.2.2.2.2.2.2.1.trans h1, hm3.2.2.2.2.2.2.1 ▸ h2⟩,
          fun h => let ⟨h1, h2, h3⟩ := hd.2.2.2.1 (hm3.2.2.2.2.2.2.2.2.2.2.1 ▸ h)
            ⟨hm3.2.2.2.2.2.2.2.2.1.trans h1, hm3.2.2.2.2.2.2.1.trans h2, hs3_ga_isSome (0, 3) h3⟩,
          fun hr => let ⟨R', h5, h7, hf'⟩ := hd.2.2.2.2 (hm3.2.2.2.2.2.2.1 ▸ hr)
            ⟨R', h5, h7, hm3.2.2.1.trans hf'⟩⟩
      · have hbp := G.hstruct.base_present
        exact ⟨fun k h1 h8 => (hs3_hv _).mpr (Or.inr (hbp.1 k h1 h8)),
          fun j hj => (hs3_hv _).mpr (Or.inr (hbp.2.1 j hj)),
          fun i htd => (hs3_hv _).mpr (Or.inr (hbp.2.2.1 i (hm3.1 ▸ htd))),
          fun h0 hh' h23 => ⟨fun L' R' hfr' hR => (hs3_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm3.1 ▸ hh') h23).1 L' R' (hm3.2.2.1 ▸ hfr') hR)),
            fun L' R' hfr' hL => (hs3_hv _).mpr (Or.inr ((hbp.2.2.2.1 h0 (hm3.1 ▸ hh') h23).2 L' R' (hm3.2.2.1 ▸ hfr') hL))⟩,
          fun hr => let ⟨h1, h2⟩ := hbp.2.2.2.2 (hm3.2.2.2.2.2.2.1 ▸ hr)
            ⟨hs3_gc_mono _ _ h1, (hs3_hv _).mpr (Or.inr h2)⟩⟩
      · intro L' R' hfr'
        have hfp := G.hstruct.flat_v2c_present L' R' (hm3.2.2.1 ▸ hfr')
        exact ⟨fun k h1 h2 => hs3_gc_mono _ _ (hfp.1 k h1 h2),
          fun j h1 h2 => hs3_gc_mono _ _ (hfp.2.1 j h1 h2),
          fun i htd h1 h2 => hs3_gc_mono _ _ (hfp.2.2 i (hm3.1 ▸ htd) h1 h2)⟩
      · intro u i huv huRS hnone'
        have hnone0 : st.getCoord u = none := by
          cases hc : st.getCoord u
          · rfl
          · have := hs3_gc_mono u _ hc; rw [hnone'] at this; cases this
        exact G.hstruct.rs_t_edge_ok u i (by rwa [← hs3_he]) huRS hnone0
    -- Build `GeoInv B b d2 s3`
    refine ⟨⟨G.hb, hStruct3,
      ⟨hm3.1.trans G.hspec.1, hm3.2.1.trans G.hspec.2.1, hm3.2.2.2.1.trans G.hspec.2.2.1,
       hm3.2.2.2.2.1.trans G.hspec.2.2.2.1, hm3.2.2.2.2.2.1.trans G.hspec.2.2.2.2.1,
       hm3.2.2.2.2.2.2.1.trans G.hspec.2.2.2.2.2⟩,
      fun L' R' hfr' => G.hfr L' R' (hm3.2.2.1 ▸ hfr'),
      ⟨fun h => G.hd2.hwstar (hm3.2.2.2.2.2.2.2.2.1 ▸ h),
       fun h => G.hd2.hy1_ok (hm3.2.2.2.2.2.2.2.1 ▸ h),
       fun h => by
         have hx := G.hd2.hx1_ok (hm3.2.2.2.2.2.2.2.2.2.1 ▸ h)
         simpa only [hm3.2.2.2.2.2.2.1] using hx,
       fun h => G.hd2.hy1nt_ok (hm3.2.2.2.2.2.2.2.2.2.2.1 ▸ h)⟩,
      ?_, ?_, ?_, ?_⟩, hm3, hs3_v2c_mono⟩
    · -- `verts_mem`
      intro u hu
      rcases (hs3_hv u).mp hu with rfl | hu0
      · exact ⟨latPt (B.pPt (L : Int)) (B.eVec L) nc, hmem, by rw [hm3.2.2.1, hfr]; simp [nm, canonicalEmb]⟩
      · rw [hm3.2.2.1]; exact G.verts_mem u hu0
    · -- `edge_spec`
      intro u v huv
      rw [hs3_he] at huv
      rcases G.edge_spec u v huv with hdist | hspec
      · exact Or.inl (by rw [hm3.2.2.1]; exact hdist)
      · right
        have lift : ∀ (a b : VId),
            ((a = .p (-1) ∧ b = .q 0) ∨
             (∃ i, b = .t i ∧ isTDef st.h i = true ∧ (canonicalEmb B st.flatRun d2 a = some (B.rPt i) ∨ canonicalEmb B st.flatRun d2 a = some (B.sPt (i + 1)))) ∨
             (∃ L' R' cw k, st.flatRun = some (L', R') ∧ isLat a = true ∧ st.getCoord a = some cw ∧ b = .q k ∧
               ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
             (a = .d2 1 ∧ b = .t 1) ∨
             (a = .d2 3 ∧ b = .lat (-1) 3)) →
            ((a = .p (-1) ∧ b = .q 0) ∨
             (∃ i, b = .t i ∧ isTDef s3.h i = true ∧ (canonicalEmb B s3.flatRun d2 a = some (B.rPt i) ∨ canonicalEmb B s3.flatRun d2 a = some (B.sPt (i + 1)))) ∨
             (∃ L' R' cw k, s3.flatRun = some (L', R') ∧ isLat a = true ∧ s3.getCoord a = some cw ∧ b = .q k ∧
               ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
             (a = .d2 1 ∧ b = .t 1) ∨
             (a = .d2 3 ∧ b = .lat (-1) 3)) := by
          intro a b h1'
          rcases h1' with h1' | ⟨i, h1', h2', h3'⟩ | ⟨L', R', cw, k, h1', h2', h3', h4', h5'⟩ | h1' | h1'
          · exact Or.inl h1'
          · exact Or.inr (Or.inl ⟨i, h1', by rw [hm3.1]; exact h2', by rw [hm3.2.2.1]; exact h3'⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨L', R', cw, k, hm3.2.2.1.trans h1', h2', hs3_gc_mono a cw h3', h4', h5'⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1')))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h1')))
        exact hspec.elim (fun h1' => Or.inl (lift u v h1')) (fun h1' => Or.inr (lift v u h1'))
    · -- `ext_bound`
      intro u x husel huemb
      have hu_v : s3.hasVert u = true := hB3.sel_sub u husel
      rw [hs3_ge u hu_v]
      rcases (hs3_sel u).mp husel with rfl | husel0
      · rw [ite_eq_left rfl]
        have hx_eq : x = latPt (B.pPt (L : Int)) (B.eVec L) nc := by
          rw [hm3.2.2.1, hfr] at huemb; simp [nm, canonicalEmb] at huemb; exact huemb.symm
        subst hx_eq
        exact (Finset.card_le_card Finset.sdiff_subset).trans (M.deg_le_six hmem)
      · have hne : u ≠ nm := fun heq => by
          have hv := G.hstruct.sel_sub u husel0; rw [heq, hnot_v] at hv; cases hv
        rw [ite_eq_right hne, hs3_nb u, hm3.2.2.1]
        exact G.ext_bound u x husel0 (hm3.2.2.1 ▸ huemb)
    · -- `hess`
      have he := G.hess
      refine ⟨fun i h1 h5 => ?_, ?_, fun i htd => ?_, fun h0 hh' h23 => ?_, ?_⟩
      · have hq := he.q_nbs i h1 h5
        exact ⟨(by rw [hs3_he]; exact hq.1), (by rw [hs3_he]; exact hq.2.1),
          fun hz => (by rw [hs3_he]; exact hq.2.2.1 (hm3.2.1 ▸ hz)),
          fun hz => (by rw [hs3_he]; exact hq.2.2.2.1 (hm3.2.1 ▸ hz)),
          (let ⟨ws, he1, he2⟩ := hq.2.2.2.2.1; ⟨ws, (by rw [hs3_he]; exact he1), (by rw [hm3.2.2.1]; exact he2)⟩),
          (let ⟨wr, he1, he2⟩ := hq.2.2.2.2.2; ⟨wr, (by rw [hs3_he]; exact he1), (by rw [hm3.2.2.1]; exact he2)⟩)⟩
      · have hq6 := he.q6_nbs
        exact ⟨(by rw [hs3_he]; exact hq6.1), (by rw [hs3_he]; exact hq6.2.1),
          fun hz => (by rw [hs3_he]; exact hq6.2.2.1 (hm3.2.1 ▸ hz)),
          fun hz => (by rw [hs3_he]; exact hq6.2.2.2 (hm3.2.1 ▸ hz))⟩
      · have ht := he.t_nbs i (hm3.1 ▸ htd)
        exact ⟨(by rw [hs3_he]; exact ht.1), (by rw [hs3_he]; exact ht.2.1),
          fun hd => (let ⟨wr, h1, h2⟩ := ht.2.2.1 hd; ⟨wr, (by rw [hs3_he]; exact h1), (by rw [hm3.2.2.1]; exact h2)⟩),
          fun hd => (let ⟨ws, h1, h2⟩ := ht.2.2.2 hd; ⟨ws, (by rw [hs3_he]; exact h1), (by rw [hm3.2.2.1]; exact h2)⟩)⟩
      · have hb' := he.brk_nbs h0 (hm3.1 ▸ hh') h23
        refine ⟨?_, ?_⟩
        · obtain ⟨ws, h1, h2, h3, h4, h5⟩ := hb'.1
          exact ⟨ws, (hs3_hv _).mpr (Or.inr h1), (by rw [hm3.2.2.1]; exact h2), (by rw [hs3_he]; exact h3),
            fun hd => (by rw [hs3_he]; exact h4 hd),
            fun hd => (let ⟨wr, e1, e2⟩ := h5 hd; ⟨wr, (by rw [hs3_he]; exact e1), (by rw [hm3.2.2.1]; exact e2)⟩)⟩
        · obtain ⟨wr, h1, h2, h3, h4, h5⟩ := hb'.2
          exact ⟨wr, (hs3_hv _).mpr (Or.inr h1), (by rw [hm3.2.2.1]; exact h2), (by rw [hs3_he]; exact h3),
            fun hd => (by rw [hs3_he]; exact h4 hd),
            fun hd => (let ⟨ws, e1, e2⟩ := h5 hd; ⟨ws, (by rw [hs3_he]; exact e1), (by rw [hm3.2.2.1]; exact e2)⟩)⟩
      · have hd := he.d2_edges
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · obtain ⟨h1, h2⟩ := hd.1 (hm3.2.2.2.2.2.2.2.1 ▸ h)
          exact ⟨by rw [hs3_he]; exact h1, by rw [hs3_he]; exact h2⟩
        · obtain ⟨h1, h2⟩ := hd.2.1 (hm3.2.2.2.2.2.2.2.2.1 ▸ h)
          exact ⟨by rw [hs3_he]; exact h1, by rw [hs3_he]; exact h2⟩
        · obtain ⟨h1, h2⟩ := hd.2.2.1 (hm3.2.2.2.2.2.2.2.2.2.1 ▸ h)
          exact ⟨by rw [hs3_he]; exact h1, by simpa only [hm3.2.2.2.2.2.2.1, hs3_he] using h2⟩
        · rw [hs3_he]; exact hd.2.2.2 (hm3.2.2.2.2.2.2.2.2.2.2.1 ▸ h)

/-- Helper: `commitLatticeStep` preserves `GeoInv`, metadata, `edges`, and grows `v2c` monotonically. -/
lemma commitLatticeStep_geoInv {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st st' : StripState} (G : GeoInv B b d2 st)
    {L R : Nat} (hfr : st.flatRun = some (L, R))
    {miss : List (Int × Int)} {expectedAdded : List VId}
    (hmiss : ∀ nc ∈ miss,
      (∃ d ∈ eisDirs, (st.getAtCoord (nc.1 + d.1, nc.2 + d.2)).isSome = true) ∧
      latPt (B.pPt (L : Int)) (B.eVec L) nc ∈ M.X ∧
      ((nc.2 = 2 ∧ allowedS2Bool st nc.1 = true) ∨ 3 ≤ nc.2) ∧
      (st.rigidSub ≠ .none → nc ∈ allD2LatCoords))
    (hcom : st.commitLatticeStep miss expectedAdded = some st') :
    GeoInv B b d2 st' ∧
    (st'.h = st.h ∧ st'.z = st.z ∧ st'.flatRun = st.flatRun ∧ st'.srAdj = st.srAdj ∧
     st'.eL = st.eL ∧ st'.eR = st.eR ∧ st'.rigidSub = st.rigidSub ∧
     st'.hasY1 = st.hasY1 ∧ st'.hasWstar = st.hasWstar ∧ st'.hasX1 = st.hasX1 ∧ st'.hasY1nt = st.hasY1nt ∧
     st'.edges = st.edges) ∧
    (∀ w c, (w, c) ∈ st.v2c → (w, c) ∈ st'.v2c) := by
  have hfold : ∀ (l : List (Int × Int)) (s : StripState) (acc : List VId),
      GeoInv B b d2 s → s.flatRun = some (L, R) →
      (∀ nc ∈ l,
        (∃ d ∈ eisDirs, (s.getAtCoord (nc.1 + d.1, nc.2 + d.2)).isSome = true) ∧
        latPt (B.pPt (L : Int)) (B.eVec L) nc ∈ M.X ∧
        ((nc.2 = 2 ∧ allowedS2Bool s nc.1 = true) ∨ 3 ≤ nc.2) ∧
        (s.rigidSub ≠ .none → nc ∈ allD2LatCoords)) →
      let r := (l.foldl (fun (p : StripState × List VId) nc =>
        if (p.1.getAtCoord nc).isSome then (p.1, p.2)
        else
          let nm := VId.lat nc.1 nc.2
          (((p.1.addVert nm 6).addSel nm).regCoord nm nc, nm :: p.2)) (s, acc)).1
      GeoInv B b d2 r ∧
      (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
       r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
       r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
       r.edges = s.edges) ∧
      (∀ w c, (w, c) ∈ s.v2c → (w, c) ∈ r.v2c) := by
    intro l; induction l with
    | nil =>
      intro s _ Gs _ _
      exact ⟨Gs, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ h => h⟩
    | cons nc rest ih =>
      intro s acc Gs hfr_s hok
      simp only [List.foldl_cons]
      have hnc := hok nc (List.mem_cons_self ..)
      have hstep := addLatSite_geoInv Gs hfr_s nc hnc.1 hnc.2.1 hnc.2.2.1 hnc.2.2.2
      set s1 := if (s.getAtCoord nc).isSome then s else ((s.addVert (.lat nc.1 nc.2) 6).addSel (.lat nc.1 nc.2)).regCoord (.lat nc.1 nc.2) nc
      set acc1 := if (s.getAtCoord nc).isSome then acc else VId.lat nc.1 nc.2 :: acc
      have hpair_eq : (if (s.getAtCoord nc).isSome then (s, acc)
          else (((s.addVert (.lat nc.1 nc.2) 6).addSel (.lat nc.1 nc.2)).regCoord (.lat nc.1 nc.2) nc, VId.lat nc.1 nc.2 :: acc)) = (s1, acc1) := by
        dsimp only [s1, acc1]; split_ifs <;> rfl
      rw [hpair_eq]
      have hs1_ga_isSome : ∀ c, (s.getAtCoord c).isSome = true → (s1.getAtCoord c).isSome = true := by
        intro c hs
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
        have hm := hstep.2.2 w c ((getAtCoord_eq_some_iff Gs.hstruct.v2c_nodup_snd c w).mp hw)
        rw [(getAtCoord_eq_some_iff hstep.1.hstruct.v2c_nodup_snd c w).mpr hm]; rfl
      have hih := ih s1 acc1 hstep.1 (hstep.2.1.2.2.1.trans hfr_s) (fun nc' hnc' => by
        have h' := hok nc' (List.mem_cons_of_mem nc hnc')
        refine ⟨let ⟨d, hd, hs⟩ := h'.1; ⟨d, hd, hs1_ga_isSome _ hs⟩, h'.2.1, ?_, ?_⟩
        · rcases h'.2.2.1 with ⟨h2, ha⟩ | h3
          · left; exact ⟨h2, by simpa only [allowedS2Bool, hstep.2.1.2.2.1, hstep.2.1.1] using ha⟩
          · exact Or.inr h3
        · rw [hstep.2.1.2.2.2.2.2.2.1]; exact h'.2.2.2)
      refine ⟨hih.1,
        ⟨hih.2.1.1.trans hstep.2.1.1,
         hih.2.1.2.1.trans hstep.2.1.2.1,
         hih.2.1.2.2.1.trans hstep.2.1.2.2.1,
         hih.2.1.2.2.2.1.trans hstep.2.1.2.2.2.1,
         hih.2.1.2.2.2.2.1.trans hstep.2.1.2.2.2.2.1,
         hih.2.1.2.2.2.2.2.1.trans hstep.2.1.2.2.2.2.2.1,
         hih.2.1.2.2.2.2.2.2.1.trans hstep.2.1.2.2.2.2.2.2.1,
         hih.2.1.2.2.2.2.2.2.2.1.trans hstep.2.1.2.2.2.2.2.2.2.1,
         hih.2.1.2.2.2.2.2.2.2.2.1.trans hstep.2.1.2.2.2.2.2.2.2.2.1,
         hih.2.1.2.2.2.2.2.2.2.2.2.1.trans hstep.2.1.2.2.2.2.2.2.2.2.2.1,
         hih.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hstep.2.1.2.2.2.2.2.2.2.2.2.2.1,
         hih.2.1.2.2.2.2.2.2.2.2.2.2.2.trans hstep.2.1.2.2.2.2.2.2.2.2.2.2.2⟩,
        fun w c hm => hih.2.2 w c (hstep.2.2 w c hm)⟩
  dsimp only [StripState.commitLatticeStep] at hcom
  have hres := hfold miss st [] G hfr hmiss
  cases hpair : miss.foldl (fun (p : StripState × List VId) nc =>
      if (p.1.getAtCoord nc).isSome then (p.1, p.2)
      else let nm := VId.lat nc.1 nc.2; (((p.1.addVert nm 6).addSel nm).regCoord nm nc, nm :: p.2)) (st, []) with
  | mk s_end added =>
    rw [hpair] at hcom hres
    dsimp only at hcom hres
    split_ifs at hcom with hsame
    injection hcom with heq; subst heq; exact hres

/-- **Master Lattice-Phase Soundness Theorem:**
Given `PostMergeInv B b d2 st`, if Phase A of `checkRoundWellFormed` succeeds with `some acts`
and Phase B (`commitLatticeStep` fold + `refreshAll`) succeeds with `some s1`, then:
1. Phase A of `replayRound` returns the exact same `some acts`;
2. `PostMergeInv B b d2 s1` holds! -/
theorem round_latSteps_sound {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st s1 : StripState} (P : PostMergeInv B b d2 st)
    (latSteps : List TraceStep)
    {acts : List (List (Int × Int) × List VId)}
    (hlatWF : latSteps.foldl (fun acc step =>
      match acc, step with
      | some acts, .lattice _ atV wS wN added =>
        match st.getCoord atV, st.checkLatticeStep atV wS wN with
        | some cv, some miss =>
          let occNe := eisDirs.any (fun d => (st.getAtCoord (cv.1 + d.1, cv.2 + d.2)).isSome)
          let missOk := miss.all (fun nc =>
            ((nc.2 == 2 && allowedS2Bool st nc.1) || decide (3 ≤ nc.2)) &&
            (st.rigidSub == .none || allD2LatCoords.elem nc))
          if occNe && missOk then some (acts ++ [(miss, added)]) else none
        | _, _ => none
      | _, _ => none) (some []) = some acts)
    (hphaseB : (if acts.isEmpty then some st
      else match acts.foldl (fun acc (p : List (Int × Int) × List VId) =>
        match acc with
        | some s => s.commitLatticeStep p.1 p.2
        | none => none) (some st) with
      | some s => some s.refreshAll
      | none => none) = some s1) :
    latSteps.foldl (fun acc step =>
      match acc, step with
      | some acts, .lattice _ atV wS wN added =>
        match st.checkLatticeStep atV wS wN with
        | some miss => some (acts ++ [(miss, added)])
        | none => none
      | _, _ => none) (some []) = some acts ∧
    PostMergeInv B b d2 s1 := by
  have G := P.hgeo
  let ActOk (p : List (Int × Int) × List VId) : Prop :=
    ∃ L R, st.flatRun = some (L, R) ∧
      ∀ nc ∈ p.1,
        (∃ d ∈ eisDirs, (st.getAtCoord (nc.1 + d.1, nc.2 + d.2)).isSome = true) ∧
        latPt (B.pPt (L : Int)) (B.eVec L) nc ∈ M.X ∧
        ((nc.2 = 2 ∧ allowedS2Bool st nc.1 = true) ∨ 3 ≤ nc.2) ∧
        (st.rigidSub ≠ .none → nc ∈ allD2LatCoords)
  -- Phase A induction: WF fold succeeds ⇒ replay fold matches AND every action satisfies `ActOk`
  have hphaseA : ∀ (steps : List TraceStep) (init : List (List (Int × Int) × List VId))
      (out : List (List (Int × Int) × List VId)),
      (∀ p ∈ init, ActOk p) →
      steps.foldl (fun acc step =>
        match acc, step with
        | some acts, .lattice _ atV wS wN added =>
          match st.getCoord atV, st.checkLatticeStep atV wS wN with
          | some cv, some miss =>
            let occNe := eisDirs.any (fun d => (st.getAtCoord (cv.1 + d.1, cv.2 + d.2)).isSome)
            let missOk := miss.all (fun nc =>
              ((nc.2 == 2 && allowedS2Bool st nc.1) || decide (3 ≤ nc.2)) &&
              (st.rigidSub == .none || allD2LatCoords.elem nc))
            if occNe && missOk then some (acts ++ [(miss, added)]) else none
          | _, _ => none
        | _, _ => none) (some init) = some out →
      steps.foldl (fun acc step =>
        match acc, step with
        | some acts, .lattice _ atV wS wN added =>
          match st.checkLatticeStep atV wS wN with
          | some miss => some (acts ++ [(miss, added)])
          | none => none
        | _, _ => none) (some init) = some out ∧
      (∀ p ∈ out, ActOk p) := by
    have hnone_wf : ∀ (steps : List TraceStep),
        steps.foldl (fun acc step =>
          match acc, step with
          | some acts, .lattice _ atV wS wN added =>
            match st.getCoord atV, st.checkLatticeStep atV wS wN with
            | some cv, some miss =>
              let occNe := eisDirs.any (fun d => (st.getAtCoord (cv.1 + d.1, cv.2 + d.2)).isSome)
              let missOk := miss.all (fun nc =>
                ((nc.2 == 2 && allowedS2Bool st nc.1) || decide (3 ≤ nc.2)) &&
                (st.rigidSub == .none || allD2LatCoords.elem nc))
              if occNe && missOk then some (acts ++ [(miss, added)]) else none
            | _, _ => none
          | _, _ => none) none = none := by
      intro steps; induction steps with
      | nil => rfl
      | cons _ rest ih => simp only [List.foldl_cons]; exact ih
    intro steps; induction steps with
    | nil =>
      intro init out hinit heq
      simp only [List.foldl_nil, Option.some.injEq] at heq ⊢
      subst heq; exact ⟨rfl, hinit⟩
    | cons step rest ih =>
      intro init out hinit hwf
      simp only [List.foldl_cons] at hwf ⊢
      cases step with
      | lattice rd atV wS wN added =>
        dsimp only at hwf ⊢
        cases hgc : st.getCoord atV with
        | none => rw [hgc] at hwf; dsimp only at hwf; rw [hnone_wf] at hwf; cases hwf
        | some cv =>
          rw [hgc] at hwf
          cases hchk : st.checkLatticeStep atV wS wN with
          | none => rw [hchk] at hwf; dsimp only at hwf; rw [hnone_wf] at hwf; cases hwf
          | some miss =>
            rw [hchk] at hwf
            dsimp only at hwf ⊢
            by_cases hguard : (eisDirs.any (fun d => (st.getAtCoord (cv.1 + d.1, cv.2 + d.2)).isSome) &&
                miss.all (fun nc => ((nc.2 == 2 && allowedS2Bool st nc.1) || decide (3 ≤ nc.2)) &&
                  (st.rigidSub == .none || allD2LatCoords.elem nc))) = true
            · rw [ite_eq_left hguard] at hwf
              -- Prove `ActOk (miss, added)` via `tight_six_forces_eisenstein_sites`!
              have hact : ActOk (miss, added) := by
                simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hguard
                obtain ⟨hocc_ne, hmiss_ok⟩ := hguard
                obtain ⟨L, R, hfr, _, _, _⟩ := geoInv_coord_emb G hgc
                have hsites := P.toDetailedSoundModel.tight_six_forces_eisenstein_sites M.hmin_openNb hchk hgc hocc_ne
                have hmiss_eq : miss = (eisDirs.filter (fun (d : Int × Int) =>
                    (st.getAtCoord (cv.1 + d.1, cv.2 + d.2)).isNone)).map (fun (d : Int × Int) => (cv.1 + d.1, cv.2 + d.2)) := by
                  have hc' := hchk
                  dsimp only [StripState.checkLatticeStep] at hc'
                  rw [hgc] at hc'; dsimp only at hc'
                  split_ifs at hc'
                  exact (Option.some.inj hc').symm
                refine ⟨L, R, hfr, fun nc hnc => ?_⟩
                rw [hmiss_eq, List.mem_map] at hnc
                obtain ⟨d, hd_f, rfl⟩ := hnc
                have hd_dir : d ∈ eisDirs := (List.mem_filter.mp hd_f).1
                have hsite_d := hsites d hd_dir
                -- Identify `P.toDetailedSoundModel.origin = B.pPt L` and `.e₁ = B.eVec L`
                have horig : P.toDetailedSoundModel.origin = B.pPt (L : Int) := by
                  dsimp only [PostMergeInv.toDetailedSoundModel]; rw [hfr]
                have he1 : P.toDetailedSoundModel.e₁ = B.eVec L := by
                  dsimp only [PostMergeInv.toDetailedSoundModel]; rw [hfr]
                rw [horig, he1] at hsite_d
                have hga_cv : (st.getAtCoord cv).isSome = true := by
                  rw [(getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd atV cv).mp hgc]; rfl
                have hocc_nc : ∃ d' ∈ eisDirs, (st.getAtCoord (cv.1 + d.1 + d'.1, cv.2 + d.2 + d'.2)).isSome = true := by
                  refine ⟨(-d.1, -d.2), neg_mem_eisDirs hd_dir, ?_⟩
                  have hcv_eq : (cv.1 + d.1 + -d.1, cv.2 + d.2 + -d.2) = cv := by ext <;> omega
                  rw [hcv_eq]; exact hga_cv
                have hok_nc := hmiss_ok (cv.1 + d.1, cv.2 + d.2) (by rw [hmiss_eq]; exact List.mem_map.mpr ⟨d, hd_f, rfl⟩)
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok_nc
                refine ⟨hocc_nc, hsite_d, hok_nc.1, fun hr => ?_⟩
                rcases hok_nc.2 with hnone | helem
                · exact (hr ((rigidSub_beq_iff _ _).mp hnone)).elim
                · exact List.mem_of_elem_eq_true helem
              exact ih (init ++ [(miss, added)]) out (fun p hp => by
                rcases List.mem_append.mp hp with h1 | h2
                · exact hinit p h1
                · simp only [List.mem_singleton] at h2; subst h2; exact hact) hwf
            · rw [ite_eq_right hguard] at hwf; rw [hnone_wf] at hwf; cases hwf
      | d2Y1 _ _ _ => dsimp only at hwf; rw [hnone_wf] at hwf; cases hwf
      | d2Wstar _ _ _ => dsimp only at hwf; rw [hnone_wf] at hwf; cases hwf
      | d2X1 _ _ _ => dsimp only at hwf; rw [hnone_wf] at hwf; cases hwf
      | d2Z _ _ _ _ _ _ => dsimp only at hwf; rw [hnone_wf] at hwf; cases hwf
  obtain ⟨hreplay_lat, hacts_ok⟩ := hphaseA latSteps [] acts (fun _ h => by cases h) hlatWF
  refine ⟨hreplay_lat, ?_⟩
  -- Phase B induction over `acts`
  by_cases hemp : acts.isEmpty = true
  · rw [ite_eq_left hemp] at hphaseB; injection hphaseB with heq; subst heq; exact P
  · rw [ite_eq_right hemp] at hphaseB
    have hnone_b : ∀ (l : List (List (Int × Int) × List VId)),
        l.foldl (fun (acc : Option StripState) (p : List (Int × Int) × List VId) =>
          match acc with | some s => s.commitLatticeStep p.1 p.2 | none => none) none = none := by
      intro l; induction l with
      | nil => rfl
      | cons _ rest ih => simp only [List.foldl_cons]; exact ih
    have hfoldB : ∀ (l : List (List (Int × Int) × List VId)) (s s_out : StripState),
        GeoInv B b d2 s →
        (s.h = st.h ∧ s.flatRun = st.flatRun ∧ s.rigidSub = st.rigidSub) →
        (∀ w c, (w, c) ∈ st.v2c → (w, c) ∈ s.v2c) →
        (∀ p ∈ l, ActOk p) →
        l.foldl (fun acc (p : List (Int × Int) × List VId) =>
          match acc with | some s => s.commitLatticeStep p.1 p.2 | none => none) (some s) = some s_out →
        GeoInv B b d2 s_out := by
      intro l; induction l with
      | nil =>
        intro s s_out Gs _ _ _ heq
        simp only [List.foldl_nil, Option.some.injEq] at heq; subst heq; exact Gs
      | cons p rest ih =>
        intro s s_out Gs hmeta hv2c hl heq
        simp only [List.foldl_cons] at heq
        cases hcom : s.commitLatticeStep p.1 p.2 with
        | none => rw [hcom] at heq; rw [hnone_b] at heq; cases heq
        | some s_next =>
          rw [hcom] at heq
          obtain ⟨L, R, hfr_st, hnc_ok⟩ := hl p (List.mem_cons_self ..)
          have hs_ga_isSome : ∀ c, (st.getAtCoord c).isSome = true → (s.getAtCoord c).isSome = true := by
            intro c hs; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
            have hm := hv2c w c ((getAtCoord_eq_some_iff G.hstruct.v2c_nodup_snd c w).mp hw)
            rw [(getAtCoord_eq_some_iff Gs.hstruct.v2c_nodup_snd c w).mpr hm]; rfl
          have hstep := commitLatticeStep_geoInv Gs (hmeta.2.1.trans hfr_st) (fun nc hnc => by
            have h' := hnc_ok nc hnc
            refine ⟨let ⟨d, hd, hs⟩ := h'.1; ⟨d, hd, hs_ga_isSome _ hs⟩, h'.2.1, ?_, ?_⟩
            · rcases h'.2.2.1 with ⟨h2, ha⟩ | h3
              · left; exact ⟨h2, by simpa only [allowedS2Bool, hmeta.2.1, hmeta.1] using ha⟩
              · exact Or.inr h3
            · rw [hmeta.2.2]; exact h'.2.2.2) hcom
          exact ih s_next s_out hstep.1
            ⟨hstep.2.1.1.trans hmeta.1, hstep.2.1.2.2.1.trans hmeta.2.1, hstep.2.1.2.2.2.2.2.2.1.trans hmeta.2.2⟩
            (fun w c hm => hstep.2.2 w c (hv2c w c hm))
            (fun q hq => hl q (List.mem_cons_of_mem p hq)) heq
    cases hres : acts.foldl (fun acc (p : List (Int × Int) × List VId) =>
        match acc with | some s => s.commitLatticeStep p.1 p.2 | none => none) (some st) with
    | none => rw [hres] at hphaseB; cases hphaseB
    | some s_pre =>
      rw [hres] at hphaseB; injection hphaseB with hs1_eq; subst hs1_eq
      exact refreshAll_sound (hfoldB acts st s_pre G ⟨rfl, rfl, rfl⟩ (fun _ _ h => h) hacts_ok hres)

/-! ## Section 4: Lemma D2 Step Soundness (`applyD2Step_sound`) -/

/-- Helper: exact unit distances of `wStarPt B` and `x1PinPt B` under `RigidH2Cfg B`. -/
lemma rigid_h2_wstar_x1_dists {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B) :
    dist (wStarPt B) (B.sPt 2) = 1 ∧
    dist (wStarPt B) (B.rPt 3) = 1 ∧
    dist (x1PinPt B) (B.sPt 2) = 1 ∧
    dist (x1PinPt B) (wStarPt B) = 1 := by
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, _, _, _, _, _, _, _, hs2, hr3, _⟩ := rigid_h2_core_coords B hR
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hrot60_sq : ∀ u : Plane, (rMulC u rOmega) 0 ^ 2 + (rMulC u rOmega) 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    intro u; simp only [rMulC, rOmega, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (u 0 ^ 2 + u 1 ^ 2) / 4 * h3
  have hsub_rot_sq : ∀ u : Plane, (rMulC u rOmega - u) 0 ^ 2 + (rMulC u rOmega - u) 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    intro u; simp only [PiLp.sub_apply, rMulC, rOmega, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (u 0 ^ 2 + u 1 ^ 2) / 4 * h3
  have hsr_sq : (rR3 - rS2) 0 ^ 2 + (rR3 - rS2) 1 ^ 2 = 1 := by
    have hsr_d : dist rR3 rS2 = 1 := by
      rw [← hr3, ← hs2, toFrame_dist (o := B.pPt 3) he3, dist_comm]; exact hR.2.2.2.1
    have h : dist rR3 rS2 ^ 2 = 1 := by rw [hsr_d]; norm_num
    rw [plane_dist_sq] at h; simpa only [PiLp.sub_apply] using h
  have hws_sq : dist rWstar rS2 ^ 2 = 1 := by
    rw [plane_dist_sq]
    have h : rWstar - rS2 = rMulC (rR3 - rS2) rOmega := by dsimp only [rWstar]; abel
    have h0 : (rWstar - rS2) 0 = (rMulC (rR3 - rS2) rOmega) 0 := congrArg (fun p : Plane => p 0) h
    have h1 : (rWstar - rS2) 1 = (rMulC (rR3 - rS2) rOmega) 1 := congrArg (fun p : Plane => p 1) h
    change (rWstar - rS2) 0 ^ 2 + (rWstar - rS2) 1 ^ 2 = 1
    rw [h0, h1, hrot60_sq, hsr_sq]
  have hwr_sq : dist rWstar rR3 ^ 2 = 1 := by
    rw [plane_dist_sq]
    have h : rWstar - rR3 = rMulC (rR3 - rS2) rOmega - (rR3 - rS2) := by dsimp only [rWstar]; abel
    have h0 : (rWstar - rR3) 0 = (rMulC (rR3 - rS2) rOmega - (rR3 - rS2)) 0 := congrArg (fun p : Plane => p 0) h
    have h1 : (rWstar - rR3) 1 = (rMulC (rR3 - rS2) rOmega - (rR3 - rS2)) 1 := congrArg (fun p : Plane => p 1) h
    change (rWstar - rR3) 0 ^ 2 + (rWstar - rR3) 1 ^ 2 = 1
    rw [h0, h1, hsub_rot_sq, hsr_sq]
  have hxs_sq : dist rX1pin rS2 ^ 2 = 1 := by
    rw [plane_dist_sq]
    have h : rX1pin - rS2 = rMulC (rWstar - rS2) rOmega := by dsimp only [rX1pin]; abel
    have h0 : (rX1pin - rS2) 0 = (rMulC (rWstar - rS2) rOmega) 0 := congrArg (fun p : Plane => p 0) h
    have h1 : (rX1pin - rS2) 1 = (rMulC (rWstar - rS2) rOmega) 1 := congrArg (fun p : Plane => p 1) h
    have hu : (rWstar - rS2) 0 ^ 2 + (rWstar - rS2) 1 ^ 2 = 1 := by
      rw [plane_dist_sq] at hws_sq; simpa only [PiLp.sub_apply] using hws_sq
    change (rX1pin - rS2) 0 ^ 2 + (rX1pin - rS2) 1 ^ 2 = 1
    rw [h0, h1, hrot60_sq, hu]
  have hxw_sq : dist rX1pin rWstar ^ 2 = 1 := by
    rw [plane_dist_sq]
    have h : rX1pin - rWstar = rMulC (rWstar - rS2) rOmega - (rWstar - rS2) := by dsimp only [rX1pin]; abel
    have h0 : (rX1pin - rWstar) 0 = (rMulC (rWstar - rS2) rOmega - (rWstar - rS2)) 0 := congrArg (fun p : Plane => p 0) h
    have h1 : (rX1pin - rWstar) 1 = (rMulC (rWstar - rS2) rOmega - (rWstar - rS2)) 1 := congrArg (fun p : Plane => p 1) h
    have hu : (rWstar - rS2) 0 ^ 2 + (rWstar - rS2) 1 ^ 2 = 1 := by
      rw [plane_dist_sq] at hws_sq; simpa only [PiLp.sub_apply] using hws_sq
    change (rX1pin - rWstar) 0 ^ 2 + (rX1pin - rWstar) 1 ^ 2 = 1
    rw [h0, h1, hsub_rot_sq, hu]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt, hs2]; nlinarith only [hws_sq, dist_nonneg (x := rWstar) (y := rS2)]
  · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt, hr3]; nlinarith only [hwr_sq, dist_nonneg (x := rWstar) (y := rR3)]
  · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt, hs2]; nlinarith only [hxs_sq, dist_nonneg (x := rX1pin) (y := rS2)]
  · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt, toFrame_wStarPt]; nlinarith only [hxw_sq, dist_nonneg (x := rX1pin) (y := rWstar)]

/-- Helper: in `P.toDetailedSoundModel`, `extSet u` equals `unitNbs M.X x \ embedVOf ... (st.neighbors u)`
for every `u ≠ .t 3` with `u ≠ .t 4`. -/
lemma postMerge_extSet_eq_base {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (P : PostMergeInv B b d2 st)
    {u : VId} {x : Plane} (h3 : u ≠ .t 3) (h4 : u ≠ .t 4)
    (hemb : canonicalEmb B st.flatRun d2 u = some x) :
    P.toDetailedSoundModel.extSet u =
      unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors u) := by
  simp only [PostMergeInv.toDetailedSoundModel, h3, h4, ↓reduceIte, hemb]
  split_ifs <;> rfl

/-- Helper: any occupied lattice coordinate `c` with `c.2 ≥ 3` is `VId.lat c.1 c.2` and embeds into `M.X`. -/
lemma geoInv_atCoord_ge3 {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    {c : Int × Int} (hc : 3 ≤ c.2) (hs : (st.getAtCoord c).isSome = true) :
    ∃ L R, st.flatRun = some (L, R) ∧
      st.hasVert (.lat c.1 c.2) = true ∧
      st.getCoord (.lat c.1 c.2) = some c ∧
      latPt (B.pPt (L : Int)) (B.eVec L) c ∈ M.X := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  have hmem := (getAtCoord_eq_some_iff G.hstruct.v2c_nodup_snd c w).mp hw
  have hw_eq := geoInv_v2c_lat_ge3 G hmem hc
  subst hw_eq
  have hgc := (getCoord_eq_some_iff G.hstruct.v2c_nodup_fst (.lat c.1 c.2) c).mpr hmem
  obtain ⟨L, R, hfr, _, hhv, hemb⟩ := geoInv_coord_emb G hgc
  obtain ⟨x, hxX, hux⟩ := G.verts_mem (.lat c.1 c.2) hhv
  rw [hemb] at hux; injection hux with hxeq; subst hxeq
  exact ⟨L, R, hfr, hhv, hgc, hxX⟩

/-- Helper: when `st.rigidSub ≠ .none`, extract `h = some 2, srAdj = some true, eL = some true, eR = some true`,
`flatRun = some (3, R)`, `RigidH2Flat5Cfg B`, and base neighborhood coverage of `r_3` and `s_2`. -/
lemma postMerge_rigid_base_cov {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (P : PostMergeInv B b d2 st)
    (hrig : st.rigidSub ≠ .none) :
    RigidH2Flat5Cfg B ∧
    st.h = some 2 ∧ st.srAdj = some true ∧ st.eL = some true ∧ st.eR = some true ∧
    (∃ R, 5 ≤ R ∧ R ≤ 7 ∧ st.flatRun = some (3, R)) ∧
    st.hasVert (.r 3) = true ∧ st.hasVert (.s 2) = true ∧ st.getCoord (.r 3) = some (-1, 2) ∧
    ({B.qPt 3, B.tPt 3, B.sPt 2} : Finset Plane) ⊆ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.r 3)) ∧
    ({B.qPt 2, B.tPt 1, B.rPt 3} : Finset Plane) ⊆ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors (.s 2)) := by
  have G := P.hgeo
  have hrig_b : (bucketSpec b).2.2.2.2 ≠ .none := G.hspec.2.2.2.2.2 ▸ hrig
  have hF : RigidH2Flat5Cfg B := G.hb.hD2_cfg hrig_b
  have hspec_rig : (bucketSpec b).1 = some 2 ∧ (bucketSpec b).2.1 = some true ∧
      (bucketSpec b).2.2.1 = some true ∧ (bucketSpec b).2.2.2.1 = some true := by
    cases b <;> simp [bucketSpec] at hrig_b ⊢
  have hh2 : st.h = some 2 := G.hspec.1.trans hspec_rig.1
  have hsr : st.srAdj = some true := G.hspec.2.2.1.trans hspec_rig.2.1
  have heL : st.eL = some true := G.hspec.2.2.2.1.trans hspec_rig.2.2.1
  have heR : st.eR = some true := G.hspec.2.2.2.2.1.trans hspec_rig.2.2.2
  have hfr_ex := G.hstruct.d2_flags_ok.2.2.2.2 hrig
  have ⟨hr3_c, hs2_v⟩ := G.hstruct.base_present.2.2.2.2 hrig
  have hr3_v : st.hasVert (.r 3) = true := G.hstruct.v2c_sub (.r 3) (-1, 2)
    ((getCoord_eq_some_iff G.hstruct.v2c_nodup_fst _ _).mp hr3_c)
  have hbrk := G.hess.brk_nbs 2 hh2 (Or.inl rfl)
  -- Identify `ws = .s 2` and `wr = .r 3` via `postMerge_verts_inj`
  have hws_eq : hbrk.1.choose = .s 2 := by
    have hsp := hbrk.1.choose_spec
    exact postMerge_verts_inj P _ _ _ hsp.1 hs2_v hsp.2.1 (by simp [canonicalEmb])
  have hwr_eq : hbrk.2.choose = .r 3 := by
    have hsp := hbrk.2.choose_spec
    exact postMerge_verts_inj P _ _ _ hsp.1 hr3_v hsp.2.1 (by simp [canonicalEmb])
  have htd1 : isTDef B.hOpt 1 = true := by rw [hF.1.1]; decide
  have htd3 : isTDef B.hOpt 3 = true := by rw [hF.1.1]; decide
  refine ⟨hF, hh2, hsr, heL, heR, hfr_ex, hr3_v, hs2_v, hr3_c, ?_, ?_⟩
  · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_embedVOf]
    have hsp := hbrk.2.choose_spec; rw [hwr_eq] at hsp
    rcases hy with rfl | rfl | rfl
    · exact ⟨.q 3, (mem_neighbors_iff st _ _).mpr hsp.2.2.1, by simp [canonicalEmb]⟩
    · exact ⟨.t 3, (mem_neighbors_iff st _ _).mpr (hsp.2.2.2.1 hF.1.2.2.2.2.2), by simp [canonicalEmb, htd3]⟩
    · obtain ⟨ws', he', hemb'⟩ := hsp.2.2.2.2 hF.1.2.2.2.1
      exact ⟨ws', (mem_neighbors_iff st _ _).mpr he', hemb'⟩
  · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_embedVOf]
    have hsp := hbrk.1.choose_spec; rw [hws_eq] at hsp
    rcases hy with rfl | rfl | rfl
    · exact ⟨.q 2, (mem_neighbors_iff st _ _).mpr hsp.2.2.1, by simp [canonicalEmb]⟩
    · exact ⟨.t 1, (mem_neighbors_iff st _ _).mpr (hsp.2.2.2.1 hF.1.2.2.2.2.1), by simp [canonicalEmb, htd1]⟩
    · obtain ⟨wr', he', hemb'⟩ := hsp.2.2.2.2 hF.1.2.2.2.1
      exact ⟨wr', (mem_neighbors_iff st _ _).mpr he', hemb'⟩

/-- Helper: `st.installWstar` preserves `GeoInv B b d2` (reused in both `.d2Wstar` and `.d2Z`). -/
lemma installWstar_geoInv {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    (hws_f : st.hasWstar = false) (hy1_f : st.hasY1 = false)
    (hx1_f : st.hasX1 = false) (hy1nt_f : st.hasY1nt = false)
    (hrig_in : st.rigidSub ∈ [RigidSub.Y2a, RigidSub.Y2b, RigidSub.Znt, RigidSub.Zta, RigidSub.Ztb])
    (hw_mem : wStarPt B ∈ M.X) :
    let st' := st.installWstar
    GeoInv B b d2 st' ∧
    (st'.h = st.h ∧ st'.z = st.z ∧ st'.flatRun = st.flatRun ∧ st'.srAdj = st.srAdj ∧
     st'.eL = st.eL ∧ st'.eR = st.eR ∧ st'.rigidSub = st.rigidSub ∧
     st'.hasY1 = false ∧ st'.hasWstar = true ∧ st'.hasX1 = false ∧ st'.hasY1nt = false ∧
     st'.v2c = st.v2c) := by
  have hrig_ne : st.rigidSub ≠ .none := by intro h; rw [h] at hrig_in; simp at hrig_in
  have hF : RigidH2Flat5Cfg B := G.hb.hD2_cfg (G.hspec.2.2.2.2.2 ▸ hrig_ne)
  have hdists := rigid_h2_wstar_x1_dists B hF.1
  have ⟨hr3_c, hs2_v⟩ := G.hstruct.base_present.2.2.2.2 hrig_ne
  have hr3_v : st.hasVert (.r 3) = true := G.hstruct.v2c_sub (.r 3) (-1, 2)
    ((getCoord_eq_some_iff G.hstruct.v2c_nodup_fst _ _).mp hr3_c)
  have hnot_d20 : st.hasVert (.d2 0) = false := by
    cases hv : st.hasVert (.d2 0); rfl
    have := G.hstruct.valid_vid (.d2 0) hv; simp [ValidVId, hws_f] at this
  set s0 : StripState := { st with hasWstar := true }
  set s1 := s0.addVert (.d2 0) 4
  set s2 := s1.addEdge (.d2 0) (.s 2)
  set s3 := s2.addEdge (.d2 0) (.r 3)
  set s4 := s3.addSel (.d2 0)
  have hst'_eq : st.installWstar = s4 := rfl
  rw [hst'_eq]
  rcases addVert_fields s0 (.d2 0) 4 with ⟨hf1_h, hf1_z, hf1_fr, hf1_sr, hf1_eL, hf1_eR, hf1_rig,
    hf1_y1, hf1_ws, hf1_x1, hf1_ynt, hf1_sel, hf1_edg, hf1_v2c⟩
  rcases addEdge_fields s1 (.d2 0) (.s 2) with ⟨hf2_h, hf2_z, hf2_fr, hf2_sr, hf2_eL, hf2_eR, hf2_rig,
    hf2_y1, hf2_ws, hf2_x1, hf2_ynt, hf2_v, hf2_sel, hf2_ext, hf2_v2c⟩
  rcases addEdge_fields s2 (.d2 0) (.r 3) with ⟨hf3_h, hf3_z, hf3_fr, hf3_sr, hf3_eL, hf3_eR, hf3_rig,
    hf3_y1, hf3_ws, hf3_x1, hf3_ynt, hf3_v, hf3_sel, hf3_ext, hf3_v2c⟩
  rcases addSel_fields s3 (.d2 0) with ⟨hf4_h, hf4_z, hf4_fr, hf4_sr, hf4_eL, hf4_eR, hf4_rig,
    hf4_y1, hf4_ws, hf4_x1, hf4_ynt, hf4_v, hf4_edg, hf4_ext, hf4_v2c⟩
  let hB0 := StructInv.toBasic G.hstruct
  have hs0_B : BasicInv s0 := ⟨hB0.verts_nodup, hB0.sel_nodup, hB0.sel_sub, hB0.edges_sub, hB0.edges_irrefl,
    hB0.ext_nodup, hB0.ext_keys, hB0.v2c_nodup_fst, hB0.v2c_nodup_snd, hB0.v2c_sub⟩
  have hs1_v_d0 : s1.hasVert (.d2 0) = true := (hasVert_addVert s0 (.d2 0) 4 (.d2 0)).mpr (Or.inl rfl)
  have hs1_v_s2 : s1.hasVert (.s 2) = true := (hasVert_addVert s0 (.d2 0) 4 (.s 2)).mpr (Or.inr hs2_v)
  have hs1_v_r3 : s1.hasVert (.r 3) = true := (hasVert_addVert s0 (.d2 0) 4 (.r 3)).mpr (Or.inr hr3_v)
  have hs2_v_eq : s2.verts = s1.verts := hf2_v
  have hs3_v_eq : s3.verts = s1.verts := hf3_v.trans hf2_v
  have hs4_v_eq : s4.verts = s1.verts := hf4_v.trans hs3_v_eq
  have hs4_ext_eq : s4.ext = s1.ext := hf4_ext.trans (hf3_ext.trans hf2_ext)
  have hs3_sel_eq : s3.sel = st.sel := hf3_sel.trans (hf2_sel.trans hf1_sel)
  have hs4_v2c_eq : s4.v2c = st.v2c := hf4_v2c.trans (hf3_v2c.trans (hf2_v2c.trans hf1_v2c))
  have hs1_edg_eq : s1.edges = st.edges := hf1_edg
  have hs4_edg_eq : s4.edges = s3.edges := hf4_edg
  have hB1 : BasicInv s1 := basicInv_addVert hs0_B (.d2 0) 4
  have hB2 : BasicInv s2 := basicInv_addEdge hB1 hs1_v_d0 hs1_v_s2
  have hB3 : BasicInv s3 := basicInv_addEdge hB2 (by simpa only [StripState.hasVert, hs2_v_eq] using hs1_v_d0)
    (by simpa only [StripState.hasVert, hs2_v_eq] using hs1_v_r3)
  have hB4 : BasicInv s4 := basicInv_addSel hB3 (by simpa only [StripState.hasVert, hs3_v_eq] using hs1_v_d0)
  have hm4 : s4.h = st.h ∧ s4.z = st.z ∧ s4.flatRun = st.flatRun ∧ s4.srAdj = st.srAdj ∧
      s4.eL = st.eL ∧ s4.eR = st.eR ∧ s4.rigidSub = st.rigidSub ∧
      s4.hasY1 = false ∧ s4.hasWstar = true ∧ s4.hasX1 = false ∧ s4.hasY1nt = false ∧
      s4.v2c = st.v2c :=
    ⟨hf4_h.trans (hf3_h.trans (hf2_h.trans hf1_h)),
     hf4_z.trans (hf3_z.trans (hf2_z.trans hf1_z)),
     hf4_fr.trans (hf3_fr.trans (hf2_fr.trans hf1_fr)),
     hf4_sr.trans (hf3_sr.trans (hf2_sr.trans hf1_sr)),
     hf4_eL.trans (hf3_eL.trans (hf2_eL.trans hf1_eL)),
     hf4_eR.trans (hf3_eR.trans (hf2_eR.trans hf1_eR)),
     hf4_rig.trans (hf3_rig.trans (hf2_rig.trans hf1_rig)),
     hf4_y1.trans (hf3_y1.trans (hf2_y1.trans (hf1_y1.trans hy1_f))),
     hf4_ws.trans (hf3_ws.trans (hf2_ws.trans hf1_ws)),
     hf4_x1.trans (hf3_x1.trans (hf2_x1.trans (hf1_x1.trans hx1_f))),
     hf4_ynt.trans (hf3_ynt.trans (hf2_ynt.trans (hf1_ynt.trans hy1nt_f))),
     hs4_v2c_eq⟩
  have hs4_hv : ∀ u, s4.hasVert u = true ↔ u = .d2 0 ∨ st.hasVert u = true := fun u => by
    have : s4.hasVert u = s1.hasVert u := by simp only [StripState.hasVert, hs4_v_eq]
    rw [this, hasVert_addVert]; rfl
  have hs4_sel : ∀ u, s4.isSel u = true ↔ u = .d2 0 ∨ st.isSel u = true := fun u => by
    rw [isSel_addSel]; simp only [StripState.isSel, hs3_sel_eq]
  have hs4_he : ∀ u v, s4.hasEdge u v = true ↔
      ((u = .d2 0 ∧ v = .r 3) ∨ (u = .r 3 ∧ v = .d2 0)) ∨
      ((u = .d2 0 ∧ v = .s 2) ∨ (u = .s 2 ∧ v = .d2 0)) ∨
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
  have hs4_ge : ∀ u, s4.hasVert u = true → s4.getExt u = if u = .d2 0 then 4 else st.getExt u := fun u hu => by
    have hu1 : s1.hasVert u = true := by simpa only [StripState.hasVert, hs4_v_eq] using hu
    have hge1 : s4.getExt u = s1.getExt u := by simp only [StripState.getExt, hs4_ext_eq]
    rw [hge1, getExt_addVert hs0_B.ext_nodup hs0_B.ext_keys (.d2 0) 4 u hu1]
    by_cases hu0 : u = .d2 0
    · rw [ite_eq_left hu0, ite_eq_left hu0, ite_eq_right (by show ¬st.hasVert (.d2 0) = true; rw [hnot_d20]; decide)]
    · rw [ite_eq_right hu0, ite_eq_right hu0]; rfl
  have hs4_gc : ∀ w, s4.getCoord w = st.getCoord w := fun w => by simp only [StripState.getCoord, hs4_v2c_eq]
  have hs4_ga : ∀ c, s4.getAtCoord c = st.getAtCoord c := fun c => by simp only [StripState.getAtCoord, hs4_v2c_eq]
  -- Build `StructInv s4`
  have hStruct4 : StructInv s4 := by
    refine ⟨hB4.verts_nodup, hB4.sel_nodup, hB4.sel_sub, hB4.edges_sub, hB4.edges_irrefl,
      hB4.ext_nodup, hB4.ext_keys, hB4.v2c_nodup_fst, hB4.v2c_nodup_snd, hB4.v2c_sub,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r s hv
      rcases (hs4_hv (.lat r s)).mp hv with h | hv0
      · cases h
      · rw [hs4_gc]; exact G.hstruct.lat_in_v2c r s hv0
    · intro r s hv
      rcases (hs4_hv (.lat r s)).mp hv with h | hv0
      · cases h
      · obtain ⟨d, hd, hs⟩ := G.hstruct.lat_has_occ r s hv0
        exact ⟨d, hd, by rw [hs4_ga]; exact hs⟩
    · intro u hu
      rcases (hs4_hv u).mp hu with rfl | hu0
      · exact hm4.2.2.2.2.2.2.2.2.1
      · have hv0 := G.hstruct.valid_vid u hu0
        cases u with
        | d2 k =>
          cases k with
          | zero => simp [ValidVId, hws_f] at hv0
          | succ k' =>
            cases k' with
            | zero => simp [ValidVId, hx1_f] at hv0
            | succ k'' =>
              cases k'' with
              | zero => simp [ValidVId, hy1nt_f] at hv0
              | succ k''' =>
                cases k''' with
                | zero => simp [ValidVId, hy1_f] at hv0
                | succ _ => exact hv0
        | _ =>
          simp only [ValidVId, allowedS2Bool, hm4.1, hm4.2.2.1, hm4.2.2.2.2.2.2.1] at hv0 ⊢; exact hv0
    · intro u hu
      rcases (hs4_sel u).mp hu with rfl | hu0
      · exact ⟨fun h => VId.noConfusion h, fun h => VId.noConfusion h, fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
      · have hsv := G.hstruct.sel_valid u hu0
        exact ⟨hsv.1, hsv.2.1, fun i hi => by rw [hm4.1]; exact hsv.2.2.1 i hi, fun i hi => by rw [hm4.1]; exact hsv.2.2.2 i hi⟩
    · intro w c hm hnl
      rw [hs4_v2c_eq] at hm
      obtain ⟨L', R', hfr', hLR', hR7', hok⟩ := G.hstruct.v2c_base w c hm hnl
      refine ⟨L', R', hm4.2.2.1.trans hfr', hLR', hR7', ?_⟩
      cases w <;> simp only [hm4.1, hm4.2.2.2.2.1, hm4.2.2.2.2.2.1] at hok ⊢ <;> exact hok
    · intro r s c hm; rw [hs4_v2c_eq] at hm; exact G.hstruct.v2c_lat_self r s c hm
    · exact ⟨fun h => (by cases hm4.2.2.2.2.2.2.2.1.symm.trans h),
        fun _ => hm4.2.2.2.2.2.2.1 ▸ hrig_in,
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
  -- Build `GeoInv B b d2 s4`
  refine ⟨⟨G.hb, hStruct4,
    ⟨hm4.1.trans G.hspec.1, hm4.2.1.trans G.hspec.2.1, hm4.2.2.2.1.trans G.hspec.2.2.1,
     hm4.2.2.2.2.1.trans G.hspec.2.2.2.1, hm4.2.2.2.2.2.1.trans G.hspec.2.2.2.2.1,
     hm4.2.2.2.2.2.2.1.trans G.hspec.2.2.2.2.2⟩,
    fun L' R' hfr' => G.hfr L' R' (hm4.2.2.1 ▸ hfr'),
    ⟨fun _ => hw_mem,
     fun h => (by cases hm4.2.2.2.2.2.2.2.1.symm.trans h),
     fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.1.symm.trans h),
     fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h)⟩,
    ?_, ?_, ?_, ?_⟩, hm4⟩
  · intro u hu
    rcases (hs4_hv u).mp hu with rfl | hu0
    · exact ⟨wStarPt B, hw_mem, by simp [canonicalEmb]⟩
    · rw [hm4.2.2.1]; exact G.verts_mem u hu0
  · intro u v huv
    rcases (hs4_he u v).mp huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h0
    · exact Or.inl ⟨wStarPt B, B.rPt 3, by simp [canonicalEmb], by simp [canonicalEmb], hdists.2.1⟩
    · exact Or.inl ⟨B.rPt 3, wStarPt B, by simp [canonicalEmb], by simp [canonicalEmb], by rw [dist_comm]; exact hdists.2.1⟩
    · exact Or.inl ⟨wStarPt B, B.sPt 2, by simp [canonicalEmb], by simp [canonicalEmb], hdists.1⟩
    · exact Or.inl ⟨B.sPt 2, wStarPt B, by simp [canonicalEmb], by simp [canonicalEmb], by rw [dist_comm]; exact hdists.1⟩
    · rcases G.edge_spec u v h0 with hd | hsp
      · exact Or.inl (by rw [hm4.2.2.1]; exact hd)
      · right
        have lift : ∀ (a b : VId),
            ((a = .p (-1) ∧ b = .q 0) ∨
             (∃ i, b = .t i ∧ isTDef st.h i = true ∧ (canonicalEmb B st.flatRun d2 a = some (B.rPt i) ∨ canonicalEmb B st.flatRun d2 a = some (B.sPt (i + 1)))) ∨
             (∃ L' R' cw k, st.flatRun = some (L', R') ∧ isLat a = true ∧ st.getCoord a = some cw ∧ b = .q k ∧
               ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
             (a = .d2 1 ∧ b = .t 1) ∨ (a = .d2 3 ∧ b = .lat (-1) 3)) →
            ((a = .p (-1) ∧ b = .q 0) ∨
             (∃ i, b = .t i ∧ isTDef s4.h i = true ∧ (canonicalEmb B s4.flatRun d2 a = some (B.rPt i) ∨ canonicalEmb B s4.flatRun d2 a = some (B.sPt (i + 1)))) ∨
             (∃ L' R' cw k, s4.flatRun = some (L', R') ∧ isLat a = true ∧ s4.getCoord a = some cw ∧ b = .q k ∧
               ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
                (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
             (a = .d2 1 ∧ b = .t 1) ∨ (a = .d2 3 ∧ b = .lat (-1) 3)) := by
          intro a b h1'
          rcases h1' with h1' | ⟨i, h1', h2', h3'⟩ | ⟨L', R', cw, k, h1', h2', h3', h4', h5'⟩ | h1' | h1'
          · exact Or.inl h1'
          · exact Or.inr (Or.inl ⟨i, h1', by rw [hm4.1]; exact h2', by rw [hm4.2.2.1]; exact h3'⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨L', R', cw, k, hm4.2.2.1.trans h1', h2', (hs4_gc a).trans h3', h4', h5'⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1')))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h1')))
        exact hsp.elim (fun h1' => Or.inl (lift u v h1')) (fun h1' => Or.inr (lift v u h1'))
  · intro u x husel huemb
    have huv := hB4.sel_sub u husel
    rw [hs4_ge u huv]
    rcases (hs4_sel u).mp husel with rfl | husel0
    · rw [ite_eq_left rfl]
      have hx : x = wStarPt B := by simp [canonicalEmb] at huemb; exact huemb.symm
      subst hx
      have hne_sr : B.sPt 2 ≠ B.rPt 3 := fun h => by
        have := hF.1.2.2.2.1; rw [h, dist_self] at this; linarith
      have hsub : ({B.sPt 2, B.rPt 3} : Finset Plane) ⊆
          unitNbs M.X (wStarPt B) ∩ embedVOf (canonicalEmb B s4.flatRun d2) (s4.neighbors (.d2 0)) := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_inter, mem_embedVOf]
        rcases hy with rfl | rfl
        · exact ⟨Finset.mem_filter.mpr ⟨B.sPt_mem (by omega) (by omega), hdists.1⟩,
            ⟨.s 2, (mem_neighbors_iff s4 _ _).mpr ((hs4_he _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))), by simp [canonicalEmb]⟩⟩
        · exact ⟨Finset.mem_filter.mpr ⟨B.rPt_mem (by omega) (by omega), hdists.2.1⟩,
            ⟨.r 3, (mem_neighbors_iff s4 _ _).mpr ((hs4_he _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))), by simp [canonicalEmb]⟩⟩
      have hcard2 : 2 ≤ (unitNbs M.X (wStarPt B) ∩ embedVOf (canonicalEmb B s4.flatRun d2) (s4.neighbors (.d2 0))).card := by
        calc 2 = ({B.sPt 2, B.rPt 3} : Finset Plane).card := (Finset.card_pair hne_sr).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hdeg6 := M.deg_le_six hw_mem
      have hsdiff := Finset.card_sdiff_add_card_inter (unitNbs M.X (wStarPt B))
        (embedVOf (canonicalEmb B s4.flatRun d2) (s4.neighbors (.d2 0)))
      omega
    · have hne : u ≠ .d2 0 := fun h => by have hv := G.hstruct.sel_sub u husel0; rw [h, hnot_d20] at hv; cases hv
      rw [ite_eq_right hne]
      have hsub : unitNbs M.X x \ embedVOf (canonicalEmb B s4.flatRun d2) (s4.neighbors u) ⊆
          unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors u) := by
        refine Finset.sdiff_subset_sdiff (Finset.Subset.refl _) fun y hy => ?_
        rw [mem_embedVOf] at hy ⊢
        obtain ⟨w, hw, hwe⟩ := hy
        exact ⟨w, (mem_neighbors_iff s4 u w).mpr (hs4_he_mono u w ((mem_neighbors_iff st u w).mp hw)), by rw [hm4.2.2.1]; exact hwe⟩
      exact (Finset.card_le_card hsub).trans (G.ext_bound u x husel0 (hm4.2.2.1 ▸ huemb))
  · have he := G.hess
    refine ⟨fun i h1 h5 => ?_, ?_, fun i htd => ?_, fun h0 hh' h23 => ?_, ?_⟩
    · have hq := he.q_nbs i h1 h5
      exact ⟨hs4_he_mono _ _ hq.1, hs4_he_mono _ _ hq.2.1,
        fun hz => hs4_he_mono _ _ (hq.2.2.1 (hm4.2.1 ▸ hz)),
        fun hz => hs4_he_mono _ _ (hq.2.2.2.1 (hm4.2.1 ▸ hz)),
        (let ⟨ws, e1, e2⟩ := hq.2.2.2.2.1; ⟨ws, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1]; exact e2)⟩),
        (let ⟨wr, e1, e2⟩ := hq.2.2.2.2.2; ⟨wr, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1]; exact e2)⟩)⟩
    · have hq6 := he.q6_nbs
      exact ⟨hs4_he_mono _ _ hq6.1, hs4_he_mono _ _ hq6.2.1,
        fun hz => hs4_he_mono _ _ (hq6.2.2.1 (hm4.2.1 ▸ hz)),
        fun hz => hs4_he_mono _ _ (hq6.2.2.2 (hm4.2.1 ▸ hz))⟩
    · have ht := he.t_nbs i (hm4.1 ▸ htd)
      exact ⟨hs4_he_mono _ _ ht.1, hs4_he_mono _ _ ht.2.1,
        fun hd => (let ⟨wr, h1, h2⟩ := ht.2.2.1 hd; ⟨wr, hs4_he_mono _ _ h1, (by rw [hm4.2.2.1]; exact h2)⟩),
        fun hd => (let ⟨ws, h1, h2⟩ := ht.2.2.2 hd; ⟨ws, hs4_he_mono _ _ h1, (by rw [hm4.2.2.1]; exact h2)⟩)⟩
    · have hb' := he.brk_nbs h0 (hm4.1 ▸ hh') h23
      refine ⟨?_, ?_⟩
      · obtain ⟨ws, h1, h2, h3, h4, h5⟩ := hb'.1
        exact ⟨ws, (hs4_hv _).mpr (Or.inr h1), (by rw [hm4.2.2.1]; exact h2), hs4_he_mono _ _ h3,
          fun hd => hs4_he_mono _ _ (h4 hd),
          fun hd => (let ⟨wr, e1, e2⟩ := h5 hd; ⟨wr, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1]; exact e2)⟩)⟩
      · obtain ⟨wr, h1, h2, h3, h4, h5⟩ := hb'.2
        exact ⟨wr, (hs4_hv _).mpr (Or.inr h1), (by rw [hm4.2.2.1]; exact h2), hs4_he_mono _ _ h3,
          fun hd => hs4_he_mono _ _ (h4 hd),
          fun hd => (let ⟨ws, e1, e2⟩ := h5 hd; ⟨ws, hs4_he_mono _ _ e1, (by rw [hm4.2.2.1]; exact e2)⟩)⟩
    · refine ⟨fun h => (by cases hm4.2.2.2.2.2.2.2.1.symm.trans h),
        fun _ => ⟨(hs4_he _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))), (hs4_he _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩,
        fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.1.symm.trans h),
        fun h => (by cases hm4.2.2.2.2.2.2.2.2.2.2.1.symm.trans h)⟩

/-- Helper: updating one unused slot of `ActiveD2Pts` leaves `canonicalEmb` unchanged on all vertices of `st`. -/
lemma canonicalEmb_eq_of_d2_unused {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 d2' : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    (hx1 : st.hasX1 = true → d2'.x1Pt = d2.x1Pt)
    (hy1nt : st.hasY1nt = true → d2'.y1Pt = d2.y1Pt)
    (hy1 : st.hasY1 = true → d2'.yPt = d2.yPt)
    {u : VId} (hu : st.hasVert u = true) :
    canonicalEmb B st.flatRun d2' u = canonicalEmb B st.flatRun d2 u := by
  have hv := G.hstruct.valid_vid u hu
  cases u with
  | d2 k =>
    cases k with
    | zero => rfl
    | succ k' =>
      cases k' with
      | zero => simp only [canonicalEmb]; congr 1; exact hx1 hv
      | succ k'' =>
        cases k'' with
        | zero => simp only [canonicalEmb]; congr 1; exact hy1nt hv
        | succ k''' =>
          cases k''' with
          | zero => simp only [canonicalEmb]; congr 1; exact hy1 hv
          | succ _ => rfl
  | _ => rfl

end Erdos1066.Lower5_19.Steps

