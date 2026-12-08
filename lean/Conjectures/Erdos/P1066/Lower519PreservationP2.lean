import Conjectures.Erdos.P1066.Lower519Invariant
import Conjectures.Erdos.P1066.Lower519PreservationP1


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

/-- Helper: `refreshAll` Stage 2b (`v2c.foldl` degree caps for `isLat`, `isT`, and `q 6`) preserves `PostMergeInv`. -/
lemma refreshAll_stage2b {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {s : StripState} {L R : Nat}
    (Ps : PostMergeInv B b d2 s) (hfr_eq : s.flatRun = some (L, R)) :
    let s' : StripState := s.v2c.foldl (refreshV2cStep L R) s
    PostMergeInv B b d2 s' ∧ s'.flatRun = some (L, R) ∧ s'.v2c = s.v2c := by
  let Li : Int := Int.ofNat L
  let Ri : Int := Int.ofNat R
  have hRiLi : Ri - Li = (R : Int) - (L : Int) := by simp [Ri, Li]
  -- Prove per-item step for any `(w, cw) ∈ acc.v2c`:
  have hstep : ∀ (acc : StripState) (w : VId) (cw : Int × Int),
      PostMergeInv B b d2 acc → acc.flatRun = some (L, R) → (w, cw) ∈ acc.v2c →
      let r := refreshV2cStep L R acc (w, cw)
      PostMergeInv B b d2 r ∧ r.flatRun = some (L, R) ∧ r.v2c = acc.v2c := by
    intro acc w cw Pacc hfr_a hwm
    dsimp only [refreshV2cStep]
    have G := Pacc.hgeo
    have hfr := G.hfr L R hfr_a
    have hLR := hfr.1; have hR7 := hfr.2.1
    have heL := eVec_unit B.A (by omega : L ≤ 7)
    have hw_c : acc.getCoord w = some cw := (getCoord_eq_some_iff G.hstruct.v2c_nodup_fst w cw).mpr hwm
    have hw_v : acc.hasVert w = true := G.hstruct.v2c_sub w cw hwm
    obtain ⟨L', R', hfr', _, _, hw_lat⟩ := geoInv_coord_emb G hw_c
    rw [hfr_a] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
    let occDirs := eisDirs.filter (fun (d : Int × Int) => (acc.getAtCoord (cw.1 + d.1, cw.2 + d.2)).isSome)
    -- Case 1: `isLat w`
    by_cases hlat : isLat w = true
    · simp only [hlat, ↓reduceIte]
      have hlat_occ : ∃ d₀ ∈ eisDirs, (acc.getAtCoord (cw.1 + d₀.1, cw.2 + d₀.2)).isSome = true := by
        cases w with
        | lat r' s' =>
          have := G.hstruct.v2c_lat_self r' s' cw hwm; subst this
          exact G.hstruct.lat_has_occ r' s' hw_v
        | _ => simp [isLat] at hlat
      -- Characterize the `eisDirs.foldl` loop inductively!
      let dirStep := fun (stEc : StripState × Nat) (d : Int × Int) =>
        let (a, ec) := stEc
        let nc := (cw.1 + d.1, cw.2 + d.2)
        if (a.getAtCoord nc).isSome then (a, ec)
        else
          let (a1, ec1) :=
            if nc == (Ri - Li + 1, 1) && decide (R + 1 ≤ 7) && a.hasVert (VId.q (R + 1)) then
              (a.addEdge w (VId.q (R + 1)), ec + 1)
            else (a, ec)
          if nc == (-1, 1) && decide (L ≥ 1) && a1.hasVert (VId.q (L - 1)) then
            (a1.addEdge w (VId.q (L - 1)), ec1 + 1)
          else (a1, ec1)
      have hfold_lat : ∀ (ds : List (Int × Int)) (a : StripState) (ec : Nat),
          ds.Nodup → (∀ d ∈ ds, d ∈ eisDirs) →
          PostMergeInv B b d2 a → a.flatRun = some (L, R) → a.v2c = acc.v2c → a.verts = acc.verts →
          (ec = 0 ∨ (ec = 1 ∧ ∃ d_bad ∈ eisDirs, (a.getAtCoord (cw.1 + d_bad.1, cw.2 + d_bad.2)).isNone = true ∧
            ∃ k_bad : Nat, k_bad ≤ 7 ∧ a.hasEdge w (.q k_bad) = true ∧
            dist (B.qPt k_bad) (latPt (B.pPt (L : Int)) (B.eVec L) (cw.1 + d_bad.1, cw.2 + d_bad.2)) < 1 ∧
            ((cw.1 + d_bad.1, cw.2 + d_bad.2) = ((R : Int) - (L : Int) + 1, 1) ∨
             (cw.1 + d_bad.1, cw.2 + d_bad.2) = (-1, 1)) ∧
            d_bad ∉ ds)) →
          let (a', ec') := ds.foldl dirStep (a, ec)
          PostMergeInv B b d2 a' ∧ a'.flatRun = some (L, R) ∧ a'.v2c = acc.v2c ∧ a'.verts = acc.verts ∧
          (ec' = 0 ∨ (ec' = 1 ∧ ∃ d_bad ∈ eisDirs, (a'.getAtCoord (cw.1 + d_bad.1, cw.2 + d_bad.2)).isNone = true ∧
            ∃ k_bad : Nat, k_bad ≤ 7 ∧ a'.hasEdge w (.q k_bad) = true ∧
            dist (B.qPt k_bad) (latPt (B.pPt (L : Int)) (B.eVec L) (cw.1 + d_bad.1, cw.2 + d_bad.2)) < 1)) := by
        intro ds; induction ds with
        | nil =>
          intro a ec _ _ Pa hfra hv2ca hva hec
          refine ⟨Pa, hfra, hv2ca, hva, ?_⟩
          rcases hec with rfl | ⟨rfl, d_bad, hd1, hd2, k_bad, hk1, hk2, hk3, _, _⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨rfl, d_bad, hd1, hd2, k_bad, hk1, hk2, hk3⟩
        | cons d rest ih =>
          intro a ec hnd hsub Pa hfra hv2ca hva hec
          rw [List.nodup_cons] at hnd
          have hd_dir : d ∈ eisDirs := hsub d (List.mem_cons_self ..)
          have hrest_sub : ∀ d' ∈ rest, d' ∈ eisDirs := fun d' h => hsub d' (List.mem_cons_of_mem d h)
          simp only [List.foldl_cons, dirStep]
          set nc := (cw.1 + d.1, cw.2 + d.2)
          have hw_va : a.hasVert w = true := by dsimp only [StripState.hasVert]; rw [hva]; exact hw_v
          have hw_ca : a.getCoord w = some cw := by dsimp only [StripState.getCoord]; rw [hv2ca]; exact hw_c
          have hadd_q_pm : ∀ (k : Nat), a.hasVert (.q k) = true →
              ((1 ≤ L ∧ k = L - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
               (R + 1 ≤ 7 ∧ k = R + 1 ∧ eisNorm2 cw ((R : Int) - (L : Int) + 1, 1) = 1)) →
              PostMergeInv B b d2 (a.addEdge w (.q k)) ∧ (a.addEdge w (.q k)).flatRun = some (L, R) ∧
              (a.addEdge w (.q k)).v2c = acc.v2c ∧ (a.addEdge w (.q k)).verts = acc.verts := by
            intro k hqk hcl
            have hfa := addEdge_fields a w (.q k)
            have hw_isLat : ∃ r' s', w = .lat r' s' := by cases w <;> simp [isLat] at hlat; exact ⟨_, _, rfl⟩
            have Ga' : GeoInv B b d2 (a.addEdge w (.q k)) := geoInv_addEdge Pa.hgeo hw_va hqk
              (fun _ => Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨L, R, cw, k, hfra, hlat, hw_ca, rfl, hcl⟩)))))
              (fun _ _ h => by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; rcases hw_isLat with ⟨_, _, heq⟩; rw [heq] at h1; cases h1; cases h2)
              (fun _ x i h _ _ => by
                rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
                · cases h2
                · rcases hw_isLat with ⟨_, _, heq⟩; rw [heq] at h2; cases h2)
            exact ⟨⟨Ga', by simpa [NoFlankAlias, hfa.2.2.1, hfa.1, StripState.hasVert, hfa.2.2.2.2.2.2.2.2.2.2.2.1] using Pa.hno_alias,
              fun u c₁ v c₂ h1 h2 hn => (hasEdge_addEdge a w (.q k) u v).mpr
                (Or.inr (Pa.hlattice_nb u c₁ v c₂ (by simpa [StripState.getCoord, hfa.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using h1)
                  (by simpa [StripState.getCoord, hfa.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using h2) hn))⟩,
              hfa.2.2.1.trans hfra, hfa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hv2ca, hfa.2.2.2.2.2.2.2.2.2.2.2.1.trans hva⟩
          have hno_prev : ∀ (hnc : nc = ((R : Int) - (L : Int) + 1, 1) ∨ nc = (-1, 1)), ec = 0 := by
            intro hnc
            rcases hec with rfl | ⟨_, d_bad, _, _, _, _, _, _, hbad_nc, hbad_not⟩
            · rfl
            · exfalso
              have hne_d : d ≠ d_bad := fun h => hbad_not (h ▸ List.mem_cons_self ..)
              have hnorm_d : eisNorm2 cw nc = 1 := eisNorm2_add_eisDir cw d hd_dir
              have hnorm_bad : eisNorm2 cw (cw.1 + d_bad.1, cw.2 + d_bad.2) = 1 := eisNorm2_add_eisDir cw d_bad ‹_›
              rcases hnc with h1 | h1 <;> rcases hbad_nc with h2 | h2
              · have heq := h1.trans h2.symm; dsimp only [nc] at heq
                exact hne_d (Prod.ext (by have := congrArg Prod.fst heq; omega) (by have := congrArg Prod.snd heq; omega))
              · rw [h1] at hnorm_d; rw [h2] at hnorm_bad; exact not_both_extraCap_dirs hLR cw ⟨hnorm_bad, hnorm_d⟩
              · rw [h1] at hnorm_d; rw [h2] at hnorm_bad; exact not_both_extraCap_dirs hLR cw ⟨hnorm_d, hnorm_bad⟩
              · have heq := h1.trans h2.symm; dsimp only [nc] at heq
                exact hne_d (Prod.ext (by have := congrArg Prod.fst heq; omega) (by have := congrArg Prod.snd heq; omega))
          by_cases hocc : (a.getAtCoord nc).isSome = true
          · rw [ite_eq_left hocc]
            refine ih a ec hnd.2 hrest_sub Pa hfra hv2ca hva ?_
            rcases hec with rfl | ⟨rfl, d_bad, hd1, hd2, k_bad, hk1, hk2, hk3, hk4, hk5⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨rfl, d_bad, hd1, hd2, k_bad, hk1, hk2, hk3, hk4, fun h => hk5 (List.mem_cons_of_mem d h)⟩
          · rw [ite_eq_right hocc]
            have hnone : (a.getAtCoord nc).isNone = true := by cases h : a.getAtCoord nc; rfl; simp [h] at hocc
            by_cases hc1 : (nc == (Ri - Li + 1, 1) && decide (R + 1 ≤ 7) && a.hasVert (.q (R + 1))) = true
            · rw [ite_eq_left hc1]
              simp only [Bool.and_eq_true, coord_beq_iff, decide_eq_true_eq] at hc1
              rcases hc1 with ⟨⟨hnc1, hR6⟩, hqR⟩
              rw [hRiLi] at hnc1
              have hnorm1 : eisNorm2 cw ((R : Int) - (L : Int) + 1, 1) = 1 := hnc1 ▸ eisNorm2_add_eisDir cw d hd_dir
              have hc2_f : (nc == (-1, 1) && decide (L ≥ 1) && (a.addEdge w (.q (R + 1))).hasVert (.q (L - 1))) = false := by
                have hne_nc : nc ≠ (-1, 1) := by rw [hnc1]; intro h; have := congrArg Prod.fst h; omega
                have : (nc == (-1, 1)) = false := by cases h : (nc == (-1, 1)); rfl; exact (hne_nc (coord_beq_iff _ _ |>.mp h)).elim
                simp [this]
              rw [hc2_f]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hec0 : ec = 0 := hno_prev (Or.inl hnc1)
              obtain ⟨Pa1, hfr1, hv2c1, hva1⟩ := hadd_q_pm (R + 1) hqR (Or.inr ⟨hR6, rfl, hnorm1⟩)
              refine ih _ (ec + 1) hnd.2 hrest_sub Pa1 hfr1 hv2c1 hva1 ?_
              right; refine ⟨by omega, d, hd_dir, ?_, R + 1, hR6, ?_, ?_, Or.inl hnc1, hnd.1⟩
              · dsimp only [StripState.getAtCoord]; rw [hv2c1, ← hv2ca]; exact hnone
              · exact (hasEdge_addEdge a w (.q (R + 1)) w (.q (R + 1))).mpr
                  (Or.inl ⟨(by intro h; cases h; simp [isLat] at hlat), Or.inl ⟨rfl, rfl⟩⟩)
              · change dist (B.qPt (R + 1)) (latPt (B.pPt (L : Int)) (B.eVec L) nc) < 1
                rw [hnc1]; exact dist_qRp1_latPt_RLp1_1_lt_one B hfr hR6
            · rw [ite_eq_right hc1]
              by_cases hc2 : (nc == (-1, 1) && decide (L ≥ 1) && a.hasVert (.q (L - 1))) = true
              · rw [ite_eq_left hc2]
                simp only [Bool.and_eq_true, coord_beq_iff, decide_eq_true_eq] at hc2
                rcases hc2 with ⟨⟨hnc2, hL1⟩, hqL⟩
                have hnorm2 : eisNorm2 cw (-1, 1) = 1 := hnc2 ▸ eisNorm2_add_eisDir cw d hd_dir
                have hec0 : ec = 0 := hno_prev (Or.inr hnc2)
                obtain ⟨Pa1, hfr1, hv2c1, hva1⟩ := hadd_q_pm (L - 1) hqL (Or.inl ⟨hL1, rfl, hnorm2⟩)
                refine ih _ (ec + 1) hnd.2 hrest_sub Pa1 hfr1 hv2c1 hva1 ?_
                right; refine ⟨by omega, d, hd_dir, ?_, L - 1, by omega, ?_, ?_, Or.inr hnc2, hnd.1⟩
                · dsimp only [StripState.getAtCoord]; rw [hv2c1, ← hv2ca]; exact hnone
                · exact (hasEdge_addEdge a w (.q (L - 1)) w (.q (L - 1))).mpr
                    (Or.inl ⟨(by intro h; cases h; simp [isLat] at hlat), Or.inl ⟨rfl, rfl⟩⟩)
                · change dist (B.qPt (L - 1)) (latPt (B.pPt (L : Int)) (B.eVec L) nc) < 1
                  rw [hnc2]; exact dist_qLm1_latPt_m1_1_lt_one B hL1 (by omega)
              · rw [ite_eq_right hc2]
                refine ih a ec hnd.2 hrest_sub Pa hfra hv2ca hva ?_
                rcases hec with rfl | ⟨rfl, d_bad, hd1, hd2, k_bad, hk1, hk2, hk3, hk4, hk5⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨rfl, d_bad, hd1, hd2, k_bad, hk1, hk2, hk3, hk4, fun h => hk5 (List.mem_cons_of_mem d h)⟩
      -- Apply `hfold_lat` to `eisDirs`!
      have hfl_res := hfold_lat eisDirs acc 0 eisDirs_nodup (fun _ h => h) Pacc hfr_a rfl rfl (Or.inl rfl)
      rcases hres_eq : eisDirs.foldl dirStep (acc, 0) with ⟨acc', extraCap⟩
      rw [hres_eq] at hfl_res
      obtain ⟨Pacc', hfr', hv2c', _, hec'⟩ := hfl_res
      refine ⟨postMerge_minExt Pacc' w (6 - occDirs.length - extraCap) ?_, hfr', hv2c'⟩
      intro _ x hwx
      have hwc' : acc'.getCoord w = some cw := by dsimp only [StripState.getCoord]; rw [hv2c']; exact hw_c
      obtain ⟨L', R', hfr'', _, _, hw_lat'⟩ := geoInv_coord_emb Pacc'.hgeo hwc'
      rw [hfr'] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
      rw [hw_lat'] at hwx; have hx_eq : x = latPt (B.pPt (L : Int)) (B.eVec L) cw := (Option.some.inj hwx).symm
      subst hx_eq
      set O : Finset (Int × Int) := occDirs.toFinset
      have hO_card : O.card = occDirs.length := List.toFinset_card_of_nodup (eisDirs_nodup.filter _)
      have hO_sub : ∀ d ∈ O, d ∈ eisDirs := fun d hd => (List.mem_filter.mp (List.mem_toFinset.mp hd)).1
      have hO_mem : ∀ d ∈ O, latPt (B.pPt (L : Int)) (B.eVec L) (cw.1 + d.1, cw.2 + d.2) ∈ M.X := by
        intro d hd
        have hs := (List.mem_filter.mp (List.mem_toFinset.mp hd)).2
        cases hga : acc.getAtCoord (cw.1 + d.1, cw.2 + d.2) with
        | none => rw [hga] at hs; simp at hs
        | some u =>
          have huc := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd u _).mpr hga
          obtain ⟨L'', R'', hfr'', _, hu_v, hu_lat⟩ := geoInv_coord_emb G huc
          rw [hfr_a] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
          obtain ⟨y, hyX, hye⟩ := G.verts_mem u hu_v
          rw [hu_lat] at hye; exact Option.some.inj hye ▸ hyX
      have hO_nb : O.image (fun d => latPt (B.pPt (L : Int)) (B.eVec L) (cw.1 + d.1, cw.2 + d.2)) ⊆
          embedVOf (canonicalEmb B acc'.flatRun d2) (acc'.neighbors w) := by
        intro y hy; obtain ⟨d, hdO, rfl⟩ := Finset.mem_image.mp hy
        have hs := (List.mem_filter.mp (List.mem_toFinset.mp hdO)).2
        have hd_dir := hO_sub d hdO
        cases hga : acc.getAtCoord (cw.1 + d.1, cw.2 + d.2) with
        | none => rw [hga] at hs; simp at hs
        | some u =>
          have hga' : acc'.getAtCoord (cw.1 + d.1, cw.2 + d.2) = some u := by
            dsimp only [StripState.getAtCoord]; rw [hv2c']; exact hga
          have huc' := (getCoord_iff_getAtCoord Pacc'.hgeo.hstruct.v2c_nodup_fst Pacc'.hgeo.hstruct.v2c_nodup_snd u _).mpr hga'
          obtain ⟨L'', R'', hfr'', _, _, hu_lat⟩ := geoInv_coord_emb Pacc'.hgeo huc'
          rw [hfr'] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
          have hedge := Pacc'.hlattice_nb w cw u (cw.1 + d.1, cw.2 + d.2) hwc' huc' (eisNorm2_add_eisDir cw d hd_dir)
          exact (mem_embedVOf _ _ _).mpr ⟨u, (mem_neighbors_iff acc' w u).mpr hedge, hu_lat⟩
      rcases hec' with rfl | ⟨rfl, d_bad, hdb_dir, hdb_none, k_bad, hkb7, hkb_e, hkb_lt⟩
      · -- `extraCap = 0`: bound by `6 - O.card` via `unitNbs_card_le_six`!
        rw [Nat.sub_zero]
        set Opts := O.image (fun d => latPt (B.pPt (L : Int)) (B.eVec L) (cw.1 + d.1, cw.2 + d.2))
        have hOpts_sub_nbs : Opts ⊆ unitNbs M.X (latPt (B.pPt (L : Int)) (B.eVec L) cw) := by
          intro y hy; obtain ⟨d, hdO, rfl⟩ := Finset.mem_image.mp hy
          refine Finset.mem_filter.mpr ⟨hO_mem d hdO, ?_⟩
          exact (dist_latPt_eq_one_iff (B.pPt (L : Int)) heL cw _).mpr (eisNorm2_add_eisDir cw d (hO_sub d hdO))
        have hOpts_card : Opts.card = occDirs.length := by
          rw [← hO_card]; refine Finset.card_image_of_injective O fun d₁ d₂ h => ?_
          have heq := latPt_inj heL h
          exact Prod.ext (by have := congrArg Prod.fst heq; omega) (by have := congrArg Prod.snd heq; omega)
        have hc := Finset.card_le_card (Finset.sdiff_subset_sdiff
          (Finset.Subset.refl (unitNbs M.X (latPt (B.pPt (L : Int)) (B.eVec L) cw))) hO_nb)
        rw [Finset.card_sdiff_of_subset hOpts_sub_nbs, hOpts_card] at hc
        have hle6 := unitNbs_card_le_six M.hX (latPt (B.pPt (L : Int)) (B.eVec L) cw)
        exact hc.trans (by dsimp only [occDirs]; omega)
      · -- `extraCap = 1`: apply `lat_ext_cap_6_sub_occ_extra`!
        have hO_ne : O.Nonempty := by
          obtain ⟨d₀, hd₀_dir, hd₀_some⟩ := hlat_occ
          exact ⟨d₀, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hd₀_dir, hd₀_some⟩)⟩
        have hdb_not : d_bad ∉ O := by
          intro hmem; have hs := (List.mem_filter.mp (List.mem_toFinset.mp hmem)).2
          have hnone' : (acc.getAtCoord (cw.1 + d_bad.1, cw.2 + d_bad.2)).isNone = true := by
            dsimp only [StripState.getAtCoord] at hdb_none ⊢; rw [← hv2c']; exact hdb_none
          cases hga : acc.getAtCoord (cw.1 + d_bad.1, cw.2 + d_bad.2) <;> simp [hga] at hs hnone'
        have hq_in_nb : B.qPt k_bad ∈ embedVOf (canonicalEmb B acc'.flatRun d2) (acc'.neighbors w) :=
          (mem_embedVOf _ _ _).mpr ⟨.q k_bad, (mem_neighbors_iff acc' w (.q k_bad)).mpr hkb_e,
            by simp [canonicalEmb, hkb7]⟩
        have hun_sub : O.image (fun d => latPt (B.pPt (L : Int)) (B.eVec L) (cw.1 + d.1, cw.2 + d.2)) ∪ {B.qPt k_bad} ⊆
            embedVOf (canonicalEmb B acc'.flatRun d2) (acc'.neighbors w) :=
          Finset.union_subset hO_nb (Finset.singleton_subset_iff.mpr hq_in_nb)
        have hcap := lat_ext_cap_6_sub_occ_extra M.hX heL cw hO_sub hO_ne hO_mem hdb_dir hdb_not (qPt_mem B.A hkb7) hkb_lt
        have hc := (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hun_sub)).trans hcap
        rw [hO_card] at hc
        exact hc.trans (by dsimp only [occDirs]; omega)
    · simp only [hlat, Bool.false_eq_true, ↓reduceIte]
      -- Case 2: `isT w`
      by_cases hT : isT w = true
      · simp only [hT, ↓reduceIte]
        refine ⟨postMerge_minExt Pacc w (6 - occDirs.length -
            ((acc.neighbors w).filter (fun u => isRS u && (acc.getCoord u).isNone)).length) ?_, hfr_a, rfl⟩
        intro _ x hwx
        cases w with
        | t i =>
          classical
          obtain ⟨L', R', hfr', _, _, hok⟩ := G.hstruct.v2c_base (.t i) cw hwm rfl
          rw [hfr_a] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
          rcases hok with ⟨htd, hLi, hiR, rfl⟩
          have htd_b : isTDef B.hOpt i = true := geoInv_h_eq G ▸ htd
          simp only [canonicalEmb, htd_b, ↓reduceIte] at hwx
          have hx_eq : x = B.tPt i := (Option.some.inj hwx).symm
          subst hx_eq
          simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq] at htd
          have hi1 := htd.1.1; have hi4 := htd.1.2
          -- 1. Decompose the 6 Eisenstein directions around `cw = (i - L, 2)`:
          set dBL : Int × Int := (0, -1)
          set dBR : Int × Int := (1, -1)
          set dL  : Int × Int := (-1, 0)
          set dR  : Int × Int := (1, 0)
          set dTL : Int × Int := (-1, 1)
          set dTR : Int × Int := (0, 1)
          have hocc_eq : occDirs.length =
              (if (acc.getAtCoord ((i : Int) - (L : Int), 1)).isSome then 1 else 0) +
              (if (acc.getAtCoord ((i : Int) - (L : Int) + 1, 1)).isSome then 1 else 0) +
              (if (acc.getAtCoord ((i : Int) - (L : Int) - 1, 2)).isSome then 1 else 0) +
              (if (acc.getAtCoord ((i : Int) - (L : Int) + 1, 2)).isSome then 1 else 0) +
              (if (acc.getAtCoord ((i : Int) - (L : Int) - 1, 3)).isSome then 1 else 0) +
              (if (acc.getAtCoord ((i : Int) - (L : Int), 3)).isSome then 1 else 0) := by
            have h1 : ((i : Int) - (L : Int) + 1, (2 : Int) + 0) = ((i : Int) - (L : Int) + 1, 2) := Prod.ext (by omega) (by omega)
            have h2 : ((i : Int) - (L : Int) + 0, (2 : Int) + 1) = ((i : Int) - (L : Int), 3) := Prod.ext (by omega) (by omega)
            have h3 : ((i : Int) - (L : Int) + -1, (2 : Int) + 1) = ((i : Int) - (L : Int) - 1, 3) := Prod.ext (by omega) (by omega)
            have h4 : ((i : Int) - (L : Int) + -1, (2 : Int) + 0) = ((i : Int) - (L : Int) - 1, 2) := Prod.ext (by omega) (by omega)
            have h5 : ((i : Int) - (L : Int) + 0, (2 : Int) + -1) = ((i : Int) - (L : Int), 1) := Prod.ext (by omega) (by omega)
            have h6 : ((i : Int) - (L : Int) + 1, (2 : Int) + -1) = ((i : Int) - (L : Int) + 1, 1) := Prod.ext (by omega) (by omega)
            have hstep : ∀ (p : Int × Int → Bool) (x : Int × Int) (l : List (Int × Int)),
                (List.filter p (x :: l)).length = (if p x = true then 1 else 0) + (List.filter p l).length := by
              intro p x l; rw [List.filter_cons]; cases p x
              · simp
              · simp; omega
            dsimp only [occDirs, eisDirs]
            simp only [hstep, List.filter_nil, List.length_nil, h1, h2, h3, h4, h5, h6]
            omega
          -- Bottom two (`q_i`, `q_{i+1}`) are ALWAYS occupied!
          have hq0_occ : (acc.getAtCoord ((i : Int) - (L : Int), 1)).isSome = true := by
            have hqc := (G.hstruct.flat_v2c_present L R hfr_a).2.1 i hLi (by omega)
            rw [(getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd (.q i) _).mp hqc]; rfl
          have hq1_occ : (acc.getAtCoord ((i : Int) - (L : Int) + 1, 1)).isSome = true := by
            have hqc := (G.hstruct.flat_v2c_present L R hfr_a).2.1 (i + 1) (by omega) (by omega)
            have hca : ((i + 1 : Nat) : Int) - (L : Int) = (i : Int) - (L : Int) + 1 := by omega
            rw [hca] at hqc
            rw [(getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd (.q (i + 1)) _).mp hqc]; rfl
          -- 2. Classify `symFlanks ⊆ {.r i, .s (i + 1)}`
          set symF := (acc.neighbors (.t i)).filter (fun u => isRS u && (acc.getCoord u).isNone)
          have hsym_sub : ∀ u ∈ symF, u = .r i ∨ u = .s (i + 1) := by
            intro u hu
            have hm := List.mem_filter.mp hu
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
            have he := (mem_neighbors_iff acc (.t i) u).mp hm.1
            rw [hasEdge_symm] at he
            rcases G.hstruct.rs_t_edge_ok u i he hm.2.1 hm.2.2 with h1 | h2 | ⟨rfl, rfl⟩
            · exact Or.inl h1
            · exact Or.inr h2
            · exfalso
              have hx1_hv : acc.hasVert (.d2 1) = true := by
                obtain ⟨e, he_m, ⟨h1, _⟩ | ⟨_, h2⟩⟩ := (hasEdge_iff acc (.d2 1) (.t 1)).mp he
                · exact h1 ▸ (G.hstruct.edges_sub e he_m).1
                · exact h2 ▸ (G.hstruct.edges_sub e he_m).2
              have hx1_f : acc.hasX1 = true := G.hstruct.valid_vid (.d2 1) hx1_hv
              have hrne : acc.rigidSub ≠ .none := by
                have hrm := (G.hstruct.d2_flags_ok.2.2.1 hx1_f).2; intro h; rw [h] at hrm; simp at hrm
              obtain ⟨R', _, _, hfr3⟩ := G.hstruct.d2_flags_ok.2.2.2.2 hrne
              rw [hfr_a] at hfr3; rcases Prod.mk.inj (Option.some.inj hfr3) with ⟨rfl, rfl⟩; omega
          have hsym_len : symF.length ≤ (if .r i ∈ symF then 1 else 0) + (if .s (i + 1) ∈ symF then 1 else 0) := by
            classical
            have hnd : symF.Nodup := (neighbors_nodup acc (.t i)).filter _
            have hsub : symF.toFinset ⊆ (if .r i ∈ symF then ({.r i} : Finset VId) else ∅) ∪ (if .s (i + 1) ∈ symF then ({.s (i + 1)} : Finset VId) else ∅) := by
              intro u hu; have hu' := List.mem_toFinset.mp hu
              rcases hsym_sub u hu' with rfl | rfl
              · apply Finset.mem_union_left; simp [hu']
              · apply Finset.mem_union_right; simp [hu']
            have hc := Finset.card_le_card hsub
            rw [List.toFinset_card_of_nodup hnd] at hc
            have h1 := Finset.card_union_le (if .r i ∈ symF then ({.r i} : Finset VId) else ∅)
              (if .s (i + 1) ∈ symF then ({.s (i + 1)} : Finset VId) else ∅)
            have h2 : (if .r i ∈ symF then ({.r i} : Finset VId) else ∅).card = if .r i ∈ symF then 1 else 0 := by
              split_ifs <;> simp
            have h3 : (if .s (i + 1) ∈ symF then ({.s (i + 1)} : Finset VId) else ∅).card = if .s (i + 1) ∈ symF then 1 else 0 := by
              split_ifs <;> simp
            omega
          -- 3. Left exclusion: cannot have BOTH `(i - L - 1, 2)` occupied AND `.r i ∈ symF`!
          have hleft_excl : ¬((acc.getAtCoord ((i : Int) - (L : Int) - 1, 2)).isSome = true ∧ .r i ∈ symF) := by
            rintro ⟨hoccL, hr_sf⟩
            have hr_nb := (List.mem_filter.mp hr_sf).1
            have hr_none : acc.getCoord (.r i) = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hr_sf).2).2
            have hr_hv : acc.hasVert (.r i) = true := by
              obtain ⟨e, he_m, ⟨_, h2⟩ | ⟨h1, _⟩⟩ := (hasEdge_iff acc (.t i) (.r i)).mp ((mem_neighbors_iff _ _ _).mp hr_nb)
              · exact h2 ▸ (G.hstruct.edges_sub e he_m).2
              · exact h1 ▸ (G.hstruct.edges_sub e he_m).1
            have hvr := G.hstruct.valid_vid (.r i) hr_hv
            cases hga : acc.getAtCoord ((i : Int) - (L : Int) - 1, 2) with
            | none => rw [hga] at hoccL; simp at hoccL
            | some w0 =>
              have hw0_c := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd w0 _).mpr hga
              have hw0_m := (getCoord_eq_some_iff G.hstruct.v2c_nodup_fst w0 _).mp hw0_c
              have hw0_v := G.hstruct.v2c_sub w0 _ hw0_m
              by_cases hiL : i = L
              · subst hiL
                simp only [sub_self, zero_sub] at hw0_m hw0_c hga
                by_cases hwl : isLat w0 = true
                · cases w0 with
                  | lat r' s' =>
                    have := G.hstruct.v2c_lat_self r' s' (-1, 2) hw0_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩
                    have hna := (Pacc.hno_alias i R hfr_a).1 hi1 (by omega) hvr.2.2 hw0_v
                    have hrn : rName acc.h i = .r i := by
                      dsimp only [rName]; rcases hvr.2.2 with rfl | hbrk
                      · simp
                      · by_cases h1 : i = 1; subst h1; simp; simp [h1, hbrk]
                    rw [hrn, hr_hv] at hna; cases hna
                  | _ => simp [isLat] at hwl
                · have hbf : isLat w0 = false := by cases h : isLat w0; rfl; exact (hwl h).elim
                  obtain ⟨L', R', hfr', _, _, hok⟩ := G.hstruct.v2c_base w0 (-1, 2) hw0_m hbf
                  rw [hfr_a] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                  cases w0 with
                  | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                  | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                  | t k => rcases hok with ⟨_, hLk, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                  | s h0 => rcases hok with ⟨_, _, hRh0, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                  | r h1 =>
                    rcases hok with ⟨_, _, hih1, _, _⟩
                    subst hih1; rw [hr_none] at hw0_c; cases hw0_c
                  | _ => exact hok.elim
              · -- `L < i`: either `i = 1` (`L = 0`), or `acc.h = some (i - 1)` (contradicting `tau1 i = 0`!)
                rcases hvr.2.2 with rfl | hbrk
                · have hL0 : L = 0 := by omega
                  subst hL0
                  simp only [Int.ofNat_zero, sub_zero] at hw0_m hw0_c hga
                  have h1m1 : ((1 : Nat) : Int) - 1 = 0 := by norm_num
                  rw [h1m1] at hw0_m hw0_c hga
                  by_cases hwl : isLat w0 = true
                  · cases w0 with
                    | lat r' s' =>
                      have := G.hstruct.v2c_lat_self r' s' (0, 2) hw0_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩
                      have hna := (Pacc.hno_alias 0 R hfr_a).2.1 rfl hw0_v
                      rw [hr_hv] at hna; cases hna
                    | _ => simp [isLat] at hwl
                  · have hbf : isLat w0 = false := by cases h : isLat w0; rfl; exact (hwl h).elim
                    obtain ⟨L', R', hfr', _, _, hok⟩ := G.hstruct.v2c_base w0 (0, 2) hw0_m hbf
                    rw [hfr_a] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                    cases w0 with
                    | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                    | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                    | t k => rcases hok with ⟨htdk, _, _, hc'⟩; have := congrArg Prod.fst hc'; simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq] at htdk; omega
                    | s h0 => rcases hok with ⟨_, h23, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                    | r _ => rcases hok with ⟨_, _, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                    | _ => exact hok.elim
                · have hrange : 1 ≤ i - 1 ∧ i - 1 ≤ 4 := by
                    have hh := G.hspec.1.symm.trans hbrk
                    cases b <;> simp [bucketSpec] at hh <;> omega
                  have hτi : B.tau1 i = 0 := hfr.2.2 i (by omega) (by omega)
                  have hpos := (B.break_turn_sum (i := i - 1) hrange.1 hrange.2 ((geoInv_h_eq G).symm.trans hbrk)).2
                  rw [show i - 1 + 1 = i by omega] at hpos; linarith
          -- 4. Right exclusion: cannot have BOTH `(i - L + 1, 2)` occupied AND `.s (i + 1) ∈ symF`!
          have hright_excl : ¬((acc.getAtCoord ((i : Int) - (L : Int) + 1, 2)).isSome = true ∧ .s (i + 1) ∈ symF) := by
            rintro ⟨hoccR, hs_sf⟩
            have hs_nb := (List.mem_filter.mp hs_sf).1
            have hs_none : acc.getCoord (.s (i + 1)) = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hs_sf).2).2
            have hs_hv : acc.hasVert (.s (i + 1)) = true := by
              obtain ⟨e, he_m, ⟨_, h2⟩ | ⟨h1, _⟩⟩ := (hasEdge_iff acc (.t i) (.s (i + 1))).mp ((mem_neighbors_iff _ _ _).mp hs_nb)
              · exact h2 ▸ (G.hstruct.edges_sub e he_m).2
              · exact h1 ▸ (G.hstruct.edges_sub e he_m).1
            have hvs := G.hstruct.valid_vid (.s (i + 1)) hs_hv
            cases hga : acc.getAtCoord ((i : Int) - (L : Int) + 1, 2) with
            | none => rw [hga] at hoccR; simp at hoccR
            | some w0 =>
              have hw0_c := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd w0 _).mpr hga
              have hw0_m := (getCoord_eq_some_iff G.hstruct.v2c_nodup_fst w0 _).mp hw0_c
              have hw0_v := G.hstruct.v2c_sub w0 _ hw0_m
              by_cases hi1R : i + 1 = R
              · have hc_eq : ((i : Int) - (L : Int) + 1, (2 : Int)) = ((R : Int) - (L : Int), 2) := Prod.ext (by omega) rfl
                rw [hc_eq] at hw0_m hw0_c hga
                have hntR : isTDef acc.h R = false := by
                  rcases hvs.2.2 with h5 | hbrk
                  · rw [show R = 5 by omega]; simp [isTDef]
                  · simp only [isTDef, Bool.and_eq_false_iff, bne_eq_false_iff_eq]; right; rw [← hi1R]; exact hbrk
                by_cases hwl : isLat w0 = true
                · cases w0 with
                  | lat r' s' =>
                    have := G.hstruct.v2c_lat_self r' s' ((R : Int) - (L : Int), 2) hw0_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩
                    have hna := (Pacc.hno_alias L R hfr_a).2.2.1 (by omega) (by omega) hntR hw0_v
                    have hsn : sName acc.h R = .s R := by
                      dsimp only [sName]; rcases hvs.2.2 with h5 | hbrk
                      · rw [show R = 5 by omega]; simp
                      · by_cases h5' : R = 5; subst h5'; simp; simp [← hi1R, hbrk]
                    rw [hsn, ← hi1R, hs_hv] at hna; cases hna
                  | _ => simp [isLat] at hwl
                · have hbf : isLat w0 = false := by cases h : isLat w0; rfl; exact (hwl h).elim
                  obtain ⟨L', R', hfr', _, _, hok⟩ := G.hstruct.v2c_base w0 ((R : Int) - (L : Int), 2) hw0_m hbf
                  rw [hfr_a] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                  cases w0 with
                  | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                  | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                  | t k => rcases hok with ⟨_, _, hkR, hc'⟩; have := congrArg Prod.fst hc'; omega
                  | s h0 =>
                    rcases hok with ⟨_, _, hRh0, _, _⟩
                    have hEq : h0 = i + 1 := by omega
                    subst hEq; rw [hs_none] at hw0_c; cases hw0_c
                  | r _ => rcases hok with ⟨_, _, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                  | _ => exact hok.elim
              · rcases hvs.2.2 with h5 | hbrk
                · have hi4' : i = 4 := by omega
                  subst hi4'
                  have hc_eq : (((4 : Nat) : Int) - (L : Int) + 1, (2 : Int)) = (5 - (L : Int), 2) := Prod.ext (by omega) rfl
                  rw [hc_eq] at hw0_m hw0_c hga
                  by_cases hwl : isLat w0 = true
                  · cases w0 with
                    | lat r' s' =>
                      have := G.hstruct.v2c_lat_self r' s' (5 - (L : Int), 2) hw0_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩
                      have hna := (Pacc.hno_alias L R hfr_a).2.2.2 (by omega) (by omega) hw0_v
                      rw [hs_hv] at hna; cases hna
                    | _ => simp [isLat] at hwl
                  · have hbf : isLat w0 = false := by cases h : isLat w0; rfl; exact (hwl h).elim
                    obtain ⟨L', R', hfr', _, _, hok⟩ := G.hstruct.v2c_base w0 (5 - (L : Int), 2) hw0_m hbf
                    rw [hfr_a] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                    cases w0 with
                    | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                    | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                    | t k => rcases hok with ⟨htdk, _, _, hc'⟩; have := congrArg Prod.fst hc'; simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq] at htdk; omega
                    | s h0 => rcases hok with ⟨_, h23, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                    | r _ => rcases hok with ⟨_, _, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                    | _ => exact hok.elim
                · have hrange : 1 ≤ i + 1 ∧ i + 1 ≤ 4 := by
                    have hh := G.hspec.1.symm.trans hbrk
                    cases b <;> simp [bucketSpec] at hh <;> omega
                  have hτ : B.tau1 (i + 2) = 0 := hfr.2.2 (i + 2) (by omega) (by omega)
                  have hpos := (B.break_turn_sum (i := i + 1) hrange.1 hrange.2 ((geoInv_h_eq G).symm.trans hbrk)).2
                  linarith
          -- 5. Combine top neighbors `T ⊆ {topR, topL}` with `flat_t_ext_cap_two_sub_top`!
          set topR := latPt (B.pPt (L : Int)) (B.eVec L) ((i : Int) - (L : Int), 3)
          set topL := latPt (B.pPt (L : Int)) (B.eVec L) ((i : Int) - (L : Int) - 1, 3)
          set T : Finset Plane :=
            (if (acc.getAtCoord ((i : Int) - (L : Int), 3)).isSome then {topR} else ∅) ∪
            (if (acc.getAtCoord ((i : Int) - (L : Int) - 1, 3)).isSome then {topL} else ∅)
          have htop_ne : topR ≠ topL := fun h => by have := congrArg Prod.fst (latPt_inj heL h); omega
          have hT_card : T.card =
              (if (acc.getAtCoord ((i : Int) - (L : Int), 3)).isSome then 1 else 0) +
              (if (acc.getAtCoord ((i : Int) - (L : Int) - 1, 3)).isSome then 1 else 0) := by
            dsimp only [T]
            split_ifs <;> simp [htop_ne]
          have hT_sub : T ⊆ {topR, topL} := by
            intro y hy; dsimp only [T] at hy; rcases Finset.mem_union.mp hy with h | h <;>
              (split_ifs at h <;> simp_all)
          have hT_mem : T ⊆ M.X := by
            intro y hy; dsimp only [T] at hy
            rcases Finset.mem_union.mp hy with h | h
            · split_ifs at h with hTR
              · rw [Finset.mem_singleton] at h; subst h
                cases hga : acc.getAtCoord ((i : Int) - (L : Int), 3) with
                | none => rw [hga] at hTR; simp at hTR
                | some u =>
                  have huc := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd u _).mpr hga
                  obtain ⟨L'', R'', hfr'', _, hu_v, hu_lat⟩ := geoInv_coord_emb G huc
                  rw [hfr_a] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                  obtain ⟨p, hpX, hpe⟩ := G.verts_mem u hu_v; rw [hu_lat] at hpe; dsimp only [topR]; exact Option.some.inj hpe ▸ hpX
              · simp at h
            · split_ifs at h with hTL
              · rw [Finset.mem_singleton] at h; subst h
                cases hga : acc.getAtCoord ((i : Int) - (L : Int) - 1, 3) with
                | none => rw [hga] at hTL; simp at hTL
                | some u =>
                  have huc := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd u _).mpr hga
                  obtain ⟨L'', R'', hfr'', _, hu_v, hu_lat⟩ := geoInv_coord_emb G huc
                  rw [hfr_a] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                  obtain ⟨p, hpX, hpe⟩ := G.verts_mem u hu_v; rw [hu_lat] at hpe; dsimp only [topL]; exact Option.some.inj hpe ▸ hpX
              · simp at h
          have ht_nbs := G.hess.t_nbs i (by simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq]; exact htd)
          have hsub_ext : unitNbs M.X (B.tPt i) \ embedVOf (canonicalEmb B acc.flatRun d2) (acc.neighbors (.t i)) ⊆
              unitNbs M.X (B.tPt i) \ ({B.qPt i, B.qPt (i + 1), B.rPt i, B.sPt (i + 1)} ∪ T) := by
            intro y hy; rw [Finset.mem_sdiff] at hy ⊢
            refine ⟨hy.1, fun hmem => hy.2 ?_⟩
            rcases Finset.mem_union.mp hmem with hbase | htop
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hbase
              rcases hbase with rfl | rfl | rfl | rfl
              · exact (mem_embedVOf _ _ _).mpr ⟨.q i, (mem_neighbors_iff _ _ _).mpr ht_nbs.1, by simp [canonicalEmb, show i ≤ 7 by omega]⟩
              · exact (mem_embedVOf _ _ _).mpr ⟨.q (i + 1), (mem_neighbors_iff _ _ _).mpr ht_nbs.2.1, by simp [canonicalEmb, show i + 1 ≤ 7 by omega]⟩
              · obtain ⟨wr, hwr1, hwr2⟩ := ht_nbs.2.2.1 (Finset.mem_filter.mp hy.1).2
                exact (mem_embedVOf _ _ _).mpr ⟨wr, (mem_neighbors_iff _ _ _).mpr hwr1, hwr2⟩
              · obtain ⟨ws, hws1, hws2⟩ := ht_nbs.2.2.2 (Finset.mem_filter.mp hy.1).2
                exact (mem_embedVOf _ _ _).mpr ⟨ws, (mem_neighbors_iff _ _ _).mpr hws1, hws2⟩
            · dsimp only [T] at htop
              rcases Finset.mem_union.mp htop with h | h
              · split_ifs at h with hTR
                · rw [Finset.mem_singleton] at h; subst h
                  cases hga : acc.getAtCoord ((i : Int) - (L : Int), 3) with
                  | none => rw [hga] at hTR; simp at hTR
                  | some u =>
                    have huc := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd u _).mpr hga
                    obtain ⟨L'', R'', hfr'', _, _, hu_lat⟩ := geoInv_coord_emb G huc
                    rw [hfr_a] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                    have hedge := Pacc.hlattice_nb (.t i) ((i : Int) - (L : Int), 2) u ((i : Int) - (L : Int), 3) hw_c huc (by dsimp only [eisNorm2]; ring)
                    exact (mem_embedVOf _ _ _).mpr ⟨u, (mem_neighbors_iff _ _ _).mpr hedge, hu_lat⟩
                · simp at h
              · split_ifs at h with hTL
                · rw [Finset.mem_singleton] at h; subst h
                  cases hga : acc.getAtCoord ((i : Int) - (L : Int) - 1, 3) with
                  | none => rw [hga] at hTL; simp at hTL
                  | some u =>
                    have huc := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd u _).mpr hga
                    obtain ⟨L'', R'', hfr'', _, _, hu_lat⟩ := geoInv_coord_emb G huc
                    rw [hfr_a] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                    have hedge := Pacc.hlattice_nb (.t i) ((i : Int) - (L : Int), 2) u ((i : Int) - (L : Int) - 1, 3) hw_c huc (by dsimp only [eisNorm2]; ring)
                    exact (mem_embedVOf _ _ _).mpr ⟨u, (mem_neighbors_iff _ _ _).mpr hedge, hu_lat⟩
                · simp at h
          have hcap := (Finset.card_le_card hsub_ext).trans (flat_t_ext_cap_two_sub_top B hfr hi1 hi4 hLi hiR hT_sub hT_mem)
          rw [hocc_eq, hq0_occ, hq1_occ]
          simp only [↓reduceIte]
          have hl_sum : (if (acc.getAtCoord ((i : Int) - (L : Int) - 1, 2)).isSome = true then 1 else 0) +
              (if .r i ∈ symF then 1 else 0) ≤ 1 := by
            classical
            split_ifs with h1 h2; exact (hleft_excl ⟨h1, h2⟩).elim; omega; omega; omega
          have hr_sum : (if (acc.getAtCoord ((i : Int) - (L : Int) + 1, 2)).isSome = true then 1 else 0) +
              (if .s (i + 1) ∈ symF then 1 else 0) ≤ 1 := by
            classical
            split_ifs with h1 h2; exact (hright_excl ⟨h1, h2⟩).elim; omega; omega; omega
          classical
          omega
        | _ => simp [isT] at hT
      · simp only [hT, Bool.false_eq_true, ↓reduceIte]
        -- Case 3: `w == VId.q 6`
        by_cases hq6 : (w == VId.q 6) = true
        · rw [ite_eq_left hq6]
          have hw6 : w = .q 6 := (vid_beq_iff w (.q 6)).mp hq6
          subst hw6
          refine ⟨postMerge_minExt Pacc (.q 6) (2 - ((acc.neighbors (.q 6)).filter (fun u => !isPQ u)).length) ?_, hfr_a, rfl⟩
          intro _ x hwx
          simp only [canonicalEmb, show (6 : Nat) ≤ 7 by omega, ↓reduceIte] at hwx
          have hx_eq : x = B.qPt 6 := (Option.some.inj hwx).symm
          subst hx_eq
          obtain ⟨L', R', hfr', _, _, hok⟩ := G.hstruct.v2c_base (.q 6) cw hwm rfl
          rw [hfr_a] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
          rcases hok with ⟨hL6, h6R, _⟩
          set outL := (acc.neighbors (.q 6)).filter (fun u => !isPQ u)
          set S : Finset Plane := embedVOf (canonicalEmb B acc.flatRun d2) outL
          have hout_v : ∀ u ∈ outL, acc.hasVert u = true := by
            intro u hu
            have he := (mem_neighbors_iff acc (.q 6) u).mp (List.mem_filter.mp hu).1
            obtain ⟨e, he_m, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩ := (hasEdge_iff acc (.q 6) u).mp he
            · exact (G.hstruct.edges_sub e he_m).2
            · exact (G.hstruct.edges_sub e he_m).1
          have hS_card : S.card = outL.length :=
            card_embedVOf_eq_of_postMerge Pacc ((neighbors_nodup acc (.q 6)).filter _) hout_v
          have hS_sub : S ⊆ outNbs B.A 6 := by
            intro y hy; rw [mem_embedVOf] at hy
            obtain ⟨u, hu_m, huy⟩ := hy
            have hu_f := List.mem_filter.mp hu_m
            have hu_e := (mem_neighbors_iff acc (.q 6) u).mp hu_f.1
            have hu_npq : isPQ u = false := Bool.not_eq_true' _ |>.mp hu_f.2
            have hu_v := hout_v u hu_m
            obtain ⟨y', hy'X, hy'e⟩ := G.verts_mem u hu_v
            rw [huy] at hy'e; have hyX : y ∈ M.X := Option.some.inj hy'e ▸ hy'X
            -- Show `dist (B.qPt 6) y = 1` (NO `SpeculativeEdge` can touch `(.q 6, u)` when `L ≤ 6 ≤ R`!)
            have hd1 : dist (B.qPt 6) y = 1 := by
              rcases G.edge_spec (.q 6) u hu_e with ⟨a, c, ha, hc, hd⟩ | hsp
              · simp only [canonicalEmb, show (6 : Nat) ≤ 7 by omega, ↓reduceIte] at ha
                rw [huy] at hc; rw [Option.some.inj ha, Option.some.inj hc]; exact hd
              · exfalso
                have hno_sp : ∀ (a c : VId), a = .q 6 → ¬(
                    (a = .p (-1) ∧ c = .q 0) ∨
                    (∃ i, c = .t i ∧ isTDef acc.h i = true ∧
                      (canonicalEmb B acc.flatRun d2 a = some (B.rPt i) ∨ canonicalEmb B acc.flatRun d2 a = some (B.sPt (i + 1)))) ∨
                    (∃ L' R' cw' k, acc.flatRun = some (L', R') ∧ isLat a = true ∧ acc.getCoord a = some cw' ∧ c = .q k ∧
                      ((1 ≤ L' ∧ k = L' - 1 ∧ eisNorm2 cw' (-1, 1) = 1) ∨
                       (R' + 1 ≤ 7 ∧ k = R' + 1 ∧ eisNorm2 cw' ((R' : Int) - (L' : Int) + 1, 1) = 1))) ∨
                    (a = .d2 1 ∧ c = .t 1) ∨ (a = .d2 3 ∧ c = .lat (-1) 3)) := by
                  rintro a c rfl (⟨h, _⟩ | ⟨i, _, htd, hemb⟩ | ⟨_, _, _, _, _, hl, _, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
                  · cases h
                  · simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq] at htd
                    simp only [canonicalEmb, show (6 : Nat) ≤ 7 by omega, ↓reduceIte] at hemb
                    rcases hemb with h | h
                    · exact (rPt_ne_all_pq B htd.1.1 (by omega)).2 6 (by omega) (Option.some.inj h).symm
                    · exact (sPt_ne_all_pq B (by omega) (by omega)).2 6 (by omega) (Option.some.inj h).symm
                  · simp [isLat] at hl
                  · cases h
                  · cases h
                rcases hsp with h1 | h2
                · exact hno_sp (.q 6) u rfl h1
                · rcases h2 with ⟨_, h⟩ | ⟨_, h, _, _⟩ | ⟨L', R', _, k, hfr', _, _, hk, hcl⟩ | ⟨_, h⟩ | ⟨_, h⟩
                  · cases h
                  · cases h
                  · cases hk; rw [hfr_a] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                    rcases hcl with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> omega
                  · cases h
                  · cases h
            -- And `y ∉ {p_6, p_7, q_5, q_7}` by `postMerge_verts_inj` + `base_present`!
            have hbp := G.hstruct.base_present
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyX, hd1⟩, ?_, ?_, ?_, ?_⟩
            · rintro rfl; have := postMerge_verts_inj Pacc u (.p 6) (B.pPt 6) hu_v (hbp.1 6 (by omega) (by omega)) huy (by simp [canonicalEmb])
              rw [this] at hu_npq; simp [isPQ] at hu_npq
            · rintro rfl; have := postMerge_verts_inj Pacc u (.p 7) (B.pPt 7) hu_v (hbp.1 7 (by omega) (by omega)) huy (by simp [canonicalEmb])
              rw [this] at hu_npq; simp [isPQ] at hu_npq
            · rintro rfl; have := postMerge_verts_inj Pacc u (.q 5) (B.qPt 5) hu_v (hbp.2.1 5 (by omega)) huy (by simp [canonicalEmb])
              rw [this] at hu_npq; simp [isPQ] at hu_npq
            · rintro rfl; have := postMerge_verts_inj Pacc u (.q 7) (B.qPt 7) hu_v (hbp.2.1 7 (by omega)) huy (by simp [canonicalEmb])
              rw [this] at hu_npq; simp [isPQ] at hu_npq
          have hq6n := G.hess.q6_nbs
          have hsub_ext : unitNbs M.X (B.qPt 6) \ embedVOf (canonicalEmb B acc.flatRun d2) (acc.neighbors (.q 6)) ⊆
              unitNbs M.X (B.qPt 6) \ ({B.pPt 6, B.pPt 7, B.qPt 5, B.qPt 7} ∪ S) := by
            intro y hy; rw [Finset.mem_sdiff] at hy ⊢
            refine ⟨hy.1, fun hmem => hy.2 ?_⟩
            rcases Finset.mem_union.mp hmem with hbase | hS
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hbase
              rcases hbase with rfl | rfl | rfl | rfl
              · exact (mem_embedVOf _ _ _).mpr ⟨.p 6, (mem_neighbors_iff _ _ _).mpr hq6n.1, by simp [canonicalEmb]⟩
              · exact (mem_embedVOf _ _ _).mpr ⟨.p 7, (mem_neighbors_iff _ _ _).mpr hq6n.2.1, by simp [canonicalEmb]⟩
              · by_cases hz6 : z0 acc.z 6 = true
                · exact (mem_embedVOf _ _ _).mpr ⟨.q 5, (mem_neighbors_iff _ _ _).mpr (hq6n.2.2.1 hz6), by simp [canonicalEmb]⟩
                · exfalso
                  have hz6f : z0 B.zMask 6 = false := by
                    rw [← G.hspec.2.1]; cases h : z0 acc.z 6; rfl; exact (hz6 h).elim
                  have hsep := B.baseSepPQT_sound (u := .q 5) (v := .q 6) (x := B.qPt 5) (y := B.qPt 6)
                    (by simp [StripState.baseSepPQT, hz6f])
                    (by simp [StripBreakData.baseEmb]) (by simp [StripBreakData.baseEmb])
                  have := (Finset.mem_filter.mp hy.1).2; rw [dist_comm] at this; linarith
              · by_cases hz7 : z0 acc.z 7 = true
                · exact (mem_embedVOf _ _ _).mpr ⟨.q 7, (mem_neighbors_iff _ _ _).mpr (hq6n.2.2.2 hz7), by simp [canonicalEmb]⟩
                · exfalso
                  have hz7f : z0 B.zMask 7 = false := by
                    rw [← G.hspec.2.1]; cases h : z0 acc.z 7; rfl; exact (hz7 h).elim
                  have hsep := B.baseSepPQT_sound (u := .q 6) (v := .q 7) (x := B.qPt 6) (y := B.qPt 7)
                    (by simp [StripState.baseSepPQT, hz7f])
                    (by simp [StripBreakData.baseEmb]) (by simp [StripBreakData.baseEmb])
                  have := (Finset.mem_filter.mp hy.1).2; linarith
            · rw [mem_embedVOf] at hS ⊢
              obtain ⟨u, hu_m, huy⟩ := hS
              exact ⟨u, (List.mem_filter.mp hu_m).1, huy⟩
          have hc := (Finset.card_le_card hsub_ext).trans (ext_q6_le_two_sub B hS_sub)
          rwa [hS_card] at hc
        · rw [ite_eq_right hq6]; exact ⟨Pacc, hfr_a, rfl⟩
  -- Induct over `ps ⊆ s.v2c`!
  have hfold : ∀ (ps : List (VId × (Int × Int))) (acc : StripState),
      PostMergeInv B b d2 acc → acc.flatRun = some (L, R) → acc.v2c = s.v2c → (∀ p ∈ ps, p ∈ s.v2c) →
      let r := ps.foldl (refreshV2cStep L R) acc
      PostMergeInv B b d2 r ∧ r.flatRun = some (L, R) ∧ r.v2c = s.v2c := by
    intro ps; induction ps with
    | nil => intro acc Pa hfr hv2c _; exact ⟨Pa, hfr, hv2c⟩
    | cons p rest ih =>
      rcases p with ⟨w, cw⟩
      intro acc Pa hfr hv2c hsub
      simp only [List.foldl_cons]
      obtain ⟨Pa1, hfr1, hv2c1⟩ := hstep acc w cw Pa hfr (hv2c ▸ hsub (w, cw) (List.mem_cons_self ..))
      exact ih (refreshV2cStep L R acc (w, cw)) Pa1 hfr1 (hv2c1.trans hv2c) (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
  exact hfold s.v2c s Ps hfr_eq rfl (fun _ h => h)

/-- Helper: `refreshAll` Stage 2c (pinned-break cleanup & Lemma D1) preserves `PostMergeInv`. -/
lemma refreshAll_stage2c {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {s : StripState} {L R : Nat}
    (Ps : PostMergeInv B b d2 s) (hfr_eq : s.flatRun = some (L, R)) :
    let Li : Int := Int.ofNat L
    let Ri : Int := Int.ofNat R
    let sEnd :=
      match s.h, s.srAdj with
      | some h0, some sr =>
        if h0 == 2 || h0 == 3 then
          let s1 :=
            if L == h0 + 1 then
              match s.getAtCoord (-1, 2) with
              | none => s
              | some w =>
                let s' := s.removeEdge w (VId.q h0)
                let extraK := ((s'.neighbors w).filter (fun u =>
                  u != VId.q (h0 + 1) && u != VId.t (h0 + 1) && u != VId.s h0)).length
                let nOcc := (eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (-1 + dr, 2 + ds)).isSome)).length
                let srC := if s'.hasEdge w (VId.s h0) then 1 else 0
                s'.setExt w (min (6 - nOcc - srC) (2 - extraK))
            else s
          let s2 :=
            if R == h0 then
              match s1.getAtCoord (Ri - Li, 2) with
              | none => s1
              | some w =>
                let s' := s1.removeEdge w (VId.q (h0 + 1))
                let extraK := ((s'.neighbors w).filter (fun u =>
                  u != VId.q h0 && u != VId.t (h0 - 1) && u != VId.r (h0 + 1))).length
                let nOcc := (eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (Ri - Li + dr, 2 + ds)).isSome)).length
                let srC := if s'.hasEdge w (VId.r (h0 + 1)) then 1 else 0
                s'.setExt w (min (6 - nOcc - srC) (2 - extraK))
            else s1
          if h0 == 3 && sr && s2.eL == some true && s2.eR == some true && R == 3 &&
             (s2.getAtCoord (3 - Li, 3)).isSome && s2.hasVert (VId.r 4) then
            s2.minExt (VId.r 4) 1
          else s2
        else s
      | _, _ => s
    PostMergeInv B b d2 sEnd := by
  let Li : Int := Int.ofNat L
  let Ri : Int := Int.ofNat R
  have hRiLi : Ri - Li = (R : Int) - (L : Int) := by simp [Ri, Li]
  have hfr := Ps.hgeo.hfr L R hfr_eq
  have hLR := hfr.1; have hR7 := hfr.2.1
  cases hh0 : s.h with
  | none => exact Ps
  | some h0 =>
    cases hsr : s.srAdj with
    | none => exact Ps
    | some sr =>
      dsimp only
      by_cases h23 : (h0 == 2 || h0 == 3) = true
      · rw [ite_eq_left h23]
        have h23' : h0 = 2 ∨ h0 = 3 := by simpa [Bool.or_eq_true, beq_iff_eq] using h23
        have hbrk : B.hOpt = some h0 := (geoInv_h_eq Ps.hgeo).symm.trans hh0
        -- Step 1 (`L == h0 + 1`): clean `(w, q h0)` and tighten `ext w`
        let s1 :=
          if L == h0 + 1 then
            match s.getAtCoord (-1, 2) with
            | none => s
            | some w =>
              let s' := s.removeEdge w (VId.q h0)
              let extraK := ((s'.neighbors w).filter (fun u =>
                u != VId.q (h0 + 1) && u != VId.t (h0 + 1) && u != VId.s h0)).length
              let nOcc := (eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (-1 + dr, 2 + ds)).isSome)).length
              let srC := if s'.hasEdge w (VId.s h0) then 1 else 0
              s'.setExt w (min (6 - nOcc - srC) (2 - extraK))
          else s
        have hs1 : PostMergeInv B b d2 s1 ∧ s1.flatRun = some (L, R) ∧ s1.h = some h0 ∧
            s1.srAdj = some sr ∧ s1.eL = s.eL ∧ s1.eR = s.eR := by
          dsimp only [s1]
          by_cases hL : (L == h0 + 1) = true
          · rw [ite_eq_left hL]
            have hLeq : L = h0 + 1 := beq_iff_eq.mp hL
            cases hga : s.getAtCoord (-1, 2) with
            | none => exact ⟨Ps, hfr_eq, hh0, hsr, rfl, rfl⟩
            | some w =>
              dsimp only
              have hw_c := (getCoord_iff_getAtCoord Ps.hgeo.hstruct.v2c_nodup_fst Ps.hgeo.hstruct.v2c_nodup_snd w (-1, 2)).mpr hga
              have hw_m := (getCoord_eq_some_iff Ps.hgeo.hstruct.v2c_nodup_fst w (-1, 2)).mp hw_c
              have hw_v := Ps.hgeo.hstruct.v2c_sub w (-1, 2) hw_m
              obtain ⟨L', R', hfr', _, _, hw_lat⟩ := geoInv_coord_emb Ps.hgeo hw_c
              rw [hfr_eq] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
              have hw_mem_X : latPt (B.pPt (L : Int)) (B.eVec L) (-1, 2) ∈ M.X := by
                obtain ⟨x, hxX, hxe⟩ := Ps.hgeo.verts_mem w hw_v; rw [hw_lat] at hxe; exact Option.some.inj hxe ▸ hxX
              have hw_r : latPt (B.pPt (L : Int)) (B.eVec L) (-1, 2) = B.rPt (h0 + 1) := by
                rw [hLeq]; exact latPt_m1_2_eq_rPt B (by omega) (by omega) (hLeq ▸ hw_mem_X)
              have hw_emb_r : canonicalEmb B s.flatRun d2 w = some (B.rPt (h0 + 1)) := by rw [hw_lat, hw_r]
              have hw_kind : w = .lat (-1) 2 ∨ w = .r (h0 + 1) := by
                by_cases hl : isLat w = true
                · cases w with
                  | lat r' s' => have := Ps.hgeo.hstruct.v2c_lat_self r' s' (-1, 2) hw_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩; exact Or.inl rfl
                  | _ => simp [isLat] at hl
                · have hbf : isLat w = false := by cases h : isLat w; rfl; exact (hl h).elim
                  obtain ⟨L', R', hfr'', _, _, hok⟩ := Ps.hgeo.hstruct.v2c_base w (-1, 2) hw_m hbf
                  rw [hfr_eq] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                  cases w with
                  | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                  | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                  | t k => rcases hok with ⟨_, hLk, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                  | s k => rcases hok with ⟨_, _, hRk, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                  | r k => rcases hok with ⟨_, _, hLk, _, _⟩; right; rw [← hLk, hLeq]
                  | _ => exact hok.elim
              have hqh0_none : s.getCoord (.q h0) = none := by
                cases hgc : s.getCoord (.q h0) with
                | none => rfl
                | some c =>
                  exfalso; have hm := (getCoord_eq_some_iff Ps.hgeo.hstruct.v2c_nodup_fst (.q h0) c).mp hgc
                  obtain ⟨L', R', hfr'', _, _, hok⟩ := Ps.hgeo.hstruct.v2c_base (.q h0) c hm rfl
                  rw [hfr_eq] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩; omega
              have hpin_sep : 1 < dist (B.rPt (h0 + 1)) (B.qPt h0) := by
                rw [← hw_r, hLeq]; exact pinL_sep_q B (by omega) (by omega) hbrk
              set s' := s.removeEdge w (.q h0)
              have hfr_s' : s'.flatRun = some (L, R) := hfr_eq
              have hh_s' : s'.h = some h0 := hh0
              have hw_c' : s'.getCoord w = some (-1, 2) := hw_c
              have hw_emb' : canonicalEmb B s'.flatRun d2 w = some (B.rPt (h0 + 1)) := hw_emb_r
              have Ps' : PostMergeInv B b d2 s' := postMerge_removeEdge_nonunit_q Ps (by omega : h0 ≤ 7)
                (fun x hx => by rw [hw_emb_r] at hx; rw [← Option.some.inj hx]; exact ne_of_gt hpin_sep)
                hqh0_none
                (fun j h => by rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h))
                (fun j h => by rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h))
                (fun i h => by rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h))
                (fun i h => by rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h))
                (by rw [hw_emb_r]; intro h; have := Option.some.inj h
                    have ho := outNbs_inter_succ_eq_tPt B (by omega : 1 ≤ h0) (by omega)
                      (B.rPt_mem_outNbs (by omega) (by omega)) (this.symm ▸ B.rPt_mem_outNbs (by omega) (by omega))
                    exact ho.2 hbrk)
                (by rw [hw_emb_r]; intro h; have := Option.some.inj h
                    have ho := outNbs_inter_succ_eq_tPt B (by omega : 1 ≤ h0) (by omega)
                      (B.sPt_mem_outNbs (by omega) (by omega)) (this.symm ▸ B.rPt_mem_outNbs (by omega) (by omega))
                    exact ho.2 hbrk)
                (fun h0' hh0' _ => by
                  rw [hh0] at hh0'; cases Option.some.inj hh0'
                  refine ⟨fun heq => by
                      rw [hw_emb_r] at heq; exfalso
                      have ho := outNbs_inter_succ_eq_tPt B (by omega : 1 ≤ h0) (by omega)
                        (B.sPt_mem_outNbs (by omega) (by omega)) ((Option.some.inj heq).symm ▸ B.rPt_mem_outNbs (by omega) (by omega))
                      exact ho.2 hbrk,
                    fun _ => by omega⟩)
              -- Now verify `ext w ≤ min (6 - nOcc - srC) (2 - extraK)` on `s'`!
              set extraL := (s'.neighbors w).filter (fun u => u != .q (h0 + 1) && u != .t (h0 + 1) && u != .s h0)
              set occL := eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (-1 + dr, 2 + ds)).isSome)
              set srC := if s'.hasEdge w (.s h0) then 1 else 0
              refine ⟨postMerge_setExt Ps' w (min (6 - occL.length - srC) (2 - extraL.length)) ?_, hfr_eq, hh0, hsr, rfl, rfl⟩
              intro _ x hwx
              rw [hw_emb'] at hwx; have hx_eq : x = B.rPt (h0 + 1) := (Option.some.inj hwx).symm; subst hx_eq
              apply le_min
              · -- Half 1: `≤ 6 - occL.length - srC`
                have heL := eVec_unit B.A (by omega : L ≤ 7)
                set O := occL.toFinset
                set Opts := O.image (fun d => latPt (B.pPt (L : Int)) (B.eVec L) (-1 + d.1, 2 + d.2))
                have hOpts_card : Opts.card = occL.length := by
                  rw [← List.toFinset_card_of_nodup (eisDirs_nodup.filter _)]
                  refine Finset.card_image_of_injective O fun d₁ d₂ h => ?_
                  have heq := latPt_inj heL h
                  exact Prod.ext (by have := congrArg Prod.fst heq; omega) (by have := congrArg Prod.snd heq; omega)
                have hOpts_sub_nb : Opts ⊆ unitNbs M.X (B.rPt (h0 + 1)) ∩ embedVOf (canonicalEmb B s'.flatRun d2) (s'.neighbors w) := by
                  intro y hy; obtain ⟨⟨dr, ds⟩, hdO, rfl⟩ := Finset.mem_image.mp hy
                  have hm := List.mem_filter.mp (List.mem_toFinset.mp hdO)
                  dsimp only at hm
                  cases hgu : s'.getAtCoord (-1 + dr, 2 + ds) with
                  | none => rw [hgu] at hm; simp at hm
                  | some u =>
                    have huc := (getCoord_iff_getAtCoord Ps'.hgeo.hstruct.v2c_nodup_fst Ps'.hgeo.hstruct.v2c_nodup_snd u _).mpr hgu
                    obtain ⟨L'', R'', hfr'', _, huv, hulat⟩ := geoInv_coord_emb Ps'.hgeo huc
                    rw [hfr_s'] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                    obtain ⟨p, hpX, hpe⟩ := Ps'.hgeo.verts_mem u huv; rw [hulat] at hpe
                    have hd1 : dist (B.rPt (h0 + 1)) (latPt (B.pPt (L : Int)) (B.eVec L) (-1 + dr, 2 + ds)) = 1 := by
                      rw [← hw_r]; exact (dist_latPt_eq_one_iff (B.pPt (L : Int)) heL (-1, 2) _).mpr (eisNorm2_add_eisDir (-1, 2) (dr, ds) hm.1)
                    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Option.some.inj hpe ▸ hpX, hd1⟩,
                      (mem_embedVOf _ _ _).mpr ⟨u, (mem_neighbors_iff _ _ _).mpr
                        (Ps'.hlattice_nb w (-1, 2) u _ hw_c' huc (eisNorm2_add_eisDir (-1, 2) (dr, ds) hm.1)), hulat⟩⟩
                by_cases hsr_e : s'.hasEdge w (.s h0) = true
                · have hsrC1 : srC = 1 := ite_eq_left hsr_e
                  rw [hsrC1]
                  -- `(w, .s h0)` cannot be `SpeculativeEdge`, so `dist (B.rPt (h0 + 1)) (B.sPt h0) = 1`!
                  have hd_sr : dist (B.rPt (h0 + 1)) (B.sPt h0) = 1 := by
                    rcases Ps'.hgeo.edge_spec w (.s h0) hsr_e with ⟨a, c, ha, hc, hd⟩ | hsp
                    · rw [hw_emb'] at ha; simp only [canonicalEmb, ite_eq_left (by omega : 1 ≤ h0 ∧ h0 ≤ 5)] at hc
                      rw [Option.some.inj ha, Option.some.inj hc]; exact hd
                    · exfalso
                      rcases hsp with (⟨h, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩) |
                                      (⟨h, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, _, _, _, h, _, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · cases h
                      · cases h
                      · cases h
                      · cases h
                      · cases h
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · simp [isLat] at h
                      · cases h
                      · cases h
                  have hs_not_O : B.sPt h0 ∉ Opts := by
                    intro hmem; obtain ⟨⟨dr, ds⟩, hdO, hd_eq⟩ := Finset.mem_image.mp hmem
                    have hm := List.mem_filter.mp (List.mem_toFinset.mp hdO)
                    dsimp only at hm
                    cases hgu : s'.getAtCoord (-1 + dr, 2 + ds) with
                    | none => rw [hgu] at hm; simp at hm
                    | some u =>
                      have huc := (getCoord_iff_getAtCoord Ps'.hgeo.hstruct.v2c_nodup_fst Ps'.hgeo.hstruct.v2c_nodup_snd u _).mpr hgu
                      obtain ⟨L'', R'', hfr'', _, huv, hulat⟩ := geoInv_coord_emb Ps'.hgeo huc
                      rw [hfr_s'] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                      have hs_hv : s'.hasVert (.s h0) = true := (Ps'.hgeo.hstruct.base_present.2.2.2.1 h0 hh_s' h23').2 L R hfr_s' hLeq
                      have hueq := postMerge_verts_inj Ps' u (.s h0) (B.sPt h0) huv hs_hv (by rw [hulat, hd_eq]) (by simp [canonicalEmb, show 1 ≤ h0 ∧ h0 ≤ 5 by omega])
                      subst hueq
                      have hms := (getCoord_eq_some_iff Ps'.hgeo.hstruct.v2c_nodup_fst (.s h0) _).mp huc
                      obtain ⟨L''', R''', hfr''', _, _, hok⟩ := Ps'.hgeo.hstruct.v2c_base (.s h0) _ hms rfl
                      rw [hfr_s'] at hfr'''; rcases Prod.mk.inj (Option.some.inj hfr''') with ⟨rfl, rfl⟩
                      omega
                  have hun_sub : insert (B.sPt h0) Opts ⊆ unitNbs M.X (B.rPt (h0 + 1)) :=
                    Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨B.sPt_mem (by omega) (by omega), hd_sr⟩,
                      hOpts_sub_nb.trans Finset.inter_subset_left⟩
                  have hun_nb : insert (B.sPt h0) Opts ⊆ embedVOf (canonicalEmb B s'.flatRun d2) (s'.neighbors w) :=
                    Finset.insert_subset_iff.mpr ⟨(mem_embedVOf _ _ _).mpr ⟨.s h0, (mem_neighbors_iff _ _ _).mpr hsr_e,
                      by simp [canonicalEmb, show 1 ≤ h0 ∧ h0 ≤ 5 by omega]⟩, hOpts_sub_nb.trans Finset.inter_subset_right⟩
                  have hc := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl (unitNbs M.X (B.rPt (h0 + 1)))) hun_nb)
                  rw [Finset.card_sdiff_of_subset hun_sub, Finset.card_insert_of_notMem hs_not_O, hOpts_card] at hc
                  have hle6 := unitNbs_card_le_six M.hX (B.rPt (h0 + 1))
                  omega
                · have hsrC0 : srC = 0 := ite_eq_right hsr_e
                  rw [hsrC0, Nat.sub_zero]
                  have hc := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl (unitNbs M.X (B.rPt (h0 + 1)))) (hOpts_sub_nb.trans Finset.inter_subset_right))
                  rw [Finset.card_sdiff_of_subset (hOpts_sub_nb.trans Finset.inter_subset_left), hOpts_card] at hc
                  have hle6 := unitNbs_card_le_six M.hX (B.rPt (h0 + 1))
                  omega
              · -- Half 2: `≤ 2 - extraL.length` via `lemma_3_2_rhp1_ext_le_two`!
                set E := embedVOf (canonicalEmb B s'.flatRun d2) extraL
                have hex_v : ∀ u ∈ extraL, s'.hasVert u = true := by
                  intro u hu
                  have he := (mem_neighbors_iff s' w u).mp (List.mem_filter.mp hu).1
                  obtain ⟨e, he_m, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩ := (hasEdge_iff s' w u).mp he
                  · exact (Ps'.hgeo.hstruct.edges_sub e he_m).2
                  · exact (Ps'.hgeo.hstruct.edges_sub e he_m).1
                have hE_card : E.card = extraL.length :=
                  card_embedVOf_eq_of_postMerge Ps' ((neighbors_nodup s' w).filter _) hex_v
                have hE_sub : E ⊆ unitNbs M.X (B.rPt (h0 + 1)) \ {B.qPt (h0 + 1), B.tPt (h0 + 1), B.sPt h0} := by
                  intro y hy; rw [mem_embedVOf] at hy
                  obtain ⟨u, hu_m, huy⟩ := hy
                  have hu_f := List.mem_filter.mp hu_m
                  have hu_e := (mem_neighbors_iff s' w u).mp hu_f.1
                  simp only [Bool.and_eq_true, vid_bne_iff] at hu_f
                  obtain ⟨⟨hu_nq, hu_nt⟩, hu_ns⟩ := hu_f.2
                  have hu_v := hex_v u hu_m
                  obtain ⟨y', hy'X, hy'e⟩ := Ps'.hgeo.verts_mem u hu_v
                  rw [huy] at hy'e; have hyX : y ∈ M.X := Option.some.inj hy'e ▸ hy'X
                  -- `(w, u)` cannot be `SpeculativeEdge`!
                  have hd1 : dist (B.rPt (h0 + 1)) y = 1 := by
                    rcases Ps'.hgeo.edge_spec w u hu_e with ⟨a, c, ha, hc, hd⟩ | hsp
                    · change canonicalEmb B s.flatRun d2 w = some a at ha
                      rw [hw_emb_r] at ha; rw [huy] at hc; rw [Option.some.inj ha, Option.some.inj hc]; exact hd
                    · exfalso
                      rcases hsp with (⟨h, _⟩ | ⟨i, rfl, htd, hemb⟩ | ⟨L', R', cw', k, hfr', _, hwc', rfl, hcl⟩ | ⟨h, _⟩ | ⟨h, _⟩) |
                                      (⟨_, h⟩ | ⟨i, h, _, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rw [hw_emb'] at hemb
                        simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at htd
                        rcases hemb with h | h
                        · have heq := Option.some.inj h
                          have hi_ne : i ≠ h0 + 1 := fun hi => hu_nt (congrArg VId.t hi)
                          have hi_ne0 : i ≠ h0 := fun hi => htd.2 (by rw [hh_s', hi])
                          by_cases hlt : i + 2 ≤ h0 + 1
                          · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B htd.1.1 hlt (by omega))
                              (B.rPt_mem_outNbs htd.1.1 (by omega)) (heq ▸ B.rPt_mem_outNbs (by omega) (by omega))
                          · by_cases hgt : (h0 + 1) + 2 ≤ i
                            · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B (by omega) hgt (by omega))
                                (B.rPt_mem_outNbs (by omega) (by omega)) (heq.symm ▸ B.rPt_mem_outNbs htd.1.1 (by omega))
                            · have hi2 : i = h0 + 2 := by omega
                              subst hi2
                              have ho := outNbs_inter_succ_eq_tPt B (by omega) (by omega)
                                (B.rPt_mem_outNbs (by omega) (by omega)) (heq.symm ▸ B.rPt_mem_outNbs (by omega) (by omega))
                              have := (B.nonbreak_eq_tPt (by omega) (by omega) ho.2).1
                              exact B.sPt_ne_rPt (by omega) (by omega) (this.trans ho.1.symm)
                        · have heq := Option.some.inj h
                          have hi_ne0 : i ≠ h0 := fun hi => htd.2 (by rw [hh_s', hi])
                          by_cases hlt : i + 1 + 2 ≤ h0 + 1
                          · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B (by omega) hlt (by omega))
                              (B.sPt_mem_outNbs (by omega) (by omega)) (heq ▸ B.rPt_mem_outNbs (by omega) (by omega))
                          · by_cases hgt : (h0 + 1) + 2 ≤ i + 1
                            · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B (by omega) hgt (by omega))
                                (B.rPt_mem_outNbs (by omega) (by omega)) (heq.symm ▸ B.sPt_mem_outNbs (by omega) (by omega))
                            · by_cases h1 : i + 1 = h0 + 1
                              · omega
                              · by_cases h2 : i + 1 = h0
                                · have ho := outNbs_inter_succ_eq_tPt B (by omega) (by omega)
                                    (h2 ▸ B.sPt_mem_outNbs (by omega) (by omega)) (heq.symm ▸ B.rPt_mem_outNbs (by omega) (by omega))
                                  exact ho.2 hbrk
                                · have h3 : i + 1 = h0 + 2 := by omega
                                  have ho := outNbs_inter_succ_eq_tPt B (by omega) (by omega)
                                    (B.rPt_mem_outNbs (by omega) (by omega)) (h3 ▸ heq.symm ▸ B.sPt_mem_outNbs (by omega) (by omega))
                                  have := (B.nonbreak_eq_tPt (by omega) (by omega) ho.2).1
                                  exact B.sPt_ne_rPt (by omega) (by omega) (this.trans ho.1.symm)
                      · rw [hfr_s'] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                        rw [hw_c'] at hwc'; cases Option.some.inj hwc'
                        rcases hcl with ⟨_, rfl, _⟩ | ⟨_, _, hnorm⟩
                        · have hrm := ((hasEdge_removeEdge s w (.q h0) w (.q (L - 1))).mp hu_e).2
                          exact hrm (Or.inl ⟨rfl, by congr 1; omega⟩)
                        · dsimp only [eisNorm2] at hnorm; nlinarith [sq_nonneg ((R : Int) - (L : Int) + 2)]
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                  have hbp := Ps'.hgeo.hstruct.base_present
                  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyX, hd1⟩, ?_⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  refine ⟨?_, ?_, ?_⟩
                  · rintro rfl; exact hu_nq (postMerge_verts_inj Ps' u (.q (h0 + 1)) (B.qPt (h0 + 1)) hu_v (hbp.2.1 (h0 + 1) (by omega)) huy (by simp [canonicalEmb, show h0 + 1 ≤ 7 by omega]))
                  · rintro rfl
                    have htd1 : isTDef s'.h (h0 + 1) = true := by rw [hh_s']; simp [isTDef]; omega
                    exact hu_nt (postMerge_verts_inj Ps' u (.t (h0 + 1)) (B.tPt (h0 + 1)) hu_v (hbp.2.2.1 (h0 + 1) htd1) huy
                      (by simp [canonicalEmb, ← geoInv_h_eq Ps'.hgeo, htd1]))
                  · rintro rfl
                    have hsh : s'.hasVert (.s h0) = true := (hbp.2.2.2.1 h0 hh_s' h23').2 L R hfr_s' hLeq
                    exact hu_ns (postMerge_verts_inj Ps' u (.s h0) (B.sPt h0) hu_v hsh huy (by simp [canonicalEmb, show 1 ≤ h0 ∧ h0 ≤ 5 by omega]))
                have hdisj_E : Disjoint (unitNbs M.X (B.rPt (h0 + 1)) \ embedVOf (canonicalEmb B s'.flatRun d2) (s'.neighbors w)) E := by
                  refine Finset.disjoint_left.mpr fun y hy1 hy2 => (Finset.mem_sdiff.mp hy1).2 ?_
                  rw [mem_embedVOf] at hy2 ⊢
                  obtain ⟨u, hu_m, huy⟩ := hy2
                  exact ⟨u, (List.mem_filter.mp hu_m).1, huy⟩
                -- Also `{q_{h0+1}, t_{h0+1}, s_{h0}}` is covered in `s'.neighbors w` whenever adjacent!
                have hrem_sub : unitNbs M.X (B.rPt (h0 + 1)) \ embedVOf (canonicalEmb B s'.flatRun d2) (s'.neighbors w) ⊆
                    (unitNbs M.X (B.rPt (h0 + 1)) \ {B.qPt (h0 + 1), B.tPt (h0 + 1), B.sPt h0}) \ E := by
                  intro y hy; rw [Finset.mem_sdiff] at hy ⊢
                  refine ⟨Finset.mem_sdiff.mpr ⟨hy.1, ?_⟩, fun hyE => Finset.disjoint_left.mp hdisj_E (Finset.mem_sdiff.mpr hy) hyE⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  obtain ⟨_, ⟨wr, hwr1, hwr2, hwr3, hwr4, hwr5⟩⟩ := Ps'.hgeo.hess.brk_nbs h0 hh_s' h23'
                  have hwr_eq : wr = w := postMerge_verts_inj Ps' wr w (B.rPt (h0 + 1)) hwr1 hw_v hwr2 hw_emb'
                  subst hwr_eq
                  refine ⟨?_, ?_, ?_⟩
                  · rintro rfl; exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.q (h0 + 1), (mem_neighbors_iff _ _ _).mpr hwr3, by simp [canonicalEmb, show h0 + 1 ≤ 7 by omega]⟩)
                  · rintro rfl
                    have htd1 : isTDef s'.h (h0 + 1) = true := by rw [hh_s']; simp [isTDef]; omega
                    exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.t (h0 + 1), (mem_neighbors_iff _ _ _).mpr (hwr4 (Finset.mem_filter.mp hy.1).2),
                      by simp [canonicalEmb, ← geoInv_h_eq Ps'.hgeo, htd1]⟩)
                  · rintro rfl
                    obtain ⟨ws, hws1, hws2⟩ := hwr5 (by rw [dist_comm]; exact (Finset.mem_filter.mp hy.1).2)
                    exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨ws, (mem_neighbors_iff _ _ _).mpr hws1, hws2⟩)
                have hc := Finset.card_le_card hrem_sub
                rw [Finset.card_sdiff_of_subset hE_sub, hE_card] at hc
                have hle2 := lemma_3_2_rhp1_ext_le_two B h23' hbrk
                omega
          · rw [ite_eq_right hL]; exact ⟨Ps, hfr_eq, hh0, hsr, rfl, rfl⟩
        obtain ⟨Ps1, hfr1, hh1, hsr1, heL1, heR1⟩ := hs1
        -- Step 2 (`R == h0`): mirror cleanup of `(w, q (h0 + 1))` and `ext w`
        let s2 :=
          if R == h0 then
            match s1.getAtCoord (Ri - Li, 2) with
            | none => s1
            | some w =>
              let s' := s1.removeEdge w (VId.q (h0 + 1))
              let extraK := ((s'.neighbors w).filter (fun u =>
                u != VId.q h0 && u != VId.t (h0 - 1) && u != VId.r (h0 + 1))).length
              let nOcc := (eisDirs.filter (fun (dr, ds) => (s'.getAtCoord (Ri - Li + dr, 2 + ds)).isSome)).length
              let srC := if s'.hasEdge w (VId.r (h0 + 1)) then 1 else 0
              s'.setExt w (min (6 - nOcc - srC) (2 - extraK))
          else s1
        have hs2 : PostMergeInv B b d2 s2 ∧ s2.flatRun = some (L, R) ∧ s2.h = some h0 ∧
            s2.srAdj = some sr ∧ s2.eL = s.eL ∧ s2.eR = s.eR := by
          dsimp only [s2]
          by_cases hR : (R == h0) = true
          · rw [ite_eq_left hR]
            have hReq : R = h0 := beq_iff_eq.mp hR
            rw [hRiLi]
            cases hga : s1.getAtCoord ((R : Int) - (L : Int), 2) with
            | none => exact ⟨Ps1, hfr1, hh1, hsr1, heL1, heR1⟩
            | some w =>
              dsimp only
              have hw_c := (getCoord_iff_getAtCoord Ps1.hgeo.hstruct.v2c_nodup_fst Ps1.hgeo.hstruct.v2c_nodup_snd w ((R : Int) - (L : Int), 2)).mpr hga
              have hw_m := (getCoord_eq_some_iff Ps1.hgeo.hstruct.v2c_nodup_fst w ((R : Int) - (L : Int), 2)).mp hw_c
              have hw_v := Ps1.hgeo.hstruct.v2c_sub w ((R : Int) - (L : Int), 2) hw_m
              obtain ⟨L', R', hfr', _, _, hw_lat⟩ := geoInv_coord_emb Ps1.hgeo hw_c
              rw [hfr1] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
              have hw_mem_X : latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int), 2) ∈ M.X := by
                obtain ⟨x, hxX, hxe⟩ := Ps1.hgeo.verts_mem w hw_v; rw [hw_lat] at hxe; exact Option.some.inj hxe ▸ hxX
              have hsh := isFlatRun_latPt_shift B (Ps1.hgeo.hfr L R hfr1) (k := R) (by omega) (le_refl R) 0 2
              have hsh' : latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int), 2) =
                  latPt (B.pPt (R : Int)) (B.eVec R) (0, 2) := by simpa using hsh
              have hw_s : latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int), 2) = B.sPt h0 := by
                rw [hsh', hReq]; exact latPt_0_2_eq_sPt B (by omega) (by omega) (hReq ▸ hsh' ▸ hw_mem_X)
              have hw_emb_s : canonicalEmb B s1.flatRun d2 w = some (B.sPt h0) := by rw [hw_lat, hw_s]
              have hw_kind : w = .lat ((R : Int) - (L : Int)) 2 ∨ w = .s h0 := by
                by_cases hl : isLat w = true
                · cases w with
                  | lat r' s' => have := Ps1.hgeo.hstruct.v2c_lat_self r' s' ((R : Int) - (L : Int), 2) hw_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩; exact Or.inl rfl
                  | _ => simp [isLat] at hl
                · have hbf : isLat w = false := by cases h : isLat w; rfl; exact (hl h).elim
                  obtain ⟨L', R', hfr'', _, _, hok⟩ := Ps1.hgeo.hstruct.v2c_base w ((R : Int) - (L : Int), 2) hw_m hbf
                  rw [hfr1] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                  cases w with
                  | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                  | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
                  | t k => rcases hok with ⟨_, _, hkR, hc'⟩; have := congrArg Prod.fst hc'; omega
                  | s k => rcases hok with ⟨_, _, hRk, _, _⟩; right; rw [← hRk, hReq]
                  | r _ => rcases hok with ⟨_, _, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
                  | _ => exact hok.elim
              have hqhp1_none : s1.getCoord (.q (h0 + 1)) = none := by
                cases hgc : s1.getCoord (.q (h0 + 1)) with
                | none => rfl
                | some c =>
                  exfalso; have hm := (getCoord_eq_some_iff Ps1.hgeo.hstruct.v2c_nodup_fst (.q (h0 + 1)) c).mp hgc
                  obtain ⟨L', R', hfr'', _, _, hok⟩ := Ps1.hgeo.hstruct.v2c_base (.q (h0 + 1)) c hm rfl
                  rw [hfr1] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩; omega
              have hpin_sep : 1 < dist (B.sPt h0) (B.qPt (h0 + 1)) := by
                rw [← hw_s, hReq]; exact pinR_sep_q B (by omega) (by omega) hbrk (hReq ▸ Ps1.hgeo.hfr L R hfr1)
              set s' := s1.removeEdge w (.q (h0 + 1))
              have hfr_s' : s'.flatRun = some (L, R) := hfr1
              have hh_s' : s'.h = some h0 := hh1
              have hw_c' : s'.getCoord w = some ((R : Int) - (L : Int), 2) := hw_c
              have hw_emb' : canonicalEmb B s'.flatRun d2 w = some (B.sPt h0) := hw_emb_s
              have Ps' : PostMergeInv B b d2 s' := postMerge_removeEdge_nonunit_q Ps1 (by omega : h0 + 1 ≤ 7)
                (fun x hx => by rw [hw_emb_s] at hx; rw [← Option.some.inj hx]; exact ne_of_gt hpin_sep)
                hqhp1_none
                (fun j h => by rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h))
                (fun j h => by rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h))
                (fun i h => by rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h))
                (fun i h => by rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h))
                (by rw [hw_emb_s]; intro h; have := Option.some.inj h
                    have ho := outNbs_inter_succ_eq_tPt B (by omega : 1 ≤ h0) (by omega)
                      (B.sPt_mem_outNbs (by omega) (by omega)) (this ▸ B.rPt_mem_outNbs (by omega) (by omega))
                    exact ho.2 hbrk)
                (by rw [hw_emb_s]; intro h; have := Option.some.inj h
                    have ho := outNbs_inter_succ_eq_tPt B (by omega : 1 ≤ h0) (by omega)
                      (B.sPt_mem_outNbs (by omega) (by omega)) (this ▸ B.sPt_mem_outNbs (by omega) (by omega))
                    exact ho.2 hbrk)
                (fun h0' hh0' _ => by
                  rw [hh1] at hh0'; cases Option.some.inj hh0'
                  refine ⟨fun _ => by omega, fun heq => by
                    rw [hw_emb_s] at heq; exfalso
                    have ho := outNbs_inter_succ_eq_tPt B (by omega : 1 ≤ h0) (by omega)
                      (B.sPt_mem_outNbs (by omega) (by omega)) ((Option.some.inj heq) ▸ B.rPt_mem_outNbs (by omega) (by omega))
                    exact ho.2 hbrk⟩)
              set extraL := (s'.neighbors w).filter (fun u => u != .q h0 && u != .t (h0 - 1) && u != .r (h0 + 1))
              set occL := eisDirs.filter (fun (dr, ds) => (s'.getAtCoord ((R : Int) - (L : Int) + dr, 2 + ds)).isSome)
              set srC := if s'.hasEdge w (.r (h0 + 1)) then 1 else 0
              refine ⟨postMerge_setExt Ps' w (min (6 - occL.length - srC) (2 - extraL.length)) ?_, hfr1, hh1, hsr1, heL1, heR1⟩
              intro _ x hwx
              rw [hw_emb'] at hwx; have hx_eq : x = B.sPt h0 := (Option.some.inj hwx).symm; subst hx_eq
              apply le_min
              · -- Half 1: `≤ 6 - occL.length - srC`
                have heL := eVec_unit B.A (by omega : L ≤ 7)
                set O := occL.toFinset
                set Opts := O.image (fun d => latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int) + d.1, 2 + d.2))
                have hOpts_card : Opts.card = occL.length := by
                  rw [← List.toFinset_card_of_nodup (eisDirs_nodup.filter _)]
                  refine Finset.card_image_of_injective O fun d₁ d₂ h => ?_
                  have heq := latPt_inj heL h
                  exact Prod.ext (by have := congrArg Prod.fst heq; omega) (by have := congrArg Prod.snd heq; omega)
                have hOpts_sub_nb : Opts ⊆ unitNbs M.X (B.sPt h0) ∩ embedVOf (canonicalEmb B s'.flatRun d2) (s'.neighbors w) := by
                  intro y hy; obtain ⟨⟨dr, ds⟩, hdO, rfl⟩ := Finset.mem_image.mp hy
                  have hm := List.mem_filter.mp (List.mem_toFinset.mp hdO)
                  dsimp only at hm
                  cases hgu : s'.getAtCoord ((R : Int) - (L : Int) + dr, 2 + ds) with
                  | none => rw [hgu] at hm; simp at hm
                  | some u =>
                    have huc := (getCoord_iff_getAtCoord Ps'.hgeo.hstruct.v2c_nodup_fst Ps'.hgeo.hstruct.v2c_nodup_snd u _).mpr hgu
                    obtain ⟨L'', R'', hfr'', _, huv, hulat⟩ := geoInv_coord_emb Ps'.hgeo huc
                    rw [hfr_s'] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                    obtain ⟨p, hpX, hpe⟩ := Ps'.hgeo.verts_mem u huv; rw [hulat] at hpe
                    have hd1 : dist (B.sPt h0) (latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int) + dr, 2 + ds)) = 1 := by
                      rw [← hw_s]; exact (dist_latPt_eq_one_iff (B.pPt (L : Int)) heL ((R : Int) - (L : Int), 2) _).mpr (eisNorm2_add_eisDir ((R : Int) - (L : Int), 2) (dr, ds) hm.1)
                    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Option.some.inj hpe ▸ hpX, hd1⟩,
                      (mem_embedVOf _ _ _).mpr ⟨u, (mem_neighbors_iff _ _ _).mpr
                        (Ps'.hlattice_nb w ((R : Int) - (L : Int), 2) u _ hw_c' huc (eisNorm2_add_eisDir ((R : Int) - (L : Int), 2) (dr, ds) hm.1)), hulat⟩⟩
                by_cases hsr_e : s'.hasEdge w (.r (h0 + 1)) = true
                · have hsrC1 : srC = 1 := ite_eq_left hsr_e
                  rw [hsrC1]
                  have hd_sr : dist (B.sPt h0) (B.rPt (h0 + 1)) = 1 := by
                    rcases Ps'.hgeo.edge_spec w (.r (h0 + 1)) hsr_e with ⟨a, c, ha, hc, hd⟩ | hsp
                    · rw [hw_emb'] at ha; simp only [canonicalEmb, ite_eq_left (by omega : 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5)] at hc
                      rw [Option.some.inj ha, Option.some.inj hc]; exact hd
                    · exfalso
                      rcases hsp with (⟨h, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩) |
                                      (⟨h, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, _, _, _, h, _, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · cases h
                      · cases h
                      · cases h
                      · cases h
                      · cases h
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · simp [isLat] at h
                      · cases h
                      · cases h
                  have hr_not_O : B.rPt (h0 + 1) ∉ Opts := by
                    intro hmem; obtain ⟨⟨dr, ds⟩, hdO, hd_eq⟩ := Finset.mem_image.mp hmem
                    have hm := List.mem_filter.mp (List.mem_toFinset.mp hdO)
                    dsimp only at hm
                    cases hgu : s'.getAtCoord ((R : Int) - (L : Int) + dr, 2 + ds) with
                    | none => rw [hgu] at hm; simp at hm
                    | some u =>
                      have huc := (getCoord_iff_getAtCoord Ps'.hgeo.hstruct.v2c_nodup_fst Ps'.hgeo.hstruct.v2c_nodup_snd u _).mpr hgu
                      obtain ⟨L'', R'', hfr'', _, huv, hulat⟩ := geoInv_coord_emb Ps'.hgeo huc
                      rw [hfr_s'] at hfr''; rcases Prod.mk.inj (Option.some.inj hfr'') with ⟨rfl, rfl⟩
                      have hr_hv : s'.hasVert (.r (h0 + 1)) = true := (Ps'.hgeo.hstruct.base_present.2.2.2.1 h0 hh_s' h23').1 L R hfr_s' hReq
                      have hueq := postMerge_verts_inj Ps' u (.r (h0 + 1)) (B.rPt (h0 + 1)) huv hr_hv (by rw [hulat, hd_eq]) (by simp [canonicalEmb, show 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5 by omega])
                      subst hueq
                      have hmr := (getCoord_eq_some_iff Ps'.hgeo.hstruct.v2c_nodup_fst (.r (h0 + 1)) _).mp huc
                      obtain ⟨L''', R''', hfr''', _, _, hok⟩ := Ps'.hgeo.hstruct.v2c_base (.r (h0 + 1)) _ hmr rfl
                      rw [hfr_s'] at hfr'''; rcases Prod.mk.inj (Option.some.inj hfr''') with ⟨rfl, rfl⟩
                      omega
                  have hun_sub : insert (B.rPt (h0 + 1)) Opts ⊆ unitNbs M.X (B.sPt h0) :=
                    Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨B.rPt_mem (by omega) (by omega), hd_sr⟩,
                      hOpts_sub_nb.trans Finset.inter_subset_left⟩
                  have hun_nb : insert (B.rPt (h0 + 1)) Opts ⊆ embedVOf (canonicalEmb B s'.flatRun d2) (s'.neighbors w) :=
                    Finset.insert_subset_iff.mpr ⟨(mem_embedVOf _ _ _).mpr ⟨.r (h0 + 1), (mem_neighbors_iff _ _ _).mpr hsr_e,
                      by simp [canonicalEmb, show 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5 by omega]⟩, hOpts_sub_nb.trans Finset.inter_subset_right⟩
                  have hc := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl (unitNbs M.X (B.sPt h0))) hun_nb)
                  rw [Finset.card_sdiff_of_subset hun_sub, Finset.card_insert_of_notMem hr_not_O, hOpts_card] at hc
                  have hle6 := unitNbs_card_le_six M.hX (B.sPt h0)
                  omega
                · have hsrC0 : srC = 0 := ite_eq_right hsr_e
                  rw [hsrC0, Nat.sub_zero]
                  have hc := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl (unitNbs M.X (B.sPt h0))) (hOpts_sub_nb.trans Finset.inter_subset_right))
                  rw [Finset.card_sdiff_of_subset (hOpts_sub_nb.trans Finset.inter_subset_left), hOpts_card] at hc
                  have hle6 := unitNbs_card_le_six M.hX (B.sPt h0)
                  omega
              · -- Half 2: `≤ 2 - extraL.length` via `lemma_3_2_sh_ext_le_two`!
                set E := embedVOf (canonicalEmb B s'.flatRun d2) extraL
                have hex_v : ∀ u ∈ extraL, s'.hasVert u = true := by
                  intro u hu
                  have he := (mem_neighbors_iff s' w u).mp (List.mem_filter.mp hu).1
                  obtain ⟨e, he_m, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩ := (hasEdge_iff s' w u).mp he
                  · exact (Ps'.hgeo.hstruct.edges_sub e he_m).2
                  · exact (Ps'.hgeo.hstruct.edges_sub e he_m).1
                have hE_card : E.card = extraL.length :=
                  card_embedVOf_eq_of_postMerge Ps' ((neighbors_nodup s' w).filter _) hex_v
                have hE_sub : E ⊆ unitNbs M.X (B.sPt h0) \ {B.qPt h0, B.tPt (h0 - 1), B.rPt (h0 + 1)} := by
                  intro y hy; rw [mem_embedVOf] at hy
                  obtain ⟨u, hu_m, huy⟩ := hy
                  have hu_f := List.mem_filter.mp hu_m
                  have hu_e := (mem_neighbors_iff s' w u).mp hu_f.1
                  simp only [Bool.and_eq_true, vid_bne_iff] at hu_f
                  obtain ⟨⟨hu_nq, hu_nt⟩, hu_nr⟩ := hu_f.2
                  have hu_v := hex_v u hu_m
                  obtain ⟨y', hy'X, hy'e⟩ := Ps'.hgeo.verts_mem u hu_v
                  rw [huy] at hy'e; have hyX : y ∈ M.X := Option.some.inj hy'e ▸ hy'X
                  have hd1 : dist (B.sPt h0) y = 1 := by
                    rcases Ps'.hgeo.edge_spec w u hu_e with ⟨a, c, ha, hc, hd⟩ | hsp
                    · change canonicalEmb B s1.flatRun d2 w = some a at ha
                      rw [hw_emb_s] at ha; rw [huy] at hc; rw [Option.some.inj ha, Option.some.inj hc]; exact hd
                    · exfalso
                      rcases hsp with (⟨h, _⟩ | ⟨i, rfl, htd, hemb⟩ | ⟨L', R', cw', k, hfr', _, hwc', rfl, hcl⟩ | ⟨h, _⟩ | ⟨h, _⟩) |
                                      (⟨_, h⟩ | ⟨i, h, _, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rw [hw_emb'] at hemb
                        simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at htd
                        rcases hemb with h | h
                        · have heq := Option.some.inj h
                          have hi_ne0 : i ≠ h0 := fun hi => htd.2 (by rw [hh_s', hi])
                          by_cases hlt : i + 2 ≤ h0
                          · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B htd.1.1 hlt (by omega))
                              (B.rPt_mem_outNbs htd.1.1 (by omega)) (heq ▸ B.sPt_mem_outNbs (by omega) (by omega))
                          · by_cases hgt : h0 + 2 ≤ i
                            · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B (by omega) hgt (by omega))
                                (B.sPt_mem_outNbs (by omega) (by omega)) (heq.symm ▸ B.rPt_mem_outNbs htd.1.1 (by omega))
                            · by_cases h1 : i = h0 + 1
                              · have ho := outNbs_inter_succ_eq_tPt B (by omega) (by omega)
                                  (B.sPt_mem_outNbs (by omega) (by omega)) (h1 ▸ heq.symm ▸ B.rPt_mem_outNbs (by omega) (by omega))
                                exact ho.2 hbrk
                              · have h2 : i + 1 = h0 := by omega
                                have ho := outNbs_inter_succ_eq_tPt B htd.1.1 (by omega)
                                  (B.rPt_mem_outNbs htd.1.1 (by omega)) (h2 ▸ heq ▸ B.sPt_mem_outNbs (by omega) (by omega))
                                have := (B.nonbreak_eq_tPt htd.1.1 (by omega) ho.2).1
                                exact B.sPt_ne_rPt htd.1.1 (by omega) (this.trans ho.1.symm)
                        · have heq := Option.some.inj h
                          have hi_ne : i ≠ h0 - 1 := fun hi => hu_nt (congrArg VId.t hi)
                          have hi_ne0 : i ≠ h0 := fun hi => htd.2 (by rw [hh_s', hi])
                          by_cases hlt : i + 1 + 2 ≤ h0
                          · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B (by omega) hlt (by omega))
                              (B.sPt_mem_outNbs (by omega) (by omega)) (heq ▸ B.sPt_mem_outNbs (by omega) (by omega))
                          · by_cases hgt : h0 + 2 ≤ i + 1
                            · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B (by omega) hgt (by omega))
                                (B.sPt_mem_outNbs (by omega) (by omega)) (heq.symm ▸ B.sPt_mem_outNbs (by omega) (by omega))
                            · have hi1_eq : i + 1 + 1 = h0 := by omega
                              have ho := outNbs_inter_succ_eq_tPt B (by omega : 1 ≤ i + 1) (by omega)
                                (B.sPt_mem_outNbs (by omega) (by omega)) (hi1_eq ▸ heq ▸ B.sPt_mem_outNbs (by omega) (by omega))
                              have hnb := (B.nonbreak_eq_tPt (by omega) (by omega) ho.2).2
                              rw [hi1_eq] at hnb
                              exact B.sPt_ne_rPt (by omega) (by omega) (heq.trans (ho.1.trans hnb.symm))
                      · rw [hfr_s'] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                        rw [hw_c'] at hwc'; cases Option.some.inj hwc'
                        rcases hcl with ⟨_, _, hnorm⟩ | ⟨_, rfl, _⟩
                        · dsimp only [eisNorm2] at hnorm; nlinarith [sq_nonneg ((R : Int) - (L : Int) + 1)]
                        · have hrm := ((hasEdge_removeEdge s1 w (.q (h0 + 1)) w (.q (R + 1))).mp hu_e).2
                          exact hrm (Or.inl ⟨rfl, by congr 1; omega⟩)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h' <;> (rw [h'] at h; cases h)
                      · rcases hw_kind with h' | h'
                        · rw [h'] at h; cases (VId.lat.inj h).2
                        · rw [h'] at h; cases h
                  have hbp := Ps'.hgeo.hstruct.base_present
                  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyX, hd1⟩, ?_⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  refine ⟨?_, ?_, ?_⟩
                  · rintro rfl; exact hu_nq (postMerge_verts_inj Ps' u (.q h0) (B.qPt h0) hu_v (hbp.2.1 h0 (by omega)) huy (by simp [canonicalEmb, show h0 ≤ 7 by omega]))
                  · rintro rfl
                    have htd1 : isTDef s'.h (h0 - 1) = true := by rw [hh_s']; simp [isTDef]; omega
                    exact hu_nt (postMerge_verts_inj Ps' u (.t (h0 - 1)) (B.tPt (h0 - 1)) hu_v (hbp.2.2.1 (h0 - 1) htd1) huy
                      (by simp [canonicalEmb, ← geoInv_h_eq Ps'.hgeo, htd1]))
                  · rintro rfl
                    have hrh : s'.hasVert (.r (h0 + 1)) = true := (hbp.2.2.2.1 h0 hh_s' h23').1 L R hfr_s' hReq
                    exact hu_nr (postMerge_verts_inj Ps' u (.r (h0 + 1)) (B.rPt (h0 + 1)) hu_v hrh huy (by simp [canonicalEmb, show 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5 by omega]))
                have hdisj_E : Disjoint (unitNbs M.X (B.sPt h0) \ embedVOf (canonicalEmb B s'.flatRun d2) (s'.neighbors w)) E := by
                  refine Finset.disjoint_left.mpr fun y hy1 hy2 => (Finset.mem_sdiff.mp hy1).2 ?_
                  rw [mem_embedVOf] at hy2 ⊢
                  obtain ⟨u, hu_m, huy⟩ := hy2
                  exact ⟨u, (List.mem_filter.mp hu_m).1, huy⟩
                have hrem_sub : unitNbs M.X (B.sPt h0) \ embedVOf (canonicalEmb B s'.flatRun d2) (s'.neighbors w) ⊆
                    (unitNbs M.X (B.sPt h0) \ {B.qPt h0, B.tPt (h0 - 1), B.rPt (h0 + 1)}) \ E := by
                  intro y hy; rw [Finset.mem_sdiff] at hy ⊢
                  refine ⟨Finset.mem_sdiff.mpr ⟨hy.1, ?_⟩, fun hyE => Finset.disjoint_left.mp hdisj_E (Finset.mem_sdiff.mpr hy) hyE⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  obtain ⟨⟨ws, hws1, hws2, hws3, hws4, hws5⟩, _⟩ := Ps'.hgeo.hess.brk_nbs h0 hh_s' h23'
                  have hws_eq : ws = w := postMerge_verts_inj Ps' ws w (B.sPt h0) hws1 hw_v hws2 hw_emb'
                  subst hws_eq
                  refine ⟨?_, ?_, ?_⟩
                  · rintro rfl; exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.q h0, (mem_neighbors_iff _ _ _).mpr hws3, by simp [canonicalEmb, show h0 ≤ 7 by omega]⟩)
                  · rintro rfl
                    have htd1 : isTDef s'.h (h0 - 1) = true := by rw [hh_s']; simp [isTDef]; omega
                    exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.t (h0 - 1), (mem_neighbors_iff _ _ _).mpr (hws4 (Finset.mem_filter.mp hy.1).2),
                      by simp [canonicalEmb, ← geoInv_h_eq Ps'.hgeo, htd1]⟩)
                  · rintro rfl
                    obtain ⟨wr, hwr1, hwr2⟩ := hws5 (Finset.mem_filter.mp hy.1).2
                    exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨wr, (mem_neighbors_iff _ _ _).mpr hwr1, hwr2⟩)
                have hc := Finset.card_le_card hrem_sub
                rw [Finset.card_sdiff_of_subset hE_sub, hE_card] at hc
                have hle2 := lemma_3_2_sh_ext_le_two B h23' hbrk
                omega
          · rw [ite_eq_right hR]; exact ⟨Ps1, hfr1, hh1, hsr1, heL1, heR1⟩
        obtain ⟨Ps2, hfr2, hh2, hsr2, heL2, heR2⟩ := hs2
        -- Step 3 (Lemma D1): `h0 == 3 && sr && eL == some true && eR == some true && R == 3 && (3-L, 3) exists` → `minExt (.r 4) 1`!
        by_cases hD1 : (h0 == 3 && sr && s2.eL == some true && s2.eR == some true && R == 3 &&
            (s2.getAtCoord (3 - Li, 3)).isSome && s2.hasVert (.r 4)) = true
        · rw [ite_eq_left hD1]
          simp only [Bool.and_eq_true, beq_iff_eq] at hD1
          rcases hD1 with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, heLt⟩, heRt⟩, rfl⟩, h33_some⟩, hr4_hv⟩
          refine postMerge_minExt Ps2 (.r 4) 1 ?_
          intro _ x hrx
          simp only [canonicalEmb, show 1 ≤ 4 ∧ 4 ≤ 5 by omega] at hrx
          have hx_eq : x = B.rPt 4 := (Option.some.inj hrx).symm; subst hx_eq
          have hfr3 := Ps2.hgeo.hfr L 3 hfr2
          have hτ3 : B.tau1 3 = 0 := hfr3.2.2 3 (by omega) (le_refl 3)
          have hsr_d : dist (B.sPt 3) (B.rPt 4) = 1 :=
            (Ps2.hgeo.hb.hsr 3 true (Ps2.hgeo.hspec.1.symm.trans hh2) (Ps2.hgeo.hspec.2.2.1.symm.trans hsr2)).mp rfl
          have heL_d : dist (B.sPt 3) (B.tPt 2) = 1 :=
            (Ps2.hgeo.hb.heL 3 true (Ps2.hgeo.hspec.1.symm.trans hh2) (Ps2.hgeo.hspec.2.2.2.1.symm.trans heLt)).mp rfl
          have heR_d : dist (B.rPt 4) (B.tPt 4) = 1 :=
            (Ps2.hgeo.hb.heR 3 true (Ps2.hgeo.hspec.1.symm.trans hh2) (Ps2.hgeo.hspec.2.2.2.2.1.symm.trans heRt)).mp rfl
          have hD1_thm := lemma_3_4_D1_rigid_h3 B hbrk hτ3 hsr_d heL_d heR_d
          have hLi : (3 : Int) - Li = 3 - (L : Int) := by simp [Li]
          rw [hLi] at h33_some
          have hLstar_mem : B.sPt 3 + rotFromX (B.eVec 3) (polarVec (Real.pi / 3)) ∈ M.X := by
            rw [hD1_thm.1 L hfr3]
            cases hga : s2.getAtCoord (3 - (L : Int), 3) with
            | none => rw [hga] at h33_some; simp at h33_some
            | some u =>
              have huc := (getCoord_iff_getAtCoord Ps2.hgeo.hstruct.v2c_nodup_fst Ps2.hgeo.hstruct.v2c_nodup_snd u _).mpr hga
              obtain ⟨L', R', hfr', _, huv, hulat⟩ := geoInv_coord_emb Ps2.hgeo huc
              rw [hfr2] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
              obtain ⟨p, hpX, hpe⟩ := Ps2.hgeo.verts_mem u huv; rw [hulat] at hpe; exact Option.some.inj hpe ▸ hpX
          have hsub : unitNbs M.X (B.rPt 4) \ embedVOf (canonicalEmb B s2.flatRun d2) (s2.neighbors (.r 4)) ⊆
              unitNbs M.X (B.rPt 4) \ {B.qPt 4, B.tPt 4, B.sPt 3} := by
            intro y hy; rw [Finset.mem_sdiff] at hy ⊢
            refine ⟨hy.1, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            obtain ⟨_, ⟨wr, hwr1, hwr2, hwr3, hwr4, hwr5⟩⟩ := Ps2.hgeo.hess.brk_nbs 3 hh2 (Or.inr rfl)
            have hwr_eq : wr = .r 4 := postMerge_verts_inj Ps2 wr (.r 4) (B.rPt 4) hwr1 hr4_hv hwr2 (by simp [canonicalEmb])
            subst hwr_eq
            refine ⟨?_, ?_, ?_⟩
            · rintro rfl; exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.q 4, (mem_neighbors_iff _ _ _).mpr hwr3, by simp [canonicalEmb]⟩)
            · rintro rfl
              have htd4 : isTDef s2.h 4 = true := by rw [hh2]; decide
              exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨.t 4, (mem_neighbors_iff _ _ _).mpr (hwr4 heR_d),
                by simp [canonicalEmb, ← geoInv_h_eq Ps2.hgeo, htd4]⟩)
            · rintro rfl
              obtain ⟨ws, hws1, hws2⟩ := hwr5 hsr_d
              exact hy.2 ((mem_embedVOf _ _ _).mpr ⟨ws, (mem_neighbors_iff _ _ _).mpr hws1, hws2⟩)
          exact (Finset.card_le_card hsub).trans (hD1_thm.2.2 hLstar_mem)
        · rw [ite_eq_right hD1]; exact Ps2
      · rw [ite_eq_right h23]; exact Ps

end Erdos1066.Lower5_19.Preservation

