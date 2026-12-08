import Conjectures.Erdos.P1066.Lower519Invariant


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

/-! ## Section 1: Atomic `GeoInv` & `PostMergeInv` Mutators -/

lemma activeD2Ok_of_eq {M : MinimalCounterexample} {B : StripBreakData M} {d2 : ActiveD2Pts}
    {s₁ s₂ : StripState} (h : ActiveD2Ok B d2 s₁)
    (hr : s₂.rigidSub = s₁.rigidSub) (h1 : s₂.hasY1 = s₁.hasY1) (h2 : s₂.hasWstar = s₁.hasWstar)
    (h3 : s₂.hasX1 = s₁.hasX1) (h4 : s₂.hasY1nt = s₁.hasY1nt) : ActiveD2Ok B d2 s₂ :=
  { hy1_ok := fun hx => h.hy1_ok (h1 ▸ hx)
    hwstar := fun hx => h.hwstar (h2 ▸ hx)
    hx1_ok := fun hx => by rw [hr]; exact h.hx1_ok (h3 ▸ hx)
    hy1nt_ok := fun hx => h.hy1nt_ok (h4 ▸ hx) }

lemma essentialEdges_of_eq {M : MinimalCounterexample} {B : StripBreakData M} {d2 : ActiveD2Pts}
    {s₁ s₂ : StripState} (h : EssentialEdges B d2 s₁)
    (hh : s₂.h = s₁.h) (hz : s₂.z = s₁.z) (hfr : s₂.flatRun = s₁.flatRun)
    (hr : s₂.rigidSub = s₁.rigidSub) (h1 : s₂.hasY1 = s₁.hasY1) (h2 : s₂.hasWstar = s₁.hasWstar)
    (h3 : s₂.hasX1 = s₁.hasX1) (h4 : s₂.hasY1nt = s₁.hasY1nt)
    (hv : s₂.verts = s₁.verts) (he : s₂.edges = s₁.edges) : EssentialEdges B d2 s₂ := by
  have hhv : ∀ v, s₂.hasVert v = s₁.hasVert v := fun v => by simp [StripState.hasVert, hv]
  have hhe : ∀ a c, s₂.hasEdge a c = s₁.hasEdge a c := fun a c => by simp [StripState.hasEdge, he]
  exact {
    q_nbs := fun i h1' h5' => by simpa [hz, hfr, hhe] using h.q_nbs i h1' h5'
    q6_nbs := by simpa [hz, hhe] using h.q6_nbs
    t_nbs := fun i htd => by simpa [hfr, hhe] using h.t_nbs i (hh ▸ htd)
    brk_nbs := fun h0 hh0 h23 => by simpa [hfr, hhv, hhe] using h.brk_nbs h0 (hh ▸ hh0) h23
    d2_edges := by simpa [hr, h1, h2, h3, h4, hhe] using h.d2_edges
  }

lemma addEdge_fields (st : StripState) (u v : VId) :
    let s := st.addEdge u v
    s.h = st.h ∧ s.z = st.z ∧ s.flatRun = st.flatRun ∧ s.srAdj = st.srAdj ∧
    s.eL = st.eL ∧ s.eR = st.eR ∧ s.rigidSub = st.rigidSub ∧
    s.hasY1 = st.hasY1 ∧ s.hasWstar = st.hasWstar ∧ s.hasX1 = st.hasX1 ∧ s.hasY1nt = st.hasY1nt ∧
    s.verts = st.verts ∧ s.sel = st.sel ∧ s.ext = st.ext ∧ s.v2c = st.v2c := by
  dsimp only [StripState.addEdge]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Adding a valid edge `(u, v)` preserves `GeoInv` (and monotonically preserves `NoFlankAlias` and `hlattice_nb`). -/
lemma geoInv_addEdge {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    {u v : VId} (hu : st.hasVert u = true) (hv : st.hasVert v = true)
    (hedge_ok : u ≠ v →
      (∃ x y, canonicalEmb B st.flatRun d2 u = some x ∧
        canonicalEmb B st.flatRun d2 v = some y ∧ dist x y = 1) ∨
      SpeculativeEdge B st d2 u v)
    (hnot_x1w : st.hasX1 = true → ¬(st.rigidSub == .Y2b || st.rigidSub == .Ztb) = true →
      ¬((u = .d2 1 ∧ v = .d2 0) ∨ (u = .d2 0 ∧ v = .d2 1)))
    (hrs_t : u ≠ v → ∀ a i, ((a = u ∧ VId.t i = v) ∨ (a = v ∧ VId.t i = u)) →
      isRS a = true → st.getCoord a = none → a = .r i ∨ a = .s (i + 1) ∨ (a = .d2 1 ∧ i = 1)) :
    GeoInv B b d2 (st.addEdge u v) := by
  have hf := addEdge_fields st u v
  have hmono : ∀ a c, st.hasEdge a c = true → (st.addEdge u v).hasEdge a c = true :=
    fun a c h => (hasEdge_addEdge st u v a c).mpr (Or.inr h)
  have hsame_v : ∀ w, (st.addEdge u v).hasVert w = st.hasVert w := fun w => by simp [StripState.hasVert, hf.2.2.2.2.2.2.2.2.2.2.2.1]
  have hsame_s : ∀ w, (st.addEdge u v).isSel w = st.isSel w := fun w => by simp [StripState.isSel, hf.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hsame_e : ∀ w, (st.addEdge u v).getExt w = st.getExt w := fun w => by simp [StripState.getExt, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hsame_c : ∀ w, (st.addEdge u v).getCoord w = st.getCoord w := fun w => by simp [StripState.getCoord, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hsame_ac : ∀ c, (st.addEdge u v).getAtCoord c = st.getAtCoord c := fun c => by simp [StripState.getAtCoord, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hspec_eq : ∀ a c, SpeculativeEdge B (st.addEdge u v) d2 a c ↔ SpeculativeEdge B st d2 a c := by
    intro a c
    simp only [SpeculativeEdge, hf.1, hf.2.2.1, hsame_c]
  refine {
    hb := G.hb
    hstruct := {
      verts_nodup := hf.2.2.2.2.2.2.2.2.2.2.2.1 ▸ G.hstruct.verts_nodup
      sel_nodup := hf.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ G.hstruct.sel_nodup
      sel_sub := fun w h => by rw [hsame_v]; exact G.hstruct.sel_sub w (hsame_s w ▸ h)
      edges_sub := by
        intro e he; dsimp only [StripState.addEdge] at he
        split_ifs at he
        · rw [hsame_v, hsame_v]; exact G.hstruct.edges_sub e he
        · rcases List.mem_cons.mp he with rfl | he'
          · rw [hsame_v, hsame_v]; exact ⟨hu, hv⟩
          · rw [hsame_v, hsame_v]; exact G.hstruct.edges_sub e he'
      edges_irrefl := by
        intro e he; dsimp only [StripState.addEdge] at he
        split_ifs at he with hc
        · exact G.hstruct.edges_irrefl e he
        · rcases List.mem_cons.mp he with rfl | he'
          · simp only [Bool.or_eq_true, vid_beq_iff, not_or] at hc; exact hc.1
          · exact G.hstruct.edges_irrefl e he'
      ext_nodup := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ G.hstruct.ext_nodup
      ext_keys := fun w => by simp only [hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsame_v]; exact G.hstruct.ext_keys w
      v2c_nodup_fst := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ G.hstruct.v2c_nodup_fst
      v2c_nodup_snd := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ G.hstruct.v2c_nodup_snd
      v2c_sub := fun w c h => by rw [hsame_v]; exact G.hstruct.v2c_sub w c (hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ h)
      lat_in_v2c := fun r s h => by rw [hsame_c]; exact G.hstruct.lat_in_v2c r s (hsame_v _ ▸ h)
      lat_has_occ := fun r s h => by simp only [hsame_ac]; exact G.hstruct.lat_has_occ r s (hsame_v _ ▸ h)
      valid_vid := fun w h => by
        have hv0 := G.hstruct.valid_vid w (hsame_v w ▸ h)
        cases w <;> simp only [ValidVId, allowedS2Bool, hf.1, hf.2.2.1, hf.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1] at hv0 ⊢ <;> exact hv0
      sel_valid := fun w h => by
        have hsv := G.hstruct.sel_valid w (hsame_s w ▸ h)
        simpa [hf.1] using hsv
      v2c_base := fun w c h hl => by
        have hvb := G.hstruct.v2c_base w c (hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ h) hl
        simpa [BaseCoordOk, hf.1, hf.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1] using hvb
      v2c_lat_self := fun r s c h => G.hstruct.v2c_lat_self r s c (hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ h)
      d2_flags_ok := by
        simpa [hf.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1, hsame_ac] using G.hstruct.d2_flags_ok
      base_present := by
        simpa [hsame_v, hsame_c, hf.1, hf.2.2.1, hf.2.2.2.2.2.2.1] using G.hstruct.base_present
      flat_v2c_present := by
        simpa [hsame_c, hf.1, hf.2.2.1] using G.hstruct.flat_v2c_present
      rs_t_edge_ok := by
        intro a i hae hars hac
        rw [hsame_c] at hac
        rcases (hasEdge_addEdge st u v a (.t i)).mp hae with ⟨hne, ⟨rfl, ht⟩ | ⟨ht, rfl⟩⟩ | hold
        · exact hrs_t hne a i (Or.inl ⟨rfl, ht⟩) hars hac
        · exact hrs_t hne a i (Or.inr ⟨ht, rfl⟩) hars hac
        · exact G.hstruct.rs_t_edge_ok a i hold hars hac
    }
    hspec := by
      simpa [hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1] using G.hspec
    hfr := by simpa [hf.2.2.1] using G.hfr
    hd2 := activeD2Ok_of_eq G.hd2 hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.1
      hf.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.1
    verts_mem := fun w h => by rw [hf.2.2.1]; exact G.verts_mem w (hsame_v w ▸ h)
    edge_spec := by
      intro a c hac
      rw [hf.2.2.1, hspec_eq]
      rcases (hasEdge_addEdge st u v a c).mp hac with ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | hold
      · exact hedge_ok hne
      · rcases hedge_ok hne with ⟨x, y, hx, hy, hd⟩ | hsp
        · exact Or.inl ⟨y, x, hy, hx, by rw [dist_comm]; exact hd⟩
        · exact Or.inr (Or.symm hsp)
      · exact G.edge_spec a c hold
    ext_bound := by
      intro w x hws hwx
      rw [hf.2.2.1] at hwx ⊢; rw [hsame_e]
      have hsub : embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors w) ⊆
          embedVOf (canonicalEmb B st.flatRun d2) ((st.addEdge u v).neighbors w) := by
        intro p hp; rw [mem_embedVOf] at hp ⊢
        obtain ⟨z, hz, hzp⟩ := hp
        exact ⟨z, (mem_neighbors_iff _ _ _).mpr (hmono w z ((mem_neighbors_iff _ _ _).mp hz)), hzp⟩
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hsub)).trans
        (G.ext_bound w x (hsame_s w ▸ hws) hwx)
    hess := {
      q_nbs := fun i h1 h5 => by
        obtain ⟨h1', h2', h3', h4', ⟨ws, hws1, hws2⟩, ⟨wr, hwr1, hwr2⟩⟩ := G.hess.q_nbs i h1 h5
        rw [hf.2.1, hf.2.2.1]
        exact ⟨hmono _ _ h1', hmono _ _ h2', fun hz => hmono _ _ (h3' hz), fun hz => hmono _ _ (h4' hz),
          ⟨ws, hmono _ _ hws1, hws2⟩, ⟨wr, hmono _ _ hwr1, hwr2⟩⟩
      q6_nbs := by
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.q6_nbs
        rw [hf.2.1]
        exact ⟨hmono _ _ h1', hmono _ _ h2', fun hz => hmono _ _ (h3' hz), fun hz => hmono _ _ (h4' hz)⟩
      t_nbs := fun i htd => by
        rw [hf.1] at htd; rw [hf.2.2.1]
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.t_nbs i htd
        exact ⟨hmono _ _ h1', hmono _ _ h2',
          fun hd => let ⟨wr, h1, h2⟩ := h3' hd; ⟨wr, hmono _ _ h1, h2⟩,
          fun hd => let ⟨ws, h1, h2⟩ := h4' hd; ⟨ws, hmono _ _ h1, h2⟩⟩
      brk_nbs := fun h0 hh0 h23 => by
        rw [hf.1] at hh0; rw [hf.2.2.1]
        obtain ⟨⟨ws, hws1, hws2, hws3, hws4, hws5⟩, ⟨wr, hwr1, hwr2, hwr3, hwr4, hwr5⟩⟩ := G.hess.brk_nbs h0 hh0 h23
        refine ⟨⟨ws, hsame_v ws ▸ hws1, hws2, hmono _ _ hws3, fun hd => hmono _ _ (hws4 hd),
          fun hd => let ⟨w, hw1, hw2⟩ := hws5 hd; ⟨w, hmono _ _ hw1, hw2⟩⟩,
          ⟨wr, hsame_v wr ▸ hwr1, hwr2, hmono _ _ hwr3, fun hd => hmono _ _ (hwr4 hd),
          fun hd => let ⟨w, hw1, hw2⟩ := hwr5 hd; ⟨w, hmono _ _ hw1, hw2⟩⟩⟩
      d2_edges := by
        rw [hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1]
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.d2_edges
        refine ⟨fun h => ⟨hmono _ _ (h1' h).1, hmono _ _ (h1' h).2⟩,
          fun h => ⟨hmono _ _ (h2' h).1, hmono _ _ (h2' h).2⟩, fun hx1 => ?_, fun h => hmono _ _ (h4' h)⟩
        refine ⟨hmono _ _ (h3' hx1).1, ?_⟩
        have h3b := (h3' hx1).2
        by_cases hpin : (st.rigidSub == .Y2b || st.rigidSub == .Ztb) = true
        · rw [ite_eq_left hpin] at h3b ⊢; exact hmono _ _ h3b
        · rw [ite_eq_right hpin] at h3b ⊢
          refine ⟨hmono _ _ h3b.1, ?_⟩
          cases he : (st.addEdge u v).hasEdge (.d2 1) (.d2 0)
          · rfl
          · exfalso
            rcases (hasEdge_addEdge st u v (.d2 1) (.d2 0)).mp he with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | hold
            · exact hnot_x1w hx1 hpin (Or.inl ⟨h1.symm, h2.symm⟩)
            · exact hnot_x1w hx1 hpin (Or.inr ⟨h2.symm, h1.symm⟩)
            · rw [h3b.2] at hold; cases hold
    }
  }

/-- Lowering `ext v` via `minExt` preserves `GeoInv`. -/
lemma geoInv_minExt {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    (v : VId) (cap : Nat)
    (hcap : st.isSel v = true → ∀ x, canonicalEmb B st.flatRun d2 v = some x →
      (unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors v)).card ≤ cap) :
    GeoInv B b d2 (st.minExt v cap) := by
  refine {
    hb := G.hb
    hstruct := {
      verts_nodup := G.hstruct.verts_nodup
      sel_nodup := G.hstruct.sel_nodup
      sel_sub := G.hstruct.sel_sub
      edges_sub := G.hstruct.edges_sub
      edges_irrefl := G.hstruct.edges_irrefl
      ext_nodup := by rw [map_fst_minExt]; exact G.hstruct.ext_nodup
      ext_keys := by
        intro u; constructor
        · rintro ⟨p, hp, rfl⟩
          have hmem : p.1 ∈ (st.minExt v cap).ext.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
          rw [map_fst_minExt] at hmem
          obtain ⟨q, hq, hqf⟩ := List.mem_map.mp hmem
          exact (G.hstruct.ext_keys p.1).mp ⟨q, hq, hqf⟩
        · intro hu
          obtain ⟨q, hq, hqf⟩ := (G.hstruct.ext_keys u).mpr hu
          have hmem : u ∈ st.ext.map Prod.fst := List.mem_map.mpr ⟨q, hq, hqf⟩
          rw [← map_fst_minExt st v cap] at hmem
          exact List.mem_map.mp hmem
      v2c_nodup_fst := G.hstruct.v2c_nodup_fst
      v2c_nodup_snd := G.hstruct.v2c_nodup_snd
      v2c_sub := G.hstruct.v2c_sub
      lat_in_v2c := G.hstruct.lat_in_v2c
      lat_has_occ := G.hstruct.lat_has_occ
      valid_vid := G.hstruct.valid_vid
      sel_valid := G.hstruct.sel_valid
      v2c_base := G.hstruct.v2c_base
      v2c_lat_self := G.hstruct.v2c_lat_self
      d2_flags_ok := G.hstruct.d2_flags_ok
      base_present := G.hstruct.base_present
      flat_v2c_present := G.hstruct.flat_v2c_present
      rs_t_edge_ok := G.hstruct.rs_t_edge_ok
    }
    hspec := G.hspec
    hfr := G.hfr
    hd2 := activeD2Ok_of_eq G.hd2 rfl rfl rfl rfl rfl
    verts_mem := G.verts_mem
    edge_spec := G.edge_spec
    ext_bound := by
      intro u x hus hux
      rw [getExt_minExt G.hstruct.ext_nodup G.hstruct.ext_keys v cap u (G.hstruct.sel_sub u hus)]
      split_ifs with huv
      · subst huv; exact le_min (G.ext_bound u x hus hux) (hcap hus x hux)
      · exact G.ext_bound u x hus hux
    hess := essentialEdges_of_eq G.hess rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  }

/-- Setting `ext v` via `setExt` preserves `GeoInv`. -/
lemma geoInv_setExt {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    (v : VId) (cap : Nat)
    (hcap : st.isSel v = true → ∀ x, canonicalEmb B st.flatRun d2 v = some x →
      (unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors v)).card ≤ cap) :
    GeoInv B b d2 (st.setExt v cap) := by
  refine {
    hb := G.hb
    hstruct := {
      verts_nodup := G.hstruct.verts_nodup
      sel_nodup := G.hstruct.sel_nodup
      sel_sub := G.hstruct.sel_sub
      edges_sub := G.hstruct.edges_sub
      edges_irrefl := G.hstruct.edges_irrefl
      ext_nodup := by rw [map_fst_setExt]; exact G.hstruct.ext_nodup
      ext_keys := by
        intro u; constructor
        · rintro ⟨p, hp, rfl⟩
          have hmem : p.1 ∈ (st.setExt v cap).ext.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
          rw [map_fst_setExt] at hmem
          obtain ⟨q, hq, hqf⟩ := List.mem_map.mp hmem
          exact (G.hstruct.ext_keys p.1).mp ⟨q, hq, hqf⟩
        · intro hu
          obtain ⟨q, hq, hqf⟩ := (G.hstruct.ext_keys u).mpr hu
          have hmem : u ∈ st.ext.map Prod.fst := List.mem_map.mpr ⟨q, hq, hqf⟩
          rw [← map_fst_setExt st v cap] at hmem
          exact List.mem_map.mp hmem
      v2c_nodup_fst := G.hstruct.v2c_nodup_fst
      v2c_nodup_snd := G.hstruct.v2c_nodup_snd
      v2c_sub := G.hstruct.v2c_sub
      lat_in_v2c := G.hstruct.lat_in_v2c
      lat_has_occ := G.hstruct.lat_has_occ
      valid_vid := G.hstruct.valid_vid
      sel_valid := G.hstruct.sel_valid
      v2c_base := G.hstruct.v2c_base
      v2c_lat_self := G.hstruct.v2c_lat_self
      d2_flags_ok := G.hstruct.d2_flags_ok
      base_present := G.hstruct.base_present
      flat_v2c_present := G.hstruct.flat_v2c_present
      rs_t_edge_ok := G.hstruct.rs_t_edge_ok
    }
    hspec := G.hspec
    hfr := G.hfr
    hd2 := activeD2Ok_of_eq G.hd2 rfl rfl rfl rfl rfl
    verts_mem := G.verts_mem
    edge_spec := G.edge_spec
    ext_bound := by
      intro u x hus hux
      rw [getExt_setExt G.hstruct.ext_nodup G.hstruct.ext_keys v cap u (G.hstruct.sel_sub u hus)]
      split_ifs with huv
      · subst huv; exact hcap hus x hux
      · exact G.ext_bound u x hus hux
    hess := essentialEdges_of_eq G.hess rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  }

lemma postMerge_minExt {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (P : PostMergeInv B b d2 st)
    (v : VId) (cap : Nat)
    (hcap : st.isSel v = true → ∀ x, canonicalEmb B st.flatRun d2 v = some x →
      (unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors v)).card ≤ cap) :
    PostMergeInv B b d2 (st.minExt v cap) :=
  ⟨geoInv_minExt P.hgeo v cap hcap, P.hno_alias, P.hlattice_nb⟩

lemma postMerge_setExt {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (P : PostMergeInv B b d2 st)
    (v : VId) (cap : Nat)
    (hcap : st.isSel v = true → ∀ x, canonicalEmb B st.flatRun d2 v = some x →
      (unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors v)).card ≤ cap) :
    PostMergeInv B b d2 (st.setExt v cap) :=
  ⟨geoInv_setExt P.hgeo v cap hcap, P.hno_alias, P.hlattice_nb⟩

/-- Merging an uncoordinated symbolic flank `oldV ∈ {.r _, .s _}` into its coincident forced lattice
vertex `newV = .lat r 2` preserves `GeoInv` and `hlattice_nb`, removes `oldV` from `verts`,
and keeps all other vertices' membership unchanged. -/
lemma geoInv_mergeVert {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    (hlattice : ∀ u c₁ w c₂, st.getCoord u = some c₁ → st.getCoord w = some c₂ →
      eisNorm2 c₁ c₂ = 1 → st.hasEdge u w = true)
    {oldV newV : VId} (hne : oldV ≠ newV) (hold : st.hasVert oldV = true) (hnew : st.hasVert newV = true)
    (hno_v2c : st.getCoord oldV = none)
    (hnew_lat : isLat newV = true)
    (hrs_old : isRS oldV = true ∧ !isD2 oldV = true)
    (hkeep_brk : ∀ h0, st.h = some h0 → (h0 = 2 ∨ h0 = 3) →
      (∀ L R, st.flatRun = some (L, R) → R = h0 → oldV ≠ .r (h0 + 1)) ∧
      (∀ L R, st.flatRun = some (L, R) → L = h0 + 1 → oldV ≠ .s h0))
    (hkeep_d2 : st.rigidSub ≠ .none → oldV ≠ .s 2 ∧ oldV ≠ .r 3)
    (hemb_eq : canonicalEmb B st.flatRun d2 oldV = canonicalEmb B st.flatRun d2 newV) :
    GeoInv B b d2 (st.mergeVert oldV newV) ∧
    (∀ u c₁ w c₂, (st.mergeVert oldV newV).getCoord u = some c₁ →
      (st.mergeVert oldV newV).getCoord w = some c₂ → eisNorm2 c₁ c₂ = 1 →
      (st.mergeVert oldV newV).hasEdge u w = true) ∧
    (st.mergeVert oldV newV).hasVert oldV = false ∧
    (∀ v, v ≠ oldV → (st.mergeVert oldV newV).hasVert v = st.hasVert v) := by
  have hf := mergeVert_fields st oldV newV hne hold
  set s := st.mergeVert oldV newV
  have hhv : ∀ v, s.hasVert v = true ↔ st.hasVert v = true ∧ v ≠ oldV := by
    intro v; simp only [hasVert_iff, hf.2.2.2.2.2.2.2.2.2.2.2.1, List.mem_filter, vid_bne_iff]
  have hsel : ∀ v, s.isSel v = true ↔ st.isSel v = true ∧ v ≠ oldV := by
    intro v; simp only [isSel_iff, hf.2.2.2.2.2.2.2.2.2.2.2.2.1, List.mem_filter, vid_bne_iff]
  have hsame_c : ∀ v, s.getCoord v = st.getCoord v := fun v => by simp [StripState.getCoord, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hsame_ac : ∀ c, s.getAtCoord c = st.getAtCoord c := fun c => by simp [StripState.getAtCoord, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hold_false : s.hasVert oldV = false := by
    cases h : s.hasVert oldV; rfl; exfalso; exact ((hhv oldV).mp h).2 rfl
  have hother_v : ∀ v, v ≠ oldV → s.hasVert v = st.hasVert v := by
    intro v hvne; apply Bool.eq_iff_iff.mpr; rw [hhv]; exact ⟨fun h => h.1, fun h => ⟨h, hvne⟩⟩
  have hnew_isLat : ∃ r' s', newV = .lat r' s' := by
    cases newV <;> simp [isLat] at hnew_lat; exact ⟨_, _, rfl⟩
  have hnew_c : (st.getCoord newV).isSome = true := by
    rcases hnew_isLat with ⟨r', s', rfl⟩
    rw [G.hstruct.lat_in_v2c r' s' hnew]; rfl
  have hold_ne_p : ∀ k, oldV ≠ .p k := by intro k h; rw [h] at hrs_old; simp [isRS] at hrs_old
  have hold_ne_q : ∀ j, oldV ≠ .q j := by intro j h; rw [h] at hrs_old; simp [isRS] at hrs_old
  have hold_ne_t : ∀ i, oldV ≠ .t i := by intro i h; rw [h] at hrs_old; simp [isRS] at hrs_old
  have hold_ne_lat : ∀ r s', oldV ≠ .lat r s' := by intro r s' h; rw [h] at hrs_old; simp [isRS] at hrs_old
  have hold_ne_d2 : ∀ k, oldV ≠ .d2 k := by intro k h; rw [h] at hrs_old; simp [isD2] at hrs_old
  -- `st.hasEdge oldV newV = false` (identical Plane point and no speculative clause between `r/s` and `lat`!)
  have hno_self_e : st.hasEdge oldV newV = false := by
    cases h : st.hasEdge oldV newV
    · rfl
    · exfalso
      rcases G.edge_spec oldV newV h with ⟨x, y, hx, hy, hd⟩ | hsp
      · rw [hemb_eq, hy] at hx; have hxy := Option.some.inj hx; subst hxy; rw [dist_self] at hd; norm_num at hd
      · rcases hnew_isLat with ⟨r', s', hnew_eq⟩
        rcases hsp with (⟨h1, _⟩ | ⟨i, h2, _, _⟩ | ⟨_, _, _, _, _, _, _, h2, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) |
                        (⟨h1, _⟩ | ⟨i, h2, _, _⟩ | ⟨_, _, _, _, _, h1, _, h2, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hold_ne_p (-1) h1
        · rw [hnew_eq] at h2; cases h2
        · rw [hnew_eq] at h2; cases h2
        · exact hold_ne_d2 1 h1
        · exact hold_ne_d2 3 h1
        · rw [hnew_eq] at h1; cases h1
        · exact hold_ne_t i h2
        · exact hold_ne_q _ h2
        · rw [hnew_eq] at h1; cases h1
        · rw [hnew_eq] at h1; cases h1
  -- `ext` lookup preserved for every `v ≠ oldV`
  have hext_nd : (s.ext.map Prod.fst).Nodup := by
    rw [hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact G.hstruct.ext_nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist)
  have hsame_ext : ∀ v, st.hasVert v = true → v ≠ oldV → s.getExt v = st.getExt v := by
    intro v hv hvne
    have hm := mem_ext_of_hasVert G.hstruct.ext_nodup G.hstruct.ext_keys hv
    have hm' : (v, st.getExt v) ∈ s.ext := by
      rw [hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, List.mem_filter]
      exact ⟨hm, (vid_bne_iff v oldV).mpr hvne⟩
    exact getExt_of_mem hext_nd hm'
  -- Helper: any `st`-edge `(oldV, w)` transferred to `(newV, w)` preserves `edge_spec`!
  have htrans_spec : ∀ w, w ≠ newV → st.hasEdge oldV w = true →
      (∃ x y, canonicalEmb B st.flatRun d2 newV = some x ∧
        canonicalEmb B st.flatRun d2 w = some y ∧ dist x y = 1) ∨
      SpeculativeEdge B s d2 newV w := by
    intro w _ hw
    rcases G.edge_spec oldV w hw with ⟨x, y, hx, hy, hd⟩ | hsp
    · exact Or.inl ⟨x, y, hemb_eq ▸ hx, hy, hd⟩
    · right
      rcases hsp with (⟨h1, _⟩ | ⟨i, h2, htd, hemb⟩ | ⟨_, _, _, _, _, h1, _, _, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) |
                      (⟨_, h2⟩ | ⟨i, h2, _, _⟩ | ⟨_, _, _, _, _, _, _, h2, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
      · exact (hold_ne_p (-1) h1).elim
      · left; right; left; exact ⟨i, h2, hf.1 ▸ htd, by rw [hf.2.2.1, ← hemb_eq]; exact hemb⟩
      · cases oldV <;> simp [isLat] at h1; simp [isRS] at hrs_old
      · exact (hold_ne_d2 1 h1).elim
      · exact (hold_ne_d2 3 h1).elim
      · exact (hold_ne_q 0 h2).elim
      · exact (hold_ne_t i h2).elim
      · exact (hold_ne_q _ h2).elim
      · exact (hold_ne_t 1 h2).elim
      · exact (hold_ne_lat (-1) 3 h2).elim
  have hspec_eq : ∀ a c, SpeculativeEdge B s d2 a c ↔ SpeculativeEdge B st d2 a c := by
    intro a c; simp only [SpeculativeEdge, hf.1, hf.2.2.1, hsame_c]
  have hhe_iff : ∀ x y, s.hasEdge x y = true ↔
      x ≠ oldV ∧ y ≠ oldV ∧
        (st.hasEdge x y = true ∨
         (x ≠ newV ∧ y = newV ∧ st.hasEdge oldV x = true) ∨
         (x = newV ∧ y ≠ newV ∧ st.hasEdge oldV y = true)) :=
    fun x y => hasEdge_mergeVert st oldV newV x y hne hold G.hstruct.edges_irrefl
  have hhlattice' : ∀ u c₁ w c₂, s.getCoord u = some c₁ → s.getCoord w = some c₂ →
      eisNorm2 c₁ c₂ = 1 → s.hasEdge u w = true := by
    intro u c₁ w c₂ h1 h2 hnorm
    rw [hsame_c] at h1 h2
    have hu_ne : u ≠ oldV := fun heq => by rw [heq, hno_v2c] at h1; cases h1
    have hw_ne : w ≠ oldV := fun heq => by rw [heq, hno_v2c] at h2; cases h2
    exact (hhe_iff u w).mpr ⟨hu_ne, hw_ne, Or.inl (hlattice u c₁ w c₂ h1 h2 hnorm)⟩
  -- Transfer helper for any edge `(a, w)` where `a ≠ oldV`
  have hedge_lift : ∀ a w, a ≠ oldV → st.hasEdge a w = true →
      ∃ w', s.hasEdge a w' = true ∧ canonicalEmb B st.flatRun d2 w' = canonicalEmb B st.flatRun d2 w := by
    intro a w hane haw
    by_cases hw : w = oldV
    · subst hw
      have ha_ne_new : a ≠ newV := fun h => by
        rw [h, hasEdge_symm, hno_self_e] at haw; cases haw
      refine ⟨newV, (hhe_iff a newV).mpr ⟨hane, hne.symm, Or.inr (Or.inl ⟨ha_ne_new, rfl, by rw [hasEdge_symm]; exact haw⟩)⟩, hemb_eq.symm⟩
    · exact ⟨w, (hhe_iff a w).mpr ⟨hane, hw, Or.inl haw⟩, rfl⟩
  -- For `st.hasWstar = true` or `st.hasY1 = true`, `st.rigidSub ≠ .none`, so `oldV ≠ .s 2 ∧ oldV ≠ .r 3`!
  have hne_s2_r3_w : st.hasWstar = true → oldV ≠ .s 2 ∧ oldV ≠ .r 3 := fun hw =>
    hkeep_d2 (by have hm := G.hstruct.d2_flags_ok.2.1 hw; intro h; rw [h] at hm; simp at hm)
  have hne_r3_y1 : st.hasY1 = true → oldV ≠ .r 3 := fun hy =>
    (hkeep_d2 (by rw [G.hstruct.d2_flags_ok.1 hy]; simp)).2
  have hgeo' : GeoInv B b d2 s := {
    hb := G.hb
    hstruct := {
      verts_nodup := hf.2.2.2.2.2.2.2.2.2.2.2.1 ▸ G.hstruct.verts_nodup.filter _
      sel_nodup := hf.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ G.hstruct.sel_nodup.filter _
      sel_sub := fun v hv => by
        rcases (hsel v).mp hv with ⟨h1, h2⟩
        exact (hhv v).mpr ⟨G.hstruct.sel_sub v h1, h2⟩
      edges_sub := by
        intro e he
        have hae : s.hasEdge e.1 e.2 = true := (hasEdge_iff s e.1 e.2).mpr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
        rcases (hhe_iff e.1 e.2).mp hae with ⟨h1, h2, h3 | ⟨_, rfl, hox⟩ | ⟨rfl, _, hoy⟩⟩
        · obtain ⟨e', he', ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ := (hasEdge_iff st e.1 e.2).mp h3
          · exact ⟨(hhv _).mpr ⟨h1' ▸ (G.hstruct.edges_sub e' he').1, h1⟩, (hhv _).mpr ⟨h2' ▸ (G.hstruct.edges_sub e' he').2, h2⟩⟩
          · exact ⟨(hhv _).mpr ⟨h2' ▸ (G.hstruct.edges_sub e' he').2, h1⟩, (hhv _).mpr ⟨h1' ▸ (G.hstruct.edges_sub e' he').1, h2⟩⟩
        · obtain ⟨e', he', ⟨_, h2'⟩ | ⟨h1', _⟩⟩ := (hasEdge_iff st oldV e.1).mp hox
          · exact ⟨(hhv _).mpr ⟨h2' ▸ (G.hstruct.edges_sub e' he').2, h1⟩, (hhv _).mpr ⟨hnew, h2⟩⟩
          · exact ⟨(hhv _).mpr ⟨h1' ▸ (G.hstruct.edges_sub e' he').1, h1⟩, (hhv _).mpr ⟨hnew, h2⟩⟩
        · obtain ⟨e', he', ⟨_, h2'⟩ | ⟨h1', _⟩⟩ := (hasEdge_iff st oldV e.2).mp hoy
          · exact ⟨(hhv _).mpr ⟨hnew, h1⟩, (hhv _).mpr ⟨h2' ▸ (G.hstruct.edges_sub e' he').2, h2⟩⟩
          · exact ⟨(hhv _).mpr ⟨hnew, h1⟩, (hhv _).mpr ⟨h1' ▸ (G.hstruct.edges_sub e' he').1, h2⟩⟩
      edges_irrefl := by
        intro e he heq
        have hae : s.hasEdge e.1 e.1 = true := (hasEdge_iff s e.1 e.1).mpr ⟨e, he, Or.inl ⟨rfl, heq.symm⟩⟩
        rcases (hhe_iff e.1 e.1).mp hae with ⟨_, _, h3 | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩⟩
        · obtain ⟨e', he', ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ := (hasEdge_iff st e.1 e.1).mp h3
          · exact G.hstruct.edges_irrefl e' he' (h1'.trans h2'.symm)
          · exact G.hstruct.edges_irrefl e' he' (h1'.trans h2'.symm)
        · exact h1 h2
        · exact h2 h1
      ext_nodup := hext_nd
      ext_keys := by
        intro u
        simp only [hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, List.mem_filter, vid_bne_iff, hhv]
        constructor
        · rintro ⟨p, ⟨hp, hpne⟩, rfl⟩
          exact ⟨(G.hstruct.ext_keys p.1).mp ⟨p, hp, rfl⟩, hpne⟩
        · rintro ⟨hu, hune⟩
          obtain ⟨p, hp, rfl⟩ := (G.hstruct.ext_keys u).mpr hu
          exact ⟨p, ⟨hp, hune⟩, rfl⟩
      v2c_nodup_fst := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ G.hstruct.v2c_nodup_fst
      v2c_nodup_snd := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ G.hstruct.v2c_nodup_snd
      v2c_sub := fun w c h => by
        rw [hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at h
        have hne_o : w ≠ oldV := by
          intro heq; subst heq
          have := (getCoord_eq_some_iff G.hstruct.v2c_nodup_fst w c).mpr h
          rw [hno_v2c] at this; cases this
        exact (hhv w).mpr ⟨G.hstruct.v2c_sub w c h, hne_o⟩
      lat_in_v2c := fun r s' h => by rw [hsame_c]; exact G.hstruct.lat_in_v2c r s' ((hhv _).mp h).1
      lat_has_occ := fun r s' h => by simp only [hsame_ac]; exact G.hstruct.lat_has_occ r s' ((hhv _).mp h).1
      valid_vid := fun w h => by
        have hv0 := G.hstruct.valid_vid w ((hhv w).mp h).1
        cases w <;> simp only [ValidVId, allowedS2Bool, hf.1, hf.2.2.1, hf.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1] at hv0 ⊢ <;> exact hv0
      sel_valid := fun w h => by simpa [hf.1] using G.hstruct.sel_valid w ((hsel w).mp h).1
      v2c_base := fun w c h hl => by
        simpa [BaseCoordOk, hf.1, hf.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1] using
          G.hstruct.v2c_base w c (hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ h) hl
      v2c_lat_self := fun r s' c h => G.hstruct.v2c_lat_self r s' c (hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ h)
      d2_flags_ok := by
        simpa [hf.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1, hsame_ac] using G.hstruct.d2_flags_ok
      base_present := by
        obtain ⟨hp, hq, ht, hbrk, hd2⟩ := G.hstruct.base_present
        rw [hf.1, hf.2.2.1, hf.2.2.2.2.2.2.1]
        refine ⟨fun k h1 h8 => (hhv _).mpr ⟨hp k h1 h8, (hold_ne_p k).symm⟩,
          fun j hj => (hhv _).mpr ⟨hq j hj, (hold_ne_q j).symm⟩,
          fun i hi => (hhv _).mpr ⟨ht i hi, (hold_ne_t i).symm⟩,
          fun h0 hh0 h23 => ⟨fun L R hfr hR => (hhv _).mpr ⟨(hbrk h0 hh0 h23).1 L R hfr hR, ((hkeep_brk h0 hh0 h23).1 L R hfr hR).symm⟩,
            fun L R hfr hL => (hhv _).mpr ⟨(hbrk h0 hh0 h23).2 L R hfr hL, ((hkeep_brk h0 hh0 h23).2 L R hfr hL).symm⟩⟩,
          fun hrne => ⟨hsame_c (.r 3) ▸ (hd2 hrne).1, (hhv _).mpr ⟨(hd2 hrne).2, (hkeep_d2 hrne).1.symm⟩⟩⟩
      flat_v2c_present := by simpa [hsame_c, hf.1, hf.2.2.1] using G.hstruct.flat_v2c_present
      rs_t_edge_ok := by
        intro a i hae hars hac
        rw [hsame_c] at hac
        rcases (hhe_iff a (.t i)).mp hae with ⟨_, _, h3 | ⟨_, hnew_t, _⟩ | ⟨rfl, _, _⟩⟩
        · exact G.hstruct.rs_t_edge_ok a i h3 hars hac
        · rcases hnew_isLat with ⟨_, _, hnew_eq⟩; rw [hnew_eq] at hnew_t; cases hnew_t
        · rw [hac] at hnew_c; simp at hnew_c
    }
    hspec := by
      simpa [hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1] using G.hspec
    hfr := by simpa [hf.2.2.1] using G.hfr
    hd2 := activeD2Ok_of_eq G.hd2 hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.1
      hf.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.1
    verts_mem := fun w h => by rw [hf.2.2.1]; exact G.verts_mem w ((hhv w).mp h).1
    edge_spec := by
      intro x y hxy
      rw [hf.2.2.1]
      rcases (hhe_iff x y).mp hxy with ⟨_, _, h3 | ⟨hxne, rfl, hox⟩ | ⟨rfl, hyne, hoy⟩⟩
      · rcases G.edge_spec x y h3 with h | h
        · exact Or.inl h
        · exact Or.inr ((hspec_eq x y).mpr h)
      · rcases htrans_spec x hxne hox with ⟨a, c, ha, hc, hd⟩ | hsp
        · exact Or.inl ⟨c, a, hc, ha, by rw [dist_comm]; exact hd⟩
        · exact Or.inr (Or.symm hsp)
      · exact htrans_spec y hyne hoy
    ext_bound := by
      intro u x hus hux
      rcases (hsel u).mp hus with ⟨hus0, hune⟩
      rw [hf.2.2.1] at hux ⊢
      rw [hsame_ext u (G.hstruct.sel_sub u hus0) hune]
      have hsub : embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors u) ⊆
          embedVOf (canonicalEmb B st.flatRun d2) (s.neighbors u) := by
        intro p hp; rw [mem_embedVOf] at hp ⊢
        obtain ⟨w, hw, hwp⟩ := hp
        obtain ⟨w', hw', hweq⟩ := hedge_lift u w hune ((mem_neighbors_iff st u w).mp hw)
        exact ⟨w', (mem_neighbors_iff s u w').mpr hw', hweq.trans hwp⟩
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hsub)).trans
        (G.ext_bound u x hus0 hux)
    hess := {
      q_nbs := fun i h1 h5 => by
        obtain ⟨h1', h2', h3', h4', ⟨ws, hws1, hws2⟩, ⟨wr, hwr1, hwr2⟩⟩ := G.hess.q_nbs i h1 h5
        rw [hf.2.1, hf.2.2.1]
        have hqne := (hold_ne_q i).symm
        obtain ⟨ws', hws1', hws2'⟩ := hedge_lift (.q i) ws hqne hws1
        obtain ⟨wr', hwr1', hwr2'⟩ := hedge_lift (.q i) wr hqne hwr1
        exact ⟨(hhe_iff _ _).mpr ⟨hqne, (hold_ne_p _).symm, Or.inl h1'⟩,
          (hhe_iff _ _).mpr ⟨hqne, (hold_ne_p _).symm, Or.inl h2'⟩,
          fun hz => (hhe_iff _ _).mpr ⟨hqne, (hold_ne_q _).symm, Or.inl (h3' hz)⟩,
          fun hz => (hhe_iff _ _).mpr ⟨hqne, (hold_ne_q _).symm, Or.inl (h4' hz)⟩,
          ⟨ws', hws1', hws2'.trans hws2⟩, ⟨wr', hwr1', hwr2'.trans hwr2⟩⟩
      q6_nbs := by
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.q6_nbs
        rw [hf.2.1]
        have hqne := (hold_ne_q 6).symm
        exact ⟨(hhe_iff _ _).mpr ⟨hqne, (hold_ne_p _).symm, Or.inl h1'⟩,
          (hhe_iff _ _).mpr ⟨hqne, (hold_ne_p _).symm, Or.inl h2'⟩,
          fun hz => (hhe_iff _ _).mpr ⟨hqne, (hold_ne_q _).symm, Or.inl (h3' hz)⟩,
          fun hz => (hhe_iff _ _).mpr ⟨hqne, (hold_ne_q _).symm, Or.inl (h4' hz)⟩⟩
      t_nbs := fun i htd => by
        rw [hf.1] at htd; rw [hf.2.2.1]
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.t_nbs i htd
        have htne := (hold_ne_t i).symm
        exact ⟨(hhe_iff _ _).mpr ⟨htne, (hold_ne_q _).symm, Or.inl h1'⟩,
          (hhe_iff _ _).mpr ⟨htne, (hold_ne_q _).symm, Or.inl h2'⟩,
          fun hd => let ⟨wr, h1, h2⟩ := h3' hd; let ⟨wr', h1', h2'⟩ := hedge_lift (.t i) wr htne h1; ⟨wr', h1', h2'.trans h2⟩,
          fun hd => let ⟨ws, h1, h2⟩ := h4' hd; let ⟨ws', h1', h2'⟩ := hedge_lift (.t i) ws htne h1; ⟨ws', h1', h2'.trans h2⟩⟩
      brk_nbs := fun h0 hh0 h23 => by
        rw [hf.1] at hh0; rw [hf.2.2.1]
        obtain ⟨⟨ws, hws1, hws2, hws3, hws4, hws5⟩, ⟨wr, hwr1, hwr2, hwr3, hwr4, hwr5⟩⟩ := G.hess.brk_nbs h0 hh0 h23
        constructor
        · by_cases hws_eq : ws = oldV
          · rw [hws_eq] at hws2 hws3 hws4 hws5
            refine ⟨newV, (hhv newV).mpr ⟨hnew, hne.symm⟩, hemb_eq.symm.trans hws2, ?_, ?_, ?_⟩
            · exact (hhe_iff newV (.q h0)).mpr ⟨hne.symm, (hold_ne_q h0).symm,
                Or.inr (Or.inr ⟨rfl, (fun h => by rcases hnew_isLat with ⟨_, _, heq⟩; rw [heq] at h; cases h), hws3⟩)⟩
            · intro hd
              exact (hhe_iff newV (.t (h0 - 1))).mpr ⟨hne.symm, (hold_ne_t _).symm,
                Or.inr (Or.inr ⟨rfl, (fun h => by rcases hnew_isLat with ⟨_, _, heq⟩; rw [heq] at h; cases h), hws4 hd⟩)⟩
            · intro hd
              obtain ⟨w, hw1, hw2⟩ := hws5 hd
              have hw_ne_old : w ≠ oldV := fun h => by
                rw [h] at hw1
                obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hasEdge_iff st oldV oldV).mp hw1
                · exact G.hstruct.edges_irrefl e he (h1.trans h2.symm)
                · exact G.hstruct.edges_irrefl e he (h1.trans h2.symm)
              have hw_ne_new : w ≠ newV := fun h => by rw [h, hno_self_e] at hw1; cases hw1
              exact ⟨w, (hhe_iff newV w).mpr ⟨hne.symm, hw_ne_old, Or.inr (Or.inr ⟨rfl, hw_ne_new, hw1⟩)⟩, hw2⟩
          · refine ⟨ws, (hhv ws).mpr ⟨hws1, hws_eq⟩, hws2,
              (hhe_iff ws (.q h0)).mpr ⟨hws_eq, (hold_ne_q h0).symm, Or.inl hws3⟩,
              fun hd => (hhe_iff ws (.t (h0 - 1))).mpr ⟨hws_eq, (hold_ne_t _).symm, Or.inl (hws4 hd)⟩,
              fun hd => let ⟨w, hw1, hw2⟩ := hws5 hd; let ⟨w', hw1', hw2'⟩ := hedge_lift ws w hws_eq hw1; ⟨w', hw1', hw2'.trans hw2⟩⟩
        · by_cases hwr_eq : wr = oldV
          · rw [hwr_eq] at hwr2 hwr3 hwr4 hwr5
            refine ⟨newV, (hhv newV).mpr ⟨hnew, hne.symm⟩, hemb_eq.symm.trans hwr2, ?_, ?_, ?_⟩
            · exact (hhe_iff newV (.q (h0 + 1))).mpr ⟨hne.symm, (hold_ne_q _).symm,
                Or.inr (Or.inr ⟨rfl, (fun h => by rcases hnew_isLat with ⟨_, _, heq⟩; rw [heq] at h; cases h), hwr3⟩)⟩
            · intro hd
              exact (hhe_iff newV (.t (h0 + 1))).mpr ⟨hne.symm, (hold_ne_t _).symm,
                Or.inr (Or.inr ⟨rfl, (fun h => by rcases hnew_isLat with ⟨_, _, heq⟩; rw [heq] at h; cases h), hwr4 hd⟩)⟩
            · intro hd
              obtain ⟨w, hw1, hw2⟩ := hwr5 hd
              have hw_ne_old : w ≠ oldV := fun h => by
                rw [h] at hw1
                obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hasEdge_iff st oldV oldV).mp hw1
                · exact G.hstruct.edges_irrefl e he (h1.trans h2.symm)
                · exact G.hstruct.edges_irrefl e he (h1.trans h2.symm)
              have hw_ne_new : w ≠ newV := fun h => by rw [h, hno_self_e] at hw1; cases hw1
              exact ⟨w, (hhe_iff newV w).mpr ⟨hne.symm, hw_ne_old, Or.inr (Or.inr ⟨rfl, hw_ne_new, hw1⟩)⟩, hw2⟩
          · refine ⟨wr, (hhv wr).mpr ⟨hwr1, hwr_eq⟩, hwr2,
              (hhe_iff wr (.q (h0 + 1))).mpr ⟨hwr_eq, (hold_ne_q _).symm, Or.inl hwr3⟩,
              fun hd => (hhe_iff wr (.t (h0 + 1))).mpr ⟨hwr_eq, (hold_ne_t _).symm, Or.inl (hwr4 hd)⟩,
              fun hd => let ⟨w, hw1, hw2⟩ := hwr5 hd; let ⟨w', hw1', hw2'⟩ := hedge_lift wr w hwr_eq hw1; ⟨w', hw1', hw2'.trans hw2⟩⟩
      d2_edges := by
        rw [hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1]
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.d2_edges
        refine ⟨fun hy => ⟨(hhe_iff _ _).mpr ⟨(hold_ne_d2 3).symm, (hne_r3_y1 hy).symm, Or.inl (h1' hy).1⟩,
            (hhe_iff _ _).mpr ⟨(hold_ne_d2 3).symm, (hold_ne_lat (-1) 3).symm, Or.inl (h1' hy).2⟩⟩,
          fun hw => ⟨(hhe_iff _ _).mpr ⟨(hold_ne_d2 0).symm, (hne_s2_r3_w hw).1.symm, Or.inl (h2' hw).1⟩,
            (hhe_iff _ _).mpr ⟨(hold_ne_d2 0).symm, (hne_s2_r3_w hw).2.symm, Or.inl (h2' hw).2⟩⟩,
          fun hx1 => ?_,
          fun hy1nt => (hhe_iff _ _).mpr ⟨(hold_ne_d2 2).symm, (hne_s2_r3_w (G.hstruct.d2_flags_ok.2.2.2.1 hy1nt).1).2.symm, Or.inl (h4' hy1nt)⟩⟩
        have hw := (G.hstruct.d2_flags_ok.2.2.1 hx1).1
        refine ⟨(hhe_iff _ _).mpr ⟨(hold_ne_d2 1).symm, (hne_s2_r3_w hw).1.symm, Or.inl (h3' hx1).1⟩, ?_⟩
        have h3b := (h3' hx1).2
        by_cases hpin : (st.rigidSub == .Y2b || st.rigidSub == .Ztb) = true
        · rw [ite_eq_left hpin] at h3b ⊢
          exact (hhe_iff _ _).mpr ⟨(hold_ne_d2 1).symm, (hold_ne_d2 0).symm, Or.inl h3b⟩
        · rw [ite_eq_right hpin] at h3b ⊢
          refine ⟨(hhe_iff _ _).mpr ⟨(hold_ne_d2 1).symm, (hold_ne_t 1).symm, Or.inl h3b.1⟩, ?_⟩
          cases he : s.hasEdge (.d2 1) (.d2 0)
          · rfl
          · exfalso
            rcases (hhe_iff (.d2 1) (.d2 0)).mp he with ⟨_, _, h3 | ⟨_, hnew0, _⟩ | ⟨hnew1, _, _⟩⟩
            · rw [h3b.2] at h3; cases h3
            · rcases hnew_isLat with ⟨_, _, heq⟩; rw [heq] at hnew0; cases hnew0
            · rcases hnew_isLat with ⟨_, _, heq⟩; rw [heq] at hnew1; cases hnew1
    }
  }
  exact ⟨hgeo', hhlattice', hold_false, hother_v⟩

/-- Removing a strictly non-unit edge `(w, qk)` (`dist (emb w) (B.qPt k) ≠ 1`, with `getCoord (.q k) = none`)
preserves `PostMergeInv` (used for pinned-break cleanup in `refreshAll` Pass 2c). -/
lemma postMerge_removeEdge_nonunit_q {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (P : PostMergeInv B b d2 st)
    {w : VId} {k : Nat} (hk7 : k ≤ 7)
    (hw_q : ∀ x, canonicalEmb B st.flatRun d2 w = some x → dist x (B.qPt k) ≠ 1)
    (hq_none : st.getCoord (.q k) = none)
    (hw_ne_pq : ∀ j : Int, w ≠ .p j) (hw_ne_q : ∀ j : Nat, w ≠ .q j)
    (hw_ne_t : ∀ i : Nat, w ≠ .t i) (hw_ne_d2 : ∀ i : Nat, w ≠ .d2 i)
    (hw_not_rk : canonicalEmb B st.flatRun d2 w ≠ some (B.rPt k))
    (hw_not_sk : canonicalEmb B st.flatRun d2 w ≠ some (B.sPt k))
    (hbrk_keep : ∀ h0, st.h = some h0 → (h0 = 2 ∨ h0 = 3) →
      (canonicalEmb B st.flatRun d2 w = some (B.sPt h0) → k ≠ h0) ∧
      (canonicalEmb B st.flatRun d2 w = some (B.rPt (h0 + 1)) → k ≠ h0 + 1)) :
    PostMergeInv B b d2 (st.removeEdge w (.q k)) := by
  let G := P.hgeo
  set s := st.removeEdge w (.q k)
  have hkeep : ∀ a c, st.hasEdge a c = true → ¬((a = w ∧ c = .q k) ∨ (a = .q k ∧ c = w)) →
      s.hasEdge a c = true := fun a c h hne => (hasEdge_removeEdge st w (.q k) a c).mpr ⟨h, hne⟩
  have hqk_emb : canonicalEmb B st.flatRun d2 (.q k) = some (B.qPt k) := by simp [canonicalEmb, hk7]
  refine ⟨{
    hb := G.hb
    hstruct := {
      verts_nodup := G.hstruct.verts_nodup
      sel_nodup := G.hstruct.sel_nodup
      sel_sub := G.hstruct.sel_sub
      edges_sub := fun e he => G.hstruct.edges_sub e (List.mem_filter.mp he).1
      edges_irrefl := fun e he => G.hstruct.edges_irrefl e (List.mem_filter.mp he).1
      ext_nodup := G.hstruct.ext_nodup
      ext_keys := G.hstruct.ext_keys
      v2c_nodup_fst := G.hstruct.v2c_nodup_fst
      v2c_nodup_snd := G.hstruct.v2c_nodup_snd
      v2c_sub := G.hstruct.v2c_sub
      lat_in_v2c := G.hstruct.lat_in_v2c
      lat_has_occ := G.hstruct.lat_has_occ
      valid_vid := G.hstruct.valid_vid
      sel_valid := G.hstruct.sel_valid
      v2c_base := G.hstruct.v2c_base
      v2c_lat_self := G.hstruct.v2c_lat_self
      d2_flags_ok := G.hstruct.d2_flags_ok
      base_present := G.hstruct.base_present
      flat_v2c_present := G.hstruct.flat_v2c_present
      rs_t_edge_ok := fun a i hae => G.hstruct.rs_t_edge_ok a i ((hasEdge_removeEdge st w (.q k) a (.t i)).mp hae).1
    }
    hspec := G.hspec
    hfr := G.hfr
    hd2 := activeD2Ok_of_eq G.hd2 rfl rfl rfl rfl rfl
    verts_mem := G.verts_mem
    edge_spec := fun a c hac => G.edge_spec a c ((hasEdge_removeEdge st w (.q k) a c).mp hac).1
    ext_bound := by
      intro u x hus hux
      change canonicalEmb B st.flatRun d2 u = some x at hux
      -- Show `unitNbs M.X x \ embedVOf emb (s.neighbors u) ⊆ unitNbs M.X x \ embedVOf emb (st.neighbors u)`!
      have hsub : unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (s.neighbors u) ⊆
          unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors u) := by
        intro p hp
        rw [Finset.mem_sdiff] at hp ⊢
        refine ⟨hp.1, fun hpm => hp.2 ?_⟩
        rw [mem_embedVOf] at hpm ⊢
        obtain ⟨z, hz, hzp⟩ := hpm
        have hze := (mem_neighbors_iff st u z).mp hz
        by_cases hrm : (u = w ∧ z = .q k) ∨ (u = .q k ∧ z = w)
        · exfalso
          have hdist1 : dist x p = 1 := (Finset.mem_filter.mp hp.1).2
          rcases hrm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hqk_emb] at hzp; rw [← Option.some.inj hzp] at hdist1
            exact hw_q x hux hdist1
          · rw [hqk_emb] at hux; rw [← Option.some.inj hux, dist_comm] at hdist1
            exact hw_q p hzp hdist1
        · exact ⟨z, (mem_neighbors_iff s u z).mpr (hkeep u z hze hrm), hzp⟩
      exact (Finset.card_le_card hsub).trans (G.ext_bound u x hus hux)
    hess := {
      q_nbs := fun i h1 h5 => by
        obtain ⟨h1', h2', h3', h4', ⟨ws, hws1, hws2⟩, ⟨wr, hwr1, hwr2⟩⟩ := G.hess.q_nbs i h1 h5
        refine ⟨hkeep _ _ h1' (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw_ne_q i h.symm; exact hw_ne_pq _ h.symm),
          hkeep _ _ h2' (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw_ne_q i h.symm; exact hw_ne_pq _ h.symm),
          fun hz => hkeep _ _ (h3' hz) (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw_ne_q i h.symm; exact hw_ne_q _ h.symm),
          fun hz => hkeep _ _ (h4' hz) (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw_ne_q i h.symm; exact hw_ne_q _ h.symm),
          ⟨ws, hkeep _ _ hws1 (by rintro (⟨h, _⟩ | ⟨h1'', h2''⟩); exact hw_ne_q i h.symm; cases h1''; exact hw_not_sk (h2'' ▸ hws2)), hws2⟩,
          ⟨wr, hkeep _ _ hwr1 (by rintro (⟨h, _⟩ | ⟨h1'', h2''⟩); exact hw_ne_q i h.symm; cases h1''; exact hw_not_rk (h2'' ▸ hwr2)), hwr2⟩⟩
      q6_nbs := by
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.q6_nbs
        exact ⟨hkeep _ _ h1' (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw_ne_q 6 h.symm; exact hw_ne_pq _ h.symm),
          hkeep _ _ h2' (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw_ne_q 6 h.symm; exact hw_ne_pq _ h.symm),
          fun hz => hkeep _ _ (h3' hz) (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw_ne_q 6 h.symm; exact hw_ne_q _ h.symm),
          fun hz => hkeep _ _ (h4' hz) (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw_ne_q 6 h.symm; exact hw_ne_q _ h.symm)⟩
      t_nbs := fun i htd => by
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.t_nbs i htd
        exact ⟨hkeep _ _ h1' (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_t i h.symm; cases h),
          hkeep _ _ h2' (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_t i h.symm; cases h),
          fun hd => let ⟨wr, h1, h2⟩ := h3' hd; ⟨wr, hkeep _ _ h1 (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_t i h.symm; cases h), h2⟩,
          fun hd => let ⟨ws, h1, h2⟩ := h4' hd; ⟨ws, hkeep _ _ h1 (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_t i h.symm; cases h), h2⟩⟩
      brk_nbs := fun h0 hh0 h23 => by
        obtain ⟨⟨ws, hws1, hws2, hws3, hws4, hws5⟩, ⟨wr, hwr1, hwr2, hwr3, hwr4, hwr5⟩⟩ := G.hess.brk_nbs h0 hh0 h23
        refine ⟨⟨ws, hws1, hws2,
            hkeep _ _ hws3 (by rintro (⟨rfl, hq⟩ | ⟨_, h⟩); exact (hbrk_keep h0 hh0 h23).1 hws2 (by cases hq; rfl); exact hw_ne_q h0 h.symm),
            fun hd => hkeep _ _ (hws4 hd) (by rintro (⟨_, h⟩ | ⟨_, h⟩); cases h; exact hw_ne_t _ h.symm),
            fun hd => let ⟨u, hu1, hu2⟩ := hws5 hd; ⟨u, hkeep _ _ hu1 (by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · rw [hqk_emb] at hu2; exact (rPt_ne_all_pq B (by omega) (by omega)).2 k hk7 (Option.some.inj hu2).symm
              · rw [hqk_emb] at hws2; exact (sPt_ne_all_pq B (by omega) (by omega)).2 k hk7 (Option.some.inj hws2).symm), hu2⟩⟩,
          ⟨wr, hwr1, hwr2,
            hkeep _ _ hwr3 (by rintro (⟨rfl, hq⟩ | ⟨_, h⟩); exact (hbrk_keep h0 hh0 h23).2 hwr2 (by cases hq; rfl); exact hw_ne_q _ h.symm),
            fun hd => hkeep _ _ (hwr4 hd) (by rintro (⟨_, h⟩ | ⟨_, h⟩); cases h; exact hw_ne_t _ h.symm),
            fun hd => let ⟨u, hu1, hu2⟩ := hwr5 hd; ⟨u, hkeep _ _ hu1 (by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · rw [hqk_emb] at hu2; exact (sPt_ne_all_pq B (by omega) (by omega)).2 k hk7 (Option.some.inj hu2).symm
              · rw [hqk_emb] at hwr2; exact (rPt_ne_all_pq B (by omega) (by omega)).2 k hk7 (Option.some.inj hwr2).symm), hu2⟩⟩⟩
      d2_edges := by
        obtain ⟨h1', h2', h3', h4'⟩ := G.hess.d2_edges
        refine ⟨fun hy => ⟨hkeep _ _ (h1' hy).1 (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_d2 3 h.symm; cases h),
            hkeep _ _ (h1' hy).2 (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_d2 3 h.symm; cases h)⟩,
          fun hw => ⟨hkeep _ _ (h2' hw).1 (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_d2 0 h.symm; cases h),
            hkeep _ _ (h2' hw).2 (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_d2 0 h.symm; cases h)⟩,
          fun hx1 => ⟨hkeep _ _ (h3' hx1).1 (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_d2 1 h.symm; cases h), ?_⟩,
          fun hy1nt => hkeep _ _ (h4' hy1nt) (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_d2 2 h.symm; cases h)⟩
        have h3b := (h3' hx1).2
        have hs_rs : s.rigidSub = st.rigidSub := rfl
        rw [hs_rs]
        by_cases hpin : (st.rigidSub == .Y2b || st.rigidSub == .Ztb) = true
        · rw [ite_eq_left hpin] at h3b ⊢
          exact hkeep _ _ h3b (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_d2 1 h.symm; cases h)
        · rw [ite_eq_right hpin] at h3b ⊢
          refine ⟨hkeep _ _ h3b.1 (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_ne_d2 1 h.symm; cases h), ?_⟩
          cases he : s.hasEdge (.d2 1) (.d2 0)
          · rfl
          · have := ((hasEdge_removeEdge st w (.q k) (.d2 1) (.d2 0)).mp he).1
            rw [h3b.2] at this; cases this
    }
  }, P.hno_alias, fun u c₁ v c₂ h1 h2 hnorm => hkeep u v (P.hlattice_nb u c₁ v c₂ h1 h2 hnorm) (by
    rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
    · change st.getCoord (.q k) = some c₂ at h2; rw [hq_none] at h2; cases h2
    · change st.getCoord (.q k) = some c₁ at h1; rw [hq_none] at h1; cases h1)⟩

/-! ## Section 2: `refreshAll_sound` (`GeoInv → PostMergeInv`) -/

/-- Helper: cardinality of `embedVOf emb L` equals `L.length` under `PostMergeInv` for any `Nodup` list
of vertices in `st.verts`. -/
lemma card_embedVOf_eq_of_postMerge {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (P : PostMergeInv B b d2 st)
    {L : List VId} (hnd : L.Nodup) (hv : ∀ u ∈ L, st.hasVert u = true) :
    (embedVOf (canonicalEmb B st.flatRun d2) L).card = L.length := by
  induction L with
  | nil => simp [embedVOf]
  | cons u rest ih =>
    rw [List.nodup_cons] at hnd
    have hu := hv u (List.mem_cons_self ..)
    obtain ⟨x, _, hx⟩ := P.hgeo.verts_mem u hu
    have hrest : ∀ v ∈ rest, st.hasVert v = true := fun v h => hv v (List.mem_cons_of_mem u h)
    have hnot : x ∉ embedVOf (canonicalEmb B st.flatRun d2) rest := by
      rw [mem_embedVOf]
      rintro ⟨v, hvr, hvx⟩
      exact hnd.1 ((postMerge_verts_inj P u v x hu (hrest v hvr) hx hvx) ▸ hvr)
    have hcons : embedVOf (canonicalEmb B st.flatRun d2) (u :: rest) =
        insert x (embedVOf (canonicalEmb B st.flatRun d2) rest) := by
      ext y; simp only [mem_embedVOf, Finset.mem_insert, List.mem_cons]
      constructor
      · rintro ⟨w, rfl | hw, hy⟩
        · left; rw [hx] at hy; exact (Option.some.inj hy).symm
        · right; exact ⟨w, hw, hy⟩
      · rintro (rfl | ⟨w, hw, hy⟩)
        · exact ⟨u, Or.inl rfl, hx⟩
        · exact ⟨w, Or.inr hw, hy⟩
    rw [hcons, Finset.card_insert_of_notMem hnot, ih hnd.2 hrest, List.length_cons]

/-- Helper: every `d ∈ eisDirs` has `eisNorm2 cw (cw + d) = 1`. -/
lemma eisNorm2_add_eisDir (cw d : Int × Int) (hd : d ∈ eisDirs) :
    eisNorm2 cw (cw.1 + d.1, cw.2 + d.2) = 1 := by
  simp only [eisDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [eisNorm2]; ring)

/-- Helper: `eisDirs` is `Nodup`. -/
lemma eisDirs_nodup : eisDirs.Nodup := by decide

/-- Helper: `refreshAll` Stage 1 (Eisenstein `d² = 1` edges) preserves `GeoInv` and establishes `hlattice_nb`. -/
lemma refreshAll_stage1 {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st) :
    let st1 := st.v2c.foldl (fun s1 (u, cu) =>
      s1.v2c.foldl (fun s2 (v, cv) =>
        if u != v && eisNorm2 cu cv == 1 then s2.addEdge u v else s2) s1) st
    GeoInv B b d2 st1 ∧ st1.v2c = st.v2c ∧ st1.flatRun = st.flatRun ∧ st1.h = st.h ∧
    (∀ u c₁ w c₂, st1.getCoord u = some c₁ → st1.getCoord w = some c₂ →
      eisNorm2 c₁ c₂ = 1 → st1.hasEdge u w = true) := by
  -- Inner fold helper: preserves `GeoInv`, `v2c`, `flatRun`, `h`, monotonic in `hasEdge`, and adds all `d² = 1` edges from `(u, cu)` to `vs`!
  have hinner : ∀ (u : VId) (cu : Int × Int) (vs : List (VId × (Int × Int))) (s : StripState),
      GeoInv B b d2 s → (u, cu) ∈ s.v2c → (∀ p ∈ vs, p ∈ s.v2c) →
      let r := vs.foldl (fun s2 (v, cv) => if u != v && eisNorm2 cu cv == 1 then s2.addEdge u v else s2) s
      GeoInv B b d2 r ∧ r.v2c = s.v2c ∧ r.flatRun = s.flatRun ∧ r.h = s.h ∧
      (∀ a c, s.hasEdge a c = true → r.hasEdge a c = true) ∧
      (∀ v cv, (v, cv) ∈ vs → u ≠ v → eisNorm2 cu cv = 1 → r.hasEdge u v = true) := by
    intro u cu vs; induction vs with
    | nil =>
      intro s Gs _ _
      exact ⟨Gs, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => nomatch h⟩
    | cons p rest ih =>
      rcases p with ⟨v, cv⟩
      intro s Gs hu_m hvs_m
      have hv_m : (v, cv) ∈ s.v2c := hvs_m (v, cv) (List.mem_cons_self ..)
      have hrest_m : ∀ q ∈ rest, q ∈ s.v2c := fun q hq => hvs_m q (List.mem_cons_of_mem _ hq)
      simp only [List.foldl_cons]
      by_cases hcond : (u != v && eisNorm2 cu cv == 1) = true
      · rw [ite_eq_left hcond]
        simp only [Bool.and_eq_true, vid_bne_iff, beq_iff_eq] at hcond
        have hu_c : s.getCoord u = some cu := (getCoord_eq_some_iff Gs.hstruct.v2c_nodup_fst u cu).mpr hu_m
        have hv_c : s.getCoord v = some cv := (getCoord_eq_some_iff Gs.hstruct.v2c_nodup_fst v cv).mpr hv_m
        obtain ⟨L, R, hfr_eq, hfr, hu_v, hu_lat⟩ := geoInv_coord_emb Gs hu_c
        obtain ⟨L', R', hfr_eq', _, hv_v, hv_lat⟩ := geoInv_coord_emb Gs hv_c
        rw [hfr_eq] at hfr_eq'; rcases Prod.mk.inj (Option.some.inj hfr_eq') with ⟨rfl, rfl⟩
        have hLR := hfr.1; have hR7 := hfr.2.1
        have hdist1 : dist (latPt (B.pPt (L : Int)) (B.eVec L) cu) (latPt (B.pPt (L : Int)) (B.eVec L) cv) = 1 :=
          (dist_latPt_eq_one_iff (B.pPt (L : Int)) (eVec_unit B.A (by omega)) cu cv).mpr hcond.2
        have hne_d2 : ∀ w cw, (w, cw) ∈ s.v2c → ∀ k, w ≠ .d2 k := by
          intro w cw hwm k heq; subst heq
          obtain ⟨_, _, _, _, _, hok⟩ := Gs.hstruct.v2c_base (.d2 k) cw hwm rfl; exact hok.elim
        have Gs1 : GeoInv B b d2 (s.addEdge u v) := geoInv_addEdge Gs hu_v hv_v
          (fun _ => Or.inl ⟨_, _, hu_lat, hv_lat, hdist1⟩)
          (fun _ _ h => by rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hne_d2 _ _ hu_m 1 rfl; exact hne_d2 _ _ hv_m 1 rfl)
          (fun _ a i h _ hac => by
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · rw [hu_c] at hac; cases hac
            · rw [hv_c] at hac; cases hac)
        have hfa := addEdge_fields s u v
        obtain ⟨Gr, hv2c, hfr_r, hh_r, hmono, hadd⟩ :=
          ih (s.addEdge u v) Gs1 (hfa.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ hu_m)
            (fun q hq => hfa.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ hrest_m q hq)
        refine ⟨Gr, hv2c.trans hfa.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hfr_r.trans hfa.2.2.1, hh_r.trans hfa.1,
          fun a c h => hmono a c ((hasEdge_addEdge s u v a c).mpr (Or.inr h)),
          fun w cw hwm hne hnorm => ?_⟩
        rcases List.mem_cons.mp hwm with heq | hrest
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact hmono u w ((hasEdge_addEdge s u w u w).mpr (Or.inl ⟨hne, Or.inl ⟨rfl, rfl⟩⟩))
        · exact hadd w cw hrest hne hnorm
      · rw [ite_eq_right hcond]
        obtain ⟨Gr, hv2c, hfr_r, hh_r, hmono, hadd⟩ := ih s Gs hu_m hrest_m
        refine ⟨Gr, hv2c, hfr_r, hh_r, hmono, fun w cw hwm hne hnorm => ?_⟩
        rcases List.mem_cons.mp hwm with heq | hrest
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exfalso; exact hcond (by simp [vid_bne_iff, hne, hnorm])
        · exact hadd w cw hrest hne hnorm
  -- Outer fold helper
  have houter : ∀ (us : List (VId × (Int × Int))) (s : StripState),
      GeoInv B b d2 s → (∀ p ∈ us, p ∈ s.v2c) →
      let r := us.foldl (fun s1 (u, cu) =>
        s1.v2c.foldl (fun s2 (v, cv) =>
          if u != v && eisNorm2 cu cv == 1 then s2.addEdge u v else s2) s1) s
      GeoInv B b d2 r ∧ r.v2c = s.v2c ∧ r.flatRun = s.flatRun ∧ r.h = s.h ∧
      (∀ a c, s.hasEdge a c = true → r.hasEdge a c = true) ∧
      (∀ u cu v cv, (u, cu) ∈ us → (v, cv) ∈ s.v2c → u ≠ v → eisNorm2 cu cv = 1 → r.hasEdge u v = true) := by
    intro us; induction us with
    | nil =>
      intro s Gs _
      exact ⟨Gs, rfl, rfl, rfl, fun _ _ h => h, fun _ _ _ _ h => nomatch h⟩
    | cons p rest ih =>
      rcases p with ⟨u, cu⟩
      intro s Gs hus_m
      simp only [List.foldl_cons]
      have hu_m : (u, cu) ∈ s.v2c := hus_m (u, cu) (List.mem_cons_self ..)
      have hrest_m : ∀ q ∈ rest, q ∈ s.v2c := fun q hq => hus_m q (List.mem_cons_of_mem _ hq)
      obtain ⟨Gs1, hv2c1, hfr1, hh1, hmono1, hadd1⟩ := hinner u cu s.v2c s Gs hu_m (fun _ h => h)
      set s1 := s.v2c.foldl (fun s2 (v, cv) => if u != v && eisNorm2 cu cv == 1 then s2.addEdge u v else s2) s
      obtain ⟨Gr, hv2cr, hfrr, hhr, hmonor, haddr⟩ := ih s1 Gs1 (fun q hq => hv2c1.symm ▸ hrest_m q hq)
      refine ⟨Gr, hv2cr.trans hv2c1, hfrr.trans hfr1, hhr.trans hh1,
        fun a c h => hmonor a c (hmono1 a c h), fun x cx y cy hxm hym hne hnorm => ?_⟩
      rcases List.mem_cons.mp hxm with heq | hrest
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hmonor x y (hadd1 y cy hym hne hnorm)
      · exact haddr x cx y cy hrest (hv2c1.symm ▸ hym) hne hnorm
  obtain ⟨G1, hv2c1, hfr1, hh1, _, hadd1⟩ := houter st.v2c st G (fun _ h => h)
  refine ⟨G1, hv2c1, hfr1, hh1, fun u c₁ w c₂ h1 h2 hnorm => ?_⟩
  have hm1 := (getCoord_eq_some_iff G1.hstruct.v2c_nodup_fst u c₁).mp h1
  have hm2 := (getCoord_eq_some_iff G1.hstruct.v2c_nodup_fst w c₂).mp h2
  rw [hv2c1] at hm1 hm2
  have hne : u ≠ w := by
    intro heq; subst heq
    have hc := G.hstruct.v2c_nodup_fst
    have h1' := (getCoord_eq_some_iff hc u c₁).mpr hm1
    have h2' := (getCoord_eq_some_iff hc u c₂).mpr hm2
    rw [h1'] at h2'; cases Option.some.inj h2'
    dsimp only [eisNorm2] at hnorm; omega
  exact hadd1 u c₁ w c₂ hm1 hm2 hne hnorm

/-- Helper: `refreshAll` Stage 2a (the 4 optional flank merges) establishes `PostMergeInv`
(i.e. `GeoInv` + `NoFlankAlias` + `hlattice_nb`)! -/
lemma refreshAll_stage2a {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st1 : StripState} {L R : Nat}
    (G1 : GeoInv B b d2 st1)
    (hl1 : ∀ u c₁ w c₂, st1.getCoord u = some c₁ → st1.getCoord w = some c₂ →
      eisNorm2 c₁ c₂ = 1 → st1.hasEdge u w = true)
    (hfr_eq : st1.flatRun = some (L, R)) :
    let Li : Int := Int.ofNat L
    let Ri : Int := Int.ofNat R
    let s1 := if decide (1 ≤ L) && decide (L ≤ 5) && (L == 1 || st1.h == some (L - 1)) then
        match st1.getAtCoord (-1, 2) with | some w => st1.mergeVert (rName st1.h L) w | none => st1
      else st1
    let s2 := if L == 0 then
        match s1.getAtCoord (0, 2) with | some w => s1.mergeVert (VId.r 1) w | none => s1
      else s1
    let s3 := if decide (1 ≤ R) && decide (R ≤ 5) && !isTDef s2.h R then
        match s2.getAtCoord (Ri - Li, 2) with | some w => s2.mergeVert (sName s2.h R) w | none => s2
      else s2
    let s4 := if decide (L ≤ 5) && decide (5 ≤ R) then
        match s3.getAtCoord (5 - Li, 2) with | some w => s3.mergeVert (VId.s 5) w | none => s3
      else s3
    PostMergeInv B b d2 s4 ∧ s4.flatRun = some (L, R) := by
  have hfr := G1.hfr L R hfr_eq
  have hLR := hfr.1; have hR7 := hfr.2.1
  let Li : Int := Int.ofNat L
  let Ri : Int := Int.ofNat R
  -- Pass 2a: merge `rName st1.h L` into `w` at `(-1, 2)`
  let s1 := if decide (1 ≤ L) && decide (L ≤ 5) && (L == 1 || st1.h == some (L - 1)) then
      match st1.getAtCoord (-1, 2) with | some w => st1.mergeVert (rName st1.h L) w | none => st1
    else st1
  have hs1 : GeoInv B b d2 s1 ∧
      (∀ u c₁ w c₂, s1.getCoord u = some c₁ → s1.getCoord w = some c₂ → eisNorm2 c₁ c₂ = 1 → s1.hasEdge u w = true) ∧
      s1.flatRun = some (L, R) ∧ s1.h = st1.h ∧ s1.v2c = st1.v2c ∧
      (1 ≤ L → L ≤ 5 → (L = 1 ∨ s1.h = some (L - 1)) → s1.hasVert (.lat (-1) 2) = true → s1.hasVert (rName s1.h L) = false) := by
    dsimp only [s1]
    by_cases hc : (decide (1 ≤ L) && decide (L ≤ 5) && (L == 1 || st1.h == some (L - 1))) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨⟨hL1, hL5⟩, hLor⟩
      have hrname : rName st1.h L = .r L := by
        dsimp only [rName]; rcases hLor with rfl | hbrk
        · simp
        · by_cases h1 : L = 1; subst h1; simp; simp [h1, hbrk]
      cases hg : st1.getAtCoord (-1, 2) with
      | none =>
        refine ⟨G1, hl1, hfr_eq, rfl, rfl, fun _ _ _ hlat => ?_⟩
        have hgc := G1.hstruct.lat_in_v2c (-1) 2 hlat
        have := (getCoord_iff_getAtCoord G1.hstruct.v2c_nodup_fst G1.hstruct.v2c_nodup_snd (.lat (-1) 2) (-1, 2)).mp hgc
        rw [hg] at this; cases this
      | some w =>
        dsimp only
        have hw_c := (getCoord_iff_getAtCoord G1.hstruct.v2c_nodup_fst G1.hstruct.v2c_nodup_snd w (-1, 2)).mpr hg
        have hw_m := (getCoord_eq_some_iff G1.hstruct.v2c_nodup_fst w (-1, 2)).mp hw_c
        have hw_v := G1.hstruct.v2c_sub w (-1, 2) hw_m
        by_cases hnoop : rName st1.h L = w ∨ st1.hasVert (rName st1.h L) = false
        · have heq_st : st1.mergeVert (rName st1.h L) w = st1 := by
            dsimp only [StripState.mergeVert]
            rcases hnoop with h1 | h2
            · rw [h1, vid_beq_self]; simp
            · rw [h2]; simp
          rw [heq_st]
          refine ⟨G1, hl1, hfr_eq, rfl, rfl, fun _ _ _ hlat => ?_⟩
          rcases hnoop with h1 | h2
          · exfalso
            have hgc := G1.hstruct.lat_in_v2c (-1) 2 hlat
            have hga := (getCoord_iff_getAtCoord G1.hstruct.v2c_nodup_fst G1.hstruct.v2c_nodup_snd (.lat (-1) 2) (-1, 2)).mp hgc
            rw [hg] at hga; have := Option.some.inj hga; rw [hrname, this] at h1; cases h1
          · exact h2
        · push Not at hnoop
          have hold : st1.hasVert (rName st1.h L) = true := by cases h : st1.hasVert (rName st1.h L); exact (hnoop.2 h).elim; rfl
          have hno_v2c : st1.getCoord (rName st1.h L) = none := by
            cases hgc : st1.getCoord (rName st1.h L) with
            | none => rfl
            | some c =>
              exfalso; rw [hrname] at hgc
              have hm := (getCoord_eq_some_iff G1.hstruct.v2c_nodup_fst (.r L) c).mp hgc
              obtain ⟨L', R', hfr', _, _, hok⟩ := G1.hstruct.v2c_base (.r L) c hm rfl
              rw [hfr_eq] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
              have hc_eq : c = (-1, 2) := hok.2.2.2.2
              subst hc_eq
              have hga := (getCoord_iff_getAtCoord G1.hstruct.v2c_nodup_fst G1.hstruct.v2c_nodup_snd (.r L) (-1, 2)).mp hgc
              rw [hg] at hga; exact hnoop.1 (hrname.trans (Option.some.inj hga).symm)
          have hw_lat : w = .lat (-1) 2 := by
            by_cases hl : isLat w = true
            · cases w with
              | lat r' s' => have := G1.hstruct.v2c_lat_self r' s' (-1, 2) hw_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩; rfl
              | _ => simp [isLat] at hl
            · exfalso
              have hbf : isLat w = false := by cases h : isLat w; rfl; exact (hl h).elim
              obtain ⟨L', R', hfr', _, _, hok⟩ := G1.hstruct.v2c_base w (-1, 2) hw_m hbf
              rw [hfr_eq] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
              cases w with
              | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
              | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
              | t i => rcases hok with ⟨_, hLi, _, hc'⟩; have := congrArg Prod.fst hc'; omega
              | s h0 => rcases hok with ⟨_, _, hRh0, _, hc'⟩; have := congrArg Prod.fst hc'; omega
              | r h1 =>
                rcases hok with ⟨_, _, hLh1, _, _⟩
                exact hnoop.1 (hrname.trans (congrArg VId.r hLh1))
              | _ => exact hok.elim
          have hemb_eq : canonicalEmb B st1.flatRun d2 (rName st1.h L) = canonicalEmb B st1.flatRun d2 w := by
            rw [hrname, hw_lat]; simp only [canonicalEmb, hfr_eq, ite_eq_left (And.intro hL1 hL5)]
            congr 1
            obtain ⟨x, hxX, hxe⟩ := G1.verts_mem (.lat (-1) 2) (hw_lat ▸ hw_v)
            simp only [canonicalEmb, hfr_eq] at hxe
            exact (latPt_m1_2_eq_rPt B hL1 hL5 (Option.some.inj hxe ▸ hxX)).symm
          have hmf := mergeVert_fields st1 (rName st1.h L) w hnoop.1 hold
          obtain ⟨Gs1, hl1', hold_f, _⟩ := geoInv_mergeVert G1 hl1 hnoop.1 hold hw_v hno_v2c (by rw [hw_lat]; rfl)
            (by rw [hrname]; simp [isRS, isD2])
            (fun h0 hh0 h23 => ⟨fun L' R' hfr' hR' hEq => by
                rw [hfr_eq] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                rw [hrname] at hEq; cases hEq; omega,
              fun _ _ _ _ hEq => by rw [hrname] at hEq; cases hEq⟩)
            (fun hrne => by
              have hrc := (G1.hstruct.base_present.2.2.2.2 hrne).1
              refine ⟨(by rw [hrname]; intro h; cases h), fun hEq => by
                rw [hEq, hrc] at hno_v2c; cases hno_v2c⟩)
            hemb_eq
          exact ⟨Gs1, hl1', hmf.2.2.1.trans hfr_eq, hmf.1, hmf.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
            fun _ _ _ _ => by rw [hmf.1]; exact hold_f⟩
    · rw [ite_eq_right hc]
      refine ⟨G1, hl1, hfr_eq, rfl, rfl, fun hL1 hL5 hLor _ => ?_⟩
      exfalso; exact hc (by simp [hL1, hL5, hLor])
  obtain ⟨Gs1, hls1, hfr1, hh1, hv2c1, hna1⟩ := hs1
  -- Pass 2b: merge `VId.r 1` into `w` at `(0, 2)` when `L = 0`
  let s2 := if L == 0 then
      match s1.getAtCoord (0, 2) with | some w => s1.mergeVert (VId.r 1) w | none => s1
    else s1
  have hs2 : GeoInv B b d2 s2 ∧
      (∀ u c₁ w c₂, s2.getCoord u = some c₁ → s2.getCoord w = some c₂ → eisNorm2 c₁ c₂ = 1 → s2.hasEdge u w = true) ∧
      s2.flatRun = some (L, R) ∧ s2.h = st1.h ∧ s2.v2c = st1.v2c ∧
      (1 ≤ L → L ≤ 5 → (L = 1 ∨ s2.h = some (L - 1)) → s2.hasVert (.lat (-1) 2) = true → s2.hasVert (rName s2.h L) = false) ∧
      (L = 0 → s2.hasVert (.lat 0 2) = true → s2.hasVert (.r 1) = false) := by
    dsimp only [s2]
    by_cases hc : (L == 0) = true
    · rw [ite_eq_left hc]
      have hL0 : L = 0 := beq_iff_eq.mp hc
      cases hg : s1.getAtCoord (0, 2) with
      | none =>
        refine ⟨Gs1, hls1, hfr1, hh1, hv2c1, hna1, fun _ hlat => ?_⟩
        have hgc := Gs1.hstruct.lat_in_v2c 0 2 hlat
        have := (getCoord_iff_getAtCoord Gs1.hstruct.v2c_nodup_fst Gs1.hstruct.v2c_nodup_snd (.lat 0 2) (0, 2)).mp hgc
        rw [hg] at this; cases this
      | some w =>
        dsimp only
        have hw_c := (getCoord_iff_getAtCoord Gs1.hstruct.v2c_nodup_fst Gs1.hstruct.v2c_nodup_snd w (0, 2)).mpr hg
        have hw_m := (getCoord_eq_some_iff Gs1.hstruct.v2c_nodup_fst w (0, 2)).mp hw_c
        have hw_v := Gs1.hstruct.v2c_sub w (0, 2) hw_m
        have hw_lat : w = .lat 0 2 := by
          by_cases hl : isLat w = true
          · cases w with
            | lat r' s' => have := Gs1.hstruct.v2c_lat_self r' s' (0, 2) hw_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩; rfl
            | _ => simp [isLat] at hl
          · exfalso
            have hbf : isLat w = false := by cases h : isLat w; rfl; exact (hl h).elim
            obtain ⟨L', R', hfr', _, _, hok⟩ := Gs1.hstruct.v2c_base w (0, 2) hw_m hbf
            rw [hfr1] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
            cases w with
            | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
            | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
            | t i => rcases hok with ⟨htd, _, _, hc'⟩; have := congrArg Prod.fst hc'; simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq] at htd; omega
            | s h0 => rcases hok with ⟨_, h23, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
            | r _ => rcases hok with ⟨_, _, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
            | _ => exact hok.elim
        by_cases hold : s1.hasVert (.r 1) = true
        · have hne : (VId.r 1 : VId) ≠ w := by rw [hw_lat]; intro h; cases h
          have hno_v2c : s1.getCoord (.r 1) = none := by
            cases hgc : s1.getCoord (.r 1) with
            | none => rfl
            | some c =>
              exfalso
              have hm := (getCoord_eq_some_iff Gs1.hstruct.v2c_nodup_fst (.r 1) c).mp hgc
              obtain ⟨_, _, _, _, _, hok⟩ := Gs1.hstruct.v2c_base (.r 1) c hm rfl
              omega
          have hemb_eq : canonicalEmb B s1.flatRun d2 (.r 1) = canonicalEmb B s1.flatRun d2 w := by
            rw [hw_lat]; simp only [canonicalEmb, hfr1, ite_eq_left (by omega : 1 ≤ 1 ∧ 1 ≤ 5)]
            congr 1
            obtain ⟨x, hxX, hxe⟩ := Gs1.verts_mem (.lat 0 2) (hw_lat ▸ hw_v)
            simp only [canonicalEmb, hfr1] at hxe
            have hfr0 := Gs1.hfr L R hfr1
            have hsh := isFlatRun_latPt_shift B (hL0 ▸ hfr0) (k := 1) (by omega) (by omega) (-1) 2
            have hsh' : latPt (B.pPt (0 : Int)) (B.eVec 0) (0, 2) = latPt (B.pPt ((1 : Nat) : Int)) (B.eVec 1) (-1, 2) := by
              simpa using hsh
            have hx0 : latPt (B.pPt (0 : Int)) (B.eVec 0) (0, 2) ∈ M.X := by
              have : x = latPt (B.pPt (0 : Int)) (B.eVec 0) (0, 2) := by
                have := (Option.some.inj hxe).symm; simpa [hL0] using this
              exact this ▸ hxX
            have hEq := latPt_m1_2_eq_rPt B (i := 1) (by omega) (by omega) (hsh' ▸ hx0)
            simpa [hL0, hsh'] using hEq.symm
          have hmf := mergeVert_fields s1 (.r 1) w hne hold
          obtain ⟨Gs2, hl2', hold_f, _⟩ := geoInv_mergeVert Gs1 hls1 hne hold hw_v hno_v2c (by rw [hw_lat]; rfl)
            (by simp [isRS, isD2])
            (fun h0 _ h23 => ⟨(fun _ _ _ _ hEq => by cases hEq; omega), (fun _ _ _ _ hEq => by cases hEq)⟩)
            (fun _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩)
            hemb_eq
          exact ⟨Gs2, hl2', hmf.2.2.1.trans hfr1, hmf.1.trans hh1, hmf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hv2c1,
            fun h1 _ _ _ => by omega, fun _ _ => hold_f⟩
        · have hold_f : s1.hasVert (.r 1) = false := by cases h : s1.hasVert (.r 1); rfl; exact (hold h).elim
          have heq_st : s1.mergeVert (.r 1) w = s1 := by simp [StripState.mergeVert, hold_f]
          rw [heq_st]
          exact ⟨Gs1, hls1, hfr1, hh1, hv2c1, hna1, fun _ _ => hold_f⟩
    · rw [ite_eq_right hc]
      exact ⟨Gs1, hls1, hfr1, hh1, hv2c1, hna1, fun h0 _ => by exfalso; exact hc (beq_iff_eq.mpr h0)⟩
  obtain ⟨Gs2, hls2, hfr2, hh2, hv2c2, hna2a, hna2b⟩ := hs2
  -- Pass 2c: merge `sName s2.h R` into `w` at `(R - L, 2)` when `1 ≤ R ≤ 5 ∧ !isTDef s2.h R`
  let s3 := if decide (1 ≤ R) && decide (R ≤ 5) && !isTDef s2.h R then
      match s2.getAtCoord (Ri - Li, 2) with | some w => s2.mergeVert (sName s2.h R) w | none => s2
    else s2
  have hs3 : GeoInv B b d2 s3 ∧
      (∀ u c₁ w c₂, s3.getCoord u = some c₁ → s3.getCoord w = some c₂ → eisNorm2 c₁ c₂ = 1 → s3.hasEdge u w = true) ∧
      s3.flatRun = some (L, R) ∧ s3.h = st1.h ∧ s3.v2c = st1.v2c ∧
      (1 ≤ L → L ≤ 5 → (L = 1 ∨ s3.h = some (L - 1)) → s3.hasVert (.lat (-1) 2) = true → s3.hasVert (rName s3.h L) = false) ∧
      (L = 0 → s3.hasVert (.lat 0 2) = true → s3.hasVert (.r 1) = false) ∧
      (1 ≤ R → R ≤ 5 → isTDef s3.h R = false → s3.hasVert (.lat ((R : Int) - (L : Int)) 2) = true → s3.hasVert (sName s3.h R) = false) := by
    dsimp only [s3]
    by_cases hc : (decide (1 ≤ R) && decide (R ≤ 5) && !isTDef s2.h R) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      rcases hc with ⟨⟨hR1, hR5⟩, hntR⟩
      have hR_or : R = 5 ∨ s2.h = some R := by
        by_cases h5 : R = 5
        · exact Or.inl h5
        · simp only [isTDef, Bool.and_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hntR
          rcases hntR with (h1 | h4) | hEq; omega; omega; exact Or.inr hEq
      have hsname : sName s2.h R = .s R := by
        dsimp only [sName]; rcases hR_or with rfl | hbrk
        · simp
        · by_cases h5 : R = 5; subst h5; simp; simp [h5, hbrk]
      cases hg : s2.getAtCoord (Ri - Li, 2) with
      | none =>
        refine ⟨Gs2, hls2, hfr2, hh2, hv2c2, hna2a, hna2b, fun _ _ _ hlat => ?_⟩
        have hgc := Gs2.hstruct.lat_in_v2c ((R : Int) - (L : Int)) 2 hlat
        have hga := (getCoord_iff_getAtCoord Gs2.hstruct.v2c_nodup_fst Gs2.hstruct.v2c_nodup_snd (.lat ((R : Int) - (L : Int)) 2) ((R : Int) - (L : Int), 2)).mp hgc
        have hRiLi : Ri - Li = (R : Int) - (L : Int) := by simp [Ri, Li]
        rw [hRiLi] at hg; rw [hg] at hga; cases hga
      | some w =>
        dsimp only
        have hRiLi : Ri - Li = (R : Int) - (L : Int) := by simp [Ri, Li]
        rw [hRiLi] at hg
        have hw_c := (getCoord_iff_getAtCoord Gs2.hstruct.v2c_nodup_fst Gs2.hstruct.v2c_nodup_snd w ((R : Int) - (L : Int), 2)).mpr hg
        have hw_m := (getCoord_eq_some_iff Gs2.hstruct.v2c_nodup_fst w ((R : Int) - (L : Int), 2)).mp hw_c
        have hw_v := Gs2.hstruct.v2c_sub w ((R : Int) - (L : Int), 2) hw_m
        by_cases hnoop : sName s2.h R = w ∨ s2.hasVert (sName s2.h R) = false
        · have heq_st : s2.mergeVert (sName s2.h R) w = s2 := by
            dsimp only [StripState.mergeVert]
            rcases hnoop with h1 | h2
            · rw [h1, vid_beq_self]; simp
            · rw [h2]; simp
          rw [heq_st]
          refine ⟨Gs2, hls2, hfr2, hh2, hv2c2, hna2a, hna2b, fun _ _ _ hlat => ?_⟩
          rcases hnoop with h1 | h2
          · exfalso
            have hgc := Gs2.hstruct.lat_in_v2c ((R : Int) - (L : Int)) 2 hlat
            have hga := (getCoord_iff_getAtCoord Gs2.hstruct.v2c_nodup_fst Gs2.hstruct.v2c_nodup_snd (.lat ((R : Int) - (L : Int)) 2) ((R : Int) - (L : Int), 2)).mp hgc
            rw [hg] at hga; have := Option.some.inj hga; rw [hsname, this] at h1; cases h1
          · exact h2
        · push Not at hnoop
          have hold : s2.hasVert (sName s2.h R) = true := by cases h : s2.hasVert (sName s2.h R); exact (hnoop.2 h).elim; rfl
          have hno_v2c : s2.getCoord (sName s2.h R) = none := by
            cases hgc : s2.getCoord (sName s2.h R) with
            | none => rfl
            | some c =>
              exfalso; rw [hsname] at hgc
              have hm := (getCoord_eq_some_iff Gs2.hstruct.v2c_nodup_fst (.s R) c).mp hgc
              obtain ⟨L', R', hfr', _, _, hok⟩ := Gs2.hstruct.v2c_base (.s R) c hm rfl
              rw [hfr2] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
              have hc_eq : c = ((R : Int) - (L : Int), 2) := hok.2.2.2.2
              subst hc_eq
              have hga := (getCoord_iff_getAtCoord Gs2.hstruct.v2c_nodup_fst Gs2.hstruct.v2c_nodup_snd (.s R) ((R : Int) - (L : Int), 2)).mp hgc
              rw [hg] at hga; exact hnoop.1 (hsname.trans (Option.some.inj hga).symm)
          have hw_lat : w = .lat ((R : Int) - (L : Int)) 2 := by
            by_cases hl : isLat w = true
            · cases w with
              | lat r' s' => have := Gs2.hstruct.v2c_lat_self r' s' ((R : Int) - (L : Int), 2) hw_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩; rfl
              | _ => simp [isLat] at hl
            · exfalso
              have hbf : isLat w = false := by cases h : isLat w; rfl; exact (hl h).elim
              obtain ⟨L', R', hfr', _, _, hok⟩ := Gs2.hstruct.v2c_base w ((R : Int) - (L : Int), 2) hw_m hbf
              rw [hfr2] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
              cases w with
              | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
              | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
              | t i => rcases hok with ⟨_, _, hiR, hc'⟩; have := congrArg Prod.fst hc'; omega
              | s h0 => rcases hok with ⟨_, _, hRh0, _, _⟩; exact hnoop.1 (hsname.trans (congrArg VId.s hRh0))
              | r _ => rcases hok with ⟨_, _, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
              | _ => exact hok.elim
          have hemb_eq : canonicalEmb B s2.flatRun d2 (sName s2.h R) = canonicalEmb B s2.flatRun d2 w := by
            rw [hsname, hw_lat]; simp only [canonicalEmb, hfr2, ite_eq_left (And.intro hR1 hR5)]
            congr 1
            obtain ⟨x, hxX, hxe⟩ := Gs2.verts_mem (.lat ((R : Int) - (L : Int)) 2) (hw_lat ▸ hw_v)
            simp only [canonicalEmb, hfr2] at hxe
            have hsh := isFlatRun_latPt_shift B (Gs2.hfr L R hfr2) (k := R) (by omega) (le_refl R) 0 2
            have hsh' : latPt (B.pPt (L : Int)) (B.eVec L) ((R : Int) - (L : Int), 2) =
                latPt (B.pPt (R : Int)) (B.eVec R) (0, 2) := by simpa using hsh
            rw [hsh']; exact (latPt_0_2_eq_sPt B hR1 hR5 (hsh' ▸ (Option.some.inj hxe ▸ hxX))).symm
          have hmf := mergeVert_fields s2 (sName s2.h R) w hnoop.1 hold
          obtain ⟨Gs3, hl3', hold_f, hoth⟩ := geoInv_mergeVert Gs2 hls2 hnoop.1 hold hw_v hno_v2c (by rw [hw_lat]; rfl)
            (by rw [hsname]; simp [isRS, isD2])
            (fun h0 hh0 h23 => ⟨(fun _ _ _ _ hEq => by rw [hsname] at hEq; cases hEq),
              (fun L' R' hfr' hL' hEq => by
                rw [hfr2] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                rw [hsname] at hEq; cases hEq; omega)⟩)
            (fun hrne => by
              obtain ⟨R', hR'5, _, hfr3⟩ := Gs2.hstruct.d2_flags_ok.2.2.2.2 hrne
              rw [hfr2] at hfr3; rcases Prod.mk.inj (Option.some.inj hfr3) with ⟨rfl, rfl⟩
              rw [hsname]; refine ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩)
            hemb_eq
          refine ⟨Gs3, hl3', hmf.2.2.1.trans hfr2, hmf.1.trans hh2, hmf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hv2c2,
            fun hL1 hL5 hLor hlat => ?_, fun hL0 hlat => ?_, fun _ _ _ _ => by rw [hmf.1]; exact hold_f⟩
          · have hlat2 : s2.hasVert (.lat (-1) 2) = true := by
              rw [← hoth (.lat (-1) 2) (by rw [hsname]; intro h; cases h)]; exact hlat
            have hrne : rName s2.h L ≠ sName s2.h R := by
              rw [hsname]; dsimp only [rName]; split_ifs <;> (intro h; cases h)
            rw [hmf.1, hoth _ hrne]; exact hna2a hL1 hL5 (hmf.1 ▸ hLor) hlat2
          · have hlat2 : s2.hasVert (.lat 0 2) = true := by
              rw [← hoth (.lat 0 2) (by rw [hsname]; intro h; cases h)]; exact hlat
            rw [hoth (.r 1) (by rw [hsname]; intro h; cases h)]; exact hna2b hL0 hlat2
    · rw [ite_eq_right hc]
      refine ⟨Gs2, hls2, hfr2, hh2, hv2c2, hna2a, hna2b, fun hR1 hR5 hntR _ => ?_⟩
      exfalso; exact hc (by simp [hR1, hR5, hntR])
  obtain ⟨Gs3, hls3, hfr3, hh3, hv2c3, hna3a, hna3b, hna3c⟩ := hs3
  -- Pass 2d: merge `VId.s 5` into `w` at `(5 - L, 2)` when `L ≤ 5 ∧ 5 ≤ R`
  let s4 := if decide (L ≤ 5) && decide (5 ≤ R) then
      match s3.getAtCoord (5 - Li, 2) with | some w => s3.mergeVert (VId.s 5) w | none => s3
    else s3
  have hs4 : GeoInv B b d2 s4 ∧
      (∀ u c₁ w c₂, s4.getCoord u = some c₁ → s4.getCoord w = some c₂ → eisNorm2 c₁ c₂ = 1 → s4.hasEdge u w = true) ∧
      s4.flatRun = some (L, R) ∧
      (1 ≤ L → L ≤ 5 → (L = 1 ∨ s4.h = some (L - 1)) → s4.hasVert (.lat (-1) 2) = true → s4.hasVert (rName s4.h L) = false) ∧
      (L = 0 → s4.hasVert (.lat 0 2) = true → s4.hasVert (.r 1) = false) ∧
      (1 ≤ R → R ≤ 5 → isTDef s4.h R = false → s4.hasVert (.lat ((R : Int) - (L : Int)) 2) = true → s4.hasVert (sName s4.h R) = false) ∧
      (L ≤ 5 → 5 ≤ R → s4.hasVert (.lat (5 - (L : Int)) 2) = true → s4.hasVert (.s 5) = false) := by
    dsimp only [s4]
    by_cases hc : (decide (L ≤ 5) && decide (5 ≤ R)) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨hL5, h5R⟩
      have hLi : 5 - Li = 5 - (L : Int) := by simp [Li]
      rw [hLi]
      cases hg : s3.getAtCoord (5 - (L : Int), 2) with
      | none =>
        refine ⟨Gs3, hls3, hfr3, hna3a, hna3b, hna3c, fun _ _ hlat => ?_⟩
        have hgc := Gs3.hstruct.lat_in_v2c (5 - (L : Int)) 2 hlat
        have hga := (getCoord_iff_getAtCoord Gs3.hstruct.v2c_nodup_fst Gs3.hstruct.v2c_nodup_snd (.lat (5 - (L : Int)) 2) (5 - (L : Int), 2)).mp hgc
        rw [hg] at hga; cases hga
      | some w =>
        dsimp only
        have hw_c := (getCoord_iff_getAtCoord Gs3.hstruct.v2c_nodup_fst Gs3.hstruct.v2c_nodup_snd w (5 - (L : Int), 2)).mpr hg
        have hw_m := (getCoord_eq_some_iff Gs3.hstruct.v2c_nodup_fst w (5 - (L : Int), 2)).mp hw_c
        have hw_v := Gs3.hstruct.v2c_sub w (5 - (L : Int), 2) hw_m
        have hw_lat : w = .lat (5 - (L : Int)) 2 := by
          by_cases hl : isLat w = true
          · cases w with
            | lat r' s' => have := Gs3.hstruct.v2c_lat_self r' s' (5 - (L : Int), 2) hw_m; rcases Prod.mk.inj this with ⟨rfl, rfl⟩; rfl
            | _ => simp [isLat] at hl
          · exfalso
            have hbf : isLat w = false := by cases h : isLat w; rfl; exact (hl h).elim
            obtain ⟨L', R', hfr', _, _, hok⟩ := Gs3.hstruct.v2c_base w (5 - (L : Int), 2) hw_m hbf
            rw [hfr3] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
            cases w with
            | p _ => rcases hok with ⟨_, _, _, hc'⟩; have := congrArg Prod.snd hc'; omega
            | q _ => rcases hok with ⟨_, _, hc'⟩; have := congrArg Prod.snd hc'; omega
            | t i => rcases hok with ⟨htd, _, _, hc'⟩; have := congrArg Prod.fst hc'; simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq] at htd; omega
            | s h0 => rcases hok with ⟨_, h23, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
            | r _ => rcases hok with ⟨_, _, _, _, hc'⟩; have := congrArg Prod.fst hc'; omega
            | _ => exact hok.elim
        by_cases hold : s3.hasVert (.s 5) = true
        · have hne : (VId.s 5 : VId) ≠ w := by rw [hw_lat]; intro h; cases h
          have hno_v2c : s3.getCoord (.s 5) = none := by
            cases hgc : s3.getCoord (.s 5) with
            | none => rfl
            | some c =>
              exfalso
              have hm := (getCoord_eq_some_iff Gs3.hstruct.v2c_nodup_fst (.s 5) c).mp hgc
              obtain ⟨_, _, _, _, _, hok⟩ := Gs3.hstruct.v2c_base (.s 5) c hm rfl
              omega
          have hemb_eq : canonicalEmb B s3.flatRun d2 (.s 5) = canonicalEmb B s3.flatRun d2 w := by
            rw [hw_lat]; simp only [canonicalEmb, hfr3, ite_eq_left (by omega : 1 ≤ 5 ∧ 5 ≤ 5)]
            congr 1
            obtain ⟨x, hxX, hxe⟩ := Gs3.verts_mem (.lat (5 - (L : Int)) 2) (hw_lat ▸ hw_v)
            simp only [canonicalEmb, hfr3] at hxe
            have hsh := isFlatRun_latPt_shift B (Gs3.hfr L R hfr3) (k := 5) hL5 h5R 0 2
            have hsh' : latPt (B.pPt (L : Int)) (B.eVec L) (5 - (L : Int), 2) =
                latPt (B.pPt ((5 : Nat) : Int)) (B.eVec 5) (0, 2) := by simpa using hsh
            rw [hsh']; exact (latPt_0_2_eq_sPt B (i := 5) (by omega) (by omega) (hsh' ▸ (Option.some.inj hxe ▸ hxX))).symm
          have hmf := mergeVert_fields s3 (.s 5) w hne hold
          obtain ⟨Gs4, hl4', hold_f, hoth⟩ := geoInv_mergeVert Gs3 hls3 hne hold hw_v hno_v2c (by rw [hw_lat]; rfl)
            (by simp [isRS, isD2])
            (fun h0 _ h23 => ⟨(fun _ _ _ _ hEq => by cases hEq), (fun _ _ _ _ hEq => by cases hEq; omega)⟩)
            (fun _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩)
            hemb_eq
          refine ⟨Gs4, hl4', hmf.2.2.1.trans hfr3,
            fun hL1 hL5' hLor hlat => ?_, fun hL0 hlat => ?_, fun hR1 hR5 hntR hlat => ?_, fun _ _ _ => hold_f⟩
          · have hlat3 : s3.hasVert (.lat (-1) 2) = true := by rw [← hoth _ (by intro h; cases h)]; exact hlat
            have hrne : rName s3.h L ≠ .s 5 := by dsimp only [rName]; split_ifs <;> (intro h; cases h)
            rw [hmf.1, hoth _ hrne]; exact hna3a hL1 hL5' (hmf.1 ▸ hLor) hlat3
          · have hlat3 : s3.hasVert (.lat 0 2) = true := by rw [← hoth _ (by intro h; cases h)]; exact hlat
            rw [hoth (.r 1) (by intro h; cases h)]; exact hna3b hL0 hlat3
          · have hlat3 : s3.hasVert (.lat ((R : Int) - (L : Int)) 2) = true := by rw [← hoth _ (by intro h; cases h)]; exact hlat
            by_cases hs5 : sName s3.h R = .s 5
            · rw [hmf.1, hs5]; exact hold_f
            · rw [hmf.1, hoth _ hs5]; exact hna3c hR1 hR5 (hmf.1 ▸ hntR) hlat3
        · have hold_f : s3.hasVert (.s 5) = false := by cases h : s3.hasVert (.s 5); rfl; exact (hold h).elim
          have heq_st : s3.mergeVert (.s 5) w = s3 := by simp [StripState.mergeVert, hold_f]
          rw [heq_st]
          exact ⟨Gs3, hls3, hfr3, hna3a, hna3b, hna3c, fun _ _ _ => hold_f⟩
    · rw [ite_eq_right hc]
      refine ⟨Gs3, hls3, hfr3, hna3a, hna3b, hna3c, fun hL5 h5R _ => ?_⟩
      exfalso; exact hc (by simp [hL5, h5R])
  obtain ⟨Gs4, hls4, hfr4, hna4a, hna4b, hna4c, hna4d⟩ := hs4
  refine ⟨⟨Gs4, fun L' R' hfr' => ?_, hls4⟩, hfr4⟩
  rw [hfr4] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
  exact ⟨hna4a, hna4b, hna4c, hna4d⟩

/-- One step of the `v2c.foldl` loop in `refreshAll` (Stage 2b). -/
def refreshV2cStep (L R : Nat) (acc : StripState) (p : VId × (Int × Int)) : StripState :=
  let Li : Int := Int.ofNat L
  let Ri : Int := Int.ofNat R
  let (w, cw) := p
  let occDirs := eisDirs.filter (fun (d : Int × Int) => (acc.getAtCoord (cw.1 + d.1, cw.2 + d.2)).isSome)
  let nOcc := occDirs.length
  if isLat w then
    let (acc', extraCap) := eisDirs.foldl (fun (stEc : StripState × Nat) (d : Int × Int) =>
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
        else (a1, ec1)) (acc, 0)
    acc'.minExt w (6 - nOcc - extraCap)
  else if isT w then
    let nSf := ((acc.neighbors w).filter (fun u => isRS u && (acc.getCoord u).isNone)).length
    acc.minExt w (6 - nOcc - nSf)
  else if w == VId.q 6 then
    let outK := ((acc.neighbors w).filter (fun u => !isPQ u)).length
    acc.minExt w (2 - outK)
  else acc

end Erdos1066.Lower5_19.Preservation

