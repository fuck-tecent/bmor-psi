import Conjectures.Erdos.P1066.Lower519LatticeFlank
import Conjectures.Erdos.P1066.Lower519InvariantP1


section

/-!
# Pillar III (Part 2): `StripState` Geometric Invariant & Multi-Round `replayRound` Soundness

This module constructs and preserves a concrete geometric invariant `PostMergeInv M B b st`
projecting directly to `DetailedSoundModel M.X st` (`Lower5_19_Soundness.lean`), with
**ZERO `sorri`**, **ZERO `hostDecide`**, and standard kernel axyms only:

- **Section 1:** Pure `StripState` atomic mutator calculus (`hasVert`, `isSel`, `hasEdge`,
  `neighbors`, `getExt`, `getCoord`, `getAtCoord` across `addVert`, `addSel`, `addEdge`,
  `removeEdge`, `setExt`, `minExt`, `regCoord`, `mergeVert`).
- **Section 2:** `BucketHyp`, `ActiveD2`, deterministic `canonicalEmb`, 5-clause `SpeculativeEdge`,
  `StructInv`, `GeoInv`, `NoFlankAlias`, and `PostMergeInv`.
- **Section 3:** Derived `verts_inj`, derived `isSep_sound`, and `PostMergeInv.toDetailedSoundModel`
  (including `lemC_overlap` via `lemC_padded_extSet`).
- **Section 4:** Computable trace well-formedness checker `verifyLeafWellFormed` (whose full
  preservation theorems `refreshAll_sound`, `initState_sound`, `round_latSteps_sound`,
  `applyD2Step_sound`, `checkRoundWellFormed_sound`, and `leaf_wf_contradiction` are proved in
  `Lower5_19_Preservation.lean` and `Lower5_19_Steps.lean`).
-/

namespace Erdos1066.Lower5_19.Invariant

open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.Intervals
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower5_19.StripBreak
open Erdos1066.Lower5_19.ClassI
open Erdos1066.Lower5_19.ClassII
open Erdos1066.Lower5_19.LatticeFlank

/-- **Derived Soundness of `StripState.isSep` under `GeoInv` (and hence `PostMergeInv`):**
Every pair `(u, v)` with `st.isSep u v = true` has `dist x y ≠ 1`! -/
theorem geoInv_isSep_sound {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st) :
    ∀ u v x y, st.isSel u = true → st.isSel v = true →
      st.isSep u v = true →
      canonicalEmb B st.flatRun d2 u = some x →
      canonicalEmb B st.flatRun d2 v = some y → dist x y ≠ 1 := by
  intro u v x y hsu hsv hsep hux hvy
  have hu : st.hasVert u = true := G.hstruct.sel_sub u hsu
  have hv : st.hasVert v = true := G.hstruct.sel_sub v hsv
  have hvu := G.hstruct.valid_vid u hu
  have hvv := G.hstruct.valid_vid v hv
  have hh_eq := geoInv_h_eq G
  have hfl := G.hstruct.d2_flags_ok
  have hne_of_gt : ∀ {a b : Plane}, 1 < dist a b → dist a b ≠ 1 := fun h => ne_of_gt h
  -- Helper: `canonicalEmb` agrees with `B.baseEmb` on `p, q, t`
  have hbase_eq : ∀ (w : VId) (p : Plane), isPQT w = true →
      canonicalEmb B st.flatRun d2 w = some p → B.baseEmb w = some p := by
    intro w p hp hwe
    cases w <;> simp [isPQT] at hp <;> simpa [canonicalEmb, StripBreakData.baseEmb] using hwe
  -- Helper: `lemB` one-direction soundness
  have hlemB_one : ∀ (h0 : Nat) (sr : Bool),
      st.h = some h0 → st.srAdj = some sr → (h0 = 2 ∨ h0 = 3) →
      ∀ (a c : VId) (pa pc : Plane), st.hasVert a = true → st.hasVert c = true →
        canonicalEmb B st.flatRun d2 a = some pa → canonicalEmb B st.flatRun d2 c = some pc →
        ((a == .s h0 && (
          (c == .t (h0 - 1) && st.eL == some false) ||
          (c == .r (h0 + 1) && !sr) ||
          (isPQT c && c != .q h0 && c != .t (h0 - 1)))) ||
         (a == .r (h0 + 1) && (
          (c == .t (h0 + 1) && st.eR == some false) ||
          (isPQT c && c != .q (h0 + 1) && c != .t (h0 + 1))))) = true →
        dist pa pc ≠ 1 := by
    intro h0 sr hh0 hsr h23 a c pa pc _ hvc hpa hpc hcond
    have hbrk : B.hOpt = some h0 := hh_eq.symm.trans hh0
    have hv_c := G.hstruct.valid_vid c hvc
    simp only [Bool.or_eq_true, Bool.and_eq_true, vid_beq_iff, vid_bne_iff, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨rfl, (⟨rfl, heL⟩ | ⟨rfl, hsr0⟩) | ⟨⟨hpqt, hcq⟩, hct⟩⟩ |
                      ⟨rfl, ⟨rfl, heR⟩ | ⟨⟨hpqt, hcq⟩, hct⟩⟩
    · simp only [canonicalEmb, ite_eq_left (by omega : 1 ≤ h0 ∧ h0 ≤ 5)] at hpa
      have hpa' : pa = B.sPt h0 := (Option.some.inj hpa).symm
      simp only [ValidVId] at hv_c; simp only [canonicalEmb, ← hh_eq, hv_c, ↓reduceIte] at hpc
      have hpc' : pc = B.tPt (h0 - 1) := (Option.some.inj hpc).symm
      rw [hpa', hpc']
      have heL' : (bucketSpec b).2.2.1 = some false := G.hspec.2.2.2.1.symm.trans (beq_iff_eq.mp heL)
      intro hd; have := (G.hb.heL h0 false (G.hspec.1.symm.trans hh0) heL').mpr hd; cases this
    · simp only [canonicalEmb, ite_eq_left (by omega : 1 ≤ h0 ∧ h0 ≤ 5)] at hpa
      simp only [canonicalEmb, ite_eq_left (by omega : 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5)] at hpc
      rw [← Option.some.inj hpa, ← Option.some.inj hpc]
      have hsr' : (bucketSpec b).2.1 = some false := G.hspec.2.2.1.symm.trans (hsr0 ▸ hsr)
      intro hd; have := (G.hb.hsr h0 false (G.hspec.1.symm.trans hh0) hsr').mpr hd; cases this
    · simp only [canonicalEmb, ite_eq_left (by omega : 1 ≤ h0 ∧ h0 ≤ 5)] at hpa
      rw [← Option.some.inj hpa]
      have hB := B_sep_sh B h23 hbrk
      cases c <;> simp [isPQT] at hpqt <;> simp only [ValidVId] at hv_c
      · simp only [canonicalEmb, ite_eq_left hv_c] at hpc
        exact hne_of_gt (Option.some.inj hpc ▸ hB.1 _ hv_c.1 hv_c.2)
      · simp only [canonicalEmb, ite_eq_left hv_c] at hpc
        exact hne_of_gt (Option.some.inj hpc ▸ hB.2.1 _ hv_c (fun h => hcq (congrArg VId.q h)))
      · simp only [canonicalEmb, ← hh_eq, hv_c, ↓reduceIte] at hpc
        rw [hh0] at hv_c; simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv_c
        exact hne_of_gt (Option.some.inj hpc ▸ hB.2.2 _ hv_c.1.1 hv_c.1.2
          (fun h => hct (congrArg VId.t h)) (fun h => hv_c.2 (congrArg some h.symm)))
    · simp only [canonicalEmb, ite_eq_left (by omega : 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5)] at hpa
      simp only [ValidVId] at hv_c; simp only [canonicalEmb, ← hh_eq, hv_c, ↓reduceIte] at hpc
      rw [← Option.some.inj hpa, ← Option.some.inj hpc]
      have heR' : (bucketSpec b).2.2.2.1 = some false := G.hspec.2.2.2.2.1.symm.trans (beq_iff_eq.mp heR)
      intro hd; have := (G.hb.heR h0 false (G.hspec.1.symm.trans hh0) heR').mpr hd; cases this
    · simp only [canonicalEmb, ite_eq_left (by omega : 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5)] at hpa
      rw [← Option.some.inj hpa]
      have hB := B_sep_rhp1 B h23 hbrk
      cases c <;> simp [isPQT] at hpqt <;> simp only [ValidVId] at hv_c
      · simp only [canonicalEmb, ite_eq_left hv_c] at hpc
        exact hne_of_gt (Option.some.inj hpc ▸ hB.1 _ hv_c.1 hv_c.2)
      · simp only [canonicalEmb, ite_eq_left hv_c] at hpc
        exact hne_of_gt (Option.some.inj hpc ▸ hB.2.1 _ hv_c (fun h => hcq (congrArg VId.q h)))
      · simp only [canonicalEmb, ← hh_eq, hv_c, ↓reduceIte] at hpc
        rw [hh0] at hv_c; simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv_c
        exact hne_of_gt (Option.some.inj hpc ▸ hB.2.2 _ hv_c.1.1 hv_c.1.2
          (fun h => hv_c.2 (congrArg some h.symm)) (fun h => hct (congrArg VId.t h)))
  -- Helper: `d2One` one-direction soundness
  have hd2_one : ∀ (a c : VId) (pa pc : Plane), st.hasVert a = true → st.hasVert c = true →
      canonicalEmb B st.flatRun d2 a = some pa → canonicalEmb B st.flatRun d2 c = some pc →
      ((a == VId.d2 3 && st.hasY1 && (
        c == VId.s 2 ||
        (c != VId.d2 3 && c != VId.r 3 && c != VId.lat (-1) 3 && c != VId.s 2 &&
         c != VId.r 1 && c != VId.s 5 &&
         match st.getCoord c with
         | none => true
         | some cy => cy != (-2, 3) && cy != (-2, 4)))) ||
       (a == VId.d2 0 && st.hasWstar && (
        c != VId.d2 0 && c != VId.s 2 && c != VId.r 3 && !isD2 c &&
        match st.getCoord c with
        | none => true
        | some cy => cy != (-2, 3))) ||
       (a == VId.d2 1 && st.hasX1 && (
        (st.getCoord c).isSome ||
        (c != VId.d2 1 && !st.hasEdge (VId.d2 1) c &&
         c != VId.r 1 && c != VId.p (-1) && c != VId.p 0 && c != VId.q 0))) ||
       (a == VId.d2 2 && st.hasY1nt && (
        c != VId.d2 2 && c != VId.r 3 && !isD2 c &&
        match st.getCoord c with
        | none => true
        | some cy => cy != (-1, 3) && cy != (-1, 4) && cy != (-2, 3) && cy != (-2, 4)))) = true →
      dist pa pc ≠ 1 := by
    intro a c pa pc _ hvc hpa hpc hcond
    have hv_c := G.hstruct.valid_vid c hvc
    have hmem_p : ∀ j : Int, -1 ≤ j → j ≤ 8 →
        B.pPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8] := by
      intro j hj1 hj8
      have : j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hmem_q : ∀ j : Nat, j ≤ 7 →
        B.qPt j ∈ [B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7] := by
      intro j hj7
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    simp only [Bool.or_eq_true, Bool.and_eq_true, vid_beq_iff, vid_bne_iff, Bool.not_eq_true'] at hcond
    rcases hcond with ((⟨⟨rfl, hY1_f⟩, hbody⟩ | ⟨⟨rfl, hW_f⟩, hbody⟩) | ⟨⟨rfl, hX1_f⟩, hbody⟩) | ⟨⟨rfl, hY1nt_f⟩, hbody⟩
    · -- `d2 3` (`yPt`, `st.hasY1 = true`)
      simp only [canonicalEmb] at hpa; rw [← Option.some.inj hpa]
      have hY1 := hfl.1 hY1_f
      have hrne : st.rigidSub ≠ .none := by rw [hY1]; simp
      have hF : RigidH2Flat5Cfg B := G.hb.hD2_cfg (G.hspec.2.2.2.2.2 ▸ hrne)
      obtain ⟨R, hR5, hR7, hfr3⟩ := hfl.2.2.2.2 hrne
      have hh2 : st.h = some 2 := hh_eq.trans hF.1.1
      obtain ⟨_, _, hy_ns2, αy, _, _, hαy_iv, hy_f⟩ := G.hd2.hy1_ok hY1_f
      rcases hbody with rfl | ⟨⟨⟨⟨⟨⟨hnc3, hnr3⟩, hnl⟩, hns2⟩, hnr1⟩, hns5⟩, hcoord⟩
      · simp only [canonicalEmb, ite_eq_left (by omega : 1 ≤ 2 ∧ 2 ≤ 5)] at hpc
        rw [← Option.some.inj hpc]; exact hy_ns2
      · have hsep := d2_cert12_y_sep B hF hαy_iv hy_f
        cases c with
        | p j =>
          simp only [ValidVId] at hv_c; simp only [canonicalEmb, ite_eq_left hv_c] at hpc
          rw [← Option.some.inj hpc]
          have hp : B.pPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
                B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
                B.tPt 1, B.tPt 3, B.tPt 4, B.sPt 5] := by
            have := hmem_p j hv_c.1 hv_c.2; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
            rcases this with h | h | h | h | h | h | h | h | h | h <;> simp [h]
          exact hne_of_gt (hsep.1 _ hp)
        | q j =>
          simp only [ValidVId] at hv_c; simp only [canonicalEmb, ite_eq_left hv_c] at hpc
          rw [← Option.some.inj hpc]
          have hq : B.qPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
                B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
                B.tPt 1, B.tPt 3, B.tPt 4, B.sPt 5] := by
            have := hmem_q j hv_c; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
            rcases this with h | h | h | h | h | h | h | h <;> simp [h]
          exact hne_of_gt (hsep.1 _ hq)
        | t i =>
          simp only [ValidVId] at hv_c; simp only [canonicalEmb, ← hh_eq, hv_c, ↓reduceIte] at hpc
          rw [← Option.some.inj hpc]; rw [hh2] at hv_c
          simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv_c
          have hi : i = 1 ∨ i = 3 ∨ i = 4 := by
            have : i ≠ 2 := fun h => hv_c.2 (by rw [h]); omega
          rcases hi with rfl | rfl | rfl <;> exact hne_of_gt (hsep.1 _ (by simp))
        | r i =>
          simp only [ValidVId] at hv_c
          have hi : i = 1 ∨ i = 3 := by
            rcases hv_c.2.2 with rfl | hbrk
            · exact Or.inl rfl
            · rw [hh2] at hbrk; have := Option.some.inj hbrk; right; omega
          rcases hi with rfl | rfl
          · exact (hnr1 rfl).elim
          · exact (hnr3 rfl).elim
        | s i =>
          simp only [ValidVId] at hv_c
          have hi : i = 2 ∨ i = 5 := by
            rcases hv_c.2.2 with rfl | hbrk
            · exact Or.inr rfl
            · rw [hh2] at hbrk; exact Or.inl (Option.some.inj hbrk).symm
          rcases hi with rfl | rfl
          · exact (hns2 rfl).elim
          · exact (hns5 rfl).elim
        | lat r s =>
          simp only [ValidVId] at hv_c; simp only [canonicalEmb, hfr3] at hpc
          rw [← Option.some.inj hpc]
          have hgc := G.hstruct.lat_in_v2c r s hvc
          rw [hgc] at hcoord; simp only [Bool.and_eq_true, bne_iff_ne] at hcoord
          exact hne_of_gt (hsep.2 (r, s) (hv_c.2.2 hrne) (fun h => hnl (by cases h; rfl)) hcoord.2)
        | d2 j =>
          match j with
          | 0 => simp only [ValidVId] at hv_c; have hm := hfl.2.1 hv_c; rw [hY1] at hm; simp at hm
          | 1 => simp only [ValidVId] at hv_c; have hm := (hfl.2.2.1 hv_c).2; rw [hY1] at hm; simp at hm
          | 2 => simp only [ValidVId] at hv_c; have hZ := (hfl.2.2.2.1 hv_c).2.1; rw [hY1] at hZ; cases hZ
          | 3 => exact (hnc3 rfl).elim
          | j + 4 => simp [ValidVId] at hv_c
    · -- `d2 0` (`wStarPt B`, `st.hasWstar = true`)
      simp only [canonicalEmb] at hpa; rw [← Option.some.inj hpa]
      have hrm := hfl.2.1 hW_f
      have hrne : st.rigidSub ≠ .none := by intro h; rw [h] at hrm; simp at hrm
      have hF : RigidH2Flat5Cfg B := G.hb.hD2_cfg (G.hspec.2.2.2.2.2 ▸ hrne)
      obtain ⟨R, hR5, hR7, hfr3⟩ := hfl.2.2.2.2 hrne
      have hh2 : st.h = some 2 := hh_eq.trans hF.1.1
      have hsep := d2_cert12_wstar_sep B hF
      rcases hbody with ⟨⟨⟨⟨_, hns2⟩, hnr3⟩, hnd2⟩, _⟩
      cases c with
      | p j =>
        simp only [ValidVId] at hv_c; simp only [canonicalEmb, ite_eq_left hv_c] at hpc
        rw [← Option.some.inj hpc]
        have hp : B.pPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
              B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
              B.rPt 1, B.tPt 1, B.tPt 3, B.tPt 4, B.sPt 5] := by
          have := hmem_p j hv_c.1 hv_c.2; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
          rcases this with h | h | h | h | h | h | h | h | h | h <;> simp [h]
        exact hne_of_gt (hsep.1 _ hp)
      | q j =>
        simp only [ValidVId] at hv_c; simp only [canonicalEmb, ite_eq_left hv_c] at hpc
        rw [← Option.some.inj hpc]
        have hq : B.qPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
              B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
              B.rPt 1, B.tPt 1, B.tPt 3, B.tPt 4, B.sPt 5] := by
          have := hmem_q j hv_c; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
          rcases this with h | h | h | h | h | h | h | h <;> simp [h]
        exact hne_of_gt (hsep.1 _ hq)
      | t i =>
        simp only [ValidVId] at hv_c; simp only [canonicalEmb, ← hh_eq, hv_c, ↓reduceIte] at hpc
        rw [← Option.some.inj hpc]; rw [hh2] at hv_c
        simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv_c
        have hi : i = 1 ∨ i = 3 ∨ i = 4 := by
          have : i ≠ 2 := fun h => hv_c.2 (by rw [h]); omega
        rcases hi with rfl | rfl | rfl <;> exact hne_of_gt (hsep.1 _ (by simp))
      | r i =>
        simp only [ValidVId] at hv_c; simp only [canonicalEmb, ite_eq_left (And.intro hv_c.1 hv_c.2.1)] at hpc
        have hi : i = 1 ∨ i = 3 := by
          rcases hv_c.2.2 with rfl | hbrk
          · exact Or.inl rfl
          · rw [hh2] at hbrk; have := Option.some.inj hbrk; right; omega
        rcases hi with rfl | rfl
        · rw [← Option.some.inj hpc]; exact hne_of_gt (hsep.1 _ (by simp))
        · exact (hnr3 rfl).elim
      | s i =>
        simp only [ValidVId] at hv_c; simp only [canonicalEmb, ite_eq_left (And.intro hv_c.1 hv_c.2.1)] at hpc
        have hi : i = 2 ∨ i = 5 := by
          rcases hv_c.2.2 with rfl | hbrk
          · exact Or.inr rfl
          · rw [hh2] at hbrk; exact Or.inl (Option.some.inj hbrk).symm
        rcases hi with rfl | rfl
        · exact (hns2 rfl).elim
        · rw [← Option.some.inj hpc]; exact hne_of_gt (hsep.1 _ (by simp))
      | lat r s =>
        simp only [ValidVId] at hv_c; simp only [canonicalEmb, hfr3] at hpc
        rw [← Option.some.inj hpc]; exact hne_of_gt (hsep.2 (r, s) (hv_c.2.2 hrne))
      | d2 j => simp [isD2] at hnd2
    · -- `d2 1` (`x1Pt`, `st.hasX1 = true`)
      simp only [canonicalEmb] at hpa; rw [← Option.some.inj hpa]
      have hrm := (hfl.2.2.1 hX1_f).2
      have hrne : st.rigidSub ≠ .none := by intro h; rw [h] at hrm; simp at hrm
      have hF : RigidH2Flat5Cfg B := G.hb.hD2_cfg (G.hspec.2.2.2.2.2 ▸ hrne)
      obtain ⟨R, hR5, hR7, hfr3⟩ := hfl.2.2.2.2 hrne
      have hh2 : st.h = some 2 := hh_eq.trans hF.1.1
      obtain ⟨_, _, hx1_br, αx, _, _, hαx_iv, hx1_f⟩ := G.hd2.hx1_ok hX1_f
      have hsep := d2_cert12_x1_sep B hF hαx_iv hx1_f
      have hd2e := G.hess.d2_edges.2.2.1 hX1_f
      rcases hbody with hsome | ⟨⟨⟨⟨⟨hnc1, hne_e⟩, hnr1⟩, hnpm1⟩, hnp0⟩, hnq0⟩
      · -- `st.getCoord c` is `some cy`
        cases hgc : st.getCoord c with
        | none => rw [hgc] at hsome; simp at hsome
        | some cy =>
          have hmem_v2c := (getCoord_eq_some_iff G.hstruct.v2c_nodup_fst c cy).mp hgc
          cases c with
          | p j =>
            simp only [ValidVId] at hv_c; simp only [canonicalEmb, ite_eq_left hv_c] at hpc
            rw [← Option.some.inj hpc]
            have hp : B.pPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
                  B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
                  B.tPt 3, B.tPt 4, B.sPt 5, B.rPt 3] := by
              have := hmem_p j hv_c.1 hv_c.2; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
              rcases this with h | h | h | h | h | h | h | h | h | h <;> simp [h]
            exact hne_of_gt (hsep.1 _ hp)
          | q j =>
            simp only [ValidVId] at hv_c; simp only [canonicalEmb, ite_eq_left hv_c] at hpc
            rw [← Option.some.inj hpc]
            have hq : B.qPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
                  B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
                  B.tPt 3, B.tPt 4, B.sPt 5, B.rPt 3] := by
              have := hmem_q j hv_c; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
              rcases this with h | h | h | h | h | h | h | h <;> simp [h]
            exact hne_of_gt (hsep.1 _ hq)
          | t i =>
            obtain ⟨L', R', hfr', _, _, hok⟩ := G.hstruct.v2c_base (.t i) cy hmem_v2c rfl
            rw [hfr3] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
            simp only [ValidVId] at hv_c; simp only [canonicalEmb, ← hh_eq, hv_c, ↓reduceIte] at hpc
            rw [← Option.some.inj hpc]
            have hi : i = 3 ∨ i = 4 := by
              simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq] at hv_c; omega
            rcases hi with rfl | rfl <;> exact hne_of_gt (hsep.1 _ (by simp))
          | r i =>
            obtain ⟨L', R', hfr', _, _, hok⟩ := G.hstruct.v2c_base (.r i) cy hmem_v2c rfl
            rw [hfr3] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
            have hi3 : i = 3 := hok.2.2.1.symm
            subst hi3; simp only [canonicalEmb, ite_eq_left (by omega : 1 ≤ 3 ∧ 3 ≤ 5)] at hpc
            rw [← Option.some.inj hpc]; exact hne_of_gt (hsep.1 _ (by simp))
          | s i =>
            obtain ⟨L', R', hfr', _, _, hok⟩ := G.hstruct.v2c_base (.s i) cy hmem_v2c rfl
            rw [hfr3] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
            omega
          | lat r s =>
            simp only [ValidVId] at hv_c; simp only [canonicalEmb, hfr3] at hpc
            rw [← Option.some.inj hpc]; exact hne_of_gt (hsep.2 (r, s) (hv_c.2.2 hrne))
          | d2 j =>
            obtain ⟨_, _, _, _, _, hok⟩ := G.hstruct.v2c_base (.d2 j) cy hmem_v2c rfl
            exact hok.elim
      · -- `!st.hasEdge (.d2 1) c`
        cases c with
        | p j =>
          simp only [ValidVId] at hv_c; simp only [canonicalEmb, ite_eq_left hv_c] at hpc
          rw [← Option.some.inj hpc]
          have hp : B.pPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
                B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
                B.tPt 3, B.tPt 4, B.sPt 5, B.rPt 3] := by
            have := hmem_p j hv_c.1 hv_c.2; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
            rcases this with h | h | h | h | h | h | h | h | h | h <;> simp [h]
          exact hne_of_gt (hsep.1 _ hp)
        | q j =>
          simp only [ValidVId] at hv_c; simp only [canonicalEmb, ite_eq_left hv_c] at hpc
          rw [← Option.some.inj hpc]
          have hq : B.qPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
                B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
                B.tPt 3, B.tPt 4, B.sPt 5, B.rPt 3] := by
            have := hmem_q j hv_c; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
            rcases this with h | h | h | h | h | h | h | h <;> simp [h]
          exact hne_of_gt (hsep.1 _ hq)
        | t i =>
          simp only [ValidVId] at hv_c; simp only [canonicalEmb, ← hh_eq, hv_c, ↓reduceIte] at hpc
          rw [← Option.some.inj hpc]; rw [hh2] at hv_c
          simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv_c
          have hi : i = 1 ∨ i = 3 ∨ i = 4 := by
            have : i ≠ 2 := fun h => hv_c.2 (by rw [h]); omega
          rcases hi with rfl | rfl | rfl
          · by_cases hpin : (st.rigidSub == .Y2b || st.rigidSub == .Ztb) = true
            · rw [ite_eq_left hpin] at hx1_br; rw [hx1_br]
              exact hne_of_gt ((d2_cert12_x1pin_sep B hF).1 _ (by simp))
            · have hpf : (st.rigidSub == .Y2b || st.rigidSub == .Ztb) = false := by
                cases h : (st.rigidSub == .Y2b || st.rigidSub == .Ztb); rfl; exact (hpin h).elim
              have hd2e2 := hd2e.2; rw [ite_eq_right (by rw [hpf]; simp)] at hd2e2
              rw [hd2e2.1] at hne_e; cases hne_e
          · exact hne_of_gt (hsep.1 _ (by simp))
          · exact hne_of_gt (hsep.1 _ (by simp))
        | r i =>
          simp only [ValidVId] at hv_c; simp only [canonicalEmb, ite_eq_left (And.intro hv_c.1 hv_c.2.1)] at hpc
          have hi : i = 1 ∨ i = 3 := by
            rcases hv_c.2.2 with rfl | hbrk
            · exact Or.inl rfl
            · rw [hh2] at hbrk; have := Option.some.inj hbrk; right; omega
          rcases hi with rfl | rfl
          · exact (hnr1 rfl).elim
          · rw [← Option.some.inj hpc]; exact hne_of_gt (hsep.1 _ (by simp))
        | s i =>
          simp only [ValidVId] at hv_c; simp only [canonicalEmb, ite_eq_left (And.intro hv_c.1 hv_c.2.1)] at hpc
          have hi : i = 2 ∨ i = 5 := by
            rcases hv_c.2.2 with rfl | hbrk
            · exact Or.inr rfl
            · rw [hh2] at hbrk; exact Or.inl (Option.some.inj hbrk).symm
          rcases hi with rfl | rfl
          · rw [hd2e.1] at hne_e; cases hne_e
          · rw [← Option.some.inj hpc]; exact hne_of_gt (hsep.1 _ (by simp))
        | lat r s =>
          simp only [ValidVId] at hv_c; simp only [canonicalEmb, hfr3] at hpc
          rw [← Option.some.inj hpc]; exact hne_of_gt (hsep.2 (r, s) (hv_c.2.2 hrne))
        | d2 j =>
          match j with
          | 0 =>
            simp only [canonicalEmb] at hpc; rw [← Option.some.inj hpc]
            by_cases hpin : (st.rigidSub == .Y2b || st.rigidSub == .Ztb) = true
            · have hd2e2 := hd2e.2; rw [ite_eq_left hpin] at hd2e2
              rw [hd2e2] at hne_e; cases hne_e
            · have hpf : (st.rigidSub == .Y2b || st.rigidSub == .Ztb) = false := by
                cases h : (st.rigidSub == .Y2b || st.rigidSub == .Ztb); rfl; exact (hpin h).elim
              rw [ite_eq_right (by rw [hpf]; simp)] at hx1_br; exact hx1_br
          | 1 => exact (hnc1 rfl).elim
          | 2 => simp only [ValidVId] at hv_c; rw [(hfl.2.2.2.1 hv_c).2.1] at hrm; simp at hrm
          | 3 => simp only [ValidVId] at hv_c; rw [hfl.1 hv_c] at hrm; simp at hrm
          | j + 4 => simp [ValidVId] at hv_c
    · -- `d2 2` (`y1Pt`, `st.hasY1nt = true`)
      simp only [canonicalEmb] at hpa; rw [← Option.some.inj hpa]
      have hZnt := (hfl.2.2.2.1 hY1nt_f).2.1
      have hrne : st.rigidSub ≠ .none := by rw [hZnt]; simp
      have hF : RigidH2Flat5Cfg B := G.hb.hD2_cfg (G.hspec.2.2.2.2.2 ▸ hrne)
      obtain ⟨R, hR5, hR7, hfr3⟩ := hfl.2.2.2.2 hrne
      have hh2 : st.h = some 2 := hh_eq.trans hF.1.1
      obtain ⟨_, _, _, hy1_nt3, _, αy1, hlo, hhi, hy1_f⟩ := G.hd2.hy1nt_ok hY1nt_f
      have hsep := d2_cert12_y1_sep B hF hlo hhi hy1_f
      rcases hbody with ⟨⟨⟨_, hnr3⟩, hnd2⟩, hcoord⟩
      cases c with
      | p j =>
        simp only [ValidVId] at hv_c; simp only [canonicalEmb, ite_eq_left hv_c] at hpc
        rw [← Option.some.inj hpc]
        have hp : B.pPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
              B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
              B.rPt 1, B.tPt 1, B.tPt 4, B.sPt 5, B.sPt 2] := by
          have := hmem_p j hv_c.1 hv_c.2; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
          rcases this with h | h | h | h | h | h | h | h | h | h <;> simp [h]
        exact hne_of_gt (hsep.1 _ hp)
      | q j =>
        simp only [ValidVId] at hv_c; simp only [canonicalEmb, ite_eq_left hv_c] at hpc
        rw [← Option.some.inj hpc]
        have hq : B.qPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
              B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
              B.rPt 1, B.tPt 1, B.tPt 4, B.sPt 5, B.sPt 2] := by
          have := hmem_q j hv_c; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
          rcases this with h | h | h | h | h | h | h | h <;> simp [h]
        exact hne_of_gt (hsep.1 _ hq)
      | t i =>
        simp only [ValidVId] at hv_c; simp only [canonicalEmb, ← hh_eq, hv_c, ↓reduceIte] at hpc
        rw [← Option.some.inj hpc]; rw [hh2] at hv_c
        simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv_c
        have hi : i = 1 ∨ i = 3 ∨ i = 4 := by
          have : i ≠ 2 := fun h => hv_c.2 (by rw [h]); omega
        rcases hi with rfl | rfl | rfl
        · exact hne_of_gt (hsep.1 _ (by simp))
        · exact hy1_nt3
        · exact hne_of_gt (hsep.1 _ (by simp))
      | r i =>
        simp only [ValidVId] at hv_c; simp only [canonicalEmb, ite_eq_left (And.intro hv_c.1 hv_c.2.1)] at hpc
        have hi : i = 1 ∨ i = 3 := by
          rcases hv_c.2.2 with rfl | hbrk
          · exact Or.inl rfl
          · rw [hh2] at hbrk; have := Option.some.inj hbrk; right; omega
        rcases hi with rfl | rfl
        · rw [← Option.some.inj hpc]; exact hne_of_gt (hsep.1 _ (by simp))
        · exact (hnr3 rfl).elim
      | s i =>
        simp only [ValidVId] at hv_c; simp only [canonicalEmb, ite_eq_left (And.intro hv_c.1 hv_c.2.1)] at hpc
        have hi : i = 2 ∨ i = 5 := by
          rcases hv_c.2.2 with rfl | hbrk
          · exact Or.inr rfl
          · rw [hh2] at hbrk; exact Or.inl (Option.some.inj hbrk).symm
        rcases hi with rfl | rfl <;> (rw [← Option.some.inj hpc]; exact hne_of_gt (hsep.1 _ (by simp)))
      | lat r s =>
        simp only [ValidVId] at hv_c; simp only [canonicalEmb, hfr3] at hpc
        rw [← Option.some.inj hpc]
        have hgc := G.hstruct.lat_in_v2c r s hvc
        rw [hgc] at hcoord; simp only [Bool.and_eq_true, bne_iff_ne] at hcoord
        exact hne_of_gt (hsep.2 (r, s) (hv_c.2.2 hrne) hcoord.1.1.1 hcoord.1.1.2 hcoord.2)
      | d2 j => simp [isD2] at hnd2
  -- Helper: single non-duplicated fallback handler for all clauses after `some/some`!
  have hreSep_one : ∀ (L R h0 : Nat) (a c : VId) (pa pc : Plane),
      st.flatRun = some (L, R) → IsFlatRun B L R → st.h = some h0 → (h0 = 2 ∨ h0 = 3) →
      canonicalEmb B st.flatRun d2 a = some pa → canonicalEmb B st.flatRun d2 c = some pc →
      (match st.getCoord a with
       | none => false
       | some cx =>
         let rx2 := twoRe cx
         (c == .s h0 && (st.getCoord (.s h0)).isNone && (
           (L == h0 + 1 && decide (rx2 ≥ 2)) ||
           (decide (L > h0 + 1) && decide (rx2 ≥ 5 - (Int.ofNat L - Int.ofNat h0))))) ||
         (c == .r (h0 + 1) && (st.getCoord (.r (h0 + 1))).isNone && (
           (R == h0 && decide (rx2 ≤ 2 * (Int.ofNat R - Int.ofNat L))) ||
           (decide (R < h0) && decide (2 * (Int.ofNat R - Int.ofNat L) + (Int.ofNat h0 + 1 - Int.ofNat R) - rx2 ≥ 3))))) = true →
      dist pa pc ≠ 1 := by
    intro L R h0 a c pa pc hfr_eq hfr hh0 h23 hpa hpc hre
    have hbrk : B.hOpt = some h0 := hh_eq.symm.trans hh0
    cases hca : st.getCoord a with
    | none => rw [hca] at hre; cases hre
    | some ca =>
      rw [hca] at hre; dsimp only at hre
      obtain ⟨L', R', hfr', _, _, ha_lat⟩ := geoInv_coord_emb G hca
      rw [hfr_eq] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
      rw [ha_lat] at hpa
      simp only [Bool.or_eq_true, Bool.and_eq_true, vid_beq_iff, beq_iff_eq, decide_eq_true_eq,
        Int.ofNat_eq_natCast] at hre
      rcases hre with ⟨⟨rfl, _⟩, hcond⟩ | ⟨⟨rfl, _⟩, hcond⟩
      · simp only [canonicalEmb, ite_eq_left (by omega : 1 ≤ h0 ∧ h0 ≤ 5)] at hpc
        rw [← Option.some.inj hpa, ← Option.some.inj hpc]
        exact hne_of_gt (re_sep_sh B (by omega) (by omega) hbrk hfr ca hcond)
      · simp only [canonicalEmb, ite_eq_left (by omega : 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5)] at hpc
        rw [← Option.some.inj hpa, ← Option.some.inj hpc]
        exact hne_of_gt (re_sep_rhp1 B (by omega) (by omega) hbrk hfr ca hcond)
  have hfnf_one : ∀ (L R : Nat) (a c : VId) (pa pc : Plane),
      st.flatRun = some (L, R) → IsFlatRun B L R →
      canonicalEmb B st.flatRun d2 a = some pa → canonicalEmb B st.flatRun d2 c = some pc →
      (match st.getCoord a, st.getCoord c with
       | some cx, none => !isRS c && StripState.flatSepNonflat L R cx c
       | _, _ => false) = true →
      dist pa pc ≠ 1 := by
    intro L R a c pa pc hfr_eq hfr hpa hpc hfnf
    cases hca : st.getCoord a with
    | none => rw [hca] at hfnf; cases hfnf
    | some ca =>
      cases hcc : st.getCoord c with
      | some _ => rw [hca, hcc] at hfnf; cases hfnf
      | none =>
        rw [hca, hcc] at hfnf; simp only [Bool.and_eq_true] at hfnf
        obtain ⟨L', R', hfr', _, _, ha_lat⟩ := geoInv_coord_emb G hca
        rw [hfr_eq] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
        rw [ha_lat] at hpa
        have hpqt_c : isPQT c = true := by
          cases c <;> simp [StripState.flatSepNonflat, isPQT] at hfnf ⊢
        rw [← Option.some.inj hpa]
        exact hne_of_gt (flatSepNonflat_sound B hfr ca hfnf.2 (hbase_eq c pc hpqt_c hpc))
  have hfallback :
      (if StripState.baseSepPQT st.z u v then true
       else
         let lemB : Bool :=
           match st.h, st.srAdj with
           | some h0, some sr =>
             if h0 == 2 || h0 == 3 then
               let sh := VId.s h0; let rhp1 := VId.r (h0 + 1); let tL := VId.t (h0 - 1)
               let tR := VId.t (h0 + 1); let qh := VId.q h0; let qhp1 := VId.q (h0 + 1)
               let checkOne (x y : VId) : Bool :=
                 (x == sh && ((y == tL && st.eL == some false) || (y == rhp1 && !sr) || (isPQT y && y != qh && y != tL))) ||
                 (x == rhp1 && ((y == tR && st.eR == some false) || (isPQT y && y != qhp1 && y != tR)))
               checkOne u v || checkOne v u
             else false
           | _, _ => false
         if lemB then true
         else
           let flatRules : Bool :=
             match st.flatRun with
             | none => false
             | some (L, R) =>
               let Li : Int := Int.ofNat L; let Ri : Int := Int.ofNat R
               let breakRules : Bool :=
                 match st.h, st.srAdj with
                 | some h0, some sr =>
                   if h0 == 2 || h0 == 3 then
                     let pinL := L == h0 + 1 && match st.getAtCoord (-1, 2) with
                       | some w => (u == w && v == VId.q h0) || (v == w && u == VId.q h0) | none => false
                     let pinR := R == h0 && match st.getAtCoord (Ri - Li, 2) with
                       | some w => (u == w && v == VId.q (h0 + 1)) || (v == w && u == VId.q (h0 + 1)) | none => false
                     let lemD1 := h0 == 3 && sr && st.eL == some true && st.eR == some true && R == 3 &&
                       match st.getAtCoord (3 - Li, 3) with
                       | some w23 => (u == VId.r 4 && v == w23) || (v == VId.r 4 && u == w23) | none => false
                     let sh := VId.s h0; let rhp1 := VId.r (h0 + 1); let h0i : Int := Int.ofNat h0
                     let reSepOne (x y : VId) : Bool :=
                       match st.getCoord x with
                       | none => false
                       | some cx =>
                         let rx2 := twoRe cx
                         (y == sh && (st.getCoord sh).isNone && (
                           (L == h0 + 1 && decide (rx2 ≥ 2)) ||
                           (decide (L > h0 + 1) && decide (rx2 ≥ 5 - (Li - h0i))))) ||
                         (y == rhp1 && (st.getCoord rhp1).isNone && (
                           (R == h0 && decide (rx2 ≤ 2 * (Ri - Li))) ||
                           (decide (R < h0) && decide (2 * (Ri - Li) + (h0i + 1 - Ri) - rx2 ≥ 3))))
                     pinL || pinR || lemD1 || reSepOne u v || reSepOne v u
                   else false
                 | _, _ => false
               let fnfOne (x y : VId) : Bool :=
                 match st.getCoord x, st.getCoord y with
                 | some cx, none => !isRS y && StripState.flatSepNonflat L R cx y
                 | _, _ => false
               breakRules || fnfOne u v || fnfOne v u
           if flatRules then true
           else
             let d2One (x y : VId) : Bool :=
               (x == VId.d2 3 && st.hasY1 && (
                 y == VId.s 2 ||
                 (y != VId.d2 3 && y != VId.r 3 && y != VId.lat (-1) 3 && y != VId.s 2 &&
                  y != VId.r 1 && y != VId.s 5 &&
                  match st.getCoord y with | none => true | some cy => cy != (-2, 3) && cy != (-2, 4)))) ||
               (x == VId.d2 0 && st.hasWstar && (
                 y != VId.d2 0 && y != VId.s 2 && y != VId.r 3 && !isD2 y &&
                 match st.getCoord y with | none => true | some cy => cy != (-2, 3))) ||
               (x == VId.d2 1 && st.hasX1 && (
                 (st.getCoord y).isSome ||
                 (y != VId.d2 1 && !st.hasEdge (VId.d2 1) y &&
                  y != VId.r 1 && y != VId.p (-1) && y != VId.p 0 && y != VId.q 0))) ||
               (x == VId.d2 2 && st.hasY1nt && (
                 y != VId.d2 2 && y != VId.r 3 && !isD2 y &&
                 match st.getCoord y with
                 | none => true
                 | some cy => cy != (-1, 3) && cy != (-1, 4) && cy != (-2, 3) && cy != (-2, 4)))
             d2One u v || d2One v u) = true → dist x y ≠ 1 := by
    intro hfb
    by_cases hbase : StripState.baseSepPQT st.z u v = true
    · rw [G.hspec.2.1] at hbase
      have hpqt_u : isPQT u = true := by cases u <;> simp [StripState.baseSepPQT, isPQT] at hbase ⊢
      have hpqt_v : isPQT v = true := by cases v <;> simp [StripState.baseSepPQT, isPQT] at hbase ⊢
      exact hne_of_gt (B.baseSepPQT_sound hbase (hbase_eq u x hpqt_u hux) (hbase_eq v y hpqt_v hvy))
    · rw [ite_eq_right hbase] at hfb
      dsimp only at hfb
      split_ifs at hfb with hlemB hflat
      · cases hh0 : st.h with
        | none => rw [hh0] at hlemB; simp at hlemB
        | some h0 =>
          cases hsr : st.srAdj with
          | none => rw [hh0, hsr] at hlemB; simp at hlemB
          | some sr =>
            rw [hh0, hsr] at hlemB; dsimp only at hlemB
            by_cases h23 : (h0 == 2 || h0 == 3) = true
            · rw [ite_eq_left h23] at hlemB
              have h23' : h0 = 2 ∨ h0 = 3 := by simpa [Bool.or_eq_true, beq_iff_eq] using h23
              rcases Bool.or_eq_true _ _ |>.mp hlemB with h1 | h2
              · exact hlemB_one h0 sr hh0 hsr h23' u v x y hu hv hux hvy h1
              · rw [dist_comm]; exact hlemB_one h0 sr hh0 hsr h23' v u y x hv hu hvy hux h2
            · rw [ite_eq_right h23] at hlemB; cases hlemB
      · cases hfr_eq : st.flatRun with
        | none => rw [hfr_eq] at hflat; simp at hflat
        | some p =>
          rcases p with ⟨L, R⟩
          have hfr := G.hfr L R hfr_eq
          have hLR := hfr.1; have hR7 := hfr.2.1
          rw [hfr_eq] at hflat; dsimp only at hflat
          rcases Bool.or_eq_true _ _ |>.mp hflat with hbf | hfnf_vu
          · rcases Bool.or_eq_true _ _ |>.mp hbf with hbrk_r | hfnf_uv
            · cases hh0 : st.h with
              | none => rw [hh0] at hbrk_r; simp at hbrk_r
              | some h0 =>
                cases hsr : st.srAdj with
                | none => rw [hh0, hsr] at hbrk_r; simp at hbrk_r
                | some sr =>
                  rw [hh0, hsr] at hbrk_r; dsimp only at hbrk_r
                  by_cases h23 : (h0 == 2 || h0 == 3) = true
                  · rw [ite_eq_left h23] at hbrk_r
                    have h23' : h0 = 2 ∨ h0 = 3 := by simpa [Bool.or_eq_true, beq_iff_eq] using h23
                    have hbrk : B.hOpt = some h0 := hh_eq.symm.trans hh0
                    rcases Bool.or_eq_true _ _ |>.mp hbrk_r with hbr1 | hre_vu
                    · rcases Bool.or_eq_true _ _ |>.mp hbr1 with hbr2 | hre_uv
                      · rcases Bool.or_eq_true _ _ |>.mp hbr2 with hbr3 | hD1
                        · rcases Bool.or_eq_true _ _ |>.mp hbr3 with hpinL | hpinR
                          · simp only [Bool.and_eq_true, beq_iff_eq] at hpinL
                            rcases hpinL with ⟨rfl, hmatch⟩
                            cases hgat : st.getAtCoord (-1, 2) with
                            | none => rw [hgat] at hmatch; simp at hmatch
                            | some w =>
                              rw [hgat] at hmatch; simp only [Bool.or_eq_true, Bool.and_eq_true, vid_beq_iff] at hmatch
                              have hw_c := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd w (-1, 2)).mpr hgat
                              obtain ⟨L', R', hfr', _, _, hw_lat⟩ := geoInv_coord_emb G hw_c
                              rw [hfr_eq] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                              rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                              · rw [hw_lat] at hux; simp only [canonicalEmb, ite_eq_left (by omega : h0 ≤ 7)] at hvy
                                rw [← Option.some.inj hux, ← Option.some.inj hvy]
                                exact hne_of_gt (pinL_sep_q B (by omega) (by omega) hbrk)
                              · rw [hw_lat] at hvy; simp only [canonicalEmb, ite_eq_left (by omega : h0 ≤ 7)] at hux
                                rw [← Option.some.inj hux, ← Option.some.inj hvy, dist_comm]
                                exact hne_of_gt (pinL_sep_q B (by omega) (by omega) hbrk)
                          · simp only [Bool.and_eq_true, beq_iff_eq] at hpinR
                            rcases hpinR with ⟨rfl, hmatch⟩
                            rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hmatch
                            cases hgat : st.getAtCoord ((R : Int) - (L : Int), 2) with
                            | none => rw [hgat] at hmatch; simp at hmatch
                            | some w =>
                              rw [hgat] at hmatch; simp only [Bool.or_eq_true, Bool.and_eq_true, vid_beq_iff] at hmatch
                              have hw_c := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd w ((R : Int) - (L : Int), 2)).mpr hgat
                              obtain ⟨L', R', hfr', _, _, hw_lat⟩ := geoInv_coord_emb G hw_c
                              rw [hfr_eq] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                              rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                              · rw [hw_lat] at hux; simp only [canonicalEmb, ite_eq_left (by omega : R + 1 ≤ 7)] at hvy
                                rw [← Option.some.inj hux, ← Option.some.inj hvy]
                                exact hne_of_gt (pinR_sep_q B (by omega) (by omega) hbrk hfr)
                              · rw [hw_lat] at hvy; simp only [canonicalEmb, ite_eq_left (by omega : R + 1 ≤ 7)] at hux
                                rw [← Option.some.inj hux, ← Option.some.inj hvy, dist_comm]
                                exact hne_of_gt (pinR_sep_q B (by omega) (by omega) hbrk hfr)
                        · simp only [Bool.and_eq_true, beq_iff_eq] at hD1
                          rcases hD1 with ⟨⟨⟨⟨⟨rfl, rfl⟩, heL_t⟩, heR_t⟩, rfl⟩, hmatch⟩
                          rw [Int.ofNat_eq_natCast] at hmatch
                          cases hgat : st.getAtCoord (3 - (L : Int), 3) with
                          | none => rw [hgat] at hmatch; simp at hmatch
                          | some w23 =>
                            rw [hgat] at hmatch; simp only [Bool.or_eq_true, Bool.and_eq_true, vid_beq_iff] at hmatch
                            have hw_c := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd w23 (3 - (L : Int), 3)).mpr hgat
                            obtain ⟨L', R', hfr', _, _, hw_lat⟩ := geoInv_coord_emb G hw_c
                            rw [hfr_eq] at hfr'; rcases Prod.mk.inj (Option.some.inj hfr') with ⟨rfl, rfl⟩
                            have hτ3 : B.tau1 3 = 0 := hfr.2.2 3 (by omega) (le_refl 3)
                            have hsr_d : dist (B.sPt 3) (B.rPt 4) = 1 :=
                              (G.hb.hsr 3 true (G.hspec.1.symm.trans hh0) (G.hspec.2.2.1.symm.trans hsr)).mp rfl
                            have heL_d : dist (B.sPt 3) (B.tPt 2) = 1 :=
                              (G.hb.heL 3 true (G.hspec.1.symm.trans hh0) (G.hspec.2.2.2.1.symm.trans heL_t)).mp rfl
                            have heR_d : dist (B.rPt 4) (B.tPt 4) = 1 :=
                              (G.hb.heR 3 true (G.hspec.1.symm.trans hh0) (G.hspec.2.2.2.2.1.symm.trans heR_t)).mp rfl
                            have hD1_thm := lemma_3_4_D1_rigid_h3 B hbrk hτ3 hsr_d heL_d heR_d
                            have hsep_D1 : 1 < dist (B.rPt 4) (latPt (B.pPt (L : Int)) (B.eVec L) (3 - (L : Int), 3)) := by
                              rw [← hD1_thm.1 L hfr]; exact hD1_thm.2.1
                            rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                            · simp only [canonicalEmb, ite_eq_left (by omega : 1 ≤ 4 ∧ 4 ≤ 5)] at hux
                              rw [hw_lat] at hvy; rw [← Option.some.inj hux, ← Option.some.inj hvy]
                              exact hne_of_gt hsep_D1
                            · simp only [canonicalEmb, ite_eq_left (by omega : 1 ≤ 4 ∧ 4 ≤ 5)] at hvy
                              rw [hw_lat] at hux; rw [← Option.some.inj hux, ← Option.some.inj hvy, dist_comm]
                              exact hne_of_gt hsep_D1
                      · exact hreSep_one L R h0 u v x y hfr_eq hfr hh0 h23' hux hvy hre_uv
                    · rw [dist_comm]; exact hreSep_one L R h0 v u y x hfr_eq hfr hh0 h23' hvy hux hre_vu
                  · rw [ite_eq_right h23] at hbrk_r; cases hbrk_r
            · exact hfnf_one L R u v x y hfr_eq hfr hux hvy hfnf_uv
          · rw [dist_comm]; exact hfnf_one L R v u y x hfr_eq hfr hvy hux hfnf_vu
      · rcases Bool.or_eq_true _ _ |>.mp hfb with h1 | h2
        · exact hd2_one u v x y hu hv hux hvy h1
        · rw [dist_comm]; exact hd2_one v u y x hv hu hvy hux h2
  -- Top-level dispatch on `u == v` and `(st.getCoord u, st.getCoord v)`:
  dsimp only [StripState.isSep] at hsep
  by_cases huv_eq : (u == v) = true
  · rw [ite_eq_left huv_eq] at hsep; cases hsep
  · rw [ite_eq_right huv_eq] at hsep
    split at hsep
    · rename_i cu cv hcu hcv
      simp only [decide_eq_true_eq] at hsep
      obtain ⟨L, R, hfr_eq, hfr, _, hu_lat⟩ := geoInv_coord_emb G hcu
      obtain ⟨L', R', hfr_eq', _, _, hv_lat⟩ := geoInv_coord_emb G hcv
      rw [hfr_eq] at hfr_eq'; rcases Prod.mk.inj (Option.some.inj hfr_eq') with ⟨rfl, rfl⟩
      have hLR := hfr.1; have hR7 := hfr.2.1
      rw [hu_lat] at hux; rw [hv_lat] at hvy
      rw [← Option.some.inj hux, ← Option.some.inj hvy]
      exact hne_of_gt (dist_latPt_gt_one_of_gt (B.pPt (L : Int)) (eVec_unit B.A (by omega)) hsep)
    · exact hfallback hsep

/-- **Projection from `PostMergeInv B b d2 st` to `DetailedSoundModel M.X st`:**
Discharges `verts_inj`, `sep_nonadj`, `lemC_overlap` (via `lemC_padded_extSet` + `lemma_4_1_pair_overlap`),
`coord_eq`, `atCoord_eq`, and `lattice_nb` in one shot! -/
noncomputable def PostMergeInv.toDetailedSoundModel {M : MinimalCounterexample}
    {B : StripBreakData M} {b : BucketId} {d2 : ActiveD2Pts} {st : StripState}
    (P : PostMergeInv B b d2 st) : DetailedSoundModel M.X st := by
  classical
  let G := P.hgeo
  let emb := canonicalEmb B st.flatRun d2
  let baseExt : VId → Finset Plane := fun u =>
    match emb u with
    | some x => unitNbs M.X x \ embedVOf emb (st.neighbors u)
    | none => ∅
  -- Lemma C condition on `st`
  let lemCProp : Prop :=
    st.h = some 2 ∧ st.srAdj = some true ∧ st.eL = some true ∧ st.eR = some true ∧
    z0 st.z 2 = true ∧ z0 st.z 4 = true ∧ z0 st.z 5 = false ∧
    st.isSel (.t 3) = true ∧ st.isSel (.t 4) = true ∧
    st.getExt (.t 3) = 2 ∧ st.getExt (.t 4) = 2
  have hlemC_pad : lemCProp →
      ∃ E3' E4' : Finset Plane,
        baseExt (.t 3) ⊆ E3' ∧ baseExt (.t 4) ⊆ E4' ∧
        E3' ⊆ M.X ∧ E4' ⊆ M.X ∧
        E3'.card ≤ 2 ∧ E4'.card ≤ 2 ∧ (E3' ∩ E4').Nonempty := by
    rintro ⟨hh2, hsr, heL, heR, hz2, hz4, hz5, hsel3, hsel4, hext3, hext4⟩
    have hh_eq := geoInv_h_eq G
    have hbrk : B.hOpt = some 2 := hh_eq.symm.trans hh2
    have hτ2 : B.tau1 2 = 0 := (B.z0_iff 2 (by omega) (by omega)).mp (G.hspec.2.1 ▸ hz2)
    have hτ4 : B.tau1 4 = 0 := (B.z0_iff 4 (by omega) (by omega)).mp (G.hspec.2.1 ▸ hz4)
    have hsr_d : dist (B.sPt 2) (B.rPt 3) = 1 :=
      (G.hb.hsr 2 true (G.hspec.1.symm.trans hh2) (G.hspec.2.2.1.symm.trans hsr)).mp rfl
    have heL_d : dist (B.sPt 2) (B.tPt 1) = 1 :=
      (G.hb.heL 2 true (G.hspec.1.symm.trans hh2) (G.hspec.2.2.2.1.symm.trans heL)).mp rfl
    have heR_d : dist (B.rPt 3) (B.tPt 3) = 1 :=
      (G.hb.heR 2 true (G.hspec.1.symm.trans hh2) (G.hspec.2.2.2.2.1.symm.trans heR)).mp rfl
    have hR : RigidH2Cfg B := ⟨hbrk, hτ2, hτ4, hsr_d, heL_d, heR_d⟩
    have htd3 : isTDef B.hOpt 3 = true := by rw [hbrk]; decide
    have htd4 : isTDef B.hOpt 4 = true := by rw [hbrk]; decide
    have hemb3 : emb (.t 3) = some (B.tPt 3) := by simp [emb, canonicalEmb, htd3]
    have hemb4 : emb (.t 4) = some (B.tPt 4) := by simp [emb, canonicalEmb, htd4]
    have hbase3_sub : baseExt (.t 3) ⊆ M.X := by
      intro p hp; simp only [baseExt, hemb3] at hp
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
    have hbase4_sub : baseExt (.t 4) ⊆ M.X := by
      intro p hp; simp only [baseExt, hemb4] at hp
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
    have hbase3_card : (baseExt (.t 3)).card ≤ 2 := by
      simp only [baseExt, hemb3]; exact (G.ext_bound (.t 3) (B.tPt 3) hsel3 hemb3).trans_eq hext3
    have hbase4_card : (baseExt (.t 4)).card ≤ 2 := by
      simp only [baseExt, hemb4]; exact (G.ext_bound (.t 4) (B.tPt 4) hsel4 hemb4).trans_eq hext4
    -- Show `baseExt (.t 3) ⊆ unitNbs M.X (B.tPt 3) \ {q_3, q_4, r_3, t_4}` and similarly for `t 4`!
    have ht34_sep : 1 < dist (B.tPt 3) (B.tPt 4) := by
      have hbp : StripState.baseSepPQT B.zMask (.t 3) (.t 4) = true := by
        simp [StripState.baseSepPQT, G.hspec.2.1 ▸ hz5]
      exact B.baseSepPQT_sound hbp (by simp [StripBreakData.baseEmb, htd3]) (by simp [StripBreakData.baseEmb, htd4])
    have ht3_nbs := G.hess.t_nbs 3 (by rw [hh2]; decide)
    have ht4_nbs := G.hess.t_nbs 4 (by rw [hh2]; decide)
    have hsub3 : baseExt (.t 3) ⊆ unitNbs M.X (B.tPt 3) \ {B.qPt 3, B.qPt 4, B.rPt 3, B.tPt 4} := by
      intro p hp; simp only [baseExt, hemb3, Finset.mem_sdiff] at hp ⊢
      refine ⟨hp.1, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl; exact hp.2 ((mem_embedVOf emb _ _).mpr ⟨.q 3, (mem_neighbors_iff _ _ _).mpr ht3_nbs.1, by simp [emb, canonicalEmb]⟩)
      · rintro rfl; exact hp.2 ((mem_embedVOf emb _ _).mpr ⟨.q 4, (mem_neighbors_iff _ _ _).mpr ht3_nbs.2.1, by simp [emb, canonicalEmb]⟩)
      · rintro rfl
        obtain ⟨wr, hwr_e, hwr_emb⟩ := ht3_nbs.2.2.1 (by rw [dist_comm]; exact heR_d)
        exact hp.2 ((mem_embedVOf emb _ _).mpr ⟨wr, (mem_neighbors_iff _ _ _).mpr hwr_e, hwr_emb⟩)
      · rintro rfl; linarith [(Finset.mem_filter.mp hp.1).2]
    have hsub4 : baseExt (.t 4) ⊆ unitNbs M.X (B.tPt 4) \ {B.qPt 4, B.qPt 5, B.tPt 3, B.sPt 5} := by
      intro p hp; simp only [baseExt, hemb4, Finset.mem_sdiff] at hp ⊢
      refine ⟨hp.1, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl; exact hp.2 ((mem_embedVOf emb _ _).mpr ⟨.q 4, (mem_neighbors_iff _ _ _).mpr ht4_nbs.1, by simp [emb, canonicalEmb]⟩)
      · rintro rfl; exact hp.2 ((mem_embedVOf emb _ _).mpr ⟨.q 5, (mem_neighbors_iff _ _ _).mpr ht4_nbs.2.1, by simp [emb, canonicalEmb]⟩)
      · rintro rfl; have := (Finset.mem_filter.mp hp.1).2; rw [dist_comm] at this; linarith
      · rintro rfl
        obtain ⟨ws, hws_e, hws_emb⟩ := ht4_nbs.2.2.2 (Finset.mem_filter.mp hp.1).2
        exact hp.2 ((mem_embedVOf emb _ _).mpr ⟨ws, (mem_neighbors_iff _ _ _).mpr hws_e, hws_emb⟩)
    have hun_le : (baseExt (.t 3) ∪ baseExt (.t 4)).card ≤ 3 :=
      (Finset.card_le_card (Finset.union_subset_union hsub3 hsub4)).trans (lemma_4_1_pair_overlap B hR)
    exact lemC_padded_extSet (pPt_mem B.A (by omega : -1 ≤ (0 : Int)) (by omega))
      hbase3_sub hbase4_sub hbase3_card hbase4_card hun_le
  -- Choose `extSet` using `Classical.choose` when `lemCProp` holds
  let extSetFn : VId → Finset Plane := fun u =>
    if hC : lemCProp then
      if u = .t 3 then (hlemC_pad hC).choose
      else if u = .t 4 then (hlemC_pad hC).choose_spec.choose
      else baseExt u
    else baseExt u
  -- Origin & unit direction for `st.v2c`
  let orig : Plane := match st.flatRun with | some (L, _) => B.pPt (L : Int) | none => B.pPt 0
  let dirE : Plane := match st.flatRun with | some (L, _) => B.eVec L | none => B.eVec 0
  have hdirE : dirE 0 ^ 2 + dirE 1 ^ 2 = 1 := by
    dsimp only [dirE]
    cases hfr_eq : st.flatRun with
    | none => exact eVec_unit B.A (by omega : 0 ≤ 7)
    | some p =>
      rcases p with ⟨L, R⟩
      have hfr := G.hfr L R hfr_eq
      have hLR := hfr.1; have hR7 := hfr.2.1
      exact eVec_unit B.A (by omega : L ≤ 7)
  exact {
    hX := M.hX
    emb := emb
    verts_some := G.verts_mem
    verts_inj := postMerge_verts_inj P
    sel_sub := G.hstruct.sel_sub
    nb_sub := by
      intro u w _ hw
      have he := (mem_neighbors_iff st u w).mp hw
      obtain ⟨e, he_mem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hasEdge_iff st u w).mp he
      · exact (G.hstruct.edges_sub e he_mem).2
      · exact (G.hstruct.edges_sub e he_mem).1
    sep_nonadj := geoInv_isSep_sound G
    extSet := extSetFn
    ext_sub := by
      intro u _
      dsimp only [extSetFn]
      split_ifs with hC hu3 hu4
      · exact (hlemC_pad hC).choose_spec.choose_spec.2.2.1
      · exact (hlemC_pad hC).choose_spec.choose_spec.2.2.2.1
      · intro p hp; dsimp only [baseExt] at hp
        cases he : emb u with
        | none => rw [he] at hp; simp at hp
        | some x => rw [he] at hp; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
      · intro p hp; dsimp only [baseExt] at hp
        cases he : emb u with
        | none => rw [he] at hp; simp at hp
        | some x => rw [he] at hp; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
    ext_card := by
      intro u husel
      dsimp only [extSetFn]
      split_ifs with hC hu3 hu4
      · subst hu3; rw [hC.2.2.2.2.2.2.2.2.2.1]; exact (hlemC_pad hC).choose_spec.choose_spec.2.2.2.2.1
      · subst hu4; rw [hC.2.2.2.2.2.2.2.2.2.2]; exact (hlemC_pad hC).choose_spec.choose_spec.2.2.2.2.2.1
      · dsimp only [baseExt, emb]
        obtain ⟨x, _, hx⟩ := G.verts_mem u (G.hstruct.sel_sub u husel)
        rw [hx]; exact G.ext_bound u x husel hx
      · dsimp only [baseExt, emb]
        obtain ⟨x, _, hx⟩ := G.verts_mem u (G.hstruct.sel_sub u husel)
        rw [hx]; exact G.ext_bound u x husel hx
    nb_cover := by
      intro u x y _ hux hyX hdist
      by_cases hnb : ∃ w ∈ st.neighbors u, emb w = some y
      · exact Or.inl hnb
      · right
        have hy_base : y ∈ baseExt u := by
          simp only [baseExt, hux, Finset.mem_sdiff, unitNbs, Finset.mem_filter, mem_embedVOf]
          exact ⟨⟨hyX, hdist⟩, hnb⟩
        dsimp only [extSetFn]
        split_ifs with hC hu3 hu4
        · subst hu3; exact (hlemC_pad hC).choose_spec.choose_spec.1 hy_base
        · subst hu4; exact (hlemC_pad hC).choose_spec.choose_spec.2.1 hy_base
        · exact hy_base
        · exact hy_base
    lemC_overlap := by
      intro S forTarget hsav
      dsimp only [StripState.pairSaving] at hsav
      split_ifs at hsav with hc
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh2, hsr⟩, heL⟩, heR⟩, hz2⟩, hz4⟩, hz5⟩, hsel3⟩, hsel4⟩, _⟩, hext3⟩, hext4⟩, _⟩, _⟩, _⟩, _⟩
        have hC : lemCProp := ⟨hh2, hsr, heL, heR, hz2, hz4, hz5, hsel3, hsel4, hext3, hext4⟩
        have ht34 : (VId.t 4 : VId) ≠ VId.t 3 := by intro h; cases h
        simp only [extSetFn, dite_eq_left hC, ite_eq_left rfl, ite_eq_right ht34]
        exact (hlemC_pad hC).choose_spec.choose_spec.2.2.2.2.2.2
    origin := orig
    e₁ := dirE
    he₁ := hdirE
    coord_eq := by
      intro u c hgc
      obtain ⟨L, R, hfr_eq, _, hhv, hemb⟩ := geoInv_coord_emb G hgc
      exact ⟨hhv, by dsimp only [orig, dirE]; rw [hfr_eq]; exact hemb⟩
    atCoord_eq := by
      intro c w hgat
      have hgc := (getCoord_iff_getAtCoord G.hstruct.v2c_nodup_fst G.hstruct.v2c_nodup_snd w c).mpr hgat
      obtain ⟨L, R, hfr_eq, _, hhv, hemb⟩ := geoInv_coord_emb G hgc
      exact ⟨hgc, hhv, by dsimp only [orig, dirE]; rw [hfr_eq]; exact hemb⟩
    lattice_nb := by
      intro u c₁ w c₂ h₁ h₂ hnorm
      exact (mem_neighbors_iff st u w).mpr (P.hlattice_nb u c₁ w c₂ h₁ h₂ hnorm)
  }

/-! ## Section 4: Computable Trace-Well-Formedness Checker (`verifyLeafWellFormed`) -/

/-- Pure-kernel computable well-formedness check for one replay round (`rdSteps`) starting from `st`:
verifies the four empirical trace guards from Cycle 8C (`hocc_ne`, `s ≥ 2` + `allowedS2Bool`,
D2 `allD2LatCoords`, and `.d2Z` `notouch` `(0, 3)` presence). -/
def checkRoundWellFormed (st : StripState) (rdSteps : List TraceStep) : Option StripState :=
  let latSteps := rdSteps.filter isLatticeStep
  let d2Steps := rdSteps.filter (fun s => !isLatticeStep s)
  let latChecked : Option (List (List (Int × Int) × List VId)) :=
    latSteps.foldl (fun acc step =>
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
      | _, _ => none) (some [])
  match latChecked with
  | none => none
  | some acts =>
    let stAfterLat : Option StripState :=
      if acts.isEmpty then some st
      else
        match acts.foldl (fun acc (miss, added) =>
          match acc with
          | some s => s.commitLatticeStep miss added
          | none => none) (some st) with
        | some s => some s.refreshAll
        | none => none
    match stAfterLat with
    | none => none
    | some s1 =>
      d2Steps.foldl (fun acc step =>
        match acc with
        | none => none
        | some s =>
          let d2Guard : Bool :=
            match step with
            | .d2Z _ true _ _ _ _ => (s.getAtCoord (0, 3)).isSome
            | .d2X1 _ _ _ => s.rigidSub != .Znt
            | _ => true
          if d2Guard then s.applyD2Step step else none) (some s1)

/-- Pure-kernel computable well-formedness check for an entire leaf certificate `(b, leaf)`. -/
def verifyLeafWellFormed (b : BucketId) (leaf : LeafCert) : Bool :=
  let rigidOk : Bool :=
    if (bucketSpec b).2.2.2.2 == .none then true
    else match leaf.fr with
      | some (3, R) => decide (5 ≤ R) && decide (R ≤ 7)
      | _ => false
  if !rigidOk then false
  else
    match StripState.initState b leaf.z leaf.fr with
    | none => false
    | some st0 =>
      if leaf.trace.isEmpty then true
      else
        let maxRd := leaf.trace.foldl (fun m s => max m (stepRound s)) 0
        ((List.range (maxRd + 1)).foldl (fun acc rd =>
          match acc with
          | none => none
          | some s =>
            let rdSteps := leaf.trace.filter (fun stp => stepRound stp == rd)
            if rdSteps.isEmpty then some s else checkRoundWellFormed s rdSteps) (some st0)).isSome

end Erdos1066.Lower5_19.Invariant

