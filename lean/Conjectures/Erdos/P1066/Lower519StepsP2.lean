import Conjectures.Erdos.P1066.Lower519Preservation
import Conjectures.Erdos.P1066.Lower519StepsP1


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

/-- Helper: `initSt4` preserves all fields except `v2c`, and registers exact flat-run `(p, q, t)` coords. -/
lemma initSt4_props {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {z : Nat} (fr : Option (Nat × Nat)) (hb : BucketHyp B b) (hz : z = B.zMask)
    (hfr_bounds : ∀ L R, fr = some (L, R) → L < R ∧ R ≤ 7) :
    let s4 := initSt4 b z fr
    let s3 := initSt3 b z fr
    let h := (bucketSpec b).1
    BasicInv s4 ∧
    (s4.h = s3.h ∧ s4.z = s3.z ∧ s4.flatRun = s3.flatRun ∧ s4.srAdj = s3.srAdj ∧
     s4.eL = s3.eL ∧ s4.eR = s3.eR ∧ s4.rigidSub = s3.rigidSub ∧
     s4.hasY1 = s3.hasY1 ∧ s4.hasWstar = s3.hasWstar ∧ s4.hasX1 = s3.hasX1 ∧ s4.hasY1nt = s3.hasY1nt ∧
     s4.verts = s3.verts ∧ s4.sel = s3.sel ∧ s4.edges = s3.edges ∧ s4.ext = s3.ext) ∧
    (∀ w c, (w, c) ∈ s4.v2c ↔
      ∃ L R, fr = some (L, R) ∧ (
        (∃ k, L ≤ k ∧ k ≤ R + 1 ∧ w = .p (k : Int) ∧ c = ((k : Int) - (L : Int), 0)) ∨
        (∃ j, L ≤ j ∧ j ≤ R ∧ w = .q j ∧ c = ((j : Int) - (L : Int), 1)) ∨
        (∃ i, isTDef h i = true ∧ L ≤ i ∧ i < R ∧ w = .t i ∧ c = ((i : Int) - (L : Int), 2)))) := by
  have h1 := initSt1_props fr hb hz
  have h2 := initSt2_props fr hb hz
  have h3 := initSt3_props fr hb hz
  dsimp only [initSt4, initSt4Step]
  set s3 := initSt3 b z fr
  clear_value s3
  set h := (bucketSpec b).1
  have hs3_vs : ∀ u, s3.hasVert u = true ↔ BaseValidVId h u := fun u => by
    rw [← h1.2.2.1 u]
    simp [StripState.hasVert, h3.2.1.2.2.2.2.2.2.2.2.2.2.2.1, h2.2.1.2.2.2.2.2.2.2.2.2.2.2.1]
  have hs3_v2c : s3.v2c = [] := h3.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases fr with
  | none =>
    refine ⟨h3.1, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    intro w c; simp [hs3_v2c]
  | some p =>
    rcases p with ⟨L, R⟩
    have ⟨hLR, hR7⟩ := hfr_bounds L R rfl
    -- Generic `regCoord` fold helper (when every `(f d, g d)` is disjoint from prior `v2c` and injective)
    have hreg_fold : ∀ (f : Nat → VId) (g : Nat → Int × Int) (cond : StripState → Nat → Bool)
        (l : List Nat) (s : StripState),
        BasicInv s →
        (∀ d ∈ l, cond s d = true → s.hasVert (f d) = true) →
        (∀ s' s'', s'.verts = s''.verts → ∀ d, cond s' d = cond s'' d) →
        (∀ d ∈ l, ∀ w c, (w, c) ∈ s.v2c → w ≠ f d ∧ c ≠ g d) →
        (∀ d1 d2, d1 ≠ d2 → f d1 ≠ f d2 ∧ g d1 ≠ g d2) →
        l.Nodup →
        let r := l.foldl (fun a d => if cond a d then a.regCoord (f d) (g d) else a) s
        BasicInv r ∧
        (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
         r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
         r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
         r.verts = s.verts ∧ r.sel = s.sel ∧ r.edges = s.edges ∧ r.ext = s.ext) ∧
        (∀ w c, (w, c) ∈ r.v2c ↔ (w, c) ∈ s.v2c ∨ ∃ d ∈ l, cond s d = true ∧ w = f d ∧ c = g d) := by
      intro f g cond l; induction l with
      | nil =>
        intro s hB _ _ _ _ _
        exact ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp⟩
      | cons a rest ih =>
        intro s hB hsub hcond hdisj hinj hnd
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons]
        by_cases hc : cond s a = true
        · rw [ite_eq_left hc]
          have hB' := basicInv_regCoord hB (g a) (hsub a (List.mem_cons_self ..) hc)
          have hf' := regCoord_fields s (f a) (g a)
          have hcond_eq : ∀ d, cond (s.regCoord (f a) (g a)) d = cond s d :=
            hcond _ _ hf'.2.2.2.2.2.2.2.2.2.2.2.1
          have hih := ih (s.regCoord (f a) (g a)) hB'
            (fun d hd hcd => by
              rw [hcond_eq] at hcd
              simpa [StripState.hasVert, hf'.2.2.2.2.2.2.2.2.2.2.2.1] using hsub d (List.mem_cons_of_mem a hd) hcd)
            hcond
            (fun d hd w cw hwc => by
              have hda : a ≠ d := fun heq => hnd.1 (heq ▸ hd)
              rcases (mem_v2c_regCoord s (f a) (g a) w cw).mp hwc with ⟨rfl, rfl⟩ | ⟨hm, _, _⟩
              · exact hinj a d hda
              · exact hdisj d (List.mem_cons_of_mem a hd) w cw hm)
            hinj hnd.2
          refine ⟨hih.1, ?_, fun w cw => ?_⟩
          · exact ⟨hih.2.1.1.trans hf'.1, hih.2.1.2.1.trans hf'.2.1, hih.2.1.2.2.1.trans hf'.2.2.1,
              hih.2.1.2.2.2.1.trans hf'.2.2.2.1, hih.2.1.2.2.2.2.1.trans hf'.2.2.2.2.1,
              hih.2.1.2.2.2.2.2.1.trans hf'.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.1,
              hih.2.1.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.1,
              hih.2.1.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.1,
              hih.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
          · rw [hih.2.2 w cw, mem_v2c_regCoord]
            simp only [hcond_eq, List.mem_cons]
            constructor
            · rintro ((⟨rfl, rfl⟩ | ⟨hm, _, _⟩) | ⟨d, hd, hcd, rfl, rfl⟩)
              · exact Or.inr ⟨a, Or.inl rfl, hc, rfl, rfl⟩
              · exact Or.inl hm
              · exact Or.inr ⟨d, Or.inr hd, hcd, rfl, rfl⟩
            · rintro (hm | ⟨d, rfl | hd, hcd, rfl, rfl⟩)
              · have hd_ne := hdisj a (List.mem_cons_self ..) w cw hm
                exact Or.inl (Or.inr ⟨hm, hd_ne.1, hd_ne.2⟩)
              · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inr ⟨d, hd, hcd, rfl, rfl⟩
        · rw [ite_eq_right hc]
          have hih := ih s hB (fun d hd => hsub d (List.mem_cons_of_mem a hd)) hcond
            (fun d hd => hdisj d (List.mem_cons_of_mem a hd)) hinj hnd.2
          refine ⟨hih.1, hih.2.1, fun w cw => ?_⟩
          rw [hih.2.2 w cw]; simp only [List.mem_cons]
          constructor
          · rintro (hm | ⟨d, hd, hcd, rfl, rfl⟩)
            · exact Or.inl hm
            · exact Or.inr ⟨d, Or.inr hd, hcd, rfl, rfl⟩
          · rintro (hm | ⟨d, rfl | hd, hcd, rfl, rfl⟩)
            · exact Or.inl hm
            · exact (hc hcd).elim
            · exact Or.inr ⟨d, hd, hcd, rfl, rfl⟩
    -- Loop 1: `.p (L + d)` at `(d, 0)`
    set sP := (List.range (R + 2 - L)).foldl (fun (a : StripState) d =>
      let k := L + d
      let pk := VId.p (Int.ofNat k)
      if a.hasVert pk then a.regCoord pk (Int.ofNat k - Int.ofNat L, 0) else a) s3
    have hP := hreg_fold (fun d => .p (Int.ofNat (L + d))) (fun d => (Int.ofNat (L + d) - Int.ofNat L, 0))
      (fun a d => a.hasVert (.p (Int.ofNat (L + d)))) (List.range (R + 2 - L)) s3 h3.1
      (fun _ _ h => h) (fun s' s'' hv d => by simp only [StripState.hasVert, hv])
      (fun _ _ _ _ hm => by rw [hs3_v2c] at hm; cases hm)
      (fun d1 d2 hne => ⟨fun h => by injection h with hi; have := Int.ofNat.inj hi; omega,
        fun h => by injection h with hi; change ((L + d1 : Nat) : Int) - (L : Int) = ((L + d2 : Nat) : Int) - (L : Int) at hi; omega⟩)
      List.nodup_range
    have hP_v : sP.verts = s3.verts := hP.2.1.2.2.2.2.2.2.2.2.2.2.2.1
    have hsP_vs : ∀ u, sP.hasVert u = true ↔ BaseValidVId h u := fun u => by
      rw [← hs3_vs u]; simp only [StripState.hasVert, hP_v]
    have hsP_v2c : ∀ w c, (w, c) ∈ sP.v2c ↔
        ∃ k, L ≤ k ∧ k ≤ R + 1 ∧ w = .p (k : Int) ∧ c = ((k : Int) - (L : Int), 0) := by
      intro w c; rw [hP.2.2 w c]; simp only [hs3_v2c, List.not_mem_nil, false_or, List.mem_range]
      constructor
      · rintro ⟨d, hd, _, rfl, rfl⟩
        exact ⟨L + d, by omega, by omega, rfl, rfl⟩
      · rintro ⟨k, hLk, hkR, rfl, rfl⟩
        refine ⟨k - L, by omega, ?_, ?_, ?_⟩
        · rw [hs3_vs]; simp only [BaseValidVId]; change -1 ≤ ((L + (k - L) : Nat) : Int) ∧ ((L + (k - L) : Nat) : Int) ≤ 8; omega
        · congr 1; change (k : Int) = ((L + (k - L) : Nat) : Int); omega
        · congr 1; change (k : Int) - (L : Int) = ((L + (k - L) : Nat) : Int) - (L : Int); omega
    -- Loop 2: `.q (L + d)` at `(d, 1)`
    set sQ := (List.range (R + 1 - L)).foldl (fun (a : StripState) d =>
      let k := L + d
      let qk := VId.q k
      if a.hasVert qk then a.regCoord qk (Int.ofNat k - Int.ofNat L, 1) else a) sP
    have hQ := hreg_fold (fun d => .q (L + d)) (fun d => (Int.ofNat (L + d) - Int.ofNat L, 1))
      (fun a d => a.hasVert (.q (L + d))) (List.range (R + 1 - L)) sP hP.1
      (fun _ _ h => h) (fun s' s'' hv d => by simp only [StripState.hasVert, hv])
      (fun d _ w c hm => by
        obtain ⟨k, _, _, rfl, rfl⟩ := (hsP_v2c w c).mp hm
        exact ⟨fun h => VId.noConfusion h, fun h => by injection h with _ h2; cases h2⟩)
      (fun d1 d2 hne => ⟨fun h => by injection h with hi; omega,
        fun h => by injection h with hi; change ((L + d1 : Nat) : Int) - (L : Int) = ((L + d2 : Nat) : Int) - (L : Int) at hi; omega⟩)
      List.nodup_range
    have hQ_v : sQ.verts = sP.verts := hQ.2.1.2.2.2.2.2.2.2.2.2.2.2.1
    have hsQ_vs : ∀ u, sQ.hasVert u = true ↔ BaseValidVId h u := fun u => by
      rw [← hsP_vs u]; simp only [StripState.hasVert, hQ_v]
    have hsQ_v2c : ∀ w c, (w, c) ∈ sQ.v2c ↔
        (∃ k, L ≤ k ∧ k ≤ R + 1 ∧ w = .p (k : Int) ∧ c = ((k : Int) - (L : Int), 0)) ∨
        (∃ j, L ≤ j ∧ j ≤ R ∧ w = .q j ∧ c = ((j : Int) - (L : Int), 1)) := by
      intro w c; rw [hQ.2.2 w c, hsP_v2c]; simp only [List.mem_range]
      constructor
      · rintro (hp | ⟨d, hd, _, rfl, rfl⟩)
        · exact Or.inl hp
        · exact Or.inr ⟨L + d, by omega, by omega, rfl, rfl⟩
      · rintro (hp | ⟨j, hLj, hjR, rfl, rfl⟩)
        · exact Or.inl hp
        · refine Or.inr ⟨j - L, by omega, ?_, ?_, ?_⟩
          · rw [hsP_vs]; simp only [BaseValidVId]; omega
          · congr 1; omega
          · congr 1; change (j : Int) - (L : Int) = ((L + (j - L) : Nat) : Int) - (L : Int); omega
    -- Loop 3: `.t (L + d)` at `(d, 2)` when `isTDef h (L + d)`
    have hT := hreg_fold (fun d => .t (L + d)) (fun d => (Int.ofNat (L + d) - Int.ofNat L, 2))
      (fun _ d => isTDef h (L + d)) (List.range (R - L)) sQ hQ.1
      (fun d _ htd => (hsQ_vs _).mpr htd) (fun _ _ _ _ => rfl)
      (fun d _ w c hm => by
        rcases (hsQ_v2c w c).mp hm with ⟨k, _, _, rfl, rfl⟩ | ⟨j, _, _, rfl, rfl⟩
        · exact ⟨fun h => VId.noConfusion h, fun h => by injection h with _ h2; cases h2⟩
        · exact ⟨fun h => VId.noConfusion h, fun h => by injection h with _ h2; cases h2⟩)
      (fun d1 d2 hne => ⟨fun h => by injection h with hi; omega,
        fun h => by injection h with hi; change ((L + d1 : Nat) : Int) - (L : Int) = ((L + d2 : Nat) : Int) - (L : Int) at hi; omega⟩)
      List.nodup_range
    refine ⟨hT.1, ?_, fun w c => ?_⟩
    · exact ⟨hT.2.1.1.trans (hQ.2.1.1.trans hP.2.1.1),
        hT.2.1.2.1.trans (hQ.2.1.2.1.trans hP.2.1.2.1),
        hT.2.1.2.2.1.trans (hQ.2.1.2.2.1.trans hP.2.1.2.2.1),
        hT.2.1.2.2.2.1.trans (hQ.2.1.2.2.2.1.trans hP.2.1.2.2.2.1),
        hT.2.1.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.1.trans hP.2.1.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.2.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hQ.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hP.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        hT.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hQ.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hP.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
    · rw [hT.2.2 w c, hsQ_v2c]; simp only [Option.some.injEq, Prod.mk.injEq, List.mem_range]
      constructor
      · rintro ((hp | hq) | ⟨d, hd, htd, rfl, rfl⟩)
        · exact ⟨L, R, ⟨rfl, rfl⟩, Or.inl hp⟩
        · exact ⟨L, R, ⟨rfl, rfl⟩, Or.inr (Or.inl hq)⟩
        · exact ⟨L, R, ⟨rfl, rfl⟩, Or.inr (Or.inr ⟨L + d, htd, by omega, by omega, rfl, rfl⟩)⟩
      · rintro ⟨L', R', ⟨rfl, rfl⟩, hp | hq | ⟨i, htd, hLi, hiR, rfl, rfl⟩⟩
        · exact Or.inl (Or.inl hp)
        · exact Or.inl (Or.inr hq)
        · refine Or.inr ⟨i - L, by omega, ?_, ?_, ?_⟩
          · rwa [show L + (i - L) = i by omega]
          · congr 1; omega
          · congr 1; change (i : Int) - (L : Int) = ((L + (i - L) : Nat) : Int) - (L : Int); omega

set_option maxHeartbeats 4000000 in
/-- Helper: `initSt5` satisfies `GeoInv B b (defaultD2 B)`. -/
lemma initSt5_geoInv {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {z : Nat} {fr : Option (Nat × Nat)}
    (hb : BucketHyp B b) (hz : z = B.zMask)
    (hvalid : isValidHZ (bucketSpec b).1 z = true)
    (hfr_ok : ∀ L R, fr = some (L, R) → L < R ∧ R ≤ 7 ∧ ∀ d, d < R - L → z0 z (L + 1 + d) = true)
    (hrigid : (bucketSpec b).2.2.2.2 ≠ .none → ∃ R, 5 ≤ R ∧ R ≤ 7 ∧ fr = some (3, R)) :
    GeoInv B b (defaultD2 B) (initSt5 b z fr) := by
  classical
  have h1 := initSt1_props fr hb hz
  have h2 := initSt2_props fr hb hz
  have h3 := initSt3_props fr hb hz
  have h4 := initSt4_props fr hb hz (fun L R hf => ⟨(hfr_ok L R hf).1, (hfr_ok L R hf).2.1⟩)
  set s1 := initSt1 b z fr
  set s2 := initSt2 b z fr
  set s3 := initSt3 b z fr
  set s4 := initSt4 b z fr
  set s5 := initSt5 b z fr
  set h := (bucketSpec b).1
  set srAdj := (bucketSpec b).2.1
  set eL := (bucketSpec b).2.2.1
  set eR := (bucketSpec b).2.2.2.1
  set rigidSub := (bucketSpec b).2.2.2.2
  have hs5_eq_step : s5 = initSt5Step h srAdj eL eR fr s4 := rfl
  clear_value s1 s2 s3 s4 s5
  have hh_eq : h = B.hOpt := hb.hh.symm
  -- Pull `s4` metadata, `verts`, `sel`, `edges`, `ext`, `v2c` cleanly
  have hs4_m : s4.h = h ∧ s4.z = z ∧ s4.flatRun = fr ∧ s4.srAdj = srAdj ∧
      s4.eL = eL ∧ s4.eR = eR ∧ s4.rigidSub = rigidSub ∧
      s4.hasY1 = false ∧ s4.hasWstar = false ∧ s4.hasX1 = false ∧ s4.hasY1nt = false :=
    ⟨h4.2.1.1.trans (h3.2.1.1.trans h2.2.1.1),
     h4.2.1.2.1.trans (h3.2.1.2.1.trans h2.2.1.2.1),
     h4.2.1.2.2.1.trans (h3.2.1.2.2.1.trans h2.2.1.2.2.1),
     h4.2.1.2.2.2.1.trans (h3.2.1.2.2.2.1.trans h2.2.1.2.2.2.1),
     h4.2.1.2.2.2.2.1.trans (h3.2.1.2.2.2.2.1.trans h2.2.1.2.2.2.2.1),
     h4.2.1.2.2.2.2.2.1.trans (h3.2.1.2.2.2.2.2.1.trans h2.2.1.2.2.2.2.2.1),
     h4.2.1.2.2.2.2.2.2.1.trans (h3.2.1.2.2.2.2.2.2.1.trans h2.2.1.2.2.2.2.2.2.1),
     h4.2.1.2.2.2.2.2.2.2.1.trans (h3.2.1.2.2.2.2.2.2.2.1.trans h2.2.1.2.2.2.2.2.2.2.1),
     h4.2.1.2.2.2.2.2.2.2.2.1.trans (h3.2.1.2.2.2.2.2.2.2.2.1.trans h2.2.1.2.2.2.2.2.2.2.2.1),
     h4.2.1.2.2.2.2.2.2.2.2.2.1.trans (h3.2.1.2.2.2.2.2.2.2.2.2.1.trans h2.2.1.2.2.2.2.2.2.2.2.2.1),
     h4.2.1.2.2.2.2.2.2.2.2.2.2.1.trans (h3.2.1.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.1.2.2.2.2.2.2.2.2.2.2.1)⟩
  have hs4_verts : s4.verts = s1.verts :=
    h4.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans (h3.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)
  have hs4_edges : s4.edges = s2.edges :=
    h4.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h3.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs4_ext : s4.ext = s2.ext :=
    h4.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h3.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs4_vs : ∀ u, s4.hasVert u = true ↔ BaseValidVId h u := fun u => by
    rw [← h1.2.2.1 u]; simp [StripState.hasVert, hs4_verts]
  have hs4_sel : ∀ u, s4.isSel u = true ↔ BaseValidVId h u ∧ isRS u = false ∧ u ≠ .p 8 ∧ u ≠ .q 7 := fun u => by
    have hs3s := h3.2.2 u
    have : s4.isSel u = s3.isSel u := by simp [StripState.isSel, h4.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [this, hs3s, ← h1.2.2.1 u]; simp [StripState.hasVert, h2.2.1.2.2.2.2.2.2.2.2.2.2.2.1]
  have hs4_he : ∀ u v, s4.hasEdge u v = s2.hasEdge u v := fun u v => by simp [StripState.hasEdge, hs4_edges]
  have hs4_ge : ∀ u, s4.getExt u = s2.getExt u := fun u => by simp [StripState.getExt, hs4_ext]
  -- Flat run soundness (depends only on `fr`)
  have hfr_sound : ∀ L R, fr = some (L, R) → IsFlatRun B L R := by
    intro L R hfr
    have ⟨hLR, hR7, hz_all⟩ := hfr_ok L R hfr
    refine ⟨hLR, hR7, fun j hLj hjR => ?_⟩
    have hzj := hz_all (j - (L + 1)) (by omega)
    rw [show L + 1 + (j - (L + 1)) = j by omega] at hzj
    exact (B.z0_iff j (by omega) (by omega)).mp (hz ▸ hzj)
  -- `rigidSub ≠ .none` forces `h = some 2, srAdj = some true, eL = some true, eR = some true`
  have hrigid_spec : rigidSub ≠ .none →
      h = some 2 ∧ srAdj = some true ∧ eL = some true ∧ eR = some true := by
    cases b <;> simp [h, srAdj, eL, eR, rigidSub, bucketSpec]
  -- Helper: lift `SpeculativeEdge` from `s2` (`s2.v2c = []`) to any state with matching `h` and `flatRun`
  have hspec_s2 : ∀ (st' : StripState), st'.h = h → st'.flatRun = fr →
      ∀ u v, SpeculativeEdge B s2 (defaultD2 B) u v → SpeculativeEdge B st' (defaultD2 B) u v := by
    intro st' hh' hfr' u v hsp
    have hs2_v2c : s2.v2c = [] := h2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hnone : ∀ a, s2.getCoord a = none := fun a => by simp [StripState.getCoord, hs2_v2c]
    have lift : ∀ (a b : VId),
        ((a = .p (-1) ∧ b = .q 0) ∨
         (∃ i, b = .t i ∧ isTDef s2.h i = true ∧ (canonicalEmb B s2.flatRun (defaultD2 B) a = some (B.rPt i) ∨ canonicalEmb B s2.flatRun (defaultD2 B) a = some (B.sPt (i + 1)))) ∨
         (∃ L R cw k, s2.flatRun = some (L, R) ∧ isLat a = true ∧ s2.getCoord a = some cw ∧ b = .q k ∧
           ((1 ≤ L ∧ k = L - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
            (R + 1 ≤ 7 ∧ k = R + 1 ∧ eisNorm2 cw ((R : Int) - (L : Int) + 1, 1) = 1))) ∨
         (a = .d2 1 ∧ b = .t 1) ∨
         (a = .d2 3 ∧ b = .lat (-1) 3)) →
        ((a = .p (-1) ∧ b = .q 0) ∨
         (∃ i, b = .t i ∧ isTDef st'.h i = true ∧ (canonicalEmb B st'.flatRun (defaultD2 B) a = some (B.rPt i) ∨ canonicalEmb B st'.flatRun (defaultD2 B) a = some (B.sPt (i + 1)))) ∨
         (∃ L R cw k, st'.flatRun = some (L, R) ∧ isLat a = true ∧ st'.getCoord a = some cw ∧ b = .q k ∧
           ((1 ≤ L ∧ k = L - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
            (R + 1 ≤ 7 ∧ k = R + 1 ∧ eisNorm2 cw ((R : Int) - (L : Int) + 1, 1) = 1))) ∨
         (a = .d2 1 ∧ b = .t 1) ∨
         (a = .d2 3 ∧ b = .lat (-1) 3)) := by
      intro a b h1'
      rcases h1' with h1' | ⟨i, h1', h2', h3'⟩ | ⟨_, _, _, _, _, _, hc, _⟩ | h1' | h1'
      · exact Or.inl h1'
      · exact Or.inr (Or.inl ⟨i, h1', by rw [hh', ← h2.2.1.1]; exact h2', by rw [hfr', ← h2.2.1.2.2.1]; exact h3'⟩)
      · rw [hnone] at hc; cases hc
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h1')))
    exact hsp.elim (fun h1' => Or.inl (lift u v h1')) (fun h1' => Or.inr (lift v u h1'))
  -- Exact characterization of `s5` relative to `s4`
  have hs5_char :
      BasicInv s5 ∧
      (s5.h = h ∧ s5.z = z ∧ s5.flatRun = fr ∧ s5.srAdj = srAdj ∧
       s5.eL = eL ∧ s5.eR = eR ∧ s5.rigidSub = rigidSub ∧
       s5.hasY1 = false ∧ s5.hasWstar = false ∧ s5.hasX1 = false ∧ s5.hasY1nt = false ∧
       s5.verts = s1.verts) ∧
      (∀ u, s5.isSel u = true ↔
        s4.isSel u = true ∨
        (∃ h0 sr, h = some h0 ∧ srAdj = some sr ∧ (h0 = 2 ∨ h0 = 3) ∧ (u = .s h0 ∨ u = .r (h0 + 1)))) ∧
      (∀ u, s5.hasVert u = true →
        s5.getExt u =
          if (∃ h0 sr, h = some h0 ∧ srAdj = some sr ∧ (h0 = 2 ∨ h0 = 3) ∧ (u = .s h0 ∨ u = .r (h0 + 1)))
          then 2 else s4.getExt u) ∧
      (∀ u v, s5.hasEdge u v = true →
        (∃ x y, canonicalEmb B fr (defaultD2 B) u = some x ∧
          canonicalEmb B fr (defaultD2 B) v = some y ∧ dist x y = 1) ∨
        SpeculativeEdge B s5 (defaultD2 B) u v) ∧
      (∀ u v, s4.hasEdge u v = true → s5.hasEdge u v = true ∨
        (∃ h0, h = some h0 ∧ (h0 = 2 ∨ h0 = 3) ∧
          ((eL = some false ∧ ((u = .s h0 ∧ v = .t (h0 - 1)) ∨ (u = .t (h0 - 1) ∧ v = .s h0))) ∨
           (eR = some false ∧ ((u = .r (h0 + 1) ∧ v = .t (h0 + 1)) ∨ (u = .t (h0 + 1) ∧ v = .r (h0 + 1))))))) ∧
      (∀ h0 sr, h = some h0 → srAdj = some sr → (h0 = 2 ∨ h0 = 3) →
        (eL ≠ some false → s5.hasEdge (.s h0) (.t (h0 - 1)) = true) ∧
        (eR ≠ some false → s5.hasEdge (.r (h0 + 1)) (.t (h0 + 1)) = true) ∧
        (sr = true → s5.hasEdge (.s h0) (.r (h0 + 1)) = true)) ∧
      (∀ u i, s5.hasEdge u (.t i) = true → isRS u = true → u = .r i ∨ u = .s (i + 1)) ∧
      (∀ w c, (w, c) ∈ s4.v2c → (w, c) ∈ s5.v2c) ∧
      (∀ w c, (w, c) ∈ s5.v2c → BaseCoordOk s5 w c) ∧
      (rigidSub ≠ .none → s5.getCoord (.r 3) = some (-1, 2)) := by
    -- Helper: `bucketSpec` always gives `srAdj = some _` whenever `h = some 2 ∨ h = some 3`
    have hsr_some : ∀ h0, h = some h0 → (h0 = 2 ∨ h0 = 3) → srAdj.isSome = true := by
      cases b <;> simp [h, srAdj, bucketSpec]
    -- Split cleanly on whether `(h, srAdj) = (some h0, some sr)` with `h0 ∈ {2, 3}`
    by_cases hcond : ∃ h0 sr, h = some h0 ∧ srAdj = some sr ∧ (h0 = 2 ∨ h0 = 3)
    ·
          rcases hcond with ⟨h0, sr, hh_c, hsr_c, hh23⟩
          have h23 : (h0 == 2 || h0 == 3) = true := by rcases hh23 with rfl | rfl <;> rfl
          set sh := VId.s h0
          set rhp1 := VId.r (h0 + 1)
          set tL := VId.t (h0 - 1)
          set tR := VId.t (h0 + 1)
          have hsh_v : s4.hasVert sh = true := (hs4_vs sh).mpr ⟨by omega, by omega, Or.inr hh_c⟩
          have hrh_v : s4.hasVert rhp1 = true := (hs4_vs rhp1).mpr ⟨by omega, by omega, Or.inr (by rw [hh_c]; rfl)⟩
          have htL_td : isTDef h (h0 - 1) = true := (isTDef_iff h (h0 - 1)).mpr ⟨by omega, by omega, by rw [hh_c]; intro heq; injection heq with h'; omega⟩
          have htR_td : isTDef h (h0 + 1) = true := (isTDef_iff h (h0 + 1)).mpr ⟨by omega, by omega, by rw [hh_c]; intro heq; injection heq with h'; omega⟩
          have htL_v : s4.hasVert tL = true := (hs4_vs tL).mpr htL_td
          have htR_v : s4.hasVert tR = true := (hs4_vs tR).mpr htR_td
          -- Stage 5a: `minExt` + `addSel`
          set sA := (((s4.minExt sh 2).minExt rhp1 2).addSel sh).addSel rhp1
          have hsA_B : BasicInv sA :=
            basicInv_addSel (basicInv_addSel (basicInv_minExt (basicInv_minExt h4.1 sh 2) rhp1 2) hsh_v)
              (by simpa only [StripState.hasVert, (addSel_fields _ sh).2.2.2.2.2.2.2.2.2.2.2.1, StripState.minExt] using hrh_v)
          have hsA_f : sA.h = h ∧ sA.z = z ∧ sA.flatRun = fr ∧ sA.srAdj = srAdj ∧
              sA.eL = eL ∧ sA.eR = eR ∧ sA.rigidSub = rigidSub ∧
              sA.hasY1 = false ∧ sA.hasWstar = false ∧ sA.hasX1 = false ∧ sA.hasY1nt = false ∧
              sA.verts = s4.verts ∧ sA.edges = s4.edges ∧ sA.v2c = s4.v2c := by
            have hf1 := addSel_fields ((s4.minExt sh 2).minExt rhp1 2) sh
            have hf2 := addSel_fields (((s4.minExt sh 2).minExt rhp1 2).addSel sh) rhp1
            exact ⟨hf2.1.trans (hf1.1.trans hs4_m.1), hf2.2.1.trans (hf1.2.1.trans hs4_m.2.1),
              hf2.2.2.1.trans (hf1.2.2.1.trans hs4_m.2.2.1), hf2.2.2.2.1.trans (hf1.2.2.2.1.trans hs4_m.2.2.2.1),
              hf2.2.2.2.2.1.trans (hf1.2.2.2.2.1.trans hs4_m.2.2.2.2.1), hf2.2.2.2.2.2.1.trans (hf1.2.2.2.2.2.1.trans hs4_m.2.2.2.2.2.1),
              hf2.2.2.2.2.2.2.1.trans (hf1.2.2.2.2.2.2.1.trans hs4_m.2.2.2.2.2.2.1),
              hf2.2.2.2.2.2.2.2.1.trans (hf1.2.2.2.2.2.2.2.1.trans hs4_m.2.2.2.2.2.2.2.1),
              hf2.2.2.2.2.2.2.2.2.1.trans (hf1.2.2.2.2.2.2.2.2.1.trans hs4_m.2.2.2.2.2.2.2.2.1),
              hf2.2.2.2.2.2.2.2.2.2.1.trans (hf1.2.2.2.2.2.2.2.2.2.1.trans hs4_m.2.2.2.2.2.2.2.2.2.1),
              hf2.2.2.2.2.2.2.2.2.2.2.1.trans (hf1.2.2.2.2.2.2.2.2.2.2.1.trans hs4_m.2.2.2.2.2.2.2.2.2.2),
              hf2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.1,
              hf2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
          have hsA_ext : ∀ u, s4.hasVert u = true →
              sA.getExt u = if (u = sh ∨ u = rhp1) then 2 else s4.getExt u := by
            intro u hu
            have hf1 := addSel_fields ((s4.minExt sh 2).minExt rhp1 2) sh
            have hf2 := addSel_fields (((s4.minExt sh 2).minExt rhp1 2).addSel sh) rhp1
            have hext : sA.ext = ((s4.minExt sh 2).minExt rhp1 2).ext :=
              hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hBm1 := basicInv_minExt h4.1 sh 2
            change StripState.getExt sA u = _
            rw [show sA.getExt u = ((s4.minExt sh 2).minExt rhp1 2).getExt u by simp [StripState.getExt, hext]]
            rw [getExt_minExt hBm1.ext_nodup hBm1.ext_keys rhp1 2 u hu,
                getExt_minExt h4.1.ext_nodup h4.1.ext_keys sh 2 u hu]
            have hsh_5 : s4.getExt sh = 5 := by
              rw [hs4_ge, h2.2.2.1 sh rfl]
              exact h1.2.2.2.1.2.2.2.2.2.2 h0 (by omega) (by omega) (by simpa [StripState.hasVert, hs4_verts] using hsh_v)
            have hrh_5 : s4.getExt rhp1 = 5 := by
              rw [hs4_ge, h2.2.2.1 rhp1 rfl]
              exact h1.2.2.2.1.2.2.2.2.2.1 (h0 + 1) (by omega) (by omega) (by simpa [StripState.hasVert, hs4_verts] using hrh_v)
            by_cases hur : u = rhp1
            · subst hur; rw [ite_eq_left rfl, ite_eq_right (fun h => VId.noConfusion h : rhp1 ≠ sh), hrh_5, ite_eq_left (Or.inr rfl)]; rfl
            · by_cases hus : u = sh
              · subst hus; rw [ite_eq_right hur, ite_eq_left rfl, hsh_5, ite_eq_left (Or.inl rfl)]; rfl
              · rw [ite_eq_right hur, ite_eq_right hus, ite_eq_right (not_or.mpr ⟨hus, hur⟩)]
          have hsA_sel : ∀ u, sA.isSel u = true ↔ s4.isSel u = true ∨ u = sh ∨ u = rhp1 := by
            intro u; rw [isSel_addSel, isSel_addSel]
            simp only [StripState.minExt, StripState.isSel]
            constructor
            · rintro (rfl | rfl | hs); exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl); exact Or.inl hs
            · rintro (hs | rfl | rfl); exact Or.inr (Or.inr hs); exact Or.inr (Or.inl rfl); exact Or.inl rfl
          -- Stage 5b: edge adjustments (`sB1`, `sB2`, `sB`)
          set sB1 := if eL == some false then sA.removeEdge sh tL else sA.addEdge sh tL
          set sB2 := if eR == some false then sB1.removeEdge rhp1 tR else sB1.addEdge rhp1 tR
          set sB  := if sr then sB2.addEdge sh rhp1 else sB2
          have hsA_hv : ∀ u, sA.hasVert u = s4.hasVert u := fun u => by simp [StripState.hasVert, hsA_f.2.2.2.2.2.2.2.2.2.2.2.1]
          have hsB1_B : BasicInv sB1 := by
            dsimp only [sB1]; split_ifs
            · exact basicInv_removeEdge hsA_B sh tL
            · exact basicInv_addEdge hsA_B (by rw [hsA_hv]; exact hsh_v) (by rw [hsA_hv]; exact htL_v)
          have hsB1_f : sB1.h = sA.h ∧ sB1.z = sA.z ∧ sB1.flatRun = sA.flatRun ∧ sB1.srAdj = sA.srAdj ∧
              sB1.eL = sA.eL ∧ sB1.eR = sA.eR ∧ sB1.rigidSub = sA.rigidSub ∧
              sB1.hasY1 = sA.hasY1 ∧ sB1.hasWstar = sA.hasWstar ∧ sB1.hasX1 = sA.hasX1 ∧ sB1.hasY1nt = sA.hasY1nt ∧
              sB1.verts = sA.verts ∧ sB1.sel = sA.sel ∧ sB1.ext = sA.ext ∧ sB1.v2c = sA.v2c := by
            dsimp only [sB1]; split_ifs
            · exact removeEdge_fields sA sh tL
            · exact addEdge_fields sA sh tL
          have hsB1_hv : ∀ u, sB1.hasVert u = s4.hasVert u := fun u => by
            rw [← hsA_hv u]; simp [StripState.hasVert, hsB1_f.2.2.2.2.2.2.2.2.2.2.2.1]
          have hsB2_B : BasicInv sB2 := by
            dsimp only [sB2]; split_ifs
            · exact basicInv_removeEdge hsB1_B rhp1 tR
            · exact basicInv_addEdge hsB1_B (by rw [hsB1_hv]; exact hrh_v) (by rw [hsB1_hv]; exact htR_v)
          have hsB2_f : sB2.h = sB1.h ∧ sB2.z = sB1.z ∧ sB2.flatRun = sB1.flatRun ∧ sB2.srAdj = sB1.srAdj ∧
              sB2.eL = sB1.eL ∧ sB2.eR = sB1.eR ∧ sB2.rigidSub = sB1.rigidSub ∧
              sB2.hasY1 = sB1.hasY1 ∧ sB2.hasWstar = sB1.hasWstar ∧ sB2.hasX1 = sB1.hasX1 ∧ sB2.hasY1nt = sB1.hasY1nt ∧
              sB2.verts = sB1.verts ∧ sB2.sel = sB1.sel ∧ sB2.ext = sB1.ext ∧ sB2.v2c = sB1.v2c := by
            dsimp only [sB2]; split_ifs
            · exact removeEdge_fields sB1 rhp1 tR
            · exact addEdge_fields sB1 rhp1 tR
          have hsB2_hv : ∀ u, sB2.hasVert u = s4.hasVert u := fun u => by
            rw [← hsB1_hv u]; simp [StripState.hasVert, hsB2_f.2.2.2.2.2.2.2.2.2.2.2.1]
          have hsB_B : BasicInv sB := by
            dsimp only [sB]; split_ifs
            · exact basicInv_addEdge hsB2_B (by rw [hsB2_hv]; exact hsh_v) (by rw [hsB2_hv]; exact hrh_v)
            · exact hsB2_B
          have hsB_f : sB.h = sB2.h ∧ sB.z = sB2.z ∧ sB.flatRun = sB2.flatRun ∧ sB.srAdj = sB2.srAdj ∧
              sB.eL = sB2.eL ∧ sB.eR = sB2.eR ∧ sB.rigidSub = sB2.rigidSub ∧
              sB.hasY1 = sB2.hasY1 ∧ sB.hasWstar = sB2.hasWstar ∧ sB.hasX1 = sB2.hasX1 ∧ sB.hasY1nt = sB2.hasY1nt ∧
              sB.verts = sB2.verts ∧ sB.sel = sB2.sel ∧ sB.ext = sB2.ext ∧ sB.v2c = sB2.v2c := by
            dsimp only [sB]; split_ifs
            · exact addEdge_fields sB2 sh rhp1
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          -- Combine metadata for `sB`
          have hsB_meta : sB.h = h ∧ sB.z = z ∧ sB.flatRun = fr ∧ sB.srAdj = srAdj ∧
              sB.eL = eL ∧ sB.eR = eR ∧ sB.rigidSub = rigidSub ∧
              sB.hasY1 = false ∧ sB.hasWstar = false ∧ sB.hasX1 = false ∧ sB.hasY1nt = false ∧
              sB.verts = s4.verts ∧ sB.sel = sA.sel ∧ sB.ext = sA.ext ∧ sB.v2c = s4.v2c :=
            ⟨hsB_f.1.trans (hsB2_f.1.trans (hsB1_f.1.trans hsA_f.1)),
             hsB_f.2.1.trans (hsB2_f.2.1.trans (hsB1_f.2.1.trans hsA_f.2.1)),
             hsB_f.2.2.1.trans (hsB2_f.2.2.1.trans (hsB1_f.2.2.1.trans hsA_f.2.2.1)),
             hsB_f.2.2.2.1.trans (hsB2_f.2.2.2.1.trans (hsB1_f.2.2.2.1.trans hsA_f.2.2.2.1)),
             hsB_f.2.2.2.2.1.trans (hsB2_f.2.2.2.2.1.trans (hsB1_f.2.2.2.2.1.trans hsA_f.2.2.2.2.1)),
             hsB_f.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.1.trans (hsB1_f.2.2.2.2.2.1.trans hsA_f.2.2.2.2.2.1)),
             hsB_f.2.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.2.1.trans (hsB1_f.2.2.2.2.2.2.1.trans hsA_f.2.2.2.2.2.2.1)),
             hsB_f.2.2.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.2.2.1.trans (hsB1_f.2.2.2.2.2.2.2.1.trans hsA_f.2.2.2.2.2.2.2.1)),
             hsB_f.2.2.2.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.2.2.2.1.trans (hsB1_f.2.2.2.2.2.2.2.2.1.trans hsA_f.2.2.2.2.2.2.2.2.1)),
             hsB_f.2.2.2.2.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.2.2.2.2.1.trans (hsB1_f.2.2.2.2.2.2.2.2.2.1.trans hsA_f.2.2.2.2.2.2.2.2.2.1)),
             hsB_f.2.2.2.2.2.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.2.2.2.2.2.1.trans (hsB1_f.2.2.2.2.2.2.2.2.2.2.1.trans hsA_f.2.2.2.2.2.2.2.2.2.2.1)),
             hsB_f.2.2.2.2.2.2.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.2.2.2.2.2.2.1.trans (hsB1_f.2.2.2.2.2.2.2.2.2.2.2.1.trans hsA_f.2.2.2.2.2.2.2.2.2.2.2.1)),
             hsB_f.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsB1_f.2.2.2.2.2.2.2.2.2.2.2.2.1),
             hsB_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hsB2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsB1_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             hsB_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hsB2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hsB1_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hsA_f.2.2.2.2.2.2.2.2.2.2.2.2.2))⟩
          -- Edge properties of `sB`
          have hsB_edge_src : ∀ u v, sB.hasEdge u v = true →
              s4.hasEdge u v = true ∨
              ((u = sh ∧ v = tL) ∨ (u = tL ∧ v = sh)) ∨
              ((u = rhp1 ∧ v = tR) ∨ (u = tR ∧ v = rhp1)) ∨
              (sr = true ∧ ((u = sh ∧ v = rhp1) ∨ (u = rhp1 ∧ v = sh))) := by
            intro u v huv
            have h1' : sB2.hasEdge u v = true ∨ (sr = true ∧ ((u = sh ∧ v = rhp1) ∨ (u = rhp1 ∧ v = sh))) := by
              dsimp only [sB] at huv; by_cases hsr : sr = true
              · rw [ite_eq_left hsr, hasEdge_addEdge] at huv
                rcases huv with ⟨_, hpair⟩ | h2'; exact Or.inr ⟨hsr, hpair⟩; exact Or.inl h2'
              · rw [ite_eq_right hsr] at huv; exact Or.inl huv
            rcases h1' with h2' | hsrp
            · have h2'' : sB1.hasEdge u v = true ∨ ((u = rhp1 ∧ v = tR) ∨ (u = tR ∧ v = rhp1)) := by
                dsimp only [sB2] at h2'; split_ifs at h2'
                · exact Or.inl ((hasEdge_removeEdge ..).mp h2').1
                · rcases (hasEdge_addEdge ..).mp h2' with ⟨_, hp⟩ | h1''; exact Or.inr hp; exact Or.inl h1''
              rcases h2'' with h1'' | hrp
              · have h0'' : s4.hasEdge u v = true ∨ ((u = sh ∧ v = tL) ∨ (u = tL ∧ v = sh)) := by
                  dsimp only [sB1] at h1''; split_ifs at h1''
                  · exact Or.inl (by simpa [StripState.hasEdge, hsA_f.2.2.2.2.2.2.2.2.2.2.2.2.1] using ((hasEdge_removeEdge ..).mp h1'').1)
                  · rcases (hasEdge_addEdge ..).mp h1'' with ⟨_, hp⟩ | h0'
                    · exact Or.inr hp
                    · exact Or.inl (by simpa [StripState.hasEdge, hsA_f.2.2.2.2.2.2.2.2.2.2.2.2.1] using h0')
                rcases h0'' with h0 | hsp; exact Or.inl h0; exact Or.inr (Or.inl hsp)
              · exact Or.inr (Or.inr (Or.inl hrp))
            · exact Or.inr (Or.inr (Or.inr hsrp))
          have hsB_mono : ∀ u v, s4.hasEdge u v = true → sB.hasEdge u v = true ∨
              (eL = some false ∧ ((u = sh ∧ v = tL) ∨ (u = tL ∧ v = sh))) ∨
              (eR = some false ∧ ((u = rhp1 ∧ v = tR) ∨ (u = tR ∧ v = rhp1))) := by
            intro u v huv
            have hA : sA.hasEdge u v = true := by simpa [StripState.hasEdge, hsA_f.2.2.2.2.2.2.2.2.2.2.2.2.1] using huv
            have h1' : sB1.hasEdge u v = true ∨ (eL = some false ∧ ((u = sh ∧ v = tL) ∨ (u = tL ∧ v = sh))) := by
              dsimp only [sB1]; by_cases heLf : (eL == some false) = true
              · rw [ite_eq_left heLf, hasEdge_removeEdge]
                by_cases hp : (u = sh ∧ v = tL) ∨ (u = tL ∧ v = sh)
                · exact Or.inr ⟨by simpa using heLf, hp⟩
                · exact Or.inl ⟨hA, hp⟩
              · rw [ite_eq_right heLf, hasEdge_addEdge]; exact Or.inl (Or.inr hA)
            rcases h1' with h1'' | hL
            · have h2' : sB2.hasEdge u v = true ∨ (eR = some false ∧ ((u = rhp1 ∧ v = tR) ∨ (u = tR ∧ v = rhp1))) := by
                dsimp only [sB2]; by_cases heRf : (eR == some false) = true
                · rw [ite_eq_left heRf, hasEdge_removeEdge]
                  by_cases hp : (u = rhp1 ∧ v = tR) ∨ (u = tR ∧ v = rhp1)
                  · exact Or.inr ⟨by simpa using heRf, hp⟩
                  · exact Or.inl ⟨h1'', hp⟩
                · rw [ite_eq_right heRf, hasEdge_addEdge]; exact Or.inl (Or.inr h1'')
              rcases h2' with h2'' | hR
              · left; dsimp only [sB]; split_ifs
                · exact (hasEdge_addEdge ..).mpr (Or.inr h2'')
                · exact h2''
              · exact Or.inr (Or.inr hR)
            · exact Or.inr (Or.inl hL)
          have hsB_req : (eL ≠ some false → sB.hasEdge sh tL = true) ∧
              (eR ≠ some false → sB.hasEdge rhp1 tR = true) ∧
              (sr = true → sB.hasEdge sh rhp1 = true) := by
            refine ⟨fun heL => ?_, fun heR => ?_, fun hsr => ?_⟩
            · have h1' : sB1.hasEdge sh tL = true := by
                dsimp only [sB1]; rw [ite_eq_right (by simpa using heL), hasEdge_addEdge]
                exact Or.inl ⟨fun h => VId.noConfusion h, Or.inl ⟨rfl, rfl⟩⟩
              have h2' : sB2.hasEdge sh tL = true := by
                dsimp only [sB2]; split_ifs
                · rw [hasEdge_removeEdge]; exact ⟨h1', by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> (dsimp only [sh, rhp1, tL, tR] at h; cases h)⟩
                · exact (hasEdge_addEdge ..).mpr (Or.inr h1')
              dsimp only [sB]; split_ifs
              · exact (hasEdge_addEdge ..).mpr (Or.inr h2')
              · exact h2'
            · have h2' : sB2.hasEdge rhp1 tR = true := by
                dsimp only [sB2]; rw [ite_eq_right (by simpa using heR), hasEdge_addEdge]
                exact Or.inl ⟨fun h => VId.noConfusion h, Or.inl ⟨rfl, rfl⟩⟩
              dsimp only [sB]; split_ifs
              · exact (hasEdge_addEdge ..).mpr (Or.inr h2')
              · exact h2'
            · dsimp only [sB]; rw [ite_eq_left hsr, hasEdge_addEdge]
              exact Or.inl ⟨fun h => VId.noConfusion h, Or.inl ⟨rfl, rfl⟩⟩
          -- Stage 5c: optional `cPin` registration
          set sEnd := match fr with
            | none => sB
            | some (L, _) =>
              let cPin : Int × Int := (Int.ofNat h0 - Int.ofNat L, 2)
              let s := if eL == some true && (sB.getCoord (VId.q h0)).isSome && (sB.getCoord tL).isSome &&
                  (sB.getAtCoord cPin).isNone then sB.regCoord sh cPin else sB
              if eR == some true && (s.getCoord (VId.q (h0 + 1))).isSome && (s.getCoord tR).isSome &&
                  (s.getAtCoord cPin).isNone then s.regCoord rhp1 cPin else s
          have hsEnd_props : BasicInv sEnd ∧
              (sEnd.h = sB.h ∧ sEnd.z = sB.z ∧ sEnd.flatRun = sB.flatRun ∧ sEnd.srAdj = sB.srAdj ∧
               sEnd.eL = sB.eL ∧ sEnd.eR = sB.eR ∧ sEnd.rigidSub = sB.rigidSub ∧
               sEnd.hasY1 = sB.hasY1 ∧ sEnd.hasWstar = sB.hasWstar ∧ sEnd.hasX1 = sB.hasX1 ∧ sEnd.hasY1nt = sB.hasY1nt ∧
               sEnd.verts = sB.verts ∧ sEnd.sel = sB.sel ∧ sEnd.edges = sB.edges ∧ sEnd.ext = sB.ext) ∧
              (∀ w c, (w, c) ∈ s4.v2c → (w, c) ∈ sEnd.v2c) ∧
              (∀ w c, (w, c) ∈ sEnd.v2c → BaseCoordOk sEnd w c) ∧
              (rigidSub ≠ .none → sEnd.getCoord (.r 3) = some (-1, 2)) := by
            dsimp only [sEnd]
            cases hfr_c : fr with
            | none =>
              dsimp only
              refine ⟨hsB_B, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
                fun w c hm => (by rwa [hsB_meta.2.2.2.2.2.2.2.2.2.2.2.2.2.2]),
                fun w c hm => (by
                  rw [hsB_meta.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hm
                  obtain ⟨L, R, hfr, _⟩ := (h4.2.2 w c).mp hm; rw [hfr_c] at hfr; cases hfr),
                fun hr => (by obtain ⟨R, _, _, hfr⟩ := hrigid hr; rw [hfr_c] at hfr; cases hfr)⟩
            | some p =>
              dsimp only
              rcases p with ⟨L, R⟩
              have ⟨hLR, hR7, hz_all⟩ := hfr_ok L R hfr_c
              have hz_h0p1 : z0 z (h0 + 1) = false := by
                have hv' := hvalid
                rw [hh_c] at hv'
                simp only [isValidHZ, Bool.and_eq_true, Bool.not_eq_true'] at hv'
                exact hv'.2.2
              set cPin : Int × Int := (Int.ofNat h0 - Int.ofNat L, 2)
              set sP1 := if eL == some true && (sB.getCoord (VId.q h0)).isSome && (sB.getCoord tL).isSome &&
                  (sB.getAtCoord cPin).isNone then sB.regCoord sh cPin else sB
              -- `sB.v2c = s4.v2c` has only `.p, .q, .t` entries
              have hsB_v2c_eq : sB.v2c = s4.v2c := hsB_meta.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              have hsB_no_rs : ∀ w c, (w, c) ∈ sB.v2c → w ≠ sh ∧ w ≠ rhp1 := by
                intro w c hm; rw [hsB_v2c_eq] at hm
                obtain ⟨_, _, _, hc⟩ := (h4.2.2 w c).mp hm
                rcases hc with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;>
                  exact ⟨fun h => VId.noConfusion h, fun h => VId.noConfusion h⟩
              -- Step 1 (`sP1`)
              have hsP1_B : BasicInv sP1 := by
                dsimp only [sP1]; split_ifs
                · exact basicInv_regCoord hsB_B cPin (by simpa [StripState.hasVert, hsB_meta.2.2.2.2.2.2.2.2.2.2.2.1] using hsh_v)
                · exact hsB_B
              have hsP1_f : sP1.h = sB.h ∧ sP1.z = sB.z ∧ sP1.flatRun = sB.flatRun ∧ sP1.srAdj = sB.srAdj ∧
                  sP1.eL = sB.eL ∧ sP1.eR = sB.eR ∧ sP1.rigidSub = sB.rigidSub ∧
                  sP1.hasY1 = sB.hasY1 ∧ sP1.hasWstar = sB.hasWstar ∧ sP1.hasX1 = sB.hasX1 ∧ sP1.hasY1nt = sB.hasY1nt ∧
                  sP1.verts = sB.verts ∧ sP1.sel = sB.sel ∧ sP1.edges = sB.edges ∧ sP1.ext = sB.ext := by
                dsimp only [sP1]; split_ifs
                · exact regCoord_fields sB sh cPin
                · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              have hsP1_mono : ∀ w c, (w, c) ∈ sB.v2c → (w, c) ∈ sP1.v2c := by
                intro w c hm; dsimp only [sP1]; by_cases hc : (eL == some true && (sB.getCoord (VId.q h0)).isSome && (sB.getCoord tL).isSome && (sB.getAtCoord cPin).isNone) = true
                · rw [ite_eq_left hc, mem_v2c_regCoord]
                  have hnone : sB.getAtCoord cPin = none := by
                    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc; exact hc.2
                  have hcne : c ≠ cPin := by
                    intro heq; subst heq
                    have hsome := (getAtCoord_eq_some_iff hsB_B.v2c_nodup_snd cPin w).mpr hm
                    rw [hnone] at hsome; cases hsome
                  exact Or.inr ⟨hm, (hsB_no_rs w c hm).1, hcne⟩
                · rw [ite_eq_right hc]; exact hm
              have hsP1_sh_ok : ∀ c, (sh, c) ∈ sP1.v2c → R = h0 ∧ eL = some true ∧ c = cPin := by
                intro c hm; dsimp only [sP1] at hm
                by_cases hc : (eL == some true && (sB.getCoord (VId.q h0)).isSome && (sB.getCoord tL).isSome && (sB.getAtCoord cPin).isNone) = true
                · rw [ite_eq_left hc, mem_v2c_regCoord] at hm
                  rcases hm with ⟨_, rfl⟩ | ⟨hm0, hne, _⟩
                  · simp only [Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at hc
                    obtain ⟨cq, hq⟩ := hc.1.1.2
                    obtain ⟨ct, ht⟩ := hc.1.2
                    have hq_mem : (VId.q h0, cq) ∈ s4.v2c := hsB_v2c_eq ▸ (getCoord_eq_some_iff hsB_B.v2c_nodup_fst _ _).mp hq
                    have ht_mem : (tL, ct) ∈ s4.v2c := hsB_v2c_eq ▸ (getCoord_eq_some_iff hsB_B.v2c_nodup_fst _ _).mp ht
                    obtain ⟨L1, R1, hfr1, hc1⟩ := (h4.2.2 _ _).mp hq_mem
                    obtain ⟨L2, R2, hfr2, hc2⟩ := (h4.2.2 _ _).mp ht_mem
                    rw [hfr_c] at hfr1 hfr2; injection hfr1 with hp1; injection hp1 with hL1 hR1; subst hL1; subst hR1
                    injection hfr2 with hp2; injection hp2 with hL2 hR2; subst hL2; subst hR2
                    have hq_bnd : L ≤ h0 ∧ h0 ≤ R := by
                      rcases hc1 with ⟨_, _, _, h, _⟩ | ⟨j, h1', h2', h, _⟩ | ⟨_, _, _, _, h, _⟩
                      · cases h
                      · injection h with hj; subst hj; exact ⟨h1', h2'⟩
                      · cases h
                    have ht_bnd : L ≤ h0 - 1 ∧ h0 - 1 < R := by
                      rcases hc2 with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨i, _, h1', h2', h, _⟩
                      · dsimp only [tL] at h; cases h
                      · dsimp only [tL] at h; cases h
                      · dsimp only [tL] at h; injection h with hi; subst hi; exact ⟨h1', h2'⟩
                    have hRh0 : R = h0 := by
                      by_contra hne
                      have hlt : h0 < R := by omega
                      have hzt := hz_all (h0 - L) (by omega)
                      rw [show L + 1 + (h0 - L) = h0 + 1 by omega] at hzt
                      rw [hz_h0p1] at hzt; cases hzt
                    exact ⟨hRh0, hc.1.1.1, rfl⟩
                  · exact (hne rfl).elim
                · rw [ite_eq_right hc] at hm; exact ((hsB_no_rs sh c hm).1 rfl).elim
              have hsP1_no_rh : ∀ c, (rhp1, c) ∉ sP1.v2c := by
                intro c hm; dsimp only [sP1] at hm; split_ifs at hm
                · rcases (mem_v2c_regCoord sB sh cPin rhp1 c).mp hm with ⟨heq, _⟩ | ⟨hm0, _, _⟩
                  · dsimp only [sh, rhp1] at heq; cases heq
                  · exact (hsB_no_rs rhp1 c hm0).2 rfl
                · exact (hsB_no_rs rhp1 c hm).2 rfl
              -- Step 2 (`sP2`)
              set sP2 := if eR == some true && (sP1.getCoord (VId.q (h0 + 1))).isSome && (sP1.getCoord tR).isSome &&
                  (sP1.getAtCoord cPin).isNone then sP1.regCoord rhp1 cPin else sP1
              have hsP2_B : BasicInv sP2 := by
                dsimp only [sP2]; split_ifs
                · exact basicInv_regCoord hsP1_B cPin (by simpa [StripState.hasVert, hsP1_f.2.2.2.2.2.2.2.2.2.2.2.1, hsB_meta.2.2.2.2.2.2.2.2.2.2.2.1] using hrh_v)
                · exact hsP1_B
              have hsP2_f : sP2.h = sB.h ∧ sP2.z = sB.z ∧ sP2.flatRun = sB.flatRun ∧ sP2.srAdj = sB.srAdj ∧
                  sP2.eL = sB.eL ∧ sP2.eR = sB.eR ∧ sP2.rigidSub = sB.rigidSub ∧
                  sP2.hasY1 = sB.hasY1 ∧ sP2.hasWstar = sB.hasWstar ∧ sP2.hasX1 = sB.hasX1 ∧ sP2.hasY1nt = sB.hasY1nt ∧
                  sP2.verts = sB.verts ∧ sP2.sel = sB.sel ∧ sP2.edges = sB.edges ∧ sP2.ext = sB.ext := by
                have hf2 : sP2.h = sP1.h ∧ sP2.z = sP1.z ∧ sP2.flatRun = sP1.flatRun ∧ sP2.srAdj = sP1.srAdj ∧
                    sP2.eL = sP1.eL ∧ sP2.eR = sP1.eR ∧ sP2.rigidSub = sP1.rigidSub ∧
                    sP2.hasY1 = sP1.hasY1 ∧ sP2.hasWstar = sP1.hasWstar ∧ sP2.hasX1 = sP1.hasX1 ∧ sP2.hasY1nt = sP1.hasY1nt ∧
                    sP2.verts = sP1.verts ∧ sP2.sel = sP1.sel ∧ sP2.edges = sP1.edges ∧ sP2.ext = sP1.ext := by
                  dsimp only [sP2]; split_ifs
                  · exact regCoord_fields sP1 rhp1 cPin
                  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                exact ⟨hf2.1.trans hsP1_f.1, hf2.2.1.trans hsP1_f.2.1, hf2.2.2.1.trans hsP1_f.2.2.1,
                  hf2.2.2.2.1.trans hsP1_f.2.2.2.1, hf2.2.2.2.2.1.trans hsP1_f.2.2.2.2.1,
                  hf2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.1, hf2.2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.2.1,
                  hf2.2.2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.2.2.1, hf2.2.2.2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.2.2.2.1,
                  hf2.2.2.2.2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.2.2.2.2.1, hf2.2.2.2.2.2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.2.2.2.2.2.1,
                  hf2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.2.2.2.2.2.2.1, hf2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsP1_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hsP1_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
              have hsP2_mono : ∀ w c, (w, c) ∈ sP1.v2c → (w, c) ∈ sP2.v2c := by
                intro w c hm; dsimp only [sP2]
                by_cases hc : (eR == some true && (sP1.getCoord (VId.q (h0 + 1))).isSome && (sP1.getCoord tR).isSome && (sP1.getAtCoord cPin).isNone) = true
                · rw [ite_eq_left hc, mem_v2c_regCoord]
                  have hnone : sP1.getAtCoord cPin = none := by
                    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc; exact hc.2
                  have hcne : c ≠ cPin := by
                    intro heq; subst heq
                    have hsome := (getAtCoord_eq_some_iff hsP1_B.v2c_nodup_snd cPin w).mpr hm
                    rw [hnone] at hsome; cases hsome
                  have hwne : w ≠ rhp1 := fun heq => hsP1_no_rh c (heq ▸ hm)
                  exact Or.inr ⟨hm, hwne, hcne⟩
                · rw [ite_eq_right hc]; exact hm
              refine ⟨hsP2_B, hsP2_f, fun w c hm => hsP2_mono w c (hsP1_mono w c (hsB_v2c_eq.symm ▸ hm)), ?_, ?_⟩
              · -- `BaseCoordOk sP2 w c`
                intro w c hm
                have hsP2_h : sP2.h = h := hsP2_f.1.trans hsB_meta.1
                have hsP2_fr : sP2.flatRun = some (L, R) := hsP2_f.2.2.1.trans (hsB_meta.2.2.1.trans hfr_c)
                have hsP2_eL : sP2.eL = eL := hsP2_f.2.2.2.2.1.trans hsB_meta.2.2.2.2.1
                have hsP2_eR : sP2.eR = eR := hsP2_f.2.2.2.2.2.1.trans hsB_meta.2.2.2.2.2.1
                refine ⟨L, R, hsP2_fr, hLR, hR7, ?_⟩
                -- Split on whether `(w, c)` came from `sP2`, `sP1`, or `s4`
                have hsrc : (w = rhp1 ∧ c = cPin ∧ eR = some true ∧ L = h0 + 1) ∨
                    (w = sh ∧ c = cPin ∧ eL = some true ∧ R = h0) ∨ (w, c) ∈ s4.v2c := by
                  have hfrom1 : (w = rhp1 ∧ c = cPin ∧ eR = some true ∧ L = h0 + 1) ∨ (w, c) ∈ sP1.v2c := by
                    dsimp only [sP2] at hm
                    by_cases hc : (eR == some true && (sP1.getCoord (VId.q (h0 + 1))).isSome && (sP1.getCoord tR).isSome && (sP1.getAtCoord cPin).isNone) = true
                    · rw [ite_eq_left hc, mem_v2c_regCoord] at hm
                      rcases hm with ⟨rfl, rfl⟩ | ⟨hm1, _, _⟩
                      · left
                        simp only [Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at hc
                        obtain ⟨cq, hq⟩ := hc.1.1.2
                        obtain ⟨ct, ht⟩ := hc.1.2
                        have hq1 := (getCoord_eq_some_iff hsP1_B.v2c_nodup_fst _ _).mp hq
                        have ht1 := (getCoord_eq_some_iff hsP1_B.v2c_nodup_fst _ _).mp ht
                        have hq4 : (VId.q (h0 + 1), cq) ∈ s4.v2c := by
                          dsimp only [sP1] at hq1; split_ifs at hq1
                          · rcases (mem_v2c_regCoord sB sh cPin _ _).mp hq1 with ⟨heq, _⟩ | ⟨hm0, _, _⟩
                            · dsimp only [sh] at heq; cases heq
                            · exact hsB_v2c_eq ▸ hm0
                          · exact hsB_v2c_eq ▸ hq1
                        have ht4 : (tR, ct) ∈ s4.v2c := by
                          dsimp only [sP1] at ht1; split_ifs at ht1
                          · rcases (mem_v2c_regCoord sB sh cPin _ _).mp ht1 with ⟨heq, _⟩ | ⟨hm0, _, _⟩
                            · dsimp only [sh, tR] at heq; cases heq
                            · exact hsB_v2c_eq ▸ hm0
                          · exact hsB_v2c_eq ▸ ht1
                        obtain ⟨L1, R1, hfr1, hc1⟩ := (h4.2.2 _ _).mp hq4
                        obtain ⟨L2, R2, hfr2, hc2⟩ := (h4.2.2 _ _).mp ht4
                        rw [hfr_c] at hfr1 hfr2; injection hfr1 with hp1; injection hp1 with hL1 hR1; subst hL1; subst hR1
                        injection hfr2 with hp2; injection hp2 with hL2 hR2; subst hL2; subst hR2
                        have hq_bnd : L ≤ h0 + 1 ∧ h0 + 1 ≤ R := by
                          rcases hc1 with ⟨_, _, _, h, _⟩ | ⟨j, h1', h2', h, _⟩ | ⟨_, _, _, _, h, _⟩
                          · cases h
                          · injection h with hj; subst hj; exact ⟨h1', h2'⟩
                          · cases h
                        have ht_bnd : L ≤ h0 + 1 ∧ h0 + 1 < R := by
                          rcases hc2 with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨i, _, h1', h2', h, _⟩
                          · dsimp only [tR] at h; cases h
                          · dsimp only [tR] at h; cases h
                          · dsimp only [tR] at h; injection h with hi; subst hi; exact ⟨h1', h2'⟩
                        have hLh : L = h0 + 1 := by
                          by_contra hne
                          have hlt : L ≤ h0 := by omega
                          have hzt := hz_all (h0 - L) (by omega)
                          rw [show L + 1 + (h0 - L) = h0 + 1 by omega] at hzt
                          rw [hz_h0p1] at hzt; cases hzt
                        exact ⟨rfl, rfl, hc.1.1.1, hLh⟩
                      · exact Or.inr hm1
                    · rw [ite_eq_right hc] at hm; exact Or.inr hm
                  rcases hfrom1 with hr | hm1
                  · exact Or.inl hr
                  · by_cases hwsh : w = sh
                    · subst hwsh
                      have ⟨hRh0, heLt, hceq⟩ := hsP1_sh_ok c hm1
                      exact Or.inr (Or.inl ⟨rfl, hceq, heLt, hRh0⟩)
                    · right; right; dsimp only [sP1] at hm1; split_ifs at hm1
                      · rcases (mem_v2c_regCoord sB sh cPin w c).mp hm1 with ⟨hweq, _⟩ | ⟨hm0, _, _⟩
                        · exact (hwsh hweq).elim
                        · exact hsB_v2c_eq ▸ hm0
                      · exact hsB_v2c_eq ▸ hm1
                rcases hsrc with ⟨rfl, rfl, heRt, hLh⟩ | ⟨rfl, rfl, heLt, hRh⟩ | hm4
                · refine ⟨by rw [hsP2_h, hh_c]; rfl, by omega, hLh, by rw [hsP2_eR]; exact heRt, ?_⟩
                  dsimp only [cPin]; refine Prod.ext ?_ rfl
                  change (h0 : Int) - (L : Int) = -1; omega
                · exact ⟨by rw [hsP2_h, hh_c], hh23, hRh, by rw [hsP2_eL]; exact heLt, rfl⟩
                · obtain ⟨L', R', hfr', hcase⟩ := (h4.2.2 w c).mp hm4
                  rw [hfr_c] at hfr'; injection hfr' with hp'; injection hp' with hL' hR'; subst hL'; subst hR'
                  rcases hcase with ⟨k, hLk, hkR, rfl, rfl⟩ | ⟨j, hLj, hjR, rfl, rfl⟩ | ⟨i, htd, hLi, hiR, rfl, rfl⟩
                  · exact ⟨by omega, by omega, by omega, rfl⟩
                  · exact ⟨hLj, hjR, rfl⟩
                  · exact ⟨by rw [hsP2_h]; exact htd, hLi, hiR, rfl⟩
              · -- `rigidSub ≠ .none → sP2.getCoord (.r 3) = some (-1, 2)`
                intro hr
                have ⟨hh2, _, _, heRt⟩ := hrigid_spec hr
                have ⟨R', hR5, hR7', hfr3⟩ := hrigid hr
                rw [hh_c] at hh2; injection hh2 with hh02; subst hh02
                rw [hfr_c] at hfr3; injection hfr3 with hp3; injection hp3 with hL3 hR3; subst hL3; subst hR3
                have hcPin_eq : cPin = (-1, 2) := by dsimp only [cPin]; decide
                -- `.q 2` is NOT in `sB.v2c` (`L = 3 > 2`), so `sP1 = sB`
                have hq2_none : sB.getCoord (.q 2) = none := by
                  cases hq : sB.getCoord (.q 2)
                  · rfl
                  · exfalso
                    have hm0 : (VId.q 2, _) ∈ s4.v2c := hsB_v2c_eq ▸ (getCoord_eq_some_iff hsB_B.v2c_nodup_fst _ _).mp hq
                    obtain ⟨L1, R1, hfr1, hc1⟩ := (h4.2.2 _ _).mp hm0
                    rw [hfr_c] at hfr1; injection hfr1 with hp1; injection hp1 with hL1 _; subst hL1
                    rcases hc1 with ⟨_, _, _, h, _⟩ | ⟨j, h3j, _, h, _⟩ | ⟨_, _, _, _, h, _⟩
                    · cases h
                    · injection h with hj; omega
                    · cases h
                have hsP1_eq : sP1 = sB := by dsimp only [sP1]; simp [hq2_none]
                -- `.q 3` and `.t 3` ARE in `sB.v2c`, and `(-1, 2)` is unoccupied
                have hq3_mem : (VId.q 3, (0, 1)) ∈ sB.v2c := by
                  rw [hsB_v2c_eq, h4.2.2]
                  exact ⟨3, R, hfr_c, Or.inr (Or.inl ⟨3, le_rfl, by omega, rfl, by decide⟩)⟩
                have ht3_mem : (VId.t 3, (0, 2)) ∈ sB.v2c := by
                  rw [hsB_v2c_eq, h4.2.2]
                  exact ⟨3, R, hfr_c, Or.inr (Or.inr ⟨3, htR_td, le_rfl, by omega, rfl, by decide⟩)⟩
                have hq3_some : (sP1.getCoord (.q 3)).isSome = true := by
                  rw [hsP1_eq, (getCoord_eq_some_iff hsB_B.v2c_nodup_fst _ _).mpr hq3_mem]; rfl
                have ht3_some : (sP1.getCoord (.t 3)).isSome = true := by
                  rw [hsP1_eq, (getCoord_eq_some_iff hsB_B.v2c_nodup_fst _ _).mpr ht3_mem]; rfl
                have hcPin_none : (sP1.getAtCoord cPin).isNone = true := by
                  rw [hsP1_eq]; cases ha : sB.getAtCoord cPin
                  · rfl
                  · exfalso
                    have hm0 : (_, cPin) ∈ s4.v2c := hsB_v2c_eq ▸ (getAtCoord_eq_some_iff hsB_B.v2c_nodup_snd _ _).mp ha
                    obtain ⟨L1, R1, hfr1, hc1⟩ := (h4.2.2 _ _).mp hm0
                    rw [hfr_c] at hfr1; injection hfr1 with hp1; injection hp1 with hL1 _; subst hL1
                    rw [hcPin_eq] at hc1
                    rcases hc1 with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨i, _, h3i, _, _, h⟩
                    · injection h with _ h2; cases h2
                    · injection h with _ h2; cases h2
                    · injection h with hr' _; omega
                have hcond2 : (eR == some true && (sP1.getCoord (.q (2 + 1))).isSome && (sP1.getCoord tR).isSome && (sP1.getAtCoord cPin).isNone) = true := by
                  dsimp only [tR]; simp [heRt, hq3_some, ht3_some, hcPin_none]
                have hsP2_eq : sP2 = sP1.regCoord (.r 3) (-1, 2) := by
                  dsimp only [sP2]; rw [ite_eq_left hcond2, hcPin_eq]
                rw [hsP2_eq]
                exact (getCoord_eq_some_iff (by rw [← hsP2_eq]; exact hsP2_B.v2c_nodup_fst) (.r 3) (-1, 2)).mpr
                  ((mem_v2c_regCoord sP1 (.r 3) (-1, 2) (.r 3) (-1, 2)).mpr (Or.inl ⟨rfl, rfl⟩))
          -- Assemble all 11 conjuncts of `hs5_char` for `(some h0, some sr)` with `h0 ∈ {2, 3}`
          have hsEnd_m : sEnd.h = h ∧ sEnd.z = z ∧ sEnd.flatRun = fr ∧ sEnd.srAdj = srAdj ∧
              sEnd.eL = eL ∧ sEnd.eR = eR ∧ sEnd.rigidSub = rigidSub ∧
              sEnd.hasY1 = false ∧ sEnd.hasWstar = false ∧ sEnd.hasX1 = false ∧ sEnd.hasY1nt = false ∧
              sEnd.verts = s1.verts :=
            ⟨hsEnd_props.2.1.1.trans hsB_meta.1,
             hsEnd_props.2.1.2.1.trans hsB_meta.2.1,
             hsEnd_props.2.1.2.2.1.trans hsB_meta.2.2.1,
             hsEnd_props.2.1.2.2.2.1.trans hsB_meta.2.2.2.1,
             hsEnd_props.2.1.2.2.2.2.1.trans hsB_meta.2.2.2.2.1,
             hsEnd_props.2.1.2.2.2.2.2.1.trans hsB_meta.2.2.2.2.2.1,
             hsEnd_props.2.1.2.2.2.2.2.2.1.trans hsB_meta.2.2.2.2.2.2.1,
             hsEnd_props.2.1.2.2.2.2.2.2.2.1.trans hsB_meta.2.2.2.2.2.2.2.1,
             hsEnd_props.2.1.2.2.2.2.2.2.2.2.1.trans hsB_meta.2.2.2.2.2.2.2.2.1,
             hsEnd_props.2.1.2.2.2.2.2.2.2.2.2.1.trans hsB_meta.2.2.2.2.2.2.2.2.2.1,
             hsEnd_props.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hsB_meta.2.2.2.2.2.2.2.2.2.2.1,
             hsEnd_props.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans (hsB_meta.2.2.2.2.2.2.2.2.2.2.2.1.trans hs4_verts)⟩
          have hsEnd_edges : sEnd.edges = sB.edges := hsEnd_props.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hsEnd_sel_eq : sEnd.sel = sA.sel := hsEnd_props.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsB_meta.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hsEnd_ext_eq : sEnd.ext = sA.ext := hsEnd_props.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hsB_meta.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hs5_eq_end : s5 = sEnd := by
            rw [hs5_eq_step, hh_c, hsr_c]; dsimp only [initSt5Step]
            simp only [h23, if_true]
            rfl
          rw [hs5_eq_end]
          refine ⟨hsEnd_props.1, hsEnd_m, ?_, ?_, ?_, ?_, ?_, ?_,
            hsEnd_props.2.2.1, hsEnd_props.2.2.2.1, hsEnd_props.2.2.2.2⟩
          · intro u
            have : sEnd.isSel u = sA.isSel u := by simp [StripState.isSel, hsEnd_sel_eq]
            rw [this, hsA_sel u]; simp only [hh_c, hsr_c, Option.some.injEq]
            constructor
            · rintro (h0' | hsh | hrh)
              · exact Or.inl h0'
              · exact Or.inr ⟨h0, sr, rfl, rfl, hh23, Or.inl hsh⟩
              · exact Or.inr ⟨h0, sr, rfl, rfl, hh23, Or.inr hrh⟩
            · rintro (h0' | ⟨h0', sr', rfl, rfl, _, hsh | hrh⟩)
              · exact Or.inl h0'
              · exact Or.inr (Or.inl hsh)
              · exact Or.inr (Or.inr hrh)
          · intro u hu
            have hu4 : s4.hasVert u = true := by simpa [StripState.hasVert, hsEnd_m.2.2.2.2.2.2.2.2.2.2.2, hs4_verts] using hu
            rw [show sEnd.getExt u = sA.getExt u by simp [StripState.getExt, hsEnd_ext_eq], hsA_ext u hu4]
            simp only [hh_c, hsr_c, Option.some.injEq]
            by_cases husr : u = sh ∨ u = rhp1
            · rw [ite_eq_left husr, ite_eq_left ⟨h0, sr, rfl, rfl, hh23, husr⟩]
            · rw [ite_eq_right husr, ite_eq_right (by rintro ⟨h0', sr', rfl, rfl, _, h'⟩; exact husr h')]
          · intro u v huv
            have huvB : sB.hasEdge u v = true := by simpa [StripState.hasEdge, hsEnd_edges] using huv
            have hsh_bnd : 1 ≤ h0 ∧ h0 ≤ 5 := by omega
            have hrh_bnd : 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5 := by omega
            rcases hsB_edge_src u v huvB with h0' | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hsr_t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · rw [hs4_he] at h0'
              rcases h2.2.2.2.2.2.2.1 u v h0' with hdist | hsp
              · exact Or.inl hdist
              · exact Or.inr (hspec_s2 sEnd hsEnd_m.1 hsEnd_m.2.2.1 u v hsp)
            · right; left; right; left
              refine ⟨h0 - 1, rfl, by rw [hsEnd_m.1]; exact htL_td, Or.inr ?_⟩
              rw [show h0 - 1 + 1 = h0 by omega]; dsimp only [sh]; simp [canonicalEmb, hsh_bnd]
            · right; right; right; left
              refine ⟨h0 - 1, rfl, by rw [hsEnd_m.1]; exact htL_td, Or.inr ?_⟩
              rw [show h0 - 1 + 1 = h0 by omega]; dsimp only [sh]; simp [canonicalEmb, hsh_bnd]
            · right; left; right; left
              refine ⟨h0 + 1, rfl, by rw [hsEnd_m.1]; exact htR_td, Or.inl ?_⟩
              dsimp only [rhp1]; simp [canonicalEmb, hrh_bnd]
            · right; right; right; left
              refine ⟨h0 + 1, rfl, by rw [hsEnd_m.1]; exact htR_td, Or.inl ?_⟩
              dsimp only [rhp1]; simp [canonicalEmb, hrh_bnd]
            · left; refine ⟨B.sPt h0, B.rPt (h0 + 1), by dsimp only [sh]; simp [canonicalEmb, hsh_bnd],
                by dsimp only [rhp1]; simp [canonicalEmb, hrh_bnd],
                (hb.hsr h0 true hh_c (hsr_t ▸ hsr_c)).mp rfl⟩
            · left; refine ⟨B.rPt (h0 + 1), B.sPt h0, by dsimp only [rhp1]; simp [canonicalEmb, hrh_bnd],
                by dsimp only [sh]; simp [canonicalEmb, hsh_bnd], by
                rw [dist_comm]; exact (hb.hsr h0 true hh_c (hsr_t ▸ hsr_c)).mp rfl⟩
          · intro u v huv
            rcases hsB_mono u v huv with hB' | hL | hR
            · exact Or.inl (by simpa [StripState.hasEdge, hsEnd_edges] using hB')
            · exact Or.inr ⟨h0, hh_c, hh23, Or.inl hL⟩
            · exact Or.inr ⟨h0, hh_c, hh23, Or.inr hR⟩
          · intro h0' sr' hh' hsr' _
            rw [hh_c] at hh'; injection hh' with heq1; subst heq1
            rw [hsr_c] at hsr'; injection hsr' with heq2; subst heq2
            exact ⟨fun hL => by simpa [StripState.hasEdge, hsEnd_edges] using hsB_req.1 hL,
                   fun hR => by simpa [StripState.hasEdge, hsEnd_edges] using hsB_req.2.1 hR,
                   fun hs => by simpa [StripState.hasEdge, hsEnd_edges] using hsB_req.2.2 hs⟩
          · intro u i huv huRS
            have huvB : sB.hasEdge u (.t i) = true := by simpa [StripState.hasEdge, hsEnd_edges] using huv
            rcases hsB_edge_src u (.t i) huvB with h0' | (⟨rfl, heq⟩ | ⟨_, h'⟩) | (⟨rfl, heq⟩ | ⟨_, h'⟩) | ⟨_, ⟨_, h'⟩ | ⟨_, h'⟩⟩
            · exact h2.2.2.2.2.2.2.2 u i (by rwa [← hs4_he]) huRS
            · dsimp only [tL] at heq; injection heq with hi; subst hi; right; dsimp only [sh]; congr 1; omega
            · dsimp only [sh] at h'; cases h'
            · dsimp only [tR] at heq; injection heq with hi; subst hi; exact Or.inl rfl
            · dsimp only [rhp1] at h'; cases h'
            · dsimp only [rhp1] at h'; cases h'
            · dsimp only [sh] at h'; cases h'
    · -- Otherwise `s5 = s4`
      have hs5_eq4 : s5 = s4 := by
        rw [hs5_eq_step]; dsimp only [initSt5Step]
        cases hh_c : h with
        | none => rfl
        | some h0 =>
          cases hsr_c : srAdj with
          | none => rfl
          | some sr =>
            dsimp only
            rw [ite_eq_right (fun hc => by
              simp only [Bool.or_eq_true, beq_iff_eq] at hc
              exact hcond ⟨h0, sr, hh_c, hsr_c, hc⟩)]
      rw [hs5_eq4]
      refine ⟨h4.1, ⟨hs4_m.1, hs4_m.2.1, hs4_m.2.2.1, hs4_m.2.2.2.1, hs4_m.2.2.2.2.1, hs4_m.2.2.2.2.2.1,
          hs4_m.2.2.2.2.2.2.1, hs4_m.2.2.2.2.2.2.2.1, hs4_m.2.2.2.2.2.2.2.2.1, hs4_m.2.2.2.2.2.2.2.2.2.1,
          hs4_m.2.2.2.2.2.2.2.2.2.2, hs4_verts⟩,
        fun u => ⟨fun hu => Or.inl hu, fun h' => h'.elim id (fun ⟨h0, sr, h1', h2', h3', _⟩ => (hcond ⟨h0, sr, h1', h2', h3'⟩).elim)⟩,
        fun u _ => (ite_eq_right (fun ⟨h0, sr, h1', h2', h3', _⟩ => hcond ⟨h0, sr, h1', h2', h3'⟩)).symm,
        fun u v huv => (by
          rw [hs4_he] at huv
          rcases h2.2.2.2.2.2.2.1 u v huv with hdist | hspec
          · exact Or.inl hdist
          · exact Or.inr (hspec_s2 s4 hs4_m.1 hs4_m.2.2.1 u v hspec)),
        fun u v huv => Or.inl huv,
        fun h0 sr h1' h2' h3' => (hcond ⟨h0, sr, h1', h2', h3'⟩).elim,
        fun u i huv huRS => h2.2.2.2.2.2.2.2 u i (by rwa [← hs4_he]) huRS,
        fun _ _ hm => hm, ?_,
        fun hr => (by have ⟨h1', h2', _, _⟩ := hrigid_spec hr; exact (hcond ⟨2, true, h1', h2', Or.inl rfl⟩).elim)⟩
      · intro w c hm
        obtain ⟨L, R, hfr, hcase⟩ := (h4.2.2 w c).mp hm
        have ⟨hLR, hR7, _⟩ := hfr_ok L R hfr
        refine ⟨L, R, hs4_m.2.2.1.trans hfr, hLR, hR7, ?_⟩
        rcases hcase with ⟨k, hLk, hkR, rfl, rfl⟩ | ⟨j, hLj, hjR, rfl, rfl⟩ | ⟨i, htd, hLi, hiR, rfl, rfl⟩
        · exact ⟨by omega, by omega, by omega, rfl⟩
        · exact ⟨hLj, hjR, rfl⟩
        · exact ⟨by rw [hs4_m.1]; exact htd, hLi, hiR, rfl⟩
  -- Unpack `hs5_char` and assemble `GeoInv B b (defaultD2 B) s5`!
  rcases hs5_char with ⟨hB5, hm5, hsel5, hext5, hedge_spec5, hmono5, hreq5, hrs_t5, hv2c_mono5, hv2c_base5, hrig_r3⟩
  have hs5_vs : ∀ u, s5.hasVert u = true ↔ BaseValidVId h u := fun u => by
    rw [← h1.2.2.1 u]; simp [StripState.hasVert, hm5.2.2.2.2.2.2.2.2.2.2.2]
  have hs5_no_lat : ∀ r s, s5.hasVert (.lat r s) = false := fun r s => by
    cases hv : s5.hasVert (.lat r s); rfl; exact False.elim ((hs5_vs _).mp hv)
  -- Helper: any edge of `s1` is still in `s5`! (`s1` has NO edges between `.s h0`/`.r (h0+1)` and `.t _`)
  have hs1_to_s5 : ∀ u v, s1.hasEdge u v = true → s5.hasEdge u v = true := by
    intro u v huv
    have h4e : s4.hasEdge u v = true := by rw [hs4_he]; exact h2.2.2.2.2.1 u v huv
    rcases hmono5 u v h4e with h5 | ⟨h0, _, _, ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
    · exact h5
    · exfalso; have := h1.2.2.2.2.2.2 (.s h0) (h0 - 1) huv; simp [isRS] at this
    · exfalso; have := h1.2.2.2.2.2.2 (.s h0) (h0 - 1) ((hasEdge_symm s1 _ _).trans huv); simp [isRS] at this
    · exfalso; have := h1.2.2.2.2.2.2 (.r (h0 + 1)) (h0 + 1) huv; simp [isRS] at this
    · exfalso; have := h1.2.2.2.2.2.2 (.r (h0 + 1)) (h0 + 1) ((hasEdge_symm s1 _ _).trans huv); simp [isRS] at this
  -- Build `StructInv s5`
  have hStruct5 : StructInv s5 := by
    refine ⟨hB5.verts_nodup, hB5.sel_nodup, hB5.sel_sub, hB5.edges_sub, hB5.edges_irrefl,
      hB5.ext_nodup, hB5.ext_keys, hB5.v2c_nodup_fst, hB5.v2c_nodup_snd, hB5.v2c_sub,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r s hv; rw [hs5_no_lat r s] at hv; cases hv
    · intro r s hv; rw [hs5_no_lat r s] at hv; cases hv
    · intro u hu; have hbv := (hs5_vs u).mp hu
      cases u <;> simp only [BaseValidVId] at hbv <;> simp only [ValidVId, hm5.1] <;> exact hbv
    · intro u hu
      rcases (hsel5 u).mp hu with hs4 | ⟨h0, sr, hh', _, h23, rfl | rfl⟩
      · rcases (hs4_sel u).mp hs4 with ⟨_, hrs, hp8, hq7⟩
        refine ⟨hp8, hq7, fun i heq => by subst heq; simp [isRS] at hrs, fun i heq => by subst heq; simp [isRS] at hrs⟩
      · exact ⟨fun h => VId.noConfusion h, fun h => VId.noConfusion h, fun _ h => VId.noConfusion h, fun i heq => (by injection heq with hi; subst hi; exact ⟨hm5.1.trans hh', h23⟩)⟩
      · exact ⟨fun h => VId.noConfusion h, fun h => VId.noConfusion h, fun i heq => (by injection heq with hi; subst hi; exact ⟨by rw [hm5.1, hh']; rfl, by omega⟩), fun _ h => VId.noConfusion h⟩
    · intro w c hm _; exact hv2c_base5 w c hm
    · intro r s c hm; have hv := hB5.v2c_sub (.lat r s) c hm; rw [hs5_no_lat] at hv; cases hv
    · refine ⟨fun hc => (by cases hm5.2.2.2.2.2.2.2.1.symm.trans hc),
        fun hc => (by cases hm5.2.2.2.2.2.2.2.2.1.symm.trans hc),
        fun hc => (by cases hm5.2.2.2.2.2.2.2.2.2.1.symm.trans hc),
        fun hc => (by cases hm5.2.2.2.2.2.2.2.2.2.2.1.symm.trans hc),
        fun hr => (by rw [hm5.2.2.2.2.2.2.1] at hr; rw [hm5.2.2.1]; exact hrigid hr)⟩
    · refine ⟨fun k hk1 hk8 => (hs5_vs _).mpr ⟨hk1, hk8⟩,
        fun j hj7 => (hs5_vs _).mpr hj7,
        fun i htd => (hs5_vs _).mpr (by rwa [← hm5.1]),
        fun h0 hh' h23 => ⟨fun _ _ _ _ => (hs5_vs _).mpr ⟨by omega, by omega, Or.inr (by rw [← hm5.1, hh']; rfl)⟩,
          fun _ _ _ _ => (hs5_vs _).mpr ⟨by omega, by omega, Or.inr (hm5.1.symm.trans hh')⟩⟩,
        fun hr => ⟨hrig_r3 (hm5.2.2.2.2.2.2.1 ▸ hr), (by
          have hh2 := (hrigid_spec (hm5.2.2.2.2.2.2.1 ▸ hr)).1
          exact (hs5_vs _).mpr ⟨by omega, by omega, Or.inr hh2⟩)⟩⟩
    · intro L R hfr
      have hfr' : fr = some (L, R) := hm5.2.2.1.symm.trans hfr
      refine ⟨fun k hLk hkR => (getCoord_eq_some_iff hB5.v2c_nodup_fst _ _).mpr
          (hv2c_mono5 _ _ ((h4.2.2 _ _).mpr ⟨L, R, hfr', Or.inl ⟨k, hLk, hkR, rfl, rfl⟩⟩)),
        fun j hLj hjR => (getCoord_eq_some_iff hB5.v2c_nodup_fst _ _).mpr
          (hv2c_mono5 _ _ ((h4.2.2 _ _).mpr ⟨L, R, hfr', Or.inr (Or.inl ⟨j, hLj, hjR, rfl, rfl⟩)⟩)),
        fun i htd hLi hiR => (getCoord_eq_some_iff hB5.v2c_nodup_fst _ _).mpr
          (hv2c_mono5 _ _ ((h4.2.2 _ _).mpr ⟨L, R, hfr', Or.inr (Or.inr ⟨i, hm5.1 ▸ htd, hLi, hiR, rfl, rfl⟩)⟩))⟩
    · intro u i huv huRS _
      rcases hrs_t5 u i huv huRS with h1' | h2'; exact Or.inl h1'; exact Or.inr (Or.inl h2')
  -- Build `EssentialEdges B (defaultD2 B) s5`
  have hEss5 : EssentialEdges B (defaultD2 B) s5 := by
    have hsr_some : ∀ h0, h = some h0 → (h0 = 2 ∨ h0 = 3) → srAdj.isSome = true := by
      cases b <;> simp [h, srAdj, bucketSpec]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- `q_nbs`
      intro i h1i hi5
      have hp := h1.2.2.2.2.1.2.2.1 i (by omega)
      have hq := h1.2.2.2.2.1.2.2.2.1
      have hrs := h1.2.2.2.2.1.2.2.2.2 i h1i hi5
      refine ⟨(hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ hp.2.1),
        (hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ hp.2.2),
        fun hzi => (hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ (hq i h1i (by omega) (hm5.2.1 ▸ hzi))),
        fun hzip1 => hs1_to_s5 _ _ (hq (i + 1) (by omega) (by omega) (hm5.2.1 ▸ hzip1)),
        ⟨sName h i, hs1_to_s5 _ _ hrs.2, by rw [hm5.2.2.1, hh_eq]; exact canonicalEmb_sName B fr _ h1i hi5⟩,
        ⟨rName h i, hs1_to_s5 _ _ hrs.1, by rw [hm5.2.2.1, hh_eq]; exact canonicalEmb_rName B fr _ h1i hi5⟩⟩
    · -- `q6_nbs`
      have hp6 := h1.2.2.2.2.1.2.2.1 6 (by omega)
      have hq := h1.2.2.2.2.1.2.2.2.1
      refine ⟨(hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ hp6.2.1),
        (hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ hp6.2.2),
        fun hz6 => (hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ (hq 6 (by omega) (by omega) (hm5.2.1 ▸ hz6))),
        fun hz7 => hs1_to_s5 _ _ (hq 7 (by omega) (by omega) (hm5.2.1 ▸ hz7))⟩
    · -- `t_nbs`
      intro i htd
      have htd' : isTDef h i = true := hm5.1 ▸ htd
      have ⟨hi1, hi4, hnb⟩ := (isTDef_iff h i).mp htd'
      have hnb' : B.hOpt ≠ some i := hh_eq ▸ hnb
      have hrs_i := h1.2.2.2.2.1.2.2.2.2 i hi1 (by omega)
      have hrs_ip1 := h1.2.2.2.2.1.2.2.2.2 (i + 1) (by omega) (by omega)
      have hsn_eq : sName h i = .t i := by
        unfold sName; rw [ite_eq_right (by simp; omega), ite_eq_right (by simp [hnb])]
      have hrn_eq : rName h (i + 1) = .t i := by
        unfold rName; rw [ite_eq_right (by simp; omega), show i + 1 - 1 = i by omega, ite_eq_right (by simp [hnb])]
      have ht_e := h2.2.2.2.2.2.1 i htd'
      refine ⟨(hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ (hsn_eq ▸ hrs_i.2)),
        (hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ (hrn_eq ▸ hrs_ip1.1)), ?_, ?_⟩
      · -- `dist (B.tPt i) (B.rPt i) = 1 → ∃ wr, ...`
        intro hdist
        by_cases htm : isTDef h (i - 1) = true
        · have htm' := (isTDef_iff h (i - 1)).mp htm
          have hr_eq : B.rPt i = B.tPt (i - 1) := by
            have := (B.nonbreak_eq_tPt (i := i - 1) htm'.1 htm'.2.1 (hh_eq ▸ htm'.2.2)).2
            rw [show i - 1 + 1 = i by omega] at this; exact this
          have hdist' : dist (B.tPt (i - 1)) (B.tPt (i - 1 + 1)) = 1 := by
            rw [show i - 1 + 1 = i by omega, dist_comm, ← hr_eq]; exact hdist
          have ⟨hτ1, hτ2⟩ := (dist_t_succ_eq_one_iff B.A (i := i - 1) (by omega)).mp hdist'
          rw [show i - 1 + 1 = i by omega] at hτ1
          rw [show i - 1 + 2 = i + 1 by omega] at hτ2
          have hzi : z0 z i = true := hz ▸ (B.z0_iff i (by omega) (by omega)).mpr hτ1
          have hzip1 : z0 z (i + 1) = true := hz ▸ (B.z0_iff (i + 1) (by omega) (by omega)).mpr hτ2
          have h4e : s4.hasEdge (.t (i - 1)) (.t i) = true := by rw [hs4_he]; exact ht_e.1 htm hzi hzip1
          have h5e : s5.hasEdge (.t (i - 1)) (.t i) = true := by
            rcases hmono5 _ _ h4e with h5 | ⟨h0, _, _, ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩⟩
            · exact h5
            · cases h
            · cases h
            · cases h
            · cases h
          exact ⟨.t (i - 1), (hasEdge_symm s5 _ _).trans h5e, by simp [canonicalEmb, ← hh_eq, htm, hr_eq]⟩
        · have htm_f : isTDef h (i - 1) = false := by cases hc : isTDef h (i - 1); rfl; exact (htm hc).elim
          have hrn_r : rName h i = .r i := by
            unfold rName; by_cases hi1' : i = 1
            · rw [hi1']; simp
            · rw [ite_eq_right (by simp [hi1'])]
              have hbrk : h = some (i - 1) := by
                by_contra hnb'; exact htm ((isTDef_iff h (i - 1)).mpr ⟨by omega, by omega, hnb'⟩)
              simp [hbrk]
          have h4e : s4.hasEdge (rName h i) (.t i) = true := by rw [hs4_he]; exact ht_e.2.1 htm_f
          have h5e : s5.hasEdge (rName h i) (.t i) = true := by
            rcases hmono5 _ _ h4e with h5 | ⟨h0, hh', h23, ⟨heLf, ⟨h', _⟩ | ⟨_, h'⟩⟩ | ⟨heRf, ⟨h', hi'⟩ | ⟨hi', h'⟩⟩⟩
            · exact h5
            · exfalso; rw [hrn_r] at h'; cases h'
            · exfalso; cases h'
            · exfalso; injection hi' with hi_eq; subst hi_eq
              have heq_f := hb.heR h0 false hh' heRf
              have hd_ne : dist (B.rPt (h0 + 1)) (B.tPt (h0 + 1)) ≠ 1 := fun hd => by cases heq_f.mpr hd
              exact hd_ne (by rw [dist_comm]; exact hdist)
            · exfalso; rw [hrn_r] at hi'; cases hi'
          exact ⟨rName h i, (hasEdge_symm s5 _ _).trans h5e, by rw [hm5.2.2.1, hh_eq]; exact canonicalEmb_rName B fr _ hi1 (by omega)⟩
      · -- `dist (B.tPt i) (B.sPt (i + 1)) = 1 → ∃ ws, ...`
        intro hdist
        by_cases htp : isTDef h (i + 1) = true
        · have htp' := (isTDef_iff h (i + 1)).mp htp
          have hs_eq : B.sPt (i + 1) = B.tPt (i + 1) :=
            (B.nonbreak_eq_tPt (i := i + 1) htp'.1 htp'.2.1 (hh_eq ▸ htp'.2.2)).1
          have hdist' : dist (B.tPt i) (B.tPt (i + 1)) = 1 := by rw [← hs_eq]; exact hdist
          have ⟨hτ1, hτ2⟩ := (dist_t_succ_eq_one_iff B.A (i := i) (by omega)).mp hdist'
          have hz1 : z0 z (i + 1) = true := hz ▸ (B.z0_iff (i + 1) (by omega) (by omega)).mpr hτ1
          have hz2 : z0 z (i + 2) = true := hz ▸ (B.z0_iff (i + 2) (by omega) (by omega)).mpr hτ2
          have h4e : s4.hasEdge (.t i) (.t (i + 1)) = true := by rw [hs4_he]; exact ht_e.2.2.1 htp hz1 hz2
          have h5e : s5.hasEdge (.t i) (.t (i + 1)) = true := by
            rcases hmono5 _ _ h4e with h5 | ⟨h0, _, _, ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩⟩
            · exact h5
            · cases h
            · cases h
            · cases h
            · cases h
          exact ⟨.t (i + 1), h5e, by simp [canonicalEmb, ← hh_eq, htp, hs_eq]⟩
        · have htp_f : isTDef h (i + 1) = false := by cases hc : isTDef h (i + 1); rfl; exact (htp hc).elim
          have hsn_s : sName h (i + 1) = .s (i + 1) := by
            unfold sName; by_cases hi4' : i = 4
            · rw [hi4']; simp
            · rw [ite_eq_right (by simp; omega)]
              have hbrk : h = some (i + 1) := by
                by_contra hnb'; exact htp ((isTDef_iff h (i + 1)).mpr ⟨by omega, by omega, hnb'⟩)
              simp [hbrk]
          have h4e : s4.hasEdge (.t i) (sName h (i + 1)) = true := by rw [hs4_he]; exact ht_e.2.2.2 htp_f
          have h5e : s5.hasEdge (.t i) (sName h (i + 1)) = true := by
            rcases hmono5 _ _ h4e with h5 | ⟨h0, hh', h23, ⟨heLf, ⟨h', _⟩ | ⟨hi', h'⟩⟩ | ⟨heRf, ⟨h', _⟩ | ⟨_, h'⟩⟩⟩
            · exact h5
            · exfalso; cases h'
            · exfalso; injection hi' with hi_eq
              have hi_eq' : i + 1 = h0 := by omega
              have heq_f := hb.heL h0 false hh' heLf
              have hd_ne : dist (B.sPt h0) (B.tPt (h0 - 1)) ≠ 1 := fun hd => by cases heq_f.mpr hd
              exact hd_ne (by rw [← hi_eq', show i + 1 - 1 = i by omega, dist_comm]; exact hdist)
            · exfalso; cases h'
            · exfalso; rw [hsn_s] at h'; cases h'
          exact ⟨sName h (i + 1), h5e, by rw [hm5.2.2.1, hh_eq]; exact canonicalEmb_sName B fr _ (by omega) (by omega)⟩
    · -- `brk_nbs`
      intro h0 hh' h23
      have hh0 : h = some h0 := hm5.1.symm.trans hh'
      obtain ⟨sr, hsr_eq⟩ := Option.isSome_iff_exists.mp (hsr_some h0 hh0 h23)
      have hreq := hreq5 h0 sr hh0 hsr_eq h23
      have hsn : sName h h0 = .s h0 := by unfold sName; rw [ite_eq_right (by simp; omega), ite_eq_left (by simp [hh0])]
      have hrn : rName h (h0 + 1) = .r (h0 + 1) := by
        unfold rName; rw [ite_eq_right (by simp; omega), ite_eq_left (by simp [show h0 + 1 - 1 = h0 by omega, hh0])]
      have hq_sh := hsn ▸ (h1.2.2.2.2.1.2.2.2.2 h0 (by omega) (by omega)).2
      have hq_rh := hrn ▸ (h1.2.2.2.2.1.2.2.2.2 (h0 + 1) (by omega) (by omega)).1
      refine ⟨⟨.s h0, (hs5_vs _).mpr ⟨by omega, by omega, Or.inr hh0⟩,
          by simp [canonicalEmb, show 1 ≤ h0 ∧ h0 ≤ 5 by omega],
          (hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ hq_sh),
          fun hd => hreq.1 (fun heLf => by have := (hb.heL h0 false hh0 heLf).mpr hd; cases this),
          fun hd => ⟨.r (h0 + 1), hreq.2.2 ((hb.hsr h0 sr hh0 hsr_eq).mpr hd),
            by simp [canonicalEmb, show 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5 by omega]⟩⟩,
        ⟨.r (h0 + 1), (hs5_vs _).mpr ⟨by omega, by omega, Or.inr (by rw [hh0]; rfl)⟩,
          by simp [canonicalEmb, show 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5 by omega],
          (hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ hq_rh),
          fun hd => hreq.2.1 (fun heRf => by have := (hb.heR h0 false hh0 heRf).mpr hd; cases this),
          fun hd => ⟨.s h0, (hasEdge_symm s5 _ _).trans (hreq.2.2 ((hb.hsr h0 sr hh0 hsr_eq).mpr hd)),
            by simp [canonicalEmb, show 1 ≤ h0 ∧ h0 ≤ 5 by omega]⟩⟩⟩
    · -- `d2_edges` (all flags `false`)
      refine ⟨fun hc => (by cases hm5.2.2.2.2.2.2.2.1.symm.trans hc),
        fun hc => (by cases hm5.2.2.2.2.2.2.2.2.1.symm.trans hc),
        fun hc => (by cases hm5.2.2.2.2.2.2.2.2.2.1.symm.trans hc),
        fun hc => (by cases hm5.2.2.2.2.2.2.2.2.2.2.1.symm.trans hc)⟩
  -- Build `GeoInv B b (defaultD2 B) s5`
  refine ⟨hb, hStruct5, ⟨hm5.1, hm5.2.1.trans hz, hm5.2.2.2.1, hm5.2.2.2.2.1, hm5.2.2.2.2.2.1, hm5.2.2.2.2.2.2.1⟩,
    fun L R hfr => hfr_sound L R (hm5.2.2.1.symm.trans hfr),
    ⟨fun hc => (by cases hm5.2.2.2.2.2.2.2.2.1.symm.trans hc),
     fun hc => (by cases hm5.2.2.2.2.2.2.2.1.symm.trans hc),
     fun hc => (by cases hm5.2.2.2.2.2.2.2.2.2.1.symm.trans hc),
     fun hc => (by cases hm5.2.2.2.2.2.2.2.2.2.2.1.symm.trans hc)⟩,
    ?_, ?_, ?_, hEss5⟩
  · -- `verts_mem`
    intro u hu; have hbv := (hs5_vs u).mp hu
    cases u with
    | p k => dsimp only [BaseValidVId] at hbv; exact ⟨B.pPt k, pPt_mem B.A hbv.1 hbv.2, by simp [canonicalEmb, hbv.1, hbv.2]⟩
    | q j => dsimp only [BaseValidVId] at hbv; exact ⟨B.qPt j, qPt_mem B.A hbv, by simp [canonicalEmb, hbv]⟩
    | t i =>
      dsimp only [BaseValidVId] at hbv
      have hi := (isTDef_iff h i).mp hbv
      exact ⟨B.tPt i, B.tPt_mem_of_nonbreak hi.1 hi.2.1 (hh_eq ▸ hi.2.2), by simp [canonicalEmb, ← hh_eq, hbv]⟩
    | r i => dsimp only [BaseValidVId] at hbv; exact ⟨B.rPt i, B.rPt_mem hbv.1 hbv.2.1, by simp [canonicalEmb, hbv.1, hbv.2.1]⟩
    | s i => dsimp only [BaseValidVId] at hbv; exact ⟨B.sPt i, B.sPt_mem hbv.1 hbv.2.1, by simp [canonicalEmb, hbv.1, hbv.2.1]⟩
    | lat _ _ => cases hbv
    | d2 _ => cases hbv
  · -- `edge_spec`
    intro u v huv; rw [hm5.2.2.1]; exact hedge_spec5 u v huv
  · -- `ext_bound`
    intro u x husel huemb
    have huv : s5.hasVert u = true := hB5.sel_sub u husel
    have hbv : BaseValidVId h u := (hs5_vs u).mp huv
    have hmem_nb : ∀ w, s5.hasEdge u w = true → ∀ y, canonicalEmb B fr (defaultD2 B) w = some y →
        y ∈ embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors u) := by
      intro w hw y hy
      rw [hm5.2.2.1, mem_embedVOf]
      exact ⟨w, (mem_neighbors_iff s5 u w).mpr hw, hy⟩
    cases u with
    | p k =>
      dsimp only [BaseValidVId] at hbv
      have hk_x : x = B.pPt k := by simp [canonicalEmb, hbv.1, hbv.2] at huemb; exact huemb.symm
      subst hk_x
      have hne8 : k ≠ 8 := by
        intro heq; subst heq; exact (hStruct5.sel_valid (.p 8) husel).1 rfl
      have hext_p : s5.getExt (.p k) = s1.getExt (.p k) := by
        rw [hext5 _ huv, ite_eq_right (by rintro ⟨_, _, _, _, _, h | h⟩ <;> cases h), hs4_ge, h2.2.2.1 (.p k) rfl]
      by_cases hm1 : k = -1
      · subst hm1
        rw [hext_p, h1.2.2.2.1.1]
        obtain ⟨U, hU_card, hU_sub⟩ := B.A.pm1_nb_decomp
        have hsub : unitNbs M.X (B.pPt (-1)) \ embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors (.p (-1))) ⊆ U := by
          intro y hy
          rw [Finset.mem_sdiff] at hy
          have hy' : y ∈ unitNbs M.X (B.A.p 0) := by simpa [pPt] using hy.1
          have hmem := hU_sub hy'
          rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with (rfl | rfl) | hU
          · exfalso; apply hy.2
            exact hmem_nb (.p 0) (hs1_to_s5 _ _ h1.2.2.2.2.1.1) (B.pPt 0) (by simp [canonicalEmb])
          · exfalso; apply hy.2
            exact hmem_nb (.q 0) (hs1_to_s5 _ _ h1.2.2.2.2.1.2.1) (B.qPt 0) (by simp [canonicalEmb])
          · exact hU
        exact (Finset.card_le_card hsub).trans hU_card
      · have hk07 : k.toNat ≤ 7 ∧ (k.toNat : Int) = k := by omega
        have hk_ext0 : s1.getExt (.p k) = 0 := by
          rw [← hk07.2]; exact h1.2.2.2.1.2.1 k.toNat hk07.1
        rw [hext_p, hk_ext0]
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
        by_cases hk0 : k.toNat = 0
        · have hk_zero : k = 0 := by omega
          subst hk_zero
          rw [unitNbs_p0 B.A]
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact hmem_nb (.p (-1)) ((hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ h1.2.2.2.2.1.1)) _ (by simp [canonicalEmb])
          · exact hmem_nb (.p 1) (hs1_to_s5 _ _ (h1.2.2.2.2.1.2.2.1 0 (by omega)).1) _ (by simp [canonicalEmb])
          · exact hmem_nb (.q 0) (hs1_to_s5 _ _ (h1.2.2.2.2.1.2.2.1 0 (by omega)).2.1) _ (by simp [canonicalEmb])
        · have hkn_le : k.toNat ≤ 7 := hk07.1
          have hkn_eq : (k.toNat : Int) = k := hk07.2
          have hprev := h1.2.2.2.2.1.2.2.1 (k.toNat - 1) (by omega)
          have hcurr := h1.2.2.2.2.1.2.2.1 k.toNat hkn_le
          have hsucc_eq : Int.ofNat (k.toNat - 1 + 1) = k := by change ((k.toNat - 1 + 1 : Nat) : Int) = k; omega
          have hm_bnd : (-1 : Int) ≤ ((k.toNat - 1 : Nat) : Int) ∧ ((k.toNat - 1 : Nat) : Int) ≤ 8 := by omega
          have hp_bnd : (-1 : Int) ≤ ((k.toNat + 1 : Nat) : Int) ∧ ((k.toNat + 1 : Nat) : Int) ≤ 8 := by omega
          rw [← hkn_eq, unitNbs_pi B.A (by omega : 1 ≤ k.toNat) hkn_le]
          rw [← hkn_eq] at hmem_nb
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact hmem_nb (.p ((k.toNat - 1 : Nat) : Int))
              ((hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ (by rw [hsucc_eq, ← hkn_eq] at hprev; exact hprev.1)))
              (B.pPt ((k.toNat - 1 : Nat) : Int)) (by simp [canonicalEmb, hm_bnd])
          · exact hmem_nb (.p ((k.toNat + 1 : Nat) : Int))
              (hs1_to_s5 _ _ hcurr.1) (B.pPt ((k.toNat + 1 : Nat) : Int))
              (by simp only [canonicalEmb, hp_bnd, and_self, ↓reduceIte])
          · exact hmem_nb (.q (k.toNat - 1))
              (hs1_to_s5 _ _ (by rw [hsucc_eq, ← hkn_eq] at hprev; exact hprev.2.2))
              (B.qPt (k.toNat - 1)) (by simp [canonicalEmb, show k.toNat - 1 ≤ 7 by omega])
          · exact hmem_nb (.q k.toNat)
              (hs1_to_s5 _ _ hcurr.2.1) (B.qPt k.toNat) (by simp [canonicalEmb, hkn_le])
    | q j =>
      dsimp only [BaseValidVId] at hbv
      have hj_x : x = B.qPt j := by simp [canonicalEmb, hbv] at huemb; exact huemb.symm
      subst hj_x
      have hne7 : j ≠ 7 := fun heq => (hStruct5.sel_valid (.q 7) (heq ▸ husel)).2.1 rfl
      have hext_q : s5.getExt (.q j) = s1.getExt (.q j) := by
        rw [hext5 _ huv, ite_eq_right (by rintro ⟨_, _, _, _, _, h | h⟩ <;> cases h), hs4_ge, h2.2.2.1 (.q j) rfl]
      by_cases hj0 : j = 0
      · subst hj0
        rw [hext_q, h1.2.2.2.1.2.2.1]
        have hp0 := hmem_nb (.p 0) ((hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ (h1.2.2.2.2.1.2.2.1 0 (by omega)).2.1))
          (B.pPt 0) (by simp [canonicalEmb])
        have hp1 := hmem_nb (.p 1) ((hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ (h1.2.2.2.2.1.2.2.1 0 (by omega)).2.2))
          (B.pPt 1) (by simp [canonicalEmb])
        have hsub : {B.pPt 0, B.pPt 1} ⊆ unitNbs M.X (B.qPt 0) ∩ embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors (.q 0)) := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rw [Finset.mem_inter]
          rcases hy with rfl | rfl
          · exact ⟨Finset.mem_filter.mpr ⟨pPt_mem B.A (by omega) (by omega), by rw [dist_comm]; exact (qPt_dists B.A (by omega : 0 ≤ 7)).1⟩, hp0⟩
          · exact ⟨Finset.mem_filter.mpr ⟨pPt_mem B.A (by omega) (by omega), by rw [dist_comm]; exact (qPt_dists B.A (by omega : 0 ≤ 7)).2⟩, hp1⟩
        have hne01 : B.pPt 0 ≠ B.pPt 1 := fun heq => by
          have hd := pPt_edge_dist B.A (by omega : 0 ≤ 7); change dist (B.pPt 0) (B.pPt 1) = 1 at hd
          rw [heq, dist_self] at hd; linarith
        have hcard2 : 2 ≤ (unitNbs M.X (B.qPt 0) ∩ embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors (.q 0))).card := by
          calc 2 = ({B.pPt 0, B.pPt 1} : Finset Plane).card := (Finset.card_pair hne01).symm
            _ ≤ _ := Finset.card_le_card hsub
        have hdeg6 : (unitNbs M.X (B.qPt 0)).card ≤ 6 := M.deg_le_six (qPt_mem B.A (by omega : 0 ≤ 7))
        have hsdiff := Finset.card_sdiff_add_card_inter (unitNbs M.X (B.qPt 0))
          (embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors (.q 0)))
        omega
      · by_cases hj6 : j = 6
        · subst hj6
          rw [hext_q, h1.2.2.2.1.2.2.2.2.1]
          have hsub : unitNbs M.X (B.qPt 6) \ embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors (.q 6)) ⊆ outNbs B.A 6 := by
            intro y hy; rw [Finset.mem_sdiff] at hy
            refine Finset.mem_filter.mpr ⟨hy.1, ?_, ?_, ?_, ?_⟩
            · rintro rfl; exact hy.2 (hmem_nb (.p 6) hEss5.q6_nbs.1 _ (by simp [canonicalEmb]))
            · rintro rfl; exact hy.2 (hmem_nb (.p 7) hEss5.q6_nbs.2.1 _ (by simp [canonicalEmb]))
            · rintro rfl
              have hτ6 : B.tau1 6 = 0 := (dist_q_prev_eq_one_iff B.A (i := 6) (by omega) (by omega)).mp
                (by rw [dist_comm]; exact (Finset.mem_filter.mp hy.1).2)
              have hz6 : z0 s5.z 6 = true := by rw [hm5.2.1, hz]; exact (B.z0_iff 6 (by omega) (by omega)).mpr hτ6
              exact hy.2 (hmem_nb (.q 5) (hEss5.q6_nbs.2.2.1 hz6) _ (by simp [canonicalEmb]))
            · rintro rfl
              have hτ7 : B.tau1 7 = 0 := (dist_q_prev_eq_one_iff B.A (i := 7) (by omega) (by omega)).mp
                (Finset.mem_filter.mp hy.1).2
              have hz7 : z0 s5.z 7 = true := by rw [hm5.2.1, hz]; exact (B.z0_iff 7 (by omega) (by omega)).mpr hτ7
              exact hy.2 (hmem_nb (.q 7) (hEss5.q6_nbs.2.2.2 hz7) _ (by simp [canonicalEmb]))
          exact (Finset.card_le_card hsub).trans (outNbs_card_le_two B.A (by omega) (by omega))
        · have hj15 : 1 ≤ j ∧ j ≤ 5 := by omega
          rw [hext_q, h1.2.2.2.1.2.2.2.1 j hj15.1 hj15.2]
          rw [Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
          intro y hy
          have hqn := hEss5.q_nbs j hj15.1 hj15.2
          by_cases hp1 : y = B.pPt (j : Int)
          · subst hp1; exact hmem_nb (.p (j : Int)) hqn.1 _ (by simp [canonicalEmb]; omega)
          by_cases hp2 : y = B.pPt ((j + 1 : Nat) : Int)
          · subst hp2; exact hmem_nb (.p ((j + 1 : Nat) : Int)) hqn.2.1 _ (by simp [canonicalEmb]; omega)
          by_cases hqm : y = B.qPt (j - 1)
          · subst hqm
            have hτ := (dist_q_prev_eq_one_iff B.A (i := j) hj15.1 (by omega)).mp
              (by rw [dist_comm]; exact (Finset.mem_filter.mp hy).2)
            have hzj : z0 s5.z j = true := by rw [hm5.2.1, hz]; exact (B.z0_iff j hj15.1 (by omega)).mpr hτ
            exact hmem_nb (.q (j - 1)) (hqn.2.2.1 hzj) _ (by simp [canonicalEmb]; omega)
          by_cases hqp : y = B.qPt (j + 1)
          · subst hqp
            have hτ := (dist_q_prev_eq_one_iff B.A (i := j + 1) (by omega) (by omega)).mp
              (by simpa [show j + 1 - 1 = j by omega] using (Finset.mem_filter.mp hy).2)
            have hzp : z0 s5.z (j + 1) = true := by rw [hm5.2.1, hz]; exact (B.z0_iff (j + 1) (by omega) (by omega)).mpr hτ
            exact hmem_nb (.q (j + 1)) (hqn.2.2.2.1 hzp) _ (by simp [canonicalEmb]; omega)
          have hout : y ∈ outNbs B.A j := Finset.mem_filter.mpr ⟨hy, hp1, hp2, hqm, hqp⟩
          have heq_out := B.outNbs_eq ⟨j - 1, by omega⟩
          rw [show j - 1 + 1 = j by omega] at heq_out
          rw [heq_out, ← B.sPt_eq hj15.1 hj15.2, ← B.rPt_eq hj15.1 hj15.2] at hout
          simp only [Finset.mem_insert, Finset.mem_singleton] at hout
          rcases hout with rfl | rfl
          · obtain ⟨ws, hws_e, hws_emb⟩ := hqn.2.2.2.2.1
            exact hmem_nb ws hws_e _ (hm5.2.2.1 ▸ hws_emb)
          · obtain ⟨wr, hwr_e, hwr_emb⟩ := hqn.2.2.2.2.2
            exact hmem_nb wr hwr_e _ (hm5.2.2.1 ▸ hwr_emb)
    | t i =>
      dsimp only [BaseValidVId] at hbv
      have hi := (isTDef_iff h i).mp hbv
      have hx : x = B.tPt i := by simp [canonicalEmb, ← hh_eq, hbv] at huemb; exact huemb.symm
      subst hx
      have hext_t : s5.getExt (.t i) = 2 := by
        rw [hext5 _ huv, ite_eq_right (by rintro ⟨_, _, _, _, _, h | h⟩ <;> cases h), hs4_ge, h2.2.2.2.1 i hbv]
      rw [hext_t]
      have htn := hEss5.t_nbs i (hm5.1.symm ▸ hbv)
      have hsub : unitNbs M.X (B.tPt i) \ embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors (.t i)) ⊆
          unitNbs M.X (B.tPt i) \ {B.qPt i, B.qPt (i + 1), B.rPt i, B.sPt (i + 1)} := by
        intro y hy; rw [Finset.mem_sdiff] at hy ⊢; refine ⟨hy.1, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro rfl; exact hy.2 (hmem_nb (.q i) htn.1 _ (by simp [canonicalEmb]; omega))
        · rintro rfl; exact hy.2 (hmem_nb (.q (i + 1)) htn.2.1 _ (by simp [canonicalEmb]; omega))
        · rintro rfl
          obtain ⟨wr, hwr_e, hwr_emb⟩ := htn.2.2.1 (Finset.mem_filter.mp hy.1).2
          exact hy.2 (hmem_nb wr hwr_e _ (hm5.2.2.1 ▸ hwr_emb))
        · rintro rfl
          obtain ⟨ws, hws_e, hws_emb⟩ := htn.2.2.2 (Finset.mem_filter.mp hy.1).2
          exact hy.2 (hmem_nb ws hws_e _ (hm5.2.2.1 ▸ hws_emb))
      exact (Finset.card_le_card hsub).trans (lemma_3_1_tPt_ext_le_two B hi.1 hi.2.1 (hh_eq ▸ hi.2.2))
    | s h0 =>
      have ⟨hh0, h23⟩ := (hStruct5.sel_valid (.s h0) husel).2.2.2 h0 rfl
      have hh0' : h = some h0 := hm5.1.symm.trans hh0
      have hsr_some : srAdj.isSome = true := by
        dsimp only [h, srAdj] at hh0' ⊢
        cases b <;> simp [bucketSpec] at hh0' ⊢ <;> omega
      obtain ⟨sr, hsr_eq⟩ := Option.isSome_iff_exists.mp hsr_some
      have hx : x = B.sPt h0 := by simp [canonicalEmb, show 1 ≤ h0 ∧ h0 ≤ 5 by omega] at huemb; exact huemb.symm
      subst hx
      have hext_s : s5.getExt (.s h0) = 2 := by
        rw [hext5 _ huv, ite_eq_left ⟨h0, sr, hh0', hsr_eq, h23, Or.inl rfl⟩]
      rw [hext_s]
      have hreq := hreq5 h0 sr hh0' hsr_eq h23
      have hsn : sName h h0 = .s h0 := by unfold sName; rw [ite_eq_right (by simp; omega), ite_eq_left (by simp [hh0'])]
      have hq_sh := hsn ▸ (h1.2.2.2.2.1.2.2.2.2 h0 (by omega) (by omega)).2
      have hsub : unitNbs M.X (B.sPt h0) \ embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors (.s h0)) ⊆
          unitNbs M.X (B.sPt h0) \ {B.qPt h0, B.tPt (h0 - 1), B.rPt (h0 + 1)} := by
        intro y hy; rw [Finset.mem_sdiff] at hy ⊢; refine ⟨hy.1, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl; exact hy.2 (hmem_nb (.q h0) ((hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ hq_sh)) _ (by simp [canonicalEmb]; omega))
        · rintro rfl
          have hd := (Finset.mem_filter.mp hy.1).2
          have he := hreq.1 (fun heLf => by have := (hb.heL h0 false hh0' heLf).mpr hd; cases this)
          have htdL : isTDef B.hOpt (h0 - 1) = true := (isTDef_iff B.hOpt (h0 - 1)).mpr ⟨by omega, by omega, by rw [← hh_eq, hh0']; intro h'; injection h' with h''; omega⟩
          exact hy.2 (hmem_nb (.t (h0 - 1)) he _ (by simp [canonicalEmb, htdL]))
        · rintro rfl
          have hd := (Finset.mem_filter.mp hy.1).2
          have he := hreq.2.2 ((hb.hsr h0 sr hh0' hsr_eq).mpr hd)
          exact hy.2 (hmem_nb (.r (h0 + 1)) he _ (by simp [canonicalEmb, show 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5 by omega]))
      exact (Finset.card_le_card hsub).trans (lemma_3_2_sh_ext_le_two B h23 (hb.hh.trans hh0'))
    | r h1' =>
      have ⟨hh0, h23⟩ := (hStruct5.sel_valid (.r h1') husel).2.2.1 h1' rfl
      set h0 := h1' - 1
      have hh1_eq : h1' = h0 + 1 := by omega
      have hh0' : h = some h0 := hm5.1.symm.trans hh0
      have hsr_some : srAdj.isSome = true := by
        dsimp only [h, srAdj] at hh0' ⊢
        cases b <;> simp [bucketSpec] at hh0' ⊢ <;> omega
      obtain ⟨sr, hsr_eq⟩ := Option.isSome_iff_exists.mp hsr_some
      have hx : x = B.rPt (h0 + 1) := by rw [hh1_eq] at huemb; simp [canonicalEmb, show 1 ≤ h0 + 1 ∧ h0 + 1 ≤ 5 by omega] at huemb; exact huemb.symm
      subst hx
      have hext_r : s5.getExt (.r h1') = 2 := by
        rw [hext5 _ huv, ite_eq_left ⟨h0, sr, hh0', hsr_eq, h23, Or.inr (by rw [hh1_eq])⟩]
      rw [hext_r, hh1_eq]
      rw [hh1_eq] at hmem_nb
      have hreq := hreq5 h0 sr hh0' hsr_eq h23
      have hrn : rName h (h0 + 1) = .r (h0 + 1) := by
        unfold rName; rw [ite_eq_right (by simp; omega), ite_eq_left (by simp [show h0 + 1 - 1 = h0 by omega, hh0'])]
      have hq_rh := hrn ▸ (h1.2.2.2.2.1.2.2.2.2 (h0 + 1) (by omega) (by omega)).1
      have hsub : unitNbs M.X (B.rPt (h0 + 1)) \ embedVOf (canonicalEmb B s5.flatRun (defaultD2 B)) (s5.neighbors (.r (h0 + 1))) ⊆
          unitNbs M.X (B.rPt (h0 + 1)) \ {B.qPt (h0 + 1), B.tPt (h0 + 1), B.sPt h0} := by
        intro y hy; rw [Finset.mem_sdiff] at hy ⊢; refine ⟨hy.1, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl; exact hy.2 (hmem_nb (.q (h0 + 1)) ((hasEdge_symm s5 _ _).trans (hs1_to_s5 _ _ hq_rh)) _ (by simp [canonicalEmb]; omega))
        · rintro rfl
          have hd := (Finset.mem_filter.mp hy.1).2
          have he := hreq.2.1 (fun heRf => by have := (hb.heR h0 false hh0' heRf).mpr hd; cases this)
          have htdR : isTDef B.hOpt (h0 + 1) = true := (isTDef_iff B.hOpt (h0 + 1)).mpr ⟨by omega, by omega, by rw [← hh_eq, hh0']; intro h'; injection h' with h''; omega⟩
          exact hy.2 (hmem_nb (.t (h0 + 1)) he _ (by simp [canonicalEmb, htdR]))
        · rintro rfl
          have hd : dist (B.sPt h0) (B.rPt (h0 + 1)) = 1 := by rw [dist_comm]; exact (Finset.mem_filter.mp hy.1).2
          have he := (hasEdge_symm s5 _ _).trans (hreq.2.2 ((hb.hsr h0 sr hh0' hsr_eq).mpr hd))
          exact hy.2 (hmem_nb (.s h0) he _ (by simp [canonicalEmb, show 1 ≤ h0 ∧ h0 ≤ 5 by omega]))
      exact (Finset.card_le_card hsub).trans (lemma_3_2_rhp1_ext_le_two B h23 (hb.hh.trans hh0'))
    | lat _ _ => cases hbv
    | d2 _ => cases hbv

/-- Master Round-0 initialization soundness theorem: `initState` produces `ExistsPostMergeInv`. -/
theorem initState_sound {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {z : Nat} {fr : Option (Nat × Nat)} {st0 : StripState}
    (hb : BucketHyp B b) (hz : z = B.zMask)
    (hrigid : (bucketSpec b).2.2.2.2 ≠ .none → ∃ R, 5 ≤ R ∧ R ≤ 7 ∧ fr = some (3, R))
    (hinit : StripState.initState b z fr = some st0) :
    ExistsPostMergeInv B b st0 := by
  obtain ⟨hvalid, hfr_ok, hst0_eq⟩ := initState_decomp hinit
  rw [hst0_eq]
  exact ⟨defaultD2 B, refreshAll_sound (initSt5_geoInv hb hz hvalid hfr_ok hrigid)⟩

/-! ## Section 3: Lattice-Force Step Soundness (`commitLatticeStep_sound`) -/

lemma rigidSub_beq_iff (a b : RigidSub) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

lemma rigidSub_bne_iff (a b : RigidSub) : (a != b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

lemma edge_snd_hasVert {st : StripState} (hB : BasicInv st) {u v : VId}
    (he : st.hasEdge u v = true) : st.hasVert v = true := by
  obtain ⟨e, hm, ⟨_, h2⟩ | ⟨h1, _⟩⟩ := (hasEdge_iff st u v).mp he
  · rw [← h2]; exact (hB.edges_sub e hm).2
  · rw [← h1]; exact (hB.edges_sub e hm).1

/-- Helper: negating an Eisenstein direction stays in `eisDirs`. -/
lemma neg_mem_eisDirs {d : Int × Int} (hd : d ∈ eisDirs) : (-d.1, -d.2) ∈ eisDirs := by
  simp only [eisDirs, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end Erdos1066.Lower5_19.Steps

