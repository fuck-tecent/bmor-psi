import Conjectures.Erdos.P1066.Lower519Preservation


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

/-! ## Section 1: `BasicInv` & Atomic Mutator Calculus -/

/-- Core combinatorial invariants of `StripState` (10 of the 19 fields of `StructInv`). -/
structure BasicInv (st : StripState) : Prop where
  verts_nodup : st.verts.Nodup
  sel_nodup : st.sel.Nodup
  sel_sub : ∀ u, st.isSel u = true → st.hasVert u = true
  edges_sub : ∀ e ∈ st.edges, st.hasVert e.1 = true ∧ st.hasVert e.2 = true
  edges_irrefl : ∀ e ∈ st.edges, e.1 ≠ e.2
  ext_nodup : (st.ext.map Prod.fst).Nodup
  ext_keys : ∀ u, (∃ p ∈ st.ext, p.1 = u) ↔ st.hasVert u = true
  v2c_nodup_fst : (st.v2c.map Prod.fst).Nodup
  v2c_nodup_snd : (st.v2c.map Prod.snd).Nodup
  v2c_sub : ∀ w c, (w, c) ∈ st.v2c → st.hasVert w = true

lemma StructInv.toBasic {st : StripState} (h : StructInv st) : BasicInv st :=
  ⟨h.verts_nodup, h.sel_nodup, h.sel_sub, h.edges_sub, h.edges_irrefl,
   h.ext_nodup, h.ext_keys, h.v2c_nodup_fst, h.v2c_nodup_snd, h.v2c_sub⟩

lemma basicInv_empty (h : Option Nat) (z : Nat) (fr : Option (Nat × Nat))
    (srAdj eL eR : Option Bool) (rigidSub : RigidSub) :
    BasicInv { h, z, flatRun := fr, srAdj, eL, eR, rigidSub,
               verts := [], sel := [], edges := [], ext := [], v2c := [] } := by
  refine ⟨List.nodup_nil, List.nodup_nil, ?_, ?_, ?_, List.nodup_nil, ?_, List.nodup_nil, List.nodup_nil, ?_⟩
  · intro u hu; simp [StripState.isSel] at hu
  · intro e he; cases he
  · intro e he; cases he
  · intro u; simp [StripState.hasVert]
  · intro w c hwc; cases hwc

lemma basicInv_setExt {st : StripState} (B : BasicInv st) (v : VId) (cap : Nat) :
    BasicInv (st.setExt v cap) := by
  refine ⟨B.verts_nodup, B.sel_nodup, B.sel_sub, B.edges_sub, B.edges_irrefl,
    by rw [map_fst_setExt]; exact B.ext_nodup, ?_, B.v2c_nodup_fst, B.v2c_nodup_snd, B.v2c_sub⟩
  intro u
  have h1 : (∃ p ∈ (st.setExt v cap).ext, p.1 = u) ↔ u ∈ (st.setExt v cap).ext.map Prod.fst := by
    simp [List.mem_map]
  have h2 : (∃ p ∈ st.ext, p.1 = u) ↔ u ∈ st.ext.map Prod.fst := by simp [List.mem_map]
  rw [h1, map_fst_setExt, ← h2]; exact B.ext_keys u

lemma basicInv_minExt {st : StripState} (B : BasicInv st) (v : VId) (cap : Nat) :
    BasicInv (st.minExt v cap) := by
  refine ⟨B.verts_nodup, B.sel_nodup, B.sel_sub, B.edges_sub, B.edges_irrefl,
    by rw [map_fst_minExt]; exact B.ext_nodup, ?_, B.v2c_nodup_fst, B.v2c_nodup_snd, B.v2c_sub⟩
  intro u
  have h1 : (∃ p ∈ (st.minExt v cap).ext, p.1 = u) ↔ u ∈ (st.minExt v cap).ext.map Prod.fst := by
    simp [List.mem_map]
  have h2 : (∃ p ∈ st.ext, p.1 = u) ↔ u ∈ st.ext.map Prod.fst := by simp [List.mem_map]
  rw [h1, map_fst_minExt, ← h2]; exact B.ext_keys u

lemma basicInv_addVert {st : StripState} (B : BasicInv st) (v : VId) (cap : Nat) :
    BasicInv (st.addVert v cap) := by
  dsimp only [StripState.addVert]
  by_cases hv : st.hasVert v = true
  · rw [ite_eq_left hv]; exact basicInv_minExt B v cap
  · rw [ite_eq_right hv]
    have hv_not : v ∉ st.verts := fun hm => hv ((hasVert_iff st v).mpr hm)
    have hhv_mono : ∀ u, st.hasVert u = true →
        ({ st with verts := v :: st.verts, ext := (v, cap) :: st.ext } : StripState).hasVert u = true := by
      intro u hu; rw [hasVert_iff] at hu ⊢; exact List.mem_cons_of_mem v hu
    refine ⟨List.nodup_cons.mpr ⟨hv_not, B.verts_nodup⟩, B.sel_nodup,
      fun u hu => hhv_mono u (B.sel_sub u hu),
      fun e he => ⟨hhv_mono _ (B.edges_sub e he).1, hhv_mono _ (B.edges_sub e he).2⟩,
      B.edges_irrefl, ?_, ?_, B.v2c_nodup_fst, B.v2c_nodup_snd,
      fun w c hwc => hhv_mono w (B.v2c_sub w c hwc)⟩
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, B.ext_nodup⟩
      intro hm; obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hm
      exact hv ((B.ext_keys v).mp ⟨p, hp, hpf⟩)
    · intro u
      rw [hasVert_iff]; simp only [List.mem_cons]
      constructor
      · rintro ⟨p, rfl | hp, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ((hasVert_iff st p.1).mp ((B.ext_keys p.1).mp ⟨p, hp, rfl⟩))
      · rintro (rfl | hu)
        · exact ⟨(u, cap), Or.inl rfl, rfl⟩
        · obtain ⟨p, hp, hpf⟩ := (B.ext_keys u).mpr ((hasVert_iff st u).mpr hu)
          exact ⟨p, Or.inr hp, hpf⟩

lemma basicInv_addSel {st : StripState} (B : BasicInv st) {v : VId} (hv : st.hasVert v = true) :
    BasicInv (st.addSel v) := by
  dsimp only [StripState.addSel]
  by_cases hs : st.isSel v = true
  · rw [ite_eq_left hs]; exact B
  · rw [ite_eq_right hs]
    have hnot : v ∉ st.sel := fun hm => hs ((isSel_iff st v).mpr hm)
    refine ⟨B.verts_nodup, List.nodup_cons.mpr ⟨hnot, B.sel_nodup⟩, ?_,
      B.edges_sub, B.edges_irrefl, B.ext_nodup, B.ext_keys,
      B.v2c_nodup_fst, B.v2c_nodup_snd, B.v2c_sub⟩
    intro u hu
    rw [isSel_iff] at hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hv
    · exact B.sel_sub u ((isSel_iff st u).mpr hu')

lemma basicInv_addEdge {st : StripState} (B : BasicInv st) {u v : VId}
    (hu : st.hasVert u = true) (hv : st.hasVert v = true) :
    BasicInv (st.addEdge u v) := by
  dsimp only [StripState.addEdge]
  by_cases hc : (u == v || st.hasEdge u v) = true
  · rw [ite_eq_left hc]; exact B
  · rw [ite_eq_right hc]
    have hne : u ≠ v := fun h => hc (by simp [h, (vid_beq_iff v v).mpr rfl])
    refine ⟨B.verts_nodup, B.sel_nodup, B.sel_sub, ?_, ?_,
      B.ext_nodup, B.ext_keys, B.v2c_nodup_fst, B.v2c_nodup_snd, B.v2c_sub⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨hu, hv⟩
      · exact B.edges_sub e he'
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact hne
      · exact B.edges_irrefl e he'

lemma basicInv_removeEdge {st : StripState} (B : BasicInv st) (u v : VId) :
    BasicInv (st.removeEdge u v) := by
  refine ⟨B.verts_nodup, B.sel_nodup, B.sel_sub, ?_, ?_,
    B.ext_nodup, B.ext_keys, B.v2c_nodup_fst, B.v2c_nodup_snd, B.v2c_sub⟩
  · intro e he; exact B.edges_sub e (List.mem_filter.mp he).1
  · intro e he; exact B.edges_irrefl e (List.mem_filter.mp he).1

lemma basicInv_regCoord {st : StripState} (B : BasicInv st) {v : VId} (c : Int × Int)
    (hv : st.hasVert v = true) : BasicInv (st.regCoord v c) := by
  have hnd := v2c_regCoord_nodup B.v2c_nodup_fst B.v2c_nodup_snd v c
  refine ⟨B.verts_nodup, B.sel_nodup, B.sel_sub, B.edges_sub, B.edges_irrefl,
    B.ext_nodup, B.ext_keys, hnd.1, hnd.2, ?_⟩
  intro w cw hmem
  rcases (mem_v2c_regCoord st v c w cw).mp hmem with ⟨rfl, rfl⟩ | ⟨hm, _, _⟩
  · exact hv
  · exact B.v2c_sub w cw hm

/-- Helper: `addVert` preserves `h, z, flatRun, srAdj, eL, eR, rigidSub, hasY1, hasWstar, hasX1, hasY1nt, sel, edges, v2c`. -/
lemma addVert_fields (st : StripState) (v : VId) (cap : Nat) :
    let s := st.addVert v cap
    s.h = st.h ∧ s.z = st.z ∧ s.flatRun = st.flatRun ∧ s.srAdj = st.srAdj ∧
    s.eL = st.eL ∧ s.eR = st.eR ∧ s.rigidSub = st.rigidSub ∧
    s.hasY1 = st.hasY1 ∧ s.hasWstar = st.hasWstar ∧ s.hasX1 = st.hasX1 ∧ s.hasY1nt = st.hasY1nt ∧
    s.sel = st.sel ∧ s.edges = st.edges ∧ s.v2c = st.v2c := by
  dsimp only [StripState.addVert]
  split_ifs <;> simp [StripState.minExt]

/-- Helper: `addSel` preserves all fields except `sel`. -/
lemma addSel_fields (st : StripState) (v : VId) :
    let s := st.addSel v
    s.h = st.h ∧ s.z = st.z ∧ s.flatRun = st.flatRun ∧ s.srAdj = st.srAdj ∧
    s.eL = st.eL ∧ s.eR = st.eR ∧ s.rigidSub = st.rigidSub ∧
    s.hasY1 = st.hasY1 ∧ s.hasWstar = st.hasWstar ∧ s.hasX1 = st.hasX1 ∧ s.hasY1nt = st.hasY1nt ∧
    s.verts = st.verts ∧ s.edges = st.edges ∧ s.ext = st.ext ∧ s.v2c = st.v2c := by
  dsimp only [StripState.addSel]
  split_ifs <;> simp

/-- Helper: `regCoord` preserves all fields except `v2c`. -/
lemma regCoord_fields (st : StripState) (v : VId) (c : Int × Int) :
    let s := st.regCoord v c
    s.h = st.h ∧ s.z = st.z ∧ s.flatRun = st.flatRun ∧ s.srAdj = st.srAdj ∧
    s.eL = st.eL ∧ s.eR = st.eR ∧ s.rigidSub = st.rigidSub ∧
    s.hasY1 = st.hasY1 ∧ s.hasWstar = st.hasWstar ∧ s.hasX1 = st.hasX1 ∧ s.hasY1nt = st.hasY1nt ∧
    s.verts = st.verts ∧ s.sel = st.sel ∧ s.edges = st.edges ∧ s.ext = st.ext := by
  simp [StripState.regCoord]

/-- Helper: `removeEdge` preserves all fields except `edges`. -/
lemma removeEdge_fields (st : StripState) (u v : VId) :
    let s := st.removeEdge u v
    s.h = st.h ∧ s.z = st.z ∧ s.flatRun = st.flatRun ∧ s.srAdj = st.srAdj ∧
    s.eL = st.eL ∧ s.eR = st.eR ∧ s.rigidSub = st.rigidSub ∧
    s.hasY1 = st.hasY1 ∧ s.hasWstar = st.hasWstar ∧ s.hasX1 = st.hasX1 ∧ s.hasY1nt = st.hasY1nt ∧
    s.verts = st.verts ∧ s.sel = st.sel ∧ s.ext = st.ext ∧ s.v2c = st.v2c := by
  simp [StripState.removeEdge]

/-- Default placeholder `ActiveD2Pts` used at Round 0 (when all D2 flags are `false`). -/
def defaultD2 {M : MinimalCounterexample} (B : StripBreakData M) : ActiveD2Pts :=
  ⟨B.pPt 0, B.pPt 0, B.pPt 0⟩

/-! ## Section 2: `initState_sound` -/

/-- Exact pre-refresh stages of `StripState.initState` (mirroring `Lower5_19_Cert.lean:525–612`). -/
def initSt0 (b : BucketId) (z : Nat) (fr : Option (Nat × Nat)) : StripState :=
  let (h, srAdj, eL, eR, rigidSub) := bucketSpec b
  { h, z, flatRun := fr, srAdj, eL, eR, rigidSub,
    verts := [], sel := [], edges := [], ext := [], v2c := [] }

def initSt1Step (h : Option Nat) (z : Nat) (st0 : StripState) : StripState :=
  let st := st0.addVert (VId.p (-1)) 2
  let st := (List.range 8).foldl (fun s i => s.addVert (VId.p (Int.ofNat i)) 0) st
  let st := st.addVert (VId.p 8) 4
  let st := (List.range 8).foldl (fun s i =>
    let cap := if 1 ≤ i && i ≤ 5 then 0 else if i == 6 then 2 else 4
    s.addVert (VId.q i) cap) st
  let st := (st.addEdge (VId.p (-1)) (VId.p 0)).addEdge (VId.p (-1)) (VId.q 0)
  let st := (List.range 8).foldl (fun s i =>
    let pi := VId.p (Int.ofNat i)
    let pip1 := VId.p (Int.ofNat (i + 1))
    let qi := VId.q i
    ((s.addEdge pi pip1).addEdge pi qi).addEdge pip1 qi) st
  let st := (List.range 7).foldl (fun s k =>
    let i := k + 1
    if z0 z i then s.addEdge (VId.q (i - 1)) (VId.q i) else s) st
  (List.range 5).foldl (fun s k =>
    let i := k + 1
    let rn := rName h i
    let sn := sName h i
    (((s.addVert rn 5).addVert sn 5).addEdge (VId.q i) rn).addEdge (VId.q i) sn) st

def initSt1 (b : BucketId) (z : Nat) (fr : Option (Nat × Nat)) : StripState :=
  initSt1Step (bucketSpec b).1 z (initSt0 b z fr)

def initSt2Step (h : Option Nat) (z : Nat) (st1 : StripState) : StripState :=
  (List.range 4).foldl (fun s k =>
    let i := k + 1
    if !isTDef h i then s
    else
      let ti := VId.t i
      let s :=
        if isTDef h (i - 1) then
          if z0 z i && z0 z (i + 1) then s.addEdge (VId.t (i - 1)) ti else s
        else s.addEdge (rName h i) ti
      let s :=
        if isTDef h (i + 1) then
          if z0 z (i + 1) && z0 z (i + 2) then s.addEdge ti (VId.t (i + 1)) else s
        else s.addEdge ti (sName h (i + 1))
      s.setExt ti 2) st1

def initSt2 (b : BucketId) (z : Nat) (fr : Option (Nat × Nat)) : StripState :=
  initSt2Step (bucketSpec b).1 z (initSt1 b z fr)

def initSt3Step (st2 : StripState) : StripState :=
  st2.verts.foldl (fun s v =>
    if isRS v || v == VId.p 8 || v == VId.q 7 then s else s.addSel v) st2

def initSt3 (b : BucketId) (z : Nat) (fr : Option (Nat × Nat)) : StripState :=
  initSt3Step (initSt2 b z fr)

def initSt4Step (h : Option Nat) (fr : Option (Nat × Nat)) (st3 : StripState) : StripState :=
  match fr with
  | none => st3
  | some (L, R) =>
    let Li : Int := Int.ofNat L
    let s : StripState := (List.range (R + 2 - L)).foldl (fun (a : StripState) d =>
      let k := L + d
      let pk := VId.p (Int.ofNat k)
      if a.hasVert pk then a.regCoord pk (Int.ofNat k - Li, 0) else a) st3
    let s : StripState := (List.range (R + 1 - L)).foldl (fun (a : StripState) d =>
      let k := L + d
      let qk := VId.q k
      if a.hasVert qk then a.regCoord qk (Int.ofNat k - Li, 1) else a) s
    (List.range (R - L)).foldl (fun (a : StripState) d =>
      let k := L + d
      if isTDef h k then a.regCoord (VId.t k) (Int.ofNat k - Li, 2) else a) s

def initSt4 (b : BucketId) (z : Nat) (fr : Option (Nat × Nat)) : StripState :=
  initSt4Step (bucketSpec b).1 fr (initSt3 b z fr)

def initSt5Step (h : Option Nat) (srAdj eL eR : Option Bool)
    (fr : Option (Nat × Nat)) (st4 : StripState) : StripState :=
  match h, srAdj with
  | some h0, some sr =>
    if h0 == 2 || h0 == 3 then
      let sh := VId.s h0
      let rhp1 := VId.r (h0 + 1)
      let tL := VId.t (h0 - 1)
      let tR := VId.t (h0 + 1)
      let s := (((st4.minExt sh 2).minExt rhp1 2).addSel sh).addSel rhp1
      let s := if eL == some false then s.removeEdge sh tL else s.addEdge sh tL
      let s := if eR == some false then s.removeEdge rhp1 tR else s.addEdge rhp1 tR
      let s := if sr then s.addEdge sh rhp1 else s
      match fr with
      | none => s
      | some (L, _) =>
        let cPin : Int × Int := (Int.ofNat h0 - Int.ofNat L, 2)
        let s :=
          if eL == some true && (s.getCoord (VId.q h0)).isSome && (s.getCoord tL).isSome &&
             (s.getAtCoord cPin).isNone then s.regCoord sh cPin
          else s
        if eR == some true && (s.getCoord (VId.q (h0 + 1))).isSome && (s.getCoord tR).isSome &&
           (s.getAtCoord cPin).isNone then s.regCoord rhp1 cPin
        else s
    else st4
  | _, _ => st4

def initSt5 (b : BucketId) (z : Nat) (fr : Option (Nat × Nat)) : StripState :=
  let (h, srAdj, eL, eR, _) := bucketSpec b
  initSt5Step h srAdj eL eR fr (initSt4 b z fr)

lemma initState_decomp {b : BucketId} {z : Nat} {fr : Option (Nat × Nat)} {st0 : StripState}
    (hinit : StripState.initState b z fr = some st0) :
    isValidHZ (bucketSpec b).1 z = true ∧
    (∀ L R, fr = some (L, R) → L < R ∧ R ≤ 7 ∧ ∀ d, d < R - L → z0 z (L + 1 + d) = true) ∧
    st0 = (initSt5 b z fr).refreshAll := by
  have hbody : ∀ (h : Option Nat) (srAdj eL eR : Option Bool) (rigidSub : RigidSub)
      (fr' : Option (Nat × Nat)),
      (let st0 : StripState := { h, z, flatRun := fr', srAdj, eL, eR, rigidSub, verts := [], sel := [], edges := [], ext := [], v2c := [] }
       let st := st0.addVert (VId.p (-1)) 2
       let st := (List.range 8).foldl (fun s i => s.addVert (VId.p (Int.ofNat i)) 0) st
       let st := st.addVert (VId.p 8) 4
       let st := (List.range 8).foldl (fun s i =>
         let cap := if 1 ≤ i && i ≤ 5 then 0 else if i == 6 then 2 else 4
         s.addVert (VId.q i) cap) st
       let st := (st.addEdge (VId.p (-1)) (VId.p 0)).addEdge (VId.p (-1)) (VId.q 0)
       let st := (List.range 8).foldl (fun s i =>
         let pi := VId.p (Int.ofNat i); let pip1 := VId.p (Int.ofNat (i + 1)); let qi := VId.q i
         ((s.addEdge pi pip1).addEdge pi qi).addEdge pip1 qi) st
       let st := (List.range 7).foldl (fun s k =>
         let i := k + 1; if z0 z i then s.addEdge (VId.q (i - 1)) (VId.q i) else s) st
       let st := (List.range 5).foldl (fun s k =>
         let i := k + 1; let rn := rName h i; let sn := sName h i
         (((s.addVert rn 5).addVert sn 5).addEdge (VId.q i) rn).addEdge (VId.q i) sn) st
       let st := (List.range 4).foldl (fun s k =>
         let i := k + 1
         if !isTDef h i then s
         else
           let ti := VId.t i
           let s := if isTDef h (i - 1) then if z0 z i && z0 z (i + 1) then s.addEdge (VId.t (i - 1)) ti else s else s.addEdge (rName h i) ti
           let s := if isTDef h (i + 1) then if z0 z (i + 1) && z0 z (i + 2) then s.addEdge ti (VId.t (i + 1)) else s else s.addEdge ti (sName h (i + 1))
           s.setExt ti 2) st
       let st := st.verts.foldl (fun s v => if isRS v || v == VId.p 8 || v == VId.q 7 then s else s.addSel v) st
       let st := match fr' with
         | none => st
         | some (L, R) =>
           let Li : Int := Int.ofNat L
           let s : StripState := (List.range (R + 2 - L)).foldl (fun (a : StripState) d =>
             let k := L + d; let pk := VId.p (Int.ofNat k)
             if a.hasVert pk then a.regCoord pk (Int.ofNat k - Li, 0) else a) st
           let s : StripState := (List.range (R + 1 - L)).foldl (fun (a : StripState) d =>
             let k := L + d; let qk := VId.q k
             if a.hasVert qk then a.regCoord qk (Int.ofNat k - Li, 1) else a) s
           (List.range (R - L)).foldl (fun (a : StripState) d =>
             let k := L + d; if isTDef h k then a.regCoord (VId.t k) (Int.ofNat k - Li, 2) else a) s
       match h, srAdj with
       | some h0, some sr =>
         if h0 == 2 || h0 == 3 then
           let sh := VId.s h0; let rhp1 := VId.r (h0 + 1); let tL := VId.t (h0 - 1); let tR := VId.t (h0 + 1)
           let s := (((st.minExt sh 2).minExt rhp1 2).addSel sh).addSel rhp1
           let s := if eL == some false then s.removeEdge sh tL else s.addEdge sh tL
           let s := if eR == some false then s.removeEdge rhp1 tR else s.addEdge rhp1 tR
           let s := if sr then s.addEdge sh rhp1 else s
           match fr' with
           | none => s
           | some (L, _) =>
             let cPin : Int × Int := (Int.ofNat h0 - Int.ofNat L, 2)
             let s := if eL == some true && (s.getCoord (VId.q h0)).isSome && (s.getCoord tL).isSome && (s.getAtCoord cPin).isNone then s.regCoord sh cPin else s
             if eR == some true && (s.getCoord (VId.q (h0 + 1))).isSome && (s.getCoord tR).isSome && (s.getAtCoord cPin).isNone then s.regCoord rhp1 cPin else s
         else st
       | _, _ => st) =
      initSt5Step h srAdj eL eR fr' (initSt4Step h fr' (initSt3Step (initSt2Step h z (initSt1Step h z
        { h, z, flatRun := fr', srAdj, eL, eR, rigidSub, verts := [], sel := [], edges := [], ext := [], v2c := [] })))) := by
    intro h srAdj eL eR rigidSub fr'
    extract_lets s0 s1a s1b s1c s1d s1e s1f s1g s1 s2 s3 s4
    have hs0 : s0 = { h, z, flatRun := fr', srAdj, eL, eR, rigidSub, verts := [], sel := [], edges := [], ext := [], v2c := [] } := rfl
    clear_value s0
    have hs1 : s1 = initSt1Step h z s0 := rfl
    clear_value s1a s1b s1c s1d s1e s1f s1g s1
    have hs2 : s2 = initSt2Step h z s1 := rfl
    clear_value s2
    have hs3 : s3 = initSt3Step s2 := rfl
    clear_value s3
    have hs4 : s4 = initSt4Step h fr' s3 := by cases fr' with | none => rfl | some p => rcases p with ⟨L, R⟩; rfl
    clear_value s4
    rw [← hs0, ← hs1, ← hs2, ← hs3, ← hs4]
    cases h with
    | none => rfl
    | some h0 =>
      cases srAdj with
      | none => rfl
      | some sr =>
        cases fr' with
        | none => rfl
        | some p => rcases p with ⟨L, R⟩; rfl
  unfold StripState.initState at hinit
  cases hval : isValidHZ (bucketSpec b).1 z
  · simp [hval] at hinit
  · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hinit
    cases fr with
    | none =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hinit
      refine ⟨rfl, fun _ _ h => (by cases h), ?_⟩
      rw [← hinit]; apply congrArg StripState.refreshAll
      exact hbody (bucketSpec b).1 (bucketSpec b).2.1 (bucketSpec b).2.2.1 (bucketSpec b).2.2.2.1 (bucketSpec b).2.2.2.2 none
    | some p =>
      rcases p with ⟨L, R⟩
      cases hfr_c : (decide (L < R) && decide (R ≤ 7) && (List.range (R - L)).all (fun d => z0 z (L + 1 + d)))
      · simp [hfr_c] at hinit
      · simp only [hfr_c, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hinit
        refine ⟨rfl, ?_, ?_⟩
        · intro L' R' heq
          injection heq with hp; injection hp with hL hR; subst hL; subst hR
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hfr_c
          exact ⟨hfr_c.1.1, hfr_c.1.2, hfr_c.2⟩
        · rw [← hinit]; apply congrArg StripState.refreshAll
          exact hbody (bucketSpec b).1 (bucketSpec b).2.1 (bucketSpec b).2.2.1 (bucketSpec b).2.2.2.1 (bucketSpec b).2.2.2.2 (some (L, R))

/-- Exact characterization of `rName` and `sName` embeddings in `canonicalEmb`. -/
lemma canonicalEmb_rName {M : MinimalCounterexample} (B : StripBreakData M)
    (fr : Option (Nat × Nat)) (d2 : ActiveD2Pts) {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) :
    canonicalEmb B fr d2 (rName B.hOpt i) = some (B.rPt i) := by
  unfold rName
  by_cases hi1 : i = 1
  · subst hi1; simp [canonicalEmb]
  · rw [ite_eq_right (by simp [hi1])]
    by_cases hbrk : B.hOpt = some (i - 1)
    · rw [ite_eq_left (by simp [hbrk])]; simp [canonicalEmb, h1, h5]
    · rw [ite_eq_right (by simp [hbrk])]
      have htd : isTDef B.hOpt (i - 1) = true := by
        simp [isTDef]; refine ⟨⟨by omega, by omega⟩, hbrk⟩
      simp only [canonicalEmb, ite_eq_left htd]
      have hnb := (B.nonbreak_eq_tPt (i := i - 1) (by omega) (by omega) hbrk).2
      rw [show i - 1 + 1 = i by omega] at hnb
      rw [hnb]

lemma canonicalEmb_sName {M : MinimalCounterexample} (B : StripBreakData M)
    (fr : Option (Nat × Nat)) (d2 : ActiveD2Pts) {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) :
    canonicalEmb B fr d2 (sName B.hOpt i) = some (B.sPt i) := by
  unfold sName
  by_cases hi5 : i = 5
  · subst hi5; simp [canonicalEmb]
  · rw [ite_eq_right (by simp [hi5])]
    by_cases hbrk : B.hOpt = some i
    · rw [ite_eq_left (by simp [hbrk])]; simp [canonicalEmb, h1, h5]
    · rw [ite_eq_right (by simp [hbrk])]
      have htd : isTDef B.hOpt i = true := by
        simp [isTDef]; refine ⟨⟨by omega, by omega⟩, hbrk⟩
      simp only [canonicalEmb, ite_eq_left htd]
      rw [(B.nonbreak_eq_tPt h1 (by omega) hbrk).1]

lemma isTDef_iff (h : Option Nat) (i : Nat) :
    isTDef h i = true ↔ 1 ≤ i ∧ i ≤ 4 ∧ h ≠ some i := by
  simp [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, and_assoc]

/-- Exact `ValidVId` predicate for the Round-0 base state (no `.lat`, no `.d2`). -/
def BaseValidVId (h : Option Nat) : VId → Prop
  | .p k => -1 ≤ k ∧ k ≤ 8
  | .q j => j ≤ 7
  | .t i => isTDef h i = true
  | .r i => 1 ≤ i ∧ i ≤ 5 ∧ (i = 1 ∨ h = some (i - 1))
  | .s i => 1 ≤ i ∧ i ≤ 5 ∧ (i = 5 ∨ h = some i)
  | _    => False

lemma rName_valid (h : Option Nat) {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) :
    BaseValidVId h (rName h i) := by
  unfold rName
  by_cases hi1 : i = 1
  · subst hi1; simp [BaseValidVId]
  · rw [ite_eq_right (by simp [hi1])]
    by_cases hbrk : h = some (i - 1)
    · rw [ite_eq_left (by simp [hbrk])]; exact ⟨h1, h5, Or.inr hbrk⟩
    · rw [ite_eq_right (by simp [hbrk])]; exact (isTDef_iff h (i - 1)).mpr ⟨by omega, by omega, hbrk⟩

lemma sName_valid (h : Option Nat) {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) :
    BaseValidVId h (sName h i) := by
  unfold sName
  by_cases hi5 : i = 5
  · subst hi5; simp [BaseValidVId]
  · rw [ite_eq_right (by simp [hi5])]
    by_cases hbrk : h = some i
    · rw [ite_eq_left (by simp [hbrk])]; exact ⟨h1, h5, Or.inr hbrk⟩
    · rw [ite_eq_right (by simp [hbrk])]; exact (isTDef_iff h i).mpr ⟨by omega, by omega, hbrk⟩

/-- Structural + metadata + vertex/edge/ext characterization of `initSt1`. -/
lemma initSt1_props {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {z : Nat} (fr : Option (Nat × Nat)) (hb : BucketHyp B b) (hz : z = B.zMask) :
    let s1 := initSt1 b z fr
    let h := (bucketSpec b).1
    BasicInv s1 ∧
    (s1.h = h ∧ s1.z = z ∧ s1.flatRun = fr ∧ s1.srAdj = (bucketSpec b).2.1 ∧
     s1.eL = (bucketSpec b).2.2.1 ∧ s1.eR = (bucketSpec b).2.2.2.1 ∧
     s1.rigidSub = (bucketSpec b).2.2.2.2 ∧
     s1.hasY1 = false ∧ s1.hasWstar = false ∧ s1.hasX1 = false ∧ s1.hasY1nt = false ∧
     s1.sel = [] ∧ s1.v2c = []) ∧
    (∀ u, s1.hasVert u = true ↔ BaseValidVId h u) ∧
    (s1.getExt (.p (-1)) = 2 ∧ (∀ i : Nat, i ≤ 7 → s1.getExt (.p (Int.ofNat i)) = 0) ∧
     s1.getExt (.q 0) = 4 ∧ (∀ i : Nat, 1 ≤ i → i ≤ 5 → s1.getExt (.q i) = 0) ∧
     s1.getExt (.q 6) = 2 ∧
     (∀ i : Nat, 1 ≤ i → i ≤ 5 → s1.hasVert (.r i) = true → s1.getExt (.r i) = 5) ∧
     (∀ i : Nat, 1 ≤ i → i ≤ 5 → s1.hasVert (.s i) = true → s1.getExt (.s i) = 5)) ∧
    (s1.hasEdge (.p (-1)) (.p 0) = true ∧ s1.hasEdge (.p (-1)) (.q 0) = true ∧
     (∀ i : Nat, i ≤ 7 → s1.hasEdge (.p (Int.ofNat i)) (.p (Int.ofNat (i + 1))) = true ∧
       s1.hasEdge (.p (Int.ofNat i)) (.q i) = true ∧ s1.hasEdge (.p (Int.ofNat (i + 1))) (.q i) = true) ∧
     (∀ i : Nat, 1 ≤ i → i ≤ 7 → z0 z i = true → s1.hasEdge (.q (i - 1)) (.q i) = true) ∧
     (∀ i : Nat, 1 ≤ i → i ≤ 5 → s1.hasEdge (.q i) (rName h i) = true ∧ s1.hasEdge (.q i) (sName h i) = true)) ∧
    (∀ u v, s1.hasEdge u v = true →
      (∃ x y, canonicalEmb B fr (defaultD2 B) u = some x ∧
        canonicalEmb B fr (defaultD2 B) v = some y ∧ dist x y = 1) ∨
      ((u = .p (-1) ∧ v = .q 0) ∨ (v = .p (-1) ∧ u = .q 0))) ∧
    (∀ u i, s1.hasEdge u (.t i) = true → isRS u = false) := by
  -- Build step-by-step across the 7 folds in `initSt1`!
  dsimp only [initSt1, initSt1Step]
  set h := (bucketSpec b).1
  have hh_eq : h = B.hOpt := hb.hh.symm
  -- Step A: `sA` = after adding `p (-1)..p 8` and `q 0..q 7`
  set sA0 := (initSt0 b z fr).addVert (VId.p (-1)) 2
  set sA1 := (List.range 8).foldl (fun s i => s.addVert (VId.p (Int.ofNat i)) 0) sA0
  set sA2 := sA1.addVert (VId.p 8) 4
  set sA := (List.range 8).foldl (fun s i =>
    let cap := if 1 ≤ i && i ≤ 5 then 0 else if i == 6 then 2 else 4
    s.addVert (VId.q i) cap) sA2
  -- Helper: `addVert` preserves `BasicInv`, fields, and tracks `hasVert`/`getExt`
  have hB0 : BasicInv (initSt0 b z fr) := basicInv_empty _ _ _ _ _ _ _
  have hBA0 : BasicInv sA0 := basicInv_addVert hB0 _ _
  have hA0_meta : sA0.h = h ∧ sA0.z = z ∧ sA0.flatRun = fr ∧ sA0.srAdj = (bucketSpec b).2.1 ∧
      sA0.eL = (bucketSpec b).2.2.1 ∧ sA0.eR = (bucketSpec b).2.2.2.1 ∧
      sA0.rigidSub = (bucketSpec b).2.2.2.2 ∧
      sA0.hasY1 = false ∧ sA0.hasWstar = false ∧ sA0.hasX1 = false ∧ sA0.hasY1nt = false ∧
      sA0.sel = [] ∧ sA0.edges = [] ∧ sA0.v2c = [] := by
    have hf := addVert_fields (initSt0 b z fr) (VId.p (-1)) 2
    simp only [initSt0] at hf; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
      hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
      hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1,
      hf.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  -- Fold over `List.range 8` for `p 0..7`
  have hfold_p : ∀ (l : List Nat) (s : StripState),
      BasicInv s → (∀ i ∈ l, s.hasVert (.p (Int.ofNat i)) = false) → l.Nodup →
      let r := l.foldl (fun a i => a.addVert (VId.p (Int.ofNat i)) 0) s
      BasicInv r ∧
      (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
       r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
       r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
       r.sel = s.sel ∧ r.edges = s.edges ∧ r.v2c = s.v2c) ∧
      (∀ u, r.hasVert u = true ↔ s.hasVert u = true ∨ ∃ i ∈ l, u = .p (Int.ofNat i)) ∧
      (∀ i ∈ l, r.getExt (.p (Int.ofNat i)) = 0) ∧
      (∀ u, s.hasVert u = true → (∀ i ∈ l, u ≠ .p (Int.ofNat i)) → r.getExt u = s.getExt u) := by
    intro l; induction l with
    | nil =>
      intro s hB _ _
      exact ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by simp, by simp, fun _ _ _ => rfl⟩
    | cons a rest ih =>
      intro s hB hfresh hnd
      rw [List.nodup_cons] at hnd
      have ha_fresh : s.hasVert (.p (Int.ofNat a)) = false := hfresh a (List.mem_cons_self ..)
      have hB' := basicInv_addVert hB (.p (Int.ofNat a)) 0
      have hf' := addVert_fields s (.p (Int.ofNat a)) 0
      have hrest_fresh : ∀ i ∈ rest, (s.addVert (.p (Int.ofNat a)) 0).hasVert (.p (Int.ofNat i)) = false := by
        intro i hi
        cases hv : (s.addVert (.p (Int.ofNat a)) 0).hasVert (.p (Int.ofNat i))
        · rfl
        · exfalso
          rcases (hasVert_addVert s _ 0 _).mp hv with heq | hold
          · injection heq with hki
            have : i = a := Int.ofNat.inj hki
            exact hnd.1 (this ▸ hi)
          · rw [hfresh i (List.mem_cons_of_mem a hi)] at hold; cases hold
      have hih := ih (s.addVert (.p (Int.ofNat a)) 0) hB' hrest_fresh hnd.2
      simp only [List.foldl_cons]
      refine ⟨hih.1, ?_, ?_, ?_, ?_⟩
      · exact ⟨hih.2.1.1.trans hf'.1, hih.2.1.2.1.trans hf'.2.1, hih.2.1.2.2.1.trans hf'.2.2.1,
          hih.2.1.2.2.2.1.trans hf'.2.2.2.1, hih.2.1.2.2.2.2.1.trans hf'.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.1.trans hf'.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · intro u; rw [hih.2.2.1, hasVert_addVert]; simp only [List.mem_cons]
        constructor
        · rintro ((rfl | hu) | ⟨i, hi, rfl⟩)
          · exact Or.inr ⟨a, Or.inl rfl, rfl⟩
          · exact Or.inl hu
          · exact Or.inr ⟨i, Or.inr hi, rfl⟩
        · rintro (hu | ⟨i, rfl | hi, rfl⟩)
          · exact Or.inl (Or.inr hu)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨i, hi, rfl⟩
      · intro i hi; rcases List.mem_cons.mp hi with rfl | hi'
        · rw [hih.2.2.2.2 (.p (Int.ofNat i)) ((hasVert_addVert ..).mpr (Or.inl rfl))
              (fun j hj hja => by injection hja with h'; exact hnd.1 (Int.ofNat.inj h'.symm ▸ hj))]
          exact (getExt_addVert hB.ext_nodup hB.ext_keys (.p (Int.ofNat i)) 0 (.p (Int.ofNat i)) ((hasVert_addVert ..).mpr (Or.inl rfl))).trans
            (by rw [ite_eq_left rfl, ite_eq_right (by rw [ha_fresh]; simp)])
        · exact hih.2.2.2.1 i hi'
      · intro u hus hu
        have hu' : (s.addVert (.p (Int.ofNat a)) 0).hasVert u = true := (hasVert_addVert ..).mpr (Or.inr hus)
        rw [hih.2.2.2.2 u hu' (fun i hi => hu i (List.mem_cons_of_mem a hi))]
        exact (getExt_addVert hB.ext_nodup hB.ext_keys (.p (Int.ofNat a)) 0 u hu').trans
          (by rw [ite_eq_right (hu a (List.mem_cons_self ..))])
  -- Fold over `List.range 8` for `q 0..7`
  have hfold_q : ∀ (l : List Nat) (s : StripState),
      BasicInv s → (∀ i ∈ l, s.hasVert (.q i) = false) → l.Nodup →
      let r := l.foldl (fun a i =>
        let cap := if 1 ≤ i && i ≤ 5 then 0 else if i == 6 then 2 else 4
        a.addVert (VId.q i) cap) s
      BasicInv r ∧
      (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
       r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
       r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
       r.sel = s.sel ∧ r.edges = s.edges ∧ r.v2c = s.v2c) ∧
      (∀ u, r.hasVert u = true ↔ s.hasVert u = true ∨ ∃ i ∈ l, u = .q i) ∧
      (∀ i ∈ l, r.getExt (.q i) = if 1 ≤ i && i ≤ 5 then 0 else if i == 6 then 2 else 4) ∧
      (∀ u, s.hasVert u = true → (∀ i ∈ l, u ≠ .q i) → r.getExt u = s.getExt u) := by
    intro l; induction l with
    | nil =>
      intro s hB _ _
      exact ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by simp, by simp, fun _ _ _ => rfl⟩
    | cons a rest ih =>
      intro s hB hfresh hnd
      rw [List.nodup_cons] at hnd
      set ca := if 1 ≤ a && a ≤ 5 then 0 else if a == 6 then 2 else 4
      have ha_fresh : s.hasVert (.q a) = false := hfresh a (List.mem_cons_self ..)
      have hB' := basicInv_addVert hB (.q a) ca
      have hf' := addVert_fields s (.q a) ca
      have hrest_fresh : ∀ i ∈ rest, (s.addVert (.q a) ca).hasVert (.q i) = false := by
        intro i hi
        cases hv : (s.addVert (.q a) ca).hasVert (.q i)
        · rfl
        · exfalso
          rcases (hasVert_addVert s _ ca _).mp hv with heq | hold
          · injection heq with hia; exact hnd.1 (hia ▸ hi)
          · rw [hfresh i (List.mem_cons_of_mem a hi)] at hold; cases hold
      have hih := ih (s.addVert (.q a) ca) hB' hrest_fresh hnd.2
      simp only [List.foldl_cons]
      refine ⟨hih.1, ?_, ?_, ?_, ?_⟩
      · exact ⟨hih.2.1.1.trans hf'.1, hih.2.1.2.1.trans hf'.2.1, hih.2.1.2.2.1.trans hf'.2.2.1,
          hih.2.1.2.2.2.1.trans hf'.2.2.2.1, hih.2.1.2.2.2.2.1.trans hf'.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.1.trans hf'.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · intro u; rw [hih.2.2.1, hasVert_addVert]; simp only [List.mem_cons]
        constructor
        · rintro ((rfl | hu) | ⟨i, hi, rfl⟩)
          · exact Or.inr ⟨a, Or.inl rfl, rfl⟩
          · exact Or.inl hu
          · exact Or.inr ⟨i, Or.inr hi, rfl⟩
        · rintro (hu | ⟨i, rfl | hi, rfl⟩)
          · exact Or.inl (Or.inr hu)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨i, hi, rfl⟩
      · intro i hi; rcases List.mem_cons.mp hi with rfl | hi'
        · rw [hih.2.2.2.2 (.q i) ((hasVert_addVert ..).mpr (Or.inl rfl))
              (fun j hj hja => by injection hja with h'; exact hnd.1 (h' ▸ hj))]
          exact (getExt_addVert hB.ext_nodup hB.ext_keys (.q i) ca (.q i) ((hasVert_addVert ..).mpr (Or.inl rfl))).trans
            (by rw [ite_eq_left rfl, ite_eq_right (by rw [ha_fresh]; simp)])
        · exact hih.2.2.2.1 i hi'
      · intro u hus hu
        have hu' : (s.addVert (.q a) ca).hasVert u = true := (hasVert_addVert ..).mpr (Or.inr hus)
        rw [hih.2.2.2.2 u hu' (fun i hi => hu i (List.mem_cons_of_mem a hi))]
        exact (getExt_addVert hB.ext_nodup hB.ext_keys (.q a) ca u hu').trans
          (by rw [ite_eq_right (hu a (List.mem_cons_self ..))])
  -- Instantiate `sA1`, `sA2`, `sA`:
  have hA1 := hfold_p (List.range 8) sA0 hBA0
    (fun i hi => by
      have hi8 := List.mem_range.mp hi
      cases hv : sA0.hasVert (.p (Int.ofNat i))
      · rfl
      · exfalso; rcases (hasVert_addVert _ _ _ _).mp hv with heq | hold
        · injection heq with hk; change (i : Int) = -1 at hk; omega
        · simp [initSt0, StripState.hasVert] at hold) List.nodup_range
  have hBA2 : BasicInv sA2 := basicInv_addVert hA1.1 (.p 8) 4
  have hA2_hv : ∀ u, sA2.hasVert u = true ↔ ∃ k : Int, -1 ≤ k ∧ k ≤ 8 ∧ u = .p k := by
    intro u; rw [hasVert_addVert, hA1.2.2.1, hasVert_addVert]
    simp only [initSt0, StripState.hasVert, List.elem_nil, Bool.false_eq_true, or_false, List.mem_range]
    constructor
    · rintro (hu8 | hum1 | ⟨i, hi, hui⟩)
      · exact ⟨8, by omega, by omega, hu8⟩
      · exact ⟨-1, by omega, by omega, hum1⟩
      · exact ⟨(i : Int), by omega, by omega, hui⟩
    · rintro ⟨k, hk1, hk2, rfl⟩
      by_cases h8 : k = 8
      · exact Or.inl (by subst h8; rfl)
      · by_cases hm1 : k = -1
        · exact Or.inr (Or.inl (by subst hm1; rfl))
        · refine Or.inr (Or.inr ⟨k.toNat, by omega, ?_⟩)
          congr 1; change k = (k.toNat : Int); omega
  have hA := hfold_q (List.range 8) sA2 hBA2
    (fun i _ => by
      cases hv : sA2.hasVert (.q i)
      · rfl
      · exfalso; obtain ⟨k, _, _, heq⟩ := (hA2_hv (.q i)).mp hv; cases heq) List.nodup_range
  have hA_hv : ∀ u, sA.hasVert u = true ↔
      (∃ k : Int, -1 ≤ k ∧ k ≤ 8 ∧ u = .p k) ∨ (∃ j : Nat, j ≤ 7 ∧ u = .q j) := by
    intro u; rw [hA.2.2.1, hA2_hv]; simp only [List.mem_range]; constructor
    · rintro (hp | ⟨i, hi, rfl⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨i, by omega, rfl⟩
    · rintro (hp | ⟨j, hj, rfl⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨j, by omega, rfl⟩
  have hA_meta : sA.h = h ∧ sA.z = z ∧ sA.flatRun = fr ∧ sA.srAdj = (bucketSpec b).2.1 ∧
      sA.eL = (bucketSpec b).2.2.1 ∧ sA.eR = (bucketSpec b).2.2.2.1 ∧
      sA.rigidSub = (bucketSpec b).2.2.2.2 ∧
      sA.hasY1 = false ∧ sA.hasWstar = false ∧ sA.hasX1 = false ∧ sA.hasY1nt = false ∧
      sA.sel = [] ∧ sA.edges = [] ∧ sA.v2c = [] := by
    have hf2 := addVert_fields sA1 (.p 8) 4
    exact ⟨hA.2.1.1.trans (hf2.1.trans (hA1.2.1.1.trans hA0_meta.1)),
      hA.2.1.2.1.trans (hf2.2.1.trans (hA1.2.1.2.1.trans hA0_meta.2.1)),
      hA.2.1.2.2.1.trans (hf2.2.2.1.trans (hA1.2.1.2.2.1.trans hA0_meta.2.2.1)),
      hA.2.1.2.2.2.1.trans (hf2.2.2.2.1.trans (hA1.2.1.2.2.2.1.trans hA0_meta.2.2.2.1)),
      hA.2.1.2.2.2.2.1.trans (hf2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.1.trans hA0_meta.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.2.1.trans hA0_meta.2.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.2.2.1.trans hA0_meta.2.2.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.2.2.2.1.trans hA0_meta.2.2.2.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.2.2.2.2.1.trans hA0_meta.2.2.2.2.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.2.2.2.2.2.1.trans hA0_meta.2.2.2.2.2.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hA0_meta.2.2.2.2.2.2.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hA0_meta.2.2.2.2.2.2.2.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hA1.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hA0_meta.2.2.2.2.2.2.2.2.2.2.2.2.1)),
      hA.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hA1.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hA0_meta.2.2.2.2.2.2.2.2.2.2.2.2.2))⟩
  have hA_ext : sA.getExt (.p (-1)) = 2 ∧ (∀ i : Nat, i ≤ 7 → sA.getExt (.p (Int.ofNat i)) = 0) ∧
      sA.getExt (.q 0) = 4 ∧ (∀ i : Nat, 1 ≤ i → i ≤ 5 → sA.getExt (.q i) = 0) ∧ sA.getExt (.q 6) = 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hA.2.2.2.2 (.p (-1)) ((hA2_hv _).mpr ⟨-1, by omega, by omega, rfl⟩) (fun _ _ h => nomatch h),
          getExt_addVert hA1.1.ext_nodup hA1.1.ext_keys (.p 8) 4 (.p (-1)) ((hA2_hv _).mpr ⟨-1, by omega, by omega, rfl⟩),
          ite_eq_right (by decide),
          hA1.2.2.2.2 (.p (-1)) ((hasVert_addVert ..).mpr (Or.inl rfl)) (fun i _ h => by injection h with h'; change (-1 : Int) = (i : Int) at h'; omega)]
      simp [sA0, initSt0, StripState.addVert, StripState.hasVert, StripState.getExt, vid_beq_self]
    · intro i hi
      rw [hA.2.2.2.2 (.p (Int.ofNat i)) ((hA2_hv _).mpr ⟨(i : Int), by omega, by omega, rfl⟩) (fun _ _ h => nomatch h),
          getExt_addVert hA1.1.ext_nodup hA1.1.ext_keys (.p 8) 4 (.p (Int.ofNat i)) ((hA2_hv _).mpr ⟨(i : Int), by omega, by omega, rfl⟩),
          ite_eq_right (by intro h; injection h with h'; change (i : Int) = 8 at h'; omega),
          hA1.2.2.2.1 i (List.mem_range.mpr (by omega))]
    · rw [hA.2.2.2.1 0 (List.mem_range.mpr (by omega))]; rfl
    · intro i h1 h5; rw [hA.2.2.2.1 i (List.mem_range.mpr (by omega))]; simp [h1, h5]
    · rw [hA.2.2.2.1 6 (List.mem_range.mpr (by omega))]; rfl
  have hA_B : BasicInv sA := hA.1
  clear hA hA2_hv hBA2 hA1 hA0_meta hBA0 hB0
  clear_value sA0 sA1 sA2 sA
  -- Step B: `sB` = after base `p-p`, `p-q`, `q-q` edges (does NOT touch `verts`, `ext`, `sel`, `v2c`!)
  set sB0 := (sA.addEdge (VId.p (-1)) (VId.p 0)).addEdge (VId.p (-1)) (VId.q 0)
  set sB1 := (List.range 8).foldl (fun s i =>
    let pi := VId.p (Int.ofNat i)
    let pip1 := VId.p (Int.ofNat (i + 1))
    let qi := VId.q i
    ((s.addEdge pi pip1).addEdge pi qi).addEdge pip1 qi) sB0
  set sB := (List.range 7).foldl (fun s k =>
    let i := k + 1
    if z0 z i then s.addEdge (VId.q (i - 1)) (VId.q i) else s) sB1
  -- Edge predicate for `sB`:
  let EdgeOkB (u v : VId) : Prop :=
    ((∃ x y, canonicalEmb B fr (defaultD2 B) u = some x ∧
      canonicalEmb B fr (defaultD2 B) v = some y ∧ dist x y = 1) ∨
     ((u = .p (-1) ∧ v = .q 0) ∨ (v = .p (-1) ∧ u = .q 0))) ∧
    (∀ i, u = .t i → False) ∧ (∀ i, v = .t i → False)
  have hEdgeOkB_symm : ∀ u v, EdgeOkB u v → EdgeOkB v u := fun u v ⟨h1, h2, h3⟩ =>
    ⟨h1.elim (fun ⟨x, y, hx, hy, hd⟩ => Or.inl ⟨y, x, hy, hx, by rw [dist_comm]; exact hd⟩)
      (fun h => Or.inr h.symm), h3, h2⟩
  have hB0_inv : BasicInv sB0 ∧
      (sB0.h = sA.h ∧ sB0.z = sA.z ∧ sB0.flatRun = sA.flatRun ∧ sB0.srAdj = sA.srAdj ∧
       sB0.eL = sA.eL ∧ sB0.eR = sA.eR ∧ sB0.rigidSub = sA.rigidSub ∧
       sB0.hasY1 = sA.hasY1 ∧ sB0.hasWstar = sA.hasWstar ∧ sB0.hasX1 = sA.hasX1 ∧ sB0.hasY1nt = sA.hasY1nt ∧
       sB0.verts = sA.verts ∧ sB0.sel = sA.sel ∧ sB0.ext = sA.ext ∧ sB0.v2c = sA.v2c) ∧
      (sB0.hasEdge (.p (-1)) (.p 0) = true ∧ sB0.hasEdge (.p (-1)) (.q 0) = true) ∧
      (∀ u v, sB0.hasEdge u v = true → EdgeOkB u v) := by
    have hp_m1 : sA.hasVert (.p (-1)) = true := (hA_hv _).mpr (Or.inl ⟨-1, by omega, by omega, rfl⟩)
    have hp_0  : sA.hasVert (.p 0) = true := (hA_hv _).mpr (Or.inl ⟨0, by omega, by omega, rfl⟩)
    have hq_0  : sA.hasVert (.q 0) = true := (hA_hv _).mpr (Or.inr ⟨0, by omega, rfl⟩)
    have h1 := addEdge_fields sA (.p (-1)) (.p 0)
    have h2 := addEdge_fields (sA.addEdge (.p (-1)) (.p 0)) (.p (-1)) (.q 0)
    have hBi1 := basicInv_addEdge hA_B hp_m1 hp_0
    have hBi2 := basicInv_addEdge hBi1 (by simp [StripState.hasVert, h1.2.2.2.2.2.2.2.2.2.2.2.1]; exact hp_m1)
      (by simp [StripState.hasVert, h1.2.2.2.2.2.2.2.2.2.2.2.1]; exact hq_0)
    refine ⟨hBi2, ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
      h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, ?_, ?_⟩
    · constructor
      · rw [hasEdge_addEdge]; right; rw [hasEdge_addEdge]; left; exact ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
      · rw [hasEdge_addEdge]; left; exact ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
    · intro u v huv
      rw [hasEdge_addEdge] at huv
      rcases huv with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | huv1
      · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
      · exact ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
      · rw [hasEdge_addEdge] at huv1
        rcases huv1 with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | huv0
        · exact ⟨Or.inl ⟨B.pPt (-1), B.pPt 0, by simp [canonicalEmb], by simp [canonicalEmb], pPt_neg1_p0_dist B.A⟩,
            fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
        · exact ⟨Or.inl ⟨B.pPt 0, B.pPt (-1), by simp [canonicalEmb], by simp [canonicalEmb], by rw [dist_comm]; exact pPt_neg1_p0_dist B.A⟩,
            fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
        · simp [StripState.hasEdge, hA_meta.2.2.2.2.2.2.2.2.2.2.2.2.1] at huv0
  -- Fold over `List.range 8` for triangle edges `(p_i, p_{i+1}, q_i)`
  have hfold_tri : ∀ (l : List Nat) (s : StripState),
      (∀ i ∈ l, i ≤ 7) → BasicInv s →
      (∀ u, s.hasVert u = true ↔ sA.hasVert u = true) →
      (∀ u v, s.hasEdge u v = true → EdgeOkB u v) →
      let r := l.foldl (fun a i =>
        let pi := VId.p (Int.ofNat i); let pip1 := VId.p (Int.ofNat (i + 1)); let qi := VId.q i
        ((a.addEdge pi pip1).addEdge pi qi).addEdge pip1 qi) s
      BasicInv r ∧
      (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
       r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
       r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
       r.verts = s.verts ∧ r.sel = s.sel ∧ r.ext = s.ext ∧ r.v2c = s.v2c) ∧
      (∀ u v, s.hasEdge u v = true → r.hasEdge u v = true) ∧
      (∀ i ∈ l, r.hasEdge (.p (i : Int)) (.p ((i + 1 : Nat) : Int)) = true ∧
        r.hasEdge (.p (i : Int)) (.q i) = true ∧ r.hasEdge (.p ((i + 1 : Nat) : Int)) (.q i) = true) ∧
      (∀ u v, r.hasEdge u v = true → EdgeOkB u v) := by
    intro l; induction l with
    | nil =>
      intro s _ hB _ hE
      exact ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ _ h => h, by simp, hE⟩
    | cons a rest ih =>
      intro s hl hB hvs hE
      have ha7 : a ≤ 7 := hl a (List.mem_cons_self ..)
      have hpa : s.hasVert (.p (a : Int)) = true := (hvs _).mpr ((hA_hv _).mpr (Or.inl ⟨a, by omega, by omega, rfl⟩))
      have hpap1 : s.hasVert (.p ((a + 1 : Nat) : Int)) = true := (hvs _).mpr ((hA_hv _).mpr (Or.inl ⟨((a + 1 : Nat) : Int), by omega, by omega, rfl⟩))
      have hqa : s.hasVert (.q a) = true := (hvs _).mpr ((hA_hv _).mpr (Or.inr ⟨a, ha7, rfl⟩))
      set s' := ((s.addEdge (.p (a : Int)) (.p ((a + 1 : Nat) : Int))).addEdge (.p (a : Int)) (.q a)).addEdge (.p ((a + 1 : Nat) : Int)) (.q a)
      have hf1 := addEdge_fields s (.p (a : Int)) (.p ((a + 1 : Nat) : Int))
      have hf2 := addEdge_fields (s.addEdge (.p (a : Int)) (.p ((a + 1 : Nat) : Int))) (.p (a : Int)) (.q a)
      have hf3 := addEdge_fields ((s.addEdge (.p (a : Int)) (.p ((a + 1 : Nat) : Int))).addEdge (.p (a : Int)) (.q a)) (.p ((a + 1 : Nat) : Int)) (.q a)
      have hvs1 : ∀ u, (s.addEdge (.p (a : Int)) (.p ((a + 1 : Nat) : Int))).hasVert u = true ↔ s.hasVert u = true :=
        fun u => by simp only [StripState.hasVert, hf1.2.2.2.2.2.2.2.2.2.2.2.1]
      have hvs2 : ∀ u, ((s.addEdge (.p (a : Int)) (.p ((a + 1 : Nat) : Int))).addEdge (.p (a : Int)) (.q a)).hasVert u = true ↔ s.hasVert u = true :=
        fun u => by simp only [StripState.hasVert, hf2.2.2.2.2.2.2.2.2.2.2.2.1, hf1.2.2.2.2.2.2.2.2.2.2.2.1]
      have hB' : BasicInv s' :=
        basicInv_addEdge (basicInv_addEdge (basicInv_addEdge hB hpa hpap1) ((hvs1 _).mpr hpa) ((hvs1 _).mpr hqa))
          ((hvs2 _).mpr hpap1) ((hvs2 _).mpr hqa)
      have hvs' : ∀ u, s'.hasVert u = true ↔ sA.hasVert u = true := fun u => by
        rw [← hvs u]; simp only [StripState.hasVert, s', hf3.2.2.2.2.2.2.2.2.2.2.2.1, hf2.2.2.2.2.2.2.2.2.2.2.2.1, hf1.2.2.2.2.2.2.2.2.2.2.2.1]
      have hE' : ∀ u v, s'.hasEdge u v = true → EdgeOkB u v := by
        intro u v huv
        dsimp only [s'] at huv
        rw [hasEdge_addEdge] at huv
        rcases huv with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | huv2
        · exact ⟨Or.inl ⟨B.pPt ((a + 1 : Nat) : Int), B.qPt a,
            by simp [canonicalEmb]; omega, by simp [canonicalEmb, ha7], (qPt_dists B.A ha7).2⟩,
            fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
        · exact hEdgeOkB_symm _ _ ⟨Or.inl ⟨B.pPt ((a + 1 : Nat) : Int), B.qPt a,
            by simp [canonicalEmb]; omega, by simp [canonicalEmb, ha7], (qPt_dists B.A ha7).2⟩,
            fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
        · rw [hasEdge_addEdge] at huv2
          rcases huv2 with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | huv1
          · exact ⟨Or.inl ⟨B.pPt (a : Int), B.qPt a,
              by simp [canonicalEmb]; omega, by simp [canonicalEmb, ha7], (qPt_dists B.A ha7).1⟩,
              fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
          · exact hEdgeOkB_symm _ _ ⟨Or.inl ⟨B.pPt (a : Int), B.qPt a,
              by simp [canonicalEmb]; omega, by simp [canonicalEmb, ha7], (qPt_dists B.A ha7).1⟩,
              fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
          · rw [hasEdge_addEdge] at huv1
            rcases huv1 with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | huv0
            · exact ⟨Or.inl ⟨B.pPt (a : Int), B.pPt ((a + 1 : Nat) : Int),
                by simp [canonicalEmb]; omega, by simp [canonicalEmb]; omega, pPt_edge_dist B.A ha7⟩,
                fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
            · exact hEdgeOkB_symm _ _ ⟨Or.inl ⟨B.pPt (a : Int), B.pPt ((a + 1 : Nat) : Int),
                by simp [canonicalEmb]; omega, by simp [canonicalEmb]; omega, pPt_edge_dist B.A ha7⟩,
                fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
            · exact hE u v huv0
      have hih := ih s' (fun i hi => hl i (List.mem_cons_of_mem a hi)) hB' hvs' hE'
      simp only [List.foldl_cons]
      have hmono : ∀ u v, s.hasEdge u v = true → s'.hasEdge u v = true := fun u v h => by
        dsimp only [s']; rw [hasEdge_addEdge]; right; rw [hasEdge_addEdge]; right; rw [hasEdge_addEdge]; right; exact h
      refine ⟨hih.1, ?_, fun u v h => hih.2.2.1 u v (hmono u v h), ?_, hih.2.2.2.2⟩
      · exact ⟨hih.2.1.1.trans (hf3.1.trans (hf2.1.trans hf1.1)),
          hih.2.1.2.1.trans (hf3.2.1.trans (hf2.2.1.trans hf1.2.1)),
          hih.2.1.2.2.1.trans (hf3.2.2.1.trans (hf2.2.2.1.trans hf1.2.2.1)),
          hih.2.1.2.2.2.1.trans (hf3.2.2.2.1.trans (hf2.2.2.2.1.trans hf1.2.2.2.1)),
          hih.2.1.2.2.2.2.1.trans (hf3.2.2.2.2.1.trans (hf2.2.2.2.2.1.trans hf1.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)),
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2))⟩
      · intro i hi; rcases List.mem_cons.mp hi with rfl | hi'
        · refine ⟨hih.2.2.1 _ _ ?_, hih.2.2.1 _ _ ?_, hih.2.2.1 _ _ ?_⟩
          · dsimp only [s']; rw [hasEdge_addEdge]; right; rw [hasEdge_addEdge]; right; rw [hasEdge_addEdge]; left
            exact ⟨fun he => (by injection he with h'; omega), Or.inl ⟨rfl, rfl⟩⟩
          · dsimp only [s']; rw [hasEdge_addEdge]; right; rw [hasEdge_addEdge]; left
            exact ⟨fun he => VId.noConfusion he, Or.inl ⟨rfl, rfl⟩⟩
          · dsimp only [s']; rw [hasEdge_addEdge]; left
            exact ⟨fun he => VId.noConfusion he, Or.inl ⟨rfl, rfl⟩⟩
        · exact hih.2.2.2.1 i hi'
  -- Fold over `List.range 7` for `q_{i-1} - q_i` edges
  have hfold_qq : ∀ (l : List Nat) (s : StripState),
      (∀ k ∈ l, k ≤ 6) → BasicInv s →
      (∀ u, s.hasVert u = true ↔ sA.hasVert u = true) →
      (∀ u v, s.hasEdge u v = true → EdgeOkB u v) →
      let r := l.foldl (fun a k => let i := k + 1; if z0 z i then a.addEdge (VId.q (i - 1)) (VId.q i) else a) s
      BasicInv r ∧
      (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
       r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
       r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
       r.verts = s.verts ∧ r.sel = s.sel ∧ r.ext = s.ext ∧ r.v2c = s.v2c) ∧
      (∀ u v, s.hasEdge u v = true → r.hasEdge u v = true) ∧
      (∀ k ∈ l, z0 z (k + 1) = true → r.hasEdge (.q k) (.q (k + 1)) = true) ∧
      (∀ u v, r.hasEdge u v = true → EdgeOkB u v) := by
    intro l; induction l with
    | nil =>
      intro s _ hB _ hE
      exact ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ _ h => h, by simp, hE⟩
    | cons a rest ih =>
      intro s hl hB hvs hE
      have ha6 : a ≤ 6 := hl a (List.mem_cons_self ..)
      simp only [List.foldl_cons]
      by_cases hza : z0 z (a + 1) = true
      · rw [ite_eq_left hza]
        have hq1 : s.hasVert (.q a) = true := (hvs _).mpr ((hA_hv _).mpr (Or.inr ⟨a, by omega, rfl⟩))
        have hq2 : s.hasVert (.q (a + 1)) = true := (hvs _).mpr ((hA_hv _).mpr (Or.inr ⟨a + 1, by omega, rfl⟩))
        have hf := addEdge_fields s (.q a) (.q (a + 1))
        have hB' := basicInv_addEdge hB hq1 hq2
        have hvs' : ∀ u, (s.addEdge (.q a) (.q (a + 1))).hasVert u = true ↔ sA.hasVert u = true :=
          fun u => by rw [← hvs u]; simp only [StripState.hasVert, hf.2.2.2.2.2.2.2.2.2.2.2.1]
        have hτ0 : B.tau1 (a + 1) = 0 := (B.z0_iff (a + 1) (by omega) (by omega)).mp (hz ▸ hza)
        have hd1 : dist (B.qPt a) (B.qPt (a + 1)) = 1 := by
          have := (dist_q_prev_eq_one_iff B.A (i := a + 1) (by omega) (by omega)).mpr hτ0
          simpa using this
        have hE' : ∀ u v, (s.addEdge (.q a) (.q (a + 1))).hasEdge u v = true → EdgeOkB u v := by
          intro u v huv; rw [hasEdge_addEdge] at huv
          rcases huv with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h0
          · exact ⟨Or.inl ⟨B.qPt a, B.qPt (a + 1), by simp [canonicalEmb]; omega, by simp [canonicalEmb]; omega, hd1⟩,
              fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
          · exact hEdgeOkB_symm _ _ ⟨Or.inl ⟨B.qPt a, B.qPt (a + 1), by simp [canonicalEmb]; omega, by simp [canonicalEmb]; omega, hd1⟩,
              fun _ h => VId.noConfusion h, fun _ h => VId.noConfusion h⟩
          · exact hE u v h0
        have hih := ih _ (fun k hk => hl k (List.mem_cons_of_mem a hk)) hB' hvs' hE'
        refine ⟨hih.1, ?_, fun u v h => hih.2.2.1 u v ((hasEdge_addEdge ..).mpr (Or.inr h)), ?_, hih.2.2.2.2⟩
        · exact ⟨hih.2.1.1.trans hf.1, hih.2.1.2.1.trans hf.2.1, hih.2.1.2.2.1.trans hf.2.2.1,
            hih.2.1.2.2.2.1.trans hf.2.2.2.1, hih.2.1.2.2.2.2.1.trans hf.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.1.trans hf.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        · intro k hk hzk; rcases List.mem_cons.mp hk with rfl | hk'
          · exact hih.2.2.1 _ _ ((hasEdge_addEdge ..).mpr (Or.inl ⟨by intro he; injection he with h'; omega, Or.inl ⟨rfl, rfl⟩⟩))
          · exact hih.2.2.2.1 k hk' hzk
      · rw [ite_eq_right hza]
        have hih := ih s (fun k hk => hl k (List.mem_cons_of_mem a hk)) hB hvs hE
        refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_, hih.2.2.2.2⟩
        intro k hk hzk; rcases List.mem_cons.mp hk with rfl | hk'
        · exact (hza hzk).elim
        · exact hih.2.2.2.1 k hk' hzk
  have hB1 := hfold_tri (List.range 8) sB0 (fun i hi => by have := List.mem_range.mp hi; omega)
    hB0_inv.1 (fun u => by simp only [StripState.hasVert, hB0_inv.2.1.2.2.2.2.2.2.2.2.2.2.2.1]) hB0_inv.2.2.2
  have hB := hfold_qq (List.range 7) sB1 (fun k hk => by have := List.mem_range.mp hk; omega)
    hB1.1 (fun u => by dsimp only [sB1]; simp only [StripState.hasVert, hB1.2.1.2.2.2.2.2.2.2.2.2.2.2.1, hB0_inv.2.1.2.2.2.2.2.2.2.2.2.2.2.1]) hB1.2.2.2.2
  -- Step C: fold over `List.range 5` for `rName h (k+1), sName h (k+1)`
  have hfold_rs : ∀ (l : List Nat) (s : StripState),
      (∀ k ∈ l, k ≤ 4) → BasicInv s →
      (∀ i, 1 ≤ i → i ≤ 5 → s.hasVert (.q i) = true) →
      (∀ u, s.hasVert u = true → BaseValidVId h u) →
      (∀ i, 1 ≤ i → i ≤ 5 → s.hasVert (.r i) = true → s.getExt (.r i) = 5) →
      (∀ i, 1 ≤ i → i ≤ 5 → s.hasVert (.s i) = true → s.getExt (.s i) = 5) →
      (∀ u v, s.hasEdge u v = true →
        (∃ x y, canonicalEmb B fr (defaultD2 B) u = some x ∧
          canonicalEmb B fr (defaultD2 B) v = some y ∧ dist x y = 1) ∨
        ((u = .p (-1) ∧ v = .q 0) ∨ (v = .p (-1) ∧ u = .q 0))) →
      (∀ u i, s.hasEdge u (.t i) = true → isRS u = false) →
      let r := l.foldl (fun a k =>
        let i := k + 1; let rn := rName h i; let sn := sName h i
        (((a.addVert rn 5).addVert sn 5).addEdge (VId.q i) rn).addEdge (VId.q i) sn) s
      BasicInv r ∧
      (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
       r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
       r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
       r.sel = s.sel ∧ r.v2c = s.v2c) ∧
      (∀ u, r.hasVert u = true ↔ s.hasVert u = true ∨ ∃ k ∈ l, u = rName h (k + 1) ∨ u = sName h (k + 1)) ∧
      (∀ u, s.hasVert u = true → isPQ u = true → r.getExt u = s.getExt u) ∧
      (∀ i, 1 ≤ i → i ≤ 5 → r.hasVert (.r i) = true → r.getExt (.r i) = 5) ∧
      (∀ i, 1 ≤ i → i ≤ 5 → r.hasVert (.s i) = true → r.getExt (.s i) = 5) ∧
      (∀ u v, s.hasEdge u v = true → r.hasEdge u v = true) ∧
      (∀ k ∈ l, r.hasEdge (.q (k + 1)) (rName h (k + 1)) = true ∧ r.hasEdge (.q (k + 1)) (sName h (k + 1)) = true) ∧
      (∀ u v, r.hasEdge u v = true →
        (∃ x y, canonicalEmb B fr (defaultD2 B) u = some x ∧
          canonicalEmb B fr (defaultD2 B) v = some y ∧ dist x y = 1) ∨
        ((u = .p (-1) ∧ v = .q 0) ∨ (v = .p (-1) ∧ u = .q 0))) ∧
      (∀ u i, r.hasEdge u (.t i) = true → isRS u = false) := by
    intro l; induction l with
    | nil =>
      intro s _ hB _ _ hr5 hs5 hE hnt
      exact ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by simp, fun _ _ _ => rfl, hr5, hs5, fun _ _ h => h, by simp, hE, hnt⟩
    | cons a rest ih =>
      intro s hl hB hq hv hr5 hs5 hE hnt
      have ha4 : a ≤ 4 := hl a (List.mem_cons_self ..)
      set i := a + 1
      set rn := rName h i
      set sn := sName h i
      have hrn_notPQ : isPQ rn = false := by
        dsimp only [rn, rName]; split_ifs <;> rfl
      have hsn_notPQ : isPQ sn = false := by
        dsimp only [sn, sName]; split_ifs <;> rfl
      have hrn_ne_q : VId.q i ≠ rn := by intro heq; rw [← heq] at hrn_notPQ; cases hrn_notPQ
      have hsn_ne_q : VId.q i ≠ sn := by intro heq; rw [← heq] at hsn_notPQ; cases hsn_notPQ
      set s1 := s.addVert rn 5
      set s2 := s1.addVert sn 5
      set s3 := s2.addEdge (.q i) rn
      set s4 := s3.addEdge (.q i) sn
      have hB1 := basicInv_addVert hB rn 5
      have hB2 := basicInv_addVert hB1 sn 5
      have hf1 := addVert_fields s rn 5
      have hf2 := addVert_fields s1 sn 5
      have hf3 := addEdge_fields s2 (.q i) rn
      have hf4 := addEdge_fields s3 (.q i) sn
      have hq2 : s2.hasVert (.q i) = true := (hasVert_addVert ..).mpr (Or.inr ((hasVert_addVert ..).mpr (Or.inr (hq i (by omega) (by omega)))))
      have hrn2 : s2.hasVert rn = true := (hasVert_addVert ..).mpr (Or.inr ((hasVert_addVert ..).mpr (Or.inl rfl)))
      have hsn2 : s2.hasVert sn = true := (hasVert_addVert ..).mpr (Or.inl rfl)
      have hB3 : BasicInv s3 := basicInv_addEdge hB2 hq2 hrn2
      have hB4 : BasicInv s4 := basicInv_addEdge hB3
        (by dsimp only [s3]; simp only [StripState.hasVert, hf3.2.2.2.2.2.2.2.2.2.2.2.1]; exact hq2)
        (by dsimp only [s3]; simp only [StripState.hasVert, hf3.2.2.2.2.2.2.2.2.2.2.2.1]; exact hsn2)
      have hv4 : ∀ u, s4.hasVert u = true ↔ s.hasVert u = true ∨ u = rn ∨ u = sn := by
        intro u
        have hveq : s4.verts = s2.verts := hf4.2.2.2.2.2.2.2.2.2.2.2.1.trans hf3.2.2.2.2.2.2.2.2.2.2.2.1
        have h1' : s4.hasVert u = s2.hasVert u := by simp only [StripState.hasVert, hveq]
        rw [h1']; dsimp only [s2, s1]
        rw [hasVert_addVert, hasVert_addVert]
        constructor
        · rintro (rfl | rfl | hs); exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl); exact Or.inl hs
        · rintro (hs | rfl | rfl); exact Or.inr (Or.inr hs); exact Or.inr (Or.inl rfl); exact Or.inl rfl
      have hext4 : ∀ u, s4.getExt u = s2.getExt u := fun u => by
        have hex : s4.ext = s2.ext := hf4.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simp only [StripState.getExt, hex]
      have hext_r1 : ∀ j, 1 ≤ j → j ≤ 5 → s1.hasVert (.r j) = true → s1.getExt (.r j) = 5 := by
        intro j h1 j5 hj; rw [getExt_addVert hB.ext_nodup hB.ext_keys rn 5 (.r j) hj]
        split_ifs with heq hhv
        · rw [← heq] at hhv ⊢; rw [hr5 j h1 j5 hhv]; rfl
        · rfl
        · exact hr5 j h1 j5 (by rcases (hasVert_addVert ..).mp hj with h' | h'; exact (heq h').elim; exact h')
      have hext_s1 : ∀ j, 1 ≤ j → j ≤ 5 → s1.hasVert (.s j) = true → s1.getExt (.s j) = 5 := by
        intro j h1 j5 hj; rw [getExt_addVert hB.ext_nodup hB.ext_keys rn 5 (.s j) hj]
        split_ifs with heq hhv
        · rw [← heq] at hhv ⊢; rw [hs5 j h1 j5 hhv]; rfl
        · rfl
        · exact hs5 j h1 j5 (by rcases (hasVert_addVert ..).mp hj with h' | h'; exact (heq h').elim; exact h')
      have hext_r4 : ∀ j, 1 ≤ j → j ≤ 5 → s4.hasVert (.r j) = true → s4.getExt (.r j) = 5 := by
        intro j h1 j5 hj
        have hj2 : s2.hasVert (.r j) = true := by
          rcases (hv4 (.r j)).mp hj with hs | hr | hs'
          · exact (hasVert_addVert ..).mpr (Or.inr ((hasVert_addVert ..).mpr (Or.inr hs)))
          · rw [hr]; exact hrn2
          · rw [hs']; exact hsn2
        rw [hext4, getExt_addVert hB1.ext_nodup hB1.ext_keys sn 5 (.r j) hj2]
        split_ifs with heq hhv
        · rw [← heq] at hhv ⊢; rw [hext_r1 j h1 j5 hhv]; rfl
        · rfl
        · exact hext_r1 j h1 j5 (by rcases (hasVert_addVert ..).mp hj2 with h' | h'; exact (heq h').elim; exact h')
      have hext_s4 : ∀ j, 1 ≤ j → j ≤ 5 → s4.hasVert (.s j) = true → s4.getExt (.s j) = 5 := by
        intro j h1 j5 hj
        have hj2 : s2.hasVert (.s j) = true := by
          rcases (hv4 (.s j)).mp hj with hs | hr | hs'
          · exact (hasVert_addVert ..).mpr (Or.inr ((hasVert_addVert ..).mpr (Or.inr hs)))
          · rw [hr]; exact hrn2
          · rw [hs']; exact hsn2
        rw [hext4, getExt_addVert hB1.ext_nodup hB1.ext_keys sn 5 (.s j) hj2]
        split_ifs with heq hhv
        · rw [← heq] at hhv ⊢; rw [hext_s1 j h1 j5 hhv]; rfl
        · rfl
        · exact hext_s1 j h1 j5 (by rcases (hasVert_addVert ..).mp hj2 with h' | h'; exact (heq h').elim; exact h')
      have hs2_edges : s2.edges = s.edges := hf2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hE4 : ∀ u v, s4.hasEdge u v = true →
          (∃ x y, canonicalEmb B fr (defaultD2 B) u = some x ∧
            canonicalEmb B fr (defaultD2 B) v = some y ∧ dist x y = 1) ∨
          ((u = .p (-1) ∧ v = .q 0) ∨ (v = .p (-1) ∧ u = .q 0)) := by
        intro u v huv; dsimp only [s4, s3] at huv
        rw [hasEdge_addEdge, hasEdge_addEdge] at huv
        rcases huv with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h0
        · exact Or.inl ⟨B.qPt i, B.sPt i, by simp [canonicalEmb]; omega,
            by rw [show sn = sName B.hOpt i from by rw [← hh_eq]]; exact canonicalEmb_sName B fr _ (by omega) (by omega),
            B.sPt_dist (by omega) (by omega)⟩
        · exact Or.inl ⟨B.sPt i, B.qPt i,
            by rw [show sn = sName B.hOpt i from by rw [← hh_eq]]; exact canonicalEmb_sName B fr _ (by omega) (by omega),
            by simp [canonicalEmb]; omega, by rw [dist_comm]; exact B.sPt_dist (by omega) (by omega)⟩
        · exact Or.inl ⟨B.qPt i, B.rPt i, by simp [canonicalEmb]; omega,
            by rw [show rn = rName B.hOpt i from by rw [← hh_eq]]; exact canonicalEmb_rName B fr _ (by omega) (by omega),
            B.rPt_dist (by omega) (by omega)⟩
        · exact Or.inl ⟨B.rPt i, B.qPt i,
            by rw [show rn = rName B.hOpt i from by rw [← hh_eq]]; exact canonicalEmb_rName B fr _ (by omega) (by omega),
            by simp [canonicalEmb]; omega, by rw [dist_comm]; exact B.rPt_dist (by omega) (by omega)⟩
        · have h0' : s.hasEdge u v = true := by simpa only [StripState.hasEdge, hs2_edges] using h0
          exact hE u v h0'
      have hnt4 : ∀ u j, s4.hasEdge u (.t j) = true → isRS u = false := by
        intro u j huv; dsimp only [s4, s3] at huv
        rw [hasEdge_addEdge, hasEdge_addEdge] at huv
        rcases huv with ⟨_, ⟨rfl, _⟩ | ⟨_, hqt⟩⟩ | ⟨_, ⟨rfl, _⟩ | ⟨_, hqt⟩⟩ | h0
        · rfl
        · cases hqt
        · rfl
        · cases hqt
        · have h0' : s.hasEdge u (.t j) = true := by simpa only [StripState.hasEdge, hs2_edges] using h0
          exact hnt u j h0'
      have hih := ih s4 (fun k hk => hl k (List.mem_cons_of_mem a hk)) hB4
        (fun j h1 j5 => (hv4 (.q j)).mpr (Or.inl (hq j h1 j5)))
        (fun u hu => by
          rcases (hv4 u).mp hu with hs | rfl | rfl
          · exact hv u hs
          · exact rName_valid h (by omega) (by omega)
          · exact sName_valid h (by omega) (by omega))
        hext_r4 hext_s4 hE4 hnt4
      simp only [List.foldl_cons]
      have hmono : ∀ u v, s.hasEdge u v = true → s4.hasEdge u v = true := fun u v he => by
        dsimp only [s4, s3]; rw [hasEdge_addEdge]; right; rw [hasEdge_addEdge]; right
        simpa only [StripState.hasEdge, hs2_edges] using he
      refine ⟨hih.1, ?_, ?_, ?_, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
        fun u v he => hih.2.2.2.2.2.2.1 u v (hmono u v he), ?_, hih.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2⟩
      · exact ⟨hih.2.1.1.trans (hf4.1.trans (hf3.1.trans (hf2.1.trans hf1.1))),
          hih.2.1.2.1.trans (hf4.2.1.trans (hf3.2.1.trans (hf2.2.1.trans hf1.2.1))),
          hih.2.1.2.2.1.trans (hf4.2.2.1.trans (hf3.2.2.1.trans (hf2.2.2.1.trans hf1.2.2.1))),
          hih.2.1.2.2.2.1.trans (hf4.2.2.2.1.trans (hf3.2.2.2.1.trans (hf2.2.2.2.1.trans hf1.2.2.2.1))),
          hih.2.1.2.2.2.2.1.trans (hf4.2.2.2.2.1.trans (hf3.2.2.2.2.1.trans (hf2.2.2.2.2.1.trans hf1.2.2.2.2.1))),
          hih.2.1.2.2.2.2.2.1.trans (hf4.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.1))),
          hih.2.1.2.2.2.2.2.2.1.trans (hf4.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.1))),
          hih.2.1.2.2.2.2.2.2.2.1.trans (hf4.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.1))),
          hih.2.1.2.2.2.2.2.2.2.2.1.trans (hf4.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.1))),
          hih.2.1.2.2.2.2.2.2.2.2.2.1.trans (hf4.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.1))),
          hih.2.1.2.2.2.2.2.2.2.2.2.2.1.trans (hf4.2.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.1))),
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf4.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.1))),
          hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.trans (hf4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.2)))⟩
      · intro u; rw [hih.2.2.1, hv4]; simp only [List.mem_cons]
        constructor
        · rintro ((hs | rfl | rfl) | ⟨k, hk, hku⟩)
          · exact Or.inl hs
          · exact Or.inr ⟨a, Or.inl rfl, Or.inl rfl⟩
          · exact Or.inr ⟨a, Or.inl rfl, Or.inr rfl⟩
          · exact Or.inr ⟨k, Or.inr hk, hku⟩
        · rintro (hs | ⟨k, rfl | hk, hku⟩)
          · exact Or.inl (Or.inl hs)
          · exact Or.inl (Or.inr hku)
          · exact Or.inr ⟨k, hk, hku⟩
      · intro u hus huPQ
        have hu1 : s1.hasVert u = true := (hasVert_addVert ..).mpr (Or.inr hus)
        have hu2 : s2.hasVert u = true := (hasVert_addVert ..).mpr (Or.inr hu1)
        have hu4 : s4.hasVert u = true := (hv4 u).mpr (Or.inl hus)
        rw [hih.2.2.2.1 u hu4 huPQ, hext4, getExt_addVert hB1.ext_nodup hB1.ext_keys sn 5 u hu2,
            ite_eq_right (fun heq => by rw [heq, hsn_notPQ] at huPQ; cases huPQ),
            getExt_addVert hB.ext_nodup hB.ext_keys rn 5 u hu1,
            ite_eq_right (fun heq => by rw [heq, hrn_notPQ] at huPQ; cases huPQ)]
      · intro k hk; rcases List.mem_cons.mp hk with rfl | hk'
        · refine ⟨hih.2.2.2.2.2.2.1 _ _ ?_, hih.2.2.2.2.2.2.1 _ _ ?_⟩
          · dsimp only [s4, s3]; rw [hasEdge_addEdge]; right; rw [hasEdge_addEdge]; left; exact ⟨hrn_ne_q, Or.inl ⟨rfl, rfl⟩⟩
          · dsimp only [s4, s3]; rw [hasEdge_addEdge]; left; exact ⟨hsn_ne_q, Or.inl ⟨rfl, rfl⟩⟩
        · exact hih.2.2.2.2.2.2.2.1 k hk'
  have hB_verts : sB.verts = sA.verts :=
    hB.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.2.2.2.2.2.2.1)
  have hB_ext : sB.ext = sA.ext :=
    hB.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hB_hv : ∀ u, sB.hasVert u = true ↔ sA.hasVert u = true := fun u => by simp only [StripState.hasVert, hB_verts]
  have hB_B : BasicInv sB := hB.1
  have hB_E : ∀ u v, sB.hasEdge u v = true → EdgeOkB u v := hB.2.2.2.2
  have hB_meta : sB.h = sA.h ∧ sB.z = sA.z ∧ sB.flatRun = sA.flatRun ∧ sB.srAdj = sA.srAdj ∧
      sB.eL = sA.eL ∧ sB.eR = sA.eR ∧ sB.rigidSub = sA.rigidSub ∧
      sB.hasY1 = sA.hasY1 ∧ sB.hasWstar = sA.hasWstar ∧ sB.hasX1 = sA.hasX1 ∧ sB.hasY1nt = sA.hasY1nt ∧
      sB.sel = sA.sel ∧ sB.v2c = sA.v2c :=
    ⟨hB.2.1.1.trans (hB1.2.1.1.trans hB0_inv.2.1.1),
     hB.2.1.2.1.trans (hB1.2.1.2.1.trans hB0_inv.2.1.2.1),
     hB.2.1.2.2.1.trans (hB1.2.1.2.2.1.trans hB0_inv.2.1.2.2.1),
     hB.2.1.2.2.2.1.trans (hB1.2.1.2.2.2.1.trans hB0_inv.2.1.2.2.2.1),
     hB.2.1.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.1),
     hB.2.1.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.1),
     hB.2.1.2.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.2.1),
     hB.2.1.2.2.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.2.2.1),
     hB.2.1.2.2.2.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.2.2.2.1),
     hB.2.1.2.2.2.2.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.2.2.2.2.1),
     hB.2.1.2.2.2.2.2.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.2.2.2.2.2.1),
     hB.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hB1.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hB0_inv.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1),
     hB.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hB1.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hB0_inv.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
  have hB_edges : sB.hasEdge (.p (-1)) (.p 0) = true ∧ sB.hasEdge (.p (-1)) (.q 0) = true ∧
      (∀ i : Nat, i ≤ 7 → sB.hasEdge (.p (Int.ofNat i)) (.p (Int.ofNat (i + 1))) = true ∧
        sB.hasEdge (.p (Int.ofNat i)) (.q i) = true ∧ sB.hasEdge (.p (Int.ofNat (i + 1))) (.q i) = true) ∧
      (∀ i : Nat, 1 ≤ i → i ≤ 7 → z0 z i = true → sB.hasEdge (.q (i - 1)) (.q i) = true) :=
    ⟨hB.2.2.1 _ _ (hB1.2.2.1 _ _ hB0_inv.2.2.1.1),
     hB.2.2.1 _ _ (hB1.2.2.1 _ _ hB0_inv.2.2.1.2),
     fun i hi => let ht := hB1.2.2.2.1 i (List.mem_range.mpr (by omega))
       ⟨hB.2.2.1 _ _ ht.1, hB.2.2.1 _ _ ht.2.1, hB.2.2.1 _ _ ht.2.2⟩,
     fun i h1 h7 hzi => by
       have hq := hB.2.2.2.1 (i - 1) (List.mem_range.mpr (by omega)) (by rw [show i - 1 + 1 = i by omega]; exact hzi)
       rwa [show i - 1 + 1 = i by omega] at hq⟩
  clear hB hB1 hB0_inv
  clear_value sB0 sB1 sB
  have hC := hfold_rs (List.range 5) sB (fun k hk => by have := List.mem_range.mp hk; omega) hB_B
    (fun i h1 h5 => (hB_hv _).mpr ((hA_hv _).mpr (Or.inr ⟨i, by omega, rfl⟩)))
    (fun u hu => by
      rcases (hA_hv u).mp ((hB_hv u).mp hu) with ⟨k, h1, h2, rfl⟩ | ⟨j, hj, rfl⟩
      · exact ⟨h1, h2⟩
      · exact hj)
    (fun i _ _ hi => by rcases (hA_hv _).mp ((hB_hv _).mp hi) with ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h')
    (fun i _ _ hi => by rcases (hA_hv _).mp ((hB_hv _).mp hi) with ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h')
    (fun u v huv => (hB_E u v huv).1)
    (fun u i huv => False.elim ((hB_E u (.t i) huv).2.2 i rfl))
  -- Combine all assertions for `initSt1`!
  refine ⟨hC.1, ?_, ?_, ?_, ?_, hC.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2⟩
  · exact ⟨hC.2.1.1.trans (hB_meta.1.trans hA_meta.1),
      hC.2.1.2.1.trans (hB_meta.2.1.trans hA_meta.2.1),
      hC.2.1.2.2.1.trans (hB_meta.2.2.1.trans hA_meta.2.2.1),
      hC.2.1.2.2.2.1.trans (hB_meta.2.2.2.1.trans hA_meta.2.2.2.1),
      hC.2.1.2.2.2.2.1.trans (hB_meta.2.2.2.2.1.trans hA_meta.2.2.2.2.1),
      hC.2.1.2.2.2.2.2.1.trans (hB_meta.2.2.2.2.2.1.trans hA_meta.2.2.2.2.2.1),
      hC.2.1.2.2.2.2.2.2.1.trans (hB_meta.2.2.2.2.2.2.1.trans hA_meta.2.2.2.2.2.2.1),
      hC.2.1.2.2.2.2.2.2.2.1.trans (hB_meta.2.2.2.2.2.2.2.1.trans hA_meta.2.2.2.2.2.2.2.1),
      hC.2.1.2.2.2.2.2.2.2.2.1.trans (hB_meta.2.2.2.2.2.2.2.2.1.trans hA_meta.2.2.2.2.2.2.2.2.1),
      hC.2.1.2.2.2.2.2.2.2.2.2.1.trans (hB_meta.2.2.2.2.2.2.2.2.2.1.trans hA_meta.2.2.2.2.2.2.2.2.2.1),
      hC.2.1.2.2.2.2.2.2.2.2.2.2.1.trans (hB_meta.2.2.2.2.2.2.2.2.2.2.1.trans hA_meta.2.2.2.2.2.2.2.2.2.2.1),
      hC.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans (hB_meta.2.2.2.2.2.2.2.2.2.2.2.1.trans hA_meta.2.2.2.2.2.2.2.2.2.2.2.1),
      hC.2.1.2.2.2.2.2.2.2.2.2.2.2.2.trans (hB_meta.2.2.2.2.2.2.2.2.2.2.2.2.trans hA_meta.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
  · intro u; rw [hC.2.2.1, hB_hv, hA_hv]; simp only [List.mem_range]
    constructor
    · rintro ((⟨k, h1, h2, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨k, hk, rfl | rfl⟩)
      · exact ⟨h1, h2⟩
      · exact hj
      · exact rName_valid h (by omega) (by omega)
      · exact sName_valid h (by omega) (by omega)
    · intro hvalid
      cases u with
      | p k => exact Or.inl (Or.inl ⟨k, hvalid.1, hvalid.2, rfl⟩)
      | q j => exact Or.inl (Or.inr ⟨j, hvalid, rfl⟩)
      | t i =>
        rcases (isTDef_iff h i).mp hvalid with ⟨h1, h4, hnb⟩
        refine Or.inr ⟨i - 1, by omega, Or.inr ?_⟩
        rw [show i - 1 + 1 = i by omega]; simp [sName, show i ≠ 5 by omega, hnb]
      | r i =>
        rcases hvalid with ⟨h1, h5, rfl | hbrk⟩
        · exact Or.inr ⟨0, by omega, Or.inl (by simp [rName])⟩
        · refine Or.inr ⟨i - 1, by omega, Or.inl ?_⟩
          rw [show i - 1 + 1 = i by omega]
          by_cases hi1 : i = 1
          · subst hi1; simp [rName]
          · simp [rName, hi1, hbrk]
      | s i =>
        rcases hvalid with ⟨h1, h5, rfl | hbrk⟩
        · exact Or.inr ⟨4, by omega, Or.inr (by simp [sName])⟩
        · refine Or.inr ⟨i - 1, by omega, Or.inr ?_⟩
          rw [show i - 1 + 1 = i by omega]
          by_cases hi5 : i = 5
          · subst hi5; simp [sName]
          · simp [sName, hi5, hbrk]
      | lat _ _ => cases hvalid
      | d2 _ => cases hvalid
  · have hget_PQ : ∀ u, sA.hasVert u = true → isPQ u = true →
        ((List.range 5).foldl (fun a k =>
          let i := k + 1; let rn := rName h i; let sn := sName h i
          (((a.addVert rn 5).addVert sn 5).addEdge (VId.q i) rn).addEdge (VId.q i) sn) sB).getExt u = sA.getExt u := by
      intro u hus hu; rw [hC.2.2.2.1 u ((hB_hv u).mpr hus) hu]; simp [StripState.getExt, hB_ext]
    refine ⟨?_, ?_, ?_, ?_, ?_, hC.2.2.2.2.1, hC.2.2.2.2.2.1⟩
    · rw [hget_PQ (.p (-1)) ((hA_hv _).mpr (Or.inl ⟨-1, by omega, by omega, rfl⟩)) rfl, hA_ext.1]
    · intro i hi; rw [hget_PQ (.p (Int.ofNat i)) ((hA_hv _).mpr (Or.inl ⟨(i : Int), by omega, by omega, rfl⟩)) rfl, hA_ext.2.1 i hi]
    · rw [hget_PQ (.q 0) ((hA_hv _).mpr (Or.inr ⟨0, by omega, rfl⟩)) rfl, hA_ext.2.2.1]
    · intro i h1 h5; rw [hget_PQ (.q i) ((hA_hv _).mpr (Or.inr ⟨i, by omega, rfl⟩)) rfl, hA_ext.2.2.2.1 i h1 h5]
    · rw [hget_PQ (.q 6) ((hA_hv _).mpr (Or.inr ⟨6, by omega, rfl⟩)) rfl, hA_ext.2.2.2.2]
  · refine ⟨hC.2.2.2.2.2.2.1 _ _ hB_edges.1,
      hC.2.2.2.2.2.2.1 _ _ hB_edges.2.1,
      fun i hi =>
        let ht := hB_edges.2.2.1 i hi
        ⟨hC.2.2.2.2.2.2.1 _ _ ht.1, hC.2.2.2.2.2.2.1 _ _ ht.2.1, hC.2.2.2.2.2.2.1 _ _ ht.2.2⟩,
      fun i h1 h7 hzi => hC.2.2.2.2.2.2.1 _ _ (hB_edges.2.2.2 i h1 h7 hzi),
      fun i h1 h5 => by
        have hrs := hC.2.2.2.2.2.2.2.1 (i - 1) (List.mem_range.mpr (by omega))
        rw [show i - 1 + 1 = i by omega] at hrs; exact hrs⟩

/-- Helper: `initSt2` preserves `BasicInv`, `verts`, `sel`, `v2c`, adds the `t_i` edges & sets `ext(t_i) = 2`. -/
lemma initSt2_props {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {z : Nat} (fr : Option (Nat × Nat)) (hb : BucketHyp B b) (hz : z = B.zMask) :
    let s2 := initSt2 b z fr
    let s1 := initSt1 b z fr
    let h := (bucketSpec b).1
    BasicInv s2 ∧
    (s2.h = h ∧ s2.z = z ∧ s2.flatRun = fr ∧ s2.srAdj = (bucketSpec b).2.1 ∧
     s2.eL = (bucketSpec b).2.2.1 ∧ s2.eR = (bucketSpec b).2.2.2.1 ∧
     s2.rigidSub = (bucketSpec b).2.2.2.2 ∧
     s2.hasY1 = false ∧ s2.hasWstar = false ∧ s2.hasX1 = false ∧ s2.hasY1nt = false ∧
     s2.verts = s1.verts ∧ s2.sel = [] ∧ s2.v2c = []) ∧
    (∀ u, isT u = false → s2.getExt u = s1.getExt u) ∧
    (∀ i, isTDef h i = true → s2.getExt (.t i) = 2) ∧
    (∀ u v, s1.hasEdge u v = true → s2.hasEdge u v = true) ∧
    (∀ i, isTDef h i = true →
      (isTDef h (i - 1) = true → z0 z i = true → z0 z (i + 1) = true → s2.hasEdge (.t (i - 1)) (.t i) = true) ∧
      (isTDef h (i - 1) = false → s2.hasEdge (rName h i) (.t i) = true) ∧
      (isTDef h (i + 1) = true → z0 z (i + 1) = true → z0 z (i + 2) = true → s2.hasEdge (.t i) (.t (i + 1)) = true) ∧
      (isTDef h (i + 1) = false → s2.hasEdge (.t i) (sName h (i + 1)) = true)) ∧
    (∀ u v, s2.hasEdge u v = true →
      (∃ x y, canonicalEmb B fr (defaultD2 B) u = some x ∧
        canonicalEmb B fr (defaultD2 B) v = some y ∧ dist x y = 1) ∨
      SpeculativeEdge B s2 (defaultD2 B) u v) ∧
    (∀ u i, s2.hasEdge u (.t i) = true → isRS u = true → u = .r i ∨ u = .s (i + 1)) := by
  have h1 := initSt1_props fr hb hz
  dsimp only [initSt2, initSt2Step]
  set s1 := initSt1 b z fr
  clear_value s1
  set h := (bucketSpec b).1
  have hh_eq : h = B.hOpt := hb.hh.symm
  let EdgeOk2 (u v : VId) : Prop :=
    (∃ x y, canonicalEmb B fr (defaultD2 B) u = some x ∧
      canonicalEmb B fr (defaultD2 B) v = some y ∧ dist x y = 1) ∨
    ((u = .p (-1) ∧ v = .q 0) ∨ (v = .p (-1) ∧ u = .q 0)) ∨
    (∃ i, v = .t i ∧ isTDef h i = true ∧
      (canonicalEmb B fr (defaultD2 B) u = some (B.rPt i) ∨ canonicalEmb B fr (defaultD2 B) u = some (B.sPt (i + 1)))) ∨
    (∃ i, u = .t i ∧ isTDef h i = true ∧
      (canonicalEmb B fr (defaultD2 B) v = some (B.rPt i) ∨ canonicalEmb B fr (defaultD2 B) v = some (B.sPt (i + 1))))
  have hfold : ∀ (l : List Nat) (s : StripState),
      (∀ k ∈ l, k ≤ 3) → BasicInv s →
      (∀ u, s.hasVert u = true ↔ BaseValidVId h u) →
      (∀ u v, s.hasEdge u v = true → EdgeOk2 u v) →
      (∀ u i, s.hasEdge u (.t i) = true → isRS u = true → u = .r i ∨ u = .s (i + 1)) →
      let r := l.foldl (fun s k =>
        let i := k + 1
        if !isTDef h i then s
        else
          let ti := VId.t i
          let s :=
            if isTDef h (i - 1) then
              if z0 z i && z0 z (i + 1) then s.addEdge (VId.t (i - 1)) ti else s
            else s.addEdge (rName h i) ti
          let s :=
            if isTDef h (i + 1) then
              if z0 z (i + 1) && z0 z (i + 2) then s.addEdge ti (VId.t (i + 1)) else s
            else s.addEdge ti (sName h (i + 1))
          s.setExt ti 2) s
      BasicInv r ∧
      (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
       r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
       r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
       r.verts = s.verts ∧ r.sel = s.sel ∧ r.v2c = s.v2c) ∧
      (∀ u, isT u = false → r.getExt u = s.getExt u) ∧
      (∀ j, s.getExt (.t j) = 2 → r.getExt (.t j) = 2) ∧
      (∀ k ∈ l, isTDef h (k + 1) = true → r.getExt (.t (k + 1)) = 2) ∧
      (∀ u v, s.hasEdge u v = true → r.hasEdge u v = true) ∧
      (∀ k ∈ l, isTDef h (k + 1) = true →
        let i := k + 1
        (isTDef h (i - 1) = true → z0 z i = true → z0 z (i + 1) = true → r.hasEdge (.t (i - 1)) (.t i) = true) ∧
        (isTDef h (i - 1) = false → r.hasEdge (rName h i) (.t i) = true) ∧
        (isTDef h (i + 1) = true → z0 z (i + 1) = true → z0 z (i + 2) = true → r.hasEdge (.t i) (.t (i + 1)) = true) ∧
        (isTDef h (i + 1) = false → r.hasEdge (.t i) (sName h (i + 1)) = true)) ∧
      (∀ u v, r.hasEdge u v = true → EdgeOk2 u v) ∧
      (∀ u i, r.hasEdge u (.t i) = true → isRS u = true → u = .r i ∨ u = .s (i + 1)) := by
    intro l; induction l with
    | nil =>
      intro s _ hB _ hE hrs
      exact ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ _ => rfl, fun _ h => h, by simp, fun _ _ h => h, by simp, hE, hrs⟩
    | cons a rest ih =>
      intro s hl hB hvs hE hrs
      have ha3 : a ≤ 3 := hl a (List.mem_cons_self ..)
      set i := a + 1
      simp only [List.foldl_cons]
      by_cases htd : isTDef h i = true
      · rw [ite_eq_right (by dsimp only [i] at htd; simp [htd])]
        have hti_v : s.hasVert (.t i) = true := (hvs _).mpr htd
        -- Step 1 (`sa`): left edge to `.t i`
        set sa := if isTDef h (i - 1) then
            if z0 z i && z0 z (i + 1) then s.addEdge (VId.t (i - 1)) (VId.t i) else s
          else s.addEdge (rName h i) (VId.t i)
        have hsa_B : BasicInv sa ∧
            (sa.h = s.h ∧ sa.z = s.z ∧ sa.flatRun = s.flatRun ∧ sa.srAdj = s.srAdj ∧
             sa.eL = s.eL ∧ sa.eR = s.eR ∧ sa.rigidSub = s.rigidSub ∧
             sa.hasY1 = s.hasY1 ∧ sa.hasWstar = s.hasWstar ∧ sa.hasX1 = s.hasX1 ∧ sa.hasY1nt = s.hasY1nt ∧
             sa.verts = s.verts ∧ sa.sel = s.sel ∧ sa.ext = s.ext ∧ sa.v2c = s.v2c) ∧
            (∀ u v, s.hasEdge u v = true → sa.hasEdge u v = true) ∧
            (isTDef h (i - 1) = true → z0 z i = true → z0 z (i + 1) = true → sa.hasEdge (.t (i - 1)) (.t i) = true) ∧
            (isTDef h (i - 1) = false → sa.hasEdge (rName h i) (.t i) = true) ∧
            (∀ u v, sa.hasEdge u v = true → EdgeOk2 u v) ∧
            (∀ u j, sa.hasEdge u (.t j) = true → isRS u = true → u = .r j ∨ u = .s (j + 1)) := by
          dsimp only [sa]
          by_cases htm : isTDef h (i - 1) = true
          · rw [ite_eq_left htm]
            by_cases hzz : (z0 z i && z0 z (i + 1)) = true
            · rw [ite_eq_left hzz]
              have hzz' := Bool.and_eq_true _ _ |>.mp hzz
              have htm_v : s.hasVert (.t (i - 1)) = true := (hvs _).mpr htm
              have hτi : B.tau1 i = 0 := (B.z0_iff i (by omega) (by omega)).mp (hz ▸ hzz'.1)
              have hτip1 : B.tau1 (i + 1) = 0 := (B.z0_iff (i + 1) (by omega) (by omega)).mp (hz ▸ hzz'.2)
              have hd1 : dist (B.tPt (i - 1)) (B.tPt i) = 1 := by
                have := (dist_t_succ_eq_one_iff B.A (i := i - 1) (by omega)).mpr ⟨by rw [show i - 1 + 1 = i by omega]; exact hτi, by rw [show i - 1 + 2 = i + 1 by omega]; exact hτip1⟩
                rw [show i - 1 + 1 = i by omega] at this; exact this
              refine ⟨basicInv_addEdge hB htm_v hti_v, addEdge_fields s _ _,
                fun u v he => (hasEdge_addEdge ..).mpr (Or.inr he),
                fun _ _ _ => (hasEdge_addEdge ..).mpr (Or.inl ⟨by intro he; injection he with h'; omega, Or.inl ⟨rfl, rfl⟩⟩),
                fun hf => (by cases htm.symm.trans hf), ?_, ?_⟩
              · intro u v huv; rw [hasEdge_addEdge] at huv
                rcases huv with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h0
                · exact Or.inl ⟨B.tPt (i - 1), B.tPt i, by simp [canonicalEmb, ← hh_eq, htm], by simp [canonicalEmb, ← hh_eq, htd], hd1⟩
                · exact Or.inl ⟨B.tPt i, B.tPt (i - 1), by simp [canonicalEmb, ← hh_eq, htd], by simp [canonicalEmb, ← hh_eq, htm], by rw [dist_comm]; exact hd1⟩
                · exact hE u v h0
              · intro u j huv huRS; rw [hasEdge_addEdge] at huv
                rcases huv with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | h0
                · simp [isRS] at huRS
                · simp [isRS] at huRS
                · exact hrs u j h0 huRS
            · rw [ite_eq_right hzz]
              refine ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
                fun _ _ he => he, fun _ h1 h2 => (hzz (by simp [h1, h2])).elim,
                fun hf => (by cases htm.symm.trans hf), hE, hrs⟩
          · rw [ite_eq_right htm]
            have htm_f : isTDef h (i - 1) = false := by cases hc : isTDef h (i - 1); rfl; exact (htm hc).elim
            have hrn_eq : rName h i = .r i := by
              unfold rName; by_cases hi1 : i = 1
              · rw [hi1]; simp
              · rw [ite_eq_right (by simp [hi1])]
                have hbrk : h = some (i - 1) := by
                  by_contra hnb; exact htm ((isTDef_iff h (i - 1)).mpr ⟨by omega, by omega, hnb⟩)
                simp [hbrk]
            have hrn_v : s.hasVert (rName h i) = true := (hvs _).mpr (rName_valid h (by omega) (by omega))
            refine ⟨basicInv_addEdge hB hrn_v hti_v, addEdge_fields s _ _,
              fun u v he => (hasEdge_addEdge ..).mpr (Or.inr he),
              fun ht => (htm ht).elim,
              fun _ => (hasEdge_addEdge ..).mpr (Or.inl ⟨fun he => VId.noConfusion (hrn_eq ▸ he), Or.inl ⟨rfl, rfl⟩⟩), ?_, ?_⟩
            · intro u v huv; rw [hasEdge_addEdge] at huv
              rcases huv with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h0
              · exact Or.inr (Or.inr (Or.inl ⟨i, rfl, htd, Or.inl (by rw [hh_eq]; exact canonicalEmb_rName B fr _ (by omega) (by omega))⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨i, rfl, htd, Or.inl (by rw [hh_eq]; exact canonicalEmb_rName B fr _ (by omega) (by omega))⟩))
              · exact hE u v h0
            · intro u j huv huRS; rw [hasEdge_addEdge] at huv
              rcases huv with ⟨_, ⟨rfl, heq⟩ | ⟨rfl, heq⟩⟩ | h0
              · injection heq with hj; subst hj; exact Or.inl hrn_eq
              · simp [isRS] at huRS
              · exact hrs u j h0 huRS
        -- Step 2 (`sb`): right edge from `.t i`
        set sb := if isTDef h (i + 1) then
            if z0 z (i + 1) && z0 z (i + 2) then sa.addEdge (VId.t i) (VId.t (i + 1)) else sa
          else sa.addEdge (VId.t i) (sName h (i + 1))
        have hsa_vs : ∀ u, sa.hasVert u = true ↔ BaseValidVId h u := fun u => by
          rw [← hvs u]; simp [StripState.hasVert, hsa_B.2.1.2.2.2.2.2.2.2.2.2.2.2.1]
        have hsb_B : BasicInv sb ∧
            (sb.h = sa.h ∧ sb.z = sa.z ∧ sb.flatRun = sa.flatRun ∧ sb.srAdj = sa.srAdj ∧
             sb.eL = sa.eL ∧ sb.eR = sa.eR ∧ sb.rigidSub = sa.rigidSub ∧
             sb.hasY1 = sa.hasY1 ∧ sb.hasWstar = sa.hasWstar ∧ sb.hasX1 = sa.hasX1 ∧ sb.hasY1nt = sa.hasY1nt ∧
             sb.verts = sa.verts ∧ sb.sel = sa.sel ∧ sb.ext = sa.ext ∧ sb.v2c = sa.v2c) ∧
            (∀ u v, sa.hasEdge u v = true → sb.hasEdge u v = true) ∧
            (isTDef h (i + 1) = true → z0 z (i + 1) = true → z0 z (i + 2) = true → sb.hasEdge (.t i) (.t (i + 1)) = true) ∧
            (isTDef h (i + 1) = false → sb.hasEdge (.t i) (sName h (i + 1)) = true) ∧
            (∀ u v, sb.hasEdge u v = true → EdgeOk2 u v) ∧
            (∀ u j, sb.hasEdge u (.t j) = true → isRS u = true → u = .r j ∨ u = .s (j + 1)) := by
          dsimp only [sb]
          by_cases htp : isTDef h (i + 1) = true
          · rw [ite_eq_left htp]
            by_cases hzz : (z0 z (i + 1) && z0 z (i + 2)) = true
            · rw [ite_eq_left hzz]
              have hzz' := Bool.and_eq_true _ _ |>.mp hzz
              have htp_v : sa.hasVert (.t (i + 1)) = true := (hsa_vs _).mpr htp
              have hτ1 : B.tau1 (i + 1) = 0 := (B.z0_iff (i + 1) (by omega) (by omega)).mp (hz ▸ hzz'.1)
              have hτ2 : B.tau1 (i + 2) = 0 := (B.z0_iff (i + 2) (by omega) (by omega)).mp (hz ▸ hzz'.2)
              have hd1 : dist (B.tPt i) (B.tPt (i + 1)) = 1 :=
                (dist_t_succ_eq_one_iff B.A (i := i) (by omega)).mpr ⟨hτ1, hτ2⟩
              refine ⟨basicInv_addEdge hsa_B.1 ((hsa_vs _).mpr htd) htp_v, addEdge_fields sa _ _,
                fun u v he => (hasEdge_addEdge ..).mpr (Or.inr he),
                fun _ _ _ => (hasEdge_addEdge ..).mpr (Or.inl ⟨by intro he; injection he with h'; omega, Or.inl ⟨rfl, rfl⟩⟩),
                fun hf => (by cases htp.symm.trans hf), ?_, ?_⟩
              · intro u v huv; rw [hasEdge_addEdge] at huv
                rcases huv with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h0
                · exact Or.inl ⟨B.tPt i, B.tPt (i + 1), by simp [canonicalEmb, ← hh_eq, htd], by simp [canonicalEmb, ← hh_eq, htp], hd1⟩
                · exact Or.inl ⟨B.tPt (i + 1), B.tPt i, by simp [canonicalEmb, ← hh_eq, htp], by simp [canonicalEmb, ← hh_eq, htd], by rw [dist_comm]; exact hd1⟩
                · exact hsa_B.2.2.2.2.2.1 u v h0
              · intro u j huv huRS; rw [hasEdge_addEdge] at huv
                rcases huv with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | h0
                · simp [isRS] at huRS
                · simp [isRS] at huRS
                · exact hsa_B.2.2.2.2.2.2 u j h0 huRS
            · rw [ite_eq_right hzz]
              refine ⟨hsa_B.1, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
                fun _ _ he => he, fun _ h1 h2 => (hzz (by simp [h1, h2])).elim,
                fun hf => (by cases htp.symm.trans hf), hsa_B.2.2.2.2.2.1, hsa_B.2.2.2.2.2.2⟩
          · rw [ite_eq_right htp]
            have hsn_eq : sName h (i + 1) = .s (i + 1) := by
              unfold sName; by_cases hi4 : i = 4
              · rw [hi4]; simp
              · rw [ite_eq_right (by simp; omega)]
                have hbrk : h = some (i + 1) := by
                  by_contra hnb; exact htp ((isTDef_iff h (i + 1)).mpr ⟨by omega, by omega, hnb⟩)
                simp [hbrk]
            have hsn_v : sa.hasVert (sName h (i + 1)) = true := (hsa_vs _).mpr (sName_valid h (by omega) (by omega))
            refine ⟨basicInv_addEdge hsa_B.1 ((hsa_vs _).mpr htd) hsn_v, addEdge_fields sa _ _,
              fun u v he => (hasEdge_addEdge ..).mpr (Or.inr he),
              fun ht => (htp ht).elim,
              fun _ => (hasEdge_addEdge ..).mpr (Or.inl ⟨fun he => VId.noConfusion (hsn_eq ▸ he.symm), Or.inl ⟨rfl, rfl⟩⟩), ?_, ?_⟩
            · intro u v huv; rw [hasEdge_addEdge] at huv
              rcases huv with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h0
              · exact Or.inr (Or.inr (Or.inr ⟨i, rfl, htd, Or.inr (by rw [hh_eq]; exact canonicalEmb_sName B fr _ (by omega) (by omega))⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨i, rfl, htd, Or.inr (by rw [hh_eq]; exact canonicalEmb_sName B fr _ (by omega) (by omega))⟩))
              · exact hsa_B.2.2.2.2.2.1 u v h0
            · intro u j huv huRS; rw [hasEdge_addEdge] at huv
              rcases huv with ⟨_, ⟨rfl, _⟩ | ⟨rfl, heq⟩⟩ | h0
              · simp [isRS] at huRS
              · injection heq with hj; subst hj; exact Or.inr hsn_eq
              · exact hsa_B.2.2.2.2.2.2 u j h0 huRS
        -- Step 3 (`sc`): `sb.setExt (.t i) 2`
        set sc := sb.setExt (.t i) 2
        have hsc_B := basicInv_setExt hsb_B.1 (.t i) 2
        have hsb_vs : ∀ u, sb.hasVert u = true ↔ BaseValidVId h u := fun u => by
          rw [← hsa_vs u]; simp [StripState.hasVert, hsb_B.2.1.2.2.2.2.2.2.2.2.2.2.2.1]
        have hsc_vs : ∀ u, sc.hasVert u = true ↔ BaseValidVId h u := fun u => by
          simpa [sc, StripState.setExt, StripState.hasVert] using hsb_vs u
        have hih := ih sc (fun k hk => hl k (List.mem_cons_of_mem a hk)) hsc_B hsc_vs
          (fun u v huv => hsb_B.2.2.2.2.2.1 u v (by simpa [sc, StripState.setExt, StripState.hasEdge] using huv))
          (fun u j huv => hsb_B.2.2.2.2.2.2 u j (by simpa [sc, StripState.setExt, StripState.hasEdge] using huv))
        rcases hih with ⟨hih_B, hih_m, hih_nonT, hih_keepT, hih_t2, hih_mono, hih_tedges, hih_E, hih_rs⟩
        have hmono : ∀ u v, s.hasEdge u v = true → sc.hasEdge u v = true := fun u v he =>
          hsb_B.2.2.1 u v (hsa_B.2.2.1 u v he)
        have hsb_ext : sb.ext = s.ext :=
          hsb_B.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hsc_ti : sc.getExt (.t i) = 2 := by
          rw [getExt_setExt hsb_B.1.ext_nodup hsb_B.1.ext_keys (.t i) 2 (.t i) ((hsb_vs _).mpr htd),
              ite_eq_left rfl]
        refine ⟨hih_B, ?_, ?_, ?_, ?_, fun u v he => hih_mono u v (hmono u v he), ?_, hih_E, hih_rs⟩
        · exact ⟨hih_m.1.trans (hsb_B.2.1.1.trans hsa_B.2.1.1),
            hih_m.2.1.trans (hsb_B.2.1.2.1.trans hsa_B.2.1.2.1),
            hih_m.2.2.1.trans (hsb_B.2.1.2.2.1.trans hsa_B.2.1.2.2.1),
            hih_m.2.2.2.1.trans (hsb_B.2.1.2.2.2.1.trans hsa_B.2.1.2.2.2.1),
            hih_m.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.1),
            hih_m.2.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.1),
            hih_m.2.2.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.2.1),
            hih_m.2.2.2.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.2.2.1),
            hih_m.2.2.2.2.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.2.2.2.1),
            hih_m.2.2.2.2.2.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.2.2.2.2.1),
            hih_m.2.2.2.2.2.2.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.2.2.2.2.2.1),
            hih_m.2.2.2.2.2.2.2.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.2.2.2.2.2.2.1),
            hih_m.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hsb_B.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsa_B.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1),
            hih_m.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hsb_B.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hsa_B.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
        · intro u huT
          rw [hih_nonT u huT]
          by_cases huv : sb.hasVert u = true
          · rw [getExt_setExt hsb_B.1.ext_nodup hsb_B.1.ext_keys (.t i) 2 u huv,
                ite_eq_right (fun heq => by rw [heq] at huT; cases huT)]
            simp [StripState.getExt, hsb_ext]
          · have hnot : ∀ p ∈ sb.ext, p.1 ≠ u := fun p hp hpe => huv ((hsb_B.1.ext_keys u).mp ⟨p, hp, hpe⟩)
            have hsc_e : sc.getExt u = 0 := by
              simp only [sc, StripState.getExt, StripState.setExt]
              have : (sb.ext.map (fun p => if p.1 == .t i then (VId.t i, 2) else p)).find? (fun p => p.1 == u) = none := by
                rw [List.find?_eq_none]; intro q hq
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
                split_ifs with hp1
                · have hp1' : p.1 = VId.t i := (vid_beq_iff _ _).mp hp1
                  simp [vid_beq_iff, ← hp1', hnot p hp]
                · simp [vid_beq_iff, hnot p hp]
              rw [this]
            have hs_e : s.getExt u = 0 := by
              simp only [StripState.getExt, ← hsb_ext]
              have : sb.ext.find? (fun p => p.1 == u) = none := by
                rw [List.find?_eq_none]; intro p hp; simp [vid_beq_iff, hnot p hp]
              rw [this]
            rw [hsc_e, hs_e]
        · intro j hj
          apply hih_keepT j
          by_cases hji : j = i
          · subst hji; exact hsc_ti
          · by_cases hvj : sb.hasVert (.t j) = true
            · rw [getExt_setExt hsb_B.1.ext_nodup hsb_B.1.ext_keys (.t i) 2 (.t j) hvj,
                  ite_eq_right (fun h => hji (by injection h))]
              simpa [StripState.getExt, hsb_ext] using hj
            · exfalso
              have hnot : ∀ p ∈ sb.ext, p.1 ≠ .t j := fun p hp hpe => hvj ((hsb_B.1.ext_keys (.t j)).mp ⟨p, hp, hpe⟩)
              have : s.getExt (.t j) = 0 := by
                simp only [StripState.getExt, ← hsb_ext]
                have : sb.ext.find? (fun p => p.1 == .t j) = none := by
                  rw [List.find?_eq_none]; intro p hp; simp [vid_beq_iff, hnot p hp]
                rw [this]
              omega
        · intro k hk htk; rcases List.mem_cons.mp hk with rfl | hk'
          · exact hih_keepT i hsc_ti
          · exact hih_t2 k hk' htk
        · intro k hk htk; rcases List.mem_cons.mp hk with rfl | hk'
          · exact ⟨fun h1 h2 h3 => hih_mono _ _ (hsb_B.2.2.1 _ _ (hsa_B.2.2.2.1 h1 h2 h3)),
              fun h1 => hih_mono _ _ (hsb_B.2.2.1 _ _ (hsa_B.2.2.2.2.1 h1)),
              fun h1 h2 h3 => hih_mono _ _ (hsb_B.2.2.2.1 h1 h2 h3),
              fun h1 => hih_mono _ _ (hsb_B.2.2.2.2.1 h1)⟩
          · exact hih_tedges k hk' htk
      · rw [ite_eq_left (by dsimp only [i] at htd; simp [htd])]
        have hih := ih s (fun k hk => hl k (List.mem_cons_of_mem a hk)) hB hvs hE hrs
        rcases hih with ⟨hih_B, hih_m, hih_nonT, hih_keepT, hih_t2, hih_mono, hih_tedges, hih_E, hih_rs⟩
        refine ⟨hih_B, hih_m, hih_nonT, hih_keepT, ?_, hih_mono, ?_, hih_E, hih_rs⟩
        · intro k hk htk; rcases List.mem_cons.mp hk with rfl | hk'
          · exact (htd htk).elim
          · exact hih_t2 k hk' htk
        · intro k hk htk; rcases List.mem_cons.mp hk with rfl | hk'
          · exact (htd htk).elim
          · exact hih_tedges k hk' htk
  rcases h1 with ⟨h1_B, h1_m, h1_vs, _, _, h1_E, h1_rs⟩
  have hres := hfold (List.range 4) s1 (fun k hk => by have := List.mem_range.mp hk; omega)
    h1_B h1_vs
    (fun u v huv => by
      rcases h1_E u v huv with hdist | hpm1
      · exact Or.inl hdist
      · exact Or.inr (Or.inl hpm1))
    (fun u j huv huRS => by have := h1_rs u j huv; rw [huRS] at this; cases this)
  rcases hres with ⟨hB2, hm2, hnonT2, _, ht2, hmono2, htedges2, hE2, hrs2⟩
  refine ⟨hB2, ?_, hnonT2, ?_, hmono2, ?_, ?_, hrs2⟩
  · exact ⟨hm2.1.trans h1_m.1, hm2.2.1.trans h1_m.2.1, hm2.2.2.1.trans h1_m.2.2.1,
      hm2.2.2.2.1.trans h1_m.2.2.2.1, hm2.2.2.2.2.1.trans h1_m.2.2.2.2.1,
      hm2.2.2.2.2.2.1.trans h1_m.2.2.2.2.2.1, hm2.2.2.2.2.2.2.1.trans h1_m.2.2.2.2.2.2.1,
      hm2.2.2.2.2.2.2.2.1.trans h1_m.2.2.2.2.2.2.2.1, hm2.2.2.2.2.2.2.2.2.1.trans h1_m.2.2.2.2.2.2.2.2.1,
      hm2.2.2.2.2.2.2.2.2.2.1.trans h1_m.2.2.2.2.2.2.2.2.2.1, hm2.2.2.2.2.2.2.2.2.2.2.1.trans h1_m.2.2.2.2.2.2.2.2.2.2.1,
      hm2.2.2.2.2.2.2.2.2.2.2.2.1, hm2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1_m.2.2.2.2.2.2.2.2.2.2.2.1,
      hm2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h1_m.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro i htd
    have hi := (isTDef_iff h i).mp htd
    have := ht2 (i - 1) (List.mem_range.mpr (by omega)) (by rwa [show i - 1 + 1 = i by omega])
    rwa [show i - 1 + 1 = i by omega] at this
  · intro i htd
    have hi := (isTDef_iff h i).mp htd
    have := htedges2 (i - 1) (List.mem_range.mpr (by omega)) (by rwa [show i - 1 + 1 = i by omega])
    rwa [show i - 1 + 1 = i by omega] at this
  · intro u v huv
    have hfr2 := hm2.2.2.1.trans h1_m.2.2.1
    have hh2 := hm2.1.trans h1_m.1
    rcases hE2 u v huv with hdist | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨i, rfl, htd, hcb⟩ | ⟨i, rfl, htd, hcb⟩
    · exact Or.inl hdist
    · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨i, rfl, by rw [hh2]; exact htd, by rw [hfr2]; exact hcb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, by rw [hh2]; exact htd, by rw [hfr2]; exact hcb⟩)))

/-- Helper: `initSt3` preserves all fields except `sel`, and selects every non-`isRS`, non-`p 8`, non-`q 7` vertex. -/
lemma initSt3_props {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {z : Nat} (fr : Option (Nat × Nat)) (hb : BucketHyp B b) (hz : z = B.zMask) :
    let s3 := initSt3 b z fr
    let s2 := initSt2 b z fr
    BasicInv s3 ∧
    (s3.h = s2.h ∧ s3.z = s2.z ∧ s3.flatRun = s2.flatRun ∧ s3.srAdj = s2.srAdj ∧
     s3.eL = s2.eL ∧ s3.eR = s2.eR ∧ s3.rigidSub = s2.rigidSub ∧
     s3.hasY1 = s2.hasY1 ∧ s3.hasWstar = s2.hasWstar ∧ s3.hasX1 = s2.hasX1 ∧ s3.hasY1nt = s2.hasY1nt ∧
     s3.verts = s2.verts ∧ s3.edges = s2.edges ∧ s3.ext = s2.ext ∧ s3.v2c = s2.v2c) ∧
    (∀ u, s3.isSel u = true ↔ s2.hasVert u = true ∧ isRS u = false ∧ u ≠ .p 8 ∧ u ≠ .q 7) := by
  have h2 := initSt2_props fr hb hz
  dsimp only [initSt3, initSt3Step]
  set s2 := initSt2 b z fr
  clear_value s2
  have hfold : ∀ (l : List VId) (s : StripState),
      BasicInv s → (∀ v ∈ l, s.hasVert v = true) →
      let r := l.foldl (fun s v => if isRS v || v == VId.p 8 || v == VId.q 7 then s else s.addSel v) s
      BasicInv r ∧
      (r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧ r.srAdj = s.srAdj ∧
       r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
       r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
       r.verts = s.verts ∧ r.edges = s.edges ∧ r.ext = s.ext ∧ r.v2c = s.v2c) ∧
      (∀ u, r.isSel u = true ↔ s.isSel u = true ∨ (u ∈ l ∧ isRS u = false ∧ u ≠ .p 8 ∧ u ≠ .q 7)) := by
    intro l; induction l with
    | nil =>
      intro s hB _
      exact ⟨hB, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp⟩
    | cons a rest ih =>
      intro s hB hsub
      simp only [List.foldl_cons]
      by_cases hskip : (isRS a || a == VId.p 8 || a == VId.q 7) = true
      · rw [ite_eq_left hskip]
        have hih := ih s hB (fun v hv => hsub v (List.mem_cons_of_mem a hv))
        refine ⟨hih.1, hih.2.1, fun u => ?_⟩
        rw [hih.2.2 u]; simp only [List.mem_cons]
        constructor
        · rintro (hs | ⟨hr, h1, h2, h3⟩)
          · exact Or.inl hs
          · exact Or.inr ⟨Or.inr hr, h1, h2, h3⟩
        · rintro (hs | ⟨rfl | hr, h1, h2, h3⟩)
          · exact Or.inl hs
          · exfalso
            simp only [Bool.or_eq_true, vid_beq_iff] at hskip
            rcases hskip with (hrs | hp8) | hq7
            · rw [hrs] at h1; cases h1
            · exact h2 hp8
            · exact h3 hq7
          · exact Or.inr ⟨hr, h1, h2, h3⟩
      · rw [ite_eq_right hskip]
        have ha_ok : isRS a = false ∧ a ≠ .p 8 ∧ a ≠ .q 7 := by
          have h1 : isRS a = false := by cases hc : isRS a; rfl; exact (hskip (by simp [hc])).elim
          have h2 : a ≠ .p 8 := fun heq => hskip (by simp [heq, vid_beq_self])
          have h3 : a ≠ .q 7 := fun heq => hskip (by simp [heq, vid_beq_self])
          exact ⟨h1, h2, h3⟩
        have hB' := basicInv_addSel hB (hsub a (List.mem_cons_self ..))
        have hf' := addSel_fields s a
        have hih := ih (s.addSel a) hB' (fun v hv => by
          simpa [StripState.hasVert, hf'.2.2.2.2.2.2.2.2.2.2.2.1] using hsub v (List.mem_cons_of_mem a hv))
        refine ⟨hih.1, ?_, fun u => ?_⟩
        · exact ⟨hih.2.1.1.trans hf'.1, hih.2.1.2.1.trans hf'.2.1, hih.2.1.2.2.1.trans hf'.2.2.1,
            hih.2.1.2.2.2.1.trans hf'.2.2.2.1, hih.2.1.2.2.2.2.1.trans hf'.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.1.trans hf'.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hih.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hf'.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        · rw [hih.2.2 u, isSel_addSel]; simp only [List.mem_cons]
          constructor
          · rintro ((rfl | hs) | ⟨hr, h1, h2, h3⟩)
            · exact Or.inr ⟨Or.inl rfl, ha_ok⟩
            · exact Or.inl hs
            · exact Or.inr ⟨Or.inr hr, h1, h2, h3⟩
          · rintro (hs | ⟨rfl | hr, h1, h2, h3⟩)
            · exact Or.inl (Or.inr hs)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hr, h1, h2, h3⟩
  have hres := hfold s2.verts s2 h2.1 (fun v hv => (hasVert_iff s2 v).mpr hv)
  refine ⟨hres.1, hres.2.1, fun u => ?_⟩
  rw [hres.2.2 u]
  have hsel0 : s2.isSel u = false := by simp [StripState.isSel, h2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1]
  simp [hsel0, hasVert_iff]

end Erdos1066.Lower5_19.Steps

