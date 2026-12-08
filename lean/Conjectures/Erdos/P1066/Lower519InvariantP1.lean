import Conjectures.Erdos.P1066.Lower519LatticeFlank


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

/-! ## Section 1: Pure `VId` / `List` / `StripState` Atomic Mutator Calculus -/

lemma vid_beq_iff (a b : VId) : (a == b) = true ↔ a = b := by
  constructor
  · intro h; cases a <;> cases b <;> simp [BEq.beq, instBEqVId.beq] at h ⊢ <;> exact h
  · rintro rfl; cases a <;> simp [BEq.beq, instBEqVId.beq]

lemma vid_beq_self (a : VId) : (a == a) = true := (vid_beq_iff a a).mpr rfl

lemma vid_bne_iff (a b : VId) : (a != b) = true ↔ a ≠ b := by
  cases h : (a == b)
  · simp only [bne, h, Bool.not_false, true_iff]
    intro heq; rw [heq, vid_beq_self] at h; cases h
  · simp only [bne, h, Bool.not_true, Bool.false_eq_true, false_iff, not_not]
    exact (vid_beq_iff a b).mp h

lemma coord_beq_iff (a b : Int × Int) : (a == b) = true ↔ a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp [BEq.beq]

lemma coord_bne_iff (a b : Int × Int) : (a != b) = true ↔ a ≠ b := by
  simp [bne]

lemma vid_elem_iff (x : VId) (xs : List VId) : xs.elem x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.elem_cons, List.mem_cons]
    cases hxy : (x == y)
    · simp only [ih]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · rw [vid_beq_self] at hxy; cases hxy
        · exact h
    · simp [(vid_beq_iff x y).mp hxy]

lemma hasVert_iff (st : StripState) (v : VId) : st.hasVert v = true ↔ v ∈ st.verts :=
  vid_elem_iff v st.verts

lemma isSel_iff (st : StripState) (v : VId) : st.isSel v = true ↔ v ∈ st.sel :=
  vid_elem_iff v st.sel

lemma hasEdge_iff (st : StripState) (u v : VId) :
    st.hasEdge u v = true ↔ ∃ e ∈ st.edges, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u) := by
  simp [StripState.hasEdge, vid_beq_iff]

lemma hasEdge_symm (st : StripState) (u v : VId) : st.hasEdge u v = st.hasEdge v u := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasEdge_iff]
  constructor <;> (rintro ⟨e, he, h | h⟩; exact ⟨e, he, Or.inr h⟩; exact ⟨e, he, Or.inl h⟩)

lemma mem_neighbors_iff (st : StripState) (u w : VId) :
    w ∈ st.neighbors u ↔ st.hasEdge u w = true := by
  have hfold : ∀ (es : List (VId × VId)) (acc : List VId),
      w ∈ es.foldl (fun a e =>
        if e.1 == u then if a.elem e.2 then a else e.2 :: a
        else if e.2 == u then if a.elem e.1 then a else e.1 :: a
        else a) acc ↔
      w ∈ acc ∨ ∃ e ∈ es, (e.1 = u ∧ e.2 = w) ∨ (e.1 = w ∧ e.2 = u) := by
    intro es; induction es with
    | nil => intro acc; simp
    | cons e rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons, exists_eq_or_imp]
      by_cases h1 : (e.1 == u) = true
      · have he1 : e.1 = u := (vid_beq_iff _ _).mp h1
        simp only [h1, ↓reduceIte]
        by_cases hm : acc.elem e.2 = true
        · have he2m : e.2 ∈ acc := (vid_elem_iff _ _).mp hm
          simp only [hm, ↓reduceIte]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · rintro (h | (⟨_, rfl⟩ | ⟨rfl, h2⟩) | h)
            · exact Or.inl h
            · exact Or.inl he2m
            · exact Or.inl ((he1.trans h2.symm) ▸ he2m)
            · exact Or.inr h
        · simp only [hm, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
          constructor
          · rintro ((rfl | h) | h)
            · exact Or.inr (Or.inl (Or.inl ⟨he1, rfl⟩))
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · rintro (h | (⟨_, rfl⟩ | ⟨rfl, h2⟩) | h)
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inl (he1.trans h2.symm))
            · exact Or.inr h
      · have hne1 : e.1 ≠ u := fun h => h1 ((vid_beq_iff _ _).mpr h)
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (e.2 == u) = true
        · have he2 : e.2 = u := (vid_beq_iff _ _).mp h2
          simp only [h2, ↓reduceIte]
          by_cases hm : acc.elem e.1 = true
          · have he1m : e.1 ∈ acc := (vid_elem_iff _ _).mp hm
            simp only [hm, ↓reduceIte]
            constructor
            · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
            · rintro (h | (⟨h', _⟩ | ⟨rfl, _⟩) | h)
              · exact Or.inl h
              · exact (hne1 h').elim
              · exact Or.inl he1m
              · exact Or.inr h
          · simp only [hm, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
            constructor
            · rintro ((rfl | h) | h)
              · exact Or.inr (Or.inl (Or.inr ⟨rfl, he2⟩))
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
            · rintro (h | (⟨h', _⟩ | ⟨rfl, _⟩) | h)
              · exact Or.inl (Or.inr h)
              · exact (hne1 h').elim
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr h
        · have hne2 : e.2 ≠ u := fun h => h2 ((vid_beq_iff _ _).mpr h)
          simp only [h2, Bool.false_eq_true, ↓reduceIte]
          constructor
          · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
          · rintro (h | (⟨h', _⟩ | ⟨_, h'⟩) | h)
            · exact Or.inl h
            · exact (hne1 h').elim
            · exact (hne2 h').elim
            · exact Or.inr h
  rw [StripState.neighbors, hfold st.edges [], hasEdge_iff]; simp

lemma neighbors_nodup (st : StripState) (u : VId) : (st.neighbors u).Nodup := by
  have hfold : ∀ (es : List (VId × VId)) (acc : List VId), acc.Nodup →
      (es.foldl (fun a e =>
        if e.1 == u then if a.elem e.2 then a else e.2 :: a
        else if e.2 == u then if a.elem e.1 then a else e.1 :: a
        else a) acc).Nodup := by
    intro es; induction es with
    | nil => intro acc h; exact h
    | cons e rest ih =>
      intro acc hacc; simp only [List.foldl_cons]; apply ih
      split_ifs with h1 h2 h3 h4
      · exact hacc
      · refine List.nodup_cons.mpr ⟨fun hm => by rw [(vid_elem_iff _ _).mpr hm] at h2; simp at h2, hacc⟩
      · exact hacc
      · refine List.nodup_cons.mpr ⟨fun hm => by rw [(vid_elem_iff _ _).mpr hm] at h4; simp at h4, hacc⟩
      · exact hacc
  exact hfold st.edges [] List.nodup_nil

lemma list_find_fst_unique {α β : Type*} [BEq α] (hbeq : ∀ x y : α, (x == y) = true ↔ x = y)
    {l : List (α × β)} (hnd : (l.map Prod.fst).Nodup) {a : α} {b : β} :
    l.find? (fun p => p.1 == a) = some (a, b) ↔ (a, b) ∈ l := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons, List.mem_cons]
    by_cases h : (hd.1 == a) = true
    · have ha : hd.1 = a := (hbeq _ _).mp h
      simp only [h]
      constructor
      · intro hsome; left; have := Option.some.inj hsome; exact this.symm
      · rintro (heq | htl)
        · rw [heq]
        · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(a, b), htl, ha.symm⟩)
    · have hne : hd.1 ≠ a := fun heq => h ((hbeq _ _).mpr heq)
      simp only [h, ih hnd.2]
      constructor
      · exact Or.inr
      · rintro (heq | htl)
        · exfalso; exact hne (congrArg Prod.fst heq.symm)
        · exact htl

lemma list_find_snd_unique {α β : Type*} [BEq β] (hbeq : ∀ x y : β, (x == y) = true ↔ x = y)
    {l : List (α × β)} (hnd : (l.map Prod.snd).Nodup) {a : α} {b : β} :
    l.find? (fun p => p.2 == b) = some (a, b) ↔ (a, b) ∈ l := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons, List.mem_cons]
    by_cases h : (hd.2 == b) = true
    · have hb : hd.2 = b := (hbeq _ _).mp h
      simp only [h]
      constructor
      · intro hsome; left; exact (Option.some.inj hsome).symm
      · rintro (heq | htl)
        · rw [heq]
        · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(a, b), htl, hb.symm⟩)
    · have hne : hd.2 ≠ b := fun heq => h ((hbeq _ _).mpr heq)
      simp only [h, ih hnd.2]
      constructor
      · exact Or.inr
      · rintro (heq | htl)
        · exfalso; exact hne (congrArg Prod.snd heq.symm)
        · exact htl

lemma getCoord_eq_some_iff {st : StripState} (hnd : (st.v2c.map Prod.fst).Nodup)
    (v : VId) (c : Int × Int) :
    st.getCoord v = some c ↔ (v, c) ∈ st.v2c := by
  simp only [StripState.getCoord, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨v', c'⟩, hf, rfl⟩
    have hv' : v' = v := (vid_beq_iff v' v).mp (by simpa using List.find?_some hf)
    subst hv'
    exact (list_find_fst_unique vid_beq_iff hnd).mp hf
  · intro hmem
    exact ⟨(v, c), (list_find_fst_unique vid_beq_iff hnd).mpr hmem, rfl⟩

lemma getAtCoord_eq_some_iff {st : StripState} (hnd : (st.v2c.map Prod.snd).Nodup)
    (c : Int × Int) (v : VId) :
    st.getAtCoord c = some v ↔ (v, c) ∈ st.v2c := by
  simp only [StripState.getAtCoord, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨v', c'⟩, hf, rfl⟩
    have hc' : c' = c := (coord_beq_iff c' c).mp (by simpa using List.find?_some hf)
    subst hc'
    exact (list_find_snd_unique coord_beq_iff hnd).mp hf
  · intro hmem
    exact ⟨(v, c), (list_find_snd_unique coord_beq_iff hnd).mpr hmem, rfl⟩

lemma getCoord_iff_getAtCoord {st : StripState}
    (h1 : (st.v2c.map Prod.fst).Nodup) (h2 : (st.v2c.map Prod.snd).Nodup)
    (v : VId) (c : Int × Int) :
    st.getCoord v = some c ↔ st.getAtCoord c = some v :=
  (getCoord_eq_some_iff h1 v c).trans (getAtCoord_eq_some_iff h2 c v).symm

lemma getExt_of_mem {st : StripState} (hnd : (st.ext.map Prod.fst).Nodup)
    {v : VId} {c : Nat} (hm : (v, c) ∈ st.ext) : st.getExt v = c := by
  simp only [StripState.getExt]
  rw [(list_find_fst_unique vid_beq_iff hnd).mpr hm]

lemma mem_ext_of_hasVert {st : StripState}
    (hnd : (st.ext.map Prod.fst).Nodup)
    (hkeys : ∀ u, (∃ p ∈ st.ext, p.1 = u) ↔ st.hasVert u = true)
    {v : VId} (hv : st.hasVert v = true) :
    (v, st.getExt v) ∈ st.ext := by
  obtain ⟨⟨v', c⟩, hmem, rfl⟩ := (hkeys v).mpr hv
  rw [getExt_of_mem hnd hmem]; exact hmem

-- Atomic mutator lemmas for `setExt`, `minExt`, `addVert`, `addSel`, `addEdge`, `removeEdge`, `regCoord`, `mergeVert`

lemma map_fst_setExt (st : StripState) (v : VId) (cap : Nat) :
    ((st.setExt v cap).ext.map Prod.fst) = st.ext.map Prod.fst := by
  simp only [StripState.setExt, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  dsimp only [Function.comp]
  split_ifs with h
  · exact ((vid_beq_iff _ _).mp h).symm
  · rfl

lemma map_fst_minExt (st : StripState) (v : VId) (cap : Nat) :
    ((st.minExt v cap).ext.map Prod.fst) = st.ext.map Prod.fst := by
  simp only [StripState.minExt, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  dsimp only [Function.comp]
  split_ifs with h
  · exact ((vid_beq_iff _ _).mp h).symm
  · rfl

lemma getExt_setExt {st : StripState} (hnd : (st.ext.map Prod.fst).Nodup)
    (hkeys : ∀ u, (∃ p ∈ st.ext, p.1 = u) ↔ st.hasVert u = true)
    (v : VId) (cap : Nat) (u : VId) (hu : st.hasVert u = true) :
    (st.setExt v cap).getExt u = if u = v then cap else st.getExt u := by
  have hnd' : ((st.setExt v cap).ext.map Prod.fst).Nodup := by rw [map_fst_setExt]; exact hnd
  have hm := mem_ext_of_hasVert hnd hkeys hu
  have hm' : (u, if u = v then cap else st.getExt u) ∈ (st.setExt v cap).ext := by
    simp only [StripState.setExt, List.mem_map]
    refine ⟨(u, st.getExt u), hm, ?_⟩
    by_cases huv : u = v
    · subst huv; simp [vid_beq_self]
    · have hbf : (u == v) = false := by cases h : (u == v); rfl; exact (huv ((vid_beq_iff _ _).mp h)).elim
      simp [hbf, huv]
  exact getExt_of_mem hnd' hm'

lemma getExt_minExt {st : StripState} (hnd : (st.ext.map Prod.fst).Nodup)
    (hkeys : ∀ u, (∃ p ∈ st.ext, p.1 = u) ↔ st.hasVert u = true)
    (v : VId) (cap : Nat) (u : VId) (hu : st.hasVert u = true) :
    (st.minExt v cap).getExt u = if u = v then min (st.getExt u) cap else st.getExt u := by
  have hnd' : ((st.minExt v cap).ext.map Prod.fst).Nodup := by rw [map_fst_minExt]; exact hnd
  have hm := mem_ext_of_hasVert hnd hkeys hu
  have hm' : (u, if u = v then min (st.getExt u) cap else st.getExt u) ∈ (st.minExt v cap).ext := by
    simp only [StripState.minExt, List.mem_map]
    refine ⟨(u, st.getExt u), hm, ?_⟩
    by_cases huv : u = v
    · subst huv; simp [vid_beq_self]
    · have hbf : (u == v) = false := by cases h : (u == v); rfl; exact (huv ((vid_beq_iff _ _).mp h)).elim
      simp [hbf, huv]
  exact getExt_of_mem hnd' hm'

lemma hasVert_addVert (st : StripState) (v : VId) (cap : Nat) (u : VId) :
    (st.addVert v cap).hasVert u = true ↔ u = v ∨ st.hasVert u = true := by
  simp only [StripState.addVert]
  split_ifs with hv
  · simp only [StripState.minExt, StripState.hasVert]
    constructor
    · exact Or.inr
    · rintro (rfl | h); exact hv; exact h
  · simp only [hasVert_iff, List.mem_cons]

lemma getExt_addVert {st : StripState} (hnd : (st.ext.map Prod.fst).Nodup)
    (hkeys : ∀ u, (∃ p ∈ st.ext, p.1 = u) ↔ st.hasVert u = true)
    (v : VId) (cap : Nat) (u : VId) (hu : (st.addVert v cap).hasVert u = true) :
    (st.addVert v cap).getExt u =
      if u = v then (if st.hasVert v = true then min (st.getExt v) cap else cap) else st.getExt u := by
  simp only [StripState.addVert] at hu ⊢
  by_cases hv : st.hasVert v = true
  · rw [ite_eq_left hv] at hu ⊢
    rw [getExt_minExt hnd hkeys v cap u hu]
    by_cases huv : u = v
    · subst huv; simp [hv]
    · simp [huv]
  · rw [ite_eq_right hv] at hu ⊢
    have hnot : v ∉ st.ext.map Prod.fst := by
      intro hm; obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hm
      exact hv ((hkeys v).mp ⟨p, hp, hpf⟩)
    have hnd' : (((v, cap) :: st.ext).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
    by_cases huv : u = v
    · subst huv; simp only [hv, ↓reduceIte]
      exact getExt_of_mem (st := { st with verts := u :: st.verts, ext := (u, cap) :: st.ext }) hnd' (List.mem_cons_self ..)
    · simp only [huv, ↓reduceIte]
      have hu' : st.hasVert u = true := by
        rw [hasVert_iff] at hu ⊢; exact (List.mem_cons.mp hu).resolve_left huv
      exact getExt_of_mem (st := { st with verts := v :: st.verts, ext := (v, cap) :: st.ext }) hnd'
        (List.mem_cons_of_mem _ (mem_ext_of_hasVert hnd hkeys hu'))

lemma isSel_addSel (st : StripState) (v u : VId) :
    (st.addSel v).isSel u = true ↔ u = v ∨ st.isSel u = true := by
  simp only [StripState.addSel]
  split_ifs with hv
  · constructor; exact Or.inr; rintro (rfl | h); exact hv; exact h
  · simp only [isSel_iff, List.mem_cons]

lemma hasEdge_addEdge (st : StripState) (u v x y : VId) :
    (st.addEdge u v).hasEdge x y = true ↔
      (u ≠ v ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) ∨ st.hasEdge x y = true := by
  simp only [StripState.addEdge]
  split_ifs with h
  · simp only [Bool.or_eq_true, vid_beq_iff] at h
    constructor
    · exact Or.inr
    · rintro (⟨huv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | he)
      · rcases h with rfl | he'; exact (huv rfl).elim; exact he'
      · rcases h with rfl | he'; exact (huv rfl).elim; rw [hasEdge_symm]; exact he'
      · exact he
  · simp only [Bool.or_eq_true, vid_beq_iff, not_or] at h
    simp only [hasEdge_iff, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (he | he)
      · exact Or.inl ⟨h.1, by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; left; exact ⟨rfl, rfl⟩; right; exact ⟨rfl, rfl⟩⟩
      · exact Or.inr he
    · rintro (⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | he)
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr he

lemma hasEdge_removeEdge (st : StripState) (u v x y : VId) :
    (st.removeEdge u v).hasEdge x y = true ↔
      st.hasEdge x y = true ∧ ¬((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
  simp only [StripState.removeEdge, hasEdge_iff, List.mem_filter, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.and_eq_false_iff]
  constructor
  · rintro ⟨e, ⟨he, hne1, hne2⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨⟨e, he, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases hne1 with h | h <;> simp [h1, h2, vid_beq_self] at h
      · rcases hne2 with h | h <;> simp [h1, h2, vid_beq_self] at h
    · refine ⟨⟨e, he, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases hne2 with h | h <;> simp [h1, h2, vid_beq_self] at h
      · rcases hne1 with h | h <;> simp [h1, h2, vid_beq_self] at h
  · rintro ⟨⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hnot⟩
    · refine ⟨e, ⟨he, ?_, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases h1 : (e.1 == u) = true
        · right; cases h2 : (e.2 == v); rfl
          exact (hnot (Or.inl ⟨(vid_beq_iff _ _).mp h1, (vid_beq_iff _ _).mp h2⟩)).elim
        · left; cases h : (e.1 == u); rfl; exact (h1 h).elim
      · by_cases h1 : (e.1 == v) = true
        · right; cases h2 : (e.2 == u); rfl
          exact (hnot (Or.inr ⟨(vid_beq_iff _ _).mp h1, (vid_beq_iff _ _).mp h2⟩)).elim
        · left; cases h : (e.1 == v); rfl; exact (h1 h).elim
    · refine ⟨e, ⟨he, ?_, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
      · by_cases h1 : (e.1 == u) = true
        · right; cases h2 : (e.2 == v); rfl
          exact (hnot (Or.inr ⟨(vid_beq_iff _ _).mp h2, (vid_beq_iff _ _).mp h1⟩)).elim
        · left; cases h : (e.1 == u); rfl; exact (h1 h).elim
      · by_cases h1 : (e.1 == v) = true
        · right; cases h2 : (e.2 == u); rfl
          exact (hnot (Or.inl ⟨(vid_beq_iff _ _).mp h2, (vid_beq_iff _ _).mp h1⟩)).elim
        · left; cases h : (e.1 == v); rfl; exact (h1 h).elim

lemma v2c_regCoord_nodup {st : StripState}
    (h1 : (st.v2c.map Prod.fst).Nodup) (h2 : (st.v2c.map Prod.snd).Nodup)
    (v : VId) (c : Int × Int) :
    ((st.regCoord v c).v2c.map Prod.fst).Nodup ∧ ((st.regCoord v c).v2c.map Prod.snd).Nodup := by
  simp only [StripState.regCoord, List.map_cons, List.nodup_cons]
  have hf_sub : ∀ l : List (VId × (Int × Int)),
      (l.filter (fun p => p.1 != v && p.2 != c)).Sublist l := fun _ => List.filter_sublist
  constructor
  · refine ⟨?_, (h1.sublist (List.Sublist.map Prod.fst (hf_sub _)))⟩
    intro hm; obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hm
    have hfl := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, vid_bne_iff, coord_bne_iff] at hfl
    exact hfl.1 hpf
  · refine ⟨?_, (h2.sublist (List.Sublist.map Prod.snd (hf_sub _)))⟩
    intro hm; obtain ⟨p, hp, hps⟩ := List.mem_map.mp hm
    have hfl := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, vid_bne_iff, coord_bne_iff] at hfl
    exact hfl.2 hps

lemma mem_v2c_regCoord (st : StripState) (v : VId) (c : Int × Int) (w : VId) (cw : Int × Int) :
    (w, cw) ∈ (st.regCoord v c).v2c ↔ (w = v ∧ cw = c) ∨ ((w, cw) ∈ st.v2c ∧ w ≠ v ∧ cw ≠ c) := by
  simp [StripState.regCoord, vid_bne_iff]

lemma mergeVert_fields (st : StripState) (oldV newV : VId)
    (hne : oldV ≠ newV) (hold : st.hasVert oldV = true) :
    let s' := st.mergeVert oldV newV
    s'.h = st.h ∧ s'.z = st.z ∧ s'.flatRun = st.flatRun ∧
    s'.srAdj = st.srAdj ∧ s'.eL = st.eL ∧ s'.eR = st.eR ∧ s'.rigidSub = st.rigidSub ∧
    s'.hasY1 = st.hasY1 ∧ s'.hasWstar = st.hasWstar ∧ s'.hasX1 = st.hasX1 ∧ s'.hasY1nt = st.hasY1nt ∧
    s'.verts = st.verts.filter (· != oldV) ∧
    s'.sel = st.sel.filter (· != oldV) ∧
    s'.ext = st.ext.filter (fun p => p.1 != oldV) ∧
    s'.v2c = st.v2c := by
  have hcond : (oldV == newV || !st.hasVert oldV) = false := by
    simp [hold, show (oldV == newV) = false by cases h : (oldV == newV); rfl; exact (hne ((vid_beq_iff _ _).mp h)).elim]
  have hfold : ∀ (ws : List VId) (s : StripState),
      let r := ws.foldl (fun a w => if w == newV then a else a.addEdge w newV) s
      r.h = s.h ∧ r.z = s.z ∧ r.flatRun = s.flatRun ∧
      r.srAdj = s.srAdj ∧ r.eL = s.eL ∧ r.eR = s.eR ∧ r.rigidSub = s.rigidSub ∧
      r.hasY1 = s.hasY1 ∧ r.hasWstar = s.hasWstar ∧ r.hasX1 = s.hasX1 ∧ r.hasY1nt = s.hasY1nt ∧
      r.verts = s.verts ∧ r.sel = s.sel ∧ r.ext = s.ext ∧ r.v2c = s.v2c := by
    intro ws; induction ws with
    | nil => intro s; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons w rest ih =>
      intro s; simp only [List.foldl_cons]
      have h1 := ih (if w == newV then s else s.addEdge w newV)
      have hs : (if w == newV then s else s.addEdge w newV).h = s.h ∧
          (if w == newV then s else s.addEdge w newV).z = s.z ∧
          (if w == newV then s else s.addEdge w newV).flatRun = s.flatRun ∧
          (if w == newV then s else s.addEdge w newV).srAdj = s.srAdj ∧
          (if w == newV then s else s.addEdge w newV).eL = s.eL ∧
          (if w == newV then s else s.addEdge w newV).eR = s.eR ∧
          (if w == newV then s else s.addEdge w newV).rigidSub = s.rigidSub ∧
          (if w == newV then s else s.addEdge w newV).hasY1 = s.hasY1 ∧
          (if w == newV then s else s.addEdge w newV).hasWstar = s.hasWstar ∧
          (if w == newV then s else s.addEdge w newV).hasX1 = s.hasX1 ∧
          (if w == newV then s else s.addEdge w newV).hasY1nt = s.hasY1nt ∧
          (if w == newV then s else s.addEdge w newV).verts = s.verts ∧
          (if w == newV then s else s.addEdge w newV).sel = s.sel ∧
          (if w == newV then s else s.addEdge w newV).ext = s.ext ∧
          (if w == newV then s else s.addEdge w newV).v2c = s.v2c := by
        split_ifs
        · simp
        · simp [StripState.addEdge]; split_ifs <;> simp
      exact ⟨h1.1.trans hs.1, h1.2.1.trans hs.2.1, h1.2.2.1.trans hs.2.2.1,
        h1.2.2.2.1.trans hs.2.2.2.1, h1.2.2.2.2.1.trans hs.2.2.2.2.1, h1.2.2.2.2.2.1.trans hs.2.2.2.2.2.1,
        h1.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.2.1,
        h1.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.2.2.2.1,
        h1.2.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.2.2.2.2.2.1,
        h1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.2.2.2.2.2.2.1,
        h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  dsimp only [StripState.mergeVert]
  rw [ite_eq_right (by rw [hcond]; simp)]
  exact hfold _ _

lemma hasEdge_mergeVert (st : StripState) (oldV newV x y : VId)
    (hne : oldV ≠ newV) (hold : st.hasVert oldV = true)
    (hirr : ∀ e ∈ st.edges, e.1 ≠ e.2) :
    (st.mergeVert oldV newV).hasEdge x y = true ↔
      x ≠ oldV ∧ y ≠ oldV ∧
        (st.hasEdge x y = true ∨
         (x ≠ newV ∧ y = newV ∧ st.hasEdge oldV x = true) ∨
         (x = newV ∧ y ≠ newV ∧ st.hasEdge oldV y = true)) := by
  have hcond : (oldV == newV || !st.hasVert oldV) = false := by
    simp [hold, show (oldV == newV) = false by cases h : (oldV == newV); rfl; exact (hne ((vid_beq_iff _ _).mp h)).elim]
  have hfold : ∀ (ws : List VId) (s : StripState),
      (ws.foldl (fun a w => if w == newV then a else a.addEdge w newV) s).hasEdge x y = true ↔
      s.hasEdge x y = true ∨
        (x ∈ ws ∧ x ≠ newV ∧ y = newV) ∨
        (y ∈ ws ∧ y ≠ newV ∧ x = newV) := by
    intro ws; induction ws with
    | nil => intro s; simp
    | cons w rest ih =>
      intro s; simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hw : (w == newV) = true
      · have hweq : w = newV := (vid_beq_iff _ _).mp hw
        simp only [hw, ↓reduceIte]
        constructor
        · rintro (h | ⟨hx, hxn, hy⟩ | ⟨hy, hyn, hx⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨Or.inr hx, hxn, hy⟩)
          · exact Or.inr (Or.inr ⟨Or.inr hy, hyn, hx⟩)
        · rintro (h | ⟨rfl | hx, hxn, hy⟩ | ⟨rfl | hy, hyn, hx⟩)
          · exact Or.inl h
          · exact (hxn hweq).elim
          · exact Or.inr (Or.inl ⟨hx, hxn, hy⟩)
          · exact (hyn hweq).elim
          · exact Or.inr (Or.inr ⟨hy, hyn, hx⟩)
      · have hwne : w ≠ newV := fun h => hw ((vid_beq_iff w newV).mpr h)
        simp only [hw, Bool.false_eq_true, ↓reduceIte, hasEdge_addEdge]
        constructor
        · rintro ((⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h) | ⟨hx, hxn, hy⟩ | ⟨hy, hyn, hx⟩)
          · exact Or.inr (Or.inl ⟨Or.inl rfl, hwne, rfl⟩)
          · exact Or.inr (Or.inr ⟨Or.inl rfl, hwne, rfl⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨Or.inr hx, hxn, hy⟩)
          · exact Or.inr (Or.inr ⟨Or.inr hy, hyn, hx⟩)
        · rintro (h | ⟨rfl | hx, hxn, rfl⟩ | ⟨rfl | hy, hyn, rfl⟩)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl ⟨hwne, Or.inl ⟨rfl, rfl⟩⟩)
          · exact Or.inr (Or.inl ⟨hx, hxn, rfl⟩)
          · exact Or.inl (Or.inl ⟨hwne, Or.inr ⟨rfl, rfl⟩⟩)
          · exact Or.inr (Or.inr ⟨hy, hyn, rfl⟩)
  dsimp only [StripState.mergeVert]
  rw [ite_eq_right (by rw [hcond]; simp), hfold]
  have hst1 : ({ st with
      verts := st.verts.filter (· != oldV),
      sel := st.sel.filter (· != oldV),
      ext := st.ext.filter (fun p => p.1 != oldV),
      edges := st.edges.filter (fun e => e.1 != oldV && e.2 != oldV) } : StripState).hasEdge x y = true ↔
      x ≠ oldV ∧ y ≠ oldV ∧ st.hasEdge x y = true := by
    simp only [hasEdge_iff, List.mem_filter, Bool.and_eq_true, vid_bne_iff]
    constructor
    · rintro ⟨e, ⟨he, h1, h2⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨h1, h2, e, he, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨h2, h1, e, he, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨hx, hy, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨e, ⟨he, hx, hy⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨e, ⟨he, hy, hx⟩, Or.inr ⟨rfl, rfl⟩⟩
  rw [hst1, mem_neighbors_iff, mem_neighbors_iff]
  have hold_no_self : st.hasEdge oldV oldV = false := by
    cases h : st.hasEdge oldV oldV
    · rfl
    · exfalso; obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hasEdge_iff st oldV oldV).mp h
      · exact hirr e he (h1.trans h2.symm)
      · exact hirr e he (h1.trans h2.symm)
  constructor
  · rintro (⟨hx, hy, hxy⟩ | ⟨hx, hxn, rfl⟩ | ⟨hy, hyn, rfl⟩)
    · exact ⟨hx, hy, Or.inl hxy⟩
    · have hxo : x ≠ oldV := fun h => by rw [h, hold_no_self] at hx; cases hx
      exact ⟨hxo, hne.symm, Or.inr (Or.inl ⟨hxn, rfl, hx⟩)⟩
    · have hyo : y ≠ oldV := fun h => by rw [h, hold_no_self] at hy; cases hy
      exact ⟨hne.symm, hyo, Or.inr (Or.inr ⟨rfl, hyn, hy⟩)⟩
  · rintro ⟨hx, hy, hxy | ⟨hxn, rfl, hox⟩ | ⟨rfl, hyn, hoy⟩⟩
    · exact Or.inl ⟨hx, hy, hxy⟩
    · exact Or.inr (Or.inl ⟨hox, hxn, rfl⟩)
    · exact Or.inr (Or.inr ⟨hoy, hyn, rfl⟩)

/-! ## Section 2: `BucketHyp`, `ActiveD2`, `canonicalEmb`, `SpeculativeEdge`, & `GeoInv` -/

/-- Round-0 static hypotheses linking `(M, B)` to the chosen canonical bucket `b : BucketId`. -/
structure BucketHyp {M : MinimalCounterexample} (B : StripBreakData M) (b : BucketId) : Prop where
  hh : B.hOpt = (bucketSpec b).1
  hsr : ∀ h0 sr, (bucketSpec b).1 = some h0 → (bucketSpec b).2.1 = some sr →
    (sr = true ↔ dist (B.sPt h0) (B.rPt (h0 + 1)) = 1)
  heL : ∀ h0 el, (bucketSpec b).1 = some h0 → (bucketSpec b).2.2.1 = some el →
    (el = true ↔ dist (B.sPt h0) (B.tPt (h0 - 1)) = 1)
  heR : ∀ h0 er, (bucketSpec b).1 = some h0 → (bucketSpec b).2.2.2.1 = some er →
    (er = true ↔ dist (B.rPt (h0 + 1)) (B.tPt (h0 + 1)) = 1)
  hD2_cfg : (bucketSpec b).2.2.2.2 ≠ .none → RigidH2Flat5Cfg B
  hD2_Y1  : (bucketSpec b).2.2.2.2 = .Y1  → wStarPt B ∉ M.X
  hD2_Y2a : (bucketSpec b).2.2.2.2 = .Y2a → wStarPt B ∈ M.X ∧ x1PinPt B ∉ M.X
  hD2_Y2b : (bucketSpec b).2.2.2.2 = .Y2b → wStarPt B ∈ M.X ∧ x1PinPt B ∈ M.X
  hD2_Znt : (bucketSpec b).2.2.2.2 = .Znt → B.tau1 6 = 0 ∧ latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∉ M.X
  hD2_Zta : (bucketSpec b).2.2.2.2 = .Zta → B.tau1 6 = 0 ∧ latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ M.X ∧ x1PinPt B ∉ M.X
  hD2_Ztb : (bucketSpec b).2.2.2.2 = .Ztb → B.tau1 6 = 0 ∧ latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ M.X ∧ x1PinPt B ∈ M.X

/-- Concrete Plane coordinates for the moving D2 witness slots (`d2 1 = x_1`, `d2 2 = y_1`, `d2 3 = y`). -/
structure ActiveD2Pts where
  x1Pt : Plane
  y1Pt : Plane
  yPt  : Plane

/-- Deterministic canonical embedding `VId → Option Plane` completely fixed by `(B, fr, d2)`. -/
noncomputable def canonicalEmb {M : MinimalCounterexample} (B : StripBreakData M)
    (fr : Option (Nat × Nat)) (d2 : ActiveD2Pts) : VId → Option Plane
  | .p k     => if -1 ≤ k ∧ k ≤ 8 then some (B.pPt k) else none
  | .q j     => if j ≤ 7 then some (B.qPt j) else none
  | .t i     => if isTDef B.hOpt i then some (B.tPt i) else none
  | .r i     => if 1 ≤ i ∧ i ≤ 5 then some (B.rPt i) else none
  | .s i     => if 1 ≤ i ∧ i ≤ 5 then some (B.sPt i) else none
  | .lat r s => match fr with
                | some (L, _) => some (latPt (B.pPt (L : Int)) (B.eVec L) (r, s))
                | none => none
  | .d2 0    => some (wStarPt B)
  | .d2 1    => some d2.x1Pt
  | .d2 2    => some d2.y1Pt
  | .d2 3    => some d2.yPt
  | .d2 _    => none

/-- Embedded `Finset Plane` of a list of vertices under an arbitrary `emb : VId → Option Plane`. -/
noncomputable def embedVOf (emb : VId → Option Plane) (L : List VId) : Finset Plane :=
  (L.filterMap emb).toFinset

lemma mem_embedVOf (emb : VId → Option Plane) (L : List VId) (p : Plane) :
    p ∈ embedVOf emb L ↔ ∃ u ∈ L, emb u = some p := by
  simp [embedVOf]

/-- Exact allowed `s = 2` lattice coordinates (the 4 flank sites plus `(6 - L, 2)`). -/
def allowedS2Bool (st : StripState) (r : Int) : Bool :=
  match st.flatRun with
  | none => false
  | some (L, R) =>
    let Li : Int := Int.ofNat L
    let Ri : Int := Int.ofNat R
    (r == -1 && decide (1 ≤ L) && decide (L ≤ 5) && (L == 1 || st.h == some (L - 1))) ||
    (r == 0 && L == 0) ||
    (r == Ri - Li && decide (1 ≤ R) && decide (R ≤ 5) && !isTDef st.h R) ||
    (r == 5 - Li && decide (L ≤ 5) && decide (5 ≤ R)) ||
    (r == 6 - Li && decide (L ≤ 5) && decide (6 ≤ R))

/-- Valid vertex identifier predicate for `st.verts`. -/
def ValidVId (st : StripState) : VId → Prop
  | .p k     => -1 ≤ k ∧ k ≤ 8
  | .q j     => j ≤ 7
  | .t i     => isTDef st.h i = true
  | .r i     => 1 ≤ i ∧ i ≤ 5 ∧ (i = 1 ∨ st.h = some (i - 1))
  | .s i     => 1 ≤ i ∧ i ≤ 5 ∧ (i = 5 ∨ st.h = some i)
  | .d2 0    => st.hasWstar = true
  | .d2 1    => st.hasX1 = true
  | .d2 2    => st.hasY1nt = true
  | .d2 3    => st.hasY1 = true
  | .d2 _    => False
  | .lat r s => st.flatRun.isSome = true ∧
                ((s = 2 ∧ allowedS2Bool st r = true) ∨ 3 ≤ s) ∧
                (st.rigidSub ≠ .none → (r, s) ∈ allD2LatCoords)

/-- Exact classification of non-`lat` entries in `st.v2c`. -/
def BaseCoordOk (st : StripState) (w : VId) (c : Int × Int) : Prop :=
  ∃ L R : Nat, st.flatRun = some (L, R) ∧ L < R ∧ R ≤ 7 ∧
    match w with
    | .p k => L ≤ k.toNat ∧ k.toNat ≤ R + 1 ∧ k = (k.toNat : Int) ∧ c = (k - (L : Int), 0)
    | .q j => L ≤ j ∧ j ≤ R ∧ c = ((j : Int) - (L : Int), 1)
    | .t i => isTDef st.h i = true ∧ L ≤ i ∧ i < R ∧ c = ((i : Int) - (L : Int), 2)
    | .s h0 => st.h = some h0 ∧ (h0 = 2 ∨ h0 = 3) ∧ R = h0 ∧ st.eL = some true ∧
               c = ((h0 : Int) - (L : Int), 2)
    | .r h1 => st.h = some (h1 - 1) ∧ (h1 = 3 ∨ h1 = 4) ∧ L = h1 ∧ st.eR = some true ∧
               c = (-1, 2)
    | _ => False

/-- Purely structural (combinatorial) invariants of `StripState`. -/
structure StructInv (st : StripState) : Prop where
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
  lat_in_v2c : ∀ r s, st.hasVert (.lat r s) = true → st.getCoord (.lat r s) = some (r, s)
  lat_has_occ : ∀ r s, st.hasVert (.lat r s) = true →
    ∃ d ∈ eisDirs, (st.getAtCoord (r + d.1, s + d.2)).isSome = true
  valid_vid : ∀ u, st.hasVert u = true → ValidVId st u
  sel_valid : ∀ u, st.isSel u = true →
    u ≠ .p 8 ∧ u ≠ .q 7 ∧
    (∀ i, u = .r i → st.h = some (i - 1) ∧ (i - 1 = 2 ∨ i - 1 = 3)) ∧
    (∀ i, u = .s i → st.h = some i ∧ (i = 2 ∨ i = 3))
  v2c_base : ∀ w c, (w, c) ∈ st.v2c → isLat w = false → BaseCoordOk st w c
  v2c_lat_self : ∀ r s c, (.lat r s, c) ∈ st.v2c → c = (r, s)
  -- Active D2 flags match the bucket's `rigidSub`
  d2_flags_ok :
    (st.hasY1 = true → st.rigidSub = .Y1) ∧
    (st.hasWstar = true → st.rigidSub ∈ [.Y2a, .Y2b, .Znt, .Zta, .Ztb]) ∧
    (st.hasX1 = true → st.hasWstar = true ∧ st.rigidSub ∈ [.Y2a, .Y2b, .Zta, .Ztb]) ∧
    (st.hasY1nt = true → st.hasWstar = true ∧ st.rigidSub = .Znt ∧ (st.getAtCoord (0, 3)).isSome = true) ∧
    (st.rigidSub ≠ .none → ∃ R, 5 ≤ R ∧ R ≤ 7 ∧ st.flatRun = some (3, R))
  -- Core base vertices remain present across all merges & forcing steps
  base_present :
    (∀ k : Int, -1 ≤ k → k ≤ 8 → st.hasVert (.p k) = true) ∧
    (∀ j : Nat, j ≤ 7 → st.hasVert (.q j) = true) ∧
    (∀ i : Nat, isTDef st.h i = true → st.hasVert (.t i) = true) ∧
    (∀ h0, st.h = some h0 → (h0 = 2 ∨ h0 = 3) →
      (∀ L R, st.flatRun = some (L, R) → R = h0 → st.hasVert (.r (h0 + 1)) = true) ∧
      (∀ L R, st.flatRun = some (L, R) → L = h0 + 1 → st.hasVert (.s h0) = true)) ∧
    (st.rigidSub ≠ .none → st.getCoord (.r 3) = some (-1, 2) ∧ st.hasVert (.s 2) = true)
  -- All base flat-patch vertices remain registered in `st.v2c`
  flat_v2c_present : ∀ L R, st.flatRun = some (L, R) →
    (∀ k, L ≤ k → k ≤ R + 1 → st.getCoord (.p (k : Int)) = some ((k : Int) - (L : Int), 0)) ∧
    (∀ j, L ≤ j → j ≤ R → st.getCoord (.q j) = some ((j : Int) - (L : Int), 1)) ∧
    (∀ i, isTDef st.h i = true → L ≤ i → i < R → st.getCoord (.t i) = some ((i : Int) - (L : Int), 2))
  -- Any uncoordinated `isRS` neighbor of `.t i` is a canonical flank `.r i`, `.s (i + 1)`, or `(d2 1, t 1)`
  rs_t_edge_ok : ∀ u i, st.hasEdge u (.t i) = true → isRS u = true → st.getCoord u = none →
    u = .r i ∨ u = .s (i + 1) ∨ (u = .d2 1 ∧ i = 1)

/-- Five-clause `SpeculativeEdge` classification for edges in `st.edges` whose Euclidean distance
need not be `1`. -/
def SpeculativeEdge {M : MinimalCounterexample} (B : StripBreakData M)
    (st : StripState) (d2 : ActiveD2Pts) (u v : VId) : Prop :=
  let emb := canonicalEmb B st.flatRun d2
  let one (a b : VId) : Prop :=
    (a = .p (-1) ∧ b = .q 0) ∨
    (∃ i, b = .t i ∧ isTDef st.h i = true ∧ (emb a = some (B.rPt i) ∨ emb a = some (B.sPt (i + 1)))) ∨
    (∃ L R cw k, st.flatRun = some (L, R) ∧ isLat a = true ∧ st.getCoord a = some cw ∧ b = .q k ∧
      ((1 ≤ L ∧ k = L - 1 ∧ eisNorm2 cw (-1, 1) = 1) ∨
       (R + 1 ≤ 7 ∧ k = R + 1 ∧ eisNorm2 cw ((R : Int) - (L : Int) + 1, 1) = 1))) ∨
    (a = .d2 1 ∧ b = .t 1) ∨
    (a = .d2 3 ∧ b = .lat (-1) 3)
  one u v ∨ one v u

/-- Geometric witness properties for active D2 flags. -/
structure ActiveD2Ok {M : MinimalCounterexample} (B : StripBreakData M)
    (d2 : ActiveD2Pts) (st : StripState) : Prop where
  hwstar : st.hasWstar = true → wStarPt B ∈ M.X
  hy1_ok : st.hasY1 = true →
    latPt (B.pPt 3) (B.eVec 3) (-1, 3) ∈ M.X ∧
    d2.yPt ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2, latPt (B.pPt 3) (B.eVec 3) (-1, 3)} ∧
    dist d2.yPt (B.sPt 2) ≠ 1 ∧
    (∃ αy, 2 * Real.pi / 3 ≤ αy ∧ αy ≤ 2 * Real.pi / 3 + B.tau1 3 / 2 ∧
      memIv (yLo, yHi) αy ∧ toFrame (B.pPt 3) (B.eVec 3) d2.yPt = rR3 + polarVec αy)
  hx1_ok : st.hasX1 = true →
    wStarPt B ∈ M.X ∧
    d2.x1Pt ∈ unitNbs M.X (B.sPt 2) \ {B.qPt 2, B.tPt 1, B.rPt 3, wStarPt B} ∧
    (if st.rigidSub == .Y2b || st.rigidSub == .Ztb then d2.x1Pt = x1PinPt B
     else dist d2.x1Pt (wStarPt B) ≠ 1) ∧
    (∃ αx, 2 * Real.pi / 3 + B.tau1 3 / 2 ≤ αx ∧ αx ≤ 2 * Real.pi / 3 + B.tau1 3 ∧
      memIv (x1Lo, x1Hi) αx ∧ toFrame (B.pPt 3) (B.eVec 3) d2.x1Pt = rS2 + polarVec αx)
  hy1nt_ok : st.hasY1nt = true →
    wStarPt B ∈ M.X ∧
    latPt (B.pPt 3) (B.eVec 3) (0, 3) ∈ M.X ∧
    d2.y1Pt ∈ unitNbs M.X (B.rPt 3) \ {B.qPt 3, B.tPt 3, B.sPt 2, wStarPt B} ∧
    dist d2.y1Pt (B.tPt 3) ≠ 1 ∧
    d2.y1Pt ≠ wStarPt B ∧
    (∃ αy1, Real.pi / 3 < αy1 ∧ αy1 ≤ Real.pi / 3 + B.tau1 3 / 2 ∧
      toFrame (B.pPt 3) (B.eVec 3) d2.y1Pt = rR3 + polarVec αy1)

/-- Essential modeled-edge coverage invariant (persists across `initState`, `commitLatticeStep`,
`refreshAll`, and `applyD2Step` so every `refreshAll` cap tightening has its required neighbors). -/
structure EssentialEdges {M : MinimalCounterexample} (B : StripBreakData M)
    (d2 : ActiveD2Pts) (st : StripState) : Prop where
  -- `q_i` (`1 ≤ i ≤ 5`) covers `{p_i, p_{i+1}, q_{i-1} [if z_i], q_{i+1} [if z_{i+1}], s_i, r_i}`
  q_nbs : ∀ i, 1 ≤ i → i ≤ 5 →
    st.hasEdge (.q i) (.p (i : Int)) = true ∧
    st.hasEdge (.q i) (.p ((i + 1 : Nat) : Int)) = true ∧
    (z0 st.z i = true → st.hasEdge (.q i) (.q (i - 1)) = true) ∧
    (z0 st.z (i + 1) = true → st.hasEdge (.q i) (.q (i + 1)) = true) ∧
    (∃ ws, st.hasEdge (.q i) ws = true ∧ canonicalEmb B st.flatRun d2 ws = some (B.sPt i)) ∧
    (∃ wr, st.hasEdge (.q i) wr = true ∧ canonicalEmb B st.flatRun d2 wr = some (B.rPt i))
  -- `q_6` covers `{p_6, p_7, q_5 [if z_6], q_7 [if z_7]}`
  q6_nbs :
    st.hasEdge (.q 6) (.p 6) = true ∧ st.hasEdge (.q 6) (.p 7) = true ∧
    (z0 st.z 6 = true → st.hasEdge (.q 6) (.q 5) = true) ∧
    (z0 st.z 7 = true → st.hasEdge (.q 6) (.q 7) = true)
  -- Non-break `t_i` (`isTDef st.h i`) covers `q_i, q_{i+1}` and (when adjacent!) `r_i, s_{i+1}`
  t_nbs : ∀ i, isTDef st.h i = true →
    st.hasEdge (.t i) (.q i) = true ∧ st.hasEdge (.t i) (.q (i + 1)) = true ∧
    (dist (B.tPt i) (B.rPt i) = 1 → ∃ wr, st.hasEdge (.t i) wr = true ∧ canonicalEmb B st.flatRun d2 wr = some (B.rPt i)) ∧
    (dist (B.tPt i) (B.sPt (i + 1)) = 1 → ∃ ws, st.hasEdge (.t i) ws = true ∧ canonicalEmb B st.flatRun d2 ws = some (B.sPt (i + 1)))
  -- Break vertices `s_{h0}` / `r_{h0+1}` (`h0 ∈ {2, 3}`) cover their required neighbors
  brk_nbs : ∀ h0, st.h = some h0 → (h0 = 2 ∨ h0 = 3) →
    (∃ ws, st.hasVert ws = true ∧ canonicalEmb B st.flatRun d2 ws = some (B.sPt h0) ∧
      st.hasEdge ws (.q h0) = true ∧
      (dist (B.sPt h0) (B.tPt (h0 - 1)) = 1 → st.hasEdge ws (.t (h0 - 1)) = true) ∧
      (dist (B.sPt h0) (B.rPt (h0 + 1)) = 1 → ∃ wr, st.hasEdge ws wr = true ∧ canonicalEmb B st.flatRun d2 wr = some (B.rPt (h0 + 1)))) ∧
    (∃ wr, st.hasVert wr = true ∧ canonicalEmb B st.flatRun d2 wr = some (B.rPt (h0 + 1)) ∧
      st.hasEdge wr (.q (h0 + 1)) = true ∧
      (dist (B.rPt (h0 + 1)) (B.tPt (h0 + 1)) = 1 → st.hasEdge wr (.t (h0 + 1)) = true) ∧
      (dist (B.sPt h0) (B.rPt (h0 + 1)) = 1 → ∃ ws, st.hasEdge wr ws = true ∧ canonicalEmb B st.flatRun d2 ws = some (B.sPt h0)))
  -- D2 edges present whenever their flags are active
  d2_edges :
    (st.hasY1 = true → st.hasEdge (.d2 3) (.r 3) = true ∧ st.hasEdge (.d2 3) (.lat (-1) 3) = true) ∧
    (st.hasWstar = true → st.hasEdge (.d2 0) (.s 2) = true ∧ st.hasEdge (.d2 0) (.r 3) = true) ∧
    (st.hasX1 = true → st.hasEdge (.d2 1) (.s 2) = true ∧
      (if st.rigidSub == .Y2b || st.rigidSub == .Ztb then st.hasEdge (.d2 1) (.d2 0) = true
       else st.hasEdge (.d2 1) (.t 1) = true ∧ st.hasEdge (.d2 1) (.d2 0) = false)) ∧
    (st.hasY1nt = true → st.hasEdge (.d2 2) (.r 3) = true)

/-- Core Pre-Merge Geometric Invariant (holds before and during `refreshAll`, and right after `commitLatticeStep`). -/
structure GeoInv {M : MinimalCounterexample} (B : StripBreakData M) (b : BucketId)
    (d2 : ActiveD2Pts) (st : StripState) : Prop where
  hb : BucketHyp B b
  hstruct : StructInv st
  hspec : st.h = (bucketSpec b).1 ∧ st.z = B.zMask ∧
    st.srAdj = (bucketSpec b).2.1 ∧ st.eL = (bucketSpec b).2.2.1 ∧
    st.eR = (bucketSpec b).2.2.2.1 ∧ st.rigidSub = (bucketSpec b).2.2.2.2
  hfr : ∀ L R, st.flatRun = some (L, R) → IsFlatRun B L R
  hd2 : ActiveD2Ok B d2 st
  verts_mem : ∀ u, st.hasVert u = true → ∃ x ∈ M.X, canonicalEmb B st.flatRun d2 u = some x
  edge_spec : ∀ u v, st.hasEdge u v = true →
    (∃ x y, canonicalEmb B st.flatRun d2 u = some x ∧ canonicalEmb B st.flatRun d2 v = some y ∧ dist x y = 1) ∨
    SpeculativeEdge B st d2 u v
  ext_bound : ∀ u x, st.isSel u = true → canonicalEmb B st.flatRun d2 u = some x →
    (unitNbs M.X x \ embedVOf (canonicalEmb B st.flatRun d2) (st.neighbors u)).card ≤ st.getExt u
  hess : EssentialEdges B d2 st

/-- No unmerged symbolic flank aliases coexist with their forced `lat` vertex (established by `refreshAll` Pass 2a–2d). -/
def NoFlankAlias (st : StripState) : Prop :=
  ∀ L R : Nat, st.flatRun = some (L, R) →
    (1 ≤ L → L ≤ 5 → (L = 1 ∨ st.h = some (L - 1)) → st.hasVert (.lat (-1) 2) = true →
      st.hasVert (rName st.h L) = false) ∧
    (L = 0 → st.hasVert (.lat 0 2) = true → st.hasVert (.r 1) = false) ∧
    (1 ≤ R → R ≤ 5 → isTDef st.h R = false → st.hasVert (.lat ((R : Int) - (L : Int)) 2) = true →
      st.hasVert (sName st.h R) = false) ∧
    (L ≤ 5 → 5 ≤ R → st.hasVert (.lat (5 - (L : Int)) 2) = true → st.hasVert (.s 5) = false)

/-- Full Post-Merge Geometric Invariant (projects directly to `DetailedSoundModel M.X st`). -/
structure PostMergeInv {M : MinimalCounterexample} (B : StripBreakData M) (b : BucketId)
    (d2 : ActiveD2Pts) (st : StripState) : Prop where
  hgeo : GeoInv B b d2 st
  hno_alias : NoFlankAlias st
  hlattice_nb : ∀ u c₁ w c₂, st.getCoord u = some c₁ → st.getCoord w = some c₂ →
    eisNorm2 c₁ c₂ = 1 → st.hasEdge u w = true

/-- Existential wrapper (`∃ d2, PostMergeInv B b d2 st`) passed to `all_912_leaves_contradiction`. -/
def ExistsPostMergeInv {M : MinimalCounterexample} (B : StripBreakData M) (b : BucketId)
    (st : StripState) : Prop :=
  ∃ d2 : ActiveD2Pts, PostMergeInv B b d2 st

/-! ## Section 3: Derived `coord_emb`, `verts_inj`, `isSep_sound`, & `toDetailedSoundModel` -/

lemma geoInv_h_eq {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st) :
    st.h = B.hOpt := G.hspec.1.trans G.hb.hh.symm

lemma geoInv_v2c_lat_ge3 {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    {w : VId} {c : Int × Int} (hw : (w, c) ∈ st.v2c) (hc : 3 ≤ c.2) :
    w = .lat c.1 c.2 := by
  by_cases hl : isLat w = true
  · cases w with
    | lat r s =>
      have heq := G.hstruct.v2c_lat_self r s c hw
      rw [heq]
    | _ => simp [isLat] at hl
  · have hbf : isLat w = false := by cases h : isLat w; rfl; exact (hl h).elim
    obtain ⟨L, R, _, _, _, hok⟩ := G.hstruct.v2c_base w c hw hbf
    cases w with
    | p k => rcases hok with ⟨_, _, _, hc'⟩; rw [hc'] at hc; omega
    | q j => rcases hok with ⟨_, _, hc'⟩; rw [hc'] at hc; omega
    | t i => rcases hok with ⟨_, _, _, hc'⟩; rw [hc'] at hc; omega
    | s h0 => rcases hok with ⟨_, _, _, _, hc'⟩; rw [hc'] at hc; omega
    | r h1 => rcases hok with ⟨_, _, _, _, hc'⟩; rw [hc'] at hc; omega
    | _ => simp at hok

lemma geoInv_coord_emb {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    {w : VId} {c : Int × Int} (hw : st.getCoord w = some c) :
    ∃ L R : Nat, st.flatRun = some (L, R) ∧ IsFlatRun B L R ∧
      st.hasVert w = true ∧
      canonicalEmb B st.flatRun d2 w = some (latPt (B.pPt (L : Int)) (B.eVec L) c) := by
  have hmem := (getCoord_eq_some_iff G.hstruct.v2c_nodup_fst w c).mp hw
  have hhv := G.hstruct.v2c_sub w c hmem
  by_cases hl : isLat w = true
  · cases w with
    | lat r s =>
      have hc_eq := G.hstruct.v2c_lat_self r s c hmem
      subst hc_eq
      have hv := G.hstruct.valid_vid (.lat r s) hhv
      cases hfr_eq : st.flatRun with
      | none => simp [ValidVId, hfr_eq] at hv
      | some p =>
        rcases p with ⟨L, R⟩
        exact ⟨L, R, rfl, G.hfr L R hfr_eq, hhv, by simp [canonicalEmb]⟩
    | _ => simp [isLat] at hl
  · have hbf : isLat w = false := by cases h : isLat w; rfl; exact (hl h).elim
    obtain ⟨L, R, hfr_eq, hLR, hR7, hok⟩ := G.hstruct.v2c_base w c hmem hbf
    have hfr := G.hfr L R hfr_eq
    refine ⟨L, R, hfr_eq, hfr, hhv, ?_⟩
    cases w with
    | p k =>
      rcases hok with ⟨hLk, hkR, hk_eq, rfl⟩
      simp only [canonicalEmb]
      rw [ite_eq_left (by omega : -1 ≤ k ∧ k ≤ 8), hk_eq, isFlatRun_pPt_eq_latPt B hfr hLk hkR]
    | q j =>
      rcases hok with ⟨hLj, hjR, rfl⟩
      simp only [canonicalEmb]
      rw [ite_eq_left (by omega : j ≤ 7), isFlatRun_qPt_eq_latPt B hfr hLj hjR]
    | t i =>
      rcases hok with ⟨htd, hLi, hiR, rfl⟩
      simp only [canonicalEmb]
      rw [← geoInv_h_eq G, htd]; simp only [↓reduceIte]
      rw [isFlatRun_tPt_eq_latPt B hfr hLi hiR]
    | s h0 =>
      rcases hok with ⟨hh, hh23, hRh0, heL_eq, rfl⟩
      have heL_d : dist (B.sPt h0) (B.tPt (h0 - 1)) = 1 :=
        (G.hb.heL h0 true (G.hspec.1.symm.trans hh) (G.hspec.2.2.2.1.symm.trans heL_eq)).mp rfl
      simp only [canonicalEmb]
      rw [ite_eq_left (by omega : 1 ≤ h0 ∧ h0 ≤ 5)]
      congr 1; exact cPin_sh_eq_latPt B (by omega) (by omega) (hRh0 ▸ hfr) heL_d
    | r h1 =>
      rcases hok with ⟨hh, hh34, hLh1, heR_eq, rfl⟩
      have heR_d : dist (B.rPt ((h1 - 1) + 1)) (B.tPt ((h1 - 1) + 1)) = 1 :=
        (G.hb.heR (h1 - 1) true (G.hspec.1.symm.trans hh) (G.hspec.2.2.2.2.1.symm.trans heR_eq)).mp rfl
      have h1eq : h1 - 1 + 1 = h1 := by omega
      simp only [canonicalEmb]
      rw [ite_eq_left (by omega : 1 ≤ h1 ∧ h1 ≤ 5)]
      congr 1
      have hc := cPin_rhp1_eq_latPt B (h0 := h1 - 1) (R := R) (by omega) (by omega)
        (by rw [h1eq]; exact hLh1 ▸ hfr) heR_d
      rw [h1eq] at hc; simpa [hLh1] using hc
    | _ => simp at hok

/-- Helper: distinctness of all valid base vertices (`p, q, t, r, s`) under `canonicalEmb`. -/
lemma base_vid_inj {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    {u v : VId} (hvu : ValidVId st u) (hvv : ValidVId st v)
    (hu_b : ¬isLat u ∧ !isD2 u) (hv_b : ¬isLat v ∧ !isD2 v)
    {x : Plane} (hux : canonicalEmb B st.flatRun d2 u = some x)
    (hvx : canonicalEmb B st.flatRun d2 v = some x) : u = v := by
  have hh_eq := geoInv_h_eq G
  have hdist_ne0 : ∀ a b : Plane, dist a b = 1 ∨ 1 < dist a b → a ≠ b := by
    intro a b h heq; subst heq; rw [dist_self] at h; rcases h with h | h <;> linarith
  -- Pairwise distinctness of `p_a` and `p_b`
  have hp_inj : ∀ a b : Int, -1 ≤ a → a ≤ 8 → -1 ≤ b → b ≤ 8 → B.pPt a = B.pPt b → a = b := by
    intro a b ha1 ha8 hb1 hb8 heq
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb1 hb8 ha1 ha8 heq.symm (Ne.symm hne) (by omega)
    by_cases ha_m1 : a = -1
    · subst ha_m1
      by_cases hb0 : b = 0
      · subst hb0; exact hdist_ne0 _ _ (Or.inl (pPt_neg1_p0_dist B.A)) heq
      · have hbn : ((b.toNat : Nat) : Int) = b := by omega
        have hsep := sep_pm1_p B.A (by omega : 1 ≤ b.toNat) (by omega : b.toNat ≤ 8)
        rw [hbn] at hsep; exact hdist_ne0 _ _ (Or.inr hsep) heq
    · have han : ((a.toNat : Nat) : Int) = a := by omega
      have hbn : ((b.toNat : Nat) : Int) = b := by omega
      by_cases hab1 : b.toNat = a.toNat + 1
      · have hd := pPt_edge_dist B.A (by omega : a.toNat ≤ 7)
        rw [← hab1, han, hbn] at hd; exact hdist_ne0 _ _ (Or.inl hd) heq
      · have hsep := sep_p_p B.A (a := a.toNat) (b := b.toNat) (by omega) (by omega)
        rw [han, hbn] at hsep; exact hdist_ne0 _ _ (Or.inr hsep) heq
  -- Pairwise distinctness of `q_a` and `q_b`
  have hq_inj : ∀ a b : Nat, a ≤ 7 → b ≤ 7 → B.qPt a = B.qPt b → a = b := by
    intro a b ha hb heq
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha heq.symm (Ne.symm hne) (by omega)
    by_cases hab1 : b = a + 1
    · subst hab1
      -- `q_a` vs `q_{a+1}` have different `Re` in frame `(p_{a+1}, e_{a+1})` (`≤ -1/2` vs `1/2`)
      have h0 := congrArg (fun p : Plane => toFrame (B.pPt ((a + 1 : Nat) : Int)) (B.eVec (a + 1)) p 0) heq
      have hqi := toFrame_qPt_sub_pPt_succ B.A (k := a + 1) (j := a) (by omega) (by omega)
      rw [toFrame_self] at hqi
      have hsub : ∀ p : Plane, p - !₂[(0 : ℝ), 0] = p := fun p => by ext c; fin_cases c <;> simp
      rw [hsub] at hqi
      have hq1 := toFrame_qPt_eq B.A (k := a + 1) (j := a + 1) (by omega) (by omega)
      rw [toFrame_self, sub_self, zero_add] at hq1
      rw [hqi, hq1] at h0
      simp only [PiLp.add_apply, zero_add, polarVec, Fin.isValue, Matrix.cons_val_zero, Real.cos_pi_div_three] at h0
      have hd : phiCum B.A (a + 1) - phiCum B.A a = B.tau1 (a + 1) := by
        change phiCum B.A (a + 1) - phiCum B.A a = tau1 B.A (a + 1); rw [phiCum_succ B.A a]; ring
      rw [hd] at h0
      have hcos_le : Real.cos (B.tau1 (a + 1) + 2 * Real.pi / 3) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le
          (by linarith [tau1_nonneg B.A (a + 1), Real.pi_pos])
          (by linarith [tau1_lt B.A (by omega : 1 ≤ a + 1) (by omega : a + 1 ≤ 7), Real.pi_pos])
      linarith
    · exact hdist_ne0 _ _ (Or.inr (sep_q_q B.A (by omega : a + 2 ≤ b) hb)) heq
  -- `p_a ≠ q_b`
  have hp_ne_q : ∀ (a : Int) (b : Nat), -1 ≤ a → a ≤ 8 → b ≤ 7 → B.pPt a ≠ B.qPt b := by
    intro a b ha1 ha8 hb heq
    by_cases ham : a = -1
    · subst ham
      by_cases hb0 : b = 0
      · subst hb0
        have h1 : B.pPt (-1) ≠ B.pPt 0 := hdist_ne0 _ _ (Or.inl (pPt_neg1_p0_dist B.A))
        -- `p_{-1}` has `Im` vs `q_0`? Actually `dist p_{-1} q_0 ≥ 1` by `M.hX`! Wait: we want `p_{-1} ≠ q_0`!
        -- In `unitNbs_p0`, `p_{-1} ∈ unitNbs p_0` and `q_0 ∈ unitNbs p_0`; actually `p_{-1}` is a boundary vertex while `q_0 = qInt p_0 p_1`:
        -- `p_{-1} ≠ q_0` because `q_0` is at unit distance from `p_1` while `1 < dist p_{-1} p_1` (`sep_pm1_p`)!
        have hsep := sep_pm1_p B.A (by omega : 1 ≤ 1) (by omega : 1 ≤ 8)
        have hqd := (qPt_dists B.A (by omega : 0 ≤ 7)).2
        change dist (B.pPt 1) (B.qPt 0) = 1 at hqd
        change 1 < dist (B.pPt (-1)) (B.pPt 1) at hsep
        rw [heq, dist_comm] at hsep; linarith
      · exact hdist_ne0 _ _ (Or.inr (sep_pm1_q B.A (by omega : 1 ≤ b) hb)) heq
    · have han : ((a.toNat : Nat) : Int) = a := by omega
      by_cases hab : a.toNat = b
      · have hd := (qPt_dists B.A hb).1; rw [← hab, han] at hd; exact hdist_ne0 _ _ (Or.inl hd) (hab ▸ heq)
      · by_cases hab1 : a.toNat = b + 1
        · have hd := (qPt_dists B.A hb).2; rw [← hab1, han] at hd; exact hdist_ne0 _ _ (Or.inl hd) heq
        · have hsep := sep_p_q B.A (a := a.toNat) (b := b) (by omega) hb hab hab1
          rw [han] at hsep; exact hdist_ne0 _ _ (Or.inr hsep) heq
  -- `p_a ≠ t_i` and `q_j ≠ t_i`
  have hp_ne_t : ∀ (a : Int) (i : Nat), -1 ≤ a → a ≤ 8 → 1 ≤ i → i ≤ 4 → B.pPt a ≠ B.tPt i := by
    intro a i ha1 ha8 hi1 hi4 heq
    by_cases ham : a = -1
    · subst ham; exact hdist_ne0 _ _ (Or.inr (sep_pm1_t B.A hi1 (by omega))) heq
    · have han : ((a.toNat : Nat) : Int) = a := by omega
      have hsep := sep_p_t B.A (a := a.toNat) (b := i) (by omega) (by omega)
      rw [han] at hsep; exact hdist_ne0 _ _ (Or.inr hsep) heq
  have hq_ne_t : ∀ (j i : Nat), j ≤ 7 → 1 ≤ i → i ≤ 4 → B.qPt j ≠ B.tPt i := by
    intro j i hj hi1 hi4 heq
    by_cases hji : j = i
    · subst hji; exact hdist_ne0 _ _ (Or.inl (tPt_dists B.A (by omega : j ≤ 6)).1) heq
    · by_cases hji1 : j = i + 1
      · subst hji1; exact hdist_ne0 _ _ (Or.inl (tPt_dists B.A (by omega : i ≤ 6)).2) heq
      · exact hdist_ne0 _ _ (Or.inr (sep_q_t B.A hj (by omega) hji hji1)) heq
  -- Helper: any `w ∈ outNbs B.A i` is distinct from all `p_k` and `q_j`
  have hout_ne_pq : ∀ (i : Nat) (h1 : 1 ≤ i) (h5 : i ≤ 5) (w : Plane), w ∈ outNbs B.A i →
      (∀ k : Int, -1 ≤ k → k ≤ 8 → w ≠ B.pPt k) ∧ (∀ j : Nat, j ≤ 7 → w ≠ B.qPt j) := by
    intro i h1 h5 w hw
    have hout := B.outNbs_eq ⟨i - 1, by omega⟩; rw [show i - 1 + 1 = i by omega] at hout
    rw [hout] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [← B.sPt_eq h1 h5, ← B.rPt_eq h1 h5] at hw
    rcases hw with rfl | rfl
    · exact sPt_ne_all_pq B h1 h5
    · exact rPt_ne_all_pq B h1 h5
  -- Now finish all pairs among `p, q, t, r, s` cleanly!
  -- Every `t i` (`isTDef B.hOpt i`) equals BOTH `B.sPt i` and `B.rPt (i + 1)` (`nonbreak_eq_tPt`).
  have ht_nb : ∀ i, isTDef st.h i = true → 1 ≤ i ∧ i ≤ 4 ∧ B.hOpt ≠ some i ∧
      B.tPt i = B.sPt i ∧ B.tPt i = B.rPt (i + 1) := by
    intro i htd
    simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at htd
    have hnb : B.hOpt ≠ some i := hh_eq ▸ htd.2
    have h := B.nonbreak_eq_tPt htd.1.1 htd.1.2 hnb
    exact ⟨htd.1.1, htd.1.2, hnb, h.1.symm, h.2.symm⟩
  -- For any valid `t i / r i / s i`, characterize its unique `outNbs` membership:
  have hts_inj : ∀ (i j : Nat), isTDef st.h i = true → isTDef st.h j = true →
      B.tPt i = B.tPt j → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
    obtain ⟨hi1, hi4, _, hsi, hri⟩ := ht_nb i hi
    obtain ⟨hj1, hj4, _, hsj, hrj⟩ := ht_nb j hj
    have hmi : B.tPt i ∈ outNbs B.A i := hsi ▸ B.sPt_mem_outNbs hi1 (by omega)
    have hmj : B.tPt j ∈ outNbs B.A (j + 1) := hrj ▸ B.rPt_mem_outNbs (by omega) (by omega)
    exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B hi1 (by omega : i + 2 ≤ j + 1) (by omega)) hmi (heq ▸ hmj)
  cases u <;> cases v <;> simp [isLat, isD2] at hu_b hv_b <;>
    simp only [ValidVId] at hvu hvv <;>
    simp only [canonicalEmb] at hux hvx
  -- `p` vs `p, q, t, r, s`
  · rw [ite_eq_left hvu] at hux; rw [ite_eq_left hvv] at hvx
    exact congrArg VId.p (hp_inj _ _ hvu.1 hvu.2 hvv.1 hvv.2 ((Option.some.inj hux).trans (Option.some.inj hvx).symm))
  · rw [ite_eq_left hvu] at hux; rw [ite_eq_left hvv] at hvx
    exact (hp_ne_q _ _ hvu.1 hvu.2 hvv ((Option.some.inj hux).trans (Option.some.inj hvx).symm)).elim
  · rw [ite_eq_left hvu] at hux; rw [← hh_eq, hvv] at hvx; simp only [↓reduceIte] at hvx
    obtain ⟨h1, h4, _, _, _⟩ := ht_nb _ hvv
    exact (hp_ne_t _ _ hvu.1 hvu.2 h1 h4 ((Option.some.inj hux).trans (Option.some.inj hvx).symm)).elim
  · rw [ite_eq_left hvu] at hux; rw [ite_eq_left ⟨hvv.1, hvv.2.1⟩] at hvx
    exact ((rPt_ne_all_pq B hvv.1 hvv.2.1).1 _ hvu.1 hvu.2 ((Option.some.inj hvx).trans (Option.some.inj hux).symm)).elim
  · rw [ite_eq_left hvu] at hux; rw [ite_eq_left ⟨hvv.1, hvv.2.1⟩] at hvx
    exact ((sPt_ne_all_pq B hvv.1 hvv.2.1).1 _ hvu.1 hvu.2 ((Option.some.inj hvx).trans (Option.some.inj hux).symm)).elim
  -- `q` vs `p, q, t, r, s`
  · rw [ite_eq_left hvu] at hux; rw [ite_eq_left hvv] at hvx
    exact (hp_ne_q _ _ hvv.1 hvv.2 hvu ((Option.some.inj hvx).trans (Option.some.inj hux).symm)).elim
  · rw [ite_eq_left hvu] at hux; rw [ite_eq_left hvv] at hvx
    exact congrArg VId.q (hq_inj _ _ hvu hvv ((Option.some.inj hux).trans (Option.some.inj hvx).symm))
  · rw [ite_eq_left hvu] at hux; rw [← hh_eq, hvv] at hvx; simp only [↓reduceIte] at hvx
    obtain ⟨h1, h4, _, _, _⟩ := ht_nb _ hvv
    exact (hq_ne_t _ _ hvu h1 h4 ((Option.some.inj hux).trans (Option.some.inj hvx).symm)).elim
  · rw [ite_eq_left hvu] at hux; rw [ite_eq_left ⟨hvv.1, hvv.2.1⟩] at hvx
    exact ((rPt_ne_all_pq B hvv.1 hvv.2.1).2 _ hvu ((Option.some.inj hvx).trans (Option.some.inj hux).symm)).elim
  · rw [ite_eq_left hvu] at hux; rw [ite_eq_left ⟨hvv.1, hvv.2.1⟩] at hvx
    exact ((sPt_ne_all_pq B hvv.1 hvv.2.1).2 _ hvu ((Option.some.inj hvx).trans (Option.some.inj hux).symm)).elim
  -- `t` vs `p, q, t, r, s`
  · rw [← hh_eq, hvu] at hux; simp only [↓reduceIte] at hux; rw [ite_eq_left hvv] at hvx
    obtain ⟨h1, h4, _, _, _⟩ := ht_nb _ hvu
    exact (hp_ne_t _ _ hvv.1 hvv.2 h1 h4 ((Option.some.inj hvx).trans (Option.some.inj hux).symm)).elim
  · rw [← hh_eq, hvu] at hux; simp only [↓reduceIte] at hux; rw [ite_eq_left hvv] at hvx
    obtain ⟨h1, h4, _, _, _⟩ := ht_nb _ hvu
    exact (hq_ne_t _ _ hvv h1 h4 ((Option.some.inj hvx).trans (Option.some.inj hux).symm)).elim
  · rw [← hh_eq, hvu] at hux; rw [← hh_eq, hvv] at hvx; simp only [↓reduceIte] at hux hvx
    exact congrArg VId.t (hts_inj _ _ hvu hvv ((Option.some.inj hux).trans (Option.some.inj hvx).symm))
  · -- `t i` vs `r j` (`j = 1 ∨ st.h = some (j - 1)`)
    rw [← hh_eq, hvu] at hux; simp only [↓reduceIte] at hux; rw [ite_eq_left ⟨hvv.1, hvv.2.1⟩] at hvx
    have heq := (Option.some.inj hux).trans (Option.some.inj hvx).symm
    obtain ⟨hi1, hi4, hnb, hsi, hri⟩ := ht_nb _ hvu
    rename_i i j
    rcases hvv.2.2 with rfl | hbrk
    · by_cases hi : i = 1
      · subst hi; rw [hsi] at heq; exact (B.sPt_ne_rPt (by omega) (by omega) heq).elim
      · exact (Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B (by omega : 1 ≤ 1) (by omega : 1 + 2 ≤ i + 1) (by omega))
          (B.rPt_mem_outNbs (by omega) (by omega)) (heq ▸ (hri ▸ B.rPt_mem_outNbs (by omega) (by omega)))).elim
    · have hbh : B.hOpt = some (j - 1) := hh_eq.symm.trans hbrk
      have hi_ne_jm1 : i ≠ j - 1 := fun h => hnb (h ▸ hbh)
      by_cases hlt : i + 1 < j
      · exact (Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B hi1 (by omega : i + 2 ≤ j) hvv.2.1)
          (hsi ▸ B.sPt_mem_outNbs hi1 (by omega)) (heq ▸ B.rPt_mem_outNbs hvv.1 hvv.2.1)).elim
      · by_cases heq1 : i = j
        · subst heq1; rw [hsi] at heq; exact (B.sPt_ne_rPt hi1 (by omega) heq).elim
        · have hgt : j + 2 ≤ i + 1 := by omega
          exact (Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B hvv.1 hgt (by omega))
            (B.rPt_mem_outNbs hvv.1 hvv.2.1) (heq ▸ (hri ▸ B.rPt_mem_outNbs (by omega) (by omega)))).elim
  · -- `t i` vs `s j` (`j = 5 ∨ st.h = some j`)
    rw [← hh_eq, hvu] at hux; simp only [↓reduceIte] at hux; rw [ite_eq_left ⟨hvv.1, hvv.2.1⟩] at hvx
    have heq := (Option.some.inj hux).trans (Option.some.inj hvx).symm
    obtain ⟨hi1, hi4, hnb, hsi, hri⟩ := ht_nb _ hvu
    rename_i i j
    rcases hvv.2.2 with rfl | hbrk
    · by_cases hi : i = 4
      · subst hi; rw [hri] at heq; exact ((B.sPt_ne_rPt (by omega) (by omega)).symm heq).elim
      · exact (Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B hi1 (by omega : i + 2 ≤ 5) (by omega))
          (hsi ▸ B.sPt_mem_outNbs hi1 (by omega)) (heq ▸ B.sPt_mem_outNbs (by omega) (by omega))).elim
    · have hbh : B.hOpt = some j := hh_eq.symm.trans hbrk
      have hi_ne_j : i ≠ j := fun h => hnb (h ▸ hbh)
      by_cases hlt : i + 1 < j
      · exact (Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B hi1 (by omega : i + 2 ≤ j) hvv.2.1)
          (hsi ▸ B.sPt_mem_outNbs hi1 (by omega)) (heq ▸ B.sPt_mem_outNbs hvv.1 hvv.2.1)).elim
      · by_cases heq1 : i + 1 = j
        · subst heq1; rw [hri] at heq; exact ((B.sPt_ne_rPt (by omega) (by omega)).symm heq).elim
        · have hgt : j + 2 ≤ i + 1 := by omega
          exact (Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B hvv.1 hgt (by omega))
            (B.sPt_mem_outNbs hvv.1 hvv.2.1) (heq ▸ (hri ▸ B.rPt_mem_outNbs (by omega) (by omega)))).elim
  -- `r` vs `p, q, t, r, s`
  · rw [ite_eq_left ⟨hvu.1, hvu.2.1⟩] at hux; rw [ite_eq_left hvv] at hvx
    exact ((rPt_ne_all_pq B hvu.1 hvu.2.1).1 _ hvv.1 hvv.2 ((Option.some.inj hux).trans (Option.some.inj hvx).symm)).elim
  · rw [ite_eq_left ⟨hvu.1, hvu.2.1⟩] at hux; rw [ite_eq_left hvv] at hvx
    exact ((rPt_ne_all_pq B hvu.1 hvu.2.1).2 _ hvv ((Option.some.inj hux).trans (Option.some.inj hvx).symm)).elim
  · rw [ite_eq_left ⟨hvu.1, hvu.2.1⟩] at hux; rw [← hh_eq, hvv] at hvx; simp only [↓reduceIte] at hvx
    have heq := (Option.some.inj hvx).trans (Option.some.inj hux).symm
    obtain ⟨hj1, hj4, hnb, hsj, hrj⟩ := ht_nb _ hvv
    rename_i i j
    rcases hvu.2.2 with rfl | hbrk
    · by_cases hj : j = 1
      · subst hj; rw [hsj] at heq; exact (B.sPt_ne_rPt (by omega) (by omega) heq).elim
      · exact (Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B (by omega : 1 ≤ 1) (by omega : 1 + 2 ≤ j + 1) (by omega))
          (B.rPt_mem_outNbs (by omega) (by omega)) (heq ▸ (hrj ▸ B.rPt_mem_outNbs (by omega) (by omega)))).elim
    · have hbh : B.hOpt = some (i - 1) := hh_eq.symm.trans hbrk
      have hj_ne : j ≠ i - 1 := fun h => hnb (h ▸ hbh)
      by_cases hlt : j + 1 < i
      · exact (Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B hj1 (by omega : j + 2 ≤ i) hvu.2.1)
          (hsj ▸ B.sPt_mem_outNbs hj1 (by omega)) (heq ▸ B.rPt_mem_outNbs hvu.1 hvu.2.1)).elim
      · by_cases heq1 : j = i
        · subst heq1; rw [hsj] at heq; exact (B.sPt_ne_rPt hj1 (by omega) heq).elim
        · exact (Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B hvu.1 (by omega : i + 2 ≤ j + 1) (by omega))
            (B.rPt_mem_outNbs hvu.1 hvu.2.1) (heq ▸ (hrj ▸ B.rPt_mem_outNbs (by omega) (by omega)))).elim
  · -- `r i` vs `r j`
    rw [ite_eq_left ⟨hvu.1, hvu.2.1⟩] at hux; rw [ite_eq_left ⟨hvv.1, hvv.2.1⟩] at hvx
    have heq := (Option.some.inj hux).trans (Option.some.inj hvx).symm
    rename_i i j
    by_cases hij : i = j
    · exact congrArg VId.r hij
    · exfalso
      have hr_lt : ∀ a b : Nat, 1 ≤ a → a ≤ 5 → 1 ≤ b → b ≤ 5 → a < b → B.rPt a = B.rPt b → False := by
        intro a b ha1 ha5 hb1 hb5 hlt hab
        by_cases h1 : b = a + 1
        · subst h1
          have h := outNbs_inter_succ_eq_tPt B ha1 (by omega) (B.rPt_mem_outNbs ha1 ha5)
            (hab ▸ B.rPt_mem_outNbs hb1 hb5)
          have := (B.nonbreak_eq_tPt ha1 (by omega) h.2).1
          exact B.sPt_ne_rPt ha1 ha5 (this.trans h.1.symm)
        · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B ha1 (by omega : a + 2 ≤ b) hb5)
            (B.rPt_mem_outNbs ha1 ha5) (hab ▸ B.rPt_mem_outNbs hb1 hb5)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hr_lt i j hvu.1 hvu.2.1 hvv.1 hvv.2.1 hlt heq
      · exact hr_lt j i hvv.1 hvv.2.1 hvu.1 hvu.2.1 hgt heq.symm
  · -- `r i` vs `s j`
    rw [ite_eq_left ⟨hvu.1, hvu.2.1⟩] at hux; rw [ite_eq_left ⟨hvv.1, hvv.2.1⟩] at hvx
    have heq := (Option.some.inj hux).trans (Option.some.inj hvx).symm
    rename_i i j
    exfalso
    by_cases hij : i = j
    · subst hij; exact B.sPt_ne_rPt hvu.1 hvu.2.1 heq.symm
    · by_cases hlt : i + 2 ≤ j
      · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B hvu.1 hlt hvv.2.1)
          (B.rPt_mem_outNbs hvu.1 hvu.2.1) (heq ▸ B.sPt_mem_outNbs hvv.1 hvv.2.1)
      · by_cases hgt : j + 2 ≤ i
        · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B hvv.1 hgt hvu.2.1)
            (B.sPt_mem_outNbs hvv.1 hvv.2.1) (heq ▸ B.rPt_mem_outNbs hvu.1 hvu.2.1)
        · by_cases h1 : j = i + 1
          · subst h1
            have h := outNbs_inter_succ_eq_tPt B hvu.1 (by omega) (B.rPt_mem_outNbs hvu.1 hvu.2.1)
              (heq ▸ B.sPt_mem_outNbs hvv.1 hvv.2.1)
            have := (B.nonbreak_eq_tPt hvu.1 (by omega) h.2).1
            exact B.sPt_ne_rPt hvu.1 hvu.2.1 (this.trans h.1.symm)
          · have h2 : i = j + 1 := by omega
            subst h2
            have h := outNbs_inter_succ_eq_tPt B hvv.1 (by omega) (B.sPt_mem_outNbs hvv.1 hvv.2.1)
              (heq.symm ▸ B.rPt_mem_outNbs hvu.1 hvu.2.1)
            rcases hvv.2.2 with hj5 | hbrk
            · omega
            · exact h.2 (hh_eq.symm.trans hbrk)
  -- `s` vs `p, q, t, r, s`
  · rw [ite_eq_left ⟨hvu.1, hvu.2.1⟩] at hux; rw [ite_eq_left hvv] at hvx
    exact ((sPt_ne_all_pq B hvu.1 hvu.2.1).1 _ hvv.1 hvv.2 ((Option.some.inj hux).trans (Option.some.inj hvx).symm)).elim
  · rw [ite_eq_left ⟨hvu.1, hvu.2.1⟩] at hux; rw [ite_eq_left hvv] at hvx
    exact ((sPt_ne_all_pq B hvu.1 hvu.2.1).2 _ hvv ((Option.some.inj hux).trans (Option.some.inj hvx).symm)).elim
  · rw [ite_eq_left ⟨hvu.1, hvu.2.1⟩] at hux; rw [← hh_eq, hvv] at hvx; simp only [↓reduceIte] at hvx
    have heq := (Option.some.inj hvx).trans (Option.some.inj hux).symm
    obtain ⟨hj1, hj4, hnb, hsj, hrj⟩ := ht_nb _ hvv
    rename_i i j
    rcases hvu.2.2 with rfl | hbrk
    · by_cases hj : j = 4
      · subst hj; rw [hrj] at heq; exact ((B.sPt_ne_rPt (by omega) (by omega)).symm heq).elim
      · exact (Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B hj1 (by omega : j + 2 ≤ 5) (by omega))
          (hsj ▸ B.sPt_mem_outNbs hj1 (by omega)) (heq ▸ B.sPt_mem_outNbs (by omega) (by omega))).elim
    · have hbh : B.hOpt = some i := hh_eq.symm.trans hbrk
      have hj_ne : j ≠ i := fun h => hnb (h ▸ hbh)
      by_cases hlt : j + 1 < i
      · exact (Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B hj1 (by omega : j + 2 ≤ i) hvu.2.1)
          (hsj ▸ B.sPt_mem_outNbs hj1 (by omega)) (heq ▸ B.sPt_mem_outNbs hvu.1 hvu.2.1)).elim
      · by_cases heq1 : j + 1 = i
        · subst heq1; rw [hrj] at heq; exact ((B.sPt_ne_rPt (by omega) (by omega)).symm heq).elim
        · exact (Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B hvu.1 (by omega : i + 2 ≤ j + 1) (by omega))
            (B.sPt_mem_outNbs hvu.1 hvu.2.1) (heq ▸ (hrj ▸ B.rPt_mem_outNbs (by omega) (by omega)))).elim
  · -- `s i` vs `r j`
    rw [ite_eq_left ⟨hvu.1, hvu.2.1⟩] at hux; rw [ite_eq_left ⟨hvv.1, hvv.2.1⟩] at hvx
    have heq := (Option.some.inj hux).trans (Option.some.inj hvx).symm
    rename_i i j
    exfalso
    by_cases hij : i = j
    · subst hij; exact B.sPt_ne_rPt hvu.1 hvu.2.1 heq
    · by_cases hlt : i + 2 ≤ j
      · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B hvu.1 hlt hvv.2.1)
          (B.sPt_mem_outNbs hvu.1 hvu.2.1) (heq ▸ B.rPt_mem_outNbs hvv.1 hvv.2.1)
      · by_cases hgt : j + 2 ≤ i
        · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B hvv.1 hgt hvu.2.1)
            (B.rPt_mem_outNbs hvv.1 hvv.2.1) (heq ▸ B.sPt_mem_outNbs hvu.1 hvu.2.1)
        · by_cases h1 : i = j + 1
          · subst h1
            have h := outNbs_inter_succ_eq_tPt B hvv.1 (by omega) (B.rPt_mem_outNbs hvv.1 hvv.2.1)
              (heq ▸ B.sPt_mem_outNbs hvu.1 hvu.2.1)
            have := (B.nonbreak_eq_tPt hvv.1 (by omega) h.2).1
            exact B.sPt_ne_rPt hvv.1 hvv.2.1 (this.trans h.1.symm)
          · have h2 : j = i + 1 := by omega
            subst h2
            have h := outNbs_inter_succ_eq_tPt B hvu.1 (by omega) (B.sPt_mem_outNbs hvu.1 hvu.2.1)
              (heq ▸ B.rPt_mem_outNbs hvv.1 hvv.2.1)
            rcases hvu.2.2 with hi5 | hbrk
            · omega
            · exact h.2 (hh_eq.symm.trans hbrk)
  · -- `s i` vs `s j`
    rw [ite_eq_left ⟨hvu.1, hvu.2.1⟩] at hux; rw [ite_eq_left ⟨hvv.1, hvv.2.1⟩] at hvx
    have heq := (Option.some.inj hux).trans (Option.some.inj hvx).symm
    rename_i i j
    by_cases hij : i = j
    · exact congrArg VId.s hij
    · exfalso
      have hs_lt : ∀ a b : Nat, 1 ≤ a → a ≤ 5 → 1 ≤ b → b ≤ 5 → a < b → B.sPt a = B.sPt b → False := by
        intro a b ha1 ha5 hb1 hb5 hlt hab
        by_cases h1 : b = a + 1
        · subst h1
          have h := outNbs_inter_succ_eq_tPt B ha1 (by omega) (B.sPt_mem_outNbs ha1 ha5)
            (hab ▸ B.sPt_mem_outNbs hb1 hb5)
          have := (B.nonbreak_eq_tPt ha1 (by omega) h.2).2
          exact B.sPt_ne_rPt (by omega) (by omega) (hab.symm.trans (h.1.trans this.symm))
        · exact Finset.disjoint_left.mp (outNbs_disj_of_gap_ge_two B ha1 (by omega : a + 2 ≤ b) hb5)
            (B.sPt_mem_outNbs ha1 ha5) (hab ▸ B.sPt_mem_outNbs hb1 hb5)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hs_lt i j hvu.1 hvu.2.1 hvv.1 hvv.2.1 hlt heq
      · exact hs_lt j i hvv.1 hvv.2.1 hvu.1 hvu.2.1 hgt heq.symm

/-- Helper: `lat r s` in `PostMergeInv` cannot share an embedding point with any base vertex (`p, q, t, r, s`). -/
lemma lat_ne_base_of_postMerge {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st) (hna : NoFlankAlias st)
    {r s : Int} {v : VId} (hu : st.hasVert (.lat r s) = true) (hv : st.hasVert v = true)
    (hv_b : ¬isLat v ∧ !isD2 v)
    {x : Plane} (hux : canonicalEmb B st.flatRun d2 (.lat r s) = some x)
    (hvx : canonicalEmb B st.flatRun d2 v = some x) : False := by
  have hvu := G.hstruct.valid_vid (.lat r s) hu
  have hvv := G.hstruct.valid_vid v hv
  have hh_eq := geoInv_h_eq G
  simp only [ValidVId] at hvu
  cases hfr_eq : st.flatRun with
  | none => rw [hfr_eq] at hvu; simp at hvu
  | some p =>
    rcases p with ⟨L, R⟩
    have hfr := G.hfr L R hfr_eq
    have hLR := hfr.1; have hR7 := hfr.2.1
    rw [hfr_eq] at hux
    have hx_lat : x = latPt (B.pPt (L : Int)) (B.eVec L) (r, s) := (Option.some.inj hux).symm
    have hx_mem : latPt (B.pPt (L : Int)) (B.eVec L) (r, s) ∈ M.X := by
      obtain ⟨x', hx'X, hx'e⟩ := G.verts_mem (.lat r s) hu
      rw [hfr_eq] at hx'e; exact (Option.some.inj hx'e) ▸ hx'X
    -- Helper: any base vertex `v` is one of `p, q, r, s, t`
    have hne_all : ((∀ k : Int, -1 ≤ k → k ≤ 8 → x ≠ B.pPt k) ∧
        (∀ j : Nat, j ≤ 7 → x ≠ B.qPt j) ∧
        (∀ i : Nat, 1 ≤ i → i ≤ 5 → x ≠ B.rPt i) ∧
        (∀ i : Nat, 1 ≤ i → i ≤ 5 → x ≠ B.sPt i) ∧
        (∀ i : Nat, 1 ≤ i → i ≤ 4 → x ≠ B.tPt i)) → False := by
      rintro ⟨hp, hq, hr, hs, ht⟩
      cases v <;> simp [isLat, isD2] at hv_b <;> simp only [ValidVId] at hvv <;> simp only [canonicalEmb] at hvx
      · rw [ite_eq_left hvv] at hvx; exact hp _ hvv.1 hvv.2 (Option.some.inj hvx).symm
      · rw [ite_eq_left hvv] at hvx; exact hq _ hvv (Option.some.inj hvx).symm
      · rw [← hh_eq, hvv] at hvx; simp only [↓reduceIte] at hvx
        simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq] at hvv
        exact ht _ hvv.1.1 hvv.1.2 (Option.some.inj hvx).symm
      · rw [ite_eq_left ⟨hvv.1, hvv.2.1⟩] at hvx; exact hr _ hvv.1 hvv.2.1 (Option.some.inj hvx).symm
      · rw [ite_eq_left ⟨hvv.1, hvv.2.1⟩] at hvx; exact hs _ hvv.1 hvv.2.1 (Option.some.inj hvx).symm
    rcases hvu.2.1 with ⟨rfl, hall⟩ | hs3
    · -- `s = 2`: `allowedS2Bool` gives 5 cases; 4 equal an unmerged flank (`NoFlankAlias` + `base_vid_inj`!), 1 is `(6-L, 2)`!
      simp only [allowedS2Bool, hfr_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, Bool.not_eq_true'] at hall
      have hna' := hna L R hfr_eq
      have hbase_eq_contra : ∀ (w : VId), ValidVId st w → ¬isLat w → !isD2 w →
          st.hasVert w = false → canonicalEmb B st.flatRun d2 w = some x → False := by
        intro w hvw hwl hwd hw_f hwx
        have heq : w = v := base_vid_inj G hvw hvv ⟨hwl, hwd⟩ hv_b hwx hvx
        subst heq; rw [hv] at hw_f; cases hw_f
      rcases hall with (((⟨⟨⟨rfl, hL1⟩, hL5⟩, hL_or⟩ | ⟨rfl, hL0⟩) | ⟨⟨⟨rfl, hR1⟩, hR5⟩, hnt⟩) | ⟨⟨rfl, hL5⟩, h5R⟩) | ⟨⟨rfl, hL5⟩, h6R⟩
      · have hP : x = B.rPt L := by
          rw [hx_lat]; exact latPt_m1_2_eq_rPt B hL1 hL5 hx_mem
        have hr_f := hna'.1 hL1 hL5 hL_or hu
        have hname : rName st.h L = .r L := by
          dsimp only [rName]
          rcases hL_or with rfl | hbrk
          · simp
          · by_cases hL1' : L = 1
            · subst hL1'; simp
            · simp [hL1', hbrk]
        rw [hname] at hr_f
        exact hbase_eq_contra (.r L) ⟨hL1, hL5, hL_or⟩ (by simp [isLat]) (by simp [isD2]) hr_f
          (by simp [canonicalEmb, hL1, hL5, hP])
      · subst hL0
        have hP : x = B.rPt 1 := by
          rw [hx_lat]
          have hsh := isFlatRun_latPt_shift B hfr (k := 1) (by omega) (by omega) (-1) 2
          have hsh' : latPt (B.pPt (0 : Int)) (B.eVec 0) (0, 2) = latPt (B.pPt ((1 : Nat) : Int)) (B.eVec 1) (-1, 2) := by
            simpa using hsh
          rw [show ((0 : Nat) : Int) = (0 : Int) from rfl, hsh']
          exact latPt_m1_2_eq_rPt B (i := 1) (by omega) (by omega) (hsh' ▸ hx_mem)
        exact hbase_eq_contra (.r 1) ⟨by omega, by omega, Or.inl rfl⟩ (by simp [isLat]) (by simp [isD2]) (hna'.2.1 rfl hu)
          (by simp [canonicalEmb, hP])
      · have hP : x = B.sPt R := by
          rw [hx_lat]
          have hsh := isFlatRun_latPt_shift B hfr (k := R) (by omega) (le_refl _) 0 2
          have hsh' : latPt (B.pPt (L : Int)) (B.eVec L) (Int.ofNat R - Int.ofNat L, 2) =
              latPt (B.pPt (R : Int)) (B.eVec R) (0, 2) := by
            simpa [Int.ofNat_eq_natCast] using hsh
          rw [hsh']; exact latPt_0_2_eq_sPt B hR1 hR5 (hsh' ▸ hx_mem)
        have hs_f := hna'.2.2.1 hR1 hR5 hnt hu
        have hR_or : R = 5 ∨ st.h = some R := by
          by_cases h5 : R = 5
          · exact Or.inl h5
          · simp only [isTDef, Bool.and_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hnt
            rcases hnt with (h1 | h4) | hEq
            · omega
            · omega
            · exact Or.inr hEq
        have hname : sName st.h R = .s R := by
          dsimp only [sName]
          rcases hR_or with rfl | hbrk
          · simp
          · by_cases h5 : R = 5
            · subst h5; simp
            · simp [h5, hbrk]
        rw [hname] at hs_f
        exact hbase_eq_contra (.s R) ⟨hR1, hR5, hR_or⟩ (by simp [isLat]) (by simp [isD2]) hs_f
          (by simp [canonicalEmb, hR1, hR5, hP])
      · have hP : x = B.sPt 5 := by
          rw [hx_lat]
          have hsh := isFlatRun_latPt_shift B hfr (k := 5) hL5 h5R 0 2
          have hsh' : latPt (B.pPt (L : Int)) (B.eVec L) (5 - Int.ofNat L, 2) =
              latPt (B.pPt ((5 : Nat) : Int)) (B.eVec 5) (0, 2) := by
            simpa [Int.ofNat_eq_natCast] using hsh
          rw [hsh']; exact latPt_0_2_eq_sPt B (i := 5) (by omega) (by omega) (hsh' ▸ hx_mem)
        exact hbase_eq_contra (.s 5) ⟨by omega, by omega, Or.inl rfl⟩ (by simp [isLat]) (by simp [isD2]) (hna'.2.2.2 hL5 h5R hu)
          (by simp [canonicalEmb, hP])
      · rw [hx_lat] at hne_all
        exact hne_all (latPt_6subL_2_ne_base B hfr hL5 h6R)
    · rw [hx_lat] at hne_all
      exact hne_all (latPt_s_ge_three_ne_base B (by omega : L ≤ 7) hs3)

/-- Helper: exact unit distances `(w*, s_2)`, `(w*, r_3)`, `(x_1^pin, s_2)`, `(x_1^pin, w*)`
under `RigidH2Cfg B`. -/
lemma dist_wStar_x1Pin_core {M : MinimalCounterexample} (B : StripBreakData M) (hR : RigidH2Cfg B) :
    dist (wStarPt B) (B.sPt 2) = 1 ∧
    dist (wStarPt B) (B.rPt 3) = 1 ∧
    dist (x1PinPt B) (B.sPt 2) = 1 ∧
    dist (x1PinPt B) (wStarPt B) = 1 := by
  have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
  obtain ⟨_, _, _, _, _, _, _, _, _, hs2, hr3, _⟩ := rigid_h2_core_coords B hR
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have h3_11 : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hS2 : rS2 = !₂[-(Real.sqrt 33 / 6), 5 * Real.sqrt 3 / 6] := by
    ext c; fin_cases c
    · change (0 - 5 / 6) + (1 / 2 * (5 / 6) - Real.sqrt 3 / 2 * (Real.sqrt 11 / 6)) +
          (1 / 2 * (5 / 6) - Real.sqrt 3 / 2 * (Real.sqrt 11 / 6)) = -(Real.sqrt 33 / 6)
      linear_combination -(1 / 6) * h3_11
    · change (0 - Real.sqrt 11 / 6) + (1 / 2 * (Real.sqrt 11 / 6) + Real.sqrt 3 / 2 * (5 / 6)) +
          (1 / 2 * (Real.sqrt 11 / 6) + Real.sqrt 3 / 2 * (5 / 6)) = 5 * Real.sqrt 3 / 6
      ring
  have hrot60_sq : ∀ u : Plane, (rMulC u rOmega) 0 ^ 2 + (rMulC u rOmega) 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    intro u; simp only [rMulC, rOmega, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (u 0 ^ 2 + u 1 ^ 2) / 4 * h3
  have hsub_rot_sq : ∀ u : Plane, (rMulC u rOmega - u) 0 ^ 2 + (rMulC u rOmega - u) 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    intro u; simp only [PiLp.sub_apply, rMulC, rOmega, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (u 0 ^ 2 + u 1 ^ 2) / 4 * h3
  have hsr_sq : (rR3 - rS2) 0 ^ 2 + (rR3 - rS2) 1 ^ 2 = 1 := by
    rw [hS2]; simp only [PiLp.sub_apply, rR3, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 / 36) * h33 + (1 / 36) * h3
  have hws_sq : dist rWstar rS2 ^ 2 = 1 := by
    rw [plane_dist_sq]
    have h : rWstar - rS2 = rMulC (rR3 - rS2) rOmega := by dsimp only [rWstar]; abel
    have h0 := congrArg (fun p : Plane => p 0) h; have h1 := congrArg (fun p : Plane => p 1) h
    simp only [PiLp.sub_apply] at h0 h1
    rw [h0, h1, hrot60_sq, hsr_sq]
  have hwr_sq : dist rWstar rR3 ^ 2 = 1 := by
    rw [plane_dist_sq]
    have h : rWstar - rR3 = rMulC (rR3 - rS2) rOmega - (rR3 - rS2) := by dsimp only [rWstar]; abel
    have h0 := congrArg (fun p : Plane => p 0) h; have h1 := congrArg (fun p : Plane => p 1) h
    change (rWstar - rR3) 0 ^ 2 + (rWstar - rR3) 1 ^ 2 = 1
    rw [h0, h1, hsub_rot_sq, hsr_sq]
  have hws_u : (rWstar - rS2) 0 ^ 2 + (rWstar - rS2) 1 ^ 2 = 1 := by
    rw [plane_dist_sq] at hws_sq; simpa only [PiLp.sub_apply] using hws_sq
  have hxs_sq : dist rX1pin rS2 ^ 2 = 1 := by
    rw [plane_dist_sq]
    have h : rX1pin - rS2 = rMulC (rWstar - rS2) rOmega := by dsimp only [rX1pin]; abel
    have h0 := congrArg (fun p : Plane => p 0) h; have h1 := congrArg (fun p : Plane => p 1) h
    change (rX1pin - rS2) 0 ^ 2 + (rX1pin - rS2) 1 ^ 2 = 1
    rw [h0, h1, hrot60_sq, hws_u]
  have hxw_sq : dist rX1pin rWstar ^ 2 = 1 := by
    rw [plane_dist_sq]
    have h : rX1pin - rWstar = rMulC (rWstar - rS2) rOmega - (rWstar - rS2) := by dsimp only [rX1pin]; abel
    have h0 := congrArg (fun p : Plane => p 0) h; have h1 := congrArg (fun p : Plane => p 1) h
    change (rX1pin - rWstar) 0 ^ 2 + (rX1pin - rWstar) 1 ^ 2 = 1
    rw [h0, h1, hsub_rot_sq, hws_u]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hs2]
    nlinarith only [hws_sq, dist_nonneg (x := rWstar) (y := rS2)]
  · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_wStarPt B, hr3]
    nlinarith only [hwr_sq, dist_nonneg (x := rWstar) (y := rR3)]
  · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, hs2]
    nlinarith only [hxs_sq, dist_nonneg (x := rX1pin) (y := rS2)]
  · rw [← toFrame_dist (o := B.pPt 3) he3, toFrame_x1PinPt B, toFrame_wStarPt B]
    nlinarith only [hxw_sq, dist_nonneg (x := rX1pin) (y := rWstar)]

/-- Helper: every active D2 vertex (`d2 0, d2 1, d2 2, d2 3`) is distinct from EVERY OTHER vertex
in `st.verts` under `canonicalEmb`! -/
lemma d2_ne_other_of_geo {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (G : GeoInv B b d2 st)
    {k : Nat} {v : VId} (hu : st.hasVert (.d2 k) = true) (hv : st.hasVert v = true)
    (hne : VId.d2 k ≠ v)
    {x : Plane} (hux : canonicalEmb B st.flatRun d2 (.d2 k) = some x)
    (hvx : canonicalEmb B st.flatRun d2 v = some x) : False := by
  have hvu := G.hstruct.valid_vid (.d2 k) hu
  have hvv := G.hstruct.valid_vid v hv
  have hh_eq := geoInv_h_eq G
  have hfl := G.hstruct.d2_flags_ok
  have hne_of_gt1 : ∀ a b : Plane, 1 < dist a b → a ≠ b := by
    intro a b h heq; subst heq; rw [dist_self] at h; linarith
  have hne_of_eq1 : ∀ a b : Plane, dist a b = 1 → a ≠ b := by
    intro a b h heq; subst heq; rw [dist_self] at h; norm_num at h
  have hD2_setup : st.rigidSub ≠ .none →
      RigidH2Flat5Cfg B ∧ (∃ R, 5 ≤ R ∧ R ≤ 7 ∧ st.flatRun = some (3, R)) ∧ st.h = some 2 := by
    intro hrne
    have hF : RigidH2Flat5Cfg B := G.hb.hD2_cfg (G.hspec.2.2.2.2.2 ▸ hrne)
    have hfr3 := hfl.2.2.2.2 hrne
    exact ⟨hF, hfr3, hh_eq.trans hF.1.1⟩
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
  match k with
  | 0 =>
    simp only [ValidVId] at hvu; simp only [canonicalEmb] at hux
    have hx_eq : x = wStarPt B := (Option.some.inj hux).symm
    have hrm := hfl.2.1 hvu
    have hrne : st.rigidSub ≠ .none := by intro h; rw [h] at hrm; simp at hrm
    obtain ⟨hF, ⟨R, hR5, hR7, hfr3⟩, hh2⟩ := hD2_setup hrne
    have hsep := d2_cert12_wstar_sep B hF
    have hcore := dist_wStar_x1Pin_core B hF.1
    cases v with
    | p j =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ite_eq_left hvv] at hvx
      have hp : B.pPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
            B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
            B.rPt 1, B.tPt 1, B.tPt 3, B.tPt 4, B.sPt 5] := by
        have := hmem_p j hvv.1 hvv.2; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with h | h | h | h | h | h | h | h | h | h <;> simp [h]
      exact hne_of_gt1 _ _ (hsep.1 _ hp) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | q j =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ite_eq_left hvv] at hvx
      have hq : B.qPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
            B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
            B.rPt 1, B.tPt 1, B.tPt 3, B.tPt 4, B.sPt 5] := by
        have := hmem_q j hvv; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with h | h | h | h | h | h | h | h <;> simp [h]
      exact hne_of_gt1 _ _ (hsep.1 _ hq) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | t i =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ← hh_eq, hvv, ↓reduceIte] at hvx
      rw [hh2] at hvv; simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hvv
      have hi : i = 1 ∨ i = 3 ∨ i = 4 := by
        have : i ≠ 2 := fun h => hvv.2 (by rw [h]); omega
      rcases hi with rfl | rfl | rfl <;>
        exact hne_of_gt1 _ _ (hsep.1 _ (by simp)) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | r i =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ite_eq_left (And.intro hvv.1 hvv.2.1)] at hvx
      have hi : i = 1 ∨ i = 3 := by
        rcases hvv.2.2 with rfl | hbrk
        · exact Or.inl rfl
        · rw [hh2] at hbrk; have := Option.some.inj hbrk; right; omega
      rcases hi with rfl | rfl
      · exact hne_of_gt1 _ _ (hsep.1 _ (by simp)) (hx_eq.symm.trans (Option.some.inj hvx).symm)
      · exact hne_of_eq1 _ _ hcore.2.1 (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | s i =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ite_eq_left (And.intro hvv.1 hvv.2.1)] at hvx
      have hi : i = 2 ∨ i = 5 := by
        rcases hvv.2.2 with rfl | hbrk
        · exact Or.inr rfl
        · rw [hh2] at hbrk; exact Or.inl (Option.some.inj hbrk).symm
      rcases hi with rfl | rfl
      · exact hne_of_eq1 _ _ hcore.1 (hx_eq.symm.trans (Option.some.inj hvx).symm)
      · exact hne_of_gt1 _ _ (hsep.1 _ (by simp)) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | lat r s =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, hfr3] at hvx
      exact hne_of_gt1 _ _ (hsep.2 (r, s) (hvv.2.2 hrne)) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | d2 j =>
      match j with
      | 0 => exact hne rfl
      | 1 =>
        simp only [ValidVId] at hvv; simp only [canonicalEmb] at hvx
        have hnot := (Finset.mem_sdiff.mp (G.hd2.hx1_ok hvv).2.1).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hnot.2.2.2 ((Option.some.inj hvx).trans hx_eq)
      | 2 =>
        simp only [ValidVId] at hvv; simp only [canonicalEmb] at hvx
        exact (G.hd2.hy1nt_ok hvv).2.2.2.2.1 ((Option.some.inj hvx).trans hx_eq)
      | 3 =>
        simp only [ValidVId] at hvv
        have hY1 := hfl.1 hvv; rw [hY1] at hrm; simp at hrm
      | j + 4 => simp [ValidVId] at hvv
  | 1 =>
    simp only [ValidVId] at hvu; simp only [canonicalEmb] at hux
    have hx_eq : x = d2.x1Pt := (Option.some.inj hux).symm
    have hrm := (hfl.2.2.1 hvu).2
    have hrne : st.rigidSub ≠ .none := by intro h; rw [h] at hrm; simp at hrm
    obtain ⟨hF, ⟨R, hR5, hR7, hfr3⟩, hh2⟩ := hD2_setup hrne
    obtain ⟨_, hx1_sd, _, αx, _, _, hαx_iv, hx1_f⟩ := G.hd2.hx1_ok hvu
    have hsep := d2_cert12_x1_sep B hF hαx_iv hx1_f
    have hx1_nb := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1_sd).1).2
    have hx1_not := (Finset.mem_sdiff.mp hx1_sd).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx1_not
    cases v with
    | p j =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ite_eq_left hvv] at hvx
      have hp : B.pPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
            B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
            B.tPt 3, B.tPt 4, B.sPt 5, B.rPt 3] := by
        have := hmem_p j hvv.1 hvv.2; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with h | h | h | h | h | h | h | h | h | h <;> simp [h]
      exact hne_of_gt1 _ _ (hsep.1 _ hp) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | q j =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ite_eq_left hvv] at hvx
      have hq : B.qPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
            B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
            B.tPt 3, B.tPt 4, B.sPt 5, B.rPt 3] := by
        have := hmem_q j hvv; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with h | h | h | h | h | h | h | h <;> simp [h]
      exact hne_of_gt1 _ _ (hsep.1 _ hq) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | t i =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ← hh_eq, hvv, ↓reduceIte] at hvx
      rw [hh2] at hvv; simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hvv
      have hi : i = 1 ∨ i = 3 ∨ i = 4 := by
        have : i ≠ 2 := fun h => hvv.2 (by rw [h]); omega
      rcases hi with rfl | rfl | rfl
      · exact hx1_not.2.1 (hx_eq.symm.trans (Option.some.inj hvx).symm)
      · exact hne_of_gt1 _ _ (hsep.1 _ (by simp)) (hx_eq.symm.trans (Option.some.inj hvx).symm)
      · exact hne_of_gt1 _ _ (hsep.1 _ (by simp)) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | r i =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ite_eq_left (And.intro hvv.1 hvv.2.1)] at hvx
      have hi : i = 1 ∨ i = 3 := by
        rcases hvv.2.2 with rfl | hbrk
        · exact Or.inl rfl
        · rw [hh2] at hbrk; have := Option.some.inj hbrk; right; omega
      rcases hi with rfl | rfl
      · -- `x1 ≠ r_1` via `1 < dist x1 q_1` vs `dist r_1 q_1 = 1`!
        have hgt := hsep.1 (B.qPt 1) (by simp)
        have hd1 := B.rPt_dist (i := 1) (by omega) (by omega)
        have heq := hx_eq.symm.trans (Option.some.inj hvx).symm
        rw [heq, dist_comm] at hgt; linarith
      · exact hne_of_gt1 _ _ (hsep.1 _ (by simp)) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | s i =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ite_eq_left (And.intro hvv.1 hvv.2.1)] at hvx
      have hi : i = 2 ∨ i = 5 := by
        rcases hvv.2.2 with rfl | hbrk
        · exact Or.inr rfl
        · rw [hh2] at hbrk; exact Or.inl (Option.some.inj hbrk).symm
      rcases hi with rfl | rfl
      · exact hne_of_eq1 _ _ (by rw [dist_comm]; exact hx1_nb) (hx_eq.symm.trans (Option.some.inj hvx).symm)
      · exact hne_of_gt1 _ _ (hsep.1 _ (by simp)) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | lat r s =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, hfr3] at hvx
      exact hne_of_gt1 _ _ (hsep.2 (r, s) (hvv.2.2 hrne)) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | d2 j =>
      match j with
      | 0 => simp only [canonicalEmb] at hvx; exact hx1_not.2.2.2 (hx_eq.symm.trans (Option.some.inj hvx).symm)
      | 1 => exact hne rfl
      | 2 => simp only [ValidVId] at hvv; rw [(hfl.2.2.2.1 hvv).2.1] at hrm; simp at hrm
      | 3 => simp only [ValidVId] at hvv; rw [hfl.1 hvv] at hrm; simp at hrm
      | j + 4 => simp [ValidVId] at hvv
  | 2 =>
    simp only [ValidVId] at hvu; simp only [canonicalEmb] at hux
    have hx_eq : x = d2.y1Pt := (Option.some.inj hux).symm
    have hZnt := (hfl.2.2.2.1 hvu).2.1
    have hrne : st.rigidSub ≠ .none := by rw [hZnt]; simp
    obtain ⟨hF, ⟨R, hR5, hR7, hfr3⟩, hh2⟩ := hD2_setup hrne
    obtain ⟨_, _, hy1_sd, hy1_nt3, hy1_new, αy1, hlo, hhi, hy1_f⟩ := G.hd2.hy1nt_ok hvu
    have hsep := d2_cert12_y1_sep B hF hlo hhi hy1_f
    have hy1_nb := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1_sd).1).2
    have hy1_not := (Finset.mem_sdiff.mp hy1_sd).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy1_not
    have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
    have hr3_lat : B.rPt 3 = latPt (B.pPt 3) (B.eVec 3) (-1, 2) := (rigid_h2_pin_tau3 B hF.1).2.1
    cases v with
    | p j =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ite_eq_left hvv] at hvx
      have hp : B.pPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
            B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
            B.rPt 1, B.tPt 1, B.tPt 4, B.sPt 5, B.sPt 2] := by
        have := hmem_p j hvv.1 hvv.2; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with h | h | h | h | h | h | h | h | h | h <;> simp [h]
      exact hne_of_gt1 _ _ (hsep.1 _ hp) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | q j =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ite_eq_left hvv] at hvx
      have hq : B.qPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
            B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
            B.rPt 1, B.tPt 1, B.tPt 4, B.sPt 5, B.sPt 2] := by
        have := hmem_q j hvv; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with h | h | h | h | h | h | h | h <;> simp [h]
      exact hne_of_gt1 _ _ (hsep.1 _ hq) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | t i =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ← hh_eq, hvv, ↓reduceIte] at hvx
      rw [hh2] at hvv; simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hvv
      have hi : i = 1 ∨ i = 3 ∨ i = 4 := by
        have : i ≠ 2 := fun h => hvv.2 (by rw [h]); omega
      rcases hi with rfl | rfl | rfl
      · exact hne_of_gt1 _ _ (hsep.1 _ (by simp)) (hx_eq.symm.trans (Option.some.inj hvx).symm)
      · exact hy1_not.2.1 (hx_eq.symm.trans (Option.some.inj hvx).symm)
      · exact hne_of_gt1 _ _ (hsep.1 _ (by simp)) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | r i =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ite_eq_left (And.intro hvv.1 hvv.2.1)] at hvx
      have hi : i = 1 ∨ i = 3 := by
        rcases hvv.2.2 with rfl | hbrk
        · exact Or.inl rfl
        · rw [hh2] at hbrk; have := Option.some.inj hbrk; right; omega
      rcases hi with rfl | rfl
      · exact hne_of_gt1 _ _ (hsep.1 _ (by simp)) (hx_eq.symm.trans (Option.some.inj hvx).symm)
      · exact hne_of_eq1 _ _ (by rw [dist_comm]; exact hy1_nb) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | s i =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ite_eq_left (And.intro hvv.1 hvv.2.1)] at hvx
      have hi : i = 2 ∨ i = 5 := by
        rcases hvv.2.2 with rfl | hbrk
        · exact Or.inr rfl
        · rw [hh2] at hbrk; exact Or.inl (Option.some.inj hbrk).symm
      rcases hi with rfl | rfl <;>
        exact hne_of_gt1 _ _ (hsep.1 _ (by simp)) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | lat r s =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, hfr3] at hvx
      have heq := hx_eq.symm.trans (Option.some.inj hvx).symm
      by_cases h1 : (r, s) = (-1, 3)
      · rw [h1] at heq
        have hfr := G.hfr 3 R hfr3
        have ht3_lat : B.tPt 3 = latPt (B.pPt 3) (B.eVec 3) (0, 2) := by
          simpa using isFlatRun_tPt_eq_latPt B hfr (k := 3) (le_refl 3) (by omega)
        have hd1 : dist (latPt (B.pPt 3) (B.eVec 3) (-1, 3)) (B.tPt 3) = 1 := by
          rw [ht3_lat, dist_latPt_eq_one_iff (B.pPt 3) he3]; decide
        exact hy1_nt3 (heq ▸ hd1)
      · by_cases h2 : (r, s) = (-1, 4)
        · rw [h2] at heq
          have hgt : 1 < dist (B.rPt 3) (latPt (B.pPt 3) (B.eVec 3) (-1, 4)) := by
            rw [hr3_lat]; exact dist_latPt_gt_one_of_gt (B.pPt 3) he3 (by decide)
          have heq' : d2.y1Pt = latPt (B.pPt 3) (B.eVec 3) (-1, 4) := by simpa using heq
          rw [← heq'] at hgt; linarith
        · by_cases h3 : (r, s) = (-2, 4)
          · rw [h3] at heq
            have hgt : 1 < dist (B.rPt 3) (latPt (B.pPt 3) (B.eVec 3) (-2, 4)) := by
              rw [hr3_lat]; exact dist_latPt_gt_one_of_gt (B.pPt 3) he3 (by decide)
            have heq' : d2.y1Pt = latPt (B.pPt 3) (B.eVec 3) (-2, 4) := by simpa using heq
            rw [← heq'] at hgt; linarith
          · exact hne_of_gt1 _ _ (hsep.2 (r, s) (hvv.2.2 hrne) h1 h2 h3) heq
    | d2 j =>
      match j with
      | 0 => simp only [canonicalEmb] at hvx; exact hy1_new (hx_eq.symm.trans (Option.some.inj hvx).symm)
      | 1 => simp only [ValidVId] at hvv; have hm := (hfl.2.2.1 hvv).2; rw [hZnt] at hm; simp at hm
      | 2 => exact hne rfl
      | 3 => simp only [ValidVId] at hvv; have hY1 := hfl.1 hvv; rw [hZnt] at hY1; cases hY1
      | j + 4 => simp [ValidVId] at hvv
  | 3 =>
    simp only [ValidVId] at hvu; simp only [canonicalEmb] at hux
    have hx_eq : x = d2.yPt := (Option.some.inj hux).symm
    have hY1 := hfl.1 hvu
    have hrne : st.rigidSub ≠ .none := by rw [hY1]; simp
    obtain ⟨hF, ⟨R, hR5, hR7, hfr3⟩, hh2⟩ := hD2_setup hrne
    obtain ⟨_, hy_sd, _, αy, _, _, hαy_iv, hy_f⟩ := G.hd2.hy1_ok hvu
    have hsep := d2_cert12_y_sep B hF hαy_iv hy_f
    have hy_nb := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy_sd).1).2
    have hy_not := (Finset.mem_sdiff.mp hy_sd).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not
    have he3 := eVec_unit B.A (by omega : 3 ≤ 7)
    have hr3_lat : B.rPt 3 = latPt (B.pPt 3) (B.eVec 3) (-1, 2) := (rigid_h2_pin_tau3 B hF.1).2.1
    cases v with
    | p j =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ite_eq_left hvv] at hvx
      have hp : B.pPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
            B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
            B.tPt 1, B.tPt 3, B.tPt 4, B.sPt 5] := by
        have := hmem_p j hvv.1 hvv.2; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with h | h | h | h | h | h | h | h | h | h <;> simp [h]
      exact hne_of_gt1 _ _ (hsep.1 _ hp) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | q j =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ite_eq_left hvv] at hvx
      have hq : B.qPt j ∈ [B.pPt (-1), B.pPt 0, B.pPt 1, B.pPt 2, B.pPt 3, B.pPt 4, B.pPt 5, B.pPt 6, B.pPt 7, B.pPt 8,
            B.qPt 0, B.qPt 1, B.qPt 2, B.qPt 3, B.qPt 4, B.qPt 5, B.qPt 6, B.qPt 7,
            B.tPt 1, B.tPt 3, B.tPt 4, B.sPt 5] := by
        have := hmem_q j hvv; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with h | h | h | h | h | h | h | h <;> simp [h]
      exact hne_of_gt1 _ _ (hsep.1 _ hq) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | t i =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ← hh_eq, hvv, ↓reduceIte] at hvx
      rw [hh2] at hvv; simp only [isTDef, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hvv
      have hi : i = 1 ∨ i = 3 ∨ i = 4 := by
        have : i ≠ 2 := fun h => hvv.2 (by rw [h]); omega
      rcases hi with rfl | rfl | rfl <;>
        exact hne_of_gt1 _ _ (hsep.1 _ (by simp)) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | r i =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ite_eq_left (And.intro hvv.1 hvv.2.1)] at hvx
      have hi : i = 1 ∨ i = 3 := by
        rcases hvv.2.2 with rfl | hbrk
        · exact Or.inl rfl
        · rw [hh2] at hbrk; have := Option.some.inj hbrk; right; omega
      rcases hi with rfl | rfl
      · -- `y ≠ r_1` via `1 < dist y q_1` vs `dist r_1 q_1 = 1`!
        have hgt := hsep.1 (B.qPt 1) (by simp)
        have hd1 := B.rPt_dist (i := 1) (by omega) (by omega)
        have heq := hx_eq.symm.trans (Option.some.inj hvx).symm
        rw [heq, dist_comm] at hgt; linarith
      · exact hne_of_eq1 _ _ (by rw [dist_comm]; exact hy_nb) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | s i =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, ite_eq_left (And.intro hvv.1 hvv.2.1)] at hvx
      have hi : i = 2 ∨ i = 5 := by
        rcases hvv.2.2 with rfl | hbrk
        · exact Or.inr rfl
        · rw [hh2] at hbrk; exact Or.inl (Option.some.inj hbrk).symm
      rcases hi with rfl | rfl
      · exact hy_not.2.2.1 (hx_eq.symm.trans (Option.some.inj hvx).symm)
      · exact hne_of_gt1 _ _ (hsep.1 _ (by simp)) (hx_eq.symm.trans (Option.some.inj hvx).symm)
    | lat r s =>
      simp only [ValidVId] at hvv; simp only [canonicalEmb, hfr3] at hvx
      have heq := hx_eq.symm.trans (Option.some.inj hvx).symm
      by_cases h1 : (r, s) = (-1, 3)
      · rw [h1] at heq; exact hy_not.2.2.2 heq
      · by_cases h2 : (r, s) = (-2, 4)
        · rw [h2] at heq
          have hgt : 1 < dist (B.rPt 3) (latPt (B.pPt 3) (B.eVec 3) (-2, 4)) := by
            rw [hr3_lat]; exact dist_latPt_gt_one_of_gt (B.pPt 3) he3 (by decide)
          have heq' : d2.yPt = latPt (B.pPt 3) (B.eVec 3) (-2, 4) := by simpa using heq
          rw [← heq'] at hgt; linarith
        · exact hne_of_gt1 _ _ (hsep.2 (r, s) (hvv.2.2 hrne) h1 h2) heq
    | d2 j =>
      match j with
      | 0 => simp only [ValidVId] at hvv; have hm := hfl.2.1 hvv; rw [hY1] at hm; simp at hm
      | 1 => simp only [ValidVId] at hvv; have hm := (hfl.2.2.1 hvv).2; rw [hY1] at hm; simp at hm
      | 2 => simp only [ValidVId] at hvv; have hZ := (hfl.2.2.2.1 hvv).2.1; rw [hY1] at hZ; cases hZ
      | 3 => exact hne rfl
      | j + 4 => simp [ValidVId] at hvv
  | k + 4 => simp [ValidVId] at hvu

/-- **Derived Full Injectivity of `canonicalEmb` on `st.verts` under `PostMergeInv`:**
Never carried as a field through mutators — derived once from `ValidVId` + `ActiveD2Ok` + `NoFlankAlias`! -/
theorem postMerge_verts_inj {M : MinimalCounterexample} {B : StripBreakData M} {b : BucketId}
    {d2 : ActiveD2Pts} {st : StripState} (P : PostMergeInv B b d2 st) :
    ∀ u v x, st.hasVert u = true → st.hasVert v = true →
      canonicalEmb B st.flatRun d2 u = some x →
      canonicalEmb B st.flatRun d2 v = some x → u = v := by
  intro u v x hu hv hux hvx
  by_contra hne
  by_cases hu_d : isD2 u = true
  · cases u with
    | d2 k => exact d2_ne_other_of_geo P.hgeo hu hv hne hux hvx
    | _ => simp [isD2] at hu_d
  · by_cases hv_d : isD2 v = true
    · cases v with
      | d2 k => exact d2_ne_other_of_geo P.hgeo hv hu (Ne.symm hne) hvx hux
      | _ => simp [isD2] at hv_d
    · have hu_nd : (!isD2 u) = true := by cases h : isD2 u; rfl; exact (hu_d h).elim
      have hv_nd : (!isD2 v) = true := by cases h : isD2 v; rfl; exact (hv_d h).elim
      by_cases hu_l : isLat u = true
      · cases u with
        | lat r₁ s₁ =>
          by_cases hv_l : isLat v = true
          · cases v with
            | lat r₂ s₂ =>
              have hvu := P.hgeo.hstruct.valid_vid (.lat r₁ s₁) hu
              cases hfr_eq : st.flatRun with
              | none => simp [ValidVId, hfr_eq] at hvu
              | some p =>
                rcases p with ⟨L, R⟩
                have hfr := P.hgeo.hfr L R hfr_eq
                have hLR := hfr.1; have hR7 := hfr.2.1
                have heL := eVec_unit B.A (by omega : L ≤ 7)
                simp only [canonicalEmb, hfr_eq] at hux hvx
                have hc := latPt_inj heL ((Option.some.inj hux).trans (Option.some.inj hvx).symm)
                rcases Prod.mk.inj hc with ⟨rfl, rfl⟩
                exact hne rfl
            | _ => simp [isLat] at hv_l
          · exact lat_ne_base_of_postMerge P.hgeo P.hno_alias hu hv ⟨hv_l, hv_nd⟩ hux hvx
        | _ => simp [isLat] at hu_l
      · by_cases hv_l : isLat v = true
        · cases v with
          | lat r₂ s₂ => exact lat_ne_base_of_postMerge P.hgeo P.hno_alias hv hu ⟨hu_l, hu_nd⟩ hvx hux
          | _ => simp [isLat] at hv_l
        · exact hne (base_vid_inj P.hgeo (P.hgeo.hstruct.valid_vid _ hu) (P.hgeo.hstruct.valid_vid _ hv)
            ⟨hu_l, hu_nd⟩ ⟨hv_l, hv_nd⟩ hux hvx)

end Erdos1066.Lower5_19.Invariant

