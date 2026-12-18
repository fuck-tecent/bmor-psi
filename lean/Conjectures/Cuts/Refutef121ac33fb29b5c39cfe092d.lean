import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 The Formal Conjectures Authors. Statement adapted by Goldbach
-- from Open Problems in Topology II, Chapter 13, problem 337.
-- Proof based on Boaz Tsaban, A solution of the D-space Problem,
-- arXiv 2609.08039v4, Sections 2 and 3. Independent formalization.
-- Core argument by the present author for Goldbach Book Problem 336, accepted on 16 Dec 2026.
-- We use maximal end extensions and a finite pattern closure in a Boolean cube.

open Set Topology Filter
noncomputable section
namespace D336

universe u

private abbrev Cb (I : Type u) := I → Bool

variable {I : Type u}

private def onSet (x : Cb I) : Set I := {i | x i = true}

private theorem coding :
    ∃ e : Cb (ULift.{u} (Set ℕ)) → ULift.{u} (Set ℕ),
      InjOn e {x | (onSet x).Countable} := by
  classical
  let I := ULift.{u} (Set ℕ)
  let A := {s : Set I // s.Countable}
  let d : Option (ℕ → I) → A
    | none => ⟨∅, countable_empty⟩
    | some f => ⟨range f, countable_range _⟩
  have hd : Function.Surjective d := by
    intro s
    rcases s.val.eq_empty_or_nonempty with h | h
    · exact ⟨none, Subtype.ext h.symm⟩
    · obtain ⟨f,hf⟩ := s.property.exists_eq_range h
      exact ⟨some f, Subtype.ext hf.symm⟩
  have hc : Cardinal.mk (Option (ℕ → I)) = Cardinal.mk I := by
    simp only [I, Cardinal.mk_option, Cardinal.mk_arrow, Cardinal.mk_uLift,
      Cardinal.mk_set_nat, Cardinal.lift_continuum, Cardinal.mk_nat, Cardinal.lift_aleph0,
      Cardinal.continuum_power_aleph0, Cardinal.add_one_eq Cardinal.aleph0_le_continuum]
  obtain ⟨b⟩ := (Cardinal.le_def A I).mp ((Cardinal.mk_le_of_surjective hd).trans hc.le)
  refine ⟨fun x => if h : (onSet x).Countable then b ⟨onSet x,h⟩ else ULift.up ∅, ?_⟩
  intro x hx y hy h
  change (onSet x).Countable at hx
  change (onSet y).Countable at hy
  simp only [dite_eq_left hx, dite_eq_left hy] at h
  have he : onSet x = onSet y := congrArg Subtype.val (b.injective h)
  funext i
  have hh : x i = true ↔ y i = true := Set.ext_iff.mp he i
  exact Bool.eq_iff_iff.mpr hh

private def box (s : Set I) : Set (Cb I) := {x | onSet x ⊆ s}

private theorem compactBox (s : Set I) : IsCompact (box s) := by
  have hc : IsOpen (box s)ᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change ¬ onSet x ⊆ s at hx
    obtain ⟨i,hi,hn⟩ := not_subset.mp hx
    have h : {y : Cb I | y i = true} ∈ 𝓝 x :=
      by
        have ht : IsOpen ((fun y : Cb I => y i) ⁻¹' ({true} : Set Bool)) :=
          (isOpen_discrete _).preimage (continuous_apply i)
        exact ht.mem_nhds (x := x) hi
    exact mem_of_superset h fun y hy hys => hn (hys hy)
  exact (isOpen_compl_iff.mp hc).isCompact

private def agree (s : Finset I) (x y : Cb I) := ∀ i ∈ s, y i = x i

private theorem cylinder {U : Set (Cb I)} {x : Cb I} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ s : Finset I, ∀ y, agree s x y → y ∈ U := by
  obtain ⟨s, v, hv, hs⟩ := isOpen_pi_iff.mp ho x hx
  refine ⟨s, fun y hy => hs ?_⟩
  intro i hi
  rw [hy i hi]
  exact (hv i hi).2

private def Thin {J X : Type u} (U : J → Set X) (A : Set X) :=
  ∃ S : Set J, S.Countable ∧ A ⊆ ⋃ j ∈ S, U j

variable {J X : Type u} {U : J → Set X}

private theorem thinMono {S T : Set X} (h : Thin U T) (hst : S ⊆ T) : Thin U S := by
  obtain ⟨s, hs, hu⟩ := h
  exact ⟨s, hs, hst.trans hu⟩

private theorem thinMany {ι : Type*} {A : Set X} {s : Set ι} (hs : s.Countable)
    (T : ι → Set X) (h : ∀ i ∈ s, Thin U (T i)) (ha : ∀ x ∈ A, ∃ i ∈ s, x ∈ T i) :
    Thin U A := by
  unfold Thin at h
  choose! W hW hsub using h
  refine ⟨⋃ i ∈ s, W i, hs.biUnion hW, fun x hx => ?_⟩
  obtain ⟨i, hi, hxi⟩ := ha x hx
  obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hsub i hi hxi)
  exact mem_iUnion₂.mpr ⟨j, mem_iUnion₂.mpr ⟨i,hi,hj⟩, hxj⟩

variable {e : Cb I → I} {A : Set (Cb I)}

private def avoid {n : ℕ} (e : Cb I → I) (t : Fin n → Cb I) (x : Cb I) :=
  ∀ i, e (t i) ∉ onSet x

private def Wide {n : ℕ} (e : Cb I → I) (T : Set (Fin n → Cb I)) :=
  ∀ H : Set I, H.Countable → ∃ t ∈ T, ∀ i, e (t i) ∉ H

private def Capture (e : Cb I → I) (A : Set (Cb I)) :=
  ∀ (n : ℕ) (T : Set (Fin n → Cb I)), (∀ t ∈ T, ∀ i, t i ∈ A) → Wide e T →
    ∃ B ⊆ T, B.Countable ∧ ∀ x ∈ A, ∃ t ∈ B, avoid e t x

private def Blocks (e : Cb I → I) (A : Set (Cb I)) (U : J → Set (Cb I))
    (S : Set (Cb I)) (n : ℕ) :=
  {t : Fin n → Cb I | (∀ i, t i ∈ A) ∧ Thin U {x ∈ S | avoid e t x}}

private theorem reduceBlocks (hcap : Capture e A) {U : J → Set (Cb I)}
    (n : ℕ) (S : Set (Cb I)) (hS : S ⊆ A)
    (h : ∀ x ∈ S, ∃ t ∈ Blocks e A U S n, avoid e t x) : Thin U S := by
  classical
  induction n generalizing S with
  | zero =>
    rcases S.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · exact ⟨∅, countable_empty, he ▸ empty_subset _⟩
    obtain ⟨t,ht,_⟩ := h x hx
    exact thinMono ht.2 fun y hy => ⟨hy, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let T := Blocks e A U S (n+1)
    by_cases hw : Wide e T
    · obtain ⟨B,hB,hc,hcov⟩ := hcap _ T (fun t ht => ht.1) hw
      apply thinMany hc (fun t => {x ∈ S | avoid e t x}) (fun i hi => (hB hi).2)
      intro x hx
      obtain ⟨t,ht,ha⟩ := hcov x (hS hx)
      exact ⟨t,ht,hx,ha⟩
    unfold Wide at hw
    push Not at hw
    obtain ⟨H,hH,hmeet⟩ := hw
    let S' := fun i => {x ∈ S | i ∉ onSet x ∧ ∃ t ∈ T, avoid e t x ∧ ∃ k, e (t k) = i}
    apply thinMany hH S'
    · intro i _
      refine ih (S' i) (fun x hx => hS hx.1) ?_
      rintro x ⟨hx,hxi,t,ht,ha,k,rfl⟩
      refine ⟨t ∘ k.succAbove, ⟨fun j => ht.1 _, thinMono ht.2 ?_⟩, fun j => ha _⟩
      rintro y ⟨hy,hy'⟩
      refine ⟨hy.1,fun j => ?_⟩
      rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨l,rfl⟩
      · exact hy.2.1
      · exact hy' l
    · intro x hx
      obtain ⟨t,ht,ha⟩ := h x hx
      obtain ⟨k,hk⟩ := hmeet t ht
      exact ⟨_,hk,hx,ha k,t,ht,ha,k,rfl⟩

private def Lower (A : Set (Cb I)) := ∀ x ∈ A, box (onSet x) ⊆ A

private theorem finiteBlock (hl : Lower A) (hr : ∀ x ∈ A, onSet x ⊆ e '' A)
    {U : J → Set (Cb I)} (ho : ∀ i, IsOpen (U i)) (hc : A ⊆ ⋃ i, U i)
    (x : Cb I) (hx : x ∈ A) :
    ∃ n, ∃ t ∈ Blocks e A U A n, avoid e t x := by
  classical
  let K := box (e '' A) ∩ (⋃ i, U i)ᶜ
  have hk : IsCompact K := (compactBox _).inter_right (isOpen_iUnion ho).isClosed_compl
  let P := {z : Cb I // z ∈ A ∧ e z ∉ onSet x}
  let V := fun i : P => {y : Cb I | e i.val ∈ onSet y}
  have hv : ∀ i, IsOpen (V i) := by
    intro i
    exact (isOpen_discrete ({true} : Set Bool)).preimage
      (show Continuous (fun y : Cb I => y (e i.val)) from continuous_apply _)
  have hcov : K ⊆ ⋃ i, V i := by
    rintro y ⟨hy,hno⟩
    have hbad : ¬ onSet y ⊆ onSet x := fun h => hno (hc (hl x hx h))
    obtain ⟨i,hi,hix⟩ := not_subset.mp hbad
    obtain ⟨z,hz,rfl⟩ := hy hi
    exact mem_iUnion.mpr ⟨⟨z,hz,hix⟩,hi⟩
  obtain ⟨F,hF⟩ := hk.elim_finite_subcover V hv hcov
  let r := F.equivFin.symm
  let t := fun i => (r i).val.val
  let L := box ((e '' A) \ range (e ∘ t))
  have ht : L ⊆ ⋃ i, U i := by
    intro y hy
    by_contra hbad
    have hyK : y ∈ K := ⟨fun _ hi => (hy hi).1, hbad⟩
    obtain ⟨p,hp,hpy⟩ := mem_iUnion₂.mp (hF hyK)
    obtain ⟨i,hi⟩ := r.surjective ⟨p,hp⟩
    exact (hy (show e p.val ∈ onSet y from hpy)).2 ⟨i, by simp only [Function.comp_apply,t,hi]⟩
  refine ⟨F.card,t,⟨fun i => (r i).val.property.1, ?_⟩,fun i => (r i).val.property.2⟩
  have hthin : Thin U L := (compactBox _).isLindelof.elim_countable_subcover U ho ht
  apply thinMono hthin
  rintro y ⟨hy,ha⟩ i hi
  refine ⟨hr y hy hi, ?_⟩
  rintro ⟨j,rfl⟩
  exact ha j hi

private theorem lindelofOfCapture (hl : Lower A) (hr : ∀ x ∈ A, onSet x ⊆ e '' A)
    (hcap : Capture e A) : IsLindelof A := by
  apply isLindelof_iff_countable_subcover.mpr
  intro J U ho hc
  let S := fun n => {x ∈ A | ∃ t ∈ Blocks e A U A n, avoid e t x}
  apply thinMany (countable_univ : (univ : Set ℕ).Countable) S
  · intro n _
    refine reduceBlocks hcap n (S n) (fun _ hx => hx.1) ?_
    rintro x ⟨_,t,ht,ha⟩
    exact ⟨t,⟨ht.1,thinMono ht.2 fun _ hy => ⟨hy.1.1,hy.2⟩⟩,ha⟩
  · intro x hx
    obtain ⟨n,h⟩ := finiteBlock hl hr ho hc x hx
    exact ⟨n,mem_univ _,hx,h⟩

private theorem closeCountable (F : Set I → Set I) (h : ∀ s, s.Finite → (F s).Countable) :
    ∃ B : Set I, B.Countable ∧ ∀ s : Set I, s.Finite → s ⊆ B → F s ⊆ B := by
  let step := fun B : Set I => B ∪ ⋃ s ∈ {s : Set I | s.Finite ∧ s ⊆ B}, F s
  let G : ℕ → Set I := Nat.rec ∅ (fun _ B => step B)
  have hstep (k : ℕ) : G (k+1) = step (G k) := rfl
  have hm : Monotone G := monotone_nat_of_le_succ fun k => subset_union_left
  have hc : ∀ k, (G k).Countable := by
    intro k
    induction k with
    | zero => exact countable_empty
    | succ k ih =>
      exact ih.union ((countable_ofPred_finite_subset ih).biUnion fun s hs => h s hs.1)
  refine ⟨⋃ k, G k, countable_iUnion hc, fun s hs hsub => ?_⟩
  rw [← hs.coe_toFinset] at hsub
  obtain ⟨k,hk⟩ := hm.directed_le.exists_mem_subset_of_finset_subset_biUnion hsub
  rw [hs.coe_toFinset] at hk
  refine subset_trans ?_ (subset_iUnion G (k+1))
  rw [hstep]
  exact fun _ hi => Or.inr (mem_iUnion₂.mpr ⟨s,⟨hs,hk⟩,hi⟩)

variable {n : ℕ} {T : Set (Fin n → Cb I)}

private theorem representatives (e : Cb I → I) (T : Set (Fin n → Cb I))
    (s : Set I) (hs : s.Finite) :
    ∃ B ⊆ T, B.Countable ∧
      ∀ t ∈ T, (∀ i, e (t i) ∉ s) → ∃ t' ∈ B, (∀ i, e (t' i) ∉ s) ∧
        ∀ i, ∀ j ∈ s, t' i j = t i j := by
  classical
  have := hs.to_subtype
  let pat := fun (t : Fin n → Cb I) (i : Fin n) (j : s) => t i j.val
  let R := {t ∈ T | ∀ i, e (t i) ∉ s}
  have h (p : Fin n → s → Bool) (hp : p ∈ pat '' R) : ∃ t ∈ R, pat t = p := hp
  choose! f hf hg using h
  refine ⟨f '' (pat '' R), image_subset_iff.mpr (fun _ hp => (hf _ hp).1),
    (toFinite (pat '' R)).countable.image _, ?_⟩
  intro t ht ha
  have hp : pat t ∈ pat '' R := mem_image_of_mem _ (show t ∈ R from ⟨ht,ha⟩)
  refine ⟨_, mem_image_of_mem f hp, (hf _ hp).2, fun i j hj => ?_⟩
  exact congrFun (congrFun (hg _ hp) i) ⟨j,hj⟩

private theorem patterns (ht : ∀ t ∈ T, ∀ i, t i ∈ A)
    (hc : ∀ x ∈ A, (onSet x).Countable) (hl : Lower A)
    (hw : Wide e T) :
    ∃ B ⊆ T, B.Countable ∧ ∃ z : Fin n → Cb I, (∀ i, z i ∈ A) ∧
      ∀ s : Finset I, ∃ t ∈ B, ∀ i, e (t i) ∉ s ∧ agree s (z i) (t i) := by
  classical
  choose! R hr hrc hrp using representatives e T
  let W := fun s => ⋃ t ∈ R s, ⋃ i, insert (e (t i)) (onSet (t i))
  have hcW : ∀ s, s.Finite → (W s).Countable := by
    intro s hs
    refine (hrc s hs).biUnion fun t htr => countable_iUnion fun i => ?_
    exact (hc _ (ht t (hr s hs htr) i)).insert _
  obtain ⟨C,hC,hcl⟩ := closeCountable W hcW
  let U := {s : Set I | s.Finite ∧ s ⊆ C}
  let B := ⋃ s ∈ U, R s
  have hb : B ⊆ T := iUnion₂_subset fun s hs => hr s hs.1
  have hbc : B.Countable := (countable_ofPred_finite_subset hC).biUnion fun s hs => hrc s hs.1
  obtain ⟨x,hx,havoid⟩ := hw C hC
  let z := fun (i : Fin n) (j : I) => if j ∈ C then x i j else false
  refine ⟨B,hb,hbc,z,fun i => hl _ (ht x hx i) ?_, ?_⟩
  · intro j hj
    change (if j ∈ C then x i j else false) = true at hj
    split at hj
    · exact hj
    · contradiction
  intro s
  let a := (s : Set I) ∩ C
  have ha : a.Finite := s.finite_toSet.inter_of_left _
  obtain ⟨t, htr, hav, he⟩ := hrp a ha x hx (fun i hi => havoid i hi.2)
  refine ⟨t, mem_iUnion₂.mpr ⟨a, ⟨ha,inter_subset_right⟩,htr⟩, fun i => ?_⟩
  have hs : insert (e (t i)) (onSet (t i)) ⊆ C := by
    intro j hj
    exact hcl a ha inter_subset_right (mem_iUnion₂.mpr ⟨t,htr,mem_iUnion.mpr ⟨i,hj⟩⟩)
  refine ⟨fun hi => hav i ⟨hi,hs (mem_insert _ _)⟩,fun j hj => ?_⟩
  by_cases hjc : j ∈ C
  · simpa [z,hjc] using he i j ⟨hj,hjc⟩
  · have hn : t i j ≠ true := fun h => hjc (hs (mem_insert_of_mem _ h))
    simpa [z,hjc] using Bool.eq_false_iff.mpr hn


private structure Good (e : Cb I → I) (A : Set (Cb I)) : Prop where
  cnt : ∀ x ∈ A, (onSet x).Countable
  no : ∀ x ∈ A, e x ∉ onSet x
  trans : ∀ x ∈ A, onSet x ⊆ e '' A
  lower : Lower A
  lind : IsLindelof A

private abbrev Stage (e : Cb I → I) := {A : Set (Cb I) // Good e A}

private def Bound (e : Cb I → I) (d z : Cb I) :=
  ∃ s : Finset I, ∀ y : Cb I, (onSet y).Countable → e y ∈ onSet d → agree s z y → e y ∈ s

private def Ext (a b : Stage e) := a.val ⊆ b.val ∧
  ∀ d ∈ b.val, d ∉ a.val → ∀ z ∈ a.val, Bound e d z

private theorem extTrans {a b c : Stage e} (h : Ext a b) (k : Ext b c) : Ext a c := by
  refine ⟨h.1.trans k.1, fun d hd hn z hz => ?_⟩
  by_cases hb : d ∈ b.val
  · exact h.2 _ hb hn _ hz
  · exact k.2 _ hd hb _ (h.1 hz)

private theorem chainCapture {c : Set (Stage e)} (hn : c.Nonempty)
    (dir : DirectedOn (fun a b : Stage e => a.val ⊆ b.val) c)
    (hu : A = ⋃ a ∈ c, a.val) (hcnt : ∀ x ∈ A, (onSet x).Countable) (hl : Lower A)
    (hext : ∀ a ∈ c, ∀ d ∈ A, d ∉ a.val → ∀ z ∈ a.val, Bound e d z) :
    Capture e A := by
  classical
  intro n T ht hw
  obtain ⟨B,hbt,hbc,z,hz,hpat⟩ := patterns ht hcnt hl hw
  have hm : (↑(Set.finite_range z).toFinset : Set (Cb I)) ⊆ ⋃ a ∈ c, a.val := by
    rw [Set.Finite.coe_toFinset, ← hu]
    exact range_subset_iff.mpr hz
  obtain ⟨a,ha,hza⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
    (f := fun a : Stage e => a.val) hn dir hm
  rw [Set.Finite.coe_toFinset] at hza
  let V := fun t : T => {x : Cb I | avoid e t.val x}
  have ho : ∀ t, IsOpen (V t) := by
    intro t
    have hv : V t = ⋂ i : Fin n, (fun y : Cb I => y (e (t.val i))) ⁻¹' ({true} : Set Bool)ᶜ := by
      ext x
      simp [V,avoid,onSet]
    rw [hv]
    exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (continuous_apply _)
  have hc : a.val ⊆ ⋃ t, V t := by
    intro x hx
    obtain ⟨t,hT,h⟩ := hw _ (a.property.cnt x hx)
    exact mem_iUnion.mpr ⟨⟨t,hT⟩,h⟩
  obtain ⟨s,hs,hcov⟩ := a.property.lind.elim_countable_subcover V ho hc
  refine ⟨B ∪ (Subtype.val '' s), union_subset hbt (image_subset_iff.mpr fun t _ => t.property),
    hbc.union (hs.image _), fun d hd => ?_⟩
  by_cases hd' : d ∈ a.val
  · obtain ⟨t,hts,hv⟩ := mem_iUnion₂.mp (hcov hd')
    exact ⟨_,Or.inr (mem_image_of_mem _ hts),hv⟩
  have hb : ∀ i, Bound e d (z i) := fun i => hext a ha d hd hd' _ (hza (mem_range_self _))
  unfold Bound at hb
  choose F hF using hb
  let S := Finset.univ.biUnion F
  obtain ⟨t,htB,hpat'⟩ := hpat S
  have sub (i) : F i ⊆ S := fun j hj => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hj⟩
  refine ⟨t,Or.inl htB,fun i hi => (hpat' i).1 (sub i ?_)⟩
  exact hF i (t i) (hcnt _ (ht t (hbt htB) i)) hi (fun j hj => (hpat' i).2 j (sub i hj))

private theorem chainUpper (c : Set (Stage e)) (hc : IsChain Ext c) :
    ∃ b, ∀ a ∈ c, Ext a b := by
  let U := ⋃ a ∈ c, a.val
  have sub : ∀ a ∈ c, a.val ⊆ U := fun a ha _ hx => mem_iUnion₂.mpr ⟨a,ha,hx⟩
  have hcnt : ∀ x ∈ U, (onSet x).Countable := by
    intro x hx
    obtain ⟨a,_,h⟩ := mem_iUnion₂.mp hx
    exact a.property.cnt _ h
  have hno : ∀ x ∈ U, e x ∉ onSet x := by
    intro x hx
    obtain ⟨a,_,h⟩ := mem_iUnion₂.mp hx
    exact a.property.no _ h
  have hr : ∀ x ∈ U, onSet x ⊆ e '' U := by
    intro x hx
    obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp hx
    exact (a.property.trans _ h).trans (image_mono (sub a ha))
  have hl : Lower U := by
    intro x hx
    obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp hx
    exact (a.property.lower _ h).trans (sub a ha)
  have cmp (a) (ha : a ∈ c) (b) (hb : b ∈ c) : Ext a b ∨ Ext b a := by
    by_cases h : a = b
    · subst b
      exact Or.inl ⟨Subset.rfl, fun _ hd hn => (hn hd).elim⟩
    exact hc ha hb h
  have hext : ∀ a ∈ c, ∀ d ∈ U, d ∉ a.val → ∀ z ∈ a.val, Bound e d z := by
    intro a ha d hd hn
    obtain ⟨b,hb,h⟩ := mem_iUnion₂.mp hd
    rcases cmp a ha b hb with k | k
    · exact k.2 d h hn
    · exact (hn (k.1 h)).elim
  have hu : IsLindelof U := by
    rcases c.eq_empty_or_nonempty with hem | hn
    · simp [U,hem]
    have dir : DirectedOn (fun a b : Stage e => a.val ⊆ b.val) c := by
      intro a ha b hb
      rcases cmp a ha b hb with h | h
      · exact ⟨b,hb,h.1,Subset.rfl⟩
      · exact ⟨a,ha,Subset.rfl,h.1⟩
    exact lindelofOfCapture hl hr (chainCapture hn dir rfl hcnt hl hext)
  exact ⟨⟨U,hcnt,hno,hr,hl,hu⟩,fun a ha => ⟨sub a ha,hext a ha⟩⟩

private theorem isolate {D : Set A} (hc : IsClosed D) (hd : IsDiscrete D) (z : A) :
    ∃ s : Finset I, ∀ w ∈ D, agree s z.val w.val → w = z := by
  have h : ∃ V : Set A, IsOpen V ∧ z ∈ V ∧ ∀ w ∈ D, w ∈ V → w = z := by
    by_cases hz : z ∈ D
    · obtain ⟨V,ho,hv⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd z hz
      have hmem : z ∈ V ∩ D := by rw [hv]; exact mem_singleton _
      refine ⟨V,ho,hmem.1, fun w hw hwv => ?_⟩
      have hw' : w ∈ V ∩ D := ⟨hwv,hw⟩
      rwa [hv,mem_singleton_iff] at hw'
    · exact ⟨Dᶜ,hc.isOpen_compl,hz,fun _ hw hn => (hn hw).elim⟩
  obtain ⟨V,ho,hz,hv⟩ := h
  obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨s,hs⟩ := cylinder hU (show z.val ∈ U from hz)
  exact ⟨s,fun w hw h => hv w hw (hs w.val h)⟩

private theorem extendDiscrete (hin : InjOn e {x | (onSet x).Countable}) (a : Stage e)
    (D : Set a.val) (hc : IsClosed D) (hd : IsDiscrete D) :
    ∃ b : Stage e, Ext a b ∧ box ((fun w : a.val => e w.val) '' D) ⊆ b.val := by
  classical
  let s := (fun w : a.val => e w.val) '' D
  let B := a.val ∪ box s
  let := isLindelof_iff_lindelofSpace.mp a.property.lind
  have hs : s.Countable := (hc.isLindelof.countable_of_isDiscrete hd).image _
  have hb : ∀ x ∈ B, (onSet x).Countable := by
    rintro x (hx|hx)
    · exact a.property.cnt _ hx
    · exact hs.mono hx
  have dec (y : Cb I) (hy : (onSet y).Countable) (he : e y ∈ s) :
      ∃ w ∈ D, y = w.val := by
    obtain ⟨w,hw,heq⟩ := he
    exact ⟨w,hw,hin hy (a.property.cnt _ w.property) heq.symm⟩
  have no : ∀ x ∈ B, e x ∉ onSet x := by
    intro x hx hself
    rcases hx with ho|hn
    · exact a.property.no x ho hself
    obtain ⟨w,_,rfl⟩ := dec x (hs.mono hn) (hn hself)
    exact a.property.no _ w.property hself
  have tr : ∀ x ∈ B, onSet x ⊆ e '' B := by
    rintro x (hx|hx)
    · exact (a.property.trans x hx).trans (image_mono subset_union_left)
    · intro i hi
      obtain ⟨w,_,he⟩ := hx hi
      exact ⟨w.val,Or.inl w.property,he⟩
  have hl : Lower B := by
    rintro x (hx|hx) y hy
    · exact Or.inl (a.property.lower x hx hy)
    · exact Or.inr (show onSet y ⊆ s from Subset.trans hy hx)
  refine ⟨⟨B,hb,no,tr,hl,a.property.lind.union (compactBox s).isLindelof⟩,
    ⟨subset_union_left, ?_⟩,subset_union_right⟩
  intro d hdB hn z hz
  have hds : onSet d ⊆ s := Or.resolve_left hdB hn
  obtain ⟨F,hF⟩ := isolate hc hd ⟨z,hz⟩
  refine ⟨insert (e z) F,fun y hy hy' hag => ?_⟩
  obtain ⟨w,hw,rfl⟩ := dec y hy (hds hy')
  have he := hF w hw (fun i hi => hag i (Finset.mem_insert_of_mem hi))
  rw [he]
  exact Finset.mem_insert_self _ _

private theorem obstruction (hD :
    ∀ (X : Type u) (_ : TopologicalSpace X), T3Space X → LindelofSpace X →
    ∀ N : X → Set X, (∀ x, IsOpen (N x) ∧ x ∈ N x) →
      ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ) : False := by
  classical
  obtain ⟨f,hf⟩ := coding.{u}
  obtain ⟨m,hmax⟩ := exists_maximal_of_chains_bounded (r := @Ext _ f) chainUpper extTrans
  let N := fun x : m.val => {y : m.val | f x.val ∉ onSet y.val}
  have hn : ∀ x, IsOpen (N x) ∧ x ∈ N x := by
    intro x
    refine ⟨?_,m.property.no x.val x.property⟩
    exact (isOpen_discrete ({true} : Set Bool)ᶜ).preimage
      (show Continuous (fun y : m.val => y.val (f x.val)) from
        (show Continuous (fun y : Cb (ULift.{u} (Set ℕ)) => y (f x.val)) from
          continuous_apply _).comp continuous_subtype_val)
  obtain ⟨D,hc,hd,hcov⟩ := hD m.val inferInstance inferInstance
    (isLindelof_iff_lindelofSpace.mp m.property.lind) N hn
  obtain ⟨b,hab,hb⟩ := extendDiscrete hf m D hc hd
  let s := (fun x : m.val => f x.val) '' D
  let d := fun i => decide (i ∈ s)
  have he : onSet d = s := by ext; simp [onSet,d]
  have hm : d ∈ m.val := (hmax b hab).1 (hb (show onSet d ⊆ s from he.subset))
  have hx : (⟨d,hm⟩ : m.val) ∈ ⋃ x ∈ D, N x := by rw [hcov]; exact mem_univ _
  obtain ⟨x,hxd,hxn⟩ := mem_iUnion₂.mp hx
  exact hxn (show f x.val ∈ onSet d from he.symm ▸ mem_image_of_mem _ hxd)

end D336

private theorem regularLindelofPara (X : Type*) [TopologicalSpace X]
    [T3Space X] [LindelofSpace X] : ParacompactSpace X := by
  classical
  rcases isEmpty_or_nonempty X with hx | hx
  · infer_instance
  constructor
  intro α s ho hc
  choose r hr using iUnion_eq_univ_iff.mp hc
  choose K hk hkc hks using fun x => exists_mem_nhds_isClosed_subset ((ho (r x)).mem_nhds (hr x))
  obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hk x)⟩)
  let W := fun n : ℕ => s (r (f n)) ∩ ⋂ k ∈ Iio n, (K (f k))ᶜ
  have hw : ∀ n, IsOpen (W n) := fun n => (ho _).inter
    ((finite_Iio n).isOpen_biInter fun k _ => (hkc (f k)).isOpen_compl)
  have hcov : ⋃ n, W n = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hf (mem_univ x))
    have h : ∃ k, x ∈ K (f k) := ⟨j,interior_subset hj⟩
    refine ⟨Nat.find h,hks _ (Nat.find_spec h),mem_iInter₂.mpr fun k hk' => ?_⟩
    exact Nat.find_min h hk'
  have hfin : LocallyFinite W := by
    intro x
    obtain ⟨m,hm⟩ := mem_iUnion.mp (hf (mem_univ x))
    refine ⟨K (f m),mem_interior_iff_mem_nhds.mp hm,(finite_Iic m).subset ?_⟩
    rintro n ⟨y,hy,hy'⟩
    change n ≤ m
    exact le_of_not_gt fun h : m < n => (mem_iInter₂.mp hy.2 m (mem_Iio.mpr h)) hy'
  refine ⟨range W,Subtype.val,forall_subtype_range_iff.mpr hw,?_,hfin.on_range,?_⟩
  · rwa [← sUnion_range,Subtype.range_coe,sUnion_range]
  · rintro ⟨_,n,rfl⟩
    exact ⟨r (f n),inter_subset_left⟩


theorem Conjectures.Cuts.Refutef121ac33fb29b5c39cfe092d : ¬ (by
  classical
  exact
    ∀ (X : Type*) (_ : TopologicalSpace X), T3Space X → ParacompactSpace X → (∀ N : (X) → Set (X), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set (X), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ)) := by
  intro h
  apply D336.obstruction
  intro X t h3 hl
  let := h3
  let := hl
  exact h X t h3 (regularLindelofPara X)
