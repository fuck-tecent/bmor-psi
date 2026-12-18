import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Order.Zorn

-- SPDX-License-Identifier: Apache-2.0
-- Boolean finite-block tools adapted from Conjectures.Cuts.Refute0bd8282f269a4891f4576fb2,
-- Copyright 2026 The Formal Conjectures Authors (Goldbach-Proofs).
-- These preliminary tools use sections 2 and 3 of Tsaban, arXiv:2609.08039v4.
-- The section 4 ideal extension and its rank argument appear separately.

open Set Topology Filter
noncomputable section
namespace R343

universe u

abbrev Cb (I : Type u) := I → Bool

variable {I : Type u}

def onSet (x : Cb I) : Set I := {i | x i = true}

theorem coding :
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

def box (s : Set I) : Set (Cb I) := {x | onSet x ⊆ s}

theorem compactBox (s : Set I) : IsCompact (box s) := by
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

def agree (s : Finset I) (x y : Cb I) := ∀ i ∈ s, y i = x i

theorem cylinder {U : Set (Cb I)} {x : Cb I} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ s : Finset I, ∀ y, agree s x y → y ∈ U := by
  obtain ⟨s, v, hv, hs⟩ := isOpen_pi_iff.mp ho x hx
  refine ⟨s, fun y hy => hs ?_⟩
  intro i hi
  rw [hy i hi]
  exact (hv i hi).2

def Thin {J X : Type u} (U : J → Set X) (A : Set X) :=
  ∃ S : Set J, S.Countable ∧ A ⊆ ⋃ j ∈ S, U j

variable {J X : Type u} {U : J → Set X}

theorem thinMono {S T : Set X} (h : Thin U T) (hst : S ⊆ T) : Thin U S := by
  obtain ⟨s, hs, hu⟩ := h
  exact ⟨s, hs, hst.trans hu⟩

theorem thinMany {ι : Type*} {A : Set X} {s : Set ι} (hs : s.Countable)
    (T : ι → Set X) (h : ∀ i ∈ s, Thin U (T i)) (ha : ∀ x ∈ A, ∃ i ∈ s, x ∈ T i) :
    Thin U A := by
  unfold Thin at h
  choose! W hW hsub using h
  refine ⟨⋃ i ∈ s, W i, hs.biUnion hW, fun x hx => ?_⟩
  obtain ⟨i, hi, hxi⟩ := ha x hx
  obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hsub i hi hxi)
  exact mem_iUnion₂.mpr ⟨j, mem_iUnion₂.mpr ⟨i,hi,hj⟩, hxj⟩

variable {e : Cb I → I} {A : Set (Cb I)}

def avoid {n : ℕ} (e : Cb I → I) (t : Fin n → Cb I) (x : Cb I) :=
  ∀ i, e (t i) ∉ onSet x

def Wide {n : ℕ} (e : Cb I → I) (T : Set (Fin n → Cb I)) :=
  ∀ H : Set I, H.Countable → ∃ t ∈ T, ∀ i, e (t i) ∉ H

def Capture (e : Cb I → I) (A : Set (Cb I)) :=
  ∀ (n : ℕ) (T : Set (Fin n → Cb I)), (∀ t ∈ T, ∀ i, t i ∈ A) → Wide e T →
    ∃ B ⊆ T, B.Countable ∧ ∀ x ∈ A, ∃ t ∈ B, avoid e t x

def Blocks (e : Cb I → I) (A : Set (Cb I)) (U : J → Set (Cb I))
    (S : Set (Cb I)) (n : ℕ) :=
  {t : Fin n → Cb I | (∀ i, t i ∈ A) ∧ Thin U {x ∈ S | avoid e t x}}

theorem reduceBlocks (hcap : Capture e A) {U : J → Set (Cb I)}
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

def Lower (A : Set (Cb I)) := ∀ x ∈ A, box (onSet x) ⊆ A

theorem finiteBlock (hl : Lower A) (hr : ∀ x ∈ A, onSet x ⊆ e '' A)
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

theorem lindelofOfCapture (hl : Lower A) (hr : ∀ x ∈ A, onSet x ⊆ e '' A)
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

theorem closeCountable (F : Set I → Set I) (h : ∀ s, s.Finite → (F s).Countable) :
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

theorem isolate {D : Set A} (hc : IsClosed D) (hd : IsDiscrete D) (z : A) :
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

end R343
end

