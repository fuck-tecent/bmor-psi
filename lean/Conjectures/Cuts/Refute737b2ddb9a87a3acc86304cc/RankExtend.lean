import Conjectures.Cuts.Refute737b2ddb9a87a3acc86304cc.RankUpper
 
-- SPDX-License-Identifier: Apache-2.0
-- Portions adapted from Conjectures.Cuts.Refute0bd8282f269a4891f4576fb2,
-- Copyright 2026 The Formal Conjectures Authors (Goldbach-Proofs).
-- An ideal extension by one whole closed discrete set and maximality.
open Set Topology Filter
noncomputable section
namespace R343
universe u
variable {I : Type u} {e : Cb I → I} {A : Set (Cb I)}

theorem extendDiscrete (hin : InjOn e {x | (onSet x).Countable}) (a : Stage e)
    (D : Set a.val) (hc : IsClosed D) (hd : IsDiscrete D) :
    ∃ b : Stage e, Ext a b ∧ box ((fun w : a.val => e w.val) '' D) ⊆ b.val := by
  classical
  let s := (fun w : a.val => e w.val) '' D
  let B := {d | ∃ u ∈ a.val, onSet d ⊆ onSet u ∪ s}
  let R := fun r : ℕ => {d | d ∈ a.ranks r ∨
    ∃ j < r, ∃ u ∈ a.ranks j, onSet d ⊆ onSet u ∪ s}
  letI := isLindelof_iff_lindelofSpace.mp a.property.lind
  have hs : s.Countable := (hc.isLindelof.countable_of_isDiscrete hd).image _
  have inc : a.val ⊆ B := fun d hd => ⟨d,hd,subset_union_left⟩
  have hbox : box s ⊆ B := by
    obtain ⟨u,hu⟩ := a.property.base
    intro d hd
    exact ⟨u,hu,Subset.trans hd subset_union_right⟩
  have hcov : ∀ d, d ∈ B ↔ ∃ r, d ∈ R r := by
    intro d
    constructor
    · rintro ⟨u,hu,h⟩
      obtain ⟨r,hr⟩ := (a.cover u).mp hu
      exact ⟨r+1,Or.inr ⟨r,Nat.lt_succ_self _,u,hr,h⟩⟩
    · rintro ⟨r,h | ⟨j,_,u,hu,h⟩⟩
      · exact inc ((a.cover d).mpr ⟨r,h⟩)
      · exact ⟨u,(a.cover u).mpr ⟨j,hu⟩,h⟩
  have hb : ∀ x ∈ B, (onSet x).Countable := by
    rintro x ⟨u,hu,h⟩
    exact ((a.property.cnt _ hu).union hs).mono h
  have dec (y : Cb I) (hy : (onSet y).Countable) (he : e y ∈ s) :
      ∃ w ∈ D, y = w.val := by
    obtain ⟨w,hw,heq⟩ := he
    exact ⟨w,hw,hin hy (a.property.cnt _ w.property) heq.symm⟩
  have old : ∀ x ∈ B, onSet x ⊆ e '' a.val := by
    rintro x ⟨u,hu,h⟩
    refine h.trans (union_subset (a.property.trans u hu) ?_)
    rintro _ ⟨w,_,rfl⟩
    exact ⟨w.val,w.property,rfl⟩
  have no : ∀ x ∈ B, e x ∉ onSet x := by
    intro x hx hself
    obtain ⟨u,hu,he⟩ := old x hx hself
    have hux : u = x := hin (a.property.cnt _ hu) (hb _ hx) he
    subst u
    exact a.property.no x hu hself
  have tr : ∀ x ∈ B, onSet x ⊆ e '' B :=
    fun x hx => (old x hx).trans (image_mono inc)
  have hl : Lower B := by
    rintro x ⟨u,hu,h⟩ y hy
    exact ⟨u,hu,Subset.trans hy h⟩
  have hj : ∀ x ∈ B, ∀ y ∈ B, ∃ z ∈ B, onSet x ∪ onSet y ⊆ onSet z := by
    rintro x ⟨u,hu,hx⟩ y ⟨v,hv,hy⟩
    obtain ⟨w,hw,h⟩ := a.property.join u hu v hv
    let z := fun i => decide (i ∈ onSet x ∪ onSet y)
    have he : onSet z = onSet x ∪ onSet y := by ext; simp [onSet,z]
    refine ⟨z,⟨w,hw,?_⟩,he.symm.subset⟩
    rw [he]
    have hu' : onSet u ⊆ onSet w := subset_union_left.trans h
    have hv' : onSet v ⊆ onSet w := subset_union_right.trans h
    exact union_subset (hx.trans (union_subset_union hu' Subset.rfl))
      (hy.trans (union_subset_union hv' Subset.rfl))
  have hcap : Capture e B := by
    intro n T _ hw
    obtain ⟨P,hp,hpc,hcov'⟩ := stageCover a hw hs
    refine ⟨P,hp,hpc,?_⟩
    rintro x ⟨u,hu,h⟩
    obtain ⟨t,ht,ha,havoid⟩ := hcov' u hu
    exact ⟨t,ht,fun i hi => (h hi).elim (ha i) (havoid i)⟩
  have hg : Good e B :=
    ⟨hb,no,tr,hl,lindelofOfCapture hl tr hcap,a.property.base.mono inc,hj⟩
  refine ⟨⟨B,hg,R,hcov⟩,⟨inc,fun _ _ h => Or.inl h,?_⟩,hbox⟩
  intro r d hdB
  change d ∈ R r at hdB
  rcases hdB with h | ⟨j,hj',u,hu,h⟩
  · exact Or.inl h
  refine Or.inr ⟨j,hj',u,hu,?_⟩
  intro z hz
  obtain ⟨F,hF⟩ := isolate hc hd ⟨z,hz⟩
  refine ⟨insert (e z) F,fun y hy hy' hnot hag => ?_⟩
  obtain ⟨w,hw,rfl⟩ := dec y hy ((h hy').resolve_left hnot)
  have he := hF w hw (fun i hi => hag i (Finset.mem_insert_of_mem hi))
  rw [he]
  exact Finset.mem_insert_self _ _

theorem maximalStage (hin : InjOn e {x | (onSet x).Countable}) :
    ∃ m : Stage e, ∀ D : Set m.val, IsClosed D → IsDiscrete D →
      ∃ d ∈ m.val, onSet d = (fun x : m.val => e x.val) '' D := by
  classical
  obtain ⟨m,hmax⟩ := exists_maximal_of_chains_bounded (r := @Ext _ e) chainUpper extTrans
  refine ⟨m,?_⟩
  intro D hc hd
  obtain ⟨b,hab,hb⟩ := extendDiscrete hin m D hc hd
  let s := (fun x : m.val => e x.val) '' D
  let d := fun i => decide (i ∈ s)
  have he : onSet d = s := by ext; simp [onSet,d]
  exact ⟨d,(hmax b hab).1 (hb (show onSet d ⊆ s from he.subset)),he⟩

end R343
end

