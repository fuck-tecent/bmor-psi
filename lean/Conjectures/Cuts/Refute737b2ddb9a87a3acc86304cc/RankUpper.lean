import Conjectures.Cuts.Refute737b2ddb9a87a3acc86304cc.RankChain
 
-- SPDX-License-Identifier: Apache-2.0
-- Portions adapted from Conjectures.Cuts.Refute0bd8282f269a4891f4576fb2,
-- Copyright 2026 The Formal Conjectures Authors (Goldbach-Proofs).
-- All chains have upper bounds; this includes the empty chain.
open Set Topology Filter
noncomputable section
namespace R343
universe u
variable {I : Type u} {e : Cb I → I} {A : Set (Cb I)}

theorem emptyStage (e : Cb I → I) : Nonempty (Stage e) := by
  let x : Cb I := fun _ => false
  have h0 : onSet x = ∅ := by ext; simp [onSet,x]
  have hg : Good e {x} := by
    refine ⟨?_,?_,?_,?_,(finite_singleton _).isLindelof,singleton_nonempty _,?_⟩
    · intro z hz
      have he : z = x := hz
      subst z
      rw [h0]
      exact countable_empty
    · intro z hz
      have he : z = x := hz
      subst z
      rw [h0]
      exact notMem_empty _
    · intro z hz
      have he : z = x := hz
      subst z
      rw [h0]
      exact empty_subset _
    · intro z hz y hy
      have he : z = x := hz
      subst z
      change onSet y ⊆ onSet x at hy
      apply mem_singleton_iff.mpr
      funext i
      exact Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true (hy h))
    · intro z hz w hw
      have he : z = x := hz
      have he' : w = x := hw
      subst z w
      exact ⟨x,mem_singleton _,union_subset Subset.rfl Subset.rfl⟩
  exact ⟨⟨{x},hg,fun _ => {x},fun _ =>
    ⟨fun h => ⟨0,h⟩,fun h => h.elim fun _ hh => hh⟩⟩⟩

theorem chainUpper (c : Set (Stage e)) (hc : IsChain Ext c) :
    ∃ b, ∀ a ∈ c, Ext a b := by
  rcases c.eq_empty_or_nonempty with hem | hn
  · obtain ⟨b⟩ := emptyStage e
    exact ⟨b,by simp [hem]⟩
  let U := ⋃ a ∈ c, a.val
  let R := fun k => ⋃ a ∈ c, a.ranks k
  have sub : ∀ a ∈ c, a.val ⊆ U := fun a ha _ hx => mem_iUnion₂.mpr ⟨a,ha,hx⟩
  have hin : ∀ a ∈ c, ∀ k, a.ranks k ⊆ R k :=
    fun a ha k _ hx => mem_iUnion₂.mpr ⟨a,ha,hx⟩
  have hcov : ∀ d, d ∈ U ↔ ∃ r, d ∈ R r := by
    intro d
    constructor
    · intro hd
      obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp hd
      obtain ⟨r,hr⟩ := (a.cover d).mp h
      exact ⟨r,hin a ha r hr⟩
    · rintro ⟨r,hr⟩
      obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp hr
      exact sub a ha ((a.cover d).mpr ⟨r,h⟩)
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
      exact Or.inl (extRefl _)
    exact hc ha hb h
  have hext : ∀ a ∈ c, ∀ k d, d ∈ R k → Compress a k d := by
    intro a ha k d hd
    obtain ⟨b,hb,h⟩ := mem_iUnion₂.mp hd
    rcases cmp a ha b hb with h' | h'
    · exact h'.2.2 k d h
    · exact Or.inl (h'.2.1 k h)
  have dir : DirectedOn (fun a b : Stage e => a.val ⊆ b.val) c := by
    intro a ha b hb
    rcases cmp a ha b hb with h | h
    · exact ⟨b,hb,h.1,Subset.rfl⟩
    · exact ⟨a,ha,Subset.rfl,h.1⟩
  have hu : IsLindelof U :=
    lindelofOfCapture hl hr (allRanks (fun d => (hcov d).mp)
      (chainLimited hn dir rfl hcnt hl hin hext))
  have hbase : U.Nonempty := by
    obtain ⟨a,ha⟩ := hn
    exact a.property.base.mono (sub a ha)
  have hjoin : ∀ x ∈ U, ∀ y ∈ U, ∃ z ∈ U, onSet x ∪ onSet y ⊆ onSet z := by
    intro x hx y hy
    obtain ⟨a,ha,hx'⟩ := mem_iUnion₂.mp hx
    obtain ⟨b,hb,hy'⟩ := mem_iUnion₂.mp hy
    obtain ⟨g,hg,hag,hbg⟩ := dir a ha b hb
    obtain ⟨z,hz,hsub⟩ := g.property.join x (hag hx') y (hbg hy')
    exact ⟨z,sub g hg hz,hsub⟩
  exact ⟨⟨U,⟨hcnt,hno,hr,hl,hu,hbase,hjoin⟩,R,hcov⟩,
    fun a ha => ⟨sub a ha,hin a ha,hext a ha⟩⟩

end R343
end

