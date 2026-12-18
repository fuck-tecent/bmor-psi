import Conjectures.Cuts.Refute737b2ddb9a87a3acc86304cc.RankExtend
import Conjectures.Cuts.Refute737b2ddb9a87a3acc86304cc.Indicators

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 The Formal Conjectures Authors. Statement adapted by Goldbach
-- from Open Problems in Topology II, Chapter 13, problem 343.
-- Boaz Tsaban, A solution of the D-space Problem, arXiv:2609.08039v4,
-- Theorem 4.1. Our construction uses ranked ideal extensions.
-- Some Boolean tools adapted from Conjectures.Cuts.Refute0bd8282f269a4891f4576fb2.

open Set Topology Filter
noncomputable section
namespace R343

universe u
variable {I : Type u} {e : Cb I → I}

theorem idealRecipe (hin : InjOn e {x | (onSet x).Countable}) (m : Stage e)
    (hmax : ∀ D : Set m.val, IsClosed D → IsDiscrete D →
      ∃ d ∈ m.val, onSet d = (fun x : m.val => e x.val) '' D) :
    Nonempty (B343.Recipe m.val) := by
  classical
  let f : m.val → I := fun w => e w.val
  have hf : Function.Injective f := fun x y h =>
    Subtype.ext (hin (m.property.cnt _ x.property) (m.property.cnt _ y.property) h)
  let supp : m.val → Set m.val := fun y => f ⁻¹' onSet y.val
  have image (y : m.val) : f '' supp y = onSet y.val := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := m.property.trans _ y.property hi
      exact ⟨⟨x,hx⟩,hi,rfl⟩
  have inj : Function.Injective supp := by
    intro x y he
    have h : onSet x.val = onSet y.val := by rw [← image x,he,image y]
    apply Subtype.ext
    funext i
    exact Bool.eq_iff_iff.mpr (Set.ext_iff.mp h i)
  have cnt : ∀ x, (supp x).Countable :=
    fun x => (m.property.cnt x.val x.property).preimage hf
  have self : ∀ x, x ∉ supp x := fun x => m.property.no _ x.property
  have coord : ∀ i, IsClopen {x | i ∈ supp x} := by
    intro i
    have hc : Continuous (fun y : m.val => y.val (f i)) :=
      (show Continuous (fun y : Cb I => y (f i)) from
        continuous_apply _).comp continuous_subtype_val
    exact ⟨(isClosed_discrete ({true} : Set Bool)).preimage hc,
      (isOpen_discrete ({true} : Set Bool)).preimage hc⟩
  have down : ∀ x s, s ⊆ supp x → ∃ y, supp y = s := by
    intro x s h
    let d := fun i => decide (i ∈ f '' s)
    have he : onSet d = f '' s := by ext; simp [onSet,d]
    have hb : d ∈ box (onSet x.val) := by
      change onSet d ⊆ onSet x.val
      rw [he,← image x]
      exact image_mono h
    have hm := m.property.lower _ x.property hb
    refine ⟨⟨d,hm⟩,?_⟩
    change f ⁻¹' onSet d = s
    rw [he]
    exact Set.preimage_image_eq _ hf
  have join : ∀ x y, ∃ z, supp x ∪ supp y ⊆ supp z := by
    intro x y
    obtain ⟨z,hz,h⟩ := m.property.join _ x.property _ y.property
    refine ⟨⟨z,hz⟩,?_⟩
    intro i hi
    exact h hi
  have absorb : ∀ D : Set m.val, IsClosed D → IsDiscrete D → ∃ y, D ⊆ supp y := by
    intro D hc hd
    obtain ⟨d,hm,he⟩ := hmax D hc hd
    refine ⟨⟨d,hm⟩,?_⟩
    intro x hx
    change e x.val ∈ onSet d
    rw [he]
    exact mem_image_of_mem _ hx
  exact ⟨⟨supp,inj,cnt,self,coord,down,join,absorb⟩⟩

theorem obstruction (hD :
    ∀ (X : Type u) (_ : TopologicalSpace X), T35Space X →
          LindelofSpace {f : X → ℝ // Continuous f} → (∀ N : ({f : X → ℝ // Continuous f}) → Set ({f : X → ℝ // Continuous f}), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set ({f : X → ℝ // Continuous f}), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ)) : False := by
  classical
  obtain ⟨f,hf⟩ := coding.{u}
  obtain ⟨m,hm⟩ := maximalStage hf
  letI : LindelofSpace m.val := isLindelof_iff_lindelofSpace.mp m.property.lind
  obtain ⟨M⟩ := idealRecipe hf m hm
  exact M.noD (hD (B343.Recipe.Ground M) inferInstance inferInstance M.cp_lindelof)

end R343
end

theorem Conjectures.Cuts.Refute737b2ddb9a87a3acc86304cc : ¬ (by
  classical
  exact
    ∀ (X : Type*) (_ : TopologicalSpace X), T35Space X →
          LindelofSpace {f : X → ℝ // Continuous f} → (∀ N : ({f : X → ℝ // Continuous f}) → Set ({f : X → ℝ // Continuous f}), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set ({f : X → ℝ // Continuous f}), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ)) := by
  intro hD
  exact R343.obstruction hD


