import Conjectures.Cuts.Refute737b2ddb9a87a3acc86304cc.RankPatterns
 
-- SPDX-License-Identifier: Apache-2.0
-- Portions adapted from Conjectures.Cuts.Refute0bd8282f269a4891f4576fb2,
-- Copyright 2026 The Formal Conjectures Authors (Goldbach-Proofs).
-- Stages and the residual end-extension relation for finite-union ideals.
open Set Topology Filter
noncomputable section
namespace R343
universe u
variable {I : Type u} {e : Cb I → I} {A : Set (Cb I)}

structure Good (e : Cb I → I) (A : Set (Cb I)) : Prop where
  cnt : ∀ x ∈ A, (onSet x).Countable
  no : ∀ x ∈ A, e x ∉ onSet x
  trans : ∀ x ∈ A, onSet x ⊆ e '' A
  lower : Lower A
  lind : IsLindelof A
  base : A.Nonempty
  join : ∀ x ∈ A, ∀ y ∈ A, ∃ z ∈ A, onSet x ∪ onSet y ⊆ onSet z

-- Ranks are certificates, not minimal ranks; one code may have many certificates.
structure Stage (e : Cb I → I) where
  val : Set (Cb I)
  property : Good e val
  ranks : ℕ → Set (Cb I)
  cover : ∀ d, d ∈ val ↔ ∃ r, d ∈ ranks r

def Bound (e : Cb I → I) (d u z : Cb I) :=
  ∃ s : Finset I, ∀ y : Cb I, (onSet y).Countable → e y ∈ onSet d →
    e y ∉ onSet u → agree s z y → e y ∈ s

theorem boundTrans {d u v z : Cb I} (h : Bound e d u z) (k : Bound e u v z) :
    Bound e d v z := by
  classical
  obtain ⟨S,hS⟩ := h
  obtain ⟨T,hT⟩ := k
  refine ⟨S ∪ T,fun y hy hd hv hag => ?_⟩
  by_cases hu : e y ∈ onSet u
  · exact Finset.mem_union.mpr (Or.inr
      (hT _ hy hu hv (fun i hi => hag i (Finset.mem_union.mpr (Or.inr hi)))))
  · exact Finset.mem_union.mpr (Or.inl
      (hS _ hy hd hu (fun i hi => hag i (Finset.mem_union.mpr (Or.inl hi)))))

def Compress (a : Stage e) (r : ℕ) (d : Cb I) : Prop :=
  d ∈ a.ranks r ∨ ∃ j < r, ∃ u ∈ a.ranks j, ∀ z ∈ a.val, Bound e d u z

def Ext (a b : Stage e) : Prop :=
  a.val ⊆ b.val ∧ (∀ r, a.ranks r ⊆ b.ranks r) ∧ ∀ r d, d ∈ b.ranks r → Compress a r d

theorem extRefl (a : Stage e) : Ext a a :=
  ⟨Subset.rfl,fun _ => Subset.rfl,fun _ _ hd => Or.inl hd⟩

theorem extTrans {a b c : Stage e} (h : Ext a b) (k : Ext b c) : Ext a c := by
  refine ⟨h.1.trans k.1,fun r => (h.2.1 r).trans (k.2.1 r),?_⟩
  intro r d hd
  rcases k.2.2 r d hd with hd' | ⟨j,hj,u,hu,hb⟩
  · exact h.2.2 r d hd'
  rcases h.2.2 j u hu with hu' | ⟨l,hl,v,hv,hc⟩
  · exact Or.inr ⟨j,hj,u,hu',fun z hz => hb z (h.1 hz)⟩
  · exact Or.inr ⟨l,lt_trans hl hj,v,hv,fun z hz => boundTrans (hb z (h.1 hz)) (hc z hz)⟩

-- The stage subcover is also used with the codes of an entire countable
-- closed discrete set forbidden.
theorem stageCover (a : Stage e) {n : ℕ} {T : Set (Fin n → Cb I)} (hw : Wide e T)
    {s : Set I} (hs : s.Countable) :
    ∃ B ⊆ T, B.Countable ∧ ∀ x ∈ a.val, ∃ t ∈ B, avoid e t x ∧ ∀ i, e (t i) ∉ s := by
  let P := {t ∈ T | ∀ i, e (t i) ∉ s}
  let V := fun t : P => {x : Cb I | avoid e t.val x}
  have ho : ∀ t, IsOpen (V t) := by
    intro t
    have hv : V t = ⋂ i : Fin n, (fun y : Cb I => y (e (t.val i))) ⁻¹' ({true} : Set Bool)ᶜ := by
      ext x
      simp [V,avoid,onSet]
    rw [hv]
    exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (continuous_apply _)
  have hc : a.val ⊆ ⋃ t, V t := by
    intro x hx
    obtain ⟨t,hT,h⟩ := hw _ ((a.property.cnt x hx).union hs)
    exact mem_iUnion.mpr ⟨⟨t,hT,fun i hi => h i (Or.inr hi)⟩,fun i hi => h i (Or.inl hi)⟩
  obtain ⟨R,hR,hcov⟩ := a.property.lind.elim_countable_subcover V ho hc
  refine ⟨Subtype.val '' R,image_subset_iff.mpr (fun t _ => t.property.1),hR.image _,?_⟩
  intro x hx
  obtain ⟨t,ht,h⟩ := mem_iUnion₂.mp (hcov hx)
  exact ⟨_,mem_image_of_mem _ ht,h,t.property.2⟩

def below (R : ℕ → Set (Cb I)) (r : ℕ) := {d | ∃ k < r, d ∈ R k}

theorem chainLimited {c : Set (Stage e)} (hn : c.Nonempty)
    (dir : DirectedOn (fun a b : Stage e => a.val ⊆ b.val) c)
    (hu : A = ⋃ a ∈ c, a.val) (hcnt : ∀ x ∈ A, (onSet x).Countable) (hl : Lower A)
    {R : ℕ → Set (Cb I)}
    (hin : ∀ a ∈ c, ∀ k, a.ranks k ⊆ R k)
    (hext : ∀ a ∈ c, ∀ k d, d ∈ R k → Compress a k d) :
    ∀ r, Limited e A (below R r) := by
  classical
  intro r
  induction r with
  | zero =>
    intro n T ht hw
    refine ⟨∅,empty_subset _,countable_empty,?_⟩
    rintro d ⟨k,hk,_⟩
    exact (Nat.not_lt_zero k hk).elim
  | succ r ih =>
    intro n T ht hw
    obtain ⟨B,hbt,hbc,z,hz,hpat⟩ := patterns ht hcnt hl hw ih
    have hm : (↑(Set.finite_range z).toFinset : Set (Cb I)) ⊆ ⋃ a ∈ c, a.val := by
      rw [Set.Finite.coe_toFinset, ← hu]
      exact range_subset_iff.mpr hz
    obtain ⟨a,ha,hza⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
      (f := fun a : Stage e => a.val) hn dir hm
    rw [Set.Finite.coe_toFinset] at hza
    obtain ⟨P,hpt,hpc,hcov⟩ := stageCover a hw countable_empty
    refine ⟨B ∪ P,union_subset hbt hpt,hbc.union hpc,?_⟩
    rintro d ⟨k,hk,hd⟩
    rcases hext a ha k d hd with hd' | ⟨j,hj,u,hu,hb⟩
    · obtain ⟨t,htp,hv,_⟩ := hcov d ((a.cover d).mpr ⟨k,hd'⟩)
      exact ⟨t,Or.inr htp,hv⟩
    have hu' : u ∈ below R r := ⟨j,lt_of_lt_of_le hj (Nat.le_of_lt_succ hk),hin a ha j hu⟩
    have hb' : ∀ i, Bound e d u (z i) := fun i => hb _ (hza (mem_range_self _))
    unfold Bound at hb'
    choose F hF using hb'
    let S := Finset.univ.biUnion F
    obtain ⟨t,htB,hau,hpat'⟩ := hpat S u hu'
    have sub (i) : F i ⊆ S := fun j hj => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hj⟩
    refine ⟨t,Or.inl htB,fun i hi => (hpat' i).1 (sub i ?_)⟩
    exact hF i (t i) (hcnt _ (ht t (hbt htB) i)) hi (hau i)
      (fun j hj => (hpat' i).2 j (sub i hj))

theorem allRanks {R : ℕ → Set (Cb I)} (hcov : ∀ d ∈ A, ∃ r, d ∈ R r)
    (hl : ∀ r, Limited e A (below R r)) : Capture e A := by
  intro n T ht hw
  choose B hB hc h using fun r => hl r n T ht hw
  refine ⟨⋃ r, B r,iUnion_subset hB,countable_iUnion hc,?_⟩
  intro d hd
  obtain ⟨r,hr⟩ := hcov d hd
  obtain ⟨t,ht',ha⟩ := h (r+1) d ⟨r,Nat.lt_succ_self _,hr⟩
  exact ⟨t,mem_iUnion.mpr ⟨r+1,ht'⟩,ha⟩

end R343
end

