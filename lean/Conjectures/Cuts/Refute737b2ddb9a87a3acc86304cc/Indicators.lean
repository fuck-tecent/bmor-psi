import Conjectures.Cuts.Refute737b2ddb9a87a3acc86304cc.Ground

-- SPDX-License-Identifier: Apache-2.0
-- Closed indicators in the pointwise real function space on the filter domain.
-- Adaptation of the diagonal neighborhood argument of B. Tsaban,
-- A solution of the D-space Problem, arXiv:2609.08039v4, Lemma 2.1.

open Set Topology Filter
open scoped Classical
noncomputable section
namespace B343.Recipe

universe u
variable {I : Type u} [TopologicalSpace I] [T1Space I] (M : Recipe I)
open Ground

def bit (x : I) : Ground M → ℝ
  | apex => 0
  | pt i => if i ∈ M.supp x then 1 else 0

theorem bit_cont (x : I) : Continuous (M.bit x) := by
  apply (M.cont_iff _).mpr
  intro δ hδ
  refine ⟨x,?_⟩
  intro i hi
  by_contra h
  change δ ≤ |M.bit x (pt i) - M.bit x apex| at hi
  simp only [bit, if_neg h, sub_zero, abs_zero] at hi
  exact hδ.not_ge hi

def code (x : I) : M.Cp := ⟨M.bit x,M.bit_cont x⟩

theorem code_cont : Continuous M.code := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  cases a with
  | apex => exact continuous_const
  | pt i =>
    change Continuous (fun x => if i ∈ M.supp x then (1:ℝ) else 0)
    let S : Set I := {x | i ∈ M.supp x}
    have he : (fun x => if i ∈ M.supp x then (1:ℝ) else 0) =
        S.indicator (fun _ => (1:ℝ)) := by
      funext x
      by_cases hx : i ∈ M.supp x
      · simp [S, hx]
      · simp [S, hx]
    rw [he]
    exact (M.coord i).continuous_indicator continuous_const

theorem code_inj : Function.Injective M.code := by
  intro x y he
  apply M.inj
  ext i
  have h := congrArg (fun f : M.Cp => f.val (pt i)) he
  change (if i ∈ M.supp x then (1:ℝ) else 0) = (if i ∈ M.supp y then 1 else 0) at h
  by_cases hx : i ∈ M.supp x <;> by_cases hy : i ∈ M.supp y <;> simp_all

theorem code_closed : IsClosed (range M.code) := by
  let ev : Ground M → M.Cp → ℝ := fun i f => f.val i
  have he : ∀ i, Continuous (ev i) := fun i => (continuous_apply i).comp continuous_subtype_val
  have hr : range M.code =
      (ev apex ⁻¹' {0}) ∩ ⋂ i : I, (ev (pt i) ⁻¹' ({0,1} : Set ℝ)) := by
    ext f
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨rfl,mem_iInter.mpr (fun i => ?_)⟩
      change (if i ∈ M.supp x then (1:ℝ) else 0) ∈ ({0,1} : Set ℝ)
      split <;> simp
    rintro ⟨ha,hb⟩
    change f.val apex = 0 at ha
    let s : Set I := {i | f.val (pt i) = 1}
    have hs : M.Small s := by
      refine M.mono ?_ ((M.cont_iff f.val).mp f.property 1 zero_lt_one)
      intro i hi
      change f.val (pt i) = 1 at hi
      change (1:ℝ) ≤ |f.val (pt i) - f.val apex|
      rw [hi,ha,sub_zero,abs_one]
    obtain ⟨x,hx⟩ := hs
    obtain ⟨y,hy⟩ := M.down x s hx
    refine ⟨y,Subtype.ext ?_⟩
    funext a
    cases a with
    | apex => exact ha.symm
    | pt i =>
      have hi : f.val (pt i) ∈ ({0,1} : Set ℝ) := mem_iInter.mp hb i
      change (if i ∈ M.supp y then (1:ℝ) else 0) = f.val (pt i)
      rw [hy]
      rcases mem_insert_iff.mp hi with hz|hz
      · simp [s,hz]
      · have hone : f.val (pt i) = 1 := hz
        simp [s,hone]
  rw [hr]
  exact (isClosed_singleton.preimage (he _)).inter
    (isClosed_iInter fun i =>
      ((finite_singleton (1:ℝ)).insert (0:ℝ)).isClosed.preimage (he (pt i)))

theorem noD :
    ¬ (∀ N : M.Cp → Set M.Cp, (∀ x, IsOpen (N x) ∧ x ∈ N x) →
       ∃ D : Set M.Cp, IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = univ) := by
  intro hD
  let V (i : I) := {g : M.Cp | g.val (pt i) ≠ 1}
  let N := fun f : M.Cp => (range M.code)ᶜ ∪ ⋃ i ∈ {x | M.code x = f}, V i
  have ho : ∀ i, IsOpen (V i) := by
    intro i
    have h : Continuous (fun g : M.Cp => g.val (pt i)) :=
      (continuous_apply _).comp continuous_subtype_val
    exact (isClosed_singleton.preimage h).isOpen_compl
  have hn : ∀ f, IsOpen (N f) ∧ f ∈ N f := by
    intro f
    refine ⟨M.code_closed.isOpen_compl.union (isOpen_biUnion fun i _ => ho i),?_⟩
    by_cases h : f ∈ range M.code
    · obtain ⟨i,rfl⟩ := h
      refine Or.inr (mem_iUnion₂.mpr ⟨i,rfl,?_⟩)
      change (if i ∈ M.supp i then (1:ℝ) else 0) ≠ 1
      simp [M.self i]
    · exact Or.inl h
  obtain ⟨D,hc,hd,hcov⟩ := hD N hn
  obtain ⟨x,hx⟩ := M.absorb (M.code ⁻¹' D) (hc.preimage M.code_cont)
    (hd.preimage M.code_cont.continuousOn M.code_inj)
  have hit : M.code x ∈ ⋃ f ∈ D, N f := by rw [hcov]; exact mem_univ _
  obtain ⟨f,hf,hnf⟩ := mem_iUnion₂.mp hit
  rcases hnf with hbad | h
  · exact hbad (mem_range_self _)
  obtain ⟨i,hi,hnot⟩ := mem_iUnion₂.mp h
  change M.code i = f at hi
  subst f
  have hi' : i ∈ M.supp x := hx hf
  apply hnot
  change (if i ∈ M.supp x then (1:ℝ) else 0) = 1
  exact if_pos hi'

end B343.Recipe
end

