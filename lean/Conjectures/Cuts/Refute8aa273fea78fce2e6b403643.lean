import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 The Formal Conjectures Authors. Statement adapted by Goldbach
-- from Open Problems in Topology II, Chapter 15, problem 358.
-- Counterexample on `X = ℝ` with `n = 0` using the binder shadowing of `n` in the RHS of `↔`.

open Set Topology

private def indLT_aux : ℕ → (X : Type) → [TopologicalSpace X] → Prop := fun n =>
  Nat.rec (motive := fun _ => (X : Type) → [TopologicalSpace X] → Prop)
    (fun X [TopologicalSpace X] => IsEmpty X)
    (fun _ prev X [TopologicalSpace X] => ∀ F U : Set X, IsClosed F → IsOpen U → F ⊆ U →
      ∃ V : Set X, IsOpen V ∧ F ⊆ V ∧ closure V ⊆ U ∧ prev (frontier V)) n

private lemma indLT_aux_of_isEmpty :
    ∀ (m : ℕ) (Y : Type) [TopologicalSpace Y], IsEmpty Y → indLT_aux m Y
  | 0, _, _, hY => hY
  | m + 1, Y, _, hY => by
      intro F U _ _ _
      refine ⟨∅, isOpen_empty, ?_, ?_, ?_⟩
      · intro x _; exact hY.false x
      · rw [closure_empty]; exact empty_subset U
      · apply indLT_aux_of_isEmpty m
        rw [frontier_empty]
        infer_instance

private lemma indLT_aux_succ_of_discrete (m : ℕ) (Y : Type) [TopologicalSpace Y]
    [DiscreteTopology Y] : indLT_aux (m + 1) Y := by
  intro F U hF _ hFU
  refine ⟨F, isOpen_discrete F, Subset.rfl, ?_, ?_⟩
  · rw [hF.closure_eq]; exact hFU
  · apply indLT_aux_of_isEmpty m
    have hfr : frontier F = ∅ := by
      rw [frontier, hF.closure_eq, (isOpen_discrete F).interior_eq, sdiff_self]
    rw [hfr]
    infer_instance

private lemma frontier_Ioo_subset_pair (a b : ℝ) : frontier (Ioo a b) ⊆ ({a, b} : Set ℝ) := by
  by_cases hab : a < b
  · rw [frontier_Ioo hab]
  · rw [Ioo_eq_empty hab, frontier_empty]
    exact empty_subset _

theorem Conjectures.Cuts.Refute8aa273fea78fce2e6b403643 : ¬ (by
  classical
  exact
    let indLT : ℕ → (X : Type) → [TopologicalSpace X] → Prop := fun n =>
      Nat.rec (motive := fun _ => (X : Type) → [TopologicalSpace X] → Prop)
        (fun X [TopologicalSpace X] => IsEmpty X)
        (fun _ prev X [TopologicalSpace X] => ∀ F U : Set X, IsClosed F → IsOpen U → F ⊆ U →
          ∃ V : Set X, IsOpen V ∧ F ⊆ V ∧ closure V ⊆ U ∧ prev (frontier V)) n
    ∀ (X : Type) (_ : TopologicalSpace X), (T3Space X ∧ (∃ B : ℕ → Set (Set X), TopologicalSpace.IsTopologicalBasis (⋃ n, B n) ∧
        (∀ n, ∀ F ⊆ B n, closure (⋃₀ F) = ⋃ U ∈ F, closure U) ∧
        ∀ n, ∀ U ∈ B n, True)) → ∀ n : ℕ,
          (indLT (n + 1) X ↔ (∃ B : ℕ → Set (Set X), TopologicalSpace.IsTopologicalBasis (⋃ n, B n) ∧
        (∀ n, ∀ F ⊆ B n, closure (⋃₀ F) = ⋃ U ∈ F, closure U) ∧
        ∀ n, ∀ U ∈ B n, indLT n (frontier U)))) := by
  intro h
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
  let B : ℕ → Set (Set ℝ)
    | 0 => ∅
    | k + 1 => {Ioo ((e k).1 : ℝ) ((e k).2 : ℝ)}
  have hB_basis : TopologicalSpace.IsTopologicalBasis (⋃ n, B n) := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · intro U hU
      rcases mem_iUnion.mp hU with ⟨n, hn⟩
      cases n with
      | zero => exact hn.elim
      | succ k =>
          rcases mem_singleton_iff.mp hn with rfl
          exact isOpen_Ioo
    · intro x s hx hs
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs x hx
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - ε < x by linarith)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x < x + ε by linarith)
      obtain ⟨k, hk⟩ := he (a, b)
      refine ⟨Ioo ((e k).1 : ℝ) ((e k).2 : ℝ), ?_, ?_, ?_⟩
      · exact mem_iUnion.mpr ⟨k + 1, mem_singleton _⟩
      · rw [hk]; exact ⟨ha2, hb1⟩
      · rw [hk]
        intro y hy
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hB_cp : ∀ n, ∀ F ⊆ B n, closure (⋃₀ F) = ⋃ U ∈ F, closure U := by
    intro n F hF
    cases n with
    | zero =>
        have hFe : F = ∅ := subset_empty_iff.mp hF
        subst hFe
        simp
    | succ k =>
        rcases subset_singleton_iff_eq.mp hF with rfl | rfl
        · simp
        · simp
  have hB_ind : ∀ n, ∀ U ∈ B n, indLT_aux n (frontier U) := by
    intro n U hU
    cases n with
    | zero => exact hU.elim
    | succ k =>
        rcases mem_singleton_iff.mp hU with rfl
        have hfin : (frontier (Ioo ((e k).1 : ℝ) ((e k).2 : ℝ))).Finite :=
          (toFinite ({((e k).1 : ℝ), ((e k).2 : ℝ)} : Set ℝ)).subset
            (frontier_Ioo_subset_pair _ _)
        have : Finite (frontier (Ioo ((e k).1 : ℝ) ((e k).2 : ℝ))) := hfin.to_subtype
        exact indLT_aux_succ_of_discrete k _
  have h1 : indLT_aux 1 ℝ :=
    (h ℝ inferInstance ⟨inferInstance, B, hB_basis, hB_cp, fun _ _ _ => trivial⟩ 0).mpr
      ⟨B, hB_basis, hB_cp, hB_ind⟩
  have hsub : ({(0 : ℝ)} : Set ℝ) ⊆ Ioo (-1 : ℝ) 1 := by
    intro x hx
    rcases mem_singleton_iff.mp hx with rfl
    constructor <;> norm_num
  obtain ⟨V, hVopen, h0V, hclV, hfrEmpty⟩ := h1 {0} (Ioo (-1 : ℝ) 1) isClosed_singleton isOpen_Ioo hsub
  have hVclosed : IsClosed V := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    by_contra hxV
    have hmem : x ∈ frontier V := ⟨hx, by rwa [hVopen.interior_eq]⟩
    exact hfrEmpty.false ⟨x, hmem⟩
  rcases isClopen_iff.mp ⟨hVclosed, hVopen⟩ with rfl | rfl
  · exact h0V (mem_singleton (0 : ℝ))
  · have h2 : (2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := hclV (by simp)
    linarith [h2.2]
