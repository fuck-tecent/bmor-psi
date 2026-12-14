import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

theorem Conjectures.Tfc.V2M2 : (by
    classical
    exact
      let C := ContinuousMap (Set.Icc (-1 : ℝ) 1) ℝ
      ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
        (i : A →L[ℝ] C) (T : A →L[ℝ] A) (D : C ≃L[ℝ] C) (K : C →L[ℝ] C),
        let S : C →L[ℝ] C := ContinuousLinearMap.id ℝ C - K
        let L : C →L[ℝ] C := D.toContinuousLinearMap.comp S
        IsCompactOperator K → DenseRange i → Function.Surjective T →
        (∀ a, L (i a) = i (T a)) →
        (∀ k : C →L[ℝ] C, IsCompactOperator k →
          let s := (ContinuousLinearMap.id ℝ C - k).toLinearMap
          IsClosed (Set.range s) ∧ FiniteDimensional ℝ s.ker ∧
            FiniteDimensional ℝ (C ⧸ s.range) ∧
            Module.finrank ℝ s.ker = Module.finrank ℝ (C ⧸ s.range)) →
        ∃ U : C ≃L[ℝ] C, ∀ x, U x = L x) := by
  intro C A _ _ i T D K S L hK hi_dense hT_surj hcomm hFred
  obtain ⟨hS_closed, hker_fd, hcoker_fd, hrank_eq⟩ := hFred K hK
  have hL_closed : IsClosed (Set.range L) := by
    have hrange : Set.range L = D '' (Set.range (S.toLinearMap)) := by
      ext y
      simp only [Set.mem_range, Set.mem_image, L, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_coe]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨S x, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
    rw [hrange]
    exact D.toHomeomorph.isClosed_image.mpr hS_closed
  have hi_sub_L : Set.range i ⊆ Set.range L := by
    rintro y ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := hT_surj a
    exact ⟨i b, hcomm b⟩
  have hL_surj : Function.Surjective L := by
    intro y
    have hcl : Set.univ ⊆ Set.range L := by
      rw [← hi_dense.closure_eq]
      exact closure_minimal hi_sub_L hL_closed
    exact hcl (Set.mem_univ y)
  have hS_surj : Function.Surjective S := by
    intro z
    obtain ⟨x, hx⟩ := hL_surj (D z)
    refine ⟨x, D.injective ?_⟩
    simpa [L] using hx
  have hS_range_top : S.toLinearMap.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact hS_surj
  have hcoker_sub : Subsingleton (C ⧸ S.toLinearMap.range) := by
    rw [hS_range_top]
    infer_instance
  have hcoker_rank : Module.finrank ℝ (C ⧸ S.toLinearMap.range) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hker_rank : Module.finrank ℝ S.toLinearMap.ker = 0 := by
    simpa [S] using hrank_eq.trans hcoker_rank
  have hker_sub : Subsingleton S.toLinearMap.ker := by
    have : FiniteDimensional ℝ S.toLinearMap.ker := hker_fd
    exact Module.finrank_zero_iff.mp hker_rank
  have hS_inj : Function.Injective S := by
    intro x y hxy
    have hmem : x - y ∈ S.toLinearMap.ker := by
      rw [LinearMap.mem_ker]
      change S (x - y) = 0
      rw [map_sub, hxy, sub_self]
    have h0 : (⟨x - y, hmem⟩ : S.toLinearMap.ker) = 0 := Subsingleton.elim _ _
    exact sub_eq_zero.mp (congrArg Subtype.val h0)
  have hL_inj : Function.Injective L := D.injective.comp hS_inj
  refine ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL_inj)
    (LinearMap.range_eq_top.mpr hL_surj), fun x => rfl⟩
