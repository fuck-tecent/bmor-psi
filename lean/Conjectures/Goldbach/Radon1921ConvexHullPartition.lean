import Mathlib.Analysis.Convex.Radon
import Mathlib.Basic.Real.Basic

theorem Conjectures.Goldbach.Radon1921ConvexHullPartition : (letI := Classical.propDecidable;
∀ (d : ℕ) (x : Fin (d + 2) → (Fin d → ℝ)),
  ∃ (I J : Finset (Fin (d + 2))),
    I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧
    (convexHull ℝ (x '' (I : Set (Fin (d + 2)))) ∩
     convexHull ℝ (x '' (J : Set (Fin (d + 2))))).Nonempty) := by
  classical
  intro d x
  have h_ind : ¬ AffineIndependent ℝ x := by
    rw [← finrank_vectorSpan_le_iff_not_affineIndependent ℝ x (n := d) (Fintype.card_fin (d + 2))]
    exact (Submodule.finrank_le (vectorSpan ℝ (Set.range x))).trans_eq (Module.finrank_fin_fun ℝ)
  obtain ⟨S, p, hpS, hpSc⟩ := Convex.radon_partition h_ind
  let I : Finset (Fin (d + 2)) := Finset.univ.filter (· ∈ S)
  let J : Finset (Fin (d + 2)) := Finset.univ.filter (· ∉ S)
  have hI_coe : (I : Set (Fin (d + 2))) = S := by
    ext i
    simp [I]
  have hJ_coe : (J : Set (Fin (d + 2))) = Sᶜ := by
    ext i
    simp [J]
  have hI_ne : I.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [← hI_coe, h, Finset.coe_empty, Set.image_empty, convexHull_empty] at hpS
    exact hpS
  have hJ_ne : J.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [← hJ_coe, h, Finset.coe_empty, Set.image_empty, convexHull_empty] at hpSc
    exact hpSc
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro i hiI hiJ
    exact (Finset.mem_filter.mp hiJ).2 (Finset.mem_filter.mp hiI).2
  exact ⟨I, J, hI_ne, hJ_ne, hdisj, p, hI_coe.symm ▸ hpS, hJ_coe.symm ▸ hpSc⟩
