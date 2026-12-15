import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

theorem Conjectures.TriangleLogSaving.B04a : (∀ (ι : Type) [Fintype ι] [DecidableEq ι]
  (P : Finset ι → ℝ) (K : Matrix ι ι ℝ) (g : ι → ℝ),
  (∀ A : Finset ι, 0 ≤ P A) →
  (∑ A : Finset ι, P A = 1) →
  (∀ B : Finset ι,
    (∑ A ∈ Finset.univ.filter (fun A : Finset ι => B ⊆ A), P A) =
      (K.submatrix (fun i : B => (i : ι)) (fun i : B => (i : ι))).det) →
  (∑ A : Finset ι, P A * ∏ i ∈ A, (1 + g i)) =
    (1 + Matrix.diagonal g * K).det) := by
  intro ι _ _ P K g _ _ hK
  classical
  have hs (A : Finset ι) : A.powerset = Finset.univ.filter (fun B : Finset ι => B ⊆ A) := by
    ext B
    simp
  have hexpand : (∑ A : Finset ι, P A * ∏ i ∈ A, (1 + g i)) =
      ∑ B : Finset ι, (∏ i ∈ B, g i) * (K.submatrix (↑) (↑) : Matrix B B ℝ).det := by
    simp_rw [Finset.prod_one_add, hs, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← hK B, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : B ⊆ A <;> simp [h, mul_comm]
  rw [hexpand]
  symm
  let D := (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ)
  have he (M : Matrix ι ι ℝ) : (1 + M).det =
      ∑ B : Finset ι, (M.submatrix (↑) (↑) : Matrix B B ℝ).det := by
    rw [add_comm]
    change D ((fun i => M i) + (fun i => (1 : Matrix ι ι ℝ) i)) = _
    rw [D.map_add_univ]
    exact Finset.sum_congr rfl fun B _ => Matrix.det_piecewise_one_eq_submatrix_det M B
  rw [he]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hm : (Matrix.diagonal g * K).submatrix (Subtype.val : B → ι) (Subtype.val : B → ι) =
      Matrix.diagonal (fun i : B => g i) * K.submatrix (↑) (↑) := by
    ext i j
    simp
  rw [hm, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  exact Finset.prod_attach B g
