import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26JacobianIdeal
import Mathlib.LinearAlgebra.Matrix.Rank

open Finset Matrix
open scoped BigOperators

namespace ParshinThickness

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private theorem deriv_prod_erase {ι : Type*} [DecidableEq ι] (d : Derivation R S S)
    (s : Finset ι) (v : ι → S) :
    d (∏ i ∈ s, v i) = ∑ j ∈ s, d (v j) * ∏ i ∈ s.erase j, v i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, d.leibniz, ih, sum_insert ha, erase_insert ha, smul_eq_mul,
      smul_eq_mul, mul_sum]
    rw [add_comm, mul_comm (∏ i ∈ s, v i)]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hne : i ≠ a := ne_of_mem_of_not_mem hi ha
    rw [erase_insert_of_ne hne.symm, prod_insert (fun h => ha (mem_of_mem_erase h))]
    ring

/-- Differentiating a determinant replaces one column at a time. -/
theorem deriv_det_columns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : Derivation R S S) (M : Matrix ι ι S) :
    d M.det = ∑ j, (M.updateCol j (fun i => d (M i j))).det := by
  classical
  simp only [Matrix.det_apply, map_sum, Units.smul_def, zsmul_eq_mul,
    d.leibniz, Derivation.map_intCast, smul_eq_mul, mul_zero, add_zero]
  simp_rw [deriv_prod_erase, mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro σ hσ
  rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ j)]
  rw [Matrix.updateCol_self]
  congr 2
  apply prod_congr rfl
  intro i hi
  exact (Matrix.updateCol_ne (ne_of_mem_erase hi)).symm

/-- If all codimension-one minors vanish at the point, every first derivative
of the determinant vanishes there, in every characteristic. -/
theorem eval_deriv_det_eq_zero {k : Type*} [CommRing k] (e : S →+* k) {n : ℕ}
    (d : Derivation R S S) (M : Matrix (Fin (n+1)) (Fin (n+1)) S)
    (h : ∀ i j : Fin (n+1), e (M.submatrix i.succAbove j.succAbove).det = 0) :
    e (d M.det) = 0 := by
  rw [deriv_det_columns, map_sum]
  apply sum_eq_zero
  intro j _
  rw [Matrix.det_succ_column _ j, map_sum]
  apply sum_eq_zero
  intro i _
  have he : (M.updateCol j (fun l => d (M l j))).submatrix i.succAbove j.succAbove =
      M.submatrix i.succAbove j.succAbove := by
    ext s t
    simp only [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succAbove_ne j t)]
  rw [he, map_mul, h, mul_zero]

end ParshinThickness
