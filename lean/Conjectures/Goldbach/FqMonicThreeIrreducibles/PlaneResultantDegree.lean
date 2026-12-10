import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Polynomial.Resultant.Basic

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

theorem detDegreeFromColumnBudget {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
    (M : Matrix I I (Polynomial k)) (w c : I → ℕ)
    (hb : ∀ i j, M i j ≠ 0 → (M i j).natDegree + w i ≤ w j + c j) :
    M.det.natDegree ≤ ∑ i, c i := by
  classical
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro s hs
  rw [Units.smul_def]
  refine (natDegree_smul_le _ _).trans ?_
  by_cases hzero : (∏ i, M (s i) i) = 0
  · simp [hzero]
  · have hn (i : I) : M (s i) i ≠ 0 := fun h => hzero (Finset.prod_eq_zero (Finset.mem_univ i) h)
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb (s i) i (hn i))
    have hp : (∑ i, w (s i)) = ∑ i, w i := Equiv.sum_comp s w
    simp only [Finset.sum_add_distrib, hp] at h
    exact (natDegree_prod_le _ _).trans (by omega)

theorem planeResultantDegree {k : Type*} [Field k] (F H : Polynomial (Polynomial k))
    (a : ℕ)
    (hF : ∀ j, F.coeff j ≠ 0 → (F.coeff j).natDegree + j ≤ F.natDegree)
    (hH : ∀ j, H.coeff j ≠ 0 → (H.coeff j).natDegree + j ≤ a) :
    (F.resultant H).natDegree ≤ F.natDegree * a := by
  classical
  let m := F.natDegree
  let n := H.natDegree
  let c : Fin (m + n) → ℕ := Fin.addCases (fun _ => a) (fun _ => 0)
  have he (i j : Fin (m + n)) (hne : sylvester F H m n i j ≠ 0) :
      (sylvester F H m n i j).natDegree + (i : ℕ) ≤ (j : ℕ) + c j := by
    induction j using Fin.addCases with
    | left j =>
      rw [sylvester, Matrix.of_apply, Fin.addCases_left] at hne ⊢
      by_cases hr : (i : ℕ) ∈ Set.Icc (j : ℕ) ((j : ℕ) + n)
      · rw [ite_eq_left hr] at hne ⊢
        have hz := hH _ hne
        have hj : (j : ℕ) ≤ (i : ℕ) := hr.1
        simp only [Fin.val_castAdd, c, Fin.addCases_left]
        omega
      · simp [hr] at hne
    | right j =>
      rw [sylvester, Matrix.of_apply, Fin.addCases_right] at hne ⊢
      by_cases hr : (i : ℕ) ∈ Set.Icc (j : ℕ) ((j : ℕ) + m)
      · rw [ite_eq_left hr] at hne ⊢
        have hz := hF _ hne
        have hj : (j : ℕ) ≤ (i : ℕ) := hr.1
        simp only [Fin.val_natAdd, c, Fin.addCases_right, add_zero]
        change (F.coeff ((i : ℕ) - j)).natDegree + (i : ℕ) ≤ F.natDegree + j
        omega
      · simp [hr] at hne
  have hdet := detDegreeFromColumnBudget (sylvester F H m n) (fun i => (i : ℕ)) c he
  have hsum : (∑ j, c j) = m * a := by
    rw [Fin.sum_univ_add]
    simp [c]
  rw [hsum] at hdet
  exact hdet

end GoldbachDesk.Hayes
