import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.Determinant

open scoped BigOperators
open Matrix Polynomial Filter
open KCSevenDeterminant


namespace KCSevenRectangle

set_option maxRecDepth 4096 in
private abbrev Col := Fin 15 ⊕ Fin 15

set_option maxRecDepth 4096 in
private def colEq : Col ≃ Fin 30 := finSumFinEquiv

set_option maxRecDepth 4096 in
private def height (X Y : ℝ) : Col → ℝ :=
  Sum.elim (fun j : Fin 15 => X ^ (j : ℕ)) (fun j : Fin 15 => X ^ (j : ℕ) * Y)

set_option maxRecDepth 4096 in
private theorem height_product (X Y : ℝ) :
    (∏ j : Col, height X Y j) = X ^ 210 * Y ^ 15 := by
  have hsum : (∑ j : Fin 15, (j : ℕ)) = 105 := by decide
  rw [Fintype.prod_sum_type]
  simp only [height, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, hsum]
  rw [← mul_assoc, ← pow_add]

set_option maxRecDepth 4096 in
private theorem height_one_le {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (j : Col) :
    1 ≤ height X Y j := by
  cases j with
  | inl j => exact one_le_pow₀ hX
  | inr j => exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX) hY

set_option maxRecDepth 4096 in
private theorem entry_le_height {X Y : ℝ} {x y : ℤ} (hx : |(x : ℝ)| ≤ X)
    (hy : |(y : ℝ)| ≤ Y) (j : Col) :
    |((rectangleRow (R := ℤ) 14 x y j : ℤ) : ℝ)| ≤ height X Y j := by
  cases j with
  | inl j =>
    simpa only [rectangleRow, height, Sum.elim_inl, Int.cast_pow, abs_pow] using
      pow_le_pow_left₀ (abs_nonneg (x : ℝ)) hx (j : ℕ)
  | inr j =>
    simp only [rectangleRow, height, Sum.elim_inr, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg (x : ℝ)) hx _) hy
      (abs_nonneg _) (pow_nonneg ((abs_nonneg _).trans hx) _)

set_option maxRecDepth 4096 in
private noncomputable def fromCoeffs (b : Fin 15 → ℤ) : ℤ[X] :=
  ∑ j : Fin 15, monomial (j : ℕ) (b j)

set_option maxRecDepth 4096 in
private theorem fromCoeffs_coeff (b : Fin 15 → ℤ) (i : ℕ) :
    (fromCoeffs b).coeff i = if h : i < 15 then b ⟨i, h⟩ else 0 := by
  classical
  rw [fromCoeffs, finsetSum_coeff]
  by_cases h : i < 15
  · let j : Fin 15 := ⟨i, h⟩
    rw [dite_eq_left h, Finset.sum_eq_single j]
    · simp [j]
    · intro j' _ hne
      have hne' : (j' : ℕ) ≠ i := fun he => hne (Fin.ext he)
      simp [coeff_monomial, hne']
    · simp
  · rw [dite_eq_right h]
    exact Finset.sum_eq_zero fun j _ => by
      have hne : (j : ℕ) ≠ i := by intro he; exact h (he ▸ j.isLt)
      simp [coeff_monomial, hne]

set_option maxRecDepth 4096 in
private theorem fromCoeffs_degree (b : Fin 15 → ℤ) :
    (fromCoeffs b).natDegree ≤ 14 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [fromCoeffs_coeff, dite_eq_right (by omega)]

set_option maxRecDepth 4096 in
/-- The congruences yield an integer equation in the two coordinates. -/
theorem exists_relation_of_height {I : Type*} {Q : ℕ} (hQ : Squarefree Q)
    {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hheight : ((30 : ℕ).factorial : ℝ) * (X ^ 210 * Y ^ 15) < (Q : ℝ) ^ 14)
    (x y : I → ℤ) (hx : ∀ i, |(x i : ℝ)| ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ Y)
    (hmod : ∀ p : ℕ, p.Prime → p ∣ Q → ∃ L U : (ZMod p)[X],
      L.natDegree ≤ 1 ∧ U.natDegree ≤ 1 ∧ (L ≠ 0 ∨ U ≠ 0) ∧
      ∀ i, L.eval (x i : ZMod p) * (y i : ZMod p) = U.eval (x i : ZMod p)) :
    ∃ A B : ℤ[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ 14 ∧ B.natDegree ≤ 14 ∧
      (∀ j, |(A.coeff j : ℝ)| ≤ (Q : ℝ) ^ 14) ∧
      (∀ j, |(B.coeff j : ℝ)| ≤ (Q : ℝ) ^ 14) ∧
      ∀ i, A.eval (x i) * y i + B.eval (x i) = 0 := by
  classical
  let M : Matrix I Col ℤ := .of fun i => rectangleRow 14 (x i) (y i)
  let M' : Matrix I (Fin 30) ℤ := M.submatrix id colEq.symm
  let B' (j : Fin 30) := height X Y (colEq.symm j)
  have hM' (i : I) (j : Fin 30) : |(M' i j : ℝ)| ≤ B' j :=
    entry_le_height (hx i) (hy i) (colEq.symm j)
  have hproduct : (∏ j, B' j) = X ^ 210 * Y ^ 15 := by
    rw [show (∏ j, B' j) = ∏ j, height X Y j from colEq.symm.prod_comp (height X Y)]
    exact height_product X Y
  have hvanish (r : Fin 30 → I) : (M'.submatrix r id).det = 0 := by
    let H := M'.submatrix r id
    have hdiv : (Q : ℤ) ^ 14 ∣ H.det := by
      have hsub : H.submatrix colEq colEq =
          .of (fun i => rectangleRow 14 (x (r (colEq i))) (y (r (colEq i)))) := by
        ext i j
        simp [H, M', M]
      rw [← det_submatrix_equiv_self colEq H, hsub]
      exact rectangle_det_dvd_of_congruences hQ _ _ (fun p hp hdiv => by
        obtain ⟨L, U, hL, hU, hne, h⟩ := hmod p hp hdiv
        exact ⟨L, U, hL, hU, hne, fun i => h (r (colEq i))⟩)
    have hHeight' : ((30 : ℕ).factorial : ℝ) * (∏ j, B' j) < (Q : ℝ) ^ 14 := by
      rw [hproduct]
      exact hheight
    have hlt := (KcRectangle.abs_det_le_factorial_mul_prod H B' (fun i j => hM' (r i) j)).trans_lt hHeight'
    by_contra hne
    have hlow := Int.le_abs_of_dvd hne hdiv
    exact (not_le_of_gt hlt) (by exact_mod_cast hlow)
  obtain ⟨v, hv, hv0, hvB⟩ := KcRectangle.exists_integer_kernel_of_maximal_minor M' B'
    (fun j => height_one_le hX hY _) hM' hvanish
  let A := fromCoeffs (fun j => v (colEq (.inr j)))
  let B := fromCoeffs (fun j => v (colEq (.inl j)))
  have hV (j : Fin 30) : |(v j : ℝ)| ≤ (Q : ℝ) ^ 14 := by
    have hfac : ((29 : ℕ).factorial : ℝ) ≤ ((30 : ℕ).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by decide : 29 ≤ 30)
    have hprod : 0 ≤ ∏ j, B' j := Finset.prod_nonneg (fun i _ => zero_le_one.trans (height_one_le hX hY _))
    refine (hvB j).trans ((mul_le_mul_of_nonneg_right hfac hprod).trans ?_)
    rw [hproduct]
    exact hheight.le
  have hA (j : Fin 15) : A.coeff j = v (colEq (.inr j)) := by
    simp [A, fromCoeffs_coeff, j.isLt]
  have hB (j : Fin 15) : B.coeff j = v (colEq (.inl j)) := by
    simp [B, fromCoeffs_coeff, j.isLt]
  have hh : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! hn
    apply hv
    funext j
    obtain ⟨j, rfl⟩ := colEq.surjective j
    cases j with
    | inl j => simpa [hn.2] using (hB j).symm
    | inr j => simpa [hn.1] using (hA j).symm
  refine ⟨A, B, hh, fromCoeffs_degree _, fromCoeffs_degree _, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j < 15
    · exact hA ⟨j, hj⟩ ▸ hV (colEq (.inr ⟨j, hj⟩))
    · simp [A, fromCoeffs_coeff, hj]
  · intro j
    by_cases hj : j < 15
    · exact hB ⟨j, hj⟩ ▸ hV (colEq (.inl ⟨j, hj⟩))
    · simp [B, fromCoeffs_coeff, hj]
  · intro i
    have he := hv0 i
    rw [← colEq.sum_comp (fun j => M' i j * v j)] at he
    simp only [M', M, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply, Matrix.of_apply,
      Fintype.sum_sum_type, rectangleRow, Sum.elim_inl, Sum.elim_inr] at he
    simp only [A, B, fromCoeffs, eval_finsetSum, eval_monomial, Finset.sum_mul]
    convert he using 1
    rw [add_comm]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

end KCSevenRectangle
