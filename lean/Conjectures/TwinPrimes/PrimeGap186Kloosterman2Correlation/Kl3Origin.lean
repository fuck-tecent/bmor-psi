import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Kl3Frobenius

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.Kl3Origin.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! At the origin both connections reduce to the same nilpotent shift.
The evaluated change of basis and its inverse are consequently lower triangular.
This leaves all three diagonal entries of Frobenius unchanged. -/

noncomputable section
namespace Dwork.Birch.Kl3
open scoped Matrix

section Algebra

variable {R : Type*} [CommRing R]

private lemma lower_of_comm {U : Matrix (Fin 3) (Fin 3) R}
    (hc : nil3 * U = U * nil3) : U.IsLowerTriangular := by
  have h₁ := congrArg (fun Y => Y 0 0) hc
  have h₂ := congrArg (fun Y => Y 0 1) hc
  have h₃ := congrArg (fun Y => Y 1 1) hc
  simp [Matrix.mul_apply, nil3, Fin.sum_univ_three] at h₁ h₂ h₃
  intro i j hij
  change i < j at hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num
  · exact h₁.symm
  · exact h₂.symm
  · exact h₃.symm.trans h₁.symm

private lemma diag_mul {U V : Matrix (Fin 3) (Fin 3) R}
    (hU : U.IsLowerTriangular) (hV : V.IsLowerTriangular) (i : Fin 3) :
    (U * V) i i = U i i * V i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases hj.lt_or_gt with hj | hj
    · rw [hV hj, mul_zero]
    · rw [hU hj, zero_mul]
  · simp

private lemma origin_aux {U V F : Matrix (Fin 3) (Fin 3) R}
    (hc : nil3 * U = U * nil3) (hl : V * U = 1) (hr : U * V = 1)
    (hF : F.IsLowerTriangular) : (V * F * U).IsLowerTriangular ∧
      ∀ i, (V * F * U) i i = F i i := by
  have hv : nil3 * V = V * nil3 := by
    calc
      _ = V * (U * nil3) * V := by rw [← mul_assoc, hl, one_mul]
      _ = _ := by rw [← hc, mul_assoc, mul_assoc, hr, mul_one]
  have hL := lower_of_comm hc
  have hR := lower_of_comm hv
  have hRF := Matrix.BlockTriangular.mul hR hF
  refine ⟨Matrix.BlockTriangular.mul hRF hL, fun i => ?_⟩
  have h := diag_mul hR hL i
  rw [hl, Matrix.one_apply_eq] at h
  rw [diag_mul hRF hL, diag_mul hR hF, mul_comm (V i i), mul_assoc, ← h, mul_one]

end Algebra

variable {p : ℕ} [Fact p.Prime]

private lemma conn_evalZero (p : ℕ) [Fact p.Prime] (r : PosReal) (i j : Fin 3) :
    TateDisk.evalZero (conn p r i j) = nil3 (R := ℂ_[p]) i j := by
  have h₀ : TateDisk.evalZero (TateDisk.T : TateDisk p r) = 0 := by simp
  simp only [conn, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_smul,
    h₀, mul_zero, zero_mul, add_zero, nil3_apply, apply_ite TateDisk.evalZero, map_one, map_zero]

private lemma old_evalZero (p : ℕ) [Fact p.Prime] (i j : Fin 3) :
    TateDisk.evalZero (old p i j) = nil3 (R := ℂ_[p]) i j := by
  rw [nil3_apply]
  exact dworkConnMatrix_evalZero le_rfl dworkB_le_p_mul_dworkC 1 i j

private lemma comm_origin {h : Space p} (hh : Gauge h) :
    nil3 * (H h).map TateDisk.evalZero = (H h).map TateDisk.evalZero * nil3 := by
  apply Matrix.ext
  intro i j
  have hz : TateDisk.evalZero (TateDisk.D (H h i j)) = 0 := by simp
  simpa only [map_add, map_sum, map_mul, hz, zero_add, old_evalZero, conn_evalZero,
    Matrix.mul_apply, Matrix.map_apply] using congrArg TateDisk.evalZero (H_ode hh i j)

private lemma eval_restrict {r s : PosReal} (hs : r.1 ≤ s.1) (f : TateDisk p s) :
    TateDisk.evalZero (TateDisk.restrict hs f) = TateDisk.evalZero f := by
  simp only [TateDisk.evalZero_apply, TateDisk.coeff_restrict]

private lemma eval_restrict_map {r s : PosReal} (hs : r.1 ≤ s.1) (A : Mat p s) :
    (A.map (TateDisk.restrict hs)).map TateDisk.evalZero = A.map TateDisk.evalZero :=
  Matrix.ext fun _ _ => eval_restrict hs _

private lemma eval_pull_map (A : Mat p (rad p)) :
    (A.map (pull p)).map TateDisk.evalZero = A.map TateDisk.evalZero :=
  Matrix.ext fun _ _ => evalZero_tateFrobRes p (Fact.out : p.Prime).pos (krPow_le_rad p) _

private lemma origin_form (h : Space p) :
    (mat h).map TateDisk.evalZero = ((H h)⁻¹).map TateDisk.evalZero *
      (dworkFrobMatrixP p 2 1).map TateDisk.evalZero * (H h).map TateDisk.evalZero := by
  rw [mat, Matrix.map_mul, Matrix.map_mul, eval_pull_map, orig, eval_restrict_map,
    baseH, baseRes, eval_restrict_map]

theorem mat_origin {h : Space p} (hh : Gauge h) (hs : ‖h - 1‖ < 1) :
    ((mat h).map TateDisk.evalZero).IsLowerTriangular ∧
      ∀ i, TateDisk.evalZero (mat h i i) = (p : ℂ_[p]) ^ i.val := by
  have hl : ((H h)⁻¹).map TateDisk.evalZero * (H h).map TateDisk.evalZero = 1 := by
    rw [← Matrix.map_mul, inv_H _ hs, Matrix.map_one _ (map_zero _) (map_one _)]
  have hr : (H h).map TateDisk.evalZero * ((H h)⁻¹).map TateDisk.evalZero = 1 := by
    rw [← Matrix.map_mul, H_inv _ hs, Matrix.map_one _ (map_zero _) (map_one _)]
  have ha := origin_aux (comm_origin hh) hl hr (dworkFrobMatrixP_evalZero_isLowerTriangular p 2 1)
  rw [← origin_form] at ha
  exact ⟨ha.1, fun i => (ha.2 i).trans (dworkFrobMatrixP_evalZero_diag p 2 1 i)⟩

end Dwork.Birch.Kl3
