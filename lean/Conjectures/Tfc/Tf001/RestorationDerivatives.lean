import Conjectures.Tfc.Tf000

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

noncomputable section

namespace TfcTf000.Restoration

theorem originalRestoredEnergy_hasDerivAt_C (C D : ℝ) :
    HasDerivAt (fun x => originalRestoredEnergy x D)
      ((729 / 64 : ℝ) * C ^ 3 / D ^ 3) C := by
  have h := (((hasDerivAt_id C).pow 4).const_mul (729 / 256 : ℝ)).div_const (D ^ 3)
  refine h.congr_deriv ?_
  norm_num
  ring

theorem originalRestoredEnergy_hasDerivAt_D {C D : ℝ} (hD : D ≠ 0) :
    HasDerivAt (fun x => originalRestoredEnergy C x)
      (-(2187 / 256 : ℝ) * C ^ 4 / D ^ 4) D := by
  have h := (hasDerivAt_const D ((729 / 256 : ℝ) * C ^ 4)).div
    ((hasDerivAt_id D).pow 3) (pow_ne_zero _ hD)
  refine h.congr_deriv ?_
  norm_num
  (try field_simp [hD]) <;> ring

theorem originalRestoredEnergy_hasDerivAt_C_at_constraint {C D : ℝ}
    (hC : 0 < C) (hP : originalPohozaev C D = 0) :
    HasDerivAt (fun x => originalRestoredEnergy x D) 1 C := by
  have hDC : D = 9 * C / 4 := by unfold originalPohozaev at hP; linarith
  refine (originalRestoredEnergy_hasDerivAt_C C D).congr_deriv ?_
  rw [hDC]
  field_simp [ne_of_gt hC] <;> ring

theorem originalRestoredEnergy_hasDerivAt_D_at_constraint {C D : ℝ}
    (hC : 0 < C) (hP : originalPohozaev C D = 0) :
    HasDerivAt (fun x => originalRestoredEnergy C x) (-1 / 3) D := by
  have hDC : D = 9 * C / 4 := by unfold originalPohozaev at hP; linarith
  have hD : D ≠ 0 := by rw [hDC]; positivity
  refine (originalRestoredEnergy_hasDerivAt_D hD).congr_deriv ?_
  rw [hDC]
  field_simp [ne_of_gt hC] <;> ring

/-- The complete first derivative retains the actual source cross term `J`. -/
theorem originalRestoredEnergy_variation_hasDerivAt
    {C D : ℝ → ℝ} {x c J : ℝ}
    (hC : 0 < C x) (hD : 0 < D x)
    (hc : HasDerivAt C c x) (hd : HasDerivAt D (2 * J) x) :
    HasDerivAt (fun t => originalRestoredEnergy (C t) (D t))
      (originalRestoredEnergy (C x) (D x) * (4 * c / C x - 6 * J / D x)) x := by
  have h := ((hc.pow 4).const_mul (729 / 256 : ℝ)).div
    (hd.pow 3) (pow_ne_zero _ (ne_of_gt hD))
  refine h.congr_deriv ?_
  norm_num [originalRestoredEnergy]
  (try field_simp [ne_of_gt hC, ne_of_gt hD]) <;> ring

/-- Derivative of the exact first-derivative expression; scalar jets are explicit. -/
theorem originalRestoredEnergy_gradient_variation_hasDerivAt
    {C D A B : ℝ → ℝ} {x c J e T : ℝ}
    (hC : 0 < C x) (hD : 0 < D x)
    (hc : HasDerivAt C c x) (hd : HasDerivAt D (2 * J) x)
    (ha : HasDerivAt A e x) (hb : HasDerivAt B T x)
    (hAx : A x = c) (hBx : B x = J) :
    HasDerivAt
      (fun t => originalRestoredEnergy (C t) (D t) *
        (4 * A t / C t - 6 * B t / D t))
      (originalRestoredEnergy (C x) (D x) *
        (4 * e / C x - 6 * T / D x + 12 * (c / C x - 2 * J / D x) ^ 2)) x := by
  have hw := originalRestoredEnergy_variation_hasDerivAt hC hD hc hd
  have hleft := (ha.const_mul (4 : ℝ)).div hc (ne_of_gt hC)
  have hright := (hb.const_mul (6 : ℝ)).div hd (ne_of_gt hD)
  refine (hw.mul (hleft.sub hright)).congr_deriv ?_
  norm_num [hAx, hBx, originalRestoredEnergy]
  (try field_simp [ne_of_gt hC, ne_of_gt hD]) <;> ring

theorem restoringRatio_eq_one_at_constraint {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p) (hD : 0 < D)
    (hP : scalarPohozaev N alpha p C D = 0) :
    restoringRatio N alpha p C D = 1 := by
  unfold restoringRatio
  apply (div_eq_iff (mul_ne_zero (ne_of_gt (add_pos hN ha)) (ne_of_gt hD))).2
  unfold scalarPohozaev at hP
  field_simp [ne_of_gt hp] at hP
  nlinarith only [hP]

theorem restoredEnergy_hasDerivAt_C_at_constraint {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D)
    (hP : scalarPohozaev N alpha p C D = 0) :
    HasDerivAt (fun x => restoredEnergy N alpha p x D) 1 C := by
  have hr : HasDerivAt (fun x => restoringRatio N alpha p x D)
      (2 * p * N / ((N + alpha) * D)) C := by
    have hfun : (fun x : ℝ => restoringRatio N alpha p x D) =
        (fun x : ℝ => (2 * p * N / ((N + alpha) * D)) * x) := by
      funext x
      unfold restoringRatio
      ring
    rw [hfun]
    simpa only [id_eq, mul_one] using
      (hasDerivAt_id C).const_mul (2 * p * N / ((N + alpha) * D))
  have hr1 := restoringRatio_eq_one_at_constraint hN ha hp hD hP
  have hratioDerivative : 2 * p * N / ((N + alpha) * D) = 1 / C := by
    unfold restoringRatio at hr1
    field_simp [ne_of_gt (add_pos hN ha), ne_of_gt hD, ne_of_gt hC] at hr1 ⊢
    nlinarith only [hr1]
  have hpow := hr.rpow_const (p := N / alpha)
    (Or.inl (ne_of_gt (restoringRatio_pos hN ha hp hC hD)))
  have hj := ((hasDerivAt_id C).const_mul (alpha / (N + alpha))).mul hpow
  refine hj.congr_deriv ?_
  simp only [id_eq, mul_one, hr1, hratioDerivative, Real.one_rpow]
  field_simp [ne_of_gt (add_pos hN ha), ne_of_gt ha, ne_of_gt hC] <;> ring

theorem restoredEnergy_hasDerivAt_D_at_constraint {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D)
    (hP : scalarPohozaev N alpha p C D = 0) :
    HasDerivAt (fun x => restoredEnergy N alpha p C x) (-1 / (2 * p)) D := by
  have hr1 := restoringRatio_eq_one_at_constraint hN ha hp hD hP
  have hbalance : 2 * p * N * C = (N + alpha) * D := by
    have hr1' : 2 * p * N * C / ((N + alpha) * D) = 1 := hr1
    simpa only [one_mul] using
      (div_eq_iff (mul_ne_zero (ne_of_gt (add_pos hN ha)) (ne_of_gt hD))).1 hr1'
  have hr : HasDerivAt (fun x => restoringRatio N alpha p C x) (-1 / D) D := by
    have h := (hasDerivAt_const D (2 * p * N * C)).div
      ((hasDerivAt_id D).const_mul (N + alpha))
      (mul_ne_zero (ne_of_gt (add_pos hN ha)) (ne_of_gt hD))
    refine h.congr_deriv ?_
    simp only [id_eq, zero_mul, mul_one]
    rw [hbalance]
    field_simp [ne_of_gt (add_pos hN ha), ne_of_gt hD] <;> ring
  have hpow := hr.rpow_const (p := N / alpha)
    (Or.inl (ne_of_gt (restoringRatio_pos hN ha hp hC hD)))
  have hquot : N * C / ((N + alpha) * D) = 1 / (2 * p) := by
    field_simp [ne_of_gt hp, ne_of_gt (add_pos hN ha), ne_of_gt hD]
    nlinarith only [hbalance]
  refine (hpow.const_mul (alpha / (N + alpha) * C)).congr_deriv ?_
  simp only [hr1, Real.one_rpow, mul_one]
  calc
    alpha / (N + alpha) * C * (-1 / D * (N / alpha)) =
        -(N * C / ((N + alpha) * D)) := by
      field_simp [ne_of_gt (add_pos hN ha), ne_of_gt ha, ne_of_gt hD] <;> ring
    _ = -1 / (2 * p) := by rw [hquot]; ring

end TfcTf000.Restoration
