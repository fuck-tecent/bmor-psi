import Mathlib

open MeasureTheory Set

private lemma logTiny (X y : ℝ) (hx : 2 ≤ X) (hy : X ≤ y) :
    -(1 / X) ≤ Real.log (1 - y ^ (-2:ℤ)) ∧ Real.log (1 - y ^ (-2:ℤ)) ≤ 0 := by
  have yp : 0 < y := by linarith
  have xp : 0 < X := by linarith
  rw [zpow_neg, zpow_ofNat]
  have hp : 0 < 1 - (y^2)⁻¹ := by
    field_simp
    nlinarith
  refine ⟨le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp),
    Real.log_nonpos hp.le (sub_le_self _ (by positivity))⟩
  have hh : (1 - (y^2)⁻¹)⁻¹ ≤ 1 + 1/X := by
    rw [inv_le_iff_one_le_mul₀ hp]
    field_simp
    nlinarith
  linarith

theorem Conjectures.TriangleLogSaving.Z01b : (∀ (X H C0 : ℝ) (r0 : ℝ → ℝ),
  2 ≤ X → 1 ≤ H → H ≤ X → 0 ≤ C0 →
  IntervalIntegrable (fun u : ℝ => (r0 u) ^ 2) MeasureTheory.volume X (3 * X) →
  (∫ u in X..(3 * X), (r0 u) ^ 2) ≤ C0 * (Real.log (2 * X)) ^ 2 →
  let r : ℝ → ℝ := fun y =>
    (r0 (y + H) - r0 y) +
      (1 / 2 : ℝ) * (Real.log (1 - (y + H) ^ (-2 : ℤ)) - Real.log (1 - y ^ (-2 : ℤ)))
  IntervalIntegrable (fun y : ℝ => (r y) ^ 2) MeasureTheory.volume X (2 * X) →
  (∫ y in X..(2 * X), (r y) ^ 2) ≤ 8 * C0 * (Real.log (2 * X)) ^ 2 + 2) := by
  intro X H C r hx hh hm _ hi hb q hq
  let f := fun u => (r u)^2
  have h2 : X ≤ 2 * X := by linarith
  have h3 : X ≤ 3 * X := by linarith
  have xp : 0 < X := by linarith
  have hs : X+H ≤ 2*X+H := by linarith
  have hi₁ : IntervalIntegrable f volume X (2*X) := hi.mono_set (by
    rw [uIcc_of_le h2, uIcc_of_le h3]
    exact Icc_subset_Icc le_rfl (by linarith))
  have hi₂ : IntervalIntegrable f volume (X+H) (2*X+H) := hi.mono_set (by
    rw [uIcc_of_le hs, uIcc_of_le h3]
    exact Icc_subset_Icc (by linarith) (by linarith))
  have hi₃ := hi₂.comp_add_right H
  rw [add_sub_cancel_right, add_sub_cancel_right] at hi₃
  have hpt (y : ℝ) (hy : y ∈ Icc X (2*X)) : q y ^ 2 ≤
      4 * (f (y+H) + f y) + 2 / X := by
    obtain ⟨ha,hb'⟩ := logTiny X y hx hy.1
    obtain ⟨hc,hd⟩ := logTiny X (y+H) hx (by linarith [hy.1])
    let u := 1/2 * (Real.log (1 - (y + H)^(-2:ℤ)) - Real.log (1 - y^(-2:ℤ)))
    have hh' : |u| ≤ 1/X := abs_le.mpr ⟨by unfold u; linarith, by unfold u; linarith⟩
    have hu : u^2 ≤ 1/X := by
      have h := sq_le_sq.mpr (hh'.trans (le_abs_self (1/X)))
      exact h.trans (by field_simp; linarith)
    change (r (y+H) - r y + u)^2 ≤ 4 * (r (y+H)^2 + r y^2) + 2 / X
    rw [show 2/X = 2*(1/X) by ring]
    nlinarith [sq_nonneg (r (y+H) - r y - u), sq_nonneg (r (y+H) + r y)]
  apply (intervalIntegral.integral_mono_on h2 hq
    (((hi₃.add hi₁).const_mul 4).add (intervalIntegrable_const (c := 2 / X))) hpt).trans
  rw [intervalIntegral.integral_add ((hi₃.add hi₁).const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi₃ hi₁,
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_const, smul_eq_mul,
    show (2*X-X)*(2/X)=2 by field_simp; ring]
  have hn : 0 ≤ᵐ[volume.restrict (Ioc X (3*X))] f :=
    Filter.Eventually.of_forall (fun _ => sq_nonneg _)
  have ht₁ := intervalIntegral.integral_mono_interval le_rfl h2 (by linarith) hn hi
  have ht₂ := intervalIntegral.integral_mono_interval (by linarith) hs (by linarith) hn hi
  change (∫ u in X..3*X, f u) ≤ _ at hb
  linarith
