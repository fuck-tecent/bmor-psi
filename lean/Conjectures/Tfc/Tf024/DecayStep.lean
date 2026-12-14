import Conjectures.Tfc.Tf024.PotentialEnvelope
open MeasureTheory TfcTf000
namespace HardCap
theorem density_power_bound {u M C r b p d : ℝ} (hu : 0 ≤ u) (hM : u ≤ M) (hC : 0 ≤ C)
    (hr : 0 < r) (hp : 0 < p) (hd : 0 < d) (hdb : d ≤ p*b) (hub : u ≤ C*r^(-b)) :
    |u|^p ≤ max (M^p) (C^p)*r^(-d) := by
  rw [abs_of_nonneg hu]
  rcases le_total r 1 with h | h
  · have hpow : 1 ≤ r^(-d) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr h (by linarith)
    exact (Real.rpow_le_rpow hu hM hp.le).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg (hu.trans hM) _) hpow |>.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)))
  · have hh := Real.rpow_le_rpow hu hub hp.le
    rw [Real.mul_rpow hC (Real.rpow_nonneg hr.le _),← Real.rpow_mul hr.le] at hh
    exact hh.trans (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le h (by nlinarith))
      (Real.rpow_nonneg hr.le _) (le_trans (Real.rpow_nonneg hC _) (le_max_right _ _)))
theorem pointwise_decay_gain {a : Parameters} {u : Profile a.N} (h : IsGroundState a u) {d C : ℝ}
    (hp : a.p < 2) (hd : a.alpha < d) (hdN : d < a.N) (hC : 0 ≤ C)
    (heu : ∀ᵐ y ∂lebesgue a.N, absPow a.p u y ≤ C*‖y‖^(-d)) :
    let B := max 1 (rieszConstant a.N a.alpha*C*massMajorant a.N ((a.N:ℝ)-a.alpha) d)
    ∀ᵐ x ∂lebesgue a.N, x ≠ 0 → u x ≤ B^(1/(2-a.p))*‖x‖^((a.alpha-d)/(2-a.p)) := by
  intro B
  have hB : 0 ≤ B := (zero_le_one.trans (le_max_left _ _))
  have hpos := sub_pos.mpr hp
  have he := h.isSolution.2.2.2
  filter_upwards [he,h.isSolution.2.1] with x hx hn hne
  rcases hn.eq_or_lt with hz|hz
  · rw [←hz]; positivity
  have hv := RadialBoundary.boundaryNonlinearity_of_equation hz hx
  have hb := potential_from_density_power h hd hdN hC heu hne
  have hlow : (u x)^(2-a.p) ≤ potential a u x := by
    rw [hv]; exact le_add_of_nonneg_right (Real.rpow_nonneg hz.le _)
  have H : (u x)^(2-a.p) ≤ B*‖x‖^(a.alpha-d) := hlow.trans (hb.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg (norm_nonneg _) _)))
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hz.le _) H (one_div_pos.mpr hpos).le
  rw [← Real.rpow_mul hz.le, mul_one_div_cancel hpos.ne',Real.rpow_one,Real.mul_rpow hB (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _),mul_one_div] at hh
  exact hh
end HardCap
