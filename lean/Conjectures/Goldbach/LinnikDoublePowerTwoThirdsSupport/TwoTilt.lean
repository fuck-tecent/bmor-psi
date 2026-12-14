import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod

/- TwoTilt -/
section

/-! A finite doubling orbit. Centering its square gives the variance plus
a boundary term accounting for the first and last points. -/

namespace Lin2
open Finset LinnikK3Outside.SteppedVariance

theorem z_bound (L : ℕ) (θ : ℝ) : ‖z L θ‖ ≤ 1 := by
  rw [z, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (L:ℝ)⁻¹)).trans ?_
  simp only [norm_phase, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  by_cases h : L = 0
  · simp [h]
  · rw [inv_mul_cancel₀ (by exact_mod_cast h : (L:ℝ) ≠ 0)]

theorem continuous_tilt (t : ℝ) (L : ℕ) : Continuous (tilt t L) := by
  unfold tilt z phase
  fun_prop

private lemma unit_variance (L : ℕ) (g : ℕ → ℂ) (a : ℂ)
    (hu : ∀ i, ‖g i‖ = 1) (ha : (∑ i ∈ Icc 1 L, g i) = L * a) :
    (∑ i ∈ Icc 1 L, ‖g i - a‖^2) = L * (1 - ‖a‖^2) := by
  have he (i : ℕ) : ‖g i - a‖^2 = 1 + ‖a‖^2 - 2 * (g i * (starRingEnd ℂ) a).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hu, one_pow]
  simp_rw [he]
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← mul_sum, ← Complex.re_sum, ← sum_mul, ha, mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

private lemma orbit_defect (L : ℕ) (hL : 0 < L) (g : ℕ → ℂ) (a : ℂ)
    (hu : ∀ i, ‖g i‖ = 1) (hs : ∀ i, g i ^ 2 = g (i+1))
    (ha : (∑ i ∈ Icc 1 L, g i) = L * a) :
    ‖a‖ * ‖a - 1‖ ≤ 1 - ‖a‖^2 + 2/(L:ℝ) := by
  have ht := sum_Icc_sub hL g
  rw [sum_sub_distrib, ha] at ht
  have he : (L:ℂ) * (a * (a-1)) = (g (L+1) - g 1) -
      ∑ i ∈ Icc 1 L, (g i - a)^2 := by
    simp only [sub_sq, hs, sum_add_distrib, sum_sub_distrib, sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, ← sum_mul, ← mul_sum, ha, ← ht]
    ring
  have hv : ‖∑ i ∈ Icc 1 L, (g i - a)^2‖ ≤ L * (1 - ‖a‖^2) := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp_rw [norm_pow]
    exact unit_variance L g a hu ha
  have hb : ‖g (L+1) - g 1‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans_eq (by rw [hu, hu]; norm_num)
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  apply le_of_mul_le_mul_left _ hl
  rw [← norm_mul, ← Complex.norm_natCast L, ← norm_mul, he]
  rw [Complex.norm_natCast, mul_add, mul_div_cancel₀ _ hl.ne', add_comm _ (2:ℝ)]
  exact (norm_sub_le _ _).trans (add_le_add hb hv)

private lemma close_to_one {a : ℂ} {b : ℝ} (ha : ‖a‖ ≤ 1)
    (h : ‖a‖ * ‖a - 1‖ ≤ 1 - ‖a‖^2 + b) :
    ‖a - 1‖ ≤ 4 * (1 - ‖a‖) + b := by
  have ht : ‖a - 1‖ ≤ ‖a‖ + 1 := (norm_sub_le _ _).trans_eq (by rw [norm_one])
  nlinarith only [h, mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ha), sq_nonneg (1 - ‖a‖)]

theorem tilt_le (L : ℕ) (hL : 0 < L) (θ : ℝ) :
    ‖tilt (1/50) L θ‖ ≤ 1 + 4/(L:ℝ) := by
  let g : ℕ → ℂ := fun i => phase ((jump i : ℝ)*θ)
  have hsq (i : ℕ) : g i ^ 2 = g (i+1) := by
    dsimp only [g]
    rw [sq, ← phase_add, show jump (i+1) = 2 * jump i by rw [jump, jump, pow_succ']]
    push_cast
    congr 1
    ring
  have ha : (∑ i ∈ Icc 1 L, g i) = L * z L θ := by
    rw [z, mul_inv_cancel_left₀ (by exact_mod_cast hL.ne' : (L:ℂ) ≠ 0)]
  have h := close_to_one (z_bound L θ) (orbit_defect L hL g _ (fun i => norm_phase _) hsq ha)
  rw [show tilt (1/50) L θ = z L θ + (((1/50:ℝ):ℂ)) * (z L θ - 1) by unfold tilt; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/50)]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h, z_bound L θ, show 0 ≤ (L:ℝ)⁻¹ by positivity]

end Lin2

end
