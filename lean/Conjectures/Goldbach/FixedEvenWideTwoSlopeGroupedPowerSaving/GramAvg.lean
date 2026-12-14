import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.GramDefs
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.EnergyCombine
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.EnergyAvgTwo
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.EnergyAvgFour
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.GramInv

/-! The off-diagonal multiplier is nonzero and small enough for the
two-reciprocal energy estimate. The rescaling removes both weight factors. -/

open Finset
namespace Slope.Data
variable {p : Data}

private theorem gram_z_bound (hp : p.OK) {h : ℤ} (hh : h ∈ freq ⌊p.X^180⌋₊)
    (s : ℕ) (hs : s ∈ p.S) (r : ℕ) (hr : r ∈ p.S.erase s) :
    p.z h s r ≠ 0 ∧ |(p.z h s r : ℝ)| ≤ p.X^80000 := by
  obtain ⟨hne, hm⟩ := mem_erase.mp hh
  obtain ⟨hrs, hr'⟩ := mem_erase.mp hr
  have hsub : (r : ℤ) - s ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hrs)
  refine ⟨mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hne) hsub) hp.A_ne, ?_⟩
  have hb : 1000000 ≤ p.X := hp.big
  have h1 : 1 ≤ p.X := by linarith only [hb]
  have h0 : 0 ≤ p.X := zero_le_one.trans h1
  have hz : |h| ≤ (⌊p.X^180⌋₊ : ℤ) := abs_le.mpr (mem_Icc.mp hm)
  have hh' : |(h : ℝ)| ≤ p.X^180 := by
    refine le_trans ?_ (Nat.floor_le (pow_nonneg h0 180))
    exact_mod_cast hz
  have hsr : |(r : ℝ) - s| ≤ 2*p.X^10080 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · apply (neg_le_neg (hp.s_hi s hs)).trans
      rw [sub_eq_add_neg]
      exact le_add_of_nonneg_left (Nat.cast_nonneg r)
    · exact (sub_le_self _ (Nat.cast_nonneg s)).trans (hp.s_hi r hr')
  unfold z
  rw [Int.cast_mul, Int.cast_mul, Int.cast_neg, Int.cast_sub,
    Int.cast_natCast, Int.cast_natCast, abs_mul, abs_mul, abs_neg]
  calc
    _ ≤ (p.X^180 * (2*p.X^10080)) * (4*p.X^69000) :=
      mul_le_mul (mul_le_mul hh' hsr (abs_nonneg _) (pow_nonneg h0 _))
        hp.A_hi (abs_nonneg _) (by positivity)
    _ = 8 * p.X^79260 := by
      rw [show 79260 = 180 + 10080 + 69000 by rfl, pow_add, pow_add]
      ring
    _ ≤ p.X * p.X^79260 :=
      mul_le_mul_of_nonneg_right (by linarith only [hb]) (pow_nonneg h0 _)
    _ ≤ p.X^80000 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ h1 (by decide)

set_option maxRecDepth 2048 in
theorem subcross_avg (hp : p.OK) (f j : ℕ) {h : ℤ} (hh : h ∈ freq ⌊p.X^180⌋₊) :
    (∑ y ∈ p.Y, ∑ s ∈ p.S, ∑ r ∈ p.S.erase s, ‖p.subcross f j y s r h‖) ≤ p.X^60320 := by
  have h0 : 0 < p.X := lt_of_lt_of_le (show (0 : ℝ) < 1000000 by norm_num) hp.big
  have h2 := avg_hits_two hp.big hp.tau p.Y p.S p.U hp.y_pos hp.Y_card hp.S_card
    hp.u_range hp.U_card (p.z h) (gram_z_bound hp hh)
  have h4 := avg_hits_four hp.big hp.tau p.Y p.S hp.y_pos hp.Y_card
    (fun s hs => ⟨hp.prime s hs, hp.s_big s hs, hp.s_hi s hs⟩) hp.S_card
  have hscale : 0 < p.X^160 := by positivity
  have hb := bilinear_avg hp.big p.Y p.S p.U (p.z h) hp.Y_card hp.S_card h2 h4
    (fun y s r => (p.X^160 : ℝ) • p.subcross f j y s r h) (by
      intro y hy s hs r hr
      rw [norm_smul, Real.norm_of_nonneg hscale.le]
      exact subcross_pow hp hy hs hr f j h)
  simp only [norm_smul, Real.norm_of_nonneg hscale.le, ← mul_sum] at hb
  rw [show 60480 = 160 + 60320 by rfl, pow_add] at hb
  exact (mul_le_mul_iff_right₀ hscale).mp hb

end Slope.Data
