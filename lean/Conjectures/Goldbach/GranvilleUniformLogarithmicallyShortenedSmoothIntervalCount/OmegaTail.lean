import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.OmegaMoment
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.WeightedHarm

open Finset Filter ArithmeticFunction

namespace Slim

private theorem omega_gap {ε z : ℝ} (hz : 0 < z) (hzε : z < ε) :
    z < (1 + ε) * Real.log (1 + z) := by
  have h : 0 < 1 + z := by positivity
  calc
    z = (1 + z) * (1 - (1 + z)⁻¹) := by
      rw [mul_sub, mul_one, mul_inv_cancel₀ h.ne']
      ring
    _ ≤ (1 + z) * Real.log (1 + z) :=
      mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h) h.le
    _ < _ := mul_lt_mul_of_pos_right (by linarith) (Real.log_pos (by linarith))

private theorem omega_growth {ρ z β : ℝ} (hρ : 0 < ρ) (hz : 0 < z) (hβ : z < β)
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, (1 + a * x) ^ z + 1 ≤ ρ * x ^ β := by
  have ht := tendsto_rpow_atTop (sub_pos.mpr hβ)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    ht.eventually (eventually_ge_atTop (((1 + a) ^ z + 1) / ρ))] with x hx hl
  have hx' : 0 < x := by linarith
  calc
    _ ≤ ((1 + a) * x) ^ z + x ^ z := by
      apply add_le_add
      · exact Real.rpow_le_rpow (by positivity) (by linarith) hz.le
      · exact Real.one_le_rpow hx hz.le
    _ = ((1 + a) ^ z + 1) * x ^ z := by
      rw [Real.mul_rpow (by positivity) hx'.le, add_mul, one_mul]
    _ ≤ (x ^ (β - z) * ρ) * x ^ z :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hρ).mp hl) (by positivity)
    _ = ρ * x ^ β := by
      rw [mul_comm _ ρ, mul_assoc, ← Real.rpow_add hx', sub_add_cancel]

private theorem omega_weight_lower {ε z x : ℝ} (hz : 0 < z) (hx : 0 < x)
    {m : ℕ} (hm : (1 + ε) * Real.log x < (m : ℝ)) :
    x ^ ((1 + ε) * Real.log (1 + z)) ≤ (1 + z) ^ m := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hx,
    Real.rpow_def_of_pos (show 0 < 1 + z by positivity), Real.exp_le_exp]
  calc
    _ = ((1 + ε) * Real.log x) * Real.log (1 + z) := by ring
    _ ≤ (m : ℝ) * Real.log (1 + z) :=
      mul_le_mul_of_nonneg_right hm.le (Real.log_nonneg (by linarith))
    _ = _ := mul_comm _ _

/-- A fixed positive moment gives the same exceptional proportion for all
samples satisfying the one-sided divisibility bound at scale Z. -/
theorem omega_tail_count (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ Z : ℕ in atTop, ∀ (S : Finset ℕ) (B E : ℝ), 0 < B → 0 ≤ E →
      E * (Z : ℝ)^2 ≤ B → DivBound S B E Z → ∀ s : ℕ → ℕ,
      (∀ u ∈ S, Squarefree (s u) ∧ s u ∣ u ∧ s u ≤ Z) →
      ((S.filter (fun u => (1 + ε) * Real.log (Real.log (Z : ℝ)) <
        (cardFactors (s u) : ℝ))).card : ℝ) ≤ ρ * B := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (2 : ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hk
  let z := ((2 : ℝ)^k)⁻¹
  have hz : 0 < z := by dsimp [z]; positivity
  let β := (1 + ε) * Real.log (1 + z)
  have hβ : z < β := omega_gap hz hk
  have hlog : Tendsto (fun Z : ℕ => Real.log (Z : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_gt_atTop 0),
    hlog.eventually (omega_growth hρ hz hβ ((2 : ℝ)^k) (by positivity))] with Z hZ hL hbound
  intro S B E hB hE he hd s hs
  let X := Real.log (Z : ℝ)
  let R := S.filter fun u => (1 + ε) * Real.log X < (cardFactors (s u) : ℝ)
  have hZr : 1 ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hErr : E * Z ≤ B := (mul_le_mul_of_nonneg_left (le_self_pow₀ hZr (by decide : 2 ≠ 0)) hE).trans he
  have hX : 0 < X := hL
  have hmoment : harm k Z + 1 ≤ ρ * X ^ β :=
    (add_le_add_left (harm_le k hZ) 1).trans hbound
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hX β)
  calc
    (R.card : ℝ) * X ^ β = ∑ _u ∈ R, X ^ β := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ R, (1 + z)^cardFactors (s u) := by
      apply sum_le_sum
      intro u hu
      exact omega_weight_lower hz hX (mem_filter.mp hu).2
    _ ≤ ∑ u ∈ S, (1 + z)^cardFactors (s u) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ B * harm k Z + E * Z := omega_moment k hE hd s hs
    _ ≤ B * (harm k Z + 1) := by rw [mul_add, mul_one]; exact add_le_add le_rfl hErr
    _ ≤ B * (ρ * X ^ β) := mul_le_mul_of_nonneg_left hmoment hB.le
    _ = _ := by ring

end Slim
