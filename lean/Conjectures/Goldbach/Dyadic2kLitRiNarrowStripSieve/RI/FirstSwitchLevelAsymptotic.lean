import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.DyadicSwitchDesign
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.SwitchTotient

/-! The dyadic first-switch level loses a bounded factor compared with the
real quotient, uniformly across the first prime band. -/

open Filter Finset

namespace Dyadic2k.RI
noncomputable section

theorem firstSwitchLevel_eventually_lower {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in atTop, ∀ q ∈ switchPrimeBand ((2 ^ k : ℕ) : ℝ) a middle,
      let H : ℝ := ((2 ^ k : ℕ) : ℝ)
      H ^ (design - Real.log q / Real.log H - ρ) ≤ (firstSwitchLevel k (Nat.log 2 q) : ℝ) := by
  let H (k : ℕ) : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hH : Tendsto H atTop atTop := by
    simpa only [H, Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  have hd : 0 < design - middle := by norm_num [design, middle, b]
  filter_upwards [hH.eventually_gt_atTop 1, ((tendsto_rpow_atTop hd).comp hH).eventually_ge_atTop 8,
    ((tendsto_rpow_atTop hρ).comp hH).eventually_ge_atTop 8] with k hk hbig hρbig q hq
  let t := Real.log (q : ℝ) / Real.log (H k)
  have hH₀ : 0 < H k := zero_lt_one.trans hk
  have hqP := (mem_filter.mp hq).2
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hqP.pos
  have hqPow : H k ^ t = q := by
    rw [Real.rpow_def_of_pos hH₀]
    have he : Real.log (H k) * t = Real.log q := by dsimp [t]; field_simp [(Real.log_pos hk).ne']
    rw [he, Real.exp_log hq₀]
  have hqt := switchPrimeBand_exponent_mem hk hq
  have hqM : (q : ℝ) ≤ H k ^ middle := by
    rw [← hqPow]
    exact Real.rpow_le_rpow_of_exponent_le hk.le hqt.2
  have h8q : 8 * (q : ℝ) ≤ H k ^ design := by
    calc
      _ ≤ 8 * H k ^ middle := mul_le_mul_of_nonneg_left hqM (by norm_num)
      _ ≤ H k ^ (design - middle) * H k ^ middle :=
        mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = _ := by rw [← Real.rpow_add hH₀, sub_add_cancel]
  have hlevel := (firstSwitchLevel_near_quotient hqP.pos h8q).1
  change H k ^ (design - t - ρ) ≤ _
  refine le_trans ?_ hlevel
  rw [Real.rpow_sub hH₀, Real.rpow_sub hH₀, hqPow]
  rw [div_div, mul_comm (q : ℝ)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right hρbig hq₀.le)

theorem firstSwitchLevel_eventually_ge (K : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ q ∈ switchPrimeBand ((2 ^ k : ℕ) : ℝ) a middle,
      K ≤ firstSwitchLevel k (Nat.log 2 q) := by
  let H (k : ℕ) : ℝ := ((2 ^ k : ℕ) : ℝ)
  let ρ := (design - middle) / 2
  have hρ : 0 < ρ := by norm_num [ρ, design, middle, b]
  have hH : Tendsto H atTop atTop := by
    simpa only [H, Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [hH.eventually_gt_atTop 1, firstSwitchLevel_eventually_lower hρ,
    ((tendsto_rpow_atTop hρ).comp hH).eventually_ge_atTop (K : ℝ)] with k hk hlevel hK q hq
  have ht := (switchPrimeBand_exponent_mem hk hq).2
  have hh : ρ ≤ design - Real.log q / Real.log (H k) - ρ := by dsimp [ρ]; linarith
  exact_mod_cast hK.trans ((Real.rpow_le_rpow_of_exponent_le hk.le hh).trans (hlevel q hq))

end
end Dyadic2k.RI
