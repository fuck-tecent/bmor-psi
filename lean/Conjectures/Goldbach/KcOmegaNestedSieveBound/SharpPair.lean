import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchWeighting
import Conjectures.Goldbach.KcOmegaNestedSieveBound.InputAsymptotics

namespace KcNestedSieve

open Filter
open scoped Topology

noncomputable section

theorem sharp_pair_bound (b : ℤ) (hb : b ≠ 0) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, valid b d → (d : ℝ) ≤ (X : ℝ) ^ (1 / 50000 : ℝ) →
      pairCount b 1 d (X : ℝ) ≤
        (3997 / 1000 : ℝ) * singular b * rho d * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by
  have hS := singular_pos b
  have hpow := log_power_over_power_tendsto 2
    (show 0 < 1 - largePairExponent by norm_num [largePairExponent])
  let c₁ : ℝ := (2 / theta) * (1 + 39521 / 2949120 - 11377 / 624624 + 1 / 10000)
  let c₂ : ℝ := (10001 / 10000) * (21 / 5) * switchedMassCoeff + 1 / 10000
  let logFactor : ℝ := 1 - 1 / 20000
  have hlogFactor : 0 < logFactor := by norm_num [logFactor]
  filter_upwards [input_pair_bound b hb, input_switch_bound b hb (by norm_num : 0 < (1 / 10000 : ℝ)),
    pairCount_from_sifted b, hpow.eventually (gt_mem_nhds (show (0 : ℝ) < singular b / 10000 by positivity)),
    eventually_ge_atTop (2 : ℕ)] with X h₁ h₂ hw hsmall hX
  intro d hd hcut
  let L := Real.log (X : ℝ)
  have hX₁ : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hXp : 0 < (X : ℝ) := by linarith
  have hL : 0 < L := Real.log_pos hX₁
  have hρ := rho_one_le d
  have hρ₀ := rho_nonneg d
  have hZU : zLower (X : ℝ) ≤ zUpper (X : ℝ) := by
    rw [zLower_eq hXp.le, zUpper_eq hXp.le]
    exact Real.rpow_le_rpow_of_exponent_le hX₁.le (by norm_num [theta])
  have h₁' : inputUpper b d X - inputLower b d X / 2 ≤
      c₁ * singular b * rho d * (X : ℝ) / L := h₁ d hd hcut
  have h₂' : inputSwitch b d X ≤ c₂ * singular b * rho d * (X : ℝ) / L := h₂ d hd hcut
  have hWs : inputSifted b d X ≤ (c₁ + c₂ / 2) * singular b * rho d * (X : ℝ) / L := by
    exact (input_chen_bound b d X hZU).trans
      ((add_le_add h₁' (div_le_div_of_nonneg_right h₂' (by norm_num))).trans_eq (by ring))
  have hseed : L ^ 2 ≤ (singular b / 10000) * (X : ℝ) ^ (1 - largePairExponent) :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hXp (1 - largePairExponent))).mp hsmall.le
  have hsmall' : (X : ℝ) ^ largePairExponent ≤
      (1 / 10000) * singular b * rho d * (X : ℝ) / L ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hseed (Real.rpow_nonneg hXp.le largePairExponent)
    rw [mul_assoc (singular b / 10000), ← Real.rpow_add hXp, sub_add_cancel, Real.rpow_one] at h
    apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
    have h' := le_mul_of_one_le_right (show 0 ≤ singular b / 10000 * (X : ℝ) by positivity) hρ
    linarith only [h, h']
  have hLogProduct : 0 < logFactor * L := mul_pos hlogFactor hL
  have hc : (1 / 10000 : ℝ) + (c₁ + c₂ / 2) / logFactor ≤ 3997 / 1000 := by
    norm_num [logFactor, c₁, c₂, theta, switchedMassCoeff]
  calc
    _ ≤ (X : ℝ) ^ largePairExponent + inputSifted b d X / (logFactor * L) := hw d hd.1
    _ ≤ (1 / 10000) * singular b * rho d * (X : ℝ) / L ^ 2 +
        ((c₁ + c₂ / 2) * singular b * rho d * (X : ℝ) / L) / (logFactor * L) := by
      exact add_le_add hsmall' (div_le_div_of_nonneg_right hWs hLogProduct.le)
    _ = ((1 / 10000 : ℝ) + (c₁ + c₂ / 2) / logFactor) * (singular b * rho d * (X : ℝ) / L ^ 2) := by
      field_simp [hL.ne', hlogFactor.ne']
      <;> ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc
      (show 0 ≤ singular b * rho d * (X : ℝ) / L ^ 2 by positivity)).trans_eq (by ring)

end
end KcNestedSieve
