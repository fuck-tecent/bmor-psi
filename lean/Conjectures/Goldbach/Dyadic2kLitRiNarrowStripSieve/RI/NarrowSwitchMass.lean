import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.SwitchTotient
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.NarrowSelbergUpper
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.NumericalMargin

/-! Integrate the uniform Selberg estimate across the exact narrow prime band. -/

open scoped BigOperators
open Filter MeasureTheory

namespace Dyadic2k.RI

open Dyadic2k.P3star (twinConstant twinConstant_pos selbergDenominator)

noncomputable def narrowSwitchProfile (t : ℝ) : ℝ := 4 * twinConstant / (low - t)

private theorem narrowSwitchProfile_nonneg_le {t : ℝ} (ht : t ∈ Set.Icc middle b) :
    0 ≤ narrowSwitchProfile t ∧ narrowSwitchProfile t ≤ 4 * twinConstant / (low - b) := by
  have hgap : 0 < low - b := by norm_num [low, b]
  have hdiff : low - b ≤ low - t := sub_le_sub_left ht.2 _
  have hmul : 0 ≤ 4 * twinConstant := mul_nonneg (by norm_num) twinConstant_pos.le
  exact ⟨div_nonneg hmul (hgap.le.trans hdiff), div_le_div_of_nonneg_left hmul hgap hdiff⟩

theorem narrowSwitch_normalized_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      let H : ℝ := ((2 ^ k : ℕ) : ℝ)
      Real.log H * (∑ r ∈ oddModuli (sieveLevel k),
        switchCoeff (cutoffMid k) (cutoffHi k) (narrowSelbergUpper (lowLevel k)) r / (r.totient : ℝ)) ≤
        (∫ t in middle..b, narrowSwitchProfile t / t) + ε := by
  let H (k : ℕ) : ℝ := ((2 ^ k : ℕ) : ℝ)
  let w (k p : ℕ) := Real.log (H k) / selbergDenominator (narrowSelbergRadius (lowLevel k) p)
  let D (t : ℝ) := (4 * twinConstant) / (low - t) ^ 2
  have hm : 0 < middle := by norm_num [middle, b]
  have hmb : middle ≤ b := by norm_num [middle]
  have hgap : 0 < low - b := by norm_num [low, b]
  have hH : Tendsto H atTop atTop := by
    simpa only [H, Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  have hkK : 0 ≤ 4 * twinConstant / (low - b) :=
    div_nonneg (mul_nonneg (by norm_num) twinConstant_pos.le) hgap.le
  have hprofile (t : ℝ) (ht : t ∈ Set.uIcc middle b) : HasDerivAt narrowSwitchProfile (D t) t := by
    rw [Set.uIcc_of_le hmb] at ht
    have hden : 0 < low - t := hgap.trans_le (sub_le_sub_left ht.2 _)
    have hh : HasDerivAt (fun u : ℝ => low - u) (0 - 1) t :=
      (hasDerivAt_const t low).sub (hasDerivAt_id t)
    have h := (hasDerivAt_const t (4 * twinConstant)).div hh hden.ne'
    convert h using 1
    · funext x
      rfl
    · simp [D]
  have hD : ContinuousOn D (Set.Icc middle b) := by
    have hh : ContinuousOn (fun t : ℝ => (low - t) ^ 2) (Set.Icc middle b) :=
      (continuousOn_const.sub continuousOn_id).pow 2
    refine ContinuousOn.div (f := fun _ : ℝ => 4 * twinConstant)
      (g := fun t : ℝ => (low - t) ^ 2) continuousOn_const hh ?_
    intro x hx
    exact pow_ne_zero 2 (hgap.trans_le (sub_le_sub_left hx.2 low)).ne'
  have hw (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k : ℕ in atTop,
      ∀ p ∈ switchPrimeBand (H k) middle b,
        w k p ≤ narrowSwitchProfile (Real.log p / Real.log (H k)) + δ := by
    filter_upwards [hH.eventually_gt_atTop 1, narrowSelbergUpper_uniform (mul_pos hδ hgap)] with k hk₀ hk p hp
    obtain ⟨hp', hprime⟩ := Finset.mem_filter.mp hp
    have hpI := Finset.mem_Ico.mp hp'
    have hband : inBand (cutoffMid k) (cutoffHi k) p := ⟨hprime, hpI.1, hpI.2⟩
    obtain ⟨_, _, herr⟩ := hk p hband
    let t := Real.log p / Real.log (H k)
    have ht : t ∈ Set.Icc middle b := switchPrimeBand_exponent_mem hk₀ hp
    have hLog : 0 < Real.log (H k) := Real.log_pos hk₀
    have hpR : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hH₀ : 0 < H k := by linarith
    have heq : Real.log (H k ^ (499 / 1000 : ℝ) / (p : ℝ)) = (low - t) * Real.log (H k) := by
      rw [Real.log_div (Real.rpow_pos_of_pos hH₀ _).ne' hpR.ne', Real.log_rpow hH₀]
      dsimp [low, t]
      field_simp [hLog.ne']
    have hbase : (low - t) * w k p ≤ 4 * twinConstant + δ * (low - b) := by
      have hh := le_of_abs_le herr
      change Real.log (H k ^ (499 / 1000 : ℝ) / (p : ℝ)) /
        selbergDenominator (narrowSelbergRadius (lowLevel k) p) - 4 * twinConstant ≤ _ at hh
      rw [heq, mul_div_assoc] at hh
      linarith only [hh]
    have hdiff : low - b ≤ low - t := sub_le_sub_left ht.2 _
    have ht₀ : 0 < low - t := hgap.trans_le hdiff
    have hh := mul_le_mul_of_nonneg_left hdiff hδ.le
    calc
      _ ≤ (4 * twinConstant + δ * (low - b)) / (low - t) :=
        (le_div_iff₀ ht₀).mpr (by simpa only [mul_comm] using hbase)
      _ ≤ (4 * twinConstant + δ * (low - t)) / (low - t) :=
        div_le_div_of_nonneg_right (add_le_add le_rfl hh) ht₀.le
      _ = _ := by simp [narrowSwitchProfile, t, add_div, ht₀.ne']
  have hmain := switchTotient_eventually_le hH hm hmb hkK hprofile hD
    (fun _ ht => narrowSwitchProfile_nonneg_le ht) w hw ε hε
  filter_upwards [hmain, hH.eventually_gt_atTop 1, eventually_ge_atTop (64 : ℕ),
    narrowSelbergUpper_eventually_switch_totient_sum] with k hk hk₀ hk64 hsum
  have hz₀ : 3 ≤ ⌈H k ^ middle⌉₊ := (dyadic_level_data hk64).2.2.1
  have hz₁ : ⌈H k ^ b⌉₊ ≤ sieveLevel k + 1 := by
    apply Nat.ceil_le.mpr
    have hpow : H k ^ b ≤ H k ^ (14 / 25 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk₀.le (by norm_num [b])
    refine hpow.trans ?_
    simpa only [sieveLevel, H, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one (H k ^ (14 / 25 : ℝ))).le
  have heq := switchPrimeBand_eq_filtered_oddModuli hz₀ hz₁
  change Real.log (H k) * (∑ r ∈ oddModuli (sieveLevel k),
    switchCoeff (cutoffMid k) (cutoffHi k) (narrowSelbergUpper (lowLevel k)) r / (r.totient : ℝ)) ≤ _
  have hsum' : (∑ r ∈ oddModuli (sieveLevel k),
      switchCoeff (cutoffMid k) (cutoffHi k) (narrowSelbergUpper (lowLevel k)) r / (r.totient : ℝ)) =
      ∑ p ∈ switchPrimeBand (H k) middle b,
        (1 / (p.totient : ℝ)) * (1 / selbergDenominator (narrowSelbergRadius (lowLevel k) p)) := by
    rw [heq]
    calc
      _ = ∑ r ∈ oddModuli (sieveLevel k), (1 / (r.totient : ℝ)) *
          switchCoeff (cutoffMid k) (cutoffHi k) (narrowSelbergUpper (lowLevel k)) r := by
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = _ := hsum
  rw [hsum', Finset.mul_sum]
  convert hk using 1
  apply Finset.sum_congr rfl
  intro p _
  dsimp [w]
  ring

end Dyadic2k.RI
