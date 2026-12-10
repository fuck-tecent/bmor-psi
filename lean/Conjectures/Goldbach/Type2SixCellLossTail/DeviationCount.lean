import Main
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.DeviationPowerSaving

namespace SixCellResearch

open Filter Finset Goldbach.GlobalDeviation
open scoped Topology

private theorem eventual_endpoint : ∀ᶠ n : ℕ in atTop, endpoint n < 1 / 576 := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := Real.tendsto_sqrt_atTop.comp hlog
  filter_upwards [hs.eventually_gt_atTop (Real.log 576)] with n hn
  change Real.log 576 < Real.sqrt (Real.log (n : ℝ)) at hn
  unfold endpoint
  rw [Real.exp_neg, one_div]
  apply (inv_lt_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 576)).2
  simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 576)] using Real.exp_lt_exp.mpr hn

theorem count_of_signed_comparison (K : ℕ → ℝ)
    (hcompare : ∀ᶠ n : ℕ in atTop, Even n → K n < -(n : ℝ) / 288 →
      Rprime n - (n : ℝ) * S n < -(n : ℝ) / 576) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Ioc X (2 * X)).filter (fun n => Even n ∧ K n < -(n : ℝ) / 288)).card : ℝ)
        ≤ C * (X : ℝ) ^ (1 / 2 - δ) := by
  classical
  obtain ⟨C, hC, hcount⟩ :=
    deviation_power_saving (-1) (Or.inr rfl) LFunction_eq_zero_re
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcompare.and eventual_endpoint)
  refine ⟨1 / 100, C, by norm_num, by norm_num, hC, max 3 N, ?_⟩
  intro X hX
  have hX3 := (le_max_left 3 N).trans hX
  have hXN := (le_max_right 3 N).trans hX
  have hsub : (Ioc X (2 * X)).filter (fun n => Even n ∧ K n < -(n : ℝ) / 288)
      ⊆ deviationSet (-1) X := by
    intro n hn
    obtain ⟨hI, he, hk⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hI
    obtain ⟨hdev, hep⟩ := hN n (hXN.trans hlo.le)
    have herror := hdev he hk
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hthreshold := mul_lt_mul_of_pos_left hep hn0
    exact mem_deviationSet.mpr ⟨⟨hlo.le, hhi⟩, he, by linarith⟩
  calc
    _ ≤ ((deviationSet (-1) X).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ _ := by convert hcount X hX3 using 1 <;> norm_num

end SixCellResearch
