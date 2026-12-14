import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchingBoxes
import Conjectures.Goldbach.KcOmegaNestedSieveBound.RectanglePrimeBound
import Conjectures.Goldbach.KcOmegaNestedSieveBound.SieveScale

namespace KcNestedSieve

open Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

lemma tendsto_switchN : Tendsto switchN atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop n] with X hX
  exact hX.trans (show X ≤ 20 * X by omega)

lemma tendsto_switchWidth : Tendsto switchWidth atTop (𝓝 0) :=
  ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 20)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).comp tendsto_switchN

lemma switch_box_scale :
    ∀ᶠ X : ℕ in atTop,
      (∀ p ∈ band (X : ℝ), ∃ j ∈ switchBoxes X, switchL X j ≤ p ∧ p ≤ switchU X j) ∧
      (∀ j ∈ switchBoxes X, RectangleRange (switchN X) (switchM X j) (switchL X j) (switchU X j) ∧
        (switchM X j : ℝ) * (switchU X j : ℝ) ≤ (X : ℝ) * (1 + switchWidth X) ∧
        zLower (X : ℝ) / 2 ≤ (switchL X j : ℝ) ∧ (switchU X j : ℝ) < 2 * zUpper (X : ℝ)) ∧
      ((switchBoxes X).card : ℝ) ≤ 4 * Real.log (switchN X : ℝ) ^ (21 : ℕ) + 2 := by
  have hg := tendsto_switchN.eventually
    (box_geometry (ε := 1 / 20) (τ := 1 / 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hc := tendsto_switchN.eventually
    (box_count (ε := 1 / 20) (τ := 1 / 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hlo := const_rpow_lt_rpow (a := 1 / 7) (c := theta * (4 / 13)) (by norm_num [theta])
    ((20 : ℝ) ^ (1 / 7 : ℝ))
  filter_upwards [hg, hc, hlo, tendsto_switchWidth.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop (2 : ℕ)] with X hg hc hlo hw hX
  have hX' : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hX₀ : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
  have hN₀ : 1 ≤ switchN X := show 1 ≤ 20 * X by omega
  have hN : (switchN X : ℝ) = 20 * (X : ℝ) := by push_cast; rfl
  have hδ : 0 < pan_delta (switchN X) := hg.2.2.1
  have hu : zUpper (X : ℝ) < pan_Rhi (switchN X) (1 / 20) := by
    unfold pan_Rhi
    rw [hN, show 1 / 20 * (20 * (X : ℝ)) = (X : ℝ) by ring, zUpper_eq hX₀, Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt hX' (by norm_num [theta])
  have hl : pan_Rlo (switchN X) (1 / 7) < zLower (X : ℝ) := by
    unfold pan_Rlo
    rw [hN, Real.mul_rpow (by norm_num) hX₀, zLower_eq hX₀]
    exact hlo
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpr, hp₀, hp₁⟩ := mem_band_prime hp
    obtain ⟨j, hj, hL, hU⟩ := box_cover hN₀ hpr hδ (hl.le.trans hp₀) (hp₁.trans hu)
    exact ⟨j, mem_filter.mpr ⟨hj, p, hp, hL, hU⟩, hL, hU⟩
  · intro j hj
    obtain ⟨hjR, p, hp, hL, hU⟩ := mem_filter.mp hj
    obtain ⟨hM, hU', hLower, hwidth, hUpper⟩ := hg.2.2.2.2 j (mem_range.mp hjR)
    have hwp : 0 ≤ switchWidth X := Real.rpow_nonneg (Real.log_nonneg (by
      exact_mod_cast hN₀)) _
    have hLpos : 0 < (switchL X j : ℝ) := by exact_mod_cast (Nat.succ_pos _)
    have hM' : (switchM X j : ℝ) ≤ (X : ℝ) / (switchL X j : ℝ) := by
      change (⌊(1 / 20 : ℝ) * (switchN X : ℝ) / ((pan_L (switchN X) (1 / 20) (1 / 7) j : ℝ) + 1)⌋₊ : ℝ) ≤ _
      rw [hN, show (1 / 20 : ℝ) * (20 * (X : ℝ)) = (X : ℝ) by ring, ← Nat.cast_succ]
      exact Nat.floor_le (div_nonneg hX₀ hLpos.le)
    have hprod : (switchM X j : ℝ) * (switchU X j : ℝ) ≤ (X : ℝ) * (1 + switchWidth X) := by
      calc
        _ ≤ ((X : ℝ) / (switchL X j : ℝ)) * ((switchL X j : ℝ) * (1 + switchWidth X)) :=
          mul_le_mul hM' hwidth (Nat.cast_nonneg _) (div_nonneg hX₀ hLpos.le)
        _ = _ := by field_simp
    have hwp₂ : 1 + switchWidth X ≤ 2 := by
      change switchWidth X < 1 at hw
      linarith
    have hprodN : (switchM X j : ℝ) * (switchU X j : ℝ) ≤ (switchN X : ℝ) := by
      rw [hN]
      exact hprod.trans ((mul_le_mul_of_nonneg_left hwp₂ hX₀).trans (by linarith))
    have hp₀ := (mem_band_prime hp).2.1
    have hp₁ := (mem_band_prime hp).2.2
    have hL' : (switchL X j : ℝ) ≤ (p : ℝ) := by exact_mod_cast hL
    have hU₀ : (p : ℝ) ≤ (switchU X j : ℝ) := by exact_mod_cast hU
    have hw' : (switchU X j : ℝ) ≤ 2 * (switchL X j : ℝ) :=
      hwidth.trans ((mul_le_mul_of_nonneg_left hwp₂ hLpos.le).trans_eq (mul_comm _ _))
    exact ⟨⟨hprodN, hM, hU', hLower, hwidth, hUpper⟩, hprod,
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith only [hp₀, hU₀, hw']),
      (hw'.trans (by linarith : 2 * (switchL X j : ℝ) ≤ 2 * (p : ℝ))).trans_lt (by linarith)⟩
  · refine le_trans ?_ hc
    exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq (card_range _)

end
end KcNestedSieve
