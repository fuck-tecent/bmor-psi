import Mathlib
import Conjectures.Tfc.Tf023.BubbleNondegeneracy
import Conjectures.Tfc.Tf023.PeakAndAligned

open MeasureTheory Set Filter TF022Prior
open scoped Topology

namespace TfcTf023

/-! ### Part 2: Weighted Compactness and Exact Non-Zero Limit Mode -/

structure WeightedLimit (N : ℕ) (α p : ℝ) (q : ℕ → ℝ) (u₁ u₂ : ℕ → Euc N → ℝ)
    (D : AlignedData N α p q u₁ u₂) where
  φ : ℕ → ℕ
  hφ : StrictMono φ
  s : ℕ → ℝ
  hs_pos : ∀ n, 0 < s n
  γ : ℝ
  hγ_ne : γ ≠ 0
  h_unif : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ x : Euc N,
    let j := φ n
    let M₁ := essSup (u₁ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p) / α)
    let lam := D.R₂ j / D.R₁ j
    let w₁ := fun y => D.v₁ j (ℓ₁ • y) / M₁
    let w₂ := fun y => D.v₂ j ((lam * ℓ₁) • y) / M₁
    let Φ₁ := fun y => TfcTf000.potential ⟨N, α, p, q j⟩ w₁ y
    let Φ₂ := fun y => lam ^ α * TfcTf000.potential ⟨N, α, p, q j⟩ w₂ y
    (1 + ‖x‖ ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) *
      |(Φ₁ x - Φ₂ x) / s n - 2 * γ / (1 + ‖x‖ ^ (2 : ℕ) / (CriticalScale.bubbleScale N α) ^ (2 : ℕ)) ^
        (((N : ℝ) - α) / 2 + 1)| < e
  h_lamN : Tendsto (fun n => ((D.R₂ (φ n) / D.R₁ (φ n)) ^ N - 1) / s n) atTop
    (𝓝 (2 * (N : ℝ) / ((N : ℝ) - α) * γ))

lemma rpow_sub_one_div_scale {N : ℕ} {α L : ℝ} (hα0 : 0 < α)
    {lam s : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) (hs_pos : ∀ n, 0 < s n)
    (hlam_lim : Tendsto lam atTop (𝓝 1))
    (hβ : Tendsto (fun n => (1 - (lam n) ^ α) / s n) atTop (𝓝 L)) :
    Tendsto (fun n => ((lam n) ^ N - 1) / s n) atTop (𝓝 (-((N : ℝ) / α) * L)) := by
  have hd : HasDerivAt (fun t : ℝ => t ^ ((N : ℝ) / α)) ((N : ℝ) / α) 1 := by
    have h1 := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := (N : ℝ) / α) (Or.inl one_ne_zero)
    simpa using h1
  have hu_lim : Tendsto (fun n => (lam n) ^ α) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp hlam_lim
  have hslope_lim : Tendsto (fun t : ℝ => (t ^ ((N : ℝ) / α) - 1) / (t - 1)) (𝓝[≠] 1) (𝓝 ((N : ℝ) / α)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr fun t => by simp [slope_def_field]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := |L| + 1
  have hM_pos : 0 < M := by positivity
  have h1 := Metric.tendsto_nhdsWithin_nhds.mp hslope_lim (ε / (2 * M)) (by positivity)
  obtain ⟨δ, hδ_pos, hδ_est⟩ := h1
  have hβ_ev := (Metric.tendsto_atTop.mp hβ) (min (ε / (2 * ((N : ℝ) / α + 1))) 1)
    (lt_min (by positivity) zero_lt_one)
  have hu_ev := (Metric.tendsto_atTop.mp hu_lim) δ hδ_pos
  obtain ⟨N₁, hN₁⟩ := hβ_ev
  obtain ⟨N₂, hN₂⟩ := hu_ev
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hβn := hN₁ n ((le_max_left _ _).trans hn)
  have hun := hN₂ n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq] at hβn hun ⊢
  have hpow_eq : ((lam n) ^ α) ^ ((N : ℝ) / α) = (lam n) ^ N := by
    rw [← Real.rpow_mul (hlam_pos n).le, mul_div_cancel₀ _ hα0.ne', Real.rpow_natCast]
  by_cases hu1 : (lam n) ^ α = 1
  · have hlamN1 : (lam n) ^ N = 1 := by rw [← hpow_eq, hu1, Real.one_rpow]
    rw [hlamN1, sub_self, zero_div]
    rw [hu1, sub_self, zero_div] at hβn
    have hL_lt : |L| < ε / (2 * ((N : ℝ) / α + 1)) := by
      have : |0 - L| < ε / (2 * ((N : ℝ) / α + 1)) := lt_of_lt_of_le hβn (min_le_left _ _)
      simpa using this
    rw [zero_sub, abs_neg, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    calc (N : ℝ) / α * |L| ≤ ((N : ℝ) / α + 1) * |L| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < ((N : ℝ) / α + 1) * (ε / (2 * ((N : ℝ) / α + 1))) :=
          mul_lt_mul_of_pos_left hL_lt (by positivity)
      _ = ε / 2 := by field_simp [show (N : ℝ) / α + 1 ≠ 0 by positivity]
      _ < ε := half_lt_self hε
  · have hslope_n : |((lam n) ^ N - 1) / ((lam n) ^ α - 1) - (N : ℝ) / α| < ε / (2 * M) := by
      have h := hδ_est hu1 (by simpa [Real.dist_eq] using hun)
      simpa [Real.dist_eq, hpow_eq] using h
    have hβ_bd : |(1 - (lam n) ^ α) / s n| ≤ M := by
      have hlt1 : |(1 - (lam n) ^ α) / s n - L| < 1 := lt_of_lt_of_le hβn (min_le_right _ _)
      have htri := abs_sub_abs_le_abs_sub ((1 - (lam n) ^ α) / s n) L
      dsimp only [M]; linarith
    have hβ_err : |(1 - (lam n) ^ α) / s n - L| < ε / (2 * ((N : ℝ) / α + 1)) :=
      lt_of_lt_of_le hβn (min_le_left _ _)
    have hsplit : ((lam n) ^ N - 1) / s n - -((N : ℝ) / α) * L =
        -(((lam n) ^ N - 1) / ((lam n) ^ α - 1) - (N : ℝ) / α) * ((1 - (lam n) ^ α) / s n) -
        ((N : ℝ) / α) * ((1 - (lam n) ^ α) / s n - L) := by
      have hne : (lam n) ^ α - 1 ≠ 0 := sub_ne_zero.mpr hu1
      field_simp [hne, (hs_pos n).ne']; ring
    rw [hsplit]
    calc _ ≤ |-(((lam n) ^ N - 1) / ((lam n) ^ α - 1) - (N : ℝ) / α) * ((1 - (lam n) ^ α) / s n)| +
            |((N : ℝ) / α) * ((1 - (lam n) ^ α) / s n - L)| := abs_sub _ _
      _ = |((lam n) ^ N - 1) / ((lam n) ^ α - 1) - (N : ℝ) / α| * |(1 - (lam n) ^ α) / s n| +
            ((N : ℝ) / α) * |(1 - (lam n) ^ α) / s n - L| := by
            rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (N : ℝ) / α by positivity)]
      _ < (ε / (2 * M)) * M + ((N : ℝ) / α + 1) * (ε / (2 * ((N : ℝ) / α + 1))) := by
            have hterm1 : |((lam n) ^ N - 1) / ((lam n) ^ α - 1) - (N : ℝ) / α| *
                |(1 - (lam n) ^ α) / s n| < (ε / (2 * M)) * M :=
              (mul_le_mul_of_nonneg_left hβ_bd (abs_nonneg _)).trans_lt
                (mul_lt_mul_of_pos_right hslope_n hM_pos)
            have hterm2 : (N : ℝ) / α * |(1 - (lam n) ^ α) / s n - L| <
                ((N : ℝ) / α + 1) * (ε / (2 * ((N : ℝ) / α + 1))) :=
              (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans_lt
                (mul_lt_mul_of_pos_left hβ_err (by positivity))
            linarith
      _ = ε := by
            have h1 : (ε / (2 * M)) * M = ε / 2 := by field_simp [hM_pos.ne']
            have h2 : ((N : ℝ) / α + 1) * (ε / (2 * ((N : ℝ) / α + 1))) = ε / 2 := by
              field_simp [show (N : ℝ) / α + 1 ≠ 0 by positivity]
            rw [h1, h2, add_halves]

end TfcTf023
