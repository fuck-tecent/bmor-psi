import Conjectures.Erdos.EpsMrtL2ShortVariance.Pretentious

namespace MrtShortVariance

open Filter Finset MeasureTheory OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

def unitMean (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ d ∈ Icc 1 N, halaszUnitCorrection f d / (d : ℂ)

private theorem norm_primitive_mul_unitMean_diff (f : ℕ → ℂ) {M N : ℕ} (hMN : M ≤ N)
    (u : ℝ) :
    ‖(∫ x in (0 : ℝ)..M, halaszPowerPhase u x) * (unitMean f M - unitMean f N)‖ ≤
      ∑ d ∈ Icc 1 N, ‖halaszUnitCorrection f d‖ := by
  let J := Icc 1 N
  let K := Icc 1 M
  let Z := ∫ x in (0 : ℝ)..M, halaszPowerPhase u x
  let g := halaszUnitCorrection f
  have hsub : K ⊆ J := Icc_subset_Icc_right hMN
  have he : unitMean f M - unitMean f N = -∑ d ∈ J \ K, g d / (d : ℂ) := by
    have hs := sum_sdiff hsub (f := fun d => g d / (d : ℂ))
    change ∑ d ∈ J \ K, g d / (d : ℂ) + unitMean f M = unitMean f N at hs
    linear_combination hs
  have hZ : ‖Z‖ ≤ M := by
    simpa only [Z, sub_zero, abs_of_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M)] using
      halasz_power_phase_integral_norm u 0 M
  rw [he, mul_neg, norm_neg, mul_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ J \ K, ‖g d‖ := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hdJ, hdK⟩ := mem_sdiff.mp hd
      have hdpos : 0 < d := (mem_Icc.mp hdJ).1
      have hdM : M ≤ d := by
        change d ∉ Icc 1 M at hdK
        rw [mem_Icc] at hdK
        omega
      have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
      have hmd : (M : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdM
      rw [norm_mul, norm_div, Complex.norm_natCast, ← mul_div_assoc]
      apply (div_le_iff₀ hdR).mpr
      simpa only [mul_comm (d : ℝ) ‖g d‖] using
        mul_le_mul_of_nonneg_right (hZ.trans hmd) (norm_nonneg (g d))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun d _ _ => norm_nonneg (g d))

theorem phase_mean_centered_by_unitMean (f : ℕ → ℂ) (hf : Multiplicative f) (hf₁ : f 1 = 1)
    {M N : ℕ} (hMN : M ≤ N) (u : ℝ) :
    ‖halaszPhaseMean f u M - (∫ x in (0 : ℝ)..M, halaszPowerPhase u x) * unitMean f N‖ ≤
      (10 + 9 * |u|) * ∑ d ∈ Icc 1 N, ‖halaszUnitCorrection f d‖ := by
  let Z := ∫ x in (0 : ℝ)..M, halaszPowerPhase u x
  have hm : (halaszPowerPhase u M / (1 + (-u : ℂ) * Complex.I)) * halaszUnitMain f M =
      Z * unitMean f M := by
    rw [show Z = _ from halasz_power_phase_integral u 0 M le_rfl (Nat.cast_nonneg M)]
    simp only [unitMean, halaszUnitMain, Complex.ofReal_natCast, Complex.ofReal_zero, zero_mul,
      sub_zero]
    ring
  have hmain := halasz_phase_mean_main_error f hf hf₁ u M
  rw [hm] at hmain
  have hsum :
      (∑ d ∈ Icc 1 M, ‖halaszUnitCorrection f d‖) ≤
        ∑ d ∈ Icc 1 N, ‖halaszUnitCorrection f d‖ :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hMN) (fun _ _ _ => norm_nonneg _)
  have htail := norm_primitive_mul_unitMean_diff f hMN u
  have he : halaszPhaseMean f u M - Z * unitMean f N =
      (halaszPhaseMean f u M - Z * unitMean f M) + Z * (unitMean f M - unitMean f N) := by
    ring
  change ‖halaszPhaseMean f u M - Z * unitMean f N‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans
    ((add_le_add (hmain.trans (mul_le_mul_of_nonneg_left hsum (by positivity))) htail).trans_eq
      (by ring))

theorem near_twisted_phase_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (f : ℕ → ℂ), f 1 = 1 → Multiplicative f → OneBounded f →
      ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t₀ : ℝ, distanceSquared f N t₀ ≤ Real.log (Real.log N) / 8 →
      let g := halaszTwistedFunction (mrtMissingCoefficient f Q) t₀
      ∀ M : ℕ, M ≤ N → ∀ u : ℝ,
        ‖halaszPhaseMean g u M - (∫ x in (0 : ℝ)..M, halaszPowerPhase u x) * unitMean g N‖ ≤
          C * (1 + |u|) * (N : ℝ) * (Real.log N) ^ (-1 / (8 : ℝ)) := by
  let K := (halaszPrimePowerLogConstant + 1) * Real.exp 8
  have hK : 0 < K := by unfold K halaszPrimePowerLogConstant; positivity
  refine ⟨10 * K, by positivity, ?_⟩
  filter_upwards [halasz_near_correction_mean] with N hN
  intro f hf₁ hfm hf Q hQ hcut t₀ ht₀
  dsimp only
  let g := halaszTwistedFunction (mrtMissingCoefficient f Q) t₀
  intro M hMN u
  have hg : Multiplicative g := halasz_twisted_multiplicative _
    (mrtMissingCoefficient_multiplicative f hfm Q hQ) t₀
  have hg₁ : g 1 = 1 := halasz_twisted_one _ (mrtMissingCoefficient_one f hf₁ Q hQ) t₀
  have hmass : (∑ d ∈ Icc 1 N, ‖halaszUnitCorrection g d‖) ≤
      K * N * (Real.log N) ^ (-1 / (8 : ℝ)) := hN f hf₁ hf Q hQ hcut t₀ ht₀
  have hweight : 10 + 9 * |u| ≤ 10 * (1 + |u|) := by linarith [abs_nonneg u]
  exact (phase_mean_centered_by_unitMean g hg hg₁ hMN u).trans
    ((mul_le_mul hweight hmass (sum_nonneg (fun d _ => norm_nonneg (halaszUnitCorrection g d)))
      (by positivity)).trans_eq (by ring))

end

end MrtShortVariance
