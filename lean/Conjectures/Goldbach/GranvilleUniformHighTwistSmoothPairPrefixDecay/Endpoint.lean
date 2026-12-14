import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortDefs
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.PhaseDilation
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai39

open Filter Finset DyadicChowlaOai007.TwoPointCorrelations
open DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
namespace GranTwist
noncomputable section

/-- The two uniform estimates are used at the same scale. -/
theorem from_estimates
    (hpair : ∃ (A : ℕ) (W : ℝ), 1000 ≤ A ∧ 10 ≤ W ∧
      ∀ (h : ℕ), 0 < h → ∀ B : ℝ, 0 < B →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ X : ℝ, Real.exp (L ^ A) ≤ X →
      ∀ f g : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
        Dilation f g L → WindowBound f B X L →
        ‖smoothMean f g h X‖ ≤ C * Real.exp (-(primeSupplyCount W L : ℝ)))
    (hshort : ∀ A : ℕ, 1000 ≤ A →
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ L : ℝ in atTop,
      ∀ N Y T : ℝ, Real.exp (L^A) ≤ N → N ≤ Real.exp (2 * L^A) →
      N ≤ Y → Y ≤ N * L →
      N ^ (11/10:ℝ) ≤ |T| → |T| ≤ N^3 →
      ∀ f : ℕ → ℂ, good f → primePhase f (Real.exp (2*L)) T →
        WindowBound f B Y L) : (by
  classical
  exact ∃ A ζ : ℝ, 2 ≤ A ∧ 0 < ζ ∧
    ∀ (θ : ℝ) (h : ℕ), 0 < θ → θ < 1 → 0 < h →
      ∃ C N₀ : ℝ, 0 < C ∧ 2 ≤ N₀ ∧
        ∀ (N Y T : ℝ) (u v : Bool), N₀ ≤ N → N ≤ Y →
          Y ≤ N * (Real.log N) ^ (1 / A) →
          N ^ (11 / 10 : ℝ) ≤ |T| → |T| ≤ N ^ (3 : ℕ) →
            let s : Bool → ℕ → ℂ := fun b n =>
              if b then
                if n ∈ Nat.smoothNumbers (⌊N ^ θ⌋₊ + 1) then 1 else 0
              else 1
            ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
              s u n * s v (n + h) *
                Complex.exp (((T * Real.log (((n+h : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I)‖
              ≤ C * Y / ((Real.log N) ^ (1 / A)) ^ ζ) := by
  classical
  obtain ⟨A,W,hA,hW,hc⟩ := hpair
  have hAp : 0 < A := by omega
  have hWp : 0 < W := by linarith
  refine ⟨(A:ℝ), 1 / (1200 * W), ?_, by positivity, ?_⟩
  · exact_mod_cast (show 2 ≤ A by omega)
  intro θ h hθ _ hh
  obtain ⟨B,hB,hshort⟩ := hshort A hA
  obtain ⟨C,hC,hmean⟩ := hc h hh B hB
  have hlarge := (final_log_scale_tendsto A hAp).eventually
    ((hshort.and hmean).and (eventually_ge_atTop 1))
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((small_prime_range θ hθ A hA).and hlarge)
  refine ⟨C * Real.exp 1, max 2 U, by positivity, le_max_left .., ?_⟩
  intro N Y T u v hN hNY hY ht₁ ht₂
  have hN2 := (le_max_left ..).trans hN
  have hYp : 0 < Y := by linarith
  let L := Real.log N ^ (1 / (A : ℝ))
  obtain ⟨hcut,⟨hwindow, hpair⟩,hL⟩ := hU N ((le_max_right ..).trans hN)
  have hL1 : 1 ≤ L := hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have he : Real.exp (L^A) = N := final_log_scale_exact N A (by linarith) hAp.ne'
  have he2 : N ≤ Real.exp (2 * L^A) := he.ge.trans (Real.exp_le_exp.mpr
    (by linarith only [pow_nonneg hL0.le A]))
  have hb : WindowBound (g N θ (-T) u) B Y L := by
    refine hwindow N Y (-T) he.le he2 hNY hY (by rwa [abs_neg]) (by rwa [abs_neg])
      _ ⟨norm_g_le N θ (-T) u,g_mul N θ (-T) u⟩ ?_
    intro p hp hps
    apply g_prime _ _ hp
    exact (hps.trans (Real.exp_le_exp.mpr
      (show 2 * L ≤ 102 * L by linarith only [hL0]))).trans hcut
  have hm := hpair Y (he.le.trans hNY) (g N θ (-T) u) (g N θ T v)
    (norm_g_le N θ (-T) u) (norm_g_le N θ T v) (g_dilation T u v hcut) hb
  have hs := primeSupplyCount_saving L W hL1 hWp
  calc
    _ = Y * ‖smoothMean (g N θ (-T) u) (g N θ T v) h Y‖ :=
      sum_norm_eq N Y θ T u v h hYp
    _ ≤ Y * (C * (Real.exp 1 * L ^ (-(1 / (1200 * W)) : ℝ))) :=
      mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hs hC.le)) hYp.le
    _ = C * Real.exp 1 * Y / L ^ ((1:ℝ) / (1200 * W)) := by
      rw [Real.rpow_neg hL0.le, div_eq_mul_inv (C * Real.exp 1 * Y)]
      ring

end
end GranTwist
