import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortAll
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortCauchy
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortParams
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.CenteringDefs

/-! Uniform short exponential sums at the scale used in the centering argument. -/

namespace GranTwist

open Mr2016 Filter DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge

theorem short_sum (hGRH : GRH) (A : ℕ) (hA : 1000 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ L : ℝ in atTop,
    ∀ N Y T : ℝ, Real.exp (L^A) ≤ N → N ≤ Real.exp (2 * L^A) →
    N ≤ Y → Y ≤ N * L →
    N ^ (11/10:ℝ) ≤ |T| → |T| ≤ N^3 →
    ∀ f : ℕ → ℂ, good f → primePhase f (Real.exp (2*L)) T →
      WindowBound f B Y L := by
  obtain ⟨C, hC, hfreq⟩ := short_all hGRH
  obtain ⟨X₀, hx⟩ := eventually_atTop.mp hfreq
  refine ⟨C + 2, by positivity, ?_⟩
  filter_upwards [short_params A hA X₀] with L hL
  intro N Y T hN hN' hY hY' hT hT' f hf hp X D hX hX' hD hD' α
  obtain ⟨h0, h1, hR, ht, ht', hlog⟩ := hL.2 N Y T hN hN' hY hY' hT hT' X D hX hX' hD hD'
  have hp' : primePhase f ((D:ℝ)/2) T :=
    fun p hpr hle => hp p hpr (hle.trans (by linarith only [hD', Nat.cast_nonneg (α := ℝ) D]))
  have hs := hx X h0 ((D:ℝ)/2) hR T ht ht' f hf hp' α
  rw [show ⌊(D:ℝ)/2⌋₊ = D / 2 by
    simpa using (Nat.floor_div_natCast (D:ℝ) 2)] at hs
  exact short_cauchy α hC h1 hL.1 hlog hf.1 hs

end GranTwist
