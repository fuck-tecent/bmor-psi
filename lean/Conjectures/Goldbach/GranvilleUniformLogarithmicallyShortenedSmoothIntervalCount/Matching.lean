import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.MatchDensity
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.MatchGrowth
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.MatchHigh
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.MatchSelect
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.MatchStrip
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.MatchZero

/-!
The logarithmic shortening exponent is chosen before the smoothness exponent.
After fixing the latter, a single block length works throughout the moving
window. The matching follows by integrating the variance on the thin strip.
-/

open Finset Filter
open scoped Classical

namespace Slim

theorem matching : ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 < α →
    ∃ (H : ℕ) (b : ℝ), 5 ≤ H ∧ 0 < b ∧ ∀ᶠ N : ℝ in Filter.atTop,
      ∀ c : ℝ, (Real.log (N^2)) ^ (-δ) ≤ c → c ≤ 1 →
      ∃ P : Finset (ℕ × ℕ), Matching N c α H P ∧ b * (c*N) ≤ (P.card : ℝ) := by
  obtain ⟨A, ζ, hA, hζ, ht⟩ :=
    Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay
  obtain ⟨δ, hδ, hsize⟩ := match_growth A ζ hA hζ
  refine ⟨δ, hδ, ?_⟩
  intro α hα
  let θ : ℝ := min α (1 / 2)
  have hθ : 0 < θ := lt_min hα (by norm_num)
  have hθ' : θ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨d₀, hd₀, hd₁, hden⟩ := match_density θ hθ hθ'
  obtain ⟨H, hH, Z₀, hZ₀, hzero⟩ := match_zero d₀ hd₀ hd₁
  obtain ⟨Z₁, _, hden⟩ := hden H hH
  obtain ⟨C, Z₂, hC, _, hhigh⟩ := match_high A ζ θ hA hζ hθ hθ' H hH ht
  have hHp : 0 < H := by omega
  refine ⟨H, d₀ / (12 * (H:ℝ)), hH, by positivity, ?_⟩
  let Z := max Z₀ (max Z₁ Z₂)
  have hz₀ : Z₀ ≤ Z := le_max_left _ _
  have hz₁ : Z₁ ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  have hz₂ : Z₂ ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  filter_upwards [hsize H hH C d₀ Z hC hd₀ (hZ₀.trans hz₀)] with N hsize
  intro c hcl hcu
  obtain ⟨hN, hc, hNZ, hNc, hYZ, hY, hlen, htmax, hK⟩ := hsize c hcl hcu
  obtain ⟨hD, hS⟩ := hden N c hN hc hcu (hz₁.trans hNc) hY
  have hvar := hzero N θ (matchY N c H) hN hθ (hz₀.trans hYZ)
  have hfreq := hhigh N c (hz₂.trans hNZ) hc hcu hlen htmax
  have hKpos : 0 ≤ C * matchY N c H / (matchL A N)^ζ + 4 * H := by
    have hN' : 1 ≤ N := by linarith
    have hlog : 0 ≤ Real.log N := Real.log_nonneg hN'
    unfold matchY matchL
    positivity
  have he := match_strip (matchFlag N θ) N c d₀ (matchD (matchFlag N θ) (matchY N c H)) _
    H hN hc hcu hd₀ hD (min_le_left _ _) hKpos hH hvar hfreq hK
  exact match_select N c α θ d₀ _ H hN hc hcu hθ (min_le_left _ _) hd₀ hD hH hS he

end Slim
