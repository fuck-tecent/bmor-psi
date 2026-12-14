import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.MinorArc
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortScale
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortMajor

/-! Removing the prime band on the major arcs. -/
noncomputable section

namespace GranTwist
open Mr2016 Filter Real

private theorem ratio_bound {X H : ℝ} (h : shortRange X H) (hs : Scale X H) :
    (Real.log (smallP X) / Real.log (smallQ H))^2 ≤
      300000^2 * Real.log H ^ (-3 / 4 : ℝ) := by
  have hl := hs.lh
  have hl' : 0 < Real.log H := by linarith
  have hx := Real.log_nonneg hs.lx
  have hh := h.1
  have hsq : Real.log (Real.log X) ^ 2 ≤ Real.log H := by
    rcases le_total 1 (Real.log (Real.log X)) with h1 | h1
    · exact (pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 8)).trans h.2.2
    · exact (pow_le_one₀ hx h1).trans hl
  rw [smallP_eq, Real.log_pow, smallQ, Real.log_rpow (by linarith : 0 < H)]
  calc
    _ = 300000^2 * (Real.log (Real.log X) ^ 2 / Real.log H ^ 2) := by
      push_cast
      field_simp
      ring
    _ ≤ 300000^2 * (Real.log H / Real.log H ^ 2) := by gcongr
    _ = 300000^2 * Real.log H ^ (-(1:ℝ)) := by
      rw [Real.rpow_neg hl'.le, Real.rpow_one]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)) (by positivity)

private theorem short_remove :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, shortRange X H → Scale X H →
      ∀ (g : ℕ → ℂ), good g → ∀ α : ℝ,
        expL2 g ⌊X⌋₊ ⌊H⌋₊ α ≤ 2 * expL2 (masked X H g) ⌊X⌋₊ ⌊H⌋₊ α +
          C * Real.log H ^ (-3 / 4 : ℝ) * H^2 * X := by
  obtain ⟨C, hC, hr⟩ := expL2_remove
  refine ⟨C * 300000^2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 10)] with X hX
  intro H h hs g hg α
  have hh := h.1
  have hp : 10 ≤ smallP X := by
    rw [smallP_eq]
    have h1 : 10 ≤ Real.log X := (Real.le_log_iff_exp_le
      (lt_of_lt_of_le (Real.exp_pos _) hX)).mpr hX
    exact h1.trans (le_self_pow₀ hs.lx (by decide))
  have ht : smallQ H ^ 40 ≤ H := by
    rw [smallQ, ← Real.rpow_mul_natCast (by linarith : 0 ≤ H)]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ H)
      (show (1/50:ℝ) * (40:ℕ) ≤ 1 by norm_num)
  have hsub (n : ℕ) : ‖g n - masked X H g n‖ ≤ roughInd (smallP X) (smallQ H) n := by
    rw [masked, hs.ind, roughInd]
    split
    · simpa using hg.1 n
    · simp
  refine (hr X H _ _ α hh hs.HX hp hs.PQ ht g _ hsub).trans ?_
  have hx := lt_of_lt_of_le (Real.exp_pos _) hX
  refine add_le_add le_rfl ?_
  rw [mul_assoc C (300000^2) _]
  have hr' := ratio_bound h hs
  gcongr

/-- The major-arc bound after returning the omitted integers in each short window. -/
theorem major_arcs (hGRH : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, shortRange X H →
      ∀ T : ℝ, X ^ (21/20:ℝ) ≤ |T| → |T| ≤ X^4 →
      ∀ g : ℕ → ℂ, good g → primePhase g H T →
      ∀ (α : ℝ) (a : ℤ) (q : ℕ), 1 ≤ q → (q:ℝ) ≤ wPar H → Int.gcd a q = 1 →
        |α - (a : ℝ) / (q : ℝ)| ≤ wPar H / ((q : ℝ) * H) →
        expL2 g ⌊X⌋₊ ⌊H⌋₊ α ≤ C * Real.log H ^ (-3/4 : ℝ) * H^2 * X := by
  obtain ⟨C, hC, hm⟩ := major_mask hGRH
  obtain ⟨D, hD, hd⟩ := short_remove
  refine ⟨2 * C + D, by positivity, ?_⟩
  filter_upwards [hm, hd, scale] with X hm' hd' hs
  intro H h T hT hT' g hg hp α a q hq hW hc ha
  have hb := hm' H h T hT hT' g hg hp α a q hq hW hc ha
  refine (hd' H h (hs H h) g hg α).trans ?_
  linarith only [hb]

end GranTwist
