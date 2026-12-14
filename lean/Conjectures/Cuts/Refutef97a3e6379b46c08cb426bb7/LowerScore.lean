import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.Lower

noncomputable section
namespace PreGcd
open Finset Real Filter

/-- The proposed lower bound would survive averaging over every fixed progression,
with a positive coefficient independent of the modulus. -/
theorem score_lower {N₀ : ℕ}
    (h : ∀ N : ℕ, N₀ ≤ N → Even N →
      ((S N).card:ℝ)^2 * Real.log N ≤ 100*score N) :
    ∃ b : ℝ, 0 < b ∧ ∀ W : ℕ, Suitable W → ∀ᶠ X : ℕ in atTop,
      b * (X:ℝ)^3 / W / Real.log X ^ 3 ≤
        ∑ t ∈ times W X, score (target W t) := by
  obtain ⟨c,hc,hm⟩ := lower_goal
  refine ⟨c^2/200, by positivity, fun W hW => ?_⟩
  have hw : (0:ℝ)<W := by exact_mod_cast hW.1
  filter_upwards [hm W hW, eventually_ge_atTop (4*N₀), eventually_ge_atTop 16] with X hx h₀ h₁
  have hx16 : (16:ℝ) ≤ X := by exact_mod_cast h₁
  have x0 : (0:ℝ)<X := by linarith
  have hlog := Real.log_pos (show 1<(X:ℝ) by linarith)
  let m := fun t => ((S (target W t)).card:ℝ)
  have individual (t : ℕ) (ht : t ∈ times W X) :
      m t ^ 2 * Real.log X ≤ 200 * score (target W t) := by
    obtain ⟨hX,he⟩ := (mem_filter.mp ht).2
    have hyp := h (target W t) (by omega) he
    have hx' : (X:ℝ) ≤ 4 * (target W t : ℝ) := by exact_mod_cast hX
    have hl : Real.log X ≤ 2 * Real.log (target W t) := by
      have hy : (4:ℝ) ≤ target W t := by linarith
      have hpow : (X:ℝ) ≤ (target W t : ℝ)^2 := by nlinarith
      simpa using Real.log_le_log x0 hpow
    change m t ^ 2 * Real.log (target W t) ≤ _ at hyp
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (m t))]
  have hs := sum_le_sum individual
  rw [← sum_mul, ← mul_sum] at hs
  have hcard : ((times W X).card : ℝ) ≤ (X:ℝ)/W := by
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.cast_div_le
  have hsq : (c*(X:ℝ)^2/W/Real.log X^2)^2 ≤ ((X:ℝ)/W) *
      (200 * ∑ t ∈ times W X, score (target W t)) / Real.log X := by
    refine (pow_le_pow_left₀ (by positivity) hx 2).trans ?_
    refine (sq_sum_le_card_mul_sum_sq (s := times W X) (f := m)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul hcard ((le_div_iff₀ hlog).mpr hs) (sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)
  field_simp at hsq ⊢
  nlinarith

end PreGcd
