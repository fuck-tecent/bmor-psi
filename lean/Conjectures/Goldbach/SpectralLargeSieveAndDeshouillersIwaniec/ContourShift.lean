import Mathlib

/-!
# Shifting a vertical line integral (assembly Lemma 2.5)

If `f` is holomorphic on the closed strip `a <= Re z <= b`, integrable on both boundary lines,
and tends to `0` uniformly in the strip as `|Im z| -> oo`, then the two vertical line integrals
agree. Proof: Cauchy-Goursat on the rectangle `[a, b] x [-T, T]`
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`); the horizontal sides are at most
`(b - a) eps`, and the vertical sides converge by `intervalIntegral_tendsto_integral`.
No residues arise.
-/

namespace DISoft.SR

open Complex MeasureTheory Filter Topology

theorem integral_vertical_eq_of_strip {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f {z : ℂ | a ≤ z.re ∧ z.re ≤ b})
    (ha : MeasureTheory.Integrable (fun t : ℝ => f (a + t * Complex.I)))
    (hb : MeasureTheory.Integrable (fun t : ℝ => f (b + t * Complex.I)))
    (hdecay : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ |T| → ∀ x ∈ Set.Icc a b,
      ‖f (x + T * Complex.I)‖ ≤ ε) :
    ∫ t : ℝ, f (a + t * Complex.I) = ∫ t : ℝ, f (b + t * Complex.I) := by
  -- the horizontal side at height `T`
  let Hs : ℝ → ℂ := fun T => ∫ x in a..b, f (x + T * I)
  -- vertical sides
  let Va : ℝ → ℂ := fun T => ∫ y in (-T)..T, f (a + y * I)
  let Vb : ℝ → ℂ := fun T => ∫ y in (-T)..T, f (b + y * I)
  have hrect : ∀ T : ℝ, Hs (-T) - Hs T + I • Vb T - I • Va T = 0 := by
    intro T
    have hsub : (Set.uIcc a b ×ℂ Set.uIcc (-T) T) ⊆ {z : ℂ | a ≤ z.re ∧ z.re ≤ b} := by
      intro z hz
      rw [Complex.mem_reProdIm] at hz
      have h1 := hz.1
      rw [Set.uIcc_of_le hab] at h1
      exact h1
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, -T⟩ ⟨b, T⟩
      (hf.mono hsub)
    exact h
  -- the horizontal sides tend to zero
  have hH : Tendsto (fun T : ℝ => Hs (-T) - Hs T) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < ε / (4 * (b - a + 1)) := by
      apply div_pos hε
      linarith
    obtain ⟨T₀, hT₀⟩ := hdecay _ hε'
    refine ⟨max T₀ 0, fun T hT => ?_⟩
    have hT0 : 0 ≤ T := le_trans (le_max_right _ _) hT
    have hTT : T₀ ≤ T := le_trans (le_max_left _ _) hT
    have bound : ∀ S : ℝ, T₀ ≤ |S| → ‖Hs S‖ ≤ ε / (4 * (b - a + 1)) * |b - a| := by
      intro S hS
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      exact hT₀ S hS x (Set.Ioc_subset_Icc_self hx)
    have e1 : |b - a| = b - a := abs_of_nonneg (by linarith)
    have b1 := bound (-T) (by rw [abs_neg, abs_of_nonneg hT0]; exact hTT)
    have b2 := bound T (by rw [abs_of_nonneg hT0]; exact hTT)
    rw [dist_zero_right]
    have hq : ε / (4 * (b - a + 1)) * |b - a| ≤ ε / 4 := by
      rw [e1, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    calc ‖Hs (-T) - Hs T‖ ≤ ‖Hs (-T)‖ + ‖Hs T‖ := norm_sub_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add (b1.trans hq) (b2.trans hq)
      _ < ε := by linarith
  have hVa : Tendsto Va atTop (𝓝 (∫ t : ℝ, f (a + t * I))) :=
    intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hVb : Tendsto Vb atTop (𝓝 (∫ t : ℝ, f (b + t * I))) :=
    intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hlim : Tendsto (fun T : ℝ => Hs (-T) - Hs T + I • Vb T - I • Va T) atTop
      (𝓝 (0 + I • (∫ t : ℝ, f (b + t * I)) - I • (∫ t : ℝ, f (a + t * I)))) :=
    (hH.add (hVb.const_smul I)).sub (hVa.const_smul I)
  have hzero : Tendsto (fun T : ℝ => Hs (-T) - Hs T + I • Vb T - I • Va T) atTop (𝓝 0) := by
    have : (fun T : ℝ => Hs (-T) - Hs T + I • Vb T - I • Va T) = fun _ => (0 : ℂ) := by
      funext T
      exact hrect T
    rw [this]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim hzero
  rw [zero_add, ← smul_sub, smul_eq_mul, mul_eq_zero] at heq
  rcases heq with h | h
  · exact absurd h Complex.I_ne_zero
  · exact (sub_eq_zero.mp h).symm

end DISoft.SR
