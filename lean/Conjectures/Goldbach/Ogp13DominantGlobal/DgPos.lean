import Conjectures.Goldbach.Ogp13DominantTail.OgTail
import Conjectures.Goldbach.Anon13Positive.Decay

namespace DG

/- Adapted from re_of_dominant in Conjectures.Goldbach.Ogp13DominantTail.OgTail
   and the use of the phase criterion in OgCorrect (Apache-2.0). -/
private theorem nonneg_of_dominance {z v : ℂ} (hr : (z + v).im = 0) (hz : 0 ≤ z.re)
    (hd : ‖v‖ < ‖z‖) : 0 ≤ (z + v).re := by
  rw [Complex.add_im] at hr
  rw [Complex.add_re]
  by_contra! hneg
  have hre : z.re ≤ -v.re := by linarith
  have hi : z.im = -v.im := by linarith
  have hsq := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hd
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hi] at hsq
  nlinarith only [hsq, pow_le_pow_left₀ hz hre 2]

theorem pos (hpow : APos.PowerEstimate) {m t : ℕ} {a w : Fin m → ℂ} {b : Fin t → Polynomial ℂ} {y : Fin t → ℂ}
    {ρ : ℝ} {n : ℕ} (hρ : 0 < ρ) (hm : 0 < m) (hw : ∀ i, ‖w i‖ = 1)
    (hy : ∀ i, ‖y i‖ < ρ) (ha : ∀ i, a i ≠ 0) (hs : AP.Sep w)
    (haa : ∀ i, IsAlgebraic ℚ (a i)) (hwa : ∀ i, IsAlgebraic ℚ (w i))
    (hreal : ∀ n, ((ρ : ℂ)^n * AP.powerSum a w n + OG.expSum y b n).im = 0)
    (he : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ ((ρ : ℂ)^n * AP.powerSum a w n + OG.expSum y b n).re)
    (hdom : ‖OG.expSum y b n‖ < ρ^n * ‖AP.powerSum a w n‖) :
    0 ≤ ((ρ : ℂ)^n * AP.powerSum a w n + OG.expSum y b n).re := by
  have hpass := (OG.tail_iff hρ hm hw hy (APos.decay hpow hm a w hs ha haa hwa hw) hreal).mp he
  apply nonneg_of_dominance (hreal n)
  · rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (pow_pos hρ n).le (hpass n n le_rfl)
  · rwa [norm_mul, norm_pow, Complex.norm_of_nonneg hρ.le]

end DG
