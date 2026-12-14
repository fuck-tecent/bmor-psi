import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMMajor
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMParseval
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23PrimePowers
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMSingularIntegral
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.Field23

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold.NP
open MajorMethod

variable {K : Type} [Field K] [NumberField K]

theorem ternary_of_fourier_bounds
    {c : ℤ} {κ : ℝ} (hk : 0 < κ) (hc : geoConst K < |(c : ℝ)|)
    (hf : MajorEstimate K c κ) (hg : MajorEstimate K (-2*c) κ)
    (hm : MinorEstimate K (-2*c))
    (z : 𝓞 K)
    (hseries : ∀ᶠ Q : ℕ in atTop, (1/20 : ℝ) ≤ (seriesPart Q z).re) :
    ∃ p q r : 𝓞 K, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z := by
  have hc' : geoConst K < |((-2*c : ℤ) : ℝ)| := by
    rw [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (c : ℝ)]
  have hpc : PrimePowerBound K c := prime_power_estimate hc
  have hpd : PrimePowerBound K (-2*c) := prime_power_estimate hc'
  have hsq := eventual_square_bounds K c κ (pSum_parseval_bound K c) (uSum_parseval_bound K)
  refine triple_of_positive_circle ?_ (primes_of_pSum_pos c z)
  obtain ⟨A, ha, hminor⟩ := minor_for_primes hm hpd
  obtain ⟨C, hC, hD⟩ := hsq
  obtain ⟨δ, hδ, hI⟩ := near_uSum_lower c z A ha
  have hsX : ∀ᶠ X : ℕ in atTop, (1/20 : ℝ) ≤ (seriesPart (scale A X) z).re := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hseries
    filter_upwards [eventually_log_ge N, eventually_log_ge 1] with X hn h1
    apply hN
    apply Nat.le_floor
    exact hn.trans (le_self_pow₀ h1 ha.ne')
  let B := A * (deg K + 1) + 4
  have hcoeff : 0 < κ ^ 3 * (1/20 : ℝ) * δ := by positivity
  refine ⟨A, ha, ?_⟩
  filter_upwards [hminor, hD, hI, hsX, eventual_prime_approx hf hpc A B,
    eventual_prime_approx hg hpd A B, scale_separated A, eventually_log_ge 1,
    eventually_gt_atTop 0, eventual_small_error K C hcoeff] with X hmi hs hi hser hfc hgc hsep hL hX herr
  intro P hP hdiv
  have hP0 : 0 < P := by omega
  have hdiff := total_error hk (by positivity) hP0 hdiv hX hL hsep hfc hgc hmi (hs P hP) z
  have hmain := main_lower (c := c) hk hδ hser (hi P hP).1 (hi P hP).2
  have hsmall := hdiff.trans_lt ((herr P hP0).trans_le hmain)
  have hreal := (Complex.abs_re_le_norm _).trans_lt hsmall
  rw [Complex.sub_re] at hreal
  linarith only [(abs_lt.mp hreal).1]

end CMGold.NP

namespace D23
open CMGold CMGold.MajorMethod

theorem rep_of_prime_sum (z : R)
    (h : ∃ p q r : 𝓞 K, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = intEquiv z) :
    ∃ p q r : R, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z := by
  obtain ⟨p, q, r, hp, hq, hr, he⟩ := h
  refine ⟨intEquiv.symm p, intEquiv.symm q, intEquiv.symm r,
    (MulEquiv.prime_iff intEquiv.symm).mpr hp, (MulEquiv.prime_iff intEquiv.symm).mpr hq,
    (MulEquiv.prime_iff intEquiv.symm).mpr hr, ?_⟩
  rw [← map_add, ← map_add, he, RingEquiv.symm_apply_apply]

end D23
end
