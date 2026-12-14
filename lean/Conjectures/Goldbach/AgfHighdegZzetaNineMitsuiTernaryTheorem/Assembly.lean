import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Major
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Parseval
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.PrimePowers
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Singular
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SingularIntegral

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGoldNine
open MajorMethod

variable {K : Type} [Field K] [NumberField K]

/-- The three boxes have centers that add to zero. Letting their scale grow
produces a representation for each fixed target, including zero. -/
theorem ternary_of_fourier_bounds [IsPrincipalIdealRing (𝓞 K)]
    {c : ℤ} {κ : ℝ} (hk : 0 < κ) (hc : geoConst K < |(c : ℝ)|)
    (hf : MajorEstimate K c κ) (hg : MajorEstimate K (-2*c) κ)
    (hm : MinorEstimate K (-2*c))
    (z : 𝓞 K)
    (hseries : ∀ S : Finset (Fr K), 0 ∈ S → (∀ r ∈ S, 0 < addOrderOf r) →
      (1/20 : ℝ) ≤ (∑ r ∈ S, ram r ^ 3 * wave r (-z)).re)
    (hintegral : ∀ A : ℕ, 0 < A → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
        let I := ∑ t ∈ (tors K P).filter (near (scale A X) X),
          uSum c X t ^ 2 * uSum (-2*c) X t * wave t (-z)
        δ * (P : ℝ) ^ deg K * ((X : ℝ) ^ deg K) ^ 2 ≤ I.re ∧ I.im = 0) :
    ∃ p q r : 𝓞 K, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z := by
  have hc' : geoConst K < |((-2*c : ℤ) : ℝ)| := by
    rw [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hc, abs_nonneg (c : ℝ)]
  have hpc : PrimePowerBound K c := prime_power_estimate hc
  have hpd : PrimePowerBound K (-2*c) := prime_power_estimate hc'
  have hsq := eventual_square_bounds K c κ (pSum_parseval_bound K c) (uSum_parseval_bound K)
  refine triple_of_positive_circle (positive_circle hk hf hg hm hpc hpd hsq z ?_ hintegral)
    (primes_of_pSum_pos c z)
  intro Q hQ
  exact hseries (centers K Q) (zero_mem_centers K hQ) (fun _ hr => (mem_centers.mp hr).1)

/-- For odd prime-square conductor, the local factors give a positive series
uniformly in the target. The finite circle argument thus applies to every target. -/
theorem ternary_of_estimates {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K]
    [IsPrincipalIdealRing (𝓞 K)] (hp : p % 2 = 1)
    {c : ℤ} {κ : ℝ} (hk : 0 < κ) (hc : geoConst K < |(c : ℝ)|)
    (hmajor : MajorEstimate K c κ) (hmajor' : MajorEstimate K (-2*c) κ)
    (hminor : MinorEstimate K (-2*c)) (z : 𝓞 K) :
    ∃ p q r : 𝓞 K, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z :=
  ternary_of_fourier_bounds hk hc hmajor hmajor' hminor z
    (fun S hS hord => singular_lower hp S hS hord z) (near_uSum_lower c z)

end CMGoldNine
end
