import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Field
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Logarithm

section
/-!
# From the logarithmic derivative to coefficients over rational primes

In the half-plane of absolute convergence, the reciprocal L-function
is (s-1)/g(s). The uniform majorant for the local factors lets us take
a Taylor coefficient term by term, then group by the underlying prime.
-/

namespace HBFixed

open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Analytic
open scoped Topology

variable {K : Type} [Field K] [NumberField K]

private theorem place_logDeriv (v : FinPlace K) (s : ℂ) :
    logDeriv (d v) s = localEuler (normReal v) s := by
  have hd : HasDerivAt (d v) (x v s * Real.log (normReal v)) s := by
    unfold d x
    simpa using (((((hasDerivAt_id' s).neg.mul_const
      (Real.log (normReal v) : ℂ)).cexp).neg).const_add 1)
  rw [logDeriv_apply, hd.deriv, mul_comm, d, ← sub_eq_add_neg]
  rfl

private theorem reciprocal_logDeriv {g : ℂ → ℂ} (hg : IsReg K g)
    (s : ℂ) (hs : 1 < s.re) :
    logDeriv (L K)⁻¹ s = regDer g s + 1 / (s - 1) := by
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have he : (L K)⁻¹ =ᶠ[𝓝 s] fun z => (z - 1) / g z := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt hs] with z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hz)
    rw [Pi.inv_apply, L, OAI.NumberTheory.ExtendedRiemannHypothesis.trivialL_eq_dedekindZeta K hz,
      hg.2.1 z hz, div_mul_eq_div_div, div_self hz1, one_div]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hs)
  have hnum : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id' s).sub_const 1
  rw [(logDeriv_congr_nhds he).eq_of_nhds,
    logDeriv_fun_div (f := fun z => z - 1) (g := g) s hs1 (hg.2.2 s (by linarith))
      hnum.differentiableAt (hg.1 s),
    logDeriv_apply, hnum.deriv, logDeriv_apply, regDer]
  ring

private theorem localEuler_hasSum {g : ℂ → ℂ} (hg : IsReg K g) (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun v : FinPlace K => localEuler (normReal v) s)
      (regDer g s + 1 / (s - 1)) := by
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  simpa only [place_logDeriv, reciprocal_logDeriv hg s hs] using logDerivative K hs

private theorem atom_place_sum (η : ℝ) (hη : 0 < η) (ht : η ≤ 1/1000)
    {g : ℂ → ℂ} (hg : IsReg K g) (m : ℕ) :
    HasSum (fun v : FinPlace K => atom η m (normReal v)) (total η m g) := by
  have hs (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 + η ≤ (shift η z).re :=
    shift_one η hη ht (le_of_lt (by simpa using hz : ‖z‖ < 1))
  refine tcoeff_hasSum (f := fun v z => localEuler (normReal v) (shift η z))
    (F := fun z => regDer g (shift η z) + 1 / (shift η z - 1)) m
    (place_cover_summable η hη K) ?_ ?_ ?_
  · intro v z hz
    have hd := diff_euler _ (norm_two v) (shift η z) (by linarith [hs z hz])
    have hu : DifferentiableAt ℂ (shift η) z := by unfold shift; fun_prop
    exact (hd.comp z hu).differentiableWithinAt
  · exact fun v z hz => abs_euler η hη _ (norm_two v) _ (hs z hz)
  · exact fun z hz => localEuler_hasSum hg _ (by linarith [hs z hz])

theorem total_sum (η : ℝ) (hη : 0 < η) (ht : η ≤ 1/1000)
    (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ) (hg : IsReg K g) (m : ℕ) :
    HasSum (fun p : Nat.Primes => ∑ v ∈ pPlaces K p.val, atom η m (normReal v))
      (total η m g) := by
  refine ((fiberEquiv K).hasSum_iff.mpr (atom_place_sum η hη ht hg m)).sigma fun p => ?_
  rw [← Finset.sum_attach]
  exact hasSum_fintype _

end HBFixed
end

section
namespace HBFixed

open Filter Finset NumberField
open scoped Topology Classical

/-- The logarithmic derivative of the rational field cancels the pole.
Use the comparison only on finite sets, so that no rearrangement of
a conditionally convergent series is needed. -/
theorem weighted_sum (η : ℝ) (hη : 0 < η) (ht : η ≤ 1/1000)
    {A : ℝ} (hA : ∀ q : ℕ, 2 < q → ∀ P : Finset Nat.Primes,
      (∑ p ∈ P, if q ∣ p.val - 1 then cover η (p.val:ℝ) else 0) ≤ A / (q:ℝ))
    (m X q : ℕ) (hq : q.Prime) (hq2 : 2 < q)
    (K : Type) [Field K] [NumberField K] (θ : 𝓞 K)
    (hmin : minpoly ℤ θ = Polynomial.X ^ q - Polynomial.C (2 : ℤ))
    (hexp : NumberField.RingOfIntegers.exponent θ ∣ 2 * q)
    (g h : ℂ → ℂ) (hg : IsReg K g) (hh : IsReg ℚ h) :
    (∑ p ∈ bad X q η, (q:ℝ) * primeTerm η m p) ≤
      total η m g - total η m h + atom η m 2 + atom η m (q:ℝ) + A / (q:ℝ) := by
  have h₁ : HasSum (localSum η m K) (total η m g) := total_sum η hη ht K g hg m
  have h₂ : HasSum (localSum η m ℚ) (total η m h) := total_sum η hη ht ℚ h hh m
  have htend : Tendsto (fun P : Finset Nat.Primes =>
      (∑ p ∈ P, localSum η m K p) - (∑ p ∈ P, localSum η m ℚ p))
      atTop (𝓝 (total η m g - total η m h)) :=
    Tendsto.sub h₁ h₂
  apply ge_of_tendsto
    (((htend.add_const (atom η m 2)).add_const
      (atom η m (q:ℝ))).add_const (A / (q:ℝ)))
  filter_upwards [bad_eventually X q η (fun p => (q:ℝ) * primeTerm η m p)] with P hP
  change (∑ p ∈ P, localSum η m K p) - (∑ p ∈ P, localSum η m ℚ p) +
    atom η m 2 + atom η m (q:ℝ) + A / (q:ℝ) ≥ _
  rw [← hP]
  refine (sum_le_sum (s := P) fun p _ =>
    local_comparison η hη ht m X q hq K θ hmin hexp p).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_sub_distrib]
  have ht2 := at_one_prime P 2 Nat.prime_two _ (atom_nonneg η hη ht m 2 le_rfl)
  have htq := at_one_prime P q hq _ (atom_nonneg η hη ht m (q:ℝ)
    (by exact_mod_cast hq2.le))
  linarith only [ht2, htq, hA q hq2 P]

/-- The existence assertion supplied by the verified number-field theorem. -/
def RegularZetas : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, IsReg K g

theorem coeff_bound (hreg : RegularZetas) : CoeffBound := by
  intro η hη ht
  obtain ⟨A, ha, hA⟩ := progression_cover η hη
  obtain ⟨C, hc, hC⟩ := window_bound compact_growth η hη ht
  refine ⟨C + A, by positivity, ?_⟩
  intro X q hq hq2 m
  obtain ⟨K, fK, nK, hd, hclear, θ, hmin, hexp⟩ := pure_field q hq hq2
  obtain ⟨g, hg⟩ := hreg K
  obtain ⟨h, hh⟩ := hreg ℚ
  refine (weighted_sum η hη ht hA m X q hq hq2 K θ hmin hexp g h hg hh).trans ?_
  apply (add_le_add (hC K q hq2 hd hclear g h hg hh m) (le_refl (A / (q:ℝ)))).trans
  have hlog : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hq.one_le)
  have hnn : 0 ≤ (q:ℝ) * Real.log (q:ℝ) * (scale η / radius η)^m :=
    mul_nonneg (mul_nonneg (by positivity) hlog)
      (pow_nonneg (div_nonneg (RegDisc.scale_pos hη ht).le (RegDisc.radius_pos hη ht).le) m)
  rw [div_eq_mul_one_div A]
  exact (add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ha.le) hnn)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc.le) (by positivity :
      (0:ℝ) ≤ 1 / q))).trans_eq (mul_add _ _ _).symm

theorem uniform_bad (hreg : RegularZetas) : BadBound := bad_bound (coeff_bound hreg)

end HBFixed
end
