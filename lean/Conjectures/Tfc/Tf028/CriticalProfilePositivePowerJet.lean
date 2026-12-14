import Conjectures.Tfc.Tf028.CriticalProfileIndicatorVariation
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual positive-level moment variation, including every exponent below one

F042 / TF029, the bounded positive-level variation in original (1.4).
For every real r>0, a finite measurable set with delta<=rho<=M has a genuine
local r-power derivative under its true original integral. A fixed positive
interval keeps the scalar base away from zero. Its derivative is bounded by
an actual finite constant times the set indicator. Outside the set the
integrand is constant, so no derivative at a zero-density point is used.
All path power integrability is paid by genuine MemLp addition, which is
valid also below one. No Banach-space assumption at m=2/p<1 is introduced.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

def positivePowerBound (r delta M : ℝ) : ℝ :=
  r * ((delta / 2) ^ (r - 1) + (M + delta / 2) ^ (r - 1))

/-- The actual bounded derivative on a positive scalar interval uses both
endpoints and covers r<1 through antitonicity of the negative power. -/
theorem positive_power_derivative_bound {r delta M s : ℝ} (hr : 0 < r)
    (hd : 0 < delta) (hdM : delta ≤ M)
    (hlo : delta / 2 ≤ s) (hhi : s ≤ M + delta / 2) :
    ‖r * s ^ (r - 1)‖ ≤ positivePowerBound r delta M := by
  have hs : 0 < s := (half_pos hd).trans_le hlo
  have hL : 0 ≤ (delta / 2) ^ (r - 1) := Real.rpow_nonneg (half_pos hd).le _
  have hH : 0 ≤ (M + delta / 2) ^ (r - 1) :=
    Real.rpow_nonneg (by linarith : 0 ≤ M + delta / 2) _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.le (Real.rpow_nonneg hs.le _))]
  apply mul_le_mul_of_nonneg_left _ hr.le
  by_cases he : 0 ≤ r - 1
  · exact (Real.rpow_le_rpow hs.le hhi he).trans (le_add_of_nonneg_left hL)
  · exact (Real.rpow_le_rpow_of_nonpos (half_pos hd) hlo (le_of_not_ge he)).trans
      (le_add_of_nonneg_right hH)

/-- A finite positive-level indicator has a TRUE r-moment jet. Only the
source finite-power membership and actual AE level bounds are inputs. -/
theorem localLq_indicator_hasDerivAt_zero {N : ℕ} {r : ℝ} (hr : 0 < r)
    {rho : Profile N} (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    {delta M : ℝ} (hd : 0 < delta) (hdM : delta ≤ M)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hlevels : ∀ᵐ x ∂lebesgue N, x ∈ S → delta ≤ rho x ∧ rho x ≤ M) :
    HasDerivAt (fun t => localLq r (indicatorPerturbation rho S t))
      (r * ∫ x in S, rho x ^ (r - 1) ∂lebesgue N) 0 := by
  classical
  let F : ℝ → Space N → ℝ := fun t x => absPow r (indicatorPerturbation rho S t) x
  let F' : ℝ → Space N → ℝ := fun t => S.indicator (fun x => r * (rho x + t) ^ (r - 1))
  let bound : Profile N := S.indicator (fun _ => positivePowerBound r delta M)
  let s : Set ℝ := Ioo (-(delta / 2)) (delta / 2)
  have hs : s ∈ 𝓝 (0 : ℝ) := by
    change Ioo (-(delta / 2)) (delta / 2) ∈ 𝓝 (0 : ℝ)
    exact Ioo_mem_nhds (by linarith) (half_pos hd)
  have hmem (t : ℝ) : MemLp (indicatorPerturbation rho S t) (ENNReal.ofReal r) (lebesgue N) := by
    change MemLp (rho + t • densityIndicator S) (ENNReal.ofReal r) (lebesgue N)
    exact hrho.add ((densityIndicator_memLp hS hSf (ENNReal.ofReal r)).const_smul t)
  have hFmeas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (lebesgue N) :=
    Eventually.of_forall fun t => (finite_power_integrable hr (hmem t)).1
  have hFI : Integrable (F 0) (lebesgue N) := finite_power_integrable hr (hmem 0)
  have hF'meas : AEStronglyMeasurable (F' 0) (lebesgue N) := by
    have ha : AEMeasurable (fun x : Space N => rho x + (0 : ℝ)) (lebesgue N) := by
      convert hrho.aemeasurable.add aemeasurable_const using 1 <;> rfl
    have hm : AEMeasurable (fun x : Space N => r * (rho x + (0 : ℝ)) ^ (r - 1)) (lebesgue N) := by
      convert aemeasurable_const.mul (ha.pow_const (r - 1)) using 1 <;> rfl
    exact (hm.indicator hS).aestronglyMeasurable
  have hboundI : Integrable bound (lebesgue N) :=
    (integrableOn_const hSf).integrable_indicator hS
  have hbound : ∀ᵐ x ∂lebesgue N, ∀ t ∈ s, ‖F' t x‖ ≤ bound x := by
    filter_upwards [hlevels] with x hx
    intro t ht
    by_cases hxS : x ∈ S
    · have hlo : delta / 2 ≤ rho x + t := by
        obtain ⟨hlo, hhi⟩ := hx hxS
        obtain ⟨htlo, hthi⟩ := ht
        linarith
      have hhi : rho x + t ≤ M + delta / 2 := by
        obtain ⟨hlo, hhi⟩ := hx hxS
        obtain ⟨htlo, hthi⟩ := ht
        linarith
      simpa only [F', bound, indicator_of_mem hxS] using
        positive_power_derivative_bound hr hd hdM hlo hhi
    · simp only [F', bound, indicator_of_notMem hxS, norm_zero, le_refl]
  have hdiff : ∀ᵐ x ∂lebesgue N, ∀ t ∈ s, HasDerivAt (fun t => F t x) (F' t x) t := by
    filter_upwards [hlevels] with x hx
    intro t ht
    by_cases hxS : x ∈ S
    · have hpos : 0 < rho x + t := by
        obtain ⟨hlo, hhi⟩ := hx hxS
        obtain ⟨htlo, hthi⟩ := ht
        linarith
      have hbase : HasDerivAt (fun a : ℝ => rho x + a) 1 t :=
        Eq.mp (by rfl) ((hasDerivAt_id t).const_add (rho x))
      have habs : HasDerivAt (fun a : ℝ => |rho x + a|) 1 t := by
        simpa only [Function.comp_def, mul_one] using (hasDerivAt_abs_pos hpos).comp t hbase
      have hpow := habs.rpow_const (p := r) (Or.inl (abs_ne_zero.mpr hpos.ne'))
      simpa only [F, F', absPow, indicatorPerturbation, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, densityIndicator, indicator_of_mem hxS, mul_one, one_mul, abs_of_pos hpos] using hpow
    · simpa only [F, F', absPow, indicatorPerturbation, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, densityIndicator, indicator_of_notMem hxS, mul_zero, add_zero] using
        hasDerivAt_const t (|rho x| ^ r)
  obtain ⟨hF'0I, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hFmeas hFI hF'meas hbound hboundI hdiff
  have hvalue : (∫ x, F' 0 x ∂lebesgue N) = r * ∫ x in S, rho x ^ (r - 1) ∂lebesgue N := by
    have heq : F' 0 = S.indicator (fun x => r * rho x ^ (r - 1)) := by
      funext x
      simp only [F', add_zero]
    rw [heq, integral_indicator hS, integral_const_mul]
  change HasDerivAt (fun t => localLq r (indicatorPerturbation rho S t))
    (∫ x, F' 0 x ∂lebesgue N) 0 at hderiv
  rw [hvalue] at hderiv
  exact hderiv

end TfcTf000.CriticalProfile
