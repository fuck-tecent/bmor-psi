import Conjectures.Tfc.Tf039.AlphaZeroCriticalUpperLimit
import Conjectures.Tfc.Tf039.CriticalProfileRoots
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual equal-moment power convergence, including exponents below one

F042 / TF029, original Section 6. This is the elementary nonnegative
Scheffe/Fatou argument at EVERY r > 0. The finite-power domain, actual AE
pointwise limit and equal unit moments are explicit supporting inputs.
The original every-ground consumer pays those inputs separately on its
actual subsequence. No uniform-integrability, tightness, Banach structure
at r < 1, ground existence or target strong convergence is assumed.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- An actual finite power is integrable for every positive exponent. -/
theorem finite_power_integrable {N : ℕ} {r : ℝ} (hr : 0 < r)
    {f : Profile N} (hf : MemLp f (ENNReal.ofReal r) (lebesgue N)) :
    Integrable (absPow r f) (lebesgue N) := by
  change Integrable (fun x : Space N => |f x| ^ r) (lebesgue N)
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top

/-- Positivity makes the elementary difference bound valid even below one. -/
theorem nonnegative_power_difference_le {r a b : ℝ} (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ^ r ≤ a ^ r + b ^ r := by
  by_cases hab : b ≤ a
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    have hpow : (a - b) ^ r ≤ a ^ r :=
      Real.rpow_le_rpow (sub_nonneg.mpr hab) (by linarith) hr
    have hbn : 0 ≤ b ^ r := Real.rpow_nonneg hb r
    linarith
  · have hba : a ≤ b := le_of_not_ge hab
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
    have hpow : (b - a) ^ r ≤ b ^ r :=
      Real.rpow_le_rpow (sub_nonneg.mpr hba) (by linarith) hr
    have han : 0 ≤ a ^ r := Real.rpow_nonneg ha r
    linarith

/-- Genuine AE convergence plus equal finite unit moments implies the actual
power error tends to zero. No r >= 1 or target convergence premise. -/
theorem unit_power_error_tendsto {N : ℕ} {r : ℝ} (hr : 0 < r)
    {f : ℕ → Profile N} {rho : Profile N}
    (hfn : ∀ n, NonnegativeAE (f n)) (hrhon : NonnegativeAE rho)
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal r) (lebesgue N))
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hMf : ∀ n, localLq r (f n) = 1) (hMrho : localLq r rho = 1)
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => f n x) atTop (𝓝 (rho x))) :
    Tendsto (fun n => localLq r (f n - rho)) atTop (𝓝 (0 : ℝ)) := by
  let G : ℕ → Profile N := fun n x =>
    absPow r (f n) x + absPow r rho x - absPow r (f n - rho) x
  let F : ℕ → Space N → ℝ≥0∞ := fun n x => ENNReal.ofReal (G n x)
  have hFi (n : ℕ) : Integrable (absPow r (f n)) (lebesgue N) :=
    finite_power_integrable hr (hf n)
  have hRi : Integrable (absPow r rho) (lebesgue N) := finite_power_integrable hr hrho
  have hEi (n : ℕ) : Integrable (absPow r (f n - rho)) (lebesgue N) :=
    finite_power_integrable hr ((hf n).sub hrho)
  have hsum (n : ℕ) : Integrable
      (fun x => absPow r (f n) x + absPow r rho x) (lebesgue N) := by
    exact ((hFi n).add hRi).congr (Eventually.of_forall fun x => rfl)
  have hGi (n : ℕ) : Integrable (G n) (lebesgue N) := by
    exact ((hsum n).sub (hEi n)).congr (Eventually.of_forall fun x => rfl)
  have hGn (n : ℕ) : ∀ᵐ x ∂lebesgue N, 0 ≤ G n x := by
    filter_upwards [hfn n, hrhon] with x hnx hrx
    have hbound := nonnegative_power_difference_le hr.le hnx hrx
    simpa only [G, absPow, Pi.sub_apply, abs_of_nonneg hnx,
      abs_of_nonneg hrx, sub_nonneg] using hbound
  have hGint (n : ℕ) : (∫ x, G n x ∂lebesgue N) =
      2 - localLq r (f n - rho) := by
    change (∫ x, (absPow r (f n) x + absPow r rho x) -
      absPow r (f n - rho) x ∂lebesgue N) = _
    rw [integral_sub (hsum n) (hEi n), integral_add (hFi n) hRi]
    change localLq r (f n) + localLq r rho - localLq r (f n - rho) = _
    rw [hMf n, hMrho]
    norm_num
  have hv (n : ℕ) : 0 ≤ 2 - localLq r (f n - rho) := by
    rw [← hGint n]
    exact integral_nonneg_of_ae (hGn n)
  have hFmeas (n : ℕ) : AEMeasurable (F n) (lebesgue N) :=
    (hGi n).aemeasurable.ennreal_ofReal
  have hFint (n : ℕ) : (∫⁻ x, F n x ∂lebesgue N) =
      ENNReal.ofReal (2 - localLq r (f n - rho)) := by
    change (∫⁻ x, ENNReal.ofReal (G n x) ∂lebesgue N) = _
    rw [← ofReal_integral_eq_lintegral_ofReal (hGi n) (hGn n), hGint n]
  have hFpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => F n x) atTop
      (𝓝 (ENNReal.ofReal (2 * absPow r rho x))) := by
    filter_upwards [hpoint] with x hx
    have hpx : Tendsto (fun n => absPow r (f n) x) atTop
        (𝓝 (absPow r rho x)) := hx.abs.rpow_const (Or.inr hr.le)
    have hdx : Tendsto (fun n => f n x - rho x) atTop (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using hx.sub_const (rho x)
    have hdxAbs : Tendsto (fun n => |f n x - rho x|) atTop (𝓝 (0 : ℝ)) := by
      simpa only [abs_zero] using hdx.abs
    have hex : Tendsto (fun n => absPow r (f n - rho) x) atTop (𝓝 (0 : ℝ)) := by
      simpa only [absPow, Pi.sub_apply] using hdxAbs.rpow_const_nhds_zero hr
    have hconst : Tendsto (fun _ : ℕ => absPow r rho x) atTop (𝓝 (absPow r rho x)) :=
      tendsto_const_nhds
    have hgx : Tendsto (fun n => G n x) atTop (𝓝 (2 * absPow r rho x)) := by
      simpa only [G, sub_zero, two_mul] using (hpx.add hconst).sub hex
    exact ENNReal.tendsto_ofReal hgx
  have hleftInt : (∫ x, (2 : ℝ) * absPow r rho x ∂lebesgue N) = 2 := by
    rw [integral_const_mul]
    change 2 * localLq r rho = 2
    rw [hMrho]
    norm_num
  have hleft : (∫⁻ x, ENNReal.ofReal (2 * absPow r rho x) ∂lebesgue N) =
      ENNReal.ofReal 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hRi.const_mul 2)
      (Eventually.of_forall fun x => mul_nonneg (by norm_num)
        (Real.rpow_nonneg (abs_nonneg (rho x)) r)), hleftInt]
  have hpointInt : (∫⁻ x, ENNReal.ofReal (2 * absPow r rho x) ∂lebesgue N) =
      ∫⁻ x, liminf (fun n => F n x) atTop ∂lebesgue N := by
    apply lintegral_congr_ae
    filter_upwards [hFpoint] with x hx
    exact hx.liminf_eq.symm
  have hfatou : ENNReal.ofReal 2 ≤
      liminf (fun n => ENNReal.ofReal (2 - localLq r (f n - rho))) atTop := by
    calc
      _ = ∫⁻ x, liminf (fun n => F n x) atTop ∂lebesgue N := hleft.symm.trans hpointInt
      _ ≤ liminf (fun n => ∫⁻ x, F n x ∂lebesgue N) atTop :=
        lintegral_liminf_le' (u := (atTop : Filter ℕ)) hFmeas
      _ = _ := liminf_congr (Eventually.of_forall hFint)
  have hnegative := AlphaZero.negative_near_eventual_upper
    (c := fun _ : ℕ => (1 : ℝ)) (v := fun n => 2 - localLq r (f n - rho))
    (c0 := 1) (A := 2) (fun _ => by norm_num) hv (by norm_num) (by norm_num)
    tendsto_const_nhds hfatou
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  filter_upwards [hnegative epsilon hepsilon] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (localLq_nonneg r (f n - rho))]
  simp only [one_mul] at hn
  linarith

/-- The literal library transport from finite positive-power errors to eLpNorm.
It uses neither r >= 1 nor any target strong-convergence input. -/
theorem eLpNorm_tendsto_zero_of_power_error {ι : Type*} {l : Filter ι}
    {N : ℕ} {r : ℝ} (hr : 0 < r) {w : ι → Profile N}
    (hw : ∀ᶠ i in l, MemLp (w i) (ENNReal.ofReal r) (lebesgue N))
    (hI : Tendsto (fun i => localLq r (w i)) l (𝓝 (0 : ℝ))) :
    Tendsto (fun i => eLpNorm (w i) (ENNReal.ofReal r) (lebesgue N)) l
      (𝓝 (0 : ℝ≥0∞)) := by
  have hroot := hI.rpow_const_nhds_zero (inv_pos.mpr hr)
  have hnorm : Tendsto (fun i => ENNReal.ofReal ((localLq r (w i)) ^ r⁻¹))
      l (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hroot
  apply hnorm.congr'
  filter_upwards [hw] with i hi
  have hidentity := MemLp.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top hi
  simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs, localLq, absPow] using hidentity.symm

end TfcTf000.CriticalProfile
