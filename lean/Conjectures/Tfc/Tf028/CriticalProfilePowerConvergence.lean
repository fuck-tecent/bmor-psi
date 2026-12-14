import Conjectures.Tfc.Tf028.AlphaZeroCorrelationIntegral
import Conjectures.Tfc.Tf028.AlphaZeroCriticalUpperLimit
import Conjectures.Tfc.Tf028.AlphaZeroMoments
import Conjectures.Tfc.Tf028.AlphaZeroQuotient
import Conjectures.Tfc.Tf028.CriticalProfileDefinitions
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Full-class density roots and the original variational comparison

F042 / TF029, Sections 1 and 7. Every member of the ENTIRE nonradial
critical density class, including every m=2/p<1, gives a genuine nonnegative
L2/intersection-L2p root with BOTH unit moments. No normed space at m<1 is
used. The original all-real own-P comparison then applies to every such
competitor. Original ground existence and compactness are NOT assumed or
concluded here. Actual AE pair integrability is transported before the
integral identification; no target integral equality is supplied.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace TfcTf000.CriticalProfile

/-- Finite-power membership under an actual absolute real power. -/
theorem memLp_absPow {N : ℕ} {rho : Profile N} {r s : ℝ}
    (hs : 0 < s) (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N)) :
    MemLp (absPow s rho) (ENNReal.ofReal (r / s)) (lebesgue N) := by
  change MemLp (fun x : Space N => |rho x| ^ s)
    (ENNReal.ofReal (r / s)) (lebesgue N)
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hs.le,
    ← ENNReal.ofReal_div_of_pos hs] using hrho.norm_rpow_div (ENNReal.ofReal s)

theorem densityRoot_nonnegative {N : ℕ} (p : ℝ) (rho : Profile N) (x : Space N) :
    0 ≤ densityRoot p rho x := Real.rpow_nonneg (abs_nonneg _) _

/-- Re-powering is exactly the original density AE class, not a selected
pointwise sign-changing representative. -/
theorem densityRoot_density_ae {N : ℕ} {p : ℝ} (hp : 0 < p)
    {rho : Profile N} (hrho : NonnegativeAE rho) :
    absPow p (densityRoot p rho) =ᵐ[lebesgue N] rho := by
  filter_upwards [hrho] with x hx
  simp only [absPow, densityRoot,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (rho x)) (1 / p))]
  rw [← Real.rpow_mul (abs_nonneg (rho x)), one_div_mul_cancel hp.ne',
    Real.rpow_one, abs_of_nonneg hx]

theorem DensityClass.root_memLp_two {N : ℕ} {p : ℝ} (hp : 0 < p)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    MemLp (densityRoot p rho) 2 (lebesgue N) := by
  have he : (2 / p) / (1 / p) = (2 : ℝ) := by field_simp [hp.ne']
  have h := memLp_absPow (one_div_pos.mpr hp) hrho.memLp_m
  simpa only [he, ENNReal.ofReal_ofNat, densityRoot] using h

theorem DensityClass.root_memLp_2p {N : ℕ} {p : ℝ} (hp : 0 < p)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    MemLp (densityRoot p rho) (ENNReal.ofReal (2 * p)) (lebesgue N) := by
  have he : (2 : ℝ) / (1 / p) = 2 * p := by field_simp [hp.ne']
  have htwo : MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hrho.memLp_two
  have h := memLp_absPow (N := N) (rho := rho) (r := 2) (s := 1 / p)
    (one_div_pos.mpr hp) htwo
  simpa only [he, densityRoot] using h

theorem DensityClass.root_massL2 {N : ℕ} {p : ℝ} (hp : 0 < p)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    massL2 (densityRoot p rho) = 1 := by
  rw [← AlphaZero.density_m_moment hp]
  exact (localLq_congr_ae (densityRoot_density_ae hp hrho.nonnegative) (2 / p)).trans
    hrho.moment_m

theorem DensityClass.root_localLq {N : ℕ} {p : ℝ} (hp : 0 < p)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    localLq (2 * p) (densityRoot p rho) = 1 := by
  rw [← AlphaZero.density_massL2]
  exact (massL2_congr_ae (densityRoot_density_ae hp hrho.nonnegative)).trans hrho.moment_two

theorem DensityClass.root_nonzero {N : ℕ} {p : ℝ} (hp : 0 < p)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    NonzeroAE (densityRoot p rho) := by
  intro hz
  have hA := massL2_congr_ae hz
  rw [hrho.root_massL2 hp] at hA
  simp only [massL2, Pi.zero_apply, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    integral_zero] at hA
  norm_num at hA

/-- Actual original L2/L2p legality of every full-class density root. -/
theorem DensityClass.root_admissible {N : ℕ} {p : ℝ} (hp : 0 < p)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) (alpha : ℝ) :
    AdmissibleFunction (AlphaZero.zeroParameters N p (2 * p) alpha) (densityRoot p rho) := by
  change MemLp (densityRoot p rho) 2 (lebesgue N) ∧
    MemLp (densityRoot p rho) (ENNReal.ofReal (2 * p)) (lebesgue N)
  exact ⟨hrho.root_memLp_two hp, hrho.root_memLp_2p hp⟩

/-- Actual generic AE transport for the frozen signed pair integrand. -/
theorem pairIntegrand_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) (K : Profile N) :
    AlphaZero.pairIntegrand K rho rho =ᵐ[(lebesgue N).prod (lebesgue N)]
      AlphaZero.pairIntegrand K eta eta := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hf := (MeasureTheory.Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae h
  have hs := (MeasureTheory.Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae h
  filter_upwards [hf, hs] with z hzf hzs
  simp only [AlphaZero.pairIntegrand, hzf, hzs]

/-- Full-class densities have finite actual finite-alpha Riesz interaction;
this is paid by their root and the universal original-domain theorem. -/
theorem DensityClass.riesz_pair_integrable {N : ℕ} {p alpha : ℝ}
    (hparams : (AlphaZero.zeroParameters N p (2 * p) alpha).IsAdmissible)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha) rho rho)
      ((lebesgue N).prod (lebesgue N)) := by
  have hp : 0 < p := hparams.p_pos
  have hroot := hrho.root_admissible hp alpha
  have hraw : Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha)
      (absPow p (densityRoot p rho)) (absPow p (densityRoot p rho)))
      ((lebesgue N).prod (lebesgue N)) := by
    exact (hroot.coulomb_integrable hparams).congr (Eventually.of_forall fun z => by
      change absPow p (densityRoot p rho) z.1 *
        (rieszKernel N alpha (z.1 - z.2) * absPow p (densityRoot p rho) z.2) =
        absPow p (densityRoot p rho) z.1 * rieszKernel N alpha (z.1 - z.2) *
          absPow p (densityRoot p rho) z.2
      ring)
  exact hraw.congr (pairIntegrand_congr_ae
    (densityRoot_density_ae hp hrho.nonnegative) (rieszKernel N alpha))

theorem DensityClass.root_interaction_eq_pair {N : ℕ} {p alpha : ℝ}
    (hparams : (AlphaZero.zeroParameters N p (2 * p) alpha).IsAdmissible)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    interaction (AlphaZero.zeroParameters N p (2 * p) alpha) (densityRoot p rho) =
      AlphaZero.pairEnergy (rieszKernel N alpha) rho rho := by
  have hp : 0 < p := hparams.p_pos
  calc
    _ = AlphaZero.pairEnergy (rieszKernel N alpha)
        (absPow p (densityRoot p rho)) (absPow p (densityRoot p rho)) :=
      AlphaZero.interaction_eq_pairEnergy hparams (hrho.root_admissible hp alpha)
    _ = _ := integral_congr_ae (pairIntegrand_congr_ae
      (densityRoot_density_ae hp hrho.nonnegative) (rieszKernel N alpha))

/-- Every existing original ground compares to EVERY full nonradial M_m
member, including infinite-near-form competitors. No original existence is
assumed by the final F042 target; it must be proved separately. -/
theorem ground_pairEnergy_ge_every_density {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    AlphaZero.pairEnergy (rieszKernel N alpha) rho rho ≤
      interaction (AlphaZero.zeroParameters N p (2 * p) alpha)
        (AlphaZero.normalizedProfile (AlphaZero.zeroParameters N p (2 * p) alpha) u) := by
  have hp : 0 < p := hu.isAdmissible.p_pos
  rw [← hrho.root_interaction_eq_pair hu.isAdmissible]
  exact AlphaZero.ground_normalized_interaction_ge hu (hrho.root_admissible hp alpha)
    (hrho.root_massL2 hp) (hrho.root_localLq hp)

end TfcTf000.CriticalProfile
end
end


section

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
end
end
