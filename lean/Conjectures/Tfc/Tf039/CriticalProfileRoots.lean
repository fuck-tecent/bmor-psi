import Conjectures.Tfc.Tf039.AlphaZeroCorrelationIntegral
import Conjectures.Tfc.Tf039.AlphaZeroMoments
import Conjectures.Tfc.Tf039.AlphaZeroQuotient
import Conjectures.Tfc.Tf039.CriticalProfileDefinitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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
