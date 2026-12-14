import Conjectures.Tfc.Tf000.Covariance
import Conjectures.Tfc.Tf001.OuterShell
import Conjectures.Tfc.Tf004.EndpointEquation
import Conjectures.Tfc.Tf004.LargeQProfile
import Conjectures.Tfc.Tf010.CriticalProfileFixedAlphaAttainment
import Conjectures.Tfc.Tf010.CriticalProfileSchwarz
import Conjectures.Tfc.Tf010.Pgt2NearNewtonGroundProfile
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The literal two-moment density gauge and its actual centered witness

F042 / TF029, original Section 1. The full-class test approximation and
compact-test Riesz comparison must be followed by the SAME original
amplitude and spatial gauge. The earlier existential normalizing trial
does not expose its witness's radial content, so this consumer names that
literal gauge, reuses the frozen normalization bodies, and proves its
centered content from the actual positive-radius root profile. No ground,
maximizer, unit moment, origin bound or convergence is assumed here.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- The exact frozen original normalization, applied to the actual density root. -/
def densityGauge {N : ℕ} (p alpha : ℝ) (rho : Profile N) : Profile N :=
  absPow (N := N) p
    (AlphaZero.normalizedProfile (AlphaZero.zeroParameters N p (2 * p) alpha)
      (densityRoot (N := N) p rho))

theorem partial_root_nonzero_of_rieszDensityEnergy_pos {N : ℕ} {p alpha : ℝ}
    (hparams : (AlphaZero.zeroParameters N p (2 * p) alpha).IsAdmissible)
    {rho : Profile N} (hnn : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hD : 0 < rieszDensityEnergy N alpha rho) :
    NonzeroAE (densityRoot p rho) := by
  intro hz
  have hzero := P2Mass.interaction_eq_zero_of_ae_zero hparams.p_pos hz
  have hroot := partial_root_interaction_eq_pair hparams hnn hm h2
  exact hD.ne' (hroot.symm.trans hzero)

/-- Both positive moments, class legality and the exact restored energy
belong to the NAMED physical gauge, rather than an unrelated witness. -/
theorem densityGauge_data {N : ℕ} (hN : 1 ≤ N) {p alpha : ℝ}
    (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hnn : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hD : 0 < rieszDensityEnergy N alpha rho) :
    0 < localLq (2 / p) rho ∧ 0 < massL2 rho ∧
      DensityClass N (2 / p) (densityGauge p alpha rho) ∧
      rieszDensityEnergy N alpha (densityGauge p alpha rho) =
        rieszDensityEnergy N alpha rho /
          AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha := by
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  have hparams : params.IsAdmissible := criticalParameters_isAdmissible hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv : AdmissibleFunction params (densityRoot p rho) := partial_root_admissible hp0 hm h2 alpha
  have hnz : NonzeroAE (densityRoot p rho) :=
    partial_root_nonzero_of_rieszDensityEnergy_pos hparams hnn hm h2 hD
  obtain ⟨hA, hB, tau, htau, hE⟩ :=
    partial_density_normalizing_trial hN hp ha haN hac hnn hm h2 hD
  have hclass : DensityClass N (2 / p) (densityGauge p alpha rho) :=
    Eq.mp (by rfl) (normalized_critical_density_class hparams hv hnz (by rfl))
  have hw := AlphaZero.normalizedProfile_admissible hparams hv hnz
  have hpair : rieszDensityEnergy N alpha (densityGauge p alpha rho) =
      interaction params (AlphaZero.normalizedProfile params (densityRoot p rho)) :=
    Eq.mp (by rfl) (AlphaZero.interaction_eq_pairEnergy hparams hw).symm
  refine ⟨hA, hB, hclass, hpair.trans ?_⟩
  rw [AlphaZero.normalizedProfile_interaction_eq_quotient hparams hv hnz]
  change interaction params (densityRoot p rho) /
    (massL2 (densityRoot p rho) ^ AlphaZero.massExponent params *
      localLq (2 * p) (densityRoot p rho) ^ AlphaZero.localExponent params) = _
  rw [partial_root_interaction_eq_pair hparams hnn hm h2,
    partial_root_massL2 hp0 hnn, partial_root_localLq hp0 hnn,
    AlphaZero.critical_massExponent hN hp alpha, AlphaZero.critical_localExponent hN hp alpha]
  rfl

/-- The positive root of an ACTUAL rearranged density is itself a genuine
centered decreasing rearrangement. Only positive-radius values are used;
the original null-origin convention and every m<1 sector are retained. -/
theorem root_self_rearrangement_of_target {N : ℕ} {p : ℝ} (hp : 0 < p)
    {f rho : Profile N}
    (hrepr : OriginalRearrangement.IsSymmetricDecreasingRearrangement f rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N)) :
    OriginalRearrangement.IsSymmetricDecreasingRearrangement
      (densityRoot p rho) (densityRoot p rho) := by
  have hroot := partial_root_memLp_two hp hm
  have hmeas : AEMeasurable (densityRoot p rho) (lebesgue N) := hroot.aemeasurable
  have hnn (x : Space N) : 0 ≤ densityRoot p rho x := densityRoot_nonnegative p rho x
  refine ⟨hmeas, Eventually.of_forall hnn,
    fun t ht => superlevelDistribution_lt_top hroot ht, hmeas, hnn, ?_, fun _ _ => rfl⟩
  obtain ⟨U, hU, hUnn, hpoint⟩ := hrepr.target_radial
  refine ⟨fun r => U r ^ (1 / p), ?_, ?_, ?_⟩
  · intro r hr s hs hrs
    exact Real.rpow_le_rpow (hUnn s hs) (hU hr hs hrs) (one_div_pos.mpr hp).le
  · intro r hr
    exact Real.rpow_nonneg (hUnn r hr) _
  · intro x hx
    change |rho x| ^ (1 / p) = U ‖x‖ ^ (1 / p)
    rw [abs_of_nonneg (hrepr.target_nonnegative x), hpoint x hx]

/-- The SAME named gauge is centered, from a proved root criterion.
Radiality is neither assumed for the gauge nor inferred from its moments. -/
theorem densityGauge_centered_of_rearrangement {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {f rho : Profile N}
    (hrepr : OriginalRearrangement.IsSymmetricDecreasingRearrangement f rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hD : 0 < rieszDensityEnergy N alpha rho) :
    CenteredRadial (densityGauge p alpha rho) := by
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  have hparams : params.IsAdmissible := criticalParameters_isAdmissible hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hnn : NonnegativeAE rho := Eventually.of_forall hrepr.target_nonnegative
  have hv : AdmissibleFunction params (densityRoot p rho) := partial_root_admissible hp0 hm h2 alpha
  have hnz : NonzeroAE (densityRoot p rho) :=
    partial_root_nonzero_of_rieszDensityEnergy_pos hparams hnn hm h2 hD
  have hself := root_self_rearrangement_of_target hp0 hrepr hm
  exact Eq.mp (by rfl) (normalized_rearranged_density_centered hparams hv hnz hself)

end TfcTf000.CriticalProfile
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The actual sharp original quotient bound before any ground exists

F042 / TF029, original Section 1, (1.1) and the full-own-P bridge.
The literal FULL nonradial unit-density supremum bounds the interaction
of EVERY real original admissible root. The actual frozen normalization
supplies its legal density competitor; the zero AE root is included.
An actual full-class density maximizer therefore supplies a sharp original
root quotient. No original ground, Euler equation or fixed mass is supplied.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- The exact original interaction inequality on the WHOLE real L2/L2p
domain follows from the literal full nonradial density supremum. -/
theorem admissible_interaction_le_unitDensitySupremum {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {u : Profile N}
    (hu : AdmissibleFunction (AlphaZero.zeroParameters N p (2 * p) alpha) u) :
    interaction (AlphaZero.zeroParameters N p (2 * p) alpha) u ≤
      unitDensitySupremum N p alpha *
        AlphaZero.momentProduct (AlphaZero.zeroParameters N p (2 * p) alpha) u := by
  classical
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  have hparams : params.IsAdmissible := criticalParameters_isAdmissible hN hp ha haN hac
  have hSup : 0 < unitDensitySupremum N p alpha := (unitDensitySupremum_bounds hN hp ha haN hac).1
  by_cases hnz : NonzeroAE u
  · have hclass : DensityClass N (2 / p)
        (absPow (N := N) p (AlphaZero.normalizedProfile params u)) :=
      Eq.mp (by rfl) (normalized_critical_density_class hparams hu hnz (by rfl))
    have hbound := hclass.rieszDensityEnergy_le_supremum hN hp ha haN hac
    have hnorm := AlphaZero.normalizedProfile_admissible hparams hu hnz
    have hpair : interaction params (AlphaZero.normalizedProfile params u) =
        rieszDensityEnergy N alpha (absPow p (AlphaZero.normalizedProfile params u)) :=
      Eq.mp (by rfl) (AlphaZero.interaction_eq_pairEnergy hparams hnorm)
    rw [← hpair, AlphaZero.normalizedProfile_interaction_eq_quotient hparams hu hnz] at hbound
    change interaction params u / AlphaZero.momentProduct params u ≤ unitDensitySupremum N p alpha at hbound
    exact (div_le_iff₀ (AlphaZero.momentProduct_pos hu hparams.q_pos hnz)).mp hbound
  · have hz : u =ᵐ[lebesgue N] 0 := by
      by_contra hh
      exact hnz hh
    rw [P2Mass.interaction_eq_zero_of_ae_zero hparams.p_pos hz]
    apply mul_nonneg hSup.le
    exact mul_nonneg (Real.rpow_nonneg (massL2_nonneg u) _)
      (Real.rpow_nonneg (localLq_nonneg (2 * p) u) _)

/-- An ACTUAL full-class fixed-alpha maximizer has the sharp original root
quotient and controls every real original competitor without a ground premise. -/
theorem DensityClass.root_sharp_quotient_data {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho)
    (hmax : rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha) :
    AlphaZero.quotient (AlphaZero.zeroParameters N p (2 * p) alpha) (densityRoot p rho) =
      unitDensitySupremum N p alpha ∧
      ∀ u : Profile N, AdmissibleFunction (AlphaZero.zeroParameters N p (2 * p) alpha) u →
        interaction (AlphaZero.zeroParameters N p (2 * p) alpha) u ≤
          interaction (AlphaZero.zeroParameters N p (2 * p) alpha) (densityRoot p rho) *
            AlphaZero.momentProduct (AlphaZero.zeroParameters N p (2 * p) alpha) u := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have hD : interaction (AlphaZero.zeroParameters N p (2 * p) alpha) (densityRoot p rho) =
      unitDensitySupremum N p alpha := (hrho.root_interaction_eq_pair hparams).trans hmax
  constructor
  · change interaction (AlphaZero.zeroParameters N p (2 * p) alpha) (densityRoot p rho) /
      (massL2 (densityRoot p rho) ^ AlphaZero.massExponent (AlphaZero.zeroParameters N p (2 * p) alpha) *
        localLq (2 * p) (densityRoot p rho) ^ AlphaZero.localExponent
          (AlphaZero.zeroParameters N p (2 * p) alpha)) = _
    rw [hD, hrho.root_massL2 hp0, hrho.root_localLq hp0]
    simp only [Real.one_rpow, one_mul, div_one]
  · intro u hu
    rw [hD]
    exact admissible_interaction_le_unitDensitySupremum hN hp ha haN hac hu

end TfcTf000.CriticalProfile
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Genuine finite-set density variation of the original Riesz interaction

F042 / TF029, original Section 1, the analytic input to (1.4). A finite
measurable indicator belongs to every positive power class. The literal
nonnegative envelope rho + indicator has a genuinely integrable Riesz
pair by the paid original-domain theorem, even when m<1. The frozen
nonnegative-envelope and bilinear Fubini bodies then pay every cross/self
term, the exact quadratic law, the local potential row and the ACTUAL
interaction derivative. No bilinear continuity or derivative is postulated.
This supporting input alone asserts neither Euler stationarity nor existence.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def densityIndicator {N : ℕ} (S : Set (Space N)) : Profile N :=
  S.indicator (fun _ => (1 : ℝ))

def indicatorPerturbation {N : ℕ} (rho : Profile N) (S : Set (Space N)) (t : ℝ) : Profile N :=
  rho + t • densityIndicator S

theorem densityIndicator_nonnegative {N : ℕ} (S : Set (Space N)) (x : Space N) :
    0 ≤ densityIndicator S x := by
  classical
  by_cases hx : x ∈ S
  · simp only [densityIndicator, indicator_of_mem hx]
    norm_num
  · simp only [densityIndicator, indicator_of_notMem hx]
    norm_num

theorem densityIndicator_memLp {N : ℕ} {S : Set (Space N)}
    (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) (e : ENNReal) :
    MemLp (densityIndicator S) e (lebesgue N) :=
  memLp_indicator_const e hS.nullMeasurableSet (1 : ℝ) (Or.inr hSf)

/-- Only association is changed; the kernel and product measure are literal. -/
theorem riesz_pairEnergy_eq_coulombPair {N : ℕ} (p alpha : ℝ) (f g : Profile N) :
    AlphaZero.pairEnergy (rieszKernel N alpha) f g =
      coulombPair (AlphaZero.zeroParameters N p (2 * p) alpha) f g := by
  unfold AlphaZero.pairEnergy coulombPair
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change f z.1 * rieszKernel N alpha (z.1 - z.2) * g z.2 =
      f z.1 * (rieszKernel N alpha (z.1 - z.2) * g z.2)
    ring

/-- Every cross/self piece is paid from the actual finite indicator and
original pre-recovery density domain, not assumed as a bilinear bound. -/
theorem density_indicator_coulomb_data {N : ℕ} {p alpha : ℝ}
    (hparams : (AlphaZero.zeroParameters N p (2 * p) alpha).IsAdmissible)
    {rho : Profile N} (hnn : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) {S : Set (Space N)}
    (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) :
    Integrable (coulombPairIntegrand (AlphaZero.zeroParameters N p (2 * p) alpha) rho rho)
        ((lebesgue N).prod (lebesgue N)) ∧
      Integrable (coulombPairIntegrand (AlphaZero.zeroParameters N p (2 * p) alpha)
        rho (densityIndicator S)) ((lebesgue N).prod (lebesgue N)) ∧
      Integrable (coulombPairIntegrand (AlphaZero.zeroParameters N p (2 * p) alpha)
        (densityIndicator S) (densityIndicator S)) ((lebesgue N).prod (lebesgue N)) := by
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  let b : Profile N := densityIndicator S
  let H : Profile N := rho + b
  have hb (e : ENNReal) : MemLp b e (lebesgue N) := densityIndicator_memLp hS hSf e
  have hbNN (x : Space N) : 0 ≤ b x := densityIndicator_nonnegative S x
  have hHNN : NonnegativeAE H := by
    filter_upwards [hnn] with x hx
    exact add_nonneg hx (hbNN x)
  have hHraw := partial_density_riesz_pair_integrable hparams hHNN
    (hm.add (hb _)) (h2.add (hb 2))
  have hH : Integrable (coulombPairIntegrand params H H)
      ((lebesgue N).prod (lebesgue N)) := hHraw.congr (Eventually.of_forall fun z => by
    change H z.1 * rieszKernel N alpha (z.1 - z.2) * H z.2 =
      H z.1 * (rieszKernel N alpha (z.1 - z.2) * H z.2)
    ring)
  have hrhoH : ∀ᵐ x ∂lebesgue N, 0 ≤ rho x ∧ rho x ≤ H x := by
    filter_upwards [hnn] with x hx
    exact ⟨hx, le_add_of_nonneg_right (hbNN x)⟩
  have hbH : ∀ᵐ x ∂lebesgue N, 0 ≤ b x ∧ b x ≤ H x := by
    filter_upwards [hnn] with x hx
    exact ⟨hbNN x, le_add_of_nonneg_left hx⟩
  exact ⟨OuterShell.coulombPair_integrable_of_nonneg_le hparams hH h2.aestronglyMeasurable h2.aestronglyMeasurable hrhoH hrhoH,
    OuterShell.coulombPair_integrable_of_nonneg_le hparams hH h2.aestronglyMeasurable (hb 2).aestronglyMeasurable hrhoH hbH,
    OuterShell.coulombPair_integrable_of_nonneg_le hparams hH (hb 2).aestronglyMeasurable (hb 2).aestronglyMeasurable hbH hbH⟩

/-- The literal original finite pair has its true quadratic density law. -/
theorem rieszDensityEnergy_indicator_quadratic {N : ℕ} {p alpha : ℝ}
    (hparams : (AlphaZero.zeroParameters N p (2 * p) alpha).IsAdmissible)
    {rho : Profile N} (hnn : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) {S : Set (Space N)}
    (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) (t : ℝ) :
    rieszDensityEnergy N alpha (indicatorPerturbation rho S t) =
      rieszDensityEnergy N alpha rho +
        2 * t * AlphaZero.pairEnergy (rieszKernel N alpha) rho (densityIndicator S) +
        t ^ 2 * rieszDensityEnergy N alpha (densityIndicator S) := by
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  let b : Profile N := densityIndicator S
  obtain ⟨hff, hfb, hbb⟩ := density_indicator_coulomb_data hparams hnn hm h2 hS hSf
  have hft : Integrable (coulombPairIntegrand params rho (t • b))
      ((lebesgue N).prod (lebesgue N)) :=
    (hfb.const_mul t).congr (Eventually.of_forall fun z => by
      change t * (rho z.1 * (rieszKernel N alpha (z.1 - z.2) * densityIndicator S z.2)) =
        rho z.1 * (rieszKernel N alpha (z.1 - z.2) * (t * densityIndicator S z.2))
      ring)
  have htt : Integrable (coulombPairIntegrand params (t • b) (t • b))
      ((lebesgue N).prod (lebesgue N)) :=
    (hbb.const_mul (t ^ 2)).congr (Eventually.of_forall fun z => by
      change t ^ 2 * (densityIndicator S z.1 *
          (rieszKernel N alpha (z.1 - z.2) * densityIndicator S z.2)) =
        (t * densityIndicator S z.1) *
          (rieszKernel N alpha (z.1 - z.2) * (t * densityIndicator S z.2))
      ring)
  have hexp := coulombPair_add_self (params := params) hff hft htt
  have hcrossScale : coulombPair params rho (t • b) = t * coulombPair params rho b := by
    change coulombPair params rho (fun x => t * b x) = t * coulombPair params rho b
    convert coulombPair_smul_right params t rho b using 1 <;> rfl
  have hselfLeft : coulombPair params (t • b) (t • b) =
      t * coulombPair params b (t • b) := by
    change coulombPair params (fun x => t * b x) (fun x => t * b x) =
      t * coulombPair params b (fun x => t * b x)
    convert coulombPair_smul_left params t b (fun x => t * b x) using 1 <;> rfl
  have hselfRight : coulombPair params b (t • b) = t * coulombPair params b b := by
    change coulombPair params b (fun x => t * b x) = t * coulombPair params b b
    convert coulombPair_smul_right params t b b using 1 <;> rfl
  have hselfScale : coulombPair params (t • b) (t • b) =
      t * (t * coulombPair params b b) :=
    hselfLeft.trans (congrArg (fun a : ℝ => t * a) hselfRight)
  have hscaled :
      coulombPair params rho rho + 2 * coulombPair params rho (t • b) +
          coulombPair params (t • b) (t • b) =
        coulombPair params rho rho + 2 * (t * coulombPair params rho b) +
          t * (t * coulombPair params b b) :=
    congrArg₂ (fun a d : ℝ => coulombPair params rho rho + 2 * a + d)
      hcrossScale hselfScale
  simp only [rieszDensityEnergy, indicatorPerturbation]
  rw [riesz_pairEnergy_eq_coulombPair p alpha, riesz_pairEnergy_eq_coulombPair p alpha,
    riesz_pairEnergy_eq_coulombPair p alpha, riesz_pairEnergy_eq_coulombPair p alpha]
  change coulombPair params (rho + t • b) (rho + t • b) =
    coulombPair params rho rho + 2 * t * coulombPair params rho b +
      t ^ 2 * coulombPair params b b
  calc
    _ = coulombPair params rho rho + 2 * (t * coulombPair params rho b) +
        t * (t * coulombPair params b b) := hexp.trans hscaled
    _ = _ := by ring

/-- Finite-set Fubini identifies the mixed coefficient with the actual
potential row, also on sets unrelated to the density's zero set. -/
theorem indicator_mixed_pair_eq_setPotential {N : ℕ} {p alpha : ℝ}
    (hparams : (AlphaZero.zeroParameters N p (2 * p) alpha).IsAdmissible)
    {rho : Profile N} (hnn : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) {S : Set (Space N)}
    (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) :
    IntegrableOn (SmallSetInteraction.densityPotential N alpha rho) S (lebesgue N) ∧
      AlphaZero.pairEnergy (rieszKernel N alpha) rho (densityIndicator S) =
        ∫ x in S, SmallSetInteraction.densityPotential N alpha rho x ∂lebesgue N := by
  classical
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  let b : Profile N := densityIndicator S
  let F : Space N × Space N → ℝ := fun z =>
    b z.1 * (rieszKernel N alpha (z.1 - z.2) * rho z.2)
  have hcross := (density_indicator_coulomb_data hparams hnn hm h2 hS hSf).2.1
  have hswap : Integrable F ((lebesgue N).prod (lebesgue N)) :=
    coulombPair_integrable_swap hcross
  have hrow (x : Space N) :
      (∫ y, F (x, y) ∂lebesgue N) =
        S.indicator (SmallSetInteraction.densityPotential N alpha rho) x := by
    change (∫ y, b x * (rieszKernel N alpha (x - y) * rho y) ∂lebesgue N) = _
    rw [integral_const_mul]
    by_cases hx : x ∈ S
    · simp only [b, densityIndicator, indicator_of_mem hx, one_mul, SmallSetInteraction.densityPotential]
    · simp only [b, densityIndicator, indicator_of_notMem hx, zero_mul]
  have hI : Integrable (S.indicator (SmallSetInteraction.densityPotential N alpha rho)) (lebesgue N) :=
    hswap.integral_prod_left.congr (Eventually.of_forall hrow)
  refine ⟨(integrable_indicator_iff hS).mp hI, ?_⟩
  refine (riesz_pairEnergy_eq_coulombPair p alpha rho (densityIndicator S)).trans ?_
  refine (coulombPair_symm (AlphaZero.zeroParameters N p (2 * p) alpha) rho (densityIndicator S)).trans ?_
  change (∫ z, F z ∂((lebesgue N).prod (lebesgue N))) = _
  rw [integral_prod _ hswap]
  calc
    _ = ∫ x, S.indicator (SmallSetInteraction.densityPotential N alpha rho) x ∂lebesgue N :=
      integral_congr_ae (Eventually.of_forall hrow)
    _ = _ := integral_indicator hS

/-- This is the actual derivative, obtained from the paid original pair
quadratic and Fubini row; it is not an auxiliary expression called a derivative. -/
theorem rieszDensityEnergy_indicator_hasDerivAt_zero {N : ℕ} {p alpha : ℝ}
    (hparams : (AlphaZero.zeroParameters N p (2 * p) alpha).IsAdmissible)
    {rho : Profile N} (hnn : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) {S : Set (Space N)}
    (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) :
    HasDerivAt (fun t => rieszDensityEnergy N alpha (indicatorPerturbation rho S t))
      (2 * ∫ x in S, SmallSetInteraction.densityPotential N alpha rho x ∂lebesgue N) 0 := by
  have hcross := (indicator_mixed_pair_eq_setPotential hparams hnn hm h2 hS hSf).2
  let L := AlphaZero.pairEnergy (rieszKernel N alpha) rho (densityIndicator S)
  let B := rieszDensityEnergy N alpha (densityIndicator S)
  have hpoly : HasDerivAt (fun t : ℝ => rieszDensityEnergy N alpha rho + 2 * t * L + t ^ 2 * B)
      (2 * L) 0 := by
    have h := ((hasDerivAt_const 0 (rieszDensityEnergy N alpha rho)).add
      ((hasDerivAt_id 0).const_mul (2 * L))).add (((hasDerivAt_id 0).pow 2).mul_const B)
    change HasDerivAt
      (fun t : ℝ => rieszDensityEnergy N alpha rho + 2 * L * t + t ^ 2 * B)
      (0 + 2 * L * 1 + (2 : ℝ) * (0 : ℝ) ^ (2 - 1 : ℕ) * 1 * B) 0 at h
    have h' : HasDerivAt
        (fun t : ℝ => rieszDensityEnergy N alpha rho + 2 * L * t + t ^ 2 * B)
        (2 * L) 0 := by
      convert h using 1 <;> first | rfl | norm_num
    have heq :
        (fun t : ℝ => rieszDensityEnergy N alpha rho + 2 * L * t + t ^ 2 * B) =
          (fun t : ℝ => rieszDensityEnergy N alpha rho + 2 * t * L + t ^ 2 * B) := by
      funext t
      ring
    rw [heq] at h'
    exact h'
  have hactual : HasDerivAt (fun t => rieszDensityEnergy N alpha (indicatorPerturbation rho S t))
      (2 * L) 0 := hpoly.congr_of_eventuallyEq (Eventually.of_forall fun t =>
    rieszDensityEnergy_indicator_quadratic hparams hnn hm h2 hS hSf t)
  simpa only [L, hcross] using hactual

end TfcTf000.CriticalProfile
end
end


section

/-!
# Exact original bare-kernel equation and physical radius

F047 / TF010, matched component equations (3.1) and (4.1).
LargeQKernel/Profile exports the generic p>2 original closed profile without
a q-large restriction. Its Gamma row and original potential-scale consumers
are reused. Bare factorization is the same null-pole normalization as the
accepted EndpointEquation public API, adapted to the supported density.
No existence, support, boundary row, uniform bound or derivative is assumed
in an original-ground consumer. All integrals retain original Lebesgue Haar.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.Pgt2NearNewton

open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse

def bareProfileKernel (N : ℕ) (alpha p : ℝ) (v : Profile N) (x : Space N) : ℝ :=
  TfcTf000.Endpoint.bareKernelPotential N ((N : ℝ) - alpha)
    (TfcTf000.LargeQ.profileDensity p v) x

theorem profileKernel_Gamma {N : ℕ} (hN : 1 ≤ N) (alpha p : ℝ)
    (v : Profile N) (x : Space N) :
    TfcTf000.LargeQ.profileKernel N alpha p v x =
      rieszConstant N alpha * bareProfileKernel N alpha p v x := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hne : ∀ᵐ y ∂lebesgue N, y ≠ x := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne x
  unfold TfcTf000.LargeQ.profileKernel TfcTf000.SmallSetInteraction.densityPotential bareProfileKernel TfcTf000.Endpoint.bareKernelPotential
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hne] with y hy
  have hxy : x - y ≠ 0 := fun h => hy (sub_eq_zero.mp h).symm
  rw [rieszKernel_eq_of_ne_zero N alpha hxy,
    show -((N : ℝ) - alpha) = alpha - (N : ℝ) by ring]
  ring

theorem bareProfileKernel_row_integrable {N : ℕ} (hN : 1 ≤ N) {alpha p : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 0 ≤ p) {v : Profile N}
    (hv : ContinuousOn v (TfcTf000.LargeQ.closedUnitBall N)) (x : Space N) :
    Integrable (fun y => ‖x - y‖ ^ (alpha - (N : ℝ)) *
      TfcTf000.LargeQ.profileDensity p v y) (lebesgue N) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hc : 0 < rieszConstant N alpha := rieszConstant_pos ha haN
  have hi : Integrable (fun y => rieszKernel N alpha (x - y) *
      TfcTf000.LargeQ.profileDensity p v y) (lebesgue N) :=
    (TfcTf000.LargeQ.profileKernel_row_and_continuous hN ha haN hp hv).1 x
  have hne : ∀ᵐ y ∂lebesgue N, y ≠ x := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne x
  apply (hi.const_mul (rieszConstant N alpha)⁻¹).congr
  filter_upwards [hne] with y hy
  have hxy : x - y ≠ 0 := fun h => hy (sub_eq_zero.mp h).symm
  rw [rieszKernel_eq_of_ne_zero N alpha hxy]
  field_simp [hc.ne']

theorem original_profile_potential_scale {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (x : Space params.N) :
    potential params u (w.supportRadius • x) =
      rieszConstant params.N params.alpha * (jumpValue params.p params.q) ^ params.p *
        w.supportRadius ^ params.alpha *
        bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) x := by
  have hs : potential params u (w.supportRadius • x) =
      (jumpValue params.p params.q) ^ params.p * w.supportRadius ^ params.alpha *
        TfcTf000.LargeQ.profileKernel params.N params.alpha params.p (interiorProfile (params := params) w) x :=
    TfcTf000.LargeQ.innerProfile_potential_scale w hu hp x
  rw [profileKernel_Gamma hu.isAdmissible.1] at hs
  calc
    _ = _ := hs
    _ = _ := by ring

theorem original_profile_boundary_scale {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {e : Space params.N} (he : ‖e‖ = 1) :
    jumpLevel params.p params.q =
      rieszConstant params.N params.alpha * (jumpValue params.p params.q) ^ params.p *
        w.supportRadius ^ params.alpha *
        bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) e := by
  have hb : jumpLevel params.p params.q =
      (jumpValue params.p params.q) ^ params.p * w.supportRadius ^ params.alpha *
        TfcTf000.LargeQ.profileKernel params.N params.alpha params.p (interiorProfile (params := params) w) e :=
    TfcTf000.LargeQ.innerProfile_boundary_scale w hu hp he
  rw [profileKernel_Gamma hu.isAdmissible.1] at hb
  calc
    _ = _ := hb
    _ = _ := by ring

theorem original_profile_boundary_kernel_pos {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {e : Space params.N} (he : ‖e‖ = 1) :
    0 < bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) e := by
  have hR := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hL := TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hc : 0 < rieszConstant params.N params.alpha * (jumpValue params.p params.q) ^ params.p *
      w.supportRadius ^ params.alpha :=
    mul_pos (mul_pos (rieszConstant_pos hu.isAdmissible.alpha_pos hu.isAdmissible.alpha_lt_N)
      (Real.rpow_pos_of_pos hL _)) (Real.rpow_pos_of_pos hR _)
  have hb := original_profile_boundary_scale w hu hp he
  by_contra hnot
  have hprod := mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt hnot)
  rw [← hb] at hprod
  exact (not_le_of_gt (jumpLevel_pos hp hu.isAdmissible.q_gt_p)) hprod

theorem original_profile_radius_power {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {e : Space params.N} (he : ‖e‖ = 1) :
    w.supportRadius ^ params.alpha = jumpLevel params.p params.q /
      (rieszConstant params.N params.alpha * (jumpValue params.p params.q) ^ params.p *
        bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) e) := by
  have hL := TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hden : rieszConstant params.N params.alpha * (jumpValue params.p params.q) ^ params.p *
      bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) e ≠ 0 :=
    (mul_pos (mul_pos (rieszConstant_pos hu.isAdmissible.alpha_pos hu.isAdmissible.alpha_lt_N)
      (Real.rpow_pos_of_pos hL _)) (original_profile_boundary_kernel_pos w hu hp he)).ne'
  apply (eq_div_iff hden).mpr
  calc
    _ = rieszConstant params.N params.alpha * (jumpValue params.p params.q) ^ params.p *
        w.supportRadius ^ params.alpha *
        bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) e := by ring
    _ = _ := (original_profile_boundary_scale w hu hp he).symm

theorem original_profile_normalized_potential {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {e : Space params.N} (he : ‖e‖ = 1) (x : Space params.N) :
    potential params u (w.supportRadius • x) = jumpLevel params.p params.q *
      bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) x /
      bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) e := by
  rw [original_profile_potential_scale w hu hp x]
  apply (eq_div_iff (original_profile_boundary_kernel_pos w hu hp he).ne').mpr
  calc
    _ = (rieszConstant params.N params.alpha * (jumpValue params.p params.q) ^ params.p *
        w.supportRadius ^ params.alpha *
        bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) e) *
        bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) x := by ring
    _ = _ := by rw [← original_profile_boundary_scale w hu hp he]

theorem original_profile_fixed_point {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {e x : Space params.N} (he : ‖e‖ = 1) (hx : ‖x‖ ≤ 1) :
    interiorProfile (params := params) w x =
      branchInverse params.p params.q (jumpValue params.p params.q)
        (jumpLevel params.p params.q *
          bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) x /
          bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) e) /
        jumpValue params.p params.q := by
  unfold interiorProfile
  rw [original_profile_normalized_potential w hu hp he x]
  rfl

end TfcTf000.Pgt2NearNewton
end
end


section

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
end
end


section

/-!
# Genuine fixed-ball positive-profile kernel jets

F047 / TF010, matched component Sections 3 and 4. The signed continuous
direction needs no spatial derivative. Compactness bounds both profiles,
and the original floor one supplies a COMMON positive time interval.
The actual bare singular row is L1 before dominated differentiation.
The generic real-power bound from CriticalProfilePositivePowerJet and
Mathlib's integral derivative theorem are reused at their exact scopes.
No sphere source, radius jet, local inverse or capture premise is supplied.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar
open TfcTf000.Endpoint (unitBall)

def trialProfile {N : ℕ} (W eta : Profile N) (t : ℝ) : Profile N :=
  fun y => W y + t * eta y

def bareDirectionKernel (N : ℕ) (alpha p : ℝ) (W eta : Profile N)
    (x : Space N) : ℝ :=
  ∫ y in unitBall N, ‖x - y‖ ^ (alpha - (N : ℝ)) * W y ^ (p - 1) * eta y
    ∂lebesgue N

theorem bareProfileKernel_setIntegral {N : ℕ} (alpha p : ℝ)
    (v : Profile N) (x : Space N) :
    bareProfileKernel N alpha p v x =
      ∫ y in unitBall N, ‖x - y‖ ^ (alpha - (N : ℝ)) * absPow p v y ∂lebesgue N := by
  unfold bareProfileKernel TfcTf000.Endpoint.bareKernelPotential TfcTf000.LargeQ.profileDensity
  rw [show -((N : ℝ) - alpha) = alpha - (N : ℝ) by ring]
  have heq : (fun y : Space N => ‖x - y‖ ^ (alpha - (N : ℝ)) *
      (unitBall N).indicator (absPow p v) y) =
      (unitBall N).indicator (fun y => ‖x - y‖ ^ (alpha - (N : ℝ)) * absPow p v y) := by
    funext y
    by_cases hy : y ∈ unitBall N
    · simp only [indicator_of_mem hy]
    · simp only [indicator_of_notMem hy, mul_zero]
  rw [heq, integral_indicator (show MeasurableSet (unitBall N) from measurableSet_ball)]

theorem bareKernelWeight_integrableOn {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) :
    IntegrableOn (fun y => ‖x - y‖ ^ (alpha - (N : ℝ))) (unitBall N) (lebesgue N) := by
  have hconst : ContinuousOn (fun _ : Space N => (1 : ℝ)) (TfcTf000.LargeQ.closedUnitBall N) :=
    continuous_const.continuousOn
  have hi := bareProfileKernel_row_integrable hN ha haN (p := (0 : ℝ)) le_rfl hconst x
  have heq : (fun y : Space N => ‖x - y‖ ^ (alpha - (N : ℝ)) *
      TfcTf000.LargeQ.profileDensity 0 (fun _ => (1 : ℝ)) y) =
      (unitBall N).indicator (fun y => ‖x - y‖ ^ (alpha - (N : ℝ))) := by
    funext y
    by_cases hy : y ∈ unitBall N
    · simp only [TfcTf000.LargeQ.profileDensity, absPow, indicator_of_mem hy,
        abs_one, Real.one_rpow, mul_one]
    · simp only [TfcTf000.LargeQ.profileDensity, indicator_of_notMem hy, mul_zero]
  rw [heq] at hi
  exact (MeasureTheory.integrable_indicator_iff (μ := lebesgue N)
    (f := fun y : Space N => ‖x - y‖ ^ (alpha - (N : ℝ)))
    (show MeasurableSet (unitBall N) from measurableSet_ball)).mp hi

theorem bareProfileKernel_trial_jet {N : ℕ} (hN : 1 ≤ N) {alpha p : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 2 < p) {W eta : Profile N}
    (hW : ContinuousOn W (Metric.closedBall (0 : Space N) 1))
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space N) 1))
    (hFloor : ∀ y ∈ Metric.closedBall (0 : Space N) 1, 1 ≤ W y) (x : Space N) :
    IntegrableOn (fun y => ‖x - y‖ ^ (alpha - (N : ℝ)) * W y ^ (p - 1) * eta y)
        (unitBall N) (lebesgue N) ∧
      HasDerivAt (fun t => bareProfileKernel N alpha p (trialProfile W eta t) x)
        (p * bareDirectionKernel N alpha p W eta x) 0 := by
  have hp0 : 0 < p := by linarith
  let mu : Measure (Space N) := (lebesgue N).restrict (unitBall N)
  let K : Profile N := fun y => ‖x - y‖ ^ (alpha - (N : ℝ))
  have hK : Integrable K mu := bareKernelWeight_integrableOn hN ha haN x
  have hKn (y : Space N) : 0 ≤ K y := Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space N) 1).bddAbove_image hW.norm
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : Space N) 1).bddAbove_image hEta.norm
  let M : ℝ := max C 1
  let E : ℝ := max D 0
  have hM1 : 1 ≤ M := le_max_right _ _
  have hE0 : 0 ≤ E := le_max_right _ _
  have hWM (y : Space N) (hy : y ∈ Metric.closedBall (0 : Space N) 1) : ‖W y‖ ≤ M :=
    (hC ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hEtaE (y : Space N) (hy : y ∈ Metric.closedBall (0 : Space N) 1) : ‖eta y‖ ≤ E :=
    (hD ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  let delta : ℝ := 1 / (2 * (E + 1))
  have hd : 0 < delta := by dsimp [delta]; positivity
  let B : ℝ := TfcTf000.CriticalProfile.positivePowerBound p 1 M
  have hB0 : 0 ≤ B := by
    dsimp [B, TfcTf000.CriticalProfile.positivePowerBound]
    positivity
  let F : ℝ → Space N → ℝ := fun t y => K y * absPow p (trialProfile W eta t) y
  let F' : ℝ → Space N → ℝ := fun t y => K y * (p * (W y + t * eta y) ^ (p - 1) * eta y)
  let bound : Profile N := fun y => (B * E) * K y
  have hmem : ∀ᵐ y ∂mu, y ∈ unitBall N :=
    self_mem_ae_restrict (show MeasurableSet (unitBall N) from measurableSet_ball)
  have hWmeas : AEStronglyMeasurable W mu :=
    (hW.mono Metric.ball_subset_closedBall).aestronglyMeasurable
      (μ := lebesgue N) measurableSet_ball
  have hEtaMeas : AEStronglyMeasurable eta mu :=
    (hEta.mono Metric.ball_subset_closedBall).aestronglyMeasurable
      (μ := lebesgue N) measurableSet_ball
  have hBaseMeas (t : ℝ) : AEMeasurable (fun y => W y + t * eta y) mu := by
    convert hWmeas.aemeasurable.add (aemeasurable_const.mul hEtaMeas.aemeasurable) using 1 <;> rfl
  have hPowMeas (t : ℝ) : AEStronglyMeasurable (fun y => |W y + t * eta y| ^ p) mu :=
    ((hBaseMeas t).abs.pow_const p).aestronglyMeasurable
  have hFmeas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) mu :=
    Eventually.of_forall (fun t => by
      convert hK.1.mul (hPowMeas t) using 1 <;> rfl)
  have hFI : Integrable (F 0) mu := by
    change Integrable (fun y => K y * |W y + (0 : ℝ) * eta y| ^ p) mu
    apply hK.mul_bdd (hPowMeas 0)
    filter_upwards [hmem] with y hy
    have hWM' : |W y| ≤ M := by simpa only [Real.norm_eq_abs] using hWM y (Metric.ball_subset_closedBall hy)
    simp only [zero_mul, add_zero, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (W y)) p)]
    exact Real.rpow_le_rpow (abs_nonneg _) hWM' (by linarith : 0 ≤ p)
  have hF'meas : AEStronglyMeasurable (F' 0) mu := by
    have hm : AEMeasurable (fun y => K y * (p * (W y + (0 : ℝ) * eta y) ^ (p - 1) * eta y)) mu := by
      convert hK.1.aemeasurable.mul
        ((aemeasurable_const.mul ((hBaseMeas 0).pow_const (p - 1))).mul hEtaMeas.aemeasurable)
        using 1 <;> rfl
    exact hm.aestronglyMeasurable
  have hpath (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) delta) (y : Space N)
      (hy : y ∈ unitBall N) : 1 / 2 ≤ W y + t * eta y ∧ W y + t * eta y ≤ M + 1 / 2 := by
    have htabs : |t| < 1 / (2 * (E + 1)) := by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, delta] using ht
    have htprod : |t| * (2 * (E + 1)) < 1 :=
      (lt_div_iff₀ (by positivity : 0 < 2 * (E + 1))).mp htabs
    have hsmall : |t * eta y| < 1 / 2 := by
      have hEta' : |eta y| ≤ E := by
        simpa only [Real.norm_eq_abs] using hEtaE y (Metric.ball_subset_closedBall hy)
      rw [abs_mul]
      have hmul := mul_le_mul_of_nonneg_left hEta' (abs_nonneg t)
      nlinarith [abs_nonneg t]
    have hWlower := hFloor y (Metric.ball_subset_closedBall hy)
    have hWupper := (le_abs_self (W y)).trans
      (show |W y| ≤ M by simpa only [Real.norm_eq_abs] using hWM y (Metric.ball_subset_closedBall hy))
    constructor <;> linarith [neg_abs_le (t * eta y), le_abs_self (t * eta y)]
  have hboundI : Integrable bound mu := hK.const_mul (B * E)
  have hbound : ∀ᵐ y ∂mu, ∀ t ∈ Metric.ball (0 : ℝ) delta, ‖F' t y‖ ≤ bound y := by
    filter_upwards [hmem] with y hy
    intro t ht
    obtain ⟨hlo, hhi⟩ := hpath t ht y hy
    have hb : ‖p * (W y + t * eta y) ^ (p - 1)‖ ≤ B :=
      TfcTf000.CriticalProfile.positive_power_derivative_bound (by linarith : 0 < p)
        zero_lt_one hM1 hlo hhi
    calc
      ‖F' t y‖ = K y * (‖p * (W y + t * eta y) ^ (p - 1)‖ * ‖eta y‖) := by
        simp only [F', norm_mul, Real.norm_of_nonneg (hKn y)]
      _ ≤ K y * (B * E) := mul_le_mul_of_nonneg_left
        (mul_le_mul hb (hEtaE y (Metric.ball_subset_closedBall hy)) (norm_nonneg _) hB0) (hKn y)
      _ = bound y := by dsimp [bound]; ring
  have hdiff : ∀ᵐ y ∂mu, ∀ t ∈ Metric.ball (0 : ℝ) delta,
      HasDerivAt (fun a => F a y) (F' t y) t := by
    filter_upwards [hmem] with y hy
    intro t ht
    have hpos : 0 < W y + t * eta y := by
      have hlo := (hpath t ht y hy).1
      linarith
    have hbase : HasDerivAt (fun a : ℝ => W y + a * eta y) (eta y) t := by
      simpa only [id_def, one_mul] using ((hasDerivAt_id t).mul_const (eta y)).const_add (W y)
    have habs : HasDerivAt (fun a : ℝ => |W y + a * eta y|) (eta y) t := by
      simpa only [Function.comp_def, one_mul] using (hasDerivAt_abs_pos hpos).comp t hbase
    have hpow := habs.rpow_const (p := p) (Or.inl (abs_ne_zero.mpr hpos.ne'))
    have hcoef : K y * (eta y * p * |W y + t * eta y| ^ (p - 1)) =
        K y * (p * |W y + t * eta y| ^ (p - 1) * eta y) := by ring
    simpa only [F, F', absPow, trialProfile, abs_of_pos hpos] using
      (hpow.const_mul (K y)).congr_deriv hcoef
  obtain ⟨hF'0I, hjet⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) hd) hFmeas hFI hF'meas hbound hboundI hdiff
  have hDirEq : (fun y => K y * W y ^ (p - 1) * eta y) = fun y => p⁻¹ * F' 0 y := by
    funext y
    dsimp only [F']
    simp only [zero_mul, add_zero]
    field_simp [(show p ≠ 0 from (show 0 < p by linarith).ne')] <;> ring
  have hDirI : Integrable (fun y => K y * W y ^ (p - 1) * eta y) mu := by
    rw [hDirEq]
    exact hF'0I.const_mul p⁻¹
  have hvalue : (∫ y, F' 0 y ∂mu) = p * bareDirectionKernel N alpha p W eta x := by
    change (∫ y, F' 0 y ∂mu) = p * ∫ y, K y * W y ^ (p - 1) * eta y ∂mu
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by
      dsimp only [F']; simp only [zero_mul, add_zero]; ring)
  have hfunction : (fun t : ℝ => ∫ y, F t y ∂mu) =
      fun t => bareProfileKernel N alpha p (trialProfile W eta t) x := by
    funext t
    exact (bareProfileKernel_setIntegral alpha p (trialProfile W eta t) x).symm
  rw [hfunction, hvalue] at hjet
  exact ⟨hDirI, hjet⟩

theorem original_profile_kernel_trial_jet {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (x : Space params.N) :
    IntegrableOn (fun y => ‖x - y‖ ^ (params.alpha - (params.N : ℝ)) *
        (interiorProfile (params := params) w y) ^ (params.p - 1) * eta y)
        (unitBall params.N) (lebesgue params.N) ∧
      HasDerivAt (fun t => bareProfileKernel params.N params.alpha params.p
          (trialProfile (interiorProfile (params := params) w) eta t) x)
        (params.p * bareDirectionKernel params.N params.alpha params.p
          (interiorProfile (params := params) w) eta x) 0 := by
  apply bareProfileKernel_trial_jet hu.isAdmissible.1 hu.isAdmissible.alpha_pos
    hu.isAdmissible.alpha_lt_N hp (interiorProfile_continuousOn w hu hp) hEta
  intro y hy
  apply interiorProfile_ge_one w hu hp
  simpa only [Metric.mem_closedBall, dist_zero_right] using hy

end TfcTf000.Pgt2NearNewton
end
end
