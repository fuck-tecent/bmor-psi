import Conjectures.Tfc.Tf001.OuterShell
import Conjectures.Tfc.Tf028.CriticalProfileSharpQuotient
import Mathlib.Analysis.Calculus.Deriv.Pow

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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
