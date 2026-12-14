import Conjectures.Tfc.Tf000.UniversalIntegrability
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Conjectures.Tfc.Tf000.RieszSplitLp
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Conjectures.Tfc.Tf000.YoungEnergy
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic
import Conjectures.Tfc.Tf001.PotentialRegularity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Conjectures.Tfc.Tf008.Pack01
import Conjectures.Tfc.Tf008.Pack02

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual displacement/correlation change of variables

F040, shape-proof Section 3.1. The two-point real interaction is changed to
the literal weighted correlation integral by a measure-preserving shear,
actual product integrability and Fubini. The original-domain consumers pay
their product input using the frozen universal Riesz integrability theorem;
they do not assume a target correlation formula or interaction finiteness.
-/

open MeasureTheory

namespace TfcTf000.AlphaZero

private theorem displacement_data {N : ℕ} {K f : Profile N}
    (hint : Integrable (pairIntegrand K f f) ((lebesgue N).prod (lebesgue N))) :
    Integrable (fun z => K z * correlation f z) (lebesgue N) ∧
      pairEnergy K f f = ∫ z, K z * correlation f z ∂lebesgue N := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let F : Space N × Space N → ℝ :=
    fun z => pairIntegrand K f f (z.1, z.1 + z.2)
  have hmp := measurePreserving_prod_add (lebesgue N) (lebesgue N)
  have hFI : Integrable F ((lebesgue N).prod (lebesgue N)) :=
    hmp.integrable_comp_of_integrable hint
  have hchange : (∫ z, F z ∂((lebesgue N).prod (lebesgue N))) = pairEnergy K f f :=
    hmp.integral_comp (MeasurableEquiv.shearAddRight (Space N)).measurableEmbedding
      (pairIntegrand K f f)
  have hrow (z : Space N) : (∫ x, F (x, z) ∂lebesgue N) = K (-z) * correlation f (-z) := by
    calc
      _ = ∫ x, K (-z) * (f x * f (x + z)) ∂lebesgue N := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          simp only [F, pairIntegrand, sub_add_eq_sub_sub, sub_self, zero_sub]
          ring
      _ = _ := by
        rw [integral_const_mul]
        simp only [correlation, sub_neg_eq_add]
  have hneg : Integrable (fun z => K (-z) * correlation f (-z)) (lebesgue N) := by
    apply hFI.integral_prod_right.congr
    exact Filter.Eventually.of_forall hrow
  constructor
  · simpa only [neg_neg] using hneg.comp_neg
  · calc
      pairEnergy K f f = ∫ z, F z ∂((lebesgue N).prod (lebesgue N)) := hchange.symm
      _ = ∫ z, ∫ x, F (x, z) ∂lebesgue N ∂lebesgue N := integral_prod_symm _ hFI
      _ = ∫ z, K (-z) * correlation f (-z) ∂lebesgue N :=
        integral_congr_ae (Filter.Eventually.of_forall hrow)
      _ = _ := integral_neg_eq_self (fun z => K z * correlation f z) (lebesgue N)

theorem weighted_correlation_integrable {N : ℕ} {K f : Profile N}
    (hint : Integrable (pairIntegrand K f f) ((lebesgue N).prod (lebesgue N))) :
    Integrable (fun z => K z * correlation f z) (lebesgue N) :=
  (displacement_data hint).1

theorem pairEnergy_eq_correlation {N : ℕ} {K f : Profile N}
    (hint : Integrable (pairIntegrand K f f) ((lebesgue N).prod (lebesgue N))) :
    pairEnergy K f f = ∫ z, K z * correlation f z ∂lebesgue N :=
  (displacement_data hint).2

/-- The requested correlation identity is a consequence for every REAL
original admissible profile, with no extra finiteness or support input. -/
theorem interaction_eq_correlation {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) :
    interaction params u = ∫ z, rieszKernel params.N params.alpha z *
      correlation (absPow params.p u) z ∂lebesgue params.N := by
  have hi : Integrable (pairIntegrand (rieszKernel params.N params.alpha)
      (absPow params.p u) (absPow params.p u))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
    exact (hu.coulomb_integrable hp).congr (Filter.Eventually.of_forall fun z => by
      change absPow params.p u z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2) =
          absPow params.p u z.1 * rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2
      ring)
  have hpair : interaction params u = pairEnergy (rieszKernel params.N params.alpha)
      (absPow params.p u) (absPow params.p u) := by
    simpa only [pairEnergy, pairIntegrand, mul_assoc] using hu.interaction_eq_coulomb hp
  exact hpair.trans (pairEnergy_eq_correlation hi)

theorem original_weighted_correlation_integrable {params : Parameters}
    (hp : params.IsAdmissible) {u : Profile params.N} (hu : AdmissibleFunction params u) :
    Integrable (fun z => rieszKernel params.N params.alpha z *
      correlation (absPow params.p u) z) (lebesgue params.N) := by
  apply weighted_correlation_integrable
  exact (hu.coulomb_integrable hp).congr (Filter.Eventually.of_forall fun z => by
    change absPow params.p u z.1 *
      (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2) =
        absPow params.p u z.1 * rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2
    ring)

end TfcTf000.AlphaZero
end S01

section S02
/-!
# Literal near Riesz mass and its geometric Gamma coefficient

F040, shape-proof Sections 3.2 and 4, also used by the approved strict-branch
near/far adaptation. The explicit omega is identified with N times the
actual Euclidean unit-ball volume. The near-kernel integral is computed by
Mathlib's proved polar change of variables and the genuine scalar integral.
No kernel mass, interaction estimate or source limit is postulated.
-/

open MeasureTheory Set

namespace TfcTf000.AlphaZero

theorem unitBall_real_gamma {N : ℕ} (hN : 1 ≤ N) :
    (lebesgue N).real (Metric.ball (0 : Space N) 1) =
      Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hg : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hnonneg : 0 ≤ Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1) :=
    div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hg.le
  have hvol := EuclideanSpace.volume_ball (Fin N) (0 : Space N) (1 : ℝ)
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul] at hvol
  change (volume (Metric.ball (0 : Space N) 1)).toReal = _
  rw [hvol, ENNReal.toReal_ofReal hnonneg]

/-- Geometric identification includes N=1 and retains the canonical volume. -/
theorem sphereCoefficient_eq_dimension_ballVolume {N : ℕ} (hN : 1 ≤ N) :
    sphereCoefficient N = (N : ℝ) * (lebesgue N).real (Metric.ball (0 : Space N) 1) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hg := (Real.Gamma_pos_of_pos (half_pos hn)).ne'
  have hrec := Real.Gamma_add_one (half_pos hn).ne'
  have hpow : Real.sqrt Real.pi ^ N = Real.pi ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  rw [unitBall_real_gamma hN, hpow, hrec]
  unfold sphereCoefficient
  field_simp [hg, hn.ne'] <;> ring

private theorem integral_scalar_near_power {alpha : ℝ} (ha : 0 < alpha) :
    (∫ r in Ioo (0 : ℝ) 1, r ^ (alpha - 1)) = 1 / alpha := by
  have h := integral_rpow (a := (0 : ℝ)) (b := 1)
    (r := alpha - 1) (Or.inl (by linarith : -1 < alpha - 1))
  have hexp : alpha - 1 + 1 = alpha := by ring
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hexp] at h
  simpa only [Real.one_rpow, Real.zero_rpow ha.ne', sub_zero] using h

theorem rieszNear_integrable {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    Integrable (rieszNearKernel N alpha) (lebesgue N) :=
  (rieszKernel_integrableOn_ball hN ha haN 1).integrable_indicator measurableSet_ball

/-- The actual unit-radius near kernel has exactly the original mass factor. -/
theorem rieszNear_integral {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    (∫ x, rieszNearKernel N alpha x ∂lebesgue N) = kernelMassFactor N alpha := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let f : ℝ → ℝ := (Iio 1).indicator (fun r => rieszConstant N alpha * r ^ (alpha - (N : ℝ)))
  have hrepr : rieszNearKernel N alpha = fun x => f ‖x‖ := by
    funext x
    have hkernel := congrFun (rieszKernel_eq_norm_rpow haN) x
    by_cases hx : x ∈ Metric.ball (0 : Space N) 1
    · have hxnorm : ‖x‖ ∈ Iio (1 : ℝ) := by
        simpa only [Metric.mem_ball, dist_zero_right, mem_Iio] using hx
      simp only [rieszNearKernel, indicator_of_mem hx, f, indicator_of_mem hxnorm, hkernel]
    · have hxnorm : ‖x‖ ∉ Iio (1 : ℝ) := by
        simpa only [Metric.mem_ball, dist_zero_right, mem_Iio] using hx
      simp only [rieszNearKernel, indicator_of_notMem hx, f, indicator_of_notMem hxnorm]
  have hscalar : (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * f r) =
      rieszConstant N alpha / alpha := by
    calc
      _ = ∫ r in Ioi (0 : ℝ),
          (Iio 1).indicator (fun r => rieszConstant N alpha * r ^ (alpha - 1)) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        have hrpos : 0 < r := hr
        by_cases hr1 : r ∈ Iio (1 : ℝ)
        · simp only [f, indicator_of_mem hr1]
          rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one]
          calc
            r ^ ((N : ℝ) - 1) * (rieszConstant N alpha * r ^ (alpha - (N : ℝ))) =
                rieszConstant N alpha *
                  (r ^ ((N : ℝ) - 1) * r ^ (alpha - (N : ℝ))) := by ring
            _ = _ := by
              rw [← Real.rpow_add hrpos]
              congr 2
              ring
        · simp only [f, indicator_of_notMem hr1, mul_zero]
      _ = ∫ r in Ioo (0 : ℝ) 1, rieszConstant N alpha * r ^ (alpha - 1) := by
        rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
      _ = rieszConstant N alpha / alpha := by
        rw [integral_const_mul, integral_scalar_near_power ha]
        ring
  rw [hrepr, integral_fun_norm_addHaar (lebesgue N) f]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, hscalar]
  rw [← mul_assoc, ← sphereCoefficient_eq_dimension_ballVolume hN,
    kernelMassFactor_eq_rieszConstant hN ha]
  ring

theorem rieszNear_absolute_integral {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    (∫ x, |rieszNearKernel N alpha x| ∂lebesgue N) = kernelMassFactor N alpha := by
  have heq : (fun x => |rieszNearKernel N alpha x|) = rieszNearKernel N alpha := by
    funext x
    apply abs_of_nonneg
    by_cases hx : x ∈ Metric.ball (0 : Space N) 1
    · simpa only [rieszNearKernel, indicator_of_mem hx] using rieszKernel_nonneg ha haN x
    · simp only [rieszNearKernel, indicator_of_notMem hx, le_refl]
  rw [heq]
  exact rieszNear_integral hN ha haN

/-- Quantitative actual near-pair estimate for every L2 density. -/
theorem rieszNear_pairEnergy_bound {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) :
    |pairEnergy (rieszNearKernel N alpha) rho rho| ≤ massL2 rho * kernelMassFactor N alpha := by
  have h := pairEnergy_abs_bound_L2_L1 hrho (rieszNear_integrable hN ha haN)
  rw [rieszNear_absolute_integral hN ha haN] at h
  exact h

end TfcTf000.AlphaZero
end S02

section S03
/-!
# Quantitative actual Young bound for unit density moments

F040, shape-proof Section 4, ordinary Young range 1<m<2 only. The frozen
YoungEnergy qualitative criterion is reused for product integrability.
The new quantitative implication uses Mathlib's proved finite-product
Holder inequality; no private frozen lemma or convolution bound is assumed.
This is also the strict-branch far estimate when 1<p<2. The m<=1 critical
case is handled by the distinct actual L1 estimate, not by this theorem.
-/

open MeasureTheory
open scoped ENNReal

namespace TfcTf000.AlphaZero

private theorem integral_weighted_product_three {X : Type*} [MeasurableSpace X]
    {mu : Measure X} {F G H : X → ℝ} {a b c : ℝ}
    (hF : Integrable F mu) (hG : Integrable G mu) (hH : Integrable H mu)
    (hFn : ∀ x, 0 ≤ F x) (hGn : ∀ x, 0 ≤ G x) (hHn : ∀ x, 0 ≤ H x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    (∫ x, F x ^ a * G x ^ b * H x ^ c ∂mu) ≤
      (∫ x, F x ∂mu) ^ a * (∫ x, G x ∂mu) ^ b * (∫ x, H x ∂mu) ^ c := by
  let v : Fin 3 → X → ℝ≥0∞ :=
    ![fun x => ENNReal.ofReal (F x), fun x => ENNReal.ofReal (G x), fun x => ENNReal.ofReal (H x)]
  let w : Fin 3 → ℝ := ![a, b, c]
  have hv : ∀ i ∈ (Finset.univ : Finset (Fin 3)), AEMeasurable (v i) mu := by
    intro i hi
    fin_cases i
    · exact hF.aemeasurable.ennreal_ofReal
    · exact hG.aemeasurable.ennreal_ofReal
    · exact hH.aemeasurable.ennreal_ofReal
  have hw : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
    simpa [Fin.sum_univ_three, w] using hsum
  have hwn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i hi
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have h := ENNReal.lintegral_prod_norm_pow_le (Finset.univ : Finset (Fin 3)) hv hw hwn
  simp only [Fin.prod_univ_three, v, w, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h
  have hFn' : 0 ≤ᵐ[mu] F := Filter.Eventually.of_forall hFn
  have hGn' : 0 ≤ᵐ[mu] G := Filter.Eventually.of_forall hGn
  have hHn' : 0 ≤ᵐ[mu] H := Filter.Eventually.of_forall hHn
  have hFt : (∫⁻ x, ENNReal.ofReal (F x) ∂mu) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable hFn').2 hF
  have hGt : (∫⁻ x, ENNReal.ofReal (G x) ∂mu) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hG.aestronglyMeasurable hGn').2 hG
  have hHt : (∫⁻ x, ENNReal.ofReal (H x) ∂mu) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hH.aestronglyMeasurable hHn').2 hH
  have htop := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha hFt)
      (ENNReal.rpow_ne_top_of_nonneg hb hGt)) (ENNReal.rpow_ne_top_of_nonneg hc hHt)
  have hreal := ENNReal.toReal_mono htop h
  have hm : AEStronglyMeasurable (fun x => F x ^ a * G x ^ b * H x ^ c) mu :=
    (((hF.aemeasurable.pow_const a).mul (hG.aemeasurable.pow_const b)).mul
      (hH.aemeasurable.pow_const c)).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[mu] (fun x => F x ^ a * G x ^ b * H x ^ c) :=
    Filter.Eventually.of_forall fun x =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (hFn x) a) (Real.rpow_nonneg (hGn x) b))
        (Real.rpow_nonneg (hHn x) c)
  have hprod : (∫⁻ x, ENNReal.ofReal (F x ^ a * G x ^ b * H x ^ c) ∂mu) =
      ∫⁻ x, ENNReal.ofReal (F x) ^ a * ENNReal.ofReal (G x) ^ b * ENNReal.ofReal (H x) ^ c ∂mu := by
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hFn x) a) (Real.rpow_nonneg (hGn x) b)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (hFn x) a),
      ENNReal.ofReal_rpow_of_nonneg (hFn x) ha,
      ENNReal.ofReal_rpow_of_nonneg (hGn x) hb,
      ENNReal.ofReal_rpow_of_nonneg (hHn x) hc]
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm, hprod]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← integral_eq_lintegral_of_nonneg_ae hFn' hF.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hGn' hG.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hHn' hH.aestronglyMeasurable] at hreal
  exact hreal

/-- Quantitative Young controls the actual ABSOLUTE pair integral. -/
theorem pair_norm_integral_bound_unit_moment {N : ℕ} {rho K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N))
    (hnorm : (∫ x, |rho x| ^ r ∂lebesgue N) = 1) :
    (∫ z, ‖pairIntegrand K rho rho z‖ ∂((lebesgue N).prod (lebesgue N))) ≤
      (∫ x, |K x| ^ t ∂lebesgue N) ^ (1 / t) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let a : ℝ := 1 - 1 / t
  let b : ℝ := 1 / (2 * t)
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hrel : 2 * t + r = 2 * r * t := by
    have h := hbalance
    field_simp [hr.ne', ht0.ne'] at h
    nlinarith
  have ha : 0 ≤ a := by
    have hi : 1 / t ≤ 1 := (div_le_iff₀ ht0).2 (by simpa only [one_mul] using ht.le)
    dsimp [a]
    linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsum : a + b + b = 1 := by dsimp [a, b]; field_simp [ht0.ne'] <;> ring
  have hexp : r * a + r * b = 1 := by
    dsimp [a, b]
    field_simp [ht0.ne'] <;> nlinarith [hrel]
  have htexp : t * b + t * b = 1 := by
    dsimp [b]
    field_simp [ht0.ne'] <;> ring
  have hbp : b + b = 1 / t := by dsimp [b]; field_simp [ht0.ne'] <;> ring
  have hrI : Integrable (fun x => |rho x| ^ r) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hrho.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top
  have hKI : Integrable (fun x => |K x| ^ t) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht0.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
  let F : Space N × Space N → ℝ := fun z => |rho z.1| ^ r * |rho z.2| ^ r
  let G : Space N × Space N → ℝ := fun z => |rho z.1| ^ r * |K (z.1 - z.2)| ^ t
  let H : Space N × Space N → ℝ := fun z => |rho z.2| ^ r * |K (z.1 - z.2)| ^ t
  have hFI : Integrable F ((lebesgue N).prod (lebesgue N)) := hrI.mul_prod hrI
  have hGI : Integrable G ((lebesgue N).prod (lebesgue N)) := by
    dsimp only [lebesgue] at hrI hKI ⊢
    have h := (measurePreserving_prod_sub (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hrI.mul_prod hKI.comp_neg)
    simpa only [Function.comp_def, G, neg_sub] using h
  have hHI : Integrable H ((lebesgue N).prod (lebesgue N)) := by
    dsimp only [lebesgue] at hrI hKI ⊢
    have h := (measurePreserving_sub_prod (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hKI.mul_prod hrI)
    simpa only [Function.comp_def, H, mul_comm] using h
  have hFn : ∀ z, 0 ≤ F z := fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hGn : ∀ z, 0 ≤ G z := fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hHn : ∀ z, 0 ≤ H z := fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hFint : (∫ z, F z ∂((lebesgue N).prod (lebesgue N))) = 1 := by
    have hmul : (∫ z : Space N × Space N, |rho z.1| ^ r * |rho z.2| ^ r
        ∂((lebesgue N).prod (lebesgue N))) =
        (∫ x, |rho x| ^ r ∂lebesgue N) * (∫ x, |rho x| ^ r ∂lebesgue N) :=
      integral_prod_mul (fun x : Space N => |rho x| ^ r) (fun x : Space N => |rho x| ^ r)
    change (∫ z : Space N × Space N, |rho z.1| ^ r * |rho z.2| ^ r
      ∂((lebesgue N).prod (lebesgue N))) = 1
    rw [hmul, hnorm, one_mul]
  have hGint : (∫ z, G z ∂((lebesgue N).prod (lebesgue N))) =
      ∫ x, |K x| ^ t ∂lebesgue N := by
    rw [integral_prod _ hGI]
    simp only [G]
    simp_rw [integral_const_mul, integral_sub_left_eq_self (fun x => |K x| ^ t) (lebesgue N)]
    rw [integral_mul_const, hnorm, one_mul]
  have hHint : (∫ z, H z ∂((lebesgue N).prod (lebesgue N))) =
      ∫ x, |K x| ^ t ∂lebesgue N := by
    rw [integral_prod_symm _ hHI]
    simp only [H]
    simp_rw [integral_const_mul, integral_sub_right_eq_self (fun x => |K x| ^ t)]
    rw [integral_mul_const, hnorm, one_mul]
  have hfactor : ∀ z : Space N × Space N,
      ‖pairIntegrand K rho rho z‖ = F z ^ a * G z ^ b * H z ^ b := by
    intro z
    symm
    dsimp only [F, G, H]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)]
    simp_rw [← Real.rpow_mul (abs_nonneg (rho z.1)), ← Real.rpow_mul (abs_nonneg (rho z.2)),
      ← Real.rpow_mul (abs_nonneg (K (z.1 - z.2)))]
    calc
      _ = (|rho z.1| ^ (r * a) * |rho z.1| ^ (r * b)) *
          (|rho z.2| ^ (r * a) * |rho z.2| ^ (r * b)) *
          (|K (z.1 - z.2)| ^ (t * b) * |K (z.1 - z.2)| ^ (t * b)) := by
        ring
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg (abs_nonneg (rho z.1)) (mul_nonneg hr.le ha) (mul_nonneg hr.le hb),
          ← Real.rpow_add_of_nonneg (abs_nonneg (rho z.2)) (mul_nonneg hr.le ha) (mul_nonneg hr.le hb),
          ← Real.rpow_add_of_nonneg (abs_nonneg (K (z.1 - z.2))) (mul_nonneg ht0.le hb) (mul_nonneg ht0.le hb),
          hexp, htexp, Real.rpow_one, Real.rpow_one, Real.rpow_one]
        simp only [pairIntegrand, Real.norm_eq_abs, abs_mul]
        ring
  have hgm := integral_weighted_product_three hFI hGI hHI hFn hGn hHn ha hb hb hsum
  rw [hFint, hGint, hHint, Real.one_rpow, one_mul,
    ← Real.rpow_add_of_nonneg
      (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) hb hb, hbp] at hgm
  calc
    _ = ∫ z, F z ^ a * G z ^ b * H z ^ b ∂((lebesgue N).prod (lebesgue N)) :=
      integral_congr_ae (Filter.Eventually.of_forall hfactor)
    _ ≤ _ := hgm

theorem pairEnergy_abs_bound_unit_moment {N : ℕ} {rho K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N))
    (hnorm : (∫ x, |rho x| ^ r ∂lebesgue N) = 1) :
    |pairEnergy K rho rho| ≤ (∫ x, |K x| ^ t ∂lebesgue N) ^ (1 / t) := by
  calc
    _ ≤ ∫ z, ‖pairIntegrand K rho rho z‖ ∂((lebesgue N).prod (lebesgue N)) := by
      simpa only [pairEnergy, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (pairIntegrand K rho rho)
    _ ≤ _ := pair_norm_integral_bound_unit_moment hr ht hbalance hrho hK hnorm

/-- Product finiteness is reused from the frozen qualitative theorem; the
quantitative estimate above is a distinct proved implication. -/
theorem pair_unit_moment_data {N : ℕ} {rho K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N))
    (hnorm : (∫ x, |rho x| ^ r ∂lebesgue N) = 1) :
    Integrable (pairIntegrand K rho rho) ((lebesgue N).prod (lebesgue N)) ∧
      |pairEnergy K rho rho| ≤ (∫ x, |K x| ^ t ∂lebesgue N) ^ (1 / t) :=
  ⟨YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hrho hrho hK,
    pairEnergy_abs_bound_unit_moment hr ht hbalance hrho hK hnorm⟩

end TfcTf000.AlphaZero
end S03

section S04
/-!
# Harmonicity of the literal Newton kernel away from its pole

F027, the necessary local differentiation input in original G1.1. First and
second Frechet derivatives of the norm power are computed from the squared
norm derivative and the scalar rpow chain rule. Their orthonormal trace is
computed explicitly; at exponent 2-N it vanishes. The original Gamma factor
and null-origin choice are preserved. No desired Laplacian or spherical mean
identity is a hypothesis. Integration of these derivatives over a sphere,
radial harmonic classification, and the equal-radius cap estimate remain
separate G1.1 obligations.
-/



open Set Filter MeasureTheory InnerProductSpace Laplacian
open scoped RealInnerProductSpace Topology

namespace TfcTf000.NewtonHarmonic

def normPowerGradient (N : ℕ) (p : ℝ) (x : Space N) : Space N →L[ℝ] ℝ :=
  (p * ‖x‖ ^ (p - 2)) • innerSL ℝ x

def normPowerHessian (N : ℕ) (p : ℝ) (x : Space N) :
    Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  let L : Space N →L[ℝ] (Space N →L[ℝ] ℝ) := innerSL ℝ
  (p * ‖x‖ ^ (p - 2)) • L +
    ((p * (p - 2) * ‖x‖ ^ (p - 4)) • innerSL ℝ x).smulRight (innerSL ℝ x)

/-- Unlike the global positive-power theorem, this chain rule works for the
actual negative Newton exponent because its pole is explicitly excluded. -/
theorem normPower_hasFDerivAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space N => ‖y‖ ^ p) (normPowerGradient N p x) x := by
  unfold normPowerGradient
  convert! (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := p / 2) (Or.inl (by simp [hx])) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _),
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

theorem normPower_fderiv {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    fderiv ℝ (fun y : Space N => ‖y‖ ^ p) x = normPowerGradient N p x :=
  (normPower_hasFDerivAt hx).fderiv

theorem normPowerGradient_hasFDerivAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (normPowerGradient N p) (normPowerHessian N p x) x := by
  have hc : HasFDerivAt (fun y : Space N => p * ‖y‖ ^ (p - 2))
      ((p * (p - 2) * ‖x‖ ^ (p - 4)) • innerSL ℝ x) x := by
    apply ((normPower_hasFDerivAt (p := p - 2) hx).const_mul p).congr_fderiv
    ext v
    simp only [normPowerGradient, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring_nf
  have h := hc.smul
    (innerSL ℝ : Space N →L[ℝ] (Space N →L[ℝ] ℝ)).hasFDerivAt
  change HasFDerivAt (normPowerGradient N p) (normPowerHessian N p x) x at h
  exact h

/-- The second derivative is proved for the actual fderiv, not just for a
separately named vector field. -/
theorem normPower_fderiv_hasFDerivAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fderiv ℝ (fun y : Space N => ‖y‖ ^ p)) (normPowerHessian N p x) x := by
  apply (normPowerGradient_hasFDerivAt hx).congr_of_eventuallyEq
  have hne : ∀ᶠ y : Space N in 𝓝 x, y ≠ 0 := by
    exact isOpen_ne.mem_nhds hx
  filter_upwards [hne] with y hy
  exact normPower_fderiv hy

theorem normPower_iteratedFDeriv_two {N : ℕ} {p : ℝ} {x : Space N}
    (hx : x ≠ 0) (v w : Space N) :
    iteratedFDeriv ℝ 2 (fun y : Space N => ‖y‖ ^ p) x ![v, w] =
      p * ‖x‖ ^ (p - 2) * ⟪v, w⟫ +
        p * (p - 2) * ‖x‖ ^ (p - 4) * (⟪x, v⟫ * ⟪x, w⟫) := by
  rw [iteratedFDeriv_two_apply, (normPower_fderiv_hasFDerivAt hx).fderiv]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    normPowerHessian, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  change p * ‖x‖ ^ (p - 2) * ⟪v, w⟫ +
      (p * (p - 2) * ‖x‖ ^ (p - 4) * ⟪x, v⟫) * ⟪x, w⟫ = _
  ring

/-- Explicit trace calculation of the norm-power Hessian in the original
Euclidean dimension. This is the source harmonicity input used by G1.1. -/
theorem laplacian_normPower {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    Δ (fun y : Space N => ‖y‖ ^ p) x = p * (p + (N : ℝ) - 2) * ‖x‖ ^ (p - 2) := by
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  have hdiag : ∀ i : Fin N, ⟪b i, b i⟫ = (1 : ℝ) := by
    intro i
    simpa only [ite_true] using (orthonormal_iff_ite.mp b.orthonormal i i)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [normPower_iteratedFDeriv_two hx, hdiag, mul_one, ← sq]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, b.sum_sq_inner_left]
  have hp : ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 = ‖x‖ ^ (p - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add (norm_pos_iff.mpr hx)]
    congr 1
    ring
  calc
    (N : ℝ) * (p * ‖x‖ ^ (p - 2)) +
        p * (p - 2) * ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 =
      (N : ℝ) * p * ‖x‖ ^ (p - 2) +
        p * (p - 2) * (‖x‖ ^ (p - 4) * ‖x‖ ^ 2) := by ring
    _ = (N : ℝ) * p * ‖x‖ ^ (p - 2) + p * (p - 2) * ‖x‖ ^ (p - 2) := by rw [hp]
    _ = _ := by ring

theorem normPower_contDiffAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : Space N => ‖y‖ ^ p) x :=
  (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

/-- The pole-free Newton power is harmonic in a neighborhood of each point. -/
theorem newtonPower_harmonicAt {N : ℕ} {x : Space N} (hx : x ≠ 0) :
    HarmonicAt (fun y : Space N => ‖y‖ ^ (2 - (N : ℝ))) x := by
  refine ⟨normPower_contDiffAt hx, ?_⟩
  have hne : ∀ᶠ y : Space N in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
  filter_upwards [hne] with y hy
  simp only [laplacian_normPower hy, sub_add_cancel, sub_self, mul_zero, zero_mul,
    Pi.zero_apply]

/-- The actual source Gamma kernel is harmonic away from its null-origin pole. -/
theorem rieszKernel_harmonicAt {N : ℕ} (hN : 3 ≤ N) {x : Space N} (hx : x ≠ 0) :
    HarmonicAt (rieszKernel N 2) x := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have h := (newtonPower_harmonicAt hx).const_smul (c := rieszConstant N 2)
  change HarmonicAt (fun y : Space N => rieszConstant N 2 * ‖y‖ ^ (2 - (N : ℝ))) x at h
  rw [rieszKernel_eq_norm_rpow hNr]
  exact h

theorem rieszKernel_harmonicOn_punctured {N : ℕ} (hN : 3 ≤ N) :
    HarmonicOnNhd (rieszKernel N 2) ({(0 : Space N)}ᶜ) := by
  intro x hx
  apply rieszKernel_harmonicAt hN
  simpa only [mem_compl_iff, mem_singleton_iff] using hx

end TfcTf000.NewtonHarmonic
end S04

section S05
/-!
# The literal Newton convolution in polar coordinates

F027, G1.2 of the reviewed original Newton proof. The polar change of variables
is proved from Mathlib's measure-preserving sphere/radius homeomorphism. Its
integrability input is discharged for the literal Gamma convolution using
the proved L1/local-density-bound theorem. The actual angular measure is
identified with the Gamma angular factor. The origin value and its first
moment integrability are consequently proved without a representation oracle.

The nonzero-radius shell value is a separate G1.1 obligation. In particular,
no equality with omega * max(r,s)^(2-N), no harmonic identity, and no claim
that the equal-radius singularity is integrable is assumed here. The original
ground-state proofs of the explicit L1 and local-density-bound premises must
still be supplied in the p<2 and p=2 sectors. This file is not full TF-002.
-/


open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.NewtonRepresentation

open TfcTf000.NewtonRadial TfcTf000.SmallSetInteraction

abbrev UnitSphere (N : ℕ) := Metric.sphere (0 : Space N) 1

/-- The angular measure constructed from the unchanged original volume. -/
def angularMeasure (N : ℕ) : Measure (UnitSphere N) :=
  (lebesgue N).toSphere

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- The polar pullback retains the original origin-zero representative. -/
def polarIntegrand (N : ℕ) (f : Profile N) : UnitSphere N × Ioi (0 : ℝ) → ℝ :=
  f ∘ Subtype.val ∘ (homeomorphUnitSphereProd (Space N)).symm

theorem polarIntegrand_apply (N : ℕ) (f : Profile N)
    (θ : UnitSphere N) (s : Ioi (0 : ℝ)) :
    polarIntegrand N f (θ, s) = f (s.1 • θ.1) := by
  simp only [polarIntegrand, Function.comp_def, homeomorphUnitSphereProd_symm_apply_coe]

/-- Actual whole-space integrability passes through the polar map. -/
theorem polar_integrable {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hf : Integrable f (lebesgue N)) :
    Integrable (polarIntegrand N f)
      ((angularMeasure N).prod (Measure.volumeIoiPow (N - 1))) := by
  let : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hsub : Integrable (fun y : ({(0 : Space N)}ᶜ : Set (Space N)) => f y)
      ((lebesgue N).comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.restrict
  have h := ((lebesgue N).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (homeomorphUnitSphereProd (Space N)).measurableEmbedding
    (g := polarIntegrand N f)).mp
      (by simpa only [polarIntegrand, Function.comp_def, Homeomorph.symm_apply_apply] using hsub)
  simpa only [angularMeasure, Space, finrank_euclideanSpace, Fintype.card_fin] using h

private theorem integral_positive_radius (n : ℕ) (g : ℝ → ℝ) :
    (∫ s : Ioi (0 : ℝ), g s ∂Measure.volumeIoiPow n) =
      ∫ s in Ioi (0 : ℝ), s ^ n * g s := by
  unfold Measure.volumeIoiPow
  change (∫ s : Ioi (0 : ℝ), g s
      ∂(volume.comap Subtype.val).withDensity
        (fun s => (Real.toNNReal (s.1 ^ n) : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul
    (measurable_subtype_coe.pow_const n).real_toNNReal]
  calc
    (∫ s : Ioi (0 : ℝ), Real.toNNReal (s.1 ^ n) • g s
        ∂volume.comap Subtype.val) =
        ∫ s : Ioi (0 : ℝ), s.1 ^ n * g s ∂volume.comap Subtype.val := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun s => by
        change Real.toNNReal (s.1 ^ n) • g s.1 = s.1 ^ n * g s.1
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg s.2.out.le n), smul_eq_mul])
    _ = _ := integral_subtype_comap measurableSet_Ioi (fun s => s ^ n * g s)

private theorem integrable_positive_radius_iff (n : ℕ) {g : ℝ → ℝ} :
    Integrable (fun s : Ioi (0 : ℝ) => g s) (Measure.volumeIoiPow n) ↔
      IntegrableOn (fun s => s ^ n * g s) (Ioi (0 : ℝ)) := by
  unfold Measure.volumeIoiPow
  rw [integrable_withDensity_iff_integrable_smul'
    (measurable_subtype_coe.pow_const n).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  apply integrable_congr
  exact Eventually.of_forall (fun s => by
    simp only [Function.comp_def, ENNReal.toReal_ofReal (pow_nonneg s.2.out.le n), smul_eq_mul])

/-- The angular average is integrable with its actual radial Jacobian. -/
theorem polar_average_integrable {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hf : Integrable f (lebesgue N)) :
    IntegrableOn (fun s => s ^ (N - 1) *
      ∫ θ : UnitSphere N, f (s • θ.1) ∂angularMeasure N) (Ioi (0 : ℝ)) := by
  apply (integrable_positive_radius_iff (N - 1)).mp
  simpa only [polarIntegrand_apply] using (polar_integrable hN hf).integral_prod_right

/-- Fubini is used only after the polar pullback is proved integrable. -/
theorem integral_eq_polar {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hf : Integrable f (lebesgue N)) :
    (∫ y, f y ∂lebesgue N) =
      ∫ s in Ioi (0 : ℝ), s ^ (N - 1) *
        ∫ θ : UnitSphere N, f (s • θ.1) ∂angularMeasure N := by
  let : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hprod := polar_integrable hN hf
  calc
    (∫ y, f y ∂lebesgue N) =
        ∫ y : ({(0 : Space N)}ᶜ : Set (Space N)), f y
          ∂(lebesgue N).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,
        restrict_compl_singleton]
    _ = ∫ z, polarIntegrand N f z
          ∂(angularMeasure N).prod (Measure.volumeIoiPow (N - 1)) := by
      have h := (lebesgue N).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (homeomorphUnitSphereProd (Space N)).measurableEmbedding (polarIntegrand N f)
      simpa only [polarIntegrand, Function.comp_def, Homeomorph.symm_apply_apply,
        angularMeasure, Space, finrank_euclideanSpace, Fintype.card_fin] using h
    _ = ∫ s : Ioi (0 : ℝ),
          (∫ θ : UnitSphere N, f (s.1 • θ.1) ∂angularMeasure N)
          ∂Measure.volumeIoiPow (N - 1) := by
      simpa only [polarIntegrand_apply] using integral_prod_symm (polarIntegrand N f) hprod
    _ = _ := integral_positive_radius (N - 1)
      (fun s => ∫ θ : UnitSphere N, f (s • θ.1) ∂angularMeasure N)

theorem norm_positive_smul_sphere {N : ℕ} (θ : UnitSphere N) {s : ℝ} (hs : 0 < s) :
    ‖s • θ.1‖ = s := by
  have hθ : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hθ, mul_one]

/-- This is an actual angular integral, not a presumed Newton shell value. -/
def kernelShell (N : ℕ) (x : Space N) (s : ℝ) : ℝ :=
  ∫ θ : UnitSphere N, rieszKernel N 2 (x - s • θ.1) ∂angularMeasure N

/-- The exact original Gamma convolution in angular polar coordinates. -/
theorem densityPotential_eq_polar {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N)) {x : Space N}
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x R → ‖rho ‖y‖‖ ≤ K) :
    densityPotential N 2 (fun y => rho ‖y‖) x =
      ∫ s in Ioi (0 : ℝ), s ^ (N - 1) * (kernelShell N x s * rho s) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hrow := TfcTf000.PotentialRegularity.densityPotential_row_integrable
    (by omega : 1 ≤ N) (by norm_num : (0 : ℝ) < 2) hNr hrho hlocal
  change (∫ y, rieszKernel N 2 (x - y) * rho ‖y‖ ∂lebesgue N) = _
  rw [integral_eq_polar (by omega : 1 ≤ N) hrow]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs0 : 0 < s := mem_Ioi.mp hs
  have hn : ∀ θ : UnitSphere N, ‖s • θ.1‖ = s :=
    fun θ => norm_positive_smul_sphere θ hs0
  congr 1
  simp only [hn, kernelShell, integral_mul_const]

/-- The original TFC potential returns to the same actual polar integral.
The radial representation is only an a.e. density representation. -/
theorem potential_eq_polar_of_ae_radial {params : Parameters} {u : Profile params.N}
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) {rho : ℝ → ℝ}
    (hrep : absPow params.p u =ᵐ[lebesgue params.N] fun y => rho ‖y‖)
    (hrho : Integrable (fun y : Space params.N => rho ‖y‖) (lebesgue params.N))
    {x : Space params.N}
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue params.N, y ∈ Metric.ball x R → ‖rho ‖y‖‖ ≤ K) :
    potential params u x =
      ∫ s in Ioi (0 : ℝ), s ^ (params.N - 1) *
        (kernelShell params.N x s * rho s) := by
  calc
    potential params u x = densityPotential params.N 2 (fun y => rho ‖y‖) x := by
      unfold potential densityPotential
      rw [ha]
      apply integral_congr_ae
      filter_upwards [hrep] with y hy
      rw [hy]
    _ = _ := densityPotential_eq_polar hN hrho hlocal

/-- Genuine surface-measure normalization, rather than naming a constant. -/
theorem angularMeasure_mass {N : ℕ} (hN : 3 ≤ N) :
    (angularMeasure N).real univ = angularFactor N := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hg : 0 < Real.Gamma ((N : ℝ) / 2) := Real.Gamma_pos_of_pos (half_pos hNr)
  have hg1 : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsqrt : Real.sqrt Real.pi ^ N = Real.pi ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    congr 1
    ring
  have hball : (lebesgue N).real (Metric.ball (0 : Space N) 1) =
      Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2 + 1) := by
    unfold Measure.real lebesgue
    rw [EuclideanSpace.volume_ball (Fin N)]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, hsqrt,
      ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg Real.pi_nonneg _) hg1.le)]
  rw [angularMeasure, Measure.toSphere_real_apply_univ]
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin]
  rw [hball]
  unfold angularFactor
  rw [Real.Gamma_add_one (half_pos hNr).ne']
  field_simp [hNr.ne', hg.ne']

theorem kernelShell_origin {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s) :
    kernelShell N 0 s = s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hn : ∀ θ : UnitSphere N, ‖s • θ.1‖ = s :=
    fun θ => norm_positive_smul_sphere θ hs
  unfold kernelShell
  simp only [rieszKernel_eq_norm_rpow hNr, zero_sub, norm_neg,
    hn]
  rw [integral_const, smul_eq_mul, angularMeasure_mass hN, rieszConstant_eq_newton hN]
  have hω := angularFactor_pos hN
  field_simp [hω.ne', (sub_pos.mpr hNr).ne']

/-- The integrable original row proves, rather than assumes, its first moment. -/
theorem firstMoment_integrable {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N))
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball (0 : Space N) R → ‖rho ‖y‖‖ ≤ K) :
    IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hm : 0 < (N : ℝ) - 2 := sub_pos.mpr hNr
  have hrow := TfcTf000.PotentialRegularity.densityPotential_row_integrable
    (by omega : 1 ≤ N) (by norm_num : (0 : ℝ) < 2) hNr hrho hlocal
  have havg := polar_average_integrable (by omega : 1 ≤ N) hrow
  have hweighted : IntegrableOn (fun s => (s * rho s) / ((N : ℝ) - 2)) (Ioi 0) := by
    apply havg.congr_fun _ measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hn : ∀ θ : UnitSphere N, ‖s • θ.1‖ = s :=
      fun θ => norm_positive_smul_sphere θ hs0
    simp only [hn, integral_mul_const]
    change s ^ (N - 1) * (kernelShell N 0 s * rho s) =
      (s * rho s) / ((N : ℝ) - 2)
    rw [kernelShell_origin hN hs0]
    have he : ((N - 1 : ℕ) : ℝ) + (2 - (N : ℝ)) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N)]
      push_cast
      ring
    have hp : s ^ (N - 1) * s ^ (2 - (N : ℝ)) = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hs0, he, Real.rpow_one]
    calc
      s ^ (N - 1) * (s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) * rho s) =
          (s ^ (N - 1) * s ^ (2 - (N : ℝ))) * (rho s / ((N : ℝ) - 2)) := by ring
      _ = s * (rho s / ((N : ℝ) - 2)) := by rw [hp]
      _ = (s * rho s) / ((N : ℝ) - 2) := by ring
  have hscaled := hweighted.const_mul ((N : ℝ) - 2)
  apply hscaled.congr
  exact Eventually.of_forall (fun s => by
    change ((N : ℝ) - 2) * ((s * rho s) / ((N : ℝ) - 2)) = s * rho s
    field_simp [hm.ne'])

/-- The G1.2 origin formula is paid from the literal N-dimensional convolution. -/
theorem densityPotential_origin {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N))
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball (0 : Space N) R → ‖rho ‖y‖‖ ≤ K) :
    densityPotential N 2 (fun y => rho ‖y‖) 0 =
      (∫ s in Ioi (0 : ℝ), s * rho s) / ((N : ℝ) - 2) := by
  rw [densityPotential_eq_polar hN hrho hlocal, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs0 : 0 < s := mem_Ioi.mp hs
  change s ^ (N - 1) * (kernelShell N 0 s * rho s) =
    (s * rho s) / ((N : ℝ) - 2)
  rw [kernelShell_origin hN hs0]
  have he : ((N - 1 : ℕ) : ℝ) + (2 - (N : ℝ)) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    ring
  have hp : s ^ (N - 1) * s ^ (2 - (N : ℝ)) = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs0, he, Real.rpow_one]
  calc
    s ^ (N - 1) * (s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) * rho s) =
        (s ^ (N - 1) * s ^ (2 - (N : ℝ))) * (rho s / ((N : ℝ) - 2)) := by ring
    _ = s * (rho s / ((N : ℝ) - 2)) := by rw [hp]
    _ = (s * rho s) / ((N : ℝ) - 2) := by ring

end TfcTf000.NewtonRepresentation
end S05

section S06
/-!
The exact rational G3 coefficients of the existing Newton proof. These signs
do not assert existence of the inverse profile or positivity of its Y function.
-/

namespace TfcTf000.NewtonScalarSigns

def kPrime (p q x : ℝ) : ℝ :=
  ((2 - p) ^ 2 / 2 + (q - p) ^ 2 / q * x) / ((2 - p) + (q - p) * x)

def crossingThreshold (N p q : ℝ) : ℝ :=
  q * (2 - p) * (N * p - N - 2) / ((q - p) * ((N + 2) * q - 2 * N * p))

theorem primitive_factor_positive {p q : ℝ} (hp : 0 < p) (hq : 2 < q) :
    0 < (q - p) / q - (2 - p) / 2 := by
  have hq0 : 0 < q := by linarith
  have hid : (q - p) / q - (2 - p) / 2 = p * (q - 2) / (2 * q) := by
    field_simp [hq0.ne']
    <;> ring
  rw [hid]
  positivity

theorem kPrime_hasDerivAt {p q x : ℝ} (hq : q ≠ 0)
    (hden : (2 - p) + (q - p) * x ≠ 0) :
    HasDerivAt (kPrime p q)
      ((2 - p) * (q - p) * ((q - p) / q - (2 - p) / 2) /
        ((2 - p) + (q - p) * x) ^ 2) x := by
  have hn := (hasDerivAt_const x ((2 - p) ^ 2 / 2)).add
    ((hasDerivAt_id x).const_mul ((q - p) ^ 2 / q))
  have hd := (hasDerivAt_const x (2 - p)).add ((hasDerivAt_id x).const_mul (q - p))
  apply (hn.div hd hden).congr_deriv
  dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
  field_simp [hq, hden]
  <;> ring

theorem kPrime_sub_tail {p q x : ℝ} (hq : q ≠ 0)
    (hden : (2 - p) + (q - p) * x ≠ 0) :
    kPrime p q x - (q - p) / q =
      (p - 2) * ((q - p) / q - (2 - p) / 2) / ((2 - p) + (q - p) * x) := by
  unfold kPrime
  field_simp [hq, hden]
  <;> ring

theorem kPrime_ge_tail_of_compact {p q x : ℝ} (hp : 2 ≤ p) (hpq : p < q)
    (hden : 0 < (2 - p) + (q - p) * x) :
    (q - p) / q ≤ kPrime p q x := by
  have hq : 2 < q := lt_of_le_of_lt hp hpq
  have hpos := primitive_factor_positive (by linarith : 0 < p) hq
  have hid := kPrime_sub_tail (by linarith : q ≠ 0) hden.ne'
  have hnon : 0 ≤ (p - 2) * ((q - p) / q - (2 - p) / 2) /
      ((2 - p) + (q - p) * x) := div_nonneg (mul_nonneg (by linarith) hpos.le) hden.le
  linarith

theorem tail_above_dimension_threshold {N p q : ℝ} (hN : 0 < N) (hq : 0 < q)
    (hadm : 2 * N * p < (N + 2) * q) :
    (N - 2) / (2 * N) < (q - p) / q := by
  apply (div_lt_div_iff₀ (by positivity : 0 < 2 * N) hq).2
  nlinarith

theorem kPrime_compact_strict_sign {N p q x : ℝ} (hN : 0 < N)
    (hp : 2 ≤ p) (hpq : p < q) (hadm : 2 * N * p < (N + 2) * q)
    (hden : 0 < (2 - p) + (q - p) * x) :
    (N - 2) / (2 * N) < kPrime p q x := by
  exact lt_of_lt_of_le (tail_above_dimension_threshold hN (by linarith) hadm)
    (kPrime_ge_tail_of_compact hp hpq hden)

theorem kPrime_at_jump {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    kPrime p q (q * (p - 2) / (2 * (q - p))) = 1 := by
  have hq : q ≠ 0 := by linarith
  have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
  have hden : (2 - p) + (q - p) * (q * (p - 2) / (2 * (q - p))) =
      (p - 2) * (q - 2) / 2 := by
    field_simp [hqp]
    <;> ring
  have hdenpos : 0 < (p - 2) * (q - 2) / 2 := by
    apply div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  unfold kPrime
  rw [hden]
  apply (div_eq_iff hdenpos.ne').2
  field_simp [hq, hqp]
  <;> ring

theorem crossingThreshold_pos {N p q : ℝ} (hN : 0 < N) (hp : p < 2)
    (hq : 0 < q) (hpq : p < q) (hlower : N + 2 < N * p)
    (hupper : 2 * N * p < (N + 2) * q) :
    0 < crossingThreshold N p q := by
  unfold crossingThreshold
  exact div_pos (mul_pos (mul_pos hq (sub_pos.mpr hp)) (by linarith))
    (mul_pos (sub_pos.mpr hpq) (by linarith))

/-- Exact single-crossing numerator, without an omitted lower-order term. -/
theorem kPrime_sub_threshold {N p q x : ℝ} (hN : N ≠ 0) (hq : q ≠ 0)
    (hden : (2 - p) + (q - p) * x ≠ 0) :
    kPrime p q x - (N - 2) / (2 * N) =
      ((q - p) * ((N + 2) * q - 2 * N * p) * x - q * (2 - p) * (N * p - N - 2)) /
        (2 * N * q * ((2 - p) + (q - p) * x)) := by
  unfold kPrime
  field_simp [hN, hq, hden]
  <;> ring

theorem kPrime_subcritical_sign_iff {N p q x : ℝ} (hN : 0 < N)
    (hp : p < 2) (hq : 0 < q) (hpq : p < q)
    (hupper : 2 * N * p < (N + 2) * q) (hx : 0 ≤ x) :
    (N - 2) / (2 * N) < kPrime p q x ↔ crossingThreshold N p q < x := by
  have hden : 0 < (2 - p) + (q - p) * x := add_pos_of_pos_of_nonneg (sub_pos.mpr hp) (mul_nonneg (sub_pos.mpr hpq).le hx)
  have hA : 0 < (q - p) * ((N + 2) * q - 2 * N * p) :=
    mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hupper)
  rw [← sub_pos, kPrime_sub_threshold hN.ne' hq.ne' hden.ne',
    div_pos_iff_of_pos_right (by positivity : 0 < 2 * N * q * ((2 - p) + (q - p) * x)),
    sub_pos]
  unfold crossingThreshold
  rw [div_lt_iff₀ hA]
  ring_nf

end TfcTf000.NewtonScalarSigns
end S06

section S07
/-!
# Actual normalized extended Riesz kernel

F044 / TF006, Caffarelli--Silvestre Sections 2--3 and Cabre--Sire 3.4.
The kernel is the literal Gamma-Riesz fundamental extension, and its
height derivative yields the literal normalized dual Poisson kernel.
These finite-height rows and pointwise boundary kernel identities do not
assert extension trace limits, unit Poisson mass, fractional inversion,
weighted finite energy or a comparison theorem.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

def extendedRieszKernel (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) : ℝ :=
  rieszConstant N alpha * (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2)

def extendedRieszHeightDerivative (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) : ℝ :=
  rieszConstant N alpha * (alpha - (N : ℝ)) * y *
    (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)

def poissonKernel (N : ℕ) (s : ℝ) (x : Space N) (y : ℝ) : ℝ :=
  poissonConstant N s * y ^ (2 * s) *
    (‖x‖ ^ 2 + y ^ 2) ^ (-((N : ℝ) + 2 * s) / 2)

def rieszExtension {N : ℕ} (alpha : ℝ) (rho : Profile N) (x : Space N) (y : ℝ) : ℝ :=
  ∫ z, extendedRieszKernel N alpha (x - z) y * rho z ∂lebesgue N

theorem extendedRieszKernel_trace {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ))
    (x : Space N) : extendedRieszKernel N alpha x 0 = rieszKernel N alpha x := by
  rw [congrFun (rieszKernel_eq_norm_rpow haN) x, extendedRieszKernel]
  simp only [zero_pow two_ne_zero, add_zero]
  congr 1
  calc
    (‖x‖ ^ 2) ^ ((alpha - (N : ℝ)) / 2) =
        (‖x‖ ^ (2 : ℝ)) ^ ((alpha - (N : ℝ)) / 2) := by rw [Real.rpow_two]
    _ = ‖x‖ ^ ((2 : ℝ) * ((alpha - (N : ℝ)) / 2)) :=
      (Real.rpow_mul (norm_nonneg x) _ _).symm
    _ = ‖x‖ ^ (alpha - (N : ℝ)) := by congr 1; ring

theorem extendedRieszKernel_pos {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    0 < extendedRieszKernel N alpha x y := by
  have hb : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  exact mul_pos (rieszConstant_pos ha haN) (Real.rpow_pos_of_pos hb _)

theorem extendedRieszKernel_uniform_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    extendedRieszKernel N alpha x y ≤
      rieszConstant N alpha * (y ^ 2) ^ ((alpha - (N : ℝ)) / 2) := by
  apply mul_le_mul_of_nonneg_left _ (rieszConstant_pos ha haN).le
  apply Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy)
    (le_add_of_nonneg_left (sq_nonneg ‖x‖))
  linarith

theorem extendedRieszKernel_continuous_row (N : ℕ) (alpha : ℝ) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    Continuous (fun z => extendedRieszKernel N alpha (x - z) y) := by
  have hb : Continuous (fun z : Space N => ‖x - z‖ ^ 2 + y ^ 2) :=
    ((continuous_const.sub continuous_id).norm.pow 2).add continuous_const
  have hp := hb.rpow_const (p := (alpha - (N : ℝ)) / 2) (fun z =>
    Or.inl (show ‖x - z‖ ^ 2 + y ^ 2 ≠ 0 by
      have : 0 < ‖x - z‖ ^ 2 + y ^ 2 := by
        nlinarith [sq_nonneg ‖x - z‖, sq_pos_of_pos hy]
      exact this.ne'))
  exact hp.const_mul (rieszConstant N alpha)

theorem rieszExtension_row_integrable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => extendedRieszKernel N alpha (x - z) y * rho z)
      (lebesgue N) := by
  let B : ℝ := rieszConstant N alpha * (y ^ 2) ^ ((alpha - (N : ℝ)) / 2)
  apply (hrho.norm.const_mul B).mono'
    ((extendedRieszKernel_continuous_row N alpha x hy).aestronglyMeasurable.mul
      hrho.aestronglyMeasurable)
  apply Eventually.of_forall
  intro z
  change ‖extendedRieszKernel N alpha (x - z) y * rho z‖ ≤ B * ‖rho z‖
  rw [norm_mul, Real.norm_eq_abs,
    abs_of_pos (extendedRieszKernel_pos ha haN (x - z) hy)]
  exact mul_le_mul_of_nonneg_right (extendedRieszKernel_uniform_bound ha haN (x - z) hy)
    (norm_nonneg _)

/-- A kernel-level boundary identity, not a conormal or trace limit theorem.
Original consumers separately supply true finite boundary rows. -/
theorem rieszExtension_at_zero {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ))
    (rho : Profile N) (x : Space N) :
    rieszExtension alpha rho x 0 =
      ∫ z, rieszKernel N alpha (x - z) * rho z ∂lebesgue N := by
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [extendedRieszKernel_trace haN]

theorem extendedRieszKernel_hasDerivAt_height (N : ℕ) (alpha : ℝ) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => extendedRieszKernel N alpha x t)
      (extendedRieszHeightDerivative N alpha x y) y := by
  have hb : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hd : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + t ^ 2) (2 * y) y := by
    have hbase := (hasDerivAt_const y (‖x‖ ^ 2)).add ((hasDerivAt_id y).pow 2)
    change HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + t ^ 2)
      (0 + (2 : ℝ) * y ^ (1 : ℕ) * 1) y at hbase
    simpa only [pow_one, mul_one, zero_add] using hbase
  have h := (hd.rpow_const (p := (alpha - (N : ℝ)) / 2) (Or.inl hb.ne')).const_mul
    (rieszConstant N alpha)
  apply h.congr_deriv
  unfold extendedRieszHeightDerivative
  ring

theorem extendedRieszKernel_deriv_height (N : ℕ) (alpha : ℝ) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    deriv (fun t => extendedRieszKernel N alpha x t) y =
      extendedRieszHeightDerivative N alpha x y :=
  (extendedRieszKernel_hasDerivAt_height N alpha x hy).deriv

theorem extendedRieszKernel_normalized_dual {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ))
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    -extensionConstant s * y ^ (1 - 2 * s) *
        extendedRieszHeightDerivative N (2 * s) x y =
      poissonKernel N (1 - s) x y := by
  have he : (2 * s - (N : ℝ)) / 2 - 1 = -((N : ℝ) + 2 * (1 - s)) / 2 := by ring
  have hpower : y ^ (1 - 2 * s) * y = y ^ (2 * (1 - s)) := by
    calc
      y ^ (1 - 2 * s) * y = y ^ (1 - 2 * s) * y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = y ^ ((1 - 2 * s) + 1) := (Real.rpow_add hy _ _).symm
      _ = y ^ (2 * (1 - s)) := by congr 1; ring
  unfold extendedRieszHeightDerivative poissonKernel
  rw [he]
  calc
    -extensionConstant s * y ^ (1 - 2 * s) *
        (rieszConstant N (2 * s) * (2 * s - (N : ℝ)) * y *
          (‖x‖ ^ 2 + y ^ 2) ^ (-((N : ℝ) + 2 * (1 - s)) / 2)) =
        (extensionConstant s * rieszConstant N (2 * s) * ((N : ℝ) - 2 * s)) *
          (y ^ (1 - 2 * s) * y) *
          (‖x‖ ^ 2 + y ^ 2) ^ (-((N : ℝ) + 2 * (1 - s)) / 2) := by ring
    _ = poissonConstant N (1 - s) * y ^ (2 * (1 - s)) *
        (‖x‖ ^ 2 + y ^ 2) ^ (-((N : ℝ) + 2 * (1 - s)) / 2) := by
      rw [riesz_extension_dual_coefficient hs hs1 hN, hpower]

end TfcTf000.P2Fractional
end S07

section S08
/-!
# The actual Gamma-normalized Poisson mass integral

F044 / TF006, Caffarelli--Silvestre Section 2.3 and Cabre--Sire 3.4.
The scalar Laplace-Gamma formula and the proved Euclidean Gaussian integral
evaluate the actual bracket integral. Joint L1 is paid before swapping its
integrals. No normalizing mass or fractional inversion is assumed.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

theorem laplaceGamma_row_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(b * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := a - 1) (b := b) (by linarith) zero_lt_one hb
  simpa only [Real.rpow_one, neg_mul] using h

theorem laplaceGamma_row_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t : ℝ in Ioi 0, t ^ (a - 1) * Real.exp (-(b * t))) =
      b ^ (-a) * Real.Gamma a := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb, one_div,
    ← Real.rpow_neg_eq_inv_rpow]

theorem bracketGamma_integrable (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : Space N => (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)))
      (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hn : (Module.finrank ℝ (Space N) : ℝ) < (N : ℝ) + 2 * s := by
    simp only [finrank_euclideanSpace_fin]
    linarith
  have he : -((N : ℝ) + 2 * s) / 2 = -((N : ℝ) / 2 + s) := by ring
  simpa only [he] using
    (integrable_rpow_neg_one_add_norm_sq (μ := lebesgue N) hn)

set_option maxHeartbeats 1000000 in
/-- Actual product L1; the norm-row integral is explicitly evaluated. -/
theorem gammaGaussian_joint_integrable (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable
      (fun p : Space N × ℝ => p.2 ^ ((N : ℝ) / 2 + s - 1) *
        Real.exp (-((1 + ‖p.1‖ ^ 2) * p.2)))
      ((lebesgue N).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have ha : 0 < (N : ℝ) / 2 + s := by positivity
  let f : Space N × ℝ → ℝ := fun p =>
    p.2 ^ ((N : ℝ) / 2 + s - 1) * Real.exp (-((1 + ‖p.1‖ ^ 2) * p.2))
  have hm : Measurable f := by dsimp [f]; fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  constructor
  · refine Eventually.of_forall fun x => ?_
    exact laplaceGamma_row_integrable (a := (N : ℝ) / 2 + s) (b := 1 + ‖x‖ ^ 2)
      ha (by positivity)
  · have hrow : ∀ x : Space N,
        (∫ t : ℝ in Ioi 0, ‖f (x, t)‖) =
          Real.Gamma ((N : ℝ) / 2 + s) *
            (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)) := by
      intro x
      calc
        _ = ∫ t : ℝ in Ioi 0, t ^ ((N : ℝ) / 2 + s - 1) *
            Real.exp (-((1 + ‖x‖ ^ 2) * t)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          dsimp [f]
          exact Real.norm_of_nonneg (mul_nonneg
            (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le)
        _ = _ := by
          rw [laplaceGamma_row_integral ha (by positivity : 0 < 1 + ‖x‖ ^ 2)]
          ring
    apply ((bracketGamma_integrable N hs).const_mul (Real.Gamma ((N : ℝ) / 2 + s))).congr
    exact Eventually.of_forall fun x => (hrow x).symm

/-- The Gamma coefficient is derived from genuine finite integrals in every dimension. -/
theorem bracketGamma_integral (N : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ x : Space N, (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)) ∂lebesgue N) =
      Real.pi ^ ((N : ℝ) / 2) * Real.Gamma s / Real.Gamma ((N : ℝ) / 2 + s) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have ha : 0 < (N : ℝ) / 2 + s := by positivity
  have hGa : Real.Gamma ((N : ℝ) / 2 + s) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  let f : Space N → ℝ → ℝ := fun x t =>
    t ^ ((N : ℝ) / 2 + s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t))
  have hf : Integrable (Function.uncurry f)
      ((lebesgue N).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    gammaGaussian_joint_integrable N hs
  have hleft : (∫ x : Space N, (∫ t : ℝ in Ioi 0, f x t) ∂lebesgue N) =
      Real.Gamma ((N : ℝ) / 2 + s) *
        (∫ x : Space N, (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)) ∂lebesgue N) := by
    calc
      _ = ∫ x : Space N, Real.Gamma ((N : ℝ) / 2 + s) *
          (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)) ∂lebesgue N := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        dsimp [f]
        rw [laplaceGamma_row_integral ha (by positivity : 0 < 1 + ‖x‖ ^ 2)]
        ring
      _ = _ := integral_const_mul _ _
  have hright : (∫ t : ℝ in Ioi 0, ∫ x : Space N, f x t ∂lebesgue N) =
      Real.pi ^ ((N : ℝ) / 2) * Real.Gamma s := by
    calc
      _ = ∫ t : ℝ in Ioi 0,
          Real.pi ^ ((N : ℝ) / 2) * (t ^ (s - 1) * Real.exp (-t)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have htpos : 0 < t := mem_Ioi.mp ht
        have hg : (∫ x : Space N, Real.exp (-t * ‖x‖ ^ 2) ∂lebesgue N) =
            (Real.pi / t) ^ ((N : ℝ) / 2) := by
          change (∫ x : Space N, Real.exp (-t * ‖x‖ ^ 2)) = _
          simpa only [finrank_euclideanSpace_fin] using
            (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space N) htpos)
        calc
          _ = (t ^ ((N : ℝ) / 2 + s - 1) * Real.exp (-t)) *
              (∫ x : Space N, Real.exp (-t * ‖x‖ ^ 2) ∂lebesgue N) := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            apply Eventually.of_forall
            intro x
            dsimp [f]
            rw [show -((1 + ‖x‖ ^ 2) * t) = -t + (-t * ‖x‖ ^ 2) by ring,
              Real.exp_add]
            ring
          _ = _ := by
            rw [hg, Real.div_rpow Real.pi_pos.le htpos.le,
              div_eq_mul_inv (Real.pi ^ ((N : ℝ) / 2)) (t ^ ((N : ℝ) / 2)),
              ← Real.rpow_neg htpos.le]
            have hp : t ^ ((N : ℝ) / 2 + s - 1) * t ^ (-((N : ℝ) / 2)) =
                t ^ (s - 1) := by
              rw [← Real.rpow_add htpos]
              congr 1
              ring
            calc
              _ = Real.pi ^ ((N : ℝ) / 2) *
                  (t ^ ((N : ℝ) / 2 + s - 1) * t ^ (-((N : ℝ) / 2))) *
                  Real.exp (-t) := by ring
              _ = _ := by rw [hp]; ring
      _ = _ := by
        rw [integral_const_mul, Real.Gamma_eq_integral hs]
        congr 1
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        ring
  have heq := hleft.symm.trans ((integral_integral_swap hf).trans hright)
  apply (eq_div_iff hGa).2
  simpa only [mul_comm] using heq

end TfcTf000.P2Fractional
end S08
