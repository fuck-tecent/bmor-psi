import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic
import Conjectures.Tfc.Tf000.ReflectionCenter
import Conjectures.Tfc.Tf008.Pack36
import Conjectures.Tfc.Tf008.Pack39

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual density limits from the original intermediate-power subsequence

F043 / TF008, original all-ground-state-compactness Section 4. Literal Lp
norm continuity pays the true varying power moments. The source's min
argument gives finite variable-moment strong convergence for r>=1; the
fixed unit-moment result is not applied to nonunit original grounds.
The same extracted subsequence works for every 1<=r with 2<p*r<q.
No endpoint equality, nonzero/ground limit or weighted capture is assumed.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.NearNewtonDensityConvergence

open TfcTf000.RadialBoundary TfcTf000.NearNewtonParameters TfcTf000.NearNewtonGroundMoments

private theorem nonnegative_power_error_le {r a b : ℝ}
    (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a-b| ^ r ≤ |a ^ r - b ^ r| := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  by_cases hab : b ≤ a
  · have hpow : b ^ r ≤ a ^ r := Real.rpow_le_rpow hb hab hr0
    rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hpow)]
    have hsum := Real.add_rpow_le_rpow_add (sub_nonneg.mpr hab) hb hr
    simp only [sub_add_cancel] at hsum
    linarith
  · have hba : a ≤ b := le_of_not_ge hab
    have hpow : a ^ r ≤ b ^ r := Real.rpow_le_rpow ha hba hr0
    rw [abs_sub_comm a b, abs_sub_comm (a ^ r) (b ^ r),
      abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (sub_nonneg.mpr hpow)]
    have hsum := Real.add_rpow_le_rpow_add (sub_nonneg.mpr hba) ha hr
    simp only [sub_add_cancel] at hsum
    linarith

private theorem localPower_eq_norm_toLp_rpow {N : ℕ} {r : ℝ} {f : Profile N}
    (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) (lebesgue N)) :
    localLq r f = ‖hf.toLp f‖ ^ r := by
  have hi := hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs] at hi
  change eLpNorm f (ENNReal.ofReal r) (lebesgue N) =
    ENNReal.ofReal ((localLq r f) ^ r⁻¹) at hi
  rw [Lp.norm_toLp f hf, hi,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (localLq_nonneg r f) _)]
  exact (Real.rpow_inv_rpow (localLq_nonneg r f) hr.ne').symm

private theorem density_memLp_of_power {N : ℕ} {p r : ℝ} {f : Profile N}
    (hp : 0 < p) (hr : 0 < r)
    (hf : MemLp f (ENNReal.ofReal (p*r)) (lebesgue N)) :
    MemLp (absPow p f) (ENNReal.ofReal r) (lebesgue N) := by
  have hmeas : AEStronglyMeasurable (absPow p f) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |f x| ^ p) (lebesgue N)
    simpa only [Real.norm_eq_abs] using
      (hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top).mp
  apply (CriticalProfile.finite_power_integrable (mul_pos hp hr) hf).congr
  filter_upwards with x
  simp only [absPow, ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (f x))]

/-- Literal density moments, with the original absolute-value convention. -/
theorem density_moment_eq {N : ℕ} (p r : ℝ) (f : Profile N) :
    localLq r (absPow p f) = localLq (p*r) f := by
  apply integral_congr_ae
  filter_upwards with x
  simp only [absPow, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (f x))]

/-- Actual Lp norm continuity pays the power moment, rather than assuming it. -/
theorem power_moment_tendsto_of_eLpNorm {N : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {f : ℕ → Profile N} {v : Profile N}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal r) (lebesgue N))
    (hv : MemLp v (ENNReal.ofReal r) (lebesgue N))
    (herror : Tendsto (fun n => eLpNorm (f n-v) (ENNReal.ofReal r) (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞))) :
    Tendsto (fun n => localLq r (f n)) atTop (𝓝 (localLq r v)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  letI : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal r) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr⟩
  let F : ℕ → Lp ℝ (ENNReal.ofReal r) (lebesgue N) := fun n => (hf n).toLp (f n)
  let V : Lp ℝ (ENNReal.ofReal r) (lebesgue N) := hv.toLp v
  have hdist : Tendsto (fun n => dist (F n) V) atTop (𝓝 (0 : ℝ)) := by
    have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp herror
    simpa only [F, V, Lp.dist_edist, Lp.edist_toLp_toLp,
      ENNReal.toReal_zero, Function.comp_def] using hreal
  have hLp : Tendsto F atTop (𝓝 V) := tendsto_iff_dist_tendsto_zero.mpr hdist
  have hnorm := hLp.norm.rpow_const (Or.inr hr0.le)
  simpa only [F, V, ← localPower_eq_norm_toLp_rpow hr0] using hnorm

/-- The original min/Scheffe passage retains converging finite moments,
including nonunit and varying input moments, at every r>=1. -/
theorem variable_power_error_tendsto {N : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {f : ℕ → Profile N} {v : Profile N}
    (hfn : ∀ n, NonnegativeAE (f n)) (hvn : NonnegativeAE v)
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal r) (lebesgue N))
    (hv : MemLp v (ENNReal.ofReal r) (lebesgue N))
    (hmoment : Tendsto (fun n => localLq r (f n)) atTop (𝓝 (localLq r v)))
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => f n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => localLq r (f n-v)) atTop (𝓝 (0 : ℝ)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hFi (n : ℕ) : Integrable (absPow r (f n)) (lebesgue N) :=
    CriticalProfile.finite_power_integrable hr0 (hf n)
  have hVi : Integrable (absPow r v) (lebesgue N) :=
    CriticalProfile.finite_power_integrable hr0 hv
  let G : ℕ → Profile N := fun n x => min (absPow r (f n) x) (absPow r v x)
  let H : ℕ → Profile N := fun n x => |absPow r (f n) x - absPow r v x|
  have hGmeas (n : ℕ) : AEStronglyMeasurable (G n) (lebesgue N) :=
    ((hFi n).aemeasurable.min hVi.aemeasurable).aestronglyMeasurable
  have hGbound (n : ℕ) : ∀ᵐ x ∂lebesgue N, ‖G n x‖ ≤ absPow r v x := by
    filter_upwards with x
    have hnn : 0 ≤ G n x := le_min
      (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact min_le_right _ _
  have hGi (n : ℕ) : Integrable (G n) (lebesgue N) := hVi.mono' (hGmeas n) (hGbound n)
  have hGpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => G n x) atTop (𝓝 (absPow r v x)) := by
    filter_upwards [hpoint] with x hx
    have hpx : Tendsto (fun n => absPow r (f n) x) atTop (𝓝 (absPow r v x)) :=
      hx.abs.rpow_const (Or.inr hr0.le)
    simpa only [G, min_self] using hpx.min
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => absPow r v x) atTop (𝓝 (absPow r v x)))
  have hGlim := tendsto_integral_of_dominated_convergence (absPow r v)
    hGmeas hVi hGbound hGpoint
  change Tendsto (fun n => ∫ x, G n x ∂lebesgue N) atTop (𝓝 (localLq r v)) at hGlim
  have hHi (n : ℕ) : Integrable (H n) (lebesgue N) := by
    exact ((hFi n).sub hVi).norm.congr (Eventually.of_forall fun x => by
      simp only [H, Pi.sub_apply, Real.norm_eq_abs])
  have hmin (a b : ℝ) : |a-b| = a+b-2*min a b := by
    by_cases hab : a ≤ b
    · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    · have hba : b ≤ a := le_of_not_ge hab
      rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
      ring
  have hHint (n : ℕ) : (∫ x, H n x ∂lebesgue N) =
      localLq r (f n) + localLq r v - 2*(∫ x, G n x ∂lebesgue N) := by
    have hsum : Integrable (fun x => absPow r (f n) x + absPow r v x) (lebesgue N) :=
      ((hFi n).add hVi).congr (Eventually.of_forall fun x => rfl)
    calc
      _ = ∫ x, (absPow r (f n) x + absPow r v x) - 2 * G n x ∂lebesgue N := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => hmin _ _
      _ = _ := by
        rw [integral_sub hsum ((hGi n).const_mul 2),
          integral_add (hFi n) hVi, integral_const_mul]
        rfl
  have hHlim : Tendsto (fun n => ∫ x, H n x ∂lebesgue N) atTop (𝓝 (0 : ℝ)) := by
    have ht : Tendsto (fun n => localLq r (f n) + localLq r v -
        2 * (∫ x, G n x ∂lebesgue N)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [two_mul, sub_self] using
        (hmoment.add_const (localLq r v)).sub (hGlim.const_mul 2)
    exact ht.congr (fun n => (hHint n).symm)
  have hupper (n : ℕ) : localLq r (f n-v) ≤ ∫ x, H n x ∂lebesgue N := by
    apply integral_mono_ae (CriticalProfile.finite_power_integrable hr0 ((hf n).sub hv)) (hHi n)
    filter_upwards [hfn n, hvn] with x hfx hvx
    simpa only [absPow, Pi.sub_apply, H, abs_of_nonneg hfx, abs_of_nonneg hvx] using
      nonnegative_power_error_le hr hfx hvx
  exact squeeze_zero (fun n => localLq_nonneg r (f n-v)) hupper hHlim

/-- Intermediate raw strong convergence pays both actual density norm limits.
This supporting statement introduces no positivity assumption on raw profiles. -/
theorem density_power_error_tendsto {N : ℕ} {p r : ℝ}
    (hp : 0 < p) (hr : 1 ≤ r) (hpr : 1 ≤ p*r)
    {f : ℕ → Profile N} {v : Profile N}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal (p*r)) (lebesgue N))
    (hv : MemLp v (ENNReal.ofReal (p*r)) (lebesgue N))
    (herror : Tendsto (fun n => eLpNorm (f n-v) (ENNReal.ofReal (p*r)) (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞)))
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => f n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => localLq r (absPow p (f n)-absPow p v)) atTop (𝓝 (0 : ℝ)) ∧
    Tendsto (fun n => eLpNorm (absPow p (f n)-absPow p v)
      (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hfd (n : ℕ) := density_memLp_of_power hp hr0 (hf n)
  have hvd := density_memLp_of_power hp hr0 hv
  have hm : Tendsto (fun n => localLq r (absPow p (f n))) atTop
      (𝓝 (localLq r (absPow p v))) := by
    simpa only [density_moment_eq] using power_moment_tendsto_of_eLpNorm hpr hf hv herror
  have hpd : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => absPow p (f n) x) atTop (𝓝 (absPow p v x)) := by
    filter_upwards [hpoint] with x hx
    exact hx.abs.rpow_const (Or.inr hp.le)
  have hlim := variable_power_error_tendsto hr
    (fun n => Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)
    (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _) hfd hvd hm hpd
  exact ⟨hlim, CriticalProfile.eLpNorm_tendsto_zero_of_power_error hr0
    (Eventually.of_forall fun n => (hfd n).sub hvd) hlim⟩

/-- EVERY original-ground sequence has one actual density subsequence at
all strict intermediate power exponents, before any endpoint recovery. -/
theorem original_ground_density_subsequence {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        MemLp v 2 (lebesgue N) ∧ massL2 v ≤ commonMass N p q 2 ∧
        MemLp v (ENNReal.ofReal q) (lebesgue N) ∧ localLq q v ≤ commonLocal N p q 2 ∧
        ∀ r : ℝ, 1 ≤ r → 2 < p*r → p*r < q →
          MemLp (absPow p v) (ENNReal.ofReal r) (lebesgue N) ∧
          Tendsto (fun n => localLq r (absPow p (u (sigma n))-absPow p v))
            atTop (𝓝 (0 : ℝ)) ∧
          Tendsto (fun n => eLpNorm (absPow p (u (sigma n))-absPow p v)
            (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) := by
  obtain ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hv2, hvA, hvq, hvB, hmiddle⟩ :=
    NearNewtonIntermediate.original_ground_intermediate_subsequence
      hN hpLower hpUpper hq halpha hu w
  have hp2 := newton_admissible hN hpLower hq
  have hu2 (n : ℕ) : MemLp (u n) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    have hraw : MemLp (u n) 2 (lebesgue N) := (hu n).isPohozaevCompetitor.1.1
    simpa only [ENNReal.ofReal_ofNat] using hraw
  have huq (n : ℕ) : MemLp (u n) (ENNReal.ofReal q) (lebesgue N) :=
    (hu n).isPohozaevCompetitor.1.2
  refine ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hv2, hvA, hvq, hvB, ?_⟩
  intro r hr hpr2 hprq
  obtain ⟨hvpr, hIpr, hEpr⟩ := hmiddle (p*r) hpr2 hprq
  have hupr (n : ℕ) : MemLp (u (sigma n)) (ENNReal.ofReal (p*r)) (lebesgue N) :=
    CriticalProfile.memLp_between_finite_powers (by norm_num : (0 : ℝ) < 2)
      hpr2.le hprq.le (hu2 (sigma n)) (huq (sigma n))
  have hlim := density_power_error_tendsto hp2.p_pos hr (by linarith : 1 ≤ p*r)
    hupr hvpr hEpr hpoint
  exact ⟨density_memLp_of_power hp2.p_pos (zero_lt_one.trans_le hr) hvpr, hlim.1, hlim.2⟩

end TfcTf000.NearNewtonDensityConvergence
end S01

section S02
/-!
# Literal original weaker radial Newton integral-kernel exclusion

F041 / TF007 final corollary. The input is continuous and has only its stated
zeroth-order weight and actual Gamma integral equation. Center C2, the Jacobi
equation and all three original derivative weights are derived by the
preceding consumers. The final theorem constructs a unit axis from N>=3.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelIntegral

open TfcTf000.NewtonRepresentation TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonKernelSpaces
open TfcTf000.NewtonKernelDensity TfcTf000.NewtonKernelIntegralRegularity
open TfcTf000.NewtonKernelIntegralWeights TfcTf000.NewtonKernelDifferential
open TfcTf000.SmallSetInteraction TfcTf000.ReflectionCenter

/-- Original weaker kernel corollary on a genuine unit ray. The strict
source interval 0<sigma<N-2 and its actual gamma>N condition are retained. -/
theorem ground_integral_kernel_trivial_on_ray {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hsigma : 0 < sigma) (_hsigma_m : sigma < (params.N : ℝ) - 2)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hZ : WeightedContinuousVariation sigma Z)
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x) :
    ∀ r ≥ 0, Z r = 0 := by
  have hz := ground_integral_variation_toWeightedC2 hu hN ha w hp2 theta hZ hsigma.le hgamma hIntegral
  have hODE := ground_integral_variation_jacobiEquation hu hN ha w hp2 theta hZ hsigma.le hgamma hIntegral
  have hzero := ground_weighted_jacobi_kernel_trivial hu hN ha w hp2 theta hz hODE
  intro r hr
  simpa only [evenProfile_of_nonneg Z hr] using hzero r hr

/-- Literal original weak radial Gamma integral-kernel exclusion, without an
auxiliary unit-sphere witness or any derivative hypothesis in its interface. -/
theorem ground_integral_kernel_trivial {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    {sigma : ℝ} {Z : ℝ → ℝ} (hsigma : 0 < sigma)
    (hsigma_m : sigma < (params.N : ℝ) - 2)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hZ : WeightedContinuousVariation sigma Z)
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x) :
    ∀ r ≥ 0, Z r = 0 := by
  let i : Fin params.N := ⟨0, by omega⟩
  let theta : UnitSphere params.N := ⟨axis i, by
    simpa only [Metric.mem_sphere, dist_zero_right] using axis_norm i⟩
  exact ground_integral_kernel_trivial_on_ray hu hN ha w hp2 theta hsigma hsigma_m hgamma hZ hIntegral

/-- Equality of the actual original continuous radial functions on the
unchanged Euclidean space follows from the same weak integral hypotheses. -/
theorem ground_integral_kernel_eq_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    {sigma : ℝ} {Z : ℝ → ℝ} (hsigma : 0 < sigma)
    (hsigma_m : sigma < (params.N : ℝ) - 2)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hZ : WeightedContinuousVariation sigma Z)
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x) :
    (fun x : Space params.N => Z ‖x‖) = (fun _ => 0) := by
  funext x
  exact ground_integral_kernel_trivial hu hN ha w hp2 hsigma hsigma_m hgamma hZ hIntegral ‖x‖ (norm_nonneg x)

end TfcTf000.NewtonKernelIntegral
end S02
