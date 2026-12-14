import Conjectures.Tfc.Tf000.ReflectionCenter
import Conjectures.Tfc.Tf009.NearNewtonSpace
import Conjectures.Tfc.Tf009.NewtonKernelObstruction
import Conjectures.Tfc.Tf009.NewtonKernelSpaces
import Conjectures.Tfc.Tf009.P2NearNewtonNonlinearMap
import Conjectures.Tfc.Tf009.P2NearNewtonScaling
import Mathlib
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual physical Jacobi Cauchy uniqueness away from the origin

F041 / D1 and D5. This is a time-dependent linear IVP for the literal
physical Jacobi equation. Coefficient bounds are derived on compact
positive-radius intervals. It is not boundary-value uniqueness, a shooting
family, or an assumed kernel exclusion.
-/

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace TfcTf000.NewtonKernelIVP

open TfcTf000.NewtonKernelSpaces

def jacobiState (z : ℝ → ℝ) (r : ℝ) : ℝ × ℝ := (z r, deriv z r)

def jacobiField (n : ℝ) (a : ℝ → ℝ) (r : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.2, -(n - 1) / r * y.2 - a r * y.1)

/-- State Lipschitz regularity is uniform on the actual compact positive
radius interval and requires no derivative of the time coefficient. -/
theorem jacobiField_lipschitzWith_on_interval {n eps U : ℝ} {a : ℝ → ℝ}
    (hn : 1 ≤ n) (heps : 0 < eps) (ha : ContinuousOn a (Icc eps U)) :
    ∃ K : ℝ≥0, ∀ r ∈ Icc eps U, LipschitzWith K (jacobiField n a r) := by
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  let C : ℝ := |C0| + 1
  let B : ℝ := (n - 1) / eps
  have hC : 0 ≤ C := by dsimp only [C]; linarith [abs_nonneg C0]
  have hB : 0 ≤ B := div_nonneg (sub_nonneg.mpr hn) heps.le
  let K : ℝ≥0 := ⟨1 + B + C, by linarith⟩
  refine ⟨K, ?_⟩
  intro r hr
  have hr0 : 0 < r := heps.trans_le hr.1
  have hcoef : ‖a r‖ ≤ C := (hC0 r hr).trans (by dsimp only [C]; linarith [le_abs_self C0])
  have hquot : (n - 1) / r ≤ B :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hn) heps hr.1
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hfst : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
  have hsnd : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
  have hqnorm : ‖-(n - 1) / r‖ = (n - 1) / r := by
    rw [norm_div, norm_neg, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hn),
      Real.norm_eq_abs, abs_of_pos hr0]
  have hsecond : ‖-(n - 1) / r * x.2 - a r * x.1 -
      (-(n - 1) / r * y.2 - a r * y.1)‖ ≤ (B + C) * ‖x - y‖ := by
    calc
      _ = ‖(-(n - 1) / r) * (x.2 - y.2) + (-a r) * (x.1 - y.1)‖ := by congr 1; ring
      _ ≤ ‖(-(n - 1) / r) * (x.2 - y.2)‖ + ‖(-a r) * (x.1 - y.1)‖ := norm_add_le _ _
      _ = ((n - 1) / r) * ‖x.2 - y.2‖ + ‖a r‖ * ‖x.1 - y.1‖ := by
        rw [norm_mul, norm_mul, hqnorm, norm_neg]
      _ ≤ B * ‖x - y‖ + C * ‖x - y‖ := add_le_add
        (mul_le_mul hquot hsnd (norm_nonneg _) hB)
        (mul_le_mul hcoef hfst (norm_nonneg _) hC)
      _ = _ := by ring
  change max ‖x.2 - y.2‖ ‖-(n - 1) / r * x.2 - a r * x.1 -
    (-(n - 1) / r * y.2 - a r * y.1)‖ ≤ (K : ℝ) * ‖x - y‖
  apply max_le
  · change ‖x.2 - y.2‖ ≤ (1 + B + C) * ‖x - y‖
    nlinarith [norm_nonneg (x - y)]
  · apply hsecond.trans
    change (B + C) * ‖x - y‖ ≤ (1 + B + C) * ‖x - y‖
    nlinarith [norm_nonneg (x - y)]

/-- The state derivative is obtained from the actual second-order equation. -/
theorem jacobiState_hasDerivAt {n : ℝ} {a z : ℝ → ℝ}
    (hz : ContDiff ℝ 2 z) (hODE : JacobiEquation n a z)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (jacobiState z) (jacobiField n a r (jacobiState z r)) r := by
  have he : deriv (deriv z) r = -(n - 1) / r * deriv z r - a r * z r := by
    have h := hODE r hr
    linear_combination h
  apply (((hz.differentiable (by norm_num) r).hasDerivAt).prodMk
    (hz.differentiable_deriv_two r).hasDerivAt).congr_deriv
  ext <;> simp only [jacobiState, jacobiField, he]

/-- A zero value and derivative at one positive radius force zero at every
positive radius. The original equation is the only ODE premise. -/
theorem jacobi_eq_zero_of_cauchy_zero {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (ha : Continuous a) (hz : ContDiff ℝ 2 z)
    (hODE : JacobiEquation (N : ℝ) a z)
    {r0 : ℝ} (hr0 : 0 < r0) (hz0 : z r0 = 0) (hd0 : deriv z r0 = 0) :
    ∀ r ≥ 0, z r = 0 := by
  have hpos : ∀ r > 0, z r = 0 := by
    intro r hr
    let eps : ℝ := min r r0 / 2
    let U : ℝ := max r r0 + 1
    have hmin : 0 < min r r0 := lt_min hr hr0
    have heps : 0 < eps := half_pos hmin
    have hrmem : r ∈ Icc eps U := by
      dsimp only [eps, U]
      constructor <;> linarith [min_le_left r r0, le_max_left r r0]
    have hr0mem : r0 ∈ Ioo eps U := by
      dsimp only [eps, U]
      constructor <;> linarith [min_le_right r r0, le_max_right r r0]
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    obtain ⟨K, hK⟩ := jacobiField_lipschitzWith_on_interval hn heps ha.continuousOn
    have hd : ∀ t ∈ Ioo eps U,
        HasDerivAt (jacobiState z) (jacobiField (N : ℝ) a t (jacobiState z t)) t :=
      fun t ht => jacobiState_hasDerivAt hz hODE (heps.trans ht.1)
    have heq : EqOn (jacobiState z) (fun _ => (0 : ℝ × ℝ)) (Icc eps U) := by
      apply ODE_solution_unique_of_mem_Icc (s := fun _ => (univ : Set (ℝ × ℝ)))
        (fun t ht => (hK t ⟨ht.1.le, ht.2.le⟩).lipschitzOnWith) hr0mem
        (hz.continuous.prodMk (hz.continuous_deriv (by norm_num))).continuousOn hd
        (fun _ _ => mem_univ _) continuousOn_const _ (fun _ _ => mem_univ _) _
      · intro t ht
        simpa only [jacobiField, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero,
          Prod.mk_zero_zero] using
          (hasDerivAt_const t (0 : ℝ × ℝ))
      · simp only [jacobiState, hz0, hd0, Prod.mk_zero_zero]
    exact congrArg Prod.fst (heq hrmem)
  have hcenter : z 0 = 0 := by
    have hlim : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hpos r hr).symm
    exact tendsto_nhds_unique (hz.continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) hlim
  intro r hr
  rcases eq_or_lt_of_le hr with (hr | hr)
  · simpa only [← hr] using hcenter
  · exact hpos r hr

/-- Every interior zero of a nonzero regular Jacobi variation is transverse. -/
theorem jacobi_deriv_ne_zero_at_zero {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (ha : Continuous a) (hz : ContDiff ℝ 2 z)
    (hODE : JacobiEquation (N : ℝ) a z)
    (hnonzero : ∃ s ≥ 0, z s ≠ 0) {r : ℝ} (hr : 0 < r) (hzr : z r = 0) :
    deriv z r ≠ 0 := by
  intro hd
  obtain ⟨s, hs, hzs⟩ := hnonzero
  exact hzs (jacobi_eq_zero_of_cauchy_zero hN ha hz hODE hr hzr hd s hs)

end TfcTf000.NewtonKernelIVP
end
end


section

/-!
# Actual compact p2 Newton radial kernel exclusion

F046 / TF009, kernel-map Section2. The paid generic Wronskian identity
transports its genuine center value0 to the actual support boundary. The
literal nonzero scaling residual and actual exterior Robin condition pay
zero Cauchy data; generic linear IVP uniqueness then excludes the kernel.
The continuous weighted integral class gains its regularity from the actual
compact signed source, without H1, derivative weights or a supplied cap.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2NearNewtonKernel

open TfcTf000.P2NearNewtonScalar TfcTf000.P2NearNewtonJacobiRepresentation TfcTf000.P2NearNewtonScaling
open TfcTf000.P2Fractional TfcTf000.RadialBoundary TfcTf000.NewtonRepresentation TfcTf000.NewtonKernelSpaces
open TfcTf000.NearNewtonSpace TfcTf000.SmallSetInteraction TfcTf000.NewtonKernelObstruction

/-- The center factor and true continuity pay zero Wronskian. This generic
consumer has only literal ODE derivatives, not a ground/kernel premise. -/
private theorem wronskian_zero_at_radius {N : ℕ} (hN : 3 ≤ N)
    {S D a z : ℝ → ℝ} (hS : Continuous S) (hD : Continuous D)
    (hz : ContDiff ℝ 2 z)
    (hODE : JacobiEquation (N : ℝ) a z)
    (hSd : ∀ r > 0, HasDerivAt S (D r) r)
    (hDd : ∀ r > 0, HasDerivAt D (-((N : ℝ)-1)/r*D r-a r*S r) r)
    {R : ℝ} (hR : 0 < R) : jacobiWronskian (N : ℝ) S D z (deriv z) R = 0 := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hn : 0 < (N : ℝ)-1 := by linarith
  let W : ℝ → ℝ := jacobiWronskian (N : ℝ) S D z (deriv z)
  have hWc : Continuous W := by
    exact (Real.continuous_rpow_const hn.le).mul
      ((hD.mul hz.continuous).sub (hS.mul (hz.continuous_deriv (by norm_num))))
  have hW0 : W 0 = 0 := by
    simp only [W, jacobiWronskian, Real.zero_rpow hn.ne', zero_mul]
  have hd : ∀ r > 0, HasDerivAt W 0 r := by
    intro r hr
    have he : HasDerivAt (deriv z)
        (-((N : ℝ)-1)/r*deriv z r-a r*z r) r := by
      apply (hz.differentiable_deriv_two r).hasDerivAt.congr_deriv
      linear_combination hODE r hr
    have hw := jacobiWronskian_hasDerivAt (f := a r*S r) (a := a r)
      hr (hSd r hr) (hDd r hr) (hz.differentiable (by norm_num) r).hasDerivAt he
    apply hw.congr_deriv
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := W)
    (f' := fun _ => (0 : ℝ)) hR.le hWc.continuousOn
      (fun r hr => hd r hr.1) (intervalIntegrable_const)
  simpa only [intervalIntegral.integral_zero, hW0, sub_zero] using hFTC.symm

/-- Original C2 and actual decay suffice. The boundary kernel is excluded,
not assumed or replaced by Cauchy uniqueness alone. -/
theorem ground_jacobi_eq_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (theta : UnitSphere params.N)
    {z : ℝ → ℝ} (hz : ContDiff ℝ 2 z)
    (hODE : JacobiEquation (params.N : ℝ) (radialCoefficient params u theta) z)
    (hzero : Tendsto z atTop (𝓝 0)) : ∀ r ≥ 0, z r = 0 := by
  let V : ℝ → ℝ := fun r => potential params u (r • theta.1)
  let S : ℝ → ℝ := scalingJacobi params.q V
  let D : ℝ → ℝ := scalingSlope params.q V
  have hV : ContDiff ℝ 2 V := ground_potential_contDiff_two w hu hN ha hp2 hqUpper theta
  have hVd : Continuous (deriv V) := hV.continuous_deriv (by norm_num)
  have hVd1 : ContDiff ℝ 1 (deriv V) := hV.deriv'
  have hVdd : Continuous (deriv (deriv V)) := hVd1.continuous_deriv_one
  have hS : Continuous S := by
    exact (continuous_const.mul (hV.continuous.sub continuous_const)).add
      (continuous_id.mul hVd)
  have hD : Continuous D := by
    exact (continuous_const.mul hVd).add (continuous_id.mul hVdd)
  have hR := (TfcTf000.OriginalPositiveInverse.ground_support_p_eq_two w hu hp2).1
  have hW := wronskian_zero_at_radius hN hS hD hz hODE
    (fun r _ => scalingJacobi_hasDerivAt hV r)
    (fun r hr => ground_scalingSlope_hasDerivAt w hu hN ha hp2 hqUpper theta hr) hR
  have hinner : D w.supportRadius*z w.supportRadius-
      S w.supportRadius*deriv z w.supportRadius = 0 := by
    exact (mul_eq_zero.mp hW).resolve_left (Real.rpow_pos_of_pos hR _).ne'
  have hb := ground_jacobi_robin w hu hN ha hp2 hqUpper theta hz hODE hzero
  have hp : (D w.supportRadius+((params.N : ℝ)-2)/w.supportRadius*S w.supportRadius)*
      z w.supportRadius = 0 := by
    calc
      _ = D w.supportRadius*z w.supportRadius-S w.supportRadius*deriv z w.supportRadius +
          S w.supportRadius*(deriv z w.supportRadius+
            ((params.N : ℝ)-2)/w.supportRadius*z w.supportRadius) := by ring
      _ = 0 := by rw [hinner, hb, mul_zero, add_zero]
  have hk : 1 < plasmaExponent params.q := by
    unfold plasmaExponent
    apply (lt_div_iff₀ (sub_pos.mpr hu.isAdmissible.q_gt_two)).2
    linarith
  have hNr : (3 : ℝ) ≤ (params.N : ℝ) := by exact_mod_cast hN
  have hm : (params.N : ℝ)-2 ≠ 0 := by linarith
  have hres : D w.supportRadius+((params.N : ℝ)-2)/w.supportRadius*S w.supportRadius ≠ 0 := by
    change scalingSlope params.q V w.supportRadius+
      ((params.N : ℝ)-2)/w.supportRadius*scalingJacobi params.q V w.supportRadius ≠ 0
    rw [ground_scaling_robin_residual w hu hN ha hp2 hqUpper theta]
    exact div_ne_zero (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hm)
      (mul_ne_zero (sub_pos.mpr hk).ne' hR.ne')
  have hzR : z w.supportRadius = 0 := (mul_eq_zero.mp hp).resolve_left hres
  have hdR : deriv z w.supportRadius = 0 := by
    simpa only [hzR, mul_zero, add_zero] using hb
  exact TfcTf000.NewtonKernelIVP.jacobi_eq_zero_of_cauchy_zero hN
    (radialCoefficient_continuous hu hqUpper theta) hz hODE hR hzR hdR

/-- Literal original regular radial C2/center-slope/decay class. No derivative
weight, H1, tail coefficient or Robin hypothesis is added. -/
theorem ground_radial_kernel_eq_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (theta : UnitSphere params.N) {Z : ℝ → ℝ}
    (hZ : ContDiff ℝ 2 (fun x : Space params.N => Z ‖x‖))
    (hOrigin : deriv (evenProfile Z) 0 = 0)
    (hODE : JacobiEquation (params.N : ℝ) (radialCoefficient params u theta) (evenProfile Z))
    (hzero : Tendsto Z atTop (𝓝 0)) : ∀ r ≥ 0, Z r = 0 := by
  have heven : Tendsto (evenProfile Z) atTop (𝓝 0) := by
    apply hzero.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (evenProfile_of_nonneg Z hr).symm
  have heq := ground_jacobi_eq_zero w hu hN ha hp2 hqUpper theta
    (evenProfile_contDiff hZ theta) hODE heven
  intro r hr
  simpa only [evenProfile_of_nonneg Z hr] using heq r hr

/-- The literal continuous integral-space class obtains C2 and Robin from
its signed compact threshold density, and is therefore zero. -/
theorem ground_integral_kernel_eq_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (theta : UnitSphere params.N)
    {sigma : ℝ} {Z : ℝ → ℝ} (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 < sigma)
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ = densityPotential params.N 2
      (signedDensity params.q (potential params u) (fun y => Z ‖y‖)) x) :
    ∀ r ≥ 0, Z r = 0 := by
  have hreg := ground_integral_jacobi_regular w hu hN ha hp2 hqUpper theta hZ hsigma hIntegral
  have hz : Tendsto (evenProfile Z) atTop (𝓝 0) := by
    apply (weighted_bound_tendsto_zero hsigma hZ.bounded).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (evenProfile_of_nonneg Z hr).symm
  have heq := ground_jacobi_eq_zero w hu hN ha hp2 hqUpper theta hreg.1 hreg.2.2.1 hz
  intro r hr
  simpa only [evenProfile_of_nonneg Z hr] using heq r hr

/-- Exact kernel exclusion on the inherited real weighted Banach space.
The unit ray and the weak integral hypotheses are constructed, not supplied. -/
theorem ground_weighted_kernel_eq_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) {sigma : ℝ} (hsigma : 0 < sigma)
    (W : WeightedRadial params.N sigma)
    (hIntegral : ∀ x : Space params.N, physical sigma W x = densityPotential params.N 2
      (signedDensity params.q (potential params u) (physical sigma W)) x) : W = 0 := by
  let i : Fin params.N := ⟨0, by omega⟩
  let theta : UnitSphere params.N := ⟨TfcTf000.ReflectionCenter.axis i, by
    simpa only [Metric.mem_sphere, dist_zero_right] using TfcTf000.ReflectionCenter.axis_norm i⟩
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  let Z : ℝ → ℝ := fun r => physical sigma W (r • theta.1)
  have hZc : Continuous Z := (physical_continuous sigma W).comp (by fun_prop)
  have hZ : WeightedContinuousVariation sigma Z := by
    refine ⟨hZc.continuousOn, ‖W‖, norm_nonneg W, ?_⟩
    intro r hr
    have hn : ‖r • theta.1‖ = r := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, htheta, mul_one]
    simpa only [Z, weight, hn] using weighted_abs_le_norm sigma W (r • theta.1)
  have hrepr : ∀ x : Space params.N, Z ‖x‖ = physical sigma W x := by
    intro x
    apply physical_radial sigma W
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), htheta, mul_one]
  have heq : (fun y : Space params.N => Z ‖y‖) = physical sigma W := funext hrepr
  have hInt : ∀ x : Space params.N, Z ‖x‖ = densityPotential params.N 2
      (signedDensity params.q (potential params u) (fun y => Z ‖y‖)) x := by
    intro x
    rw [heq, hrepr x]
    exact hIntegral x
  have hzero := ground_integral_kernel_eq_zero w hu hN ha hp2 hqUpper theta hZ hsigma hInt
  apply physical_injective sigma
  funext x
  simp only [physical_zero, Pi.zero_apply]
  rw [← hrepr x]
  exact hzero ‖x‖ (norm_nonneg x)

end TfcTf000.P2NearNewtonKernel
end
end


section

/-!
# Actual compact p2 Newton linearization and its real bounded inverse

F046 / TF009, kernel-map Section4. The physical derivative supplies the
literal compact signed Jacobi integral equation. The new p2 weak kernel
excludes eigenvalue1; the Fredholm theorem on a real Banach space yields
Id-DT as an actual continuous linear equivalence. No C2, tail, compactness,
kernel-triviality or invertibility premise is added to an original ground.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.P2NearNewtonLinearization

open TfcTf000.NearNewtonSpace TfcTf000.P2NearNewtonScalar TfcTf000.P2NearNewtonNonlinearMap
open TfcTf000.P2NearNewtonKernel TfcTf000.RadialBoundary TfcTf000.SmallSetInteraction

/-- A fixed vector supplies the exact weak signed integral class, so the
actual compact p2 kernel applies without new regularity hypotheses. -/
theorem ground_newton_derivative_fixedPoint_eq_zero
    {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (sigma : ℝ) (hs : 0 < sigma) (d : ℝ)
    (hd : (params.N : ℝ) < d) (hσ : sigma + 2 < (params.N : ℝ))
    (V : WeightedRadial params.N sigma) (hV : physical sigma V = potential params u)
    (Z : WeightedRadial params.N sigma)
    (hfix : nonlinearDerivative hu.isAdmissible.1 hu.isAdmissible.q_gt_two hqUpper sigma hs d
      (by norm_num : 0 < (2 : ℝ))
      (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V Z = Z) : Z = 0 := by
  have heq := physical_nonlinearDerivative hu.isAdmissible.1 hu.isAdmissible.q_gt_two
    hqUpper sigma hs d (by norm_num : 0 < (2 : ℝ))
      (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V Z
  rw [hfix, hV] at heq
  apply ground_weighted_kernel_eq_zero w hu hN ha hp2 hqUpper hs Z
  intro x
  change physical sigma Z x = densityPotential params.N 2
    (fun y => thresholdDerivative params.q (potential params u y)*physical sigma Z y) x
  exact congrFun heq x

/-- The original compact derivative has no eigenvalue1; the real Fredholm theorem proves an actual operator unit without an inverse premise. -/
theorem ground_newton_linearization_isUnit
    {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (sigma : ℝ) (hs : 0 < sigma) (d : ℝ)
    (hd : (params.N : ℝ) < d) (hσ : sigma + 2 < (params.N : ℝ))
    (V : WeightedRadial params.N sigma) (hV : physical sigma V = potential params u) :
    IsUnit (1 - nonlinearDerivative hu.isAdmissible.1 hu.isAdmissible.q_gt_two hqUpper sigma hs d
      (by norm_num : 0 < (2 : ℝ))
      (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V) := by
  let K : WeightedRadial params.N sigma →L[ℝ] WeightedRadial params.N sigma :=
    nonlinearDerivative hu.isAdmissible.1 hu.isAdmissible.q_gt_two hqUpper sigma hs d
      (by norm_num : 0 < (2 : ℝ))
      (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V
  have hcompact : IsCompactOperator K := nonlinearDerivative_isCompactOperator
    hu.isAdmissible.1 hu.isAdmissible.q_gt_two hqUpper sigma hs d
      (by norm_num : 0 < (2 : ℝ))
      (by exact_mod_cast (by omega : 2 < params.N)) hd hσ V
  rcases hcompact.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℝ) ≠ 0) with heig | hres
  · obtain ⟨Z, hZ⟩ := heig.exists_hasEigenvector
    have hfix : K Z = Z := by
      simpa only [ContinuousLinearMap.coe_coe, one_smul] using hZ.apply_eq_smul
    have hz : Z = 0 := ground_newton_derivative_fixedPoint_eq_zero w hu hN ha hp2 hqUpper
      sigma hs d hd hσ V hV Z hfix
    exact False.elim (hZ.2 hz)
  · change IsUnit (1 - K)
    simpa only [map_one] using spectrum.mem_resolventSet_iff.mp hres

/-- The bounded inverse is the inverse of a genuine real CLM equivalence. -/
theorem ground_newton_linearization_equiv
    {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (sigma : ℝ) (hs : 0 < sigma) (d : ℝ)
    (hd : (params.N : ℝ) < d) (hσ : sigma + 2 < (params.N : ℝ))
    (V : WeightedRadial params.N sigma) (hV : physical sigma V = potential params u) :
    ∃ E : WeightedRadial params.N sigma ≃L[ℝ] WeightedRadial params.N sigma,
      ∀ Z, E Z = Z - nonlinearDerivative hu.isAdmissible.1 hu.isAdmissible.q_gt_two hqUpper sigma hs d
        (by norm_num : 0 < (2 : ℝ))
        (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V Z := by
  let K : WeightedRadial params.N sigma →L[ℝ] WeightedRadial params.N sigma :=
    nonlinearDerivative hu.isAdmissible.1 hu.isAdmissible.q_gt_two hqUpper sigma hs d
      (by norm_num : 0 < (2 : ℝ))
      (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V
  have hunit : IsUnit (1 - K) :=
    ground_newton_linearization_isUnit w hu hN ha hp2 hqUpper sigma hs d hd hσ V hV
  have hbij : Function.Bijective (1 - K : WeightedRadial params.N sigma →L[ℝ]
      WeightedRadial params.N sigma) := ContinuousLinearMap.isUnit_iff_bijective.mp hunit
  let E := ContinuousLinearEquiv.ofBijective (1 - K)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨E, ?_⟩
  intro Z
  change (1 - K) Z = Z - K Z
  simp only [ContinuousLinearMap.sub_apply, one_apply_eq_self]

end TfcTf000.P2NearNewtonLinearization
end
end
