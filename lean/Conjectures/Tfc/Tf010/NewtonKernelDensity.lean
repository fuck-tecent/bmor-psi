import Conjectures.Tfc.Tf010.NewtonConvolution
import Conjectures.Tfc.Tf010.NewtonKernelCoefficient
import Conjectures.Tfc.Tf010.NewtonKernelSpaces
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual signed Jacobi density integrability

F041 / D1 and the weaker integral-space corollary. All density moment,
whole-space and convolution-row integrability inputs are paid by the literal
coefficient and the stated function weight. No derivative, representation,
sign or leading variation coefficient is assumed in this bridge.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelDensity

open TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal TfcTf000.NewtonReaction
open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelSpaces
open TfcTf000.NewtonInverseRadius

/-- The physical signed density, with the actual coefficient at the actual ray. -/
def signedRadialDensity (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (Z : ℝ → ℝ) (r : ℝ) : ℝ :=
  radialJacobiCoefficient params u theta r * Z r

/-- The literal original-space Jacobi source; its sign is unrestricted. -/
def signedSpatialDensity (params : Parameters) (u : Profile params.N)
    (Z : ℝ → ℝ) (x : Space params.N) : ℝ :=
  deriv (sourceReaction params) (potential params u x) * Z ‖x‖

private theorem moment_integrable_of_power_tail {rho : ℝ → ℝ} {d gamma : ℝ}
    (hc : ContinuousOn rho (Ici (0 : ℝ))) (hd : 0 ≤ d) (hg : d + 1 < gamma)
    (hb : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ r ≥ R, ‖rho r‖ ≤ C * r ^ (-gamma)) :
    IntegrableOn (fun r : ℝ => r ^ d * rho r) (Ioi (0 : ℝ)) := by
  obtain ⟨C, R, hC, hR, hbound⟩ := hb
  have hcont : ContinuousOn (fun r : ℝ => r ^ d * rho r) (Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const hd).continuousOn.mul hc
  have hlocal : IntegrableOn (fun r : ℝ => r ^ d * rho r) (Icc (0 : ℝ) R) :=
    (hcont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) R ⊆ Ici 0)).integrableOn_Icc
  have hpower : IntegrableOn (fun r : ℝ => r ^ (d - gamma)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hR
  have htail : IntegrableOn (fun r : ℝ => r ^ d * rho r) (Ioi R) := by
    apply (hpower.const_mul C).mono'
      ((hcont.mono (fun r hr => mem_Ici.mpr (hR.trans hr).le)).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hR.trans hr
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
    calc
      r ^ d * ‖rho r‖ ≤ r ^ d * (C * r ^ (-gamma)) :=
        mul_le_mul_of_nonneg_left (hbound r hr.le) (Real.rpow_nonneg hr0.le _)
      _ = C * r ^ (d - gamma) := by
        rw [show d - gamma = d + (-gamma) by ring, Real.rpow_add hr0]
        ring
  apply (hlocal.union htail).mono_set
  intro r hr
  by_cases hrR : r ≤ R
  · exact Or.inl ⟨hr.le, hrR⟩
  · exact Or.inr (lt_of_not_ge hrR)

/-- Only the source corollary's actual continuity is needed for its radial density. -/
theorem signedRadialDensity_continuousOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p < 2) (theta : UnitSphere params.N)
    {sigma : ℝ} {Z : ℝ → ℝ} (hZ : WeightedContinuousVariation sigma Z) :
    ContinuousOn (signedRadialDensity params u theta Z) (Ici (0 : ℝ)) :=
  (radialJacobiCoefficient_continuous hu hp2 theta).continuousOn.mul hZ.continuous

/-- The weak function weight and paid coefficient rate give the literal signed
source rate, with no density-tail premise. -/
theorem signedRadialDensity_tail_bound {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r ≥ R,
      ‖signedRadialDensity params u theta Z r‖ ≤
        C * r ^ (-(sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))) := by
  obtain ⟨Ca, Ra, hCa, hRa, haBound⟩ :=
    ground_radialJacobiCoefficient_tail_bound hu hN ha w hp2 theta
  obtain ⟨Cz, hCz, hzBound⟩ := hZ.bounded
  have hCzp : 0 < Cz + 1 := by linarith
  refine ⟨Ca * (Cz + 1), max Ra 1, mul_pos hCa hCzp,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro r hr
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right Ra 1).trans hr)
  have haBoundr := haBound r ((le_max_left Ra 1).trans hr)
  have hzBoundr : ‖Z r‖ ≤ (Cz + 1) * r ^ (-sigma) :=
    weighted_bound_norm_le_rpow hsigma ((hzBound r hr0.le).trans (by linarith)) hr0
  rw [signedRadialDensity, norm_mul]
  calc
    _ ≤ (Ca * r ^ (-(((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)))) *
        ((Cz + 1) * r ^ (-sigma)) :=
      mul_le_mul haBoundr hzBoundr (norm_nonneg _)
        (mul_nonneg hCa.le (Real.rpow_nonneg hr0.le _))
    _ = _ := by
      rw [show -(sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) =
        -(((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) + (-sigma) by ring,
        Real.rpow_add hr0]
      ring

/-- Every needed scalar absolute moment follows from the actual source rate. -/
theorem signedRadialDensity_moment_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    {d : ℝ} (hd : 0 ≤ d)
    (hgamma : d + 1 < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) :
    IntegrableOn (fun r : ℝ => r ^ d * signedRadialDensity params u theta Z r) (Ioi (0 : ℝ)) := by
  apply moment_integrable_of_power_tail
    (signedRadialDensity_continuousOn hu hp2 theta hZ) hd hgamma
  obtain ⟨C, R, hC, hR, hb⟩ := signedRadialDensity_tail_bound hu hN ha w hp2 theta hZ hsigma
  exact ⟨C, R, hC.le, hR, hb⟩

/-- Actual original Newton radiality at all norms, including the center. -/
theorem ground_potential_eq_ray_norm {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    (x : Space params.N) : potential params u x = rayPotential params u theta ‖x‖ := by
  by_cases hx : x = 0
  · subst x
    simp only [rayPotential, norm_zero, zero_smul]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hxray : ‖x‖ • theta.1 ≠ 0 := by
      apply norm_pos_iff.mp
      simpa only [norm_positive_smul_sphere theta hr] using hr
    change potential params u x = potential params u (‖x‖ • theta.1)
    rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx,
      solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hxray,
      norm_positive_smul_sphere theta hr]

/-- The radial signed density equals the literal spatial Jacobi source. -/
theorem signedSpatialDensity_eq_radial {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    (Z : ℝ → ℝ) :
    signedSpatialDensity params u Z = fun x => signedRadialDensity params u theta Z ‖x‖ := by
  funext x
  simp only [signedSpatialDensity, signedRadialDensity, radialJacobiCoefficient,
    ground_potential_eq_ray_norm hu hN ha w theta x]

/-- Polar integrability is paid from the weaker source weight gamma>N. -/
theorem signedSpatialDensity_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) :
    Integrable (signedSpatialDensity params u Z) (lebesgue params.N) := by
  letI : Nonempty (Fin params.N) := ⟨⟨0, by omega⟩⟩
  letI : (lebesgue params.N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hn : (0 : ℝ) ≤ (params.N : ℝ) - 1 := by
    have hn3 : (3 : ℝ) ≤ params.N := by exact_mod_cast hN
    linarith
  have hi := signedRadialDensity_moment_integrable hu hN ha w hp2 theta hZ hsigma hn
    (by linarith : ((params.N : ℝ) - 1) + 1 <
      sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
  have hnat : IntegrableOn (fun r : ℝ => r ^ (params.N - 1) *
      signedRadialDensity params u theta Z r) (Ioi (0 : ℝ)) := by
    apply IntegrableOn.congr_fun hi _ measurableSet_Ioi
    intro r hr
    change r ^ ((params.N : ℝ) - 1) * signedRadialDensity params u theta Z r =
      r ^ (params.N - 1) * signedRadialDensity params u theta Z r
    rw [← Real.rpow_natCast r (params.N - 1),
      Nat.cast_sub (by omega : 1 ≤ params.N), Nat.cast_one]
  have hspace : Integrable (fun x : Space params.N => signedRadialDensity params u theta Z ‖x‖)
      (lebesgue params.N) :=
    (integrable_fun_norm_addHaar (lebesgue params.N)).2
      (by simpa [Space, smul_eq_mul] using hnat)
  rw [signedSpatialDensity_eq_radial hu hN ha w theta Z]
  exact hspace

/-- Continuity of the literal signed spatial source uses only the stated
continuous radial input and paid actual coefficient continuity. -/
theorem signedSpatialDensity_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) :
    Continuous (signedSpatialDensity params u Z) := by
  rw [signedSpatialDensity_eq_radial hu hN ha w theta Z]
  exact (signedRadialDensity_continuousOn hu hp2 theta hZ).comp_continuous continuous_norm
    (fun x => mem_Ici.mpr (norm_nonneg x))

/-- Every convolution observation point has a genuine local density bound. -/
theorem signedSpatialDensity_locally_bounded {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (x : Space params.N) :
    ∃ R > 0, ∃ K ≥ 0, ∀ᵐ y ∂lebesgue params.N,
      y ∈ Metric.ball x R → ‖signedSpatialDensity params u Z y‖ ≤ K := by
  have hc : ContinuousAt (fun y : Space params.N => ‖signedSpatialDensity params u Z y‖) x :=
    (signedSpatialDensity_continuous hu hN ha w hp2 theta hZ).norm.continuousAt
  have he : ∀ᶠ y in 𝓝 x, ‖signedSpatialDensity params u Z y‖ <
      ‖signedSpatialDensity params u Z x‖ + 1 :=
    hc.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
  obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨R, hR, ‖signedSpatialDensity params u Z x‖ + 1,
    by linarith [norm_nonneg (signedSpatialDensity params u Z x)], ?_⟩
  exact Eventually.of_forall (fun y hy => (hb y hy).le)

end TfcTf000.NewtonKernelDensity
