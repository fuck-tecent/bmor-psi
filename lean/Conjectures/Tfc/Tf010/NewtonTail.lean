import Conjectures.Tfc.Tf010.NewtonOriginal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Lipschitz

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual Newton derivative through a density jump

F027 / G1.2. Differentiate the genuine maximum-radius Newton integral by
dominated local Lipschitz bounds. The kernel kink occurs at one integration
radius, a Lebesgue-null singleton. No density continuity, assumed derivative,
or prescribed shell law is an input. Whole-space L1 density pays the weighted
mass for the original solution and ground consumers at every admissible p.
The derivative is continuous at every positive radius, including a support
boundary. Center second derivatives and full TF-002 uniqueness remain separate.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonDifferentiation

open TfcTf000.NewtonRadial TfcTf000.NewtonConvolution TfcTf000.NewtonOriginal
open TfcTf000.NewtonRepresentation

private def newtonKernel (N : ℕ) (r : ℝ) : ℝ :=
  r ^ (2 - (N : ℝ)) / ((N : ℝ) - 2)

private def newtonIntegral (N : ℕ) (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), newtonKernel N (max r s) * (s ^ ((N : ℝ) - 1) * rho s)

private theorem newtonKernel_hasDerivAt {N : ℕ} (hN : 3 ≤ N)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (newtonKernel N) (-r ^ (1 - (N : ℝ))) r := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have he : (2 - (N : ℝ)) - 1 = 1 - (N : ℝ) := by ring
  have hd := (Real.hasDerivAt_rpow_const (x := r) (p := 2 - (N : ℝ))
    (Or.inl hr.ne')).div_const ((N : ℝ) - 2)
  apply hd.congr_deriv
  rw [he]
  field_simp [(sub_pos.mpr hNr).ne']; ring

private theorem newtonKernel_nonneg {N : ℕ} (hN : 3 ≤ N)
    {r : ℝ} (hr : 0 < r) : 0 ≤ newtonKernel N r := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  exact div_nonneg (Real.rpow_nonneg hr.le _) (sub_pos.mpr hNr).le

private theorem newtonKernel_antitone {N : ℕ} (hN : 3 ≤ N)
    {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    newtonKernel N t ≤ newtonKernel N r := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hp := Real.rpow_le_rpow_of_nonpos hr hrt (sub_nonpos.mpr hNr.le)
  exact div_le_div_of_nonneg_right hp (sub_pos.mpr hNr).le

private theorem newtonKernel_max_measurable (N : ℕ) (r : ℝ) :
    Measurable (fun s : ℝ => newtonKernel N (max r s)) := by
  unfold newtonKernel
  have hm : Measurable (fun s : ℝ => max r s) := measurable_const.max measurable_id
  exact (hm.pow (measurable_const (a := 2 - (N : ℝ)))).div (measurable_const (a := (N : ℝ) - 2))

private theorem newtonKernel_dist_le {N : ℕ} (hN : 3 ≤ N)
    {a t u : ℝ} (ha : 0 < a) (ht : a ≤ t) (hu : a ≤ u) :
    dist (newtonKernel N t) (newtonKernel N u) ≤
      a ^ (1 - (N : ℝ)) * dist t u := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hd : ∀ x ∈ Ici a,
      HasDerivWithinAt (newtonKernel N) (-x ^ (1 - (N : ℝ))) (Ici a) x := by
    intro x hx
    exact (newtonKernel_hasDerivAt hN (lt_of_lt_of_le ha hx)).hasDerivWithinAt
  have hb : ∀ x ∈ Ici a, ‖-x ^ (1 - (N : ℝ))‖ ≤ a ^ (1 - (N : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    exact Real.rpow_le_rpow_of_nonpos ha hx (sub_nonpos.mpr hNr)
  simpa only [dist_eq_norm] using
    (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hu ht

private theorem newtonIntegral_integrable {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s => newtonKernel N (max r s) *
      (s ^ ((N : ℝ) - 1) * rho s)) (Ioi (0 : ℝ)) := by
  have hmeas := (newtonKernel_max_measurable N r).aestronglyMeasurable.mul
    hmass.aestronglyMeasurable
  refine (hmass.norm.const_mul (newtonKernel N r)).mono' hmeas ?_
  exact Eventually.of_forall (fun s => by
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (newtonKernel_nonneg hN (lt_of_lt_of_le hr (le_max_left r s)))]
    exact mul_le_mul_of_nonneg_right
      (newtonKernel_antitone hN hr (le_max_left r s)) (norm_nonneg _))

private theorem newtonIntegral_eq_radialPotential {N : ℕ} (hN : 3 ≤ N)
    {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) :
    newtonIntegral N rho r = radialPotential N rho r := by
  let g : ℝ → ℝ := fun s => newtonKernel N (max r s) * (s ^ ((N : ℝ) - 1) * rho s)
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := newtonIntegral_integrable hN hmass hr
  have hunion : Ioc (0 : ℝ) r ∪ Ioi r = Ioi (0 : ℝ) := by
    ext s
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨hs, _⟩ | hs)
      · exact hs
      · exact lt_trans hr hs
    · intro hs
      by_cases hsr : s ≤ r
      · exact Or.inl ⟨hs, hsr⟩
      · exact Or.inr (lt_of_not_ge hsr)
  have hdisj : Disjoint (Ioc (0 : ℝ) r) (Ioi r) := by
    rw [Set.disjoint_left]
    intro s hs ht
    exact (not_lt_of_ge hs.2) ht
  have hfarSub : Ioi r ⊆ Ioi (0 : ℝ) := fun s hs => lt_trans hr hs
  have hsplit := setIntegral_union hdisj measurableSet_Ioi
    (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set hfarSub)
  rw [hunion] at hsplit
  have hnear : (∫ s in Ioc (0 : ℝ) r, g s) =
      (r ^ (2 - (N : ℝ)) * radialMass N rho r) / ((N : ℝ) - 2) := by
    rw [radialMass, intervalIntegral.integral_of_le hr.le, ← integral_const_mul, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only [g, newtonKernel]
    rw [max_eq_left hs.2]
    ring
  have hfar : (∫ s in Ioi r, g s) = radialTail rho r / ((N : ℝ) - 2) := by
    rw [radialTail, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := lt_trans hr hs
    dsimp only [g, newtonKernel]
    rw [max_eq_right hs.le]
    have he : (2 - (N : ℝ)) + ((N : ℝ) - 1) = 1 := by ring
    have hp : s ^ (2 - (N : ℝ)) * s ^ ((N : ℝ) - 1) = s := by
      rw [← Real.rpow_add hs0, he, Real.rpow_one]
    calc
      _ = (s ^ (2 - (N : ℝ)) * s ^ ((N : ℝ) - 1)) *
          (rho s / ((N : ℝ) - 2)) := by ring
      _ = _ := by rw [hp]; ring
  change (∫ s in Ioi (0 : ℝ), g s) = radialPotential N rho r
  rw [hsplit, hnear, hfar, radialPotential]
  ring

private theorem newtonIntegral_hasDerivAt {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (newtonIntegral N rho) (radialSlope N rho r) r := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let w : ℝ → ℝ := fun s => s ^ ((N : ℝ) - 1) * rho s
  let a : ℝ := r / 2
  let M : ℝ := a ^ (1 - (N : ℝ))
  let F : ℝ → ℝ → ℝ := fun t s => newtonKernel N (max t s) * w s
  let F' : ℝ → ℝ := (Iio r).indicator (fun s => -r ^ (1 - (N : ℝ)) * w s)
  let B : ℝ → ℝ := fun s => M * ‖w s‖
  have hm : Integrable w μ := hmass
  have ha : 0 < a := half_pos hr
  have hM : 0 ≤ M := Real.rpow_nonneg ha.le _
  have hs : Ioi a ∈ 𝓝 r := Ioi_mem_nhds (by dsimp only [a]; linarith)
  have hFm : ∀ᶠ t in 𝓝 r, AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall (fun t =>
      (newtonKernel_max_measurable N t).aestronglyMeasurable.mul hm.aestronglyMeasurable)
  have hFI : Integrable (F r) μ := newtonIntegral_integrable hN hmass hr
  have hF'm : AEStronglyMeasurable F' μ :=
    (hm.const_mul (-r ^ (1 - (N : ℝ)))).aestronglyMeasurable.indicator measurableSet_Iio
  have hBI : Integrable B μ := hm.norm.const_mul M
  have hLip : ∀ᵐ s ∂μ, LipschitzOnWith (Real.nnabs (B s)) (fun t => F t s) (Ioi a) := by
    apply Eventually.of_forall
    intro s
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro t ht u hu
    have hq := newtonKernel_dist_le hN ha
      (le_trans ht.le (le_max_left t s)) (le_trans hu.le (le_max_left u s))
    have hmax : dist (max t s) (max u s) ≤ dist t u := by
      simpa only [id_eq, NNReal.coe_one, one_mul] using
        (LipschitzWith.id.max_const s).dist_le_mul t u
    have hB : 0 ≤ B s := mul_nonneg hM (norm_nonneg _)
    calc
      dist (F t s) (F u s) =
          dist (newtonKernel N (max t s)) (newtonKernel N (max u s)) * ‖w s‖ := by
        simp only [F, dist_eq_norm, ← sub_mul, norm_mul]
      _ ≤ (M * dist (max t s) (max u s)) * ‖w s‖ :=
        mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ ≤ (M * dist t u) * ‖w s‖ := by gcongr
      _ = (Real.nnabs (B s) : ℝ) * dist t u := by
        rw [Real.coe_nnabs, abs_of_nonneg hB]
        dsimp only [B]
        ring
  have hne : ∀ᵐ s ∂μ, s ≠ r := ae_restrict_of_ae ((volume : Measure ℝ).ae_ne r)
  have hD : ∀ᵐ s ∂μ, HasDerivAt (fun t => F t s) (F' s) r := by
    filter_upwards [hne] with s hsr
    rcases lt_or_gt_of_ne hsr with hsr | hrs
    · rw [show F' s = -r ^ (1 - (N : ℝ)) * w s by
        simp only [F', indicator_of_mem (mem_Iio.mpr hsr)]]
      apply ((newtonKernel_hasDerivAt hN hr).mul_const (w s)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hsr] with t ht
      dsimp only [F]
      rw [max_eq_left (mem_Ioi.mp ht).le]
    · have hn : s ∉ Iio r := not_lt_of_ge hrs.le
      rw [show F' s = 0 by simp only [F', Set.indicator_of_notMem hn]]
      apply (hasDerivAt_const r (newtonKernel N s * w s)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hrs] with t ht
      dsimp only [F]
      rw [max_eq_right (mem_Iio.mp ht).le]
  have hd := (hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := μ) (F := F) (F' := F') (bound := B) hs hFm hFI hF'm hLip hBI hD).2
  have hvalue : (∫ s, F' s ∂μ) = radialSlope N rho r := by
    change (∫ s in Ioi (0 : ℝ),
      (Iio r).indicator (fun s => -r ^ (1 - (N : ℝ)) * w s) s) = _
    rw [setIntegral_indicator measurableSet_Iio]
    have hint : Ioi (0 : ℝ) ∩ Iio r = Ioo (0 : ℝ) r := rfl
    rw [hint, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le]
    change -r ^ (1 - (N : ℝ)) * radialMass N rho r =
      -radialMass N rho r * r ^ (1 - (N : ℝ))
    ring
  change HasDerivAt (newtonIntegral N rho) (∫ s, F' s ∂μ) r at hd
  exact hd.congr_deriv hvalue

/-- The exact source derivative needs weighted L1 mass, even at a density jump. -/
theorem radialPotential_hasDerivAt_of_mass {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialPotential N rho) (radialSlope N rho r) r := by
  apply (newtonIntegral_hasDerivAt hN hmass hr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact (newtonIntegral_eq_radialPotential hN hmass (mem_Ioi.mp ht)).symm

/-- The derivative is continuous at every positive radius without a density trace. -/
theorem radialPotential_deriv_continuousAt_of_mass {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) : ContinuousAt (deriv (radialPotential N rho)) r := by
  apply (radialSlope_continuousAt hmass hr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact (radialPotential_hasDerivAt_of_mass hN hmass (mem_Ioi.mp ht)).deriv

/-- Original solutions pay the mass hypothesis; no extra radial moment is imposed. -/
theorem solution_radialMass_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hN : 3 ≤ params.N)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    IntegrableOn (fun s => s ^ ((params.N : ℝ) - 1) * (|w.radial s| ^ params.p))
      (Ioi (0 : ℝ)) := by
  have hrep : absPow params.p u =ᵐ[lebesgue params.N]
      (fun y => |w.radial ‖y‖| ^ params.p) := by
    filter_upwards [w.ae_eq] with y hy
    simp only [absPow, hy]
  exact radialDensity_mass_integrable hN ((hu.density_integrable hp).congr hrep)

/-- G1.2 for the canonical original potential along every unit direction and r>0. -/
theorem solution_potential_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (θ : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => potential params u (t • θ.1))
      (radialSlope params.N (fun s => |w.radial s| ^ params.p) r) r := by
  apply (radialPotential_hasDerivAt_of_mass hN
    (solution_radialMass_integrable hu hp hN w) hr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hx : t • θ.1 ≠ 0 := norm_pos_iff.mp (by
    rw [norm_positive_smul_sphere θ ht0]
    exact ht0)
  rw [solution_potential_eq_newton hu hp hN ha w hx, norm_positive_smul_sphere θ ht0]

/-- The literal negative integrated mass quotient, with the original Gamma coefficient. -/
theorem solution_potential_deriv {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (θ : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) :
    deriv (fun t => potential params u (t • θ.1)) r =
      -radialMass params.N (fun s => |w.radial s| ^ params.p) r /
        r ^ ((params.N : ℝ) - 1) := by
  rw [(solution_potential_hasDerivAt hu hp hN ha w θ hr).deriv,
    radialSlope_eq_quotient hr]

/-- Actual C1 regularity at positive radii, including the p>2 density interface. -/
theorem solution_potential_deriv_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (θ : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) :
    ContinuousAt (deriv (fun t => potential params u (t • θ.1))) r := by
  apply (radialSlope_continuousAt (solution_radialMass_integrable hu hp hN w) hr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact (solution_potential_hasDerivAt hu hp hN ha w θ (mem_Ioi.mp ht)).deriv

/-- The original own-P ground class consumes the derivative without new analytic premises. -/
theorem ground_potential_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (θ : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => potential params u (t • θ.1))
      (radialSlope params.N (fun s => |w.radial s| ^ params.p) r) r :=
  solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w θ hr

end TfcTf000.NewtonDifferentiation
end
end


section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The original Newton mass coefficient at infinity

F027 / G1.4. The remaining weighted mass controls the scaled Newton tail.
The exact original density mass and the already proved angular measure fix
the coefficient. All original strict admissible p regimes and N>=3, alpha=2
are retained. No asymptotic profile, prescribed mass, or compact support is
an input to the original consumers. Full uniqueness remains separate.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonTail

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal
open TfcTf000.NewtonDifferentiation

/-- The source coefficient ell=M/((N-2)*omega), with the actual density mass. -/
def tailCoefficient (params : Parameters) (u : Profile params.N) : ℝ :=
  (∫ y, absPow params.p u y ∂lebesgue params.N) /
    (((params.N : ℝ) - 2) * angularFactor params.N)

/-- Weighted L1 mass supplies the genuine increasing-radius mass limit. -/
theorem radialMass_tendsto_total {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ))) :
    Tendsto (radialMass N rho) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s)) := by
  exact intervalIntegral_tendsto_integral_Ioi 0 hmass tendsto_id

private theorem scaled_tail_bounds {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    (hpos : ∀ s > 0, 0 ≤ rho s) {r : ℝ} (hr : 0 < r) :
    0 ≤ r ^ ((N : ℝ) - 2) * radialTail rho r ∧
      r ^ ((N : ℝ) - 2) * radialTail rho r ≤
        ∫ s in Ioi r, s ^ ((N : ℝ) - 1) * rho s := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hsub : Ioi r ⊆ Ioi (0 : ℝ) := fun s hs => lt_trans hr hs
  have hnn : 0 ≤ radialTail rho r := setIntegral_nonneg measurableSet_Ioi
    (fun s hs => mul_nonneg (lt_trans hr hs).le (hpos s (lt_trans hr hs)))
  refine ⟨mul_nonneg (Real.rpow_nonneg hr.le _) hnn, ?_⟩
  rw [radialTail, ← integral_const_mul]
  apply setIntegral_mono_on ((htail.mono_set hsub).const_mul _) (hmass.mono_set hsub)
    measurableSet_Ioi
  intro s hs
  have hs0 : 0 < s := lt_trans hr hs
  have hp : r ^ ((N : ℝ) - 2) ≤ s ^ ((N : ℝ) - 2) :=
    Real.rpow_le_rpow hr.le hs.le (sub_nonneg.mpr hNr)
  have he : ((N : ℝ) - 2) + 1 = (N : ℝ) - 1 := by ring
  have hpow : s ^ ((N : ℝ) - 2) * s = s ^ ((N : ℝ) - 1) := by
    calc
      _ = s ^ ((N : ℝ) - 2) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs0, he]
  calc
    _ ≤ s ^ ((N : ℝ) - 2) * (s * rho s) :=
      mul_le_mul_of_nonneg_right hp (mul_nonneg hs0.le (hpos s hs0))
    _ = _ := by rw [← mul_assoc, hpow]

/-- The tail remainder is bounded by a genuinely integrable remaining mass. -/
theorem radialTail_scaled_tendsto_zero {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    (hpos : ∀ s > 0, 0 ≤ rho s) :
    Tendsto (fun r => r ^ ((N : ℝ) - 2) * radialTail rho r) atTop (𝓝 0) := by
  have hb : ∀ᶠ r : ℝ in atTop,
      0 ≤ r ^ ((N : ℝ) - 2) * radialTail rho r ∧
        r ^ ((N : ℝ) - 2) * radialTail rho r ≤
          ∫ s in Ioi r, s ^ ((N : ℝ) - 1) * rho s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact scaled_tail_bounds hN hmass htail hpos hr
  exact squeeze_zero' (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2))
    (tendsto_integral_Ioi_zero (f := fun s => s ^ ((N : ℝ) - 1) * rho s) tendsto_id)

private theorem scaled_radialPotential_eq {N : ℕ} {rho : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) :
    r ^ ((N : ℝ) - 2) * radialPotential N rho r =
      (radialMass N rho r + r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2) := by
  have he : ((N : ℝ) - 2) + (2 - (N : ℝ)) = 0 := by ring
  have hp : r ^ ((N : ℝ) - 2) * r ^ (2 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr, he, Real.rpow_zero]
  rw [radialPotential]
  calc
    _ = ((r ^ ((N : ℝ) - 2) * r ^ (2 - (N : ℝ))) * radialMass N rho r +
        r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2) := by ring
    _ = _ := by rw [hp, one_mul]

/-- G1.4 for the actual Newton integral, with its exact total-mass coefficient. -/
theorem radialPotential_scaled_tendsto {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    (hpos : ∀ s > 0, 0 ≤ rho s) :
    Tendsto (fun r => r ^ ((N : ℝ) - 2) * radialPotential N rho r) atTop
      (𝓝 ((∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s) / ((N : ℝ) - 2))) := by
  have hlim : Tendsto (fun r =>
      (radialMass N rho r + r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2))
      atTop (𝓝 ((∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s) / ((N : ℝ) - 2))) := by
    simpa only [add_zero] using
      ((radialMass_tendsto_total hmass).add
        (radialTail_scaled_tendsto_zero hN hmass htail hpos)).div_const ((N : ℝ) - 2)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (scaled_radialPotential_eq hr).symm

private theorem scaled_radialSlope_eq {N : ℕ} {rho : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) :
    -r ^ ((N : ℝ) - 1) * radialSlope N rho r = radialMass N rho r := by
  have he : ((N : ℝ) - 1) + (1 - (N : ℝ)) = 0 := by ring
  have hp : r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr, he, Real.rpow_zero]
  rw [radialSlope]
  calc
    _ = (r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ))) * radialMass N rho r := by ring
    _ = _ := by rw [hp, one_mul]

/-- The actual potential derivative, rather than an assumed radial slope, has the mass limit. -/
theorem radialPotential_flux_tendsto {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ))) :
    Tendsto (fun r => -r ^ ((N : ℝ) - 1) * deriv (radialPotential N rho) r) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s)) := by
  apply (radialMass_tendsto_total hmass).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [(radialPotential_hasDerivAt_of_mass hN hmass hr).deriv, scaled_radialSlope_eq hr]

/-- The actual original density inputs also pay the first moment at the origin. -/
theorem solution_radialTail_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hN : 3 ≤ params.N)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    IntegrableOn (fun s => s * (|w.radial s| ^ params.p)) (Ioi (0 : ℝ)) := by
  have hrep : absPow params.p u =ᵐ[lebesgue params.N]
      (fun y => |w.radial ‖y‖| ^ params.p) := by
    filter_upwards [w.ae_eq] with y hy
    simp only [absPow, hy]
  have hrho : Integrable (fun y : Space params.N => |w.radial ‖y‖| ^ params.p)
      (lebesgue params.N) := (hu.density_integrable hp).congr hrep
  obtain ⟨R, hR, K, hK, hb⟩ := hu.density_locally_bounded hp 0
  have hlocal : ∃ R > 0, ∃ K ≥ 0, ∀ᵐ y ∂lebesgue params.N,
      y ∈ Metric.ball (0 : Space params.N) R → ‖|w.radial ‖y‖| ^ params.p‖ ≤ K := by
    refine ⟨R, hR, K, hK, ?_⟩
    filter_upwards [hb, hrep] with y hy hyeq hball
    rw [← hyeq]
    exact hy hball
  exact firstMoment_integrable (rho := fun s => |w.radial s| ^ params.p) hN hrho hlocal

/-- The radial total mass is the actual spatial mass divided by the proved angular measure. -/
theorem solution_radial_totalMass_eq {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hN : 3 ≤ params.N)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    (∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * (|w.radial s| ^ params.p)) =
      (∫ y, absPow params.p u y ∂lebesgue params.N) / angularFactor params.N := by
  let rho : ℝ → ℝ := fun s => |w.radial s| ^ params.p
  have hrep : absPow params.p u =ᵐ[lebesgue params.N] fun y => rho ‖y‖ := by
    filter_upwards [w.ae_eq] with y hy
    simp only [absPow, rho, hy]
  have hrho : Integrable (fun y : Space params.N => rho ‖y‖) (lebesgue params.N) :=
    (hu.density_integrable hp).congr hrep
  have hcast : ((params.N - 1 : ℕ) : ℝ) = (params.N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ params.N), Nat.cast_one]
  have hmass : (∫ y, absPow params.p u y ∂lebesgue params.N) =
      angularFactor params.N *
        (∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * rho s) := by
    rw [integral_congr_ae hrep, integral_eq_polar (by omega : 1 ≤ params.N) hrho,
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hn : ∀ η : UnitSphere params.N, ‖s • η.1‖ = s :=
      fun η => norm_positive_smul_sphere η (mem_Ioi.mp hs)
    simp only [hn, integral_const, smul_eq_mul, angularMeasure_mass hN]
    rw [← Real.rpow_natCast, hcast]
    ring
  rw [hmass]
  dsimp only [rho]
  field_simp [(angularFactor_pos hN).ne']

/-- The exact source coefficient is positive for every original solution. -/
theorem solution_tailCoefficient_pos {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hN : 3 ≤ params.N) :
    0 < tailCoefficient params u := by
  have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  exact div_pos (hu.density_integral_pos hp)
    (mul_pos (sub_pos.mpr hNr) (angularFactor_pos hN))

/-- G1.4 for the literal original Gamma potential, with no assumed tail or mass value. -/
theorem solution_potential_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (θ : UnitSphere params.N) :
    Tendsto (fun r => r ^ ((params.N : ℝ) - 2) * potential params u (r • θ.1))
      atTop (𝓝 (tailCoefficient params u)) := by
  have hlim := radialPotential_scaled_tendsto hN
    (solution_radialMass_integrable hu hp hN w) (solution_radialTail_integrable hu hp hN w)
    (fun s _ => Real.rpow_nonneg (abs_nonneg (w.radial s)) params.p)
  have hvalue :
      (∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * (|w.radial s| ^ params.p)) /
        ((params.N : ℝ) - 2) = tailCoefficient params u := by
    rw [solution_radial_totalMass_eq hu hp hN w]
    simp only [tailCoefficient, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hx : r • θ.1 ≠ 0 := norm_pos_iff.mp (by
    rw [norm_positive_smul_sphere θ hr]
    exact hr)
  rw [solution_potential_eq_newton hu hp hN ha w hx, norm_positive_smul_sphere θ hr]

/-- The actual original derivative has the same normalized total-mass flux limit. -/
theorem solution_potential_flux_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (θ : UnitSphere params.N) :
    Tendsto (fun r => -r ^ ((params.N : ℝ) - 1) *
      deriv (fun t => potential params u (t • θ.1)) r) atTop
      (𝓝 ((∫ y, absPow params.p u y ∂lebesgue params.N) / angularFactor params.N)) := by
  have hlim := radialMass_tendsto_total (solution_radialMass_integrable hu hp hN w)
  rw [solution_radial_totalMass_eq hu hp hN w] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [(solution_potential_hasDerivAt hu hp hN ha w θ hr).deriv, scaled_radialSlope_eq hr]

/-- The original own-P ground states consume the exact positive tail coefficient. -/
theorem ground_potential_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (θ : UnitSphere params.N) :
    0 < tailCoefficient params u ∧
      Tendsto (fun r => r ^ ((params.N : ℝ) - 2) * potential params u (r • θ.1))
        atTop (𝓝 (tailCoefficient params u)) :=
  ⟨solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN,
    solution_potential_scaled_tendsto hu.isSolution hu.isAdmissible hN ha w θ⟩

end TfcTf000.NewtonTail
end
end
