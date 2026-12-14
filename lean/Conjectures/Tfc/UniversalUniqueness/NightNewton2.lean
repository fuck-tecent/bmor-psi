import Mathlib
import Conjectures.Tfc.UniversalUniqueness.NightNewton1
import Conjectures.Tfc.Tf000.ShellAverages
import Conjectures.Tfc.Tf001.FinalRadialJump
import Conjectures.Tfc.Tf004.OriginalRepresentatives

-- TF002 Newton uniqueness, sharing the radial setup with TF006.
-- Adapted from goldbach-proofs at 2af586ccdbc3ec220e91ebb2d52a1f83cb6bbe0f under Apache-2.0.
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

theorem radialPotential_hasDerivAt_of_mass {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialPotential N rho) (radialSlope N rho r) r := by
  apply (newtonIntegral_hasDerivAt hN hmass hr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact (newtonIntegral_eq_radialPotential hN hmass (mem_Ioi.mp ht)).symm

theorem radialPotential_deriv_continuousAt_of_mass {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) : ContinuousAt (deriv (radialPotential N rho)) r := by
  apply (radialSlope_continuousAt hmass hr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact (radialPotential_hasDerivAt_of_mass hN hmass (mem_Ioi.mp ht)).deriv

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

theorem solution_potential_deriv_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (θ : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) :
    ContinuousAt (deriv (fun t => potential params u (t • θ.1))) r := by
  apply (radialSlope_continuousAt (solution_radialMass_integrable hu hp hN w) hr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact (solution_potential_hasDerivAt hu hp hN ha w θ (mem_Ioi.mp ht)).deriv

theorem ground_potential_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (θ : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => potential params u (t • θ.1))
      (radialSlope params.N (fun s => |w.radial s| ^ params.p) r) r :=
  solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w θ hr

end TfcTf000.NewtonDifferentiation
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonTail

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal
open TfcTf000.NewtonDifferentiation

def tailCoefficient (params : Parameters) (u : Profile params.N) : ℝ :=
  (∫ y, absPow params.p u y ∂lebesgue params.N) /
    (((params.N : ℝ) - 2) * angularFactor params.N)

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

theorem radialPotential_flux_tendsto {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ))) :
    Tendsto (fun r => -r ^ ((N : ℝ) - 1) * deriv (radialPotential N rho) r) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s)) := by
  apply (radialMass_tendsto_total hmass).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [(radialPotential_hasDerivAt_of_mass hN hmass hr).deriv, scaled_radialSlope_eq hr]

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

theorem solution_tailCoefficient_pos {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hN : 3 ≤ params.N) :
    0 < tailCoefficient params u := by
  have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  exact div_pos (hu.density_integral_pos hp)
    (mul_pos (sub_pos.mpr hNr) (angularFactor_pos hN))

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

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonCenter

open TfcTf000.NewtonRadial TfcTf000.NewtonOriginal TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonTail TfcTf000.ShellAverages

theorem solution_radial_density_bounded {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r > 0, 0 ≤ |w.radial r| ^ params.p ∧
      |w.radial r| ^ params.p ≤ K := by
  obtain ⟨K, hK, hb⟩ := hu.density_ae_bound hp
  refine ⟨K, hK, ?_⟩
  intro r hr
  refine ⟨Real.rpow_nonneg (abs_nonneg _) _, ?_⟩
  have hP : ∀ᵐ x ∂lebesgue params.N,
      ‖absPow params.p u x‖ ≤ K ∧ u x = w.radial ‖x‖ := hb.and w.ae_eq
  obtain ⟨x, hxstrip, hxP⟩ := exists_mem_innerStrip_of_ae hp.1 hr (half_pos hr)
    (by linarith : r / 2 < r) hP
  have hxlow : r - r / 2 < ‖x‖ := hxstrip.1
  have hxhigh : ‖x‖ < r := hxstrip.2
  have hxpos : 0 < ‖x‖ := by linarith
  have hle : |w.radial r| ^ params.p ≤ |w.radial ‖x‖| ^ params.p := by
    rw [abs_of_nonneg (w.nonnegative r hr), abs_of_nonneg (w.nonnegative ‖x‖ hxpos)]
    exact Real.rpow_le_rpow (w.nonnegative r hr)
      (w.antitone hxpos hr hxhigh.le) hp.p_pos.le
  have hbound : |w.radial ‖x‖| ^ params.p ≤ K := by
    simpa only [absPow, hxP.2, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (w.radial ‖x‖)) params.p)] using hxP.1
  exact hle.trans hbound

theorem radialPotential_center_bounds {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ s > 0, 0 ≤ rho s ∧ rho s ≤ K)
    {r : ℝ} (hr : 0 < r) :
    0 ≤ (∫ s in Ioi (0 : ℝ), s * rho s) / ((N : ℝ) - 2) - radialPotential N rho r ∧
      (∫ s in Ioi (0 : ℝ), s * rho s) / ((N : ℝ) - 2) - radialPotential N rho r ≤
        K * r ^ 2 / (2 * ((N : ℝ) - 2)) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hd : 0 < (N : ℝ) - 2 := sub_pos.mpr hNr
  have hmassnn : 0 ≤ radialMass N rho r := by
    rw [radialMass, intervalIntegral.integral_of_le hr.le]
    exact setIntegral_nonneg measurableSet_Ioc (fun s hs =>
      mul_nonneg (Real.rpow_nonneg hs.1.le _) (hb s hs.1).1)
  have htermnn : 0 ≤ r ^ (2 - (N : ℝ)) * radialMass N rho r :=
    mul_nonneg (Real.rpow_nonneg hr.le _) hmassnn
  have htermle : r ^ (2 - (N : ℝ)) * radialMass N rho r ≤
      ∫ s in (0 : ℝ)..r, s * rho s := by
    simp only [radialMass, intervalIntegral.integral_of_le hr.le]
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((hmass.mono_set Ioc_subset_Ioi_self).const_mul _)
      (htail.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    intro s hs
    have hp : r ^ (2 - (N : ℝ)) ≤ s ^ (2 - (N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hs.1 hs.2 (sub_nonpos.mpr hNr.le)
    have he : (2 - (N : ℝ)) + ((N : ℝ) - 1) = 1 := by ring
    have hpow : s ^ (2 - (N : ℝ)) * s ^ ((N : ℝ) - 1) = s := by
      rw [← Real.rpow_add hs.1, he, Real.rpow_one]
    calc
      _ ≤ s ^ (2 - (N : ℝ)) * (s ^ ((N : ℝ) - 1) * rho s) :=
        mul_le_mul_of_nonneg_right hp
          (mul_nonneg (Real.rpow_nonneg hs.1.le _) (hb s hs.1).1)
      _ = _ := by rw [← mul_assoc, hpow]
  have hKi : IntegrableOn (fun s : ℝ => s * K) (Ioc (0 : ℝ) r) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).1
      ((continuous_id.mul continuous_const).intervalIntegrable 0 r)
  have hlocalle : (∫ s in (0 : ℝ)..r, s * rho s) ≤ K * r ^ 2 / 2 := by
    calc
      _ ≤ ∫ s in (0 : ℝ)..r, s * K := by
        rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le]
        apply setIntegral_mono_on (htail.mono_set Ioc_subset_Ioi_self) hKi measurableSet_Ioc
        intro s hs
        exact mul_le_mul_of_nonneg_left (hb s hs.1).2 hs.1.le
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, integral_id]
        ring
  have hsplit : (∫ s in Ioi (0 : ℝ), s * rho s) - radialTail rho r =
      ∫ s in (0 : ℝ)..r, s * rho s := by
    simpa only [radialTail] using intervalIntegral.integral_Ioi_sub_Ioi htail hr.le
  have heq : (∫ s in Ioi (0 : ℝ), s * rho s) / ((N : ℝ) - 2) - radialPotential N rho r =
      ((∫ s in (0 : ℝ)..r, s * rho s) - r ^ (2 - (N : ℝ)) * radialMass N rho r) /
        ((N : ℝ) - 2) := by
    calc
      _ = (((∫ s in Ioi (0 : ℝ), s * rho s) - radialTail rho r) -
          r ^ (2 - (N : ℝ)) * radialMass N rho r) / ((N : ℝ) - 2) := by
        rw [radialPotential]
        ring
      _ = _ := by rw [hsplit]
  rw [heq]
  refine ⟨div_nonneg (sub_nonneg.mpr htermle) hd.le, ?_⟩
  calc
    _ ≤ (K * r ^ 2 / 2) / ((N : ℝ) - 2) :=
      div_le_div_of_nonneg_right (by linarith) hd.le
    _ = _ := by rw [div_div]

theorem solution_potential_center_quadratic {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space params.N,
      ‖potential params u x - potential params u 0‖ ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨K, hK, hb⟩ := solution_radial_density_bounded hu hp w
  let C : ℝ := K / (2 * ((params.N : ℝ) - 2))
  have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hC : 0 ≤ C := div_nonneg hK (mul_nonneg (by norm_num) (sub_pos.mpr hNr).le)
  refine ⟨C, hC, ?_⟩
  intro x
  by_cases hx : x = 0
  · subst x
    simp only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, le_refl]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hbound := radialPotential_center_bounds hN
      (solution_radialMass_integrable hu hp hN w)
      (solution_radialTail_integrable hu hp hN w) hK hb hr
    rw [solution_potential_eq_newton hu hp hN ha w hx,
      solution_potential_origin_eq_newton hu hp hN ha w,
      norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg hbound.1]
    calc
      _ ≤ K * ‖x‖ ^ 2 / (2 * ((params.N : ℝ) - 2)) := hbound.2
      _ = _ := by dsimp only [C]; ring

theorem solution_potential_hasFDerivAt_zero {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    HasFDerivAt (potential params u) (0 : Space params.N →L[ℝ] ℝ) 0 := by
  obtain ⟨C, _, hb⟩ := solution_potential_center_quadratic hu hp hN ha w
  have hO : (fun x : Space params.N => potential params u x - potential params u 0)
      =O[𝓝 (0 : Space params.N)] (fun x => ‖x - 0‖ ^ (2 : ℕ)) := by
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨C, Eventually.of_forall (fun x => ?_)⟩
    simpa only [sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (norm_nonneg x) 2)] using hb x
  have hd := hO.hasFDerivAt (𝕜 := ℝ) (by norm_num : 1 < (2 : ℕ))
  simpa only [sub_add_cancel] using hd.add_const (potential params u 0)

theorem solution_potential_hasDerivAt_zero {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (d : Space params.N) :
    HasDerivAt (fun t : ℝ => potential params u (t • d)) 0 0 := by
  have hline : HasDerivAt (fun t : ℝ => t • d) d 0 := by
    have hd : HasDerivAt (fun t : ℝ => t • d) ((1 : ℝ) • d) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const d
    simpa only [one_smul] using hd
  have hd := (solution_potential_hasFDerivAt_zero hu hp hN ha w).comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp only [zero_smul])
  simpa only [Function.comp_def, ContinuousLinearMap.zero_apply] using hd

theorem solution_potential_deriv_zero {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (d : Space params.N) :
    deriv (fun t : ℝ => potential params u (t • d)) 0 = 0 :=
  (solution_potential_hasDerivAt_zero hu hp hN ha w d).deriv

theorem ground_potential_hasFDerivAt_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    HasFDerivAt (potential params u) (0 : Space params.N →L[ℝ] ℝ) 0 :=
  solution_potential_hasFDerivAt_zero hu.isSolution hu.isAdmissible hN ha w

end TfcTf000.NewtonCenter
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInterior

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.OriginalPositiveInverse

theorem radialMass_hasDerivAt_of_mass {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) (hc : ContinuousAt rho r) :
    HasDerivAt (radialMass N rho) (r ^ ((N : ℝ) - 1) * rho r) r := by
  have hi : IntervalIntegrable (fun s => s ^ ((N : ℝ) - 1) * rho s) volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2
      (hmass.mono_set Ioc_subset_Ioi_self)
  exact intervalIntegral.integral_hasDerivAt_right hi
    ⟨Ioi (0 : ℝ), Ioi_mem_nhds hr, hmass.aestronglyMeasurable⟩
    ((continuousAt_id.rpow_const (Or.inl hr.ne')).mul hc)

theorem radialSlope_hasDerivAt_of_mass {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) (hc : ContinuousAt rho r) :
    HasDerivAt (radialSlope N rho)
      (-((N : ℝ) - 1) / r * radialSlope N rho r - rho r) r := by
  have he : (1 - (N : ℝ)) - 1 = -(N : ℝ) := by ring
  have hp : HasDerivAt (fun t : ℝ => t ^ (1 - (N : ℝ)))
      ((1 - (N : ℝ)) * r ^ (-(N : ℝ))) r := by
    simpa only [he] using Real.hasDerivAt_rpow_const (x := r) (p := 1 - (N : ℝ))
      (Or.inl hr.ne')
  have hcancel : r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr]
    have he' : ((N : ℝ) - 1) + (1 - (N : ℝ)) = 0 := by ring
    rw [he', Real.rpow_zero]
  have hcd : r ^ ((N : ℝ) - 1) * rho r * r ^ (1 - (N : ℝ)) = rho r := by
    calc
      _ = (r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ))) * rho r := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hdiv : r ^ (1 - (N : ℝ)) / r = r ^ (-(N : ℝ)) := by
    calc
      _ = r ^ ((1 - (N : ℝ)) - 1) := by
        simpa only [Real.rpow_one] using (Real.rpow_sub hr (1 - (N : ℝ)) 1).symm
      _ = _ := by rw [he]
  apply ((radialMass_hasDerivAt_of_mass hmass hr hc).neg.mul hp).congr_deriv
  change -(r ^ ((N : ℝ) - 1) * rho r) * r ^ (1 - (N : ℝ)) +
      (-radialMass N rho r) * ((1 - (N : ℝ)) * r ^ (-(N : ℝ))) =
    -((N : ℝ) - 1) / r * (-radialMass N rho r * r ^ (1 - (N : ℝ))) - rho r
  calc
    _ = -(r ^ ((N : ℝ) - 1) * rho r * r ^ (1 - (N : ℝ)) +
        radialMass N rho r * ((1 - (N : ℝ)) * r ^ (-(N : ℝ)))) := by ring
    _ = -rho r + ((N : ℝ) - 1) * radialMass N rho r * r ^ (-(N : ℝ)) := by rw [hcd]; ring
    _ = -rho r + ((N : ℝ) - 1) * radialMass N rho r * (r ^ (1 - (N : ℝ)) / r) := by rw [hdiv]
    _ = _ := by simp only [div_eq_mul_inv]; ring

private theorem ground_radial_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r)
    (hi : params.p < 2 ∨ r < w.supportRadius) : ContinuousAt w.radial r := by
  have hray : Continuous (fun t : ℝ => t • theta.1) := by fun_prop
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have hcan := ground_canonical_p_lt_two w hu hp2
    have hc : ContinuousAt (fun t : ℝ => positiveGroundRepresentative params u (t • theta.1)) r :=
      (hcan.2.1.comp hray).continuousAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have ht0 := mem_Ioi.mp ht
    have hn := norm_positive_smul_sphere theta ht0
    simpa only [hn, positiveGroundRepresentative] using
      ground_radial_inverse_p_lt_two w hu hp2 (x := t • theta.1) (by rwa [hn])
  · have hrR : r < w.supportRadius := hi.resolve_left (by rw [hp2]; exact lt_irrefl 2)
    have hcan := ground_canonical_p_eq_two w hu hp2
    have hc : ContinuousAt
        (fun t : ℝ => quadraticGroundRepresentative (params := params) w (t • theta.1)) r :=
      (hcan.2.1.comp hray).continuousAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr, Iio_mem_nhds hrR] with t ht htR
    have ht0 := mem_Ioi.mp ht
    have htR' := mem_Iio.mp htR
    have hn := norm_positive_smul_sphere theta ht0
    have hxb : t • theta.1 ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right, hn] using htR'
    simp only [quadraticGroundRepresentative, Set.indicator_of_mem hxb]
    simpa only [hn] using ground_radial_inverse_p_eq_two w hu hp2
      (x := t • theta.1) (by rwa [hn]) (by rwa [hn])
  · have hrR : r < w.supportRadius := hi.resolve_left (not_lt_of_ge hp2.le)
    have hcan := ground_canonical_p_gt_two w hu hp2
    have hn := norm_positive_smul_sphere theta hr
    have hxb : r • theta.1 ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right, hn] using hrR
    have hvc : ContinuousAt (jumpGroundRepresentative (params := params) w) (r • theta.1) :=
      hcan.2.1.continuousAt (Metric.isOpen_ball.mem_nhds hxb)
    have hc : ContinuousAt
        (fun t : ℝ => jumpGroundRepresentative (params := params) w (t • theta.1)) r :=
      ContinuousAt.comp (f := fun t : ℝ => t • theta.1) (x := r) hvc hray.continuousAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr, Iio_mem_nhds hrR] with t ht htR
    have ht0 := mem_Ioi.mp ht
    have htR' := mem_Iio.mp htR
    have hnt := norm_positive_smul_sphere theta ht0
    have hxt : t • theta.1 ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right, hnt] using htR'
    simp only [jumpGroundRepresentative, Set.indicator_of_mem hxt]
    simpa only [hnt] using ground_radial_inverse_p_gt_two w hu hp2
      (x := t • theta.1) (by rwa [hnt]) (by rwa [hnt])

theorem ground_radial_density_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r)
    (hi : params.p < 2 ∨ r < w.supportRadius) :
    ContinuousAt (fun s : ℝ => |w.radial s| ^ params.p) r :=
  (ground_radial_continuousAt hu w theta hr hi).abs.rpow_const (Or.inr hu.isAdmissible.p_pos.le)

theorem ground_potential_hasDerivAt_deriv_interior {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    HasDerivAt (deriv (fun t : ℝ => potential params u (t • theta.1)))
      (-((params.N : ℝ) - 1) / r *
        deriv (fun t : ℝ => potential params u (t • theta.1)) r - |w.radial r| ^ params.p) r := by
  have hd := radialSlope_hasDerivAt_of_mass
    (solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w) hr
    (ground_radial_density_continuousAt hu w theta hr hi)
  rw [(solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hr).deriv]
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact (solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta
    (mem_Ioi.mp ht)).deriv

theorem ground_radial_ode {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    deriv (deriv (fun t : ℝ => potential params u (t • theta.1))) r +
      ((params.N : ℝ) - 1) / r * deriv (fun t : ℝ => potential params u (t • theta.1)) r +
      |w.radial r| ^ params.p = 0 := by
  rw [(ground_potential_hasDerivAt_deriv_interior hu hN ha w theta hr hi).deriv]
  ring

end TfcTf000.NewtonInterior
end

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.OriginalPositiveInverse

open RadialBoundary BoundaryScalar

theorem ground_canonical_positive_core {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ v : Profile params.N, ∃ R : ℝ, 0 < R ∧
      u =ᵐ[lebesgue params.N] v ∧ ContinuousAt v 0 ∧
      (∀ x, ‖x‖ < R → 0 < v x) ∧
      (∀ x, 0 < ‖x‖ → ‖x‖ < R → w.radial ‖x‖ = v x) := by
  classical
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have hc := ground_canonical_p_lt_two w hu hp2
    refine ⟨positiveGroundRepresentative params u, 1, zero_lt_one, hc.1,
      hc.2.1.continuousAt, fun x _ => hc.2.2.1 x, ?_⟩
    intro x hx _
    exact ground_radial_inverse_p_lt_two w hu hp2 hx
  · have hs := ground_support_p_eq_two w hu hp2
    have hc := ground_canonical_p_eq_two w hu hp2
    refine ⟨quadraticGroundRepresentative (params := params) w, w.supportRadius, hs.1,
      hc.1, hc.2.1.continuousAt, fun x hx => (hc.2.2.1 x).mpr hx, ?_⟩
    intro x hx hxR
    have hxb : x ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right] using hxR
    rw [quadraticGroundRepresentative, Set.indicator_of_mem hxb]
    exact ground_radial_inverse_p_eq_two w hu hp2 hx hxR
  · have hp := hu.isAdmissible
    have hR := w.supportRadius_pos hp hu.isSolution hp2
    have hc := ground_canonical_p_gt_two w hu hp2
    have hzero : (0 : Space params.N) ∈ Metric.ball (0 : Space params.N) w.supportRadius :=
      Metric.mem_ball_self hR
    refine ⟨jumpGroundRepresentative (params := params) w, w.supportRadius, hR, hc.1,
      hc.2.1.continuousAt (Metric.isOpen_ball.mem_nhds hzero), ?_, ?_⟩
    · intro x hx
      exact (Endpoint.jumpValue_pos hp2 hp.q_gt_p).trans_le (hc.2.2.1 x hx)
    · intro x hx hxR
      have hxb : x ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
        simpa only [Metric.mem_ball, dist_zero_right] using hxR
      rw [jumpGroundRepresentative, Set.indicator_of_mem hxb]
      exact ground_radial_inverse_p_gt_two w hu hp2 hx hxR

theorem ground_canonical_density_at_origin {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ rho : Profile params.N, ∃ R : ℝ, 0 < R ∧
      absPow params.p u =ᵐ[lebesgue params.N] rho ∧
      Integrable rho (lebesgue params.N) ∧ ContinuousAt rho 0 ∧ 0 < rho 0 ∧
      (∀ x, 0 < ‖x‖ → ‖x‖ < R → rho x = |w.radial ‖x‖| ^ params.p) := by
  obtain ⟨v, R, hR, hae, hvC, hvpos, hvpoint⟩ := ground_canonical_positive_core w hu
  have hp := hu.isAdmissible
  have hrhoAE : absPow params.p u =ᵐ[lebesgue params.N] absPow params.p v := by
    filter_upwards [hae] with x hx
    exact congrArg (fun s : ℝ => |s| ^ params.p) hx
  have hrhoC : ContinuousAt (absPow params.p v) 0 :=
    hvC.abs.rpow_const (Or.inr hp.p_pos.le)
  have hv0 := hvpos 0 (by simpa only [norm_zero] using hR)
  refine ⟨absPow params.p v, R, hR, hrhoAE,
    (hu.isSolution.density_integrable hp).congr hrhoAE, hrhoC,
    Real.rpow_pos_of_pos (abs_pos.mpr hv0.ne') _, ?_⟩
  intro x hx hxR
  change |v x| ^ params.p = |w.radial ‖x‖| ^ params.p
  rw [← hvpoint x hx hxR]

theorem ground_radial_density_origin {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun r : ℝ => |w.radial r| ^ params.p) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨rho, R, hR, _, _, hC, hpos, hpoint⟩ := ground_canonical_density_at_origin w hu
  letI : Nonempty (Fin params.N) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hu.isAdmissible.1⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space params.N) (show (0 : ℝ) ≤ 1 by norm_num)
  have hrayC : Continuous (fun r : ℝ => r • e) := by fun_prop
  have hray : Tendsto (fun r : ℝ => r • e) (𝓝[>] 0) (𝓝 (0 : Space params.N)) := by
    simpa only [zero_smul] using (hrayC.tendsto 0).mono_left nhdsWithin_le_nhds
  have hT : Tendsto (fun r : ℝ => rho (r • e)) (𝓝[>] 0) (𝓝 (rho 0)) :=
    hC.tendsto.comp hray
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < R :=
    (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds
  refine ⟨rho 0, hpos, ?_⟩
  apply hT.congr'
  filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hrR
  have hr0 : 0 < r := Set.mem_Ioi.mp hr
  have hnorm : ‖r • e‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, he, abs_of_pos hr0, mul_one]
  simpa only [hnorm] using hpoint (r • e) (by rwa [hnorm]) (by rwa [hnorm])

end TfcTf000.OriginalPositiveInverse
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonCenterSecond

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal
open TfcTf000.NewtonDifferentiation TfcTf000.NewtonCenter

private theorem radialMass_between {N : ℕ} (hN : 1 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {a b r : ℝ} (hr : 0 < r)
    (hb : ∀ s ∈ Ioc (0 : ℝ) r, a ≤ rho s ∧ rho s ≤ b) :
    a * (r ^ N / (N : ℝ)) ≤ radialMass N rho r ∧
      radialMass N rho r ≤ b * (r ^ N / (N : ℝ)) := by
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  have hI : IntervalIntegrable (fun s : ℝ => s ^ ((N : ℝ) - 1)) volume 0 r := by
    have hnat : Continuous (fun s : ℝ => s ^ (N - 1)) := by fun_prop
    have hnati : IntervalIntegrable (fun s : ℝ => s ^ (N - 1)) volume 0 r :=
      hnat.intervalIntegrable 0 r
    simpa only [← hcast, Real.rpow_natCast] using
      hnati
  have hIp : IntegrableOn (fun s : ℝ => s ^ ((N : ℝ) - 1)) (Ioc (0 : ℝ) r) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).1 hI
  have hpow : (∫ s in (0 : ℝ)..r, s ^ ((N : ℝ) - 1)) = r ^ N / (N : ℝ) := by
    have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN
    have hden : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hsucc
    calc
      _ = ∫ s in (0 : ℝ)..r, s ^ (N - 1) := by
        simp only [← hcast, Real.rpow_natCast]
      _ = _ := by
        simpa only [hsucc, hden, zero_pow (by omega : N ≠ 0), sub_zero] using
          (integral_pow (a := (0 : ℝ)) (b := r) (N - 1))
  constructor
  · calc
      _ = ∫ s in (0 : ℝ)..r, a * s ^ ((N : ℝ) - 1) := by
        rw [intervalIntegral.integral_const_mul, hpow]
      _ ≤ radialMass N rho r := by
        simp only [radialMass, intervalIntegral.integral_of_le hr.le]
        apply setIntegral_mono_on (hIp.const_mul a)
          (hmass.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
        intro s hs
        calc
          _ = s ^ ((N : ℝ) - 1) * a := mul_comm _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (hb s hs).1
            (Real.rpow_nonneg hs.1.le _)
  · calc
      radialMass N rho r ≤ ∫ s in (0 : ℝ)..r, b * s ^ ((N : ℝ) - 1) := by
        simp only [radialMass, intervalIntegral.integral_of_le hr.le]
        apply setIntegral_mono_on (hmass.mono_set Ioc_subset_Ioi_self)
          (hIp.const_mul b) measurableSet_Ioc
        intro s hs
        calc
          _ ≤ s ^ ((N : ℝ) - 1) * b := mul_le_mul_of_nonneg_left (hb s hs).2
            (Real.rpow_nonneg hs.1.le _)
          _ = _ := mul_comm _ _
      _ = _ := by rw [intervalIntegral.integral_const_mul, hpow]

theorem radialMass_scaled_tendsto_origin {N : ℕ} (hN : 1 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {L : ℝ} (hlim : Tendsto rho (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => radialMass N rho r / r ^ N) (𝓝[>] 0) (𝓝 (L / (N : ℝ))) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro eps heps
  let eta : ℝ := eps * (N : ℝ) / 2
  have heta : 0 < eta := div_pos (mul_pos heps hNr) (by norm_num)
  obtain ⟨delta, hd, hdelta⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim eta heta
  refine ⟨delta, hd, ?_⟩
  intro r hr hdist
  have hr0 : 0 < r := hr
  have hrdelta : r < delta := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hr0] using hdist
  have hb : ∀ s ∈ Ioc (0 : ℝ) r, L - eta ≤ rho s ∧ rho s ≤ L + eta := by
    intro s hs
    have hsd : dist s (0 : ℝ) < delta := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.trans_lt hrdelta
    have hc := hdelta hs.1 hsd
    rw [Real.dist_eq] at hc
    have hh := abs_lt.mp hc
    constructor <;> linarith
  have hi := radialMass_between hN hmass hr0 hb
  have hpr : 0 < r ^ N := pow_pos hr0 _
  have hlo : (L - eta) / (N : ℝ) ≤ radialMass N rho r / r ^ N := by
    apply (le_div_iff₀ hpr).mpr
    calc
      _ = (L - eta) * (r ^ N / (N : ℝ)) := by ring
      _ ≤ _ := hi.1
  have hhi : radialMass N rho r / r ^ N ≤ (L + eta) / (N : ℝ) := by
    apply (div_le_iff₀ hpr).mpr
    calc
      _ ≤ (L + eta) * (r ^ N / (N : ℝ)) := hi.2
      _ = _ := by ring
  have hetaval : eta / (N : ℝ) = eps / 2 := by
    dsimp only [eta]
    field_simp [hNr.ne']
  rw [sub_div, hetaval] at hlo
  rw [add_div, hetaval] at hhi
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith

private theorem radialSlope_div_eq {N : ℕ} {rho : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    radialSlope N rho r / r = -(radialMass N rho r / r ^ N) := by
  have hpow : r ^ ((N : ℝ) - 1) * r = r ^ N := by
    have he : ((N : ℝ) - 1) + 1 = (N : ℝ) := by ring
    calc
      _ = r ^ ((N : ℝ) - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (N : ℝ) := by rw [← Real.rpow_add hr, he]
      _ = _ := Real.rpow_natCast r N
  rw [radialSlope_eq_quotient hr, div_div, hpow, neg_div]

theorem radialSlope_div_tendsto_origin {N : ℕ} (hN : 1 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {L : ℝ} (hlim : Tendsto rho (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => radialSlope N rho r / r) (𝓝[>] 0) (𝓝 (-L / (N : ℝ))) := by
  have ht : Tendsto (fun r => -(radialMass N rho r / r ^ N))
      (𝓝[>] 0) (𝓝 (-L / (N : ℝ))) := by
    simpa only [neg_div] using (radialMass_scaled_tendsto_origin hN hmass hlim).neg
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (radialSlope_div_eq (mem_Ioi.mp hr)).symm

private theorem solution_potential_hasDerivAt_neg {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : r < 0) :
    HasDerivAt (fun t : ℝ => potential params u (t • theta.1))
      (-radialSlope params.N (fun s => |w.radial s| ^ params.p) (-r)) r := by
  have hd : HasDerivAt
      (fun t : ℝ => radialPotential params.N (fun s => |w.radial s| ^ params.p) (-t))
      (-radialSlope params.N (fun s => |w.radial s| ^ params.p) (-r)) r := by
    simpa only [Function.comp_def, id_eq, mul_neg_one] using
      (radialPotential_hasDerivAt_of_mass hN (solution_radialMass_integrable hu hp hN w)
        (neg_pos.mpr hr)).comp r (hasDerivAt_id' r).neg
  apply hd.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hr] with t ht
  have ht0 : t < 0 := mem_Iio.mp ht
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hnorm : ‖t • theta.1‖ = -t := by
    rw [norm_smul, Real.norm_eq_abs, htheta, abs_of_neg ht0, mul_one]
  have hx : t • theta.1 ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact neg_pos.mpr ht0)
  rw [solution_potential_eq_newton hu hp hN ha w hx, hnorm]

theorem ground_potential_hasDerivAt_deriv_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun r : ℝ => |w.radial r| ^ params.p) (𝓝[>] 0) (𝓝 L) ∧
      HasDerivAt (deriv (fun t : ℝ => potential params u (t • theta.1)))
        (-L / (params.N : ℝ)) 0 := by
  obtain ⟨L, hL, hlim⟩ := TfcTf000.OriginalPositiveInverse.ground_radial_density_origin w hu
  have ht := radialSlope_div_tendsto_origin (by omega : 1 ≤ params.N)
    (solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w) hlim
  have htfull := ht.comp tendsto_abs_nhdsNE_zero
  change Tendsto (fun r : ℝ =>
    radialSlope params.N (fun s => |w.radial s| ^ params.p) |r| / |r|)
    (𝓝[≠] 0) (𝓝 (-L / (params.N : ℝ))) at htfull
  refine ⟨L, hL, hlim, ?_⟩
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field,
    solution_potential_deriv_zero hu.isSolution hu.isAdmissible hN ha w theta.1]
  simp only [sub_zero]
  apply htfull.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrne : r ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hr
  rcases lt_or_gt_of_ne hrne with hrneg | hrpos
  · rw [(solution_potential_hasDerivAt_neg hu.isSolution hu.isAdmissible hN ha w theta hrneg).deriv,
      abs_of_neg hrneg, div_neg, neg_div]
  · rw [(solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hrpos).deriv,
      abs_of_pos hrpos]

theorem ground_potential_second_deriv_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun r : ℝ => |w.radial r| ^ params.p) (𝓝[>] 0) (𝓝 L) ∧
      deriv (deriv (fun t : ℝ => potential params u (t • theta.1))) 0 =
        -L / (params.N : ℝ) := by
  obtain ⟨L, hL, hlim, hd⟩ := ground_potential_hasDerivAt_deriv_zero hu hN ha w theta
  exact ⟨L, hL, hlim, hd.deriv⟩

end TfcTf000.NewtonCenterSecond
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonMonotonicity

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonCenterSecond

theorem radialMass_mono_of_nonneg {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (hpos : ∀ s > 0, 0 ≤ rho s) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    radialMass N rho a ≤ radialMass N rho b := by
  have hb : 0 < b := ha.trans_le hab
  have hnn : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) b),
      0 ≤ s ^ ((N : ℝ) - 1) * rho s := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact Eventually.of_forall (fun s hs =>
      mul_nonneg (Real.rpow_nonneg hs.1.le _) (hpos s hs.1))
  have hsub : Ioc (0 : ℝ) a ⊆ Ioc (0 : ℝ) b := fun s hs => ⟨hs.1, hs.2.trans hab⟩
  simp only [radialMass, intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_of_le hb.le]
  exact setIntegral_mono_set (hmass.mono_set Ioc_subset_Ioi_self) hnn (Filter.Eventually.of_forall (fun _ hx => hsub hx))

theorem ground_radialMass_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) {r : ℝ} (hr : 0 < r) :
    0 < radialMass params.N (fun s => |w.radial s| ^ params.p) r := by
  have hm := solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w
  obtain ⟨L, hL, hlim⟩ := TfcTf000.OriginalPositiveInverse.ground_radial_density_origin w hu
  have hNr : (0 : ℝ) < params.N := by exact_mod_cast (by omega : 0 < params.N)
  have hmean := radialMass_scaled_tendsto_origin (by omega : 1 ≤ params.N) hm hlim
  have hpmean : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < radialMass params.N (fun s => |w.radial s| ^ params.p) t / t ^ params.N :=
    hmean.eventually (Ioi_mem_nhds (div_pos hL hNr))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < r ∧
      0 < radialMass params.N (fun s => |w.radial s| ^ params.p) t / t ^ params.N := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds, hpmean] with t ht htr hp
    exact ⟨mem_Ioi.mp ht, htr, hp⟩
  obtain ⟨t, ht, htr, hp⟩ := hsmall.exists
  have hmt : 0 < radialMass params.N (fun s => |w.radial s| ^ params.p) t := by
    have hh := (lt_div_iff₀ (pow_pos ht params.N)).mp hp
    simpa only [zero_mul] using hh
  exact hmt.trans_le (radialMass_mono_of_nonneg hm
    (fun s _ => Real.rpow_nonneg (abs_nonneg (w.radial s)) params.p) ht htr.le)

theorem ground_potential_deriv_neg {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) :
    deriv (fun t : ℝ => potential params u (t • theta.1)) r < 0 := by
  rw [solution_potential_deriv hu.isSolution hu.isAdmissible hN ha w theta hr]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (ground_radialMass_pos hu hN w hr))
    (Real.rpow_pos_of_pos hr _)

theorem ground_potential_strictAntiOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    StrictAntiOn (fun t : ℝ => potential params u (t • theta.1)) (Ici (0 : ℝ)) := by
  have hray : Continuous (fun t : ℝ => t • theta.1) := by fun_prop
  apply strictAntiOn_of_deriv_neg (convex_Ici (0 : ℝ))
    ((hu.isSolution.potential_continuous hu.isAdmissible).comp hray).continuousOn
  intro r hr
  have hr0 : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
  exact ground_potential_deriv_neg hu hN ha w theta hr0

theorem ground_potential_center_gt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) : potential params u (r • theta.1) < potential params u 0 := by
  simpa only [zero_smul] using (ground_potential_strictAntiOn hu hN ha w theta)
    (by change (0 : ℝ) ≤ 0; exact le_rfl) hr.le hr

end TfcTf000.NewtonMonotonicity
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonCompact

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal
open TfcTf000.NewtonDifferentiation TfcTf000.NewtonMonotonicity
open TfcTf000.OriginalPositiveInverse TfcTf000.BoundaryScalar

def compactLevel (params : Parameters) : ℝ :=
  if params.p = 2 then 1 else boundaryNonlinearity params.p params.q (jumpValue params.p params.q)

theorem radialTail_eq_zero_of_zero_outside {rho : ℝ → ℝ} {R r : ℝ}
    (hz : ∀ s > R, rho s = 0) (hRr : R ≤ r) : radialTail rho r = 0 := by
  rw [radialTail]
  calc
    _ = ∫ s in Ioi r, (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only
      rw [hz s (hRr.trans_lt hs), mul_zero]
    _ = _ := integral_zero ℝ ℝ

theorem radialMass_eq_of_zero_outside {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {R r : ℝ} (hR : 0 < R) (hz : ∀ s > R, rho s = 0) (hRr : R ≤ r) :
    radialMass N rho r = radialMass N rho R := by
  have hI : IntervalIntegrable (fun s => s ^ ((N : ℝ) - 1) * rho s) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2
      (hmass.mono_set Ioc_subset_Ioi_self)
  have hsub : Ioc R r ⊆ Ioi (0 : ℝ) := fun s hs => hR.trans hs.1
  have hIR : IntervalIntegrable (fun s => s ^ ((N : ℝ) - 1) * rho s) volume R r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hRr).2 (hmass.mono_set hsub)
  have hzero : (∫ s in R..r, s ^ ((N : ℝ) - 1) * rho s) = 0 := by
    rw [intervalIntegral.integral_of_le hRr]
    calc
      _ = ∫ s in Ioc R r, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        dsimp only
        rw [hz s hs.1, mul_zero]
      _ = _ := integral_zero ℝ ℝ
  simp only [radialMass]
  rw [← intervalIntegral.integral_add_adjacent_intervals hI hIR, hzero, add_zero]

private theorem support_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (hp2 : 2 ≤ params.p) :
    0 < w.supportRadius ∧
      (∀ s > w.supportRadius, |w.radial s| ^ params.p = 0) ∧
      (∀ x : Space params.N, ‖x‖ = w.supportRadius →
        potential params u x = compactLevel params) := by
  have hp := hu.isAdmissible
  rcases eq_or_lt_of_le hp2 with heq | hgt
  · have hpEq : params.p = 2 := heq.symm
    have hs := ground_support_p_eq_two w hu hpEq
    refine ⟨hs.1, ?_, ?_⟩
    · intro s hsR
      rw [hs.2.2.1 s hsR, abs_zero]
      exact Real.zero_rpow hp.p_pos.ne'
    · intro x hx
      simpa only [compactLevel, if_pos hpEq] using hs.2.2.2.2.2 x hx
  · refine ⟨w.supportRadius_pos hp hu.isSolution hgt, ?_, ?_⟩
    · intro s hsR
      rw [w.radial_zero_outside hp hu.isSolution hgt hsR, abs_zero]
      exact Real.zero_rpow hp.p_pos.ne'
    · intro x hx
      rw [compactLevel, if_neg (ne_of_gt hgt)]
      have heq := w.potential_eq_on_support_sphere hp hu.isSolution hgt x hx
      rw [(w.jump_law_of_groundState hu hgt).2.1] at heq
      exact heq

theorem ground_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (hp2 : 2 ≤ params.p) (theta : UnitSphere params.N) :
    0 < w.supportRadius ∧
      potential params u (w.supportRadius • theta.1) = compactLevel params := by
  have hs := support_inputs hu w hp2
  exact ⟨hs.1, hs.2.2 _ (norm_positive_smul_sphere theta hs.1)⟩

private theorem compactLevel_eq_mass {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    compactLevel params =
      w.supportRadius ^ (2 - (params.N : ℝ)) *
        radialMass params.N (fun s => |w.radial s| ^ params.p) w.supportRadius /
          ((params.N : ℝ) - 2) := by
  have hs := support_inputs hu w hp2
  have hx : w.supportRadius • theta.1 ≠ 0 := norm_pos_iff.mp (by
    rw [norm_positive_smul_sphere theta hs.1]
    exact hs.1)
  calc
    _ = potential params u (w.supportRadius • theta.1) :=
      (hs.2.2 _ (norm_positive_smul_sphere theta hs.1)).symm
    _ = radialPotential params.N (fun s => |w.radial s| ^ params.p) w.supportRadius := by
      rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx,
        norm_positive_smul_sphere theta hs.1]
    _ = _ := by
      rw [radialPotential, radialTail_eq_zero_of_zero_outside hs.2.1 le_rfl, add_zero]

theorem ground_compact_exterior {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {r : ℝ} (hRr : w.supportRadius ≤ r) :
    potential params u (r • theta.1) =
      compactLevel params * (w.supportRadius / r) ^ ((params.N : ℝ) - 2) := by
  have hs := support_inputs hu w hp2
  have hr : 0 < r := hs.1.trans_le hRr
  have hx : r • theta.1 ≠ 0 := norm_pos_iff.mp (by
    rw [norm_positive_smul_sphere theta hr]
    exact hr)
  have hmu := radialMass_eq_of_zero_outside
    (solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w) hs.1 hs.2.1 hRr
  have he : 2 - (params.N : ℝ) = -((params.N : ℝ) - 2) := by ring
  have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx,
    norm_positive_smul_sphere theta hr, radialPotential, hmu,
    radialTail_eq_zero_of_zero_outside hs.2.1 hRr, add_zero,
    compactLevel_eq_mass hu hN ha w hp2 theta, Real.div_rpow hs.1.le hr.le, he,
    Real.rpow_neg hr.le, Real.rpow_neg hs.1.le]
  field_simp [(Real.rpow_pos_of_pos hs.1 ((params.N : ℝ) - 2)).ne',
    (Real.rpow_pos_of_pos hr ((params.N : ℝ) - 2)).ne', (sub_pos.mpr hNr).ne'] <;> ring

theorem ground_compact_boundary_flux {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    deriv (fun t : ℝ => potential params u (t • theta.1)) w.supportRadius =
      -((params.N : ℝ) - 2) * compactLevel params / w.supportRadius := by
  have hR := (support_inputs hu w hp2).1
  have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hpow : w.supportRadius ^ (2 - (params.N : ℝ)) / w.supportRadius =
      w.supportRadius ^ (1 - (params.N : ℝ)) := by
    have he : (2 - (params.N : ℝ)) - 1 = 1 - (params.N : ℝ) := by ring
    simpa only [Real.rpow_one, he] using
      (Real.rpow_sub hR (2 - (params.N : ℝ)) 1).symm
  rw [(solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hR).deriv,
    radialSlope, compactLevel_eq_mass hu hN ha w hp2 theta, ← hpow]
  field_simp [hR.ne', (sub_pos.mpr hNr).ne'] <;> ring

theorem ground_compact_level_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (hp2 : 2 ≤ params.p) (theta : UnitSphere params.N) : 0 < compactLevel params := by
  rw [← (ground_compact_boundary hu w hp2 theta).2]
  exact hu.isSolution.potential_pos hu.isAdmissible _

theorem ground_compact_center_gt_level {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) : compactLevel params < potential params u 0 := by
  have hb := ground_compact_boundary hu w hp2 theta
  rw [← hb.2]
  exact ground_potential_center_gt hu hN ha w theta hb.1

theorem ground_compact_potential_gt_level {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) (hrR : r < w.supportRadius) :
    compactLevel params < potential params u (r • theta.1) := by
  have hb := ground_compact_boundary hu w hp2 theta
  rw [← hb.2]
  exact (ground_potential_strictAntiOn hu hN ha w theta) hr.le hb.1.le hrR

end TfcTf000.NewtonCompact
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace TfcTf000.NewtonReaction

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonInterior TfcTf000.NewtonCompact TfcTf000.NewtonCenterSecond

def sourceLevel (params : Parameters) : ℝ :=
  if params.p < 2 then 0 else compactLevel params

def sourceReaction (params : Parameters) (t : ℝ) : ℝ :=
  if params.p < 2 then branchDensity params.p params.q 0 t
  else if params.p = 2 then (quadraticInverse params.q t) ^ (2 : ℕ)
  else branchDensity params.p params.q (jumpValue params.p params.q) t

theorem sourceReaction_eq_quadratic {params : Parameters} (hp2 : params.p = 2)
    {t : ℝ} (ht : 1 < t) :
    sourceReaction params t = (t - 1) ^ (2 / (params.q - 2)) := by
  have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
  rw [sourceReaction, if_neg hn, if_pos hp2, quadraticInverse,
    max_eq_left (sub_pos.mpr ht).le]
  calc
    _ = (t - 1) ^ ((params.q - 2)⁻¹ * (2 : ℝ)) :=
      (Real.rpow_mul_natCast (sub_pos.mpr ht).le (params.q - 2)⁻¹ 2).symm
    _ = _ := by congr 1; simp only [div_eq_mul_inv]; ring

theorem sourceReaction_contDiffAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    ContDiffAt ℝ ∞ (sourceReaction params) t := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have ht0 : 0 < t := by simpa only [sourceLevel, if_pos hp2] using ht
    have hb : boundaryNonlinearity params.p params.q 0 < t := by
      rw [boundary_zero_p_lt_two hp2 hp.q_gt_p]
      exact ht0
    have heq : sourceReaction params = branchDensity params.p params.q 0 := by
      funext y
      simp only [sourceReaction, if_pos hp2]
    rw [heq]
    exact branchDensity_contDiffAt (show (0 : ℝ) ≤ 0 from le_rfl)
        (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
        (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn hp.q_gt_p
        (fun s hs => boundary_derivative_pos_le_two hp2.le hp.q_gt_p hs) hb
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have ht1 : 1 < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_pos hp2] using ht
    have heq : sourceReaction params = (fun y : ℝ => (quadraticInverse params.q y) ^ (2 : ℕ)) := by
      funext y
      simp only [sourceReaction, if_neg hn, if_pos hp2]
    rw [heq]
    exact (quadraticInverse_contDiffAt hp.q_gt_two ht1).pow 2
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have hb : boundaryNonlinearity params.p params.q (jumpValue params.p params.q) < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_neg (ne_of_gt hp2)] using ht
    have heq : sourceReaction params = branchDensity params.p params.q (jumpValue params.p params.q) := by
      funext y
      simp only [sourceReaction, if_neg hn, if_neg (ne_of_gt hp2)]
    rw [heq]
    exact jump_branchDensity_contDiffAt hp2 hp.q_gt_p hb

theorem sourceReaction_pos {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) : 0 < sourceReaction params t := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have ht0 : 0 < t := by simpa only [sourceLevel, if_pos hp2] using ht
    have hb : boundaryNonlinearity params.p params.q 0 < t := by
      rw [boundary_zero_p_lt_two hp2 hp.q_gt_p]
      exact ht0
    have hs := branchInverse_gt (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
      (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn hp.q_gt_p hb
    simpa only [sourceReaction, if_pos hp2, branchDensity] using
      Real.rpow_pos_of_pos hs params.p
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have ht1 : 1 < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_pos hp2] using ht
    rw [sourceReaction, if_neg hn, if_pos hp2, quadraticInverse,
      max_eq_left (sub_pos.mpr ht1).le]
    exact pow_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht1) _) 2
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have hb : boundaryNonlinearity params.p params.q (jumpValue params.p params.q) < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_neg (ne_of_gt hp2)] using ht
    have hL := TfcTf000.Endpoint.jumpValue_pos hp2 hp.q_gt_p
    have hc : ContinuousOn (boundaryNonlinearity params.p params.q)
        (Ici (jumpValue params.p params.q)) := by
      intro s hs
      exact (hasDerivAt_boundaryNonlinearity (hL.trans_le hs)).continuousAt.continuousWithinAt
    have hs := branchInverse_gt (TfcTf000.Endpoint.boundary_strictMonoOn_jump_branch hp2 hp.q_gt_p)
      hc hp.q_gt_p hb
    simpa only [sourceReaction, if_neg hn, if_neg (ne_of_gt hp2), branchDensity] using
      Real.rpow_pos_of_pos (hL.trans hs) params.p

theorem ground_density_eq_reaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r)
    (hi : params.p < 2 ∨ r < w.supportRadius) :
    |w.radial r| ^ params.p = sourceReaction params (potential params u (r • theta.1)) := by
  have hn := norm_positive_smul_sphere theta hr
  rw [abs_of_nonneg (w.nonnegative r hr)]
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have heq : w.radial r = branchInverse params.p params.q 0
        (potential params u (r • theta.1)) := by
      simpa only [hn] using ground_radial_inverse_p_lt_two w hu hp2
        (x := r • theta.1) (by rwa [hn])
    simp only [sourceReaction, if_pos hp2, branchDensity]
    exact congrArg (fun s : ℝ => s ^ params.p) heq
  · have hnot : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have hrR := hi.resolve_left hnot
    have heq : w.radial r = quadraticInverse params.q (potential params u (r • theta.1)) := by
      simpa only [hn] using ground_radial_inverse_p_eq_two w hu hp2
        (x := r • theta.1) (by rwa [hn]) (by rwa [hn])
    rw [sourceReaction, if_neg hnot, if_pos hp2]
    simp only [hp2, Real.rpow_ofNat]
    exact congrArg (fun s : ℝ => s ^ (2 : ℕ)) heq
  · have hnot : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have hrR := hi.resolve_left hnot
    have heq : w.radial r = branchInverse params.p params.q (jumpValue params.p params.q)
        (potential params u (r • theta.1)) := by
      simpa only [hn] using ground_radial_inverse_p_gt_two w hu hp2
        (x := r • theta.1) (by rwa [hn]) (by rwa [hn])
    simp only [sourceReaction, if_neg hnot, if_neg (ne_of_gt hp2), branchDensity]
    exact congrArg (fun s : ℝ => s ^ params.p) heq

theorem ground_center_above_sourceLevel {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    sourceLevel params < potential params u 0 := by
  by_cases hp2 : params.p < 2
  · simpa only [sourceLevel, if_pos hp2] using
      hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  · simpa only [sourceLevel, if_neg hp2] using
      ground_compact_center_gt_level hu hN ha w (le_of_not_gt hp2) theta

theorem ground_potential_above_sourceLevel {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    sourceLevel params < potential params u (r • theta.1) := by
  by_cases hp2 : params.p < 2
  · simpa only [sourceLevel, if_pos hp2] using
      hu.isSolution.potential_pos hu.isAdmissible (r • theta.1)
  · simpa only [sourceLevel, if_neg hp2] using
      ground_compact_potential_gt_level hu hN ha w (le_of_not_gt hp2) theta hr
        (hi.resolve_left hp2)

theorem ground_density_tendsto_center_reaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => |w.radial r| ^ params.p) (𝓝[>] 0)
      (𝓝 (sourceReaction params (potential params u 0))) := by
  have hray : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  have hvAt : ContinuousAt (fun r : ℝ => potential params u (r • theta.1)) 0 :=
    ((hu.isSolution.potential_continuous hu.isAdmissible).comp hray).continuousAt
  have hV : Tendsto (fun r : ℝ => potential params u (r • theta.1))
      (𝓝[>] 0) (𝓝 (potential params u 0)) := by
    simpa only [zero_smul] using
      hvAt.tendsto.mono_left nhdsWithin_le_nhds
  have hF := (sourceReaction_contDiffAt hu.isAdmissible
    (ground_center_above_sourceLevel hu hN ha w theta)).continuousAt.tendsto.comp hV
  have hi : ∀ᶠ r : ℝ in 𝓝[>] 0, params.p < 2 ∨ r < w.supportRadius := by
    by_cases hp2 : params.p < 2
    · exact Eventually.of_forall (fun _ => Or.inl hp2)
    · have hR := (ground_compact_boundary hu w (le_of_not_gt hp2) theta).1
      exact ((eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds).mono
        (fun _ hrR => Or.inr hrR)
  apply hF.congr'
  filter_upwards [self_mem_nhdsWithin, hi] with r hr hri
  exact (ground_density_eq_reaction hu w theta (mem_Ioi.mp hr) hri).symm

theorem ground_deriv_div_tendsto_center_reaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => deriv (fun t : ℝ => potential params u (t • theta.1)) r / r)
      (𝓝[>] 0) (𝓝 (-sourceReaction params (potential params u 0) / (params.N : ℝ))) := by
  have ht := radialSlope_div_tendsto_origin (by omega : 1 ≤ params.N)
    (solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w)
    (ground_density_tendsto_center_reaction hu hN ha w theta)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [(solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta
    (mem_Ioi.mp hr)).deriv]

theorem ground_hasDerivAt_deriv_center_reaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    HasDerivAt (deriv (fun t : ℝ => potential params u (t • theta.1)))
      (-sourceReaction params (potential params u 0) / (params.N : ℝ)) 0 := by
  obtain ⟨L, hL, hlim, hd⟩ := ground_potential_hasDerivAt_deriv_zero hu hN ha w theta
  have heq := tendsto_nhds_unique hlim (ground_density_tendsto_center_reaction hu hN ha w theta)
  rwa [heq] at hd

theorem ground_hasDerivAt_deriv_reaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    HasDerivAt (deriv (fun t : ℝ => potential params u (t • theta.1)))
      (-((params.N : ℝ) - 1) / r * deriv (fun t : ℝ => potential params u (t • theta.1)) r -
        sourceReaction params (potential params u (r • theta.1))) r := by
  rw [← ground_density_eq_reaction hu w theta hr hi]
  exact ground_potential_hasDerivAt_deriv_interior hu hN ha w theta hr hi

theorem ground_radial_reaction_ode {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    deriv (deriv (fun t : ℝ => potential params u (t • theta.1))) r +
      ((params.N : ℝ) - 1) / r * deriv (fun t : ℝ => potential params u (t • theta.1)) r +
      sourceReaction params (potential params u (r • theta.1)) = 0 := by
  rw [(ground_hasDerivAt_deriv_reaction hu hN ha w theta hr hi).deriv]
  ring

end TfcTf000.NewtonReaction
end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInverseRadius

open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonMonotonicity TfcTf000.NewtonCompact

def rayPotential (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (r : ℝ) : ℝ :=
  potential params u (r • theta.1)

def inverseRadius (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) : ℝ → ℝ :=
  Function.invFunOn (rayPotential params u theta) (Ici (0 : ℝ))

theorem ground_ray_tendsto_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) :
    Tendsto (rayPotential params u theta) atTop (𝓝 0) := by
  have hid : Tendsto (fun r : ℝ => r) atTop atTop := tendsto_id
  have hn : Tendsto (fun r : ℝ => ‖r • theta.1‖) atTop atTop := by
    apply hid.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (TfcTf000.NewtonRepresentation.norm_positive_smul_sphere theta hr).symm
  have hline : Tendsto (fun r : ℝ => r • theta.1) atTop (cocompact (Space params.N)) := by
    simpa only [Metric.cobounded_eq_cocompact] using tendsto_norm_atTop_iff_cobounded.mp hn
  exact (hu.isSolution.potential_tendsto_zero_of_weakRadial hu.isAdmissible w).comp hline

theorem ground_inverseRadius_mem_and_right {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {t : ℝ} (ht : 0 < t)
    (htA : t ≤ potential params u 0) :
    0 ≤ inverseRadius params u theta t ∧
      rayPotential params u theta (inverseRadius params u theta t) = t := by
  have hsmall : ∀ᶠ b : ℝ in atTop, rayPotential params u theta b < t :=
    (ground_ray_tendsto_zero hu w theta).eventually (Iio_mem_nhds ht)
  obtain ⟨b, hb, hbt⟩ := ((eventually_gt_atTop (0 : ℝ)).and hsmall).exists
  have hray : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  have hc : ContinuousOn (rayPotential params u theta) (Icc (0 : ℝ) b) :=
    ((hu.isSolution.potential_continuous hu.isAdmissible).comp hray).continuousOn
  have hmem : t ∈ Icc (rayPotential params u theta b) (rayPotential params u theta 0) :=
    ⟨hbt.le, by simpa only [rayPotential, zero_smul] using htA⟩
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc' hb.le hc hmem
  have hi := Function.invFunOn_pos (f := rayPotential params u theta) (s := Ici (0 : ℝ))
    (b := t) ⟨r, mem_Ici.mpr hr.1, heq⟩
  simpa only [inverseRadius, mem_Ici] using hi

theorem ground_inverseRadius_left {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 ≤ r) :
    inverseRadius params u theta (rayPotential params u theta r) = r := by
  change Function.invFunOn (fun s : ℝ => potential params u (s • theta.1))
    (Ici (0 : ℝ)) (potential params u (r • theta.1)) = r
  exact (ground_potential_strictAntiOn hu hN ha w theta).injOn.leftInvOn_invFunOn
    (mem_Ici.mpr hr)

theorem ground_inverseRadius_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {t : ℝ} (ht : 0 < t)
    (htA : t < potential params u 0) : 0 < inverseRadius params u theta t := by
  have hi := ground_inverseRadius_mem_and_right hu w theta ht htA.le
  by_contra hnot
  have hz : inverseRadius params u theta t = 0 := le_antisymm (le_of_not_gt hnot) hi.1
  have heq : potential params u 0 = t := by
    simpa only [hz, rayPotential, zero_smul] using hi.2
  exact (not_le_of_gt htA) heq.le

theorem ground_inverseRadius_lt_support {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {t : ℝ} (ht : compactLevel params < t)
    (htA : t < potential params u 0) : inverseRadius params u theta t < w.supportRadius := by
  have hb := ground_compact_boundary hu w hp2 theta
  have ht0 := (ground_compact_level_pos hu w hp2 theta).trans ht
  have hi := ground_inverseRadius_mem_and_right hu w theta ht0 htA.le
  apply lt_of_not_ge
  intro hRr
  have hval := (ground_potential_strictAntiOn hu hN ha w theta).antitoneOn
    (mem_Ici.mpr hb.1.le) (mem_Ici.mpr hi.1) hRr
  change rayPotential params u theta (inverseRadius params u theta t) ≤
    potential params u (w.supportRadius • theta.1) at hval
  rw [hi.2, hb.2] at hval
  exact (not_le_of_gt ht) hval

private theorem ground_ray_hasStrictDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) :
    HasStrictDerivAt (rayPotential params u theta) (deriv (rayPotential params u theta) r) r := by
  have hd : ∀ᶠ s : ℝ in 𝓝 r,
      HasDerivAt (rayPotential params u theta) (deriv (rayPotential params u theta) s) s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta
      (mem_Ioi.mp hs)).differentiableAt.hasDerivAt
  exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt hd
    (solution_potential_deriv_continuousAt hu.isSolution hu.isAdmissible hN ha w theta hr)

theorem ground_inverseRadius_hasStrictDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasStrictDerivAt (inverseRadius params u theta)
      (deriv (rayPotential params u theta) (inverseRadius params u theta t))⁻¹ t := by
  let r := inverseRadius params u theta t
  have hi := ground_inverseRadius_mem_and_right hu w theta ht htA.le
  have hr : 0 < r := ground_inverseRadius_pos hu w theta ht htA
  have hd := ground_ray_hasStrictDerivAt hu hN ha w theta hr
  have hn : deriv (rayPotential params u theta) r < 0 :=
    ground_potential_deriv_neg hu hN ha w theta hr
  have hleft : ∀ᶠ s : ℝ in 𝓝 r,
      inverseRadius params u theta (rayPotential params u theta s) = s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact ground_inverseRadius_left hu hN ha w theta (mem_Ioi.mp hs).le
  have h := hd.to_local_left_inverse hn.ne hleft
  have heq : rayPotential params u theta r = t := hi.2
  rwa [heq] at h

theorem ground_inverseRadius_strictAntiOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    StrictAntiOn (inverseRadius params u theta) (Ioc (0 : ℝ) (potential params u 0)) := by
  intro a ha' b hb hab
  have hia := ground_inverseRadius_mem_and_right hu w theta ha'.1 ha'.2
  have hib := ground_inverseRadius_mem_and_right hu w theta hb.1 hb.2
  by_contra hnot
  have horder : inverseRadius params u theta a ≤ inverseRadius params u theta b :=
    le_of_not_gt hnot
  have hval := (ground_potential_strictAntiOn hu hN ha w theta).antitoneOn
    (mem_Ici.mpr hia.1) (mem_Ici.mpr hib.1) horder
  change rayPotential params u theta (inverseRadius params u theta b) ≤
    rayPotential params u theta (inverseRadius params u theta a) at hval
  rw [hia.2, hib.2] at hval
  exact (not_le_of_gt hab) hval

theorem ground_inverseRadius_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    inverseRadius params u theta (potential params u 0) = 0 := by
  simpa only [rayPotential, zero_smul] using
    ground_inverseRadius_left hu hN ha w theta (r := 0) (le_refl 0)

theorem ground_inverseRadius_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (inverseRadius params u theta) (𝓝[<] potential params u 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro eps heps
  have heV : rayPotential params u theta eps < potential params u 0 :=
    ground_potential_center_gt hu hN ha w theta heps
  have hVe : 0 < rayPotential params u theta eps :=
    hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds heV).filter_mono nhdsWithin_le_nhds] with t ht hVt
  have htA : t < potential params u 0 := mem_Iio.mp ht
  have hi := ground_inverseRadius_mem_and_right hu w theta (hVe.trans hVt) htA.le
  have hr : inverseRadius params u theta t < eps := by
    apply lt_of_not_ge
    intro her
    have hval := (ground_potential_strictAntiOn hu hN ha w theta).antitoneOn
      (mem_Ici.mpr heps.le) (mem_Ici.mpr hi.1) her
    change rayPotential params u theta (inverseRadius params u theta t) ≤
      rayPotential params u theta eps at hval
    rw [hi.2] at hval
    exact (not_le_of_gt hVt) hval
  simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hi.1] using hr

theorem ground_inverseRadius_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    inverseRadius params u theta (compactLevel params) = w.supportRadius := by
  have hb := ground_compact_boundary hu w hp2 theta
  have hl := ground_inverseRadius_left hu hN ha w theta hb.1.le
  change inverseRadius params u theta (potential params u (w.supportRadius • theta.1)) =
    w.supportRadius at hl
  rwa [hb.2] at hl

theorem ground_inverseRadius_tendsto_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (inverseRadius params u theta) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro M
  let b : ℝ := max M 1
  have hb : 0 < b := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right M 1)
  have hVb : 0 < rayPotential params u theta b :=
    hu.isSolution.potential_pos hu.isAdmissible _
  have hAb : rayPotential params u theta b < potential params u 0 :=
    ground_potential_center_gt hu hN ha w theta hb
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hVb).filter_mono nhdsWithin_le_nhds] with t ht htb
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hi := ground_inverseRadius_mem_and_right hu w theta ht0 (htb.trans hAb).le
  have hbr : b < inverseRadius params u theta t := by
    apply lt_of_not_ge
    intro hrb
    have hval := (ground_potential_strictAntiOn hu hN ha w theta).antitoneOn
      (mem_Ici.mpr hi.1) (mem_Ici.mpr hb.le) hrb
    change rayPotential params u theta b ≤
      rayPotential params u theta (inverseRadius params u theta t) at hval
    rw [hi.2] at hval
    exact (not_le_of_gt htb) hval
  exact (le_max_left M 1).trans hbr.le

theorem ground_inverseRadius_tendsto_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    Tendsto (inverseRadius params u theta) (𝓝[>] compactLevel params) (𝓝 w.supportRadius) := by
  have hd := ground_inverseRadius_hasStrictDerivAt hu hN ha w theta
    (ground_compact_level_pos hu w hp2 theta)
    (ground_compact_center_gt_level hu hN ha w hp2 theta)
  simpa only [ground_inverseRadius_compact_boundary hu hN ha w hp2 theta] using
    hd.hasDerivAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end TfcTf000.NewtonInverseRadius
end
