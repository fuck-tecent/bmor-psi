import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic
import Conjectures.Tfc.Tf000.BallRadial
import Conjectures.Tfc.Tf008.Pack02
import Conjectures.Tfc.Tf008.Pack14

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual concentric-ball errors and radial phase convergence

F040, strict shape-proof Section 2. For any positive real exponent the
literal Lq integral error of two concentric ball indicators equals their
absolute volume difference. This is proved from their nested indicators
and genuine finite-volume integrals, without a supplied symmetric-
difference formula. The normalized ground's derived radial threshold ball
therefore has actual L2 and Lq error from the volume-one ball tending to
zero. Plateaus, empty thresholds and N=1 remain included.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace TfcTf000.AlphaZero
open RadialBoundary

private theorem ballIndicator_integral (N : ℕ) (R : ℝ) :
    (∫ x, TfcTf000.ballIndicator N R x ∂lebesgue N) =
      (lebesgue N).real (Metric.ball (0 : Space N) R) := by
  unfold TfcTf000.ballIndicator
  rw [integral_indicator_const (1 : ℝ) measurableSet_ball, smul_eq_mul, mul_one]

theorem ballIndicator_localLq {N : ℕ} {q R : ℝ} (hq : 0 < q) :
    localLq q (TfcTf000.ballIndicator N R) = (lebesgue N).real (Metric.ball (0 : Space N) R) := by
  calc
    _ = ∫ x, TfcTf000.ballIndicator N R x ∂lebesgue N := by
      unfold localLq
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ Metric.ball (0 : Space N) R
        · simp only [absPow, TfcTf000.ballIndicator, indicator_of_mem hx, abs_one, Real.one_rpow]
        · simp only [absPow, TfcTf000.ballIndicator, indicator_of_notMem hx, abs_zero, Real.zero_rpow hq.ne']
    _ = _ := ballIndicator_integral N R

theorem ballIndicator_massL2 (N : ℕ) (R : ℝ) :
    massL2 (TfcTf000.ballIndicator N R) = (lebesgue N).real (Metric.ball (0 : Space N) R) := by
  simpa only [localLq, absPow, Real.rpow_two, massL2] using
    (ballIndicator_localLq (N := N) (R := R) (by norm_num : (0 : ℝ) < 2))

private theorem nested_ball_error {N : ℕ} {q R r : ℝ} (hq : 0 < q) (hRr : R ≤ r) :
    localLq q (TfcTf000.ballIndicator N R - TfcTf000.ballIndicator N r) =
      (lebesgue N).real (Metric.ball (0 : Space N) r) -
        (lebesgue N).real (Metric.ball (0 : Space N) R) := by
  have hIR : Integrable (TfcTf000.ballIndicator N R) (lebesgue N) :=
    memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 R)
  have hIr : Integrable (TfcTf000.ballIndicator N r) (lebesgue N) :=
    memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 r)
  have hpoint : absPow q (TfcTf000.ballIndicator N R - TfcTf000.ballIndicator N r) =
      TfcTf000.ballIndicator N r - TfcTf000.ballIndicator N R := by
    funext x
    by_cases hxR : x ∈ Metric.ball (0 : Space N) R
    · have hxr := Metric.ball_subset_ball hRr hxR
      simp only [absPow, Pi.sub_apply, TfcTf000.ballIndicator, indicator_of_mem hxR,
        indicator_of_mem hxr, sub_self, abs_zero, Real.zero_rpow hq.ne']
    · by_cases hxr : x ∈ Metric.ball (0 : Space N) r
      · simp only [absPow, Pi.sub_apply, TfcTf000.ballIndicator, indicator_of_notMem hxR,
          indicator_of_mem hxr, zero_sub, abs_neg, abs_one, Real.one_rpow, sub_zero]
      · simp only [absPow, Pi.sub_apply, TfcTf000.ballIndicator, indicator_of_notMem hxR,
          indicator_of_notMem hxr, sub_self, abs_zero, Real.zero_rpow hq.ne']
  unfold localLq
  rw [hpoint]
  change (∫ x, TfcTf000.ballIndicator N r x - TfcTf000.ballIndicator N R x ∂lebesgue N) = _
  rw [integral_sub hIr hIR, ballIndicator_integral, ballIndicator_integral]

theorem ballIndicator_difference_localLq {N : ℕ} {q R r : ℝ} (hq : 0 < q) :
    localLq q (TfcTf000.ballIndicator N R - TfcTf000.ballIndicator N r) =
      |(lebesgue N).real (Metric.ball (0 : Space N) R) -
        (lebesgue N).real (Metric.ball (0 : Space N) r)| := by
  by_cases hRr : R ≤ r
  · have hE := nested_ball_error (N := N) hq hRr
    have hV : (lebesgue N).real (Metric.ball (0 : Space N) R) ≤
        (lebesgue N).real (Metric.ball (0 : Space N) r) := by
      have hnonneg := localLq_nonneg q (TfcTf000.ballIndicator N R - TfcTf000.ballIndicator N r)
      rw [hE] at hnonneg
      linarith
    rw [hE, abs_of_nonpos (sub_nonpos.mpr hV)]
    ring
  · have hrR : r ≤ R := (lt_of_not_ge hRr).le
    have hreverse : localLq q (TfcTf000.ballIndicator N R - TfcTf000.ballIndicator N r) =
        localLq q (TfcTf000.ballIndicator N r - TfcTf000.ballIndicator N R) := by
      unfold localLq absPow
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [Pi.sub_apply, abs_sub_comm]
    have hE := nested_ball_error (N := N) hq hrR
    have hV : (lebesgue N).real (Metric.ball (0 : Space N) r) ≤
        (lebesgue N).real (Metric.ball (0 : Space N) R) := by
      have hnonneg := localLq_nonneg q (TfcTf000.ballIndicator N r - TfcTf000.ballIndicator N R)
      rw [hE] at hnonneg
      linarith
    rw [hreverse, hE, abs_of_nonneg (sub_nonneg.mpr hV)]

/-- Actual normalized original radial grounds supply the phase ball. -/
theorem ground_phase_ball_error_identity {params : Parameters} {u : Profile params.N}
    (wu : WeakRadialWitness u) (hu : IsGroundState params u) {r : ℝ} (hr : 0 < r) :
    localLq r (phaseProfile (normalizedProfile params u) - ballTrial params.N) =
      |massL2 (phaseProfile (normalizedProfile params u)) - 1| := by
  obtain ⟨R, hR, hphase⟩ := ground_normalized_phase_exists_ball wu hu
  have hdiff : phaseProfile (normalizedProfile params u) - ballTrial params.N =ᵐ[lebesgue params.N]
      TfcTf000.ballIndicator params.N R - TfcTf000.ballIndicator params.N (unitRadius params.N) := by
    filter_upwards [hphase] with x hx
    change phaseProfile (normalizedProfile params u) x - ballTrial params.N x =
      TfcTf000.ballIndicator params.N R x - TfcTf000.ballIndicator params.N (unitRadius params.N) x
    rw [hx]
    rfl
  have hmass := massL2_congr_ae hphase
  rw [ballIndicator_massL2] at hmass
  rw [localLq_congr_ae hdiff r, ballIndicator_difference_localLq hr]
  change |(lebesgue params.N).real (Metric.ball (0 : Space params.N) R) -
    (lebesgue params.N).real (volumeOneBall params.N)| = _
  rw [volumeOneBall_real hu.isAdmissible.1, ← hmass]

/-- Both L2 and Lq phase-to-ball errors follow from the actual volume limit.
Only the genuine centered weak witness is added to the original family. -/
theorem ground_phase_ball_localLq_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i))
    (hw : ∀ᶠ i in l, Nonempty (WeakRadialWitness (u i))) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => localLq r (phaseProfile (N := N)
      ((normalizedProfile (zeroParameters N p q (alpha i)) (u i) : Profile N)) - ballTrial N)) l (𝓝 (0 : ℝ)) := by
  have hmass := ground_normalized_phase_mass_tendsto hN hp hq ha hpos hu
  have hmassN : Tendsto (fun i => massL2 (N := N) (phaseProfile (N := N)
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (1 : ℝ)) := by
    apply hmass.congr'
    exact Eventually.of_forall fun i => by rfl
  have habs : Tendsto (fun i => |massL2 (phaseProfile (N := N)
      ((normalizedProfile (zeroParameters N p q (alpha i)) (u i) : Profile N))) - 1|) l (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, abs_zero] using (hmassN.sub_const 1).abs
  apply habs.congr'
  filter_upwards [hu, hw] with i hui hwi
  obtain ⟨wui⟩ := hwi
  exact (ground_phase_ball_error_identity wui hui hr).symm

theorem ground_phase_ball_massL2_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i))
    (hw : ∀ᶠ i in l, Nonempty (WeakRadialWitness (u i))) :
    Tendsto (fun i => massL2 (phaseProfile (N := N)
      ((normalizedProfile (zeroParameters N p q (alpha i)) (u i) : Profile N)) - ballTrial N)) l (𝓝 (0 : ℝ)) := by
  simpa only [localLq, absPow, Real.rpow_two, massL2] using
    ground_phase_ball_localLq_tendsto hN hp hq ha hpos hu hw (by norm_num : (0 : ℝ) < 2)

end TfcTf000.AlphaZero
end S01

section S02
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
  field_simp [(sub_pos.mpr hNr).ne'] <;> ring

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
  exact (((measurable_const : Measurable (fun _ : ℝ => r)).max measurable_id).pow_const
    (2 - (N : ℝ))).div_const ((N : ℝ) - 2)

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
end S02

section S03
/-!
# Original p=2 grounds supply the actual height hypotheses

Continuous compact support, full radiality, strict radial decrease and
positive-level nullness are derived for the original canonical density.
The chosen weak witness's value at radius zero remains unconstrained.
This pays the original-input side of DYY Lemma 2.1; interaction convexity
along the interpolated ball layers is a separate unproved dependency.
-/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace TfcTf000.P2Mass

open HalfspacePolarization PolarizationOrbit OriginalPositiveInverse RadialBoundary

theorem original_potential_same_norm {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (w : WeakRadialWitness u)
    {x y : Space params.N} (hxy : ‖x‖ = ‖y‖) :
    potential params u x = potential params u y := by
  by_cases heq : x = y
  · rw [heq]
  obtain ⟨n, hn, hswap⟩ := BallRadial.exists_reflection_of_same_center_norm
    (a := (0 : Space params.N)) heq (by simpa only [sub_zero] using hxy)
  simp only [inner_zero_right] at hswap
  have hcenter := (original_density_reflection_inputs hu hp w hn zero_lt_one).1
  let f : Profile params.N := fun z =>
    rieszKernel params.N params.alpha (x - z) * absPow params.p u z
  calc
    potential params u x = ∫ z, f (reflection n 0 z) ∂lebesgue params.N :=
      ((reflection_measurePreserving n 0).integral_comp
        (reflection_measurableEmbedding n 0) f).symm
    _ = ∫ z, rieszKernel params.N params.alpha (reflection n 0 x - z) *
        absPow params.p u z ∂lebesgue params.N := by
      apply integral_congr_ae
      filter_upwards [hcenter] with z hz
      change absPow params.p u z = absPow params.p u (reflection n 0 z) at hz
      dsimp [f]
      rw [← kernel_reflection_left, ← hz]
    _ = potential params u y := by rw [hswap]; rfl

theorem quadraticGroundRepresentative_nonnegative {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (x : Space params.N) :
    0 ≤ quadraticGroundRepresentative (params := params) w x := by
  classical
  unfold quadraticGroundRepresentative
  by_cases hx : x ∈ Metric.ball (0 : Space params.N) w.supportRadius
  · rw [indicator_of_mem hx]
    exact Real.rpow_nonneg (le_max_right _ _) _
  · rw [indicator_of_notMem hx]

theorem quadraticGroundRepresentative_same_norm {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (w : WeakRadialWitness u) {x y : Space params.N} (hxy : ‖x‖ = ‖y‖) :
    quadraticGroundRepresentative (params := params) w x =
      quadraticGroundRepresentative (params := params) w y := by
  classical
  have hpot := original_potential_same_norm hu.isSolution hu.isAdmissible w hxy
  unfold quadraticGroundRepresentative
  have hball : (x ∈ Metric.ball (0 : Space params.N) w.supportRadius) ↔
      y ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
    simp only [Metric.mem_ball, dist_zero_right, hxy]
  by_cases hx : x ∈ Metric.ball (0 : Space params.N) w.supportRadius
  · rw [indicator_of_mem hx, indicator_of_mem (hball.mp hx), hpot]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun hy => hx (hball.mpr hy))]

def canonicalDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) : Profile params.N :=
  normalizedDensity (quadraticGroundRepresentative (params := params) w)

def canonicalRadialDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (theta : Space params.N) (r : ℝ) : ℝ :=
  canonicalDensity (params := params) w (r • theta)

theorem canonicalDensity_domain {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u) :
    DensityDomain params (canonicalDensity (params := params) w) := by
  have hae := (ground_canonical_p_eq_two w hu hp2).1
  exact ground_normalizedDensity_domain ((isGroundState_congr_ae hae).mp hu)

theorem canonicalDensity_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u) :
    Continuous (canonicalDensity (params := params) w) := by
  have hc := (ground_canonical_p_eq_two w hu hp2).2.1
  unfold canonicalDensity normalizedDensity
  exact continuous_const.mul (hc.abs.pow 2)

theorem canonicalDensity_nonnegative {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u)
    (x : Space params.N) : 0 ≤ canonicalDensity (params := params) w x := by
  unfold canonicalDensity normalizedDensity
  exact mul_nonneg (inv_nonneg.mpr (massL2_nonneg _)) (sq_nonneg _)

theorem canonicalDensity_radial {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (x : Space params.N) :
    canonicalDensity (params := params) w x =
      canonicalRadialDensity (params := params) w theta ‖x‖ := by
  have hnorm : ‖‖x‖ • theta‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), htheta, mul_one]
  unfold canonicalRadialDensity canonicalDensity normalizedDensity
  rw [quadraticGroundRepresentative_same_norm hu hp2 w hnorm.symm]

theorem canonicalRadialDensity_zero_outside {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) {r : ℝ}
    (hR : 0 < w.supportRadius) (hr : w.supportRadius ≤ r) :
    canonicalRadialDensity (params := params) w theta r = 0 := by
  have hr0 := hR.le.trans hr
  have hnorm : ‖r • theta‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, htheta, mul_one]
  have hnot : r • theta ∉ Metric.ball (0 : Space params.N) w.supportRadius := by
    simpa only [Metric.mem_ball, dist_zero_right, hnorm] using not_lt.mpr hr
  simp only [canonicalRadialDensity, canonicalDensity, normalizedDensity,
    quadraticGroundRepresentative, indicator_of_notMem hnot, abs_zero, pow_two,
    zero_mul, mul_zero]

/-- Strict decrease includes the zero-trace support boundary and the
continuous center, using the actual original potential comparison. -/
theorem canonicalRadialDensity_strictAntiOn {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (w : WeakRadialWitness u) {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    StrictAntiOn (canonicalRadialDensity (params := params) w theta)
      (Icc 0 w.supportRadius) := by
  have hcanonical := ground_canonical_p_eq_two w hu hp2
  let v := quadraticGroundRepresentative (params := params) w
  have hvground : IsGroundState params v := (isGroundState_congr_ae hcanonical.1).mp hu
  have hA := hvground.isPohozaevCompetitor.1.massL2_pos hvground.isPohozaevCompetitor.2.1
  have hR := (ground_support_p_eq_two w hu hp2).1
  intro a ha b hb hab
  have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖r • theta‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, htheta, mul_one]
  have hapos : 0 < v (a • theta) :=
    (hcanonical.2.2.1 _).mpr (by rw [hnorm a ha.1]; exact hab.trans_le hb.2)
  have hbnonneg := quadraticGroundRepresentative_nonnegative w (b • theta)
  have haltn : v (b • theta) < v (a • theta) := by
    by_cases hbR : b = w.supportRadius
    · have hnot : b • theta ∉ Metric.ball (0 : Space params.N) w.supportRadius := by
        simpa only [Metric.mem_ball, dist_zero_right, hnorm b hb.1] using
          (not_lt.mpr (show w.supportRadius ≤ b from hbR.ge))
      change quadraticGroundRepresentative (params := params) w (b • theta) < _
      rw [quadraticGroundRepresentative, indicator_of_notMem hnot]
      exact hapos
    · have hbRlt : b < w.supportRadius := lt_of_le_of_ne hb.2 hbR
      have hva := hcanonical.2.2.2 (a • theta) (by rw [hnorm a ha.1]; exact hab.trans hbRlt)
      have hvb := hcanonical.2.2.2 (b • theta) (by rw [hnorm b hb.1]; exact hbRlt)
      have hpot := ground_potential_strictAntiOn_general hu w htheta ha.1 hb.1 hab
      have hmono := boundary_strictMonoOn_le_two hp2.le hu.isAdmissible.q_gt_p
      by_contra hnot
      have hbound := hmono.monotoneOn hapos.le hbnonneg (le_of_not_gt hnot)
      rw [hva, hvb] at hbound
      exact (not_le_of_gt hpot) hbound
  have hsq : |v (b • theta)| ^ 2 < |v (a • theta)| ^ 2 := by
    rw [abs_of_nonneg hbnonneg, abs_of_pos hapos]
    exact (sq_lt_sq₀ hbnonneg hapos.le).2 haltn
  exact mul_lt_mul_of_pos_left hsq (inv_pos.mpr hA)

theorem canonicalDensity_peak_and_null_levels {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (w : WeakRadialWitness u) :
    (∀ x, canonicalDensity (params := params) w x ≤ canonicalDensity (params := params) w 0) ∧
      NullPositiveLevels (canonicalDensity (params := params) w) := by
  let i : Fin params.N := ⟨0, hu.isAdmissible.N_pos⟩
  let theta := ReflectionCenter.axis i
  have htheta : ‖theta‖ = 1 := ReflectionCenter.axis_norm i
  have hR := (ground_support_p_eq_two w hu hp2).1
  have hanti := canonicalRadialDensity_strictAntiOn hu hp2 w htheta
  have hrep := canonicalDensity_radial hu hp2 w htheta
  have hzero : canonicalRadialDensity (params := params) w theta 0 =
      canonicalDensity (params := params) w 0 := by simp [canonicalRadialDensity]
  refine ⟨?_, nullPositiveLevels_of_strict_radial hR hanti
    (fun r hr => canonicalRadialDensity_zero_outside w htheta hR hr) hrep⟩
  intro x
  rw [hrep x, ← hzero]
  by_cases hx : ‖x‖ ≤ w.supportRadius
  · exact hanti.antitoneOn ⟨le_rfl, hR.le⟩ ⟨norm_nonneg x, hx⟩ (norm_nonneg x)
  · rw [canonicalRadialDensity_zero_outside w htheta hR (le_of_not_ge hx)]
    rw [hzero]
    exact canonicalDensity_nonnegative hu hp2 w 0

/-- Every radial original p=2 ground supplies all analytic inputs used by
the actual clipped-mass inverse and layer reconstruction, with no profile
height or level-nullness hypothesis imposed on the original ground. -/
theorem original_ground_height_inputs {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (w : WeakRadialWitness u) :
    DensityDomain params (canonicalDensity (params := params) w) ∧
      Continuous (canonicalDensity (params := params) w) ∧
      (∀ x, 0 ≤ canonicalDensity (params := params) w x) ∧
      (∀ x, canonicalDensity (params := params) w x ≤ canonicalDensity (params := params) w 0) ∧
      NullPositiveLevels (canonicalDensity (params := params) w) := by
  obtain ⟨hpeak, hnull⟩ := canonicalDensity_peak_and_null_levels hu hp2 w
  exact ⟨canonicalDensity_domain hu hp2 w, canonicalDensity_continuous hu hp2 w,
    canonicalDensity_nonnegative hu hp2 w, hpeak, hnull⟩

end TfcTf000.P2Mass
end S03
