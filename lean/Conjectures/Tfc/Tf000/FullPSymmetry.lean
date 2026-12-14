import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf000.FixedCostInteraction
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# The literal nonnegative full-P minimizer class and its symmetry

Claim TfcTf000-F029, additive literal-source continuation. The source statement
quantifies over nonnegative nonzero L2/Lq profiles minimizing on the FULL
REAL own-P manifold; its equation is not a premise. The structure below
records exactly those hypotheses at the original admissible parameters.

All strict-polarization, restoration, bounded-L2 transform and measurable
reflection/radial geometry proofs are reused from frozen modules. These
new wrappers supply their actual broader minimizer premises. No solution,
origin bound, density L1, support or H1 assumption is added. The explicit
equimeasurable symmetric-rearrangement interface is a separate consumer.
Root owns promotion and all actual formal checks; author code is not review.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Classical Topology

namespace TfcTf000.FullP

open HalfspacePolarization PolarizationOrbit PolarizationTransform
  GroundPolarization ReflectionCenter ReflectionDirection BallRadial
  OriginalSymmetry RadialBoundary

/-- The exact original nonnegative full-real own-P minimizer hypotheses.
There is no equation or comparison restricted to nonnegative profiles. -/
structure Minimizer (params : Parameters) (u : Profile params.N) : Prop where
  parameters : params.IsAdmissible
  nonnegative : NonnegativeAE u
  competitor : IsPohozaevCompetitor params u
  minimizes : ∀ v : Profile params.N, IsPohozaevCompetitor params v →
    energy params u ≤ energy params v

theorem minimizer_of_ground {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) : Minimizer params u :=
  ⟨hu.isAdmissible, hu.isSolution.2.1, hu.isPohozaevCompetitor,
    fun v hv => hu.minimizes v hv⟩

theorem Minimizer.congr_ae {params : Parameters} {u v : Profile params.N}
    (hu : Minimizer params u) (h : u =ᵐ[lebesgue params.N] v) :
    Minimizer params v := by
  refine ⟨hu.parameters, (nonnegativeAE_congr_ae h).mp hu.nonnegative,
    (isPohozaevCompetitor_congr_ae h).mp hu.competitor, ?_⟩
  intro w hw
  rw [← energy_congr_ae h]
  exact hu.minimizes w hw

theorem Minimizer.translate {params : Parameters} {u : Profile params.N}
    (hu : Minimizer params u) (a : Space params.N) :
    Minimizer params (TfcTf000.translate a u) := by
  refine ⟨hu.parameters, (nonnegativeAE_translate_iff a u).mpr hu.nonnegative,
    (isPohozaevCompetitor_translate_iff params a u).mpr hu.competitor, ?_⟩
  intro v hv
  have h := hu.minimizes (TfcTf000.translate (-a) v)
    ((isPohozaevCompetitor_translate_iff params (-a) v).mpr hv)
  rw [energy_translate] at h
  rw [energy_translate]
  exact h

theorem interaction_polarize_le {params : Parameters} {u : Profile params.N}
    (hu : Minimizer params u) {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    interaction params (polarize n t u) ≤ interaction params u :=
  hu.competitor.interaction_le_of_localEnergy_eq hu.parameters hu.minimizes
    (polarize_admissible hu.competitor.1 n t)
    (polarize_nonzero hu.competitor.1 hu.competitor.2.1 hn t)
    (localEnergy_polarize hu.competitor.1 hu.parameters.q_pos hn t)

theorem interaction_polarize_eq {params : Parameters} {u : Profile params.N}
    (hu : Minimizer params u) {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    interaction params (polarize n t u) = interaction params u := by
  have hp := hu.parameters
  have had := hu.competitor.1
  have hi : Integrable (pairIntegrand params (absPow params.p u))
      ((lebesgue params.N).prod (lebesgue params.N)) := had.coulomb_integrable hp
  have hpoli := polarized_density_integrable had hp hu.nonnegative n t
  have hinc := integral_polarize_ge hp hn t hi hpoli
  have hbridge := interaction_polarize_eq_density_integral had hp hu.nonnegative n t
  have hless : interaction params u ≤ interaction params (polarize n t u) := by
    rw [had.interaction_eq_coulomb hp, hbridge]
    exact hinc
  exact le_antisymm (interaction_polarize_le hu hn t) hless

theorem density_oneSidedOrder {params : Parameters} {u : Profile params.N}
    (hu : Minimizer params u) {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    OneSidedOrder (reflection n t) (side n t) (absPow params.p u) := by
  have hp := hu.parameters
  have had := hu.competitor.1
  have hi : Integrable (pairIntegrand params (absPow params.p u))
      ((lebesgue params.N).prod (lebesgue params.N)) := had.coulomb_integrable hp
  have hpoli := polarized_density_integrable had hp hu.nonnegative n t
  have heq : (∫ z, pairIntegrand params (polarize n t (absPow params.p u)) z
        ∂((lebesgue params.N).prod (lebesgue params.N))) =
      ∫ z, pairIntegrand params (absPow params.p u) z
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
    exact (interaction_polarize_eq_density_integral had hp hu.nonnegative n t).symm.trans
      ((interaction_polarize_eq hu hn t).trans (had.interaction_eq_coulomb hp))
  exact oneSidedOrder_of_integral_eq hp hn t hi hpoli heq

theorem bounded_oneSidedOrder {params : Parameters} {u : Profile params.N}
    (hu : Minimizer params u) {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    OneSidedOrder (reflection n t) (side n t) (boundedProfile u) :=
  (oneSidedOrder_boundedProfile_iff_absPow hu.parameters.p_pos hu.nonnegative
      (reflection n t) (side n t) (reflection_measurePreserving n t)).mpr
    (density_oneSidedOrder hu hn t)

theorem exists_center_and_inward_order {params : Parameters}
    {u : Profile params.N} (hu : Minimizer params u) :
    ∃ a : Space params.N,
      (∀ n : Space params.N, ‖n‖ = 1 → boundedProfile u =ᵐ[lebesgue params.N]
        boundedProfile u ∘ reflection n ⟪n, a⟫_ℝ) ∧
      (∀ n : Space params.N, ‖n‖ = 1 → ∀ t : ℝ, ⟪n, a⟫_ℝ < t →
        ∀ᵐ x ∂lebesgue params.N, x ∈ side n t →
          boundedProfile u x ≤ boundedProfile u (reflection n t x)) := by
  have hi := boundedProfile_integrable hu.competitor.1
  have hpos := boundedProfile_integral_pos hu.competitor.1 hu.competitor.2.1
  obtain ⟨a, ha⟩ := exists_common_reflection_center hi hpos
    (fun _ hn t => bounded_oneSidedOrder hu hn t)
  exact ⟨a, ha, fun n hn t ht => inward_order_of_centered_reflection hi
    (boundedProfile_nonnegative u) hpos hn ht (ha n hn)
    (bounded_oneSidedOrder hu hn t)⟩

theorem radial_transform {params : Parameters} {u : Profile params.N}
    (hu : Minimizer params u) :
    ∃ a : Space params.N, ∃ f : ℝ → ℝ,
      AntitoneOn f (Ioi 0) ∧ (∀ r : ℝ, 0 ≤ f r ∧ f r ≤ 1) ∧
      boundedProfile u =ᵐ[lebesgue params.N] fun x => f ‖x - a‖ := by
  obtain ⟨a, hcenter, hinward⟩ := exists_center_and_inward_order hu
  have hN : 1 ≤ params.N := hu.parameters.1
  let i : Fin params.N := ⟨0, by omega⟩
  let e : Space params.N := axis i
  have he : ‖e‖ = 1 := axis_norm i
  have hi := boundedProfile_integrable hu.competitor.1
  have hb : ∀ᵐ x ∂lebesgue params.N,
      0 ≤ boundedProfile u x ∧ boundedProfile u x ≤ 1 :=
    Eventually.of_forall fun x =>
      ⟨(boundedProfile_bounds u x).1, (boundedProfile_bounds u x).2.le⟩
  exact ⟨a, radialLimit (boundedProfile u) a e,
    radialLimit_antitoneOn hi hb a he (hinward e he),
    radialLimit_bounds hi hb a e, ae_eq_radialLimit hi a he hcenter⟩

theorem translated_weak_radial {params : Parameters} {u : Profile params.N}
    (hu : Minimizer params u) :
    ∃ a : Space params.N, ∃ f : ℝ → ℝ,
      AntitoneOn f (Ioi 0) ∧ (∀ r : ℝ, 0 < r → 0 ≤ f r) ∧
      u =ᵐ[lebesgue params.N] fun x => f ‖x - a‖ := by
  obtain ⟨a, g, hanti, hb, hae⟩ := radial_transform hu
  have hlt : ∀ r : ℝ, 0 < r → g r < 1 := fun _ hr =>
    positive_radial_transform_lt_one hu.parameters.1 a hanti
      (fun x => (boundedProfile_bounds u x).2) hae hr
  let f : ℝ → ℝ := scalarInverse ∘ g
  have hfanti : AntitoneOn f (Ioi 0) := by
    intro r hr s hs hrs
    exact scalarInverse_mono_below_one (hlt s hs) (hlt r hr) (hanti hr hs hrs)
  have hfnonneg : ∀ r : ℝ, 0 < r → 0 ≤ f r :=
    fun _ _ => scalarInverse_nonneg _
  have hfAE : u =ᵐ[lebesgue params.N] fun x => f ‖x - a‖ := by
    filter_upwards [hae, hu.nonnegative] with x hx hxnonneg
    change u x = scalarInverse (g ‖x - a‖)
    rw [← hx]
    exact (scalarInverse_boundedScalar hxnonneg).symm
  exact ⟨a, f, hfanti, hfnonneg, hfAE⟩

theorem has_translated_weakRadialWitness {params : Parameters}
    {u : Profile params.N} (hu : Minimizer params u) :
    ∃ v : Profile params.N, Minimizer params v ∧ TranslationEquivalent u v ∧
      Nonempty (WeakRadialWitness v) := by
  obtain ⟨a, f, hanti, hnonneg, hae⟩ := translated_weak_radial hu
  have hmp : MeasurePreserving (fun x : Space params.N => x + a)
      (lebesgue params.N) (lebesgue params.N) := by
    unfold lebesgue
    exact measurePreserving_add_right volume a
  have hshift : TfcTf000.translate (-a) u =ᵐ[lebesgue params.N] fun x => f ‖x‖ := by
    have h := hmp.quasiMeasurePreserving.ae hae
    filter_upwards [h] with x hx
    simpa only [TfcTf000.translate, sub_neg_eq_add, add_sub_cancel_right] using hx
  have hw : Nonempty (WeakRadialWitness (TfcTf000.translate (-a) u)) :=
    ⟨{ radial := f, antitone := hanti, nonnegative := hnonneg, ae_eq := hshift }⟩
  refine ⟨TfcTf000.translate (-a) u, hu.translate (-a), ?_, hw⟩
  refine ⟨a, Eventually.of_forall ?_⟩
  intro x
  simp [TfcTf000.translate]

end TfcTf000.FullP
