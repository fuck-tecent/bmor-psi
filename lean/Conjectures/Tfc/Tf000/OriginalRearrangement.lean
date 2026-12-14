import Conjectures.Tfc.Tf000.FullPSymmetry
import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# The standard symmetric decreasing rearrangement at the original source scope

Claim TfcTf000-F029. The criterion below records the standard rearrangement
content on nonnegative measurable AE classes with finite positive
superlevels: a centered nonnegative profile, decreasing at every positive
radius, and equality of every positive-superlevel measure. The centered
profile is pointwise radial away from the null origin. No finite bound on
the original function or on its positive-radius limit at zero is imposed.

AE uniqueness of this full criterion is proved using nested centered
radial superlevel sets, finite-measure equality and positive rational
thresholds. The choice operator therefore identifies the usual unique
rearrangement AE class wherever its criterion is inhabited. Its actual
inhabitant is constructed for every original nonnegative full-P minimizer,
without using the equation. Full image-measure equality, including the
zero level, is proved from actual translation and is not inferred merely
from positive-superlevel equimeasurability.

Root owns promotion and actual formal checks. This is an author candidate.
-/

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical Topology

namespace TfcTf000.OriginalRearrangement

open FullP RadialBoundary PolarizationTransform

/-- The standard symmetric decreasing rearrangement criterion, interpreted
in the AE quotient. Radiality is pointwise off the null origin; the origin
may be assigned any nonnegative real value. Positive superlevels are the
source's exact vanishing-at-infinity and equimeasurability interface. -/
structure IsSymmetricDecreasingRearrangement {N : ℕ} (u v : Profile N) : Prop where
  source_measurable : AEMeasurable u (lebesgue N)
  source_nonnegative : NonnegativeAE u
  source_positive_superlevels_finite : ∀ t : ℝ, 0 < t →
    lebesgue N {x | t < u x} < ∞
  target_measurable : AEMeasurable v (lebesgue N)
  target_nonnegative : ∀ x, 0 ≤ v x
  target_radial : ∃ f : ℝ → ℝ, AntitoneOn f (Ioi 0) ∧
    (∀ r : ℝ, 0 < r → 0 ≤ f r) ∧
    (∀ x : Space N, x ≠ 0 → v x = f ‖x‖)
  superlevel_measure : ∀ t : ℝ, 0 < t →
    lebesgue N {x | t < v x} = lebesgue N {x | t < u x}

/-- A pure centered radial representative with a harmless zero-origin value.
The positive-radius profile may be unbounded as r tends to zero. -/
def radialRepresentative {N : ℕ} (f : ℝ → ℝ) (x : Space N) : ℝ := by
  classical
  exact if x = 0 then 0 else f ‖x‖

theorem radialRepresentative_nonnegative {N : ℕ} {f : ℝ → ℝ}
    (hf : ∀ r : ℝ, 0 < r → 0 ≤ f r) (x : Space N) :
    0 ≤ radialRepresentative f x := by
  classical
  by_cases hx : x = 0
  · simp [radialRepresentative, hx]
  · simpa only [radialRepresentative, if_neg hx] using hf ‖x‖ (norm_pos_iff.mpr hx)

theorem weakRadialWitness_ae_radialRepresentative {N : ℕ} (hN : 1 ≤ N)
    {u : Profile N} (w : WeakRadialWitness u) :
    u =ᵐ[lebesgue N] radialRepresentative w.radial := by
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  filter_upwards [w.ae_eq, hne] with x hx hxne
  simpa only [radialRepresentative, if_neg hxne] using hx

theorem positive_superlevel_finite {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hnn : NonnegativeAE u)
    {t : ℝ} (ht : 0 < t) : lebesgue params.N {x | t < u x} < ∞ := by
  have hscalar : 0 < boundedScalar t := by
    unfold boundedScalar
    exact div_pos (sq_pos_of_pos ht) (by positivity)
  rw [← boundedProfile_superlevel_measure_eq hnn ht.le]
  exact boundedProfile_positive_superlevel_finite hu hscalar

theorem identDistrib_translate {N : ℕ} {v : Profile N}
    (hv : AEMeasurable v (lebesgue N)) (a : Space N) :
    IdentDistrib (TfcTf000.translate a v) v (lebesgue N) (lebesgue N) := by
  have hmp := measurePreserving_translate a
  have hvmap : AEMeasurable v
      (Measure.map (fun x : Space N => x - a) (lebesgue N)) := by
    rw [hmp.map_eq]
    exact hv
  refine ⟨hv.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving, hv, ?_⟩
  change Measure.map (v ∘ (fun x : Space N => x - a)) (lebesgue N) =
    Measure.map v (lebesgue N)
  rw [← AEMeasurable.map_map_of_aemeasurable hvmap hmp.measurable.aemeasurable,
    hmp.map_eq]

theorem identDistrib_of_ae_translation {N : ℕ} {u v : Profile N}
    (hu : AEMeasurable u (lebesgue N)) (hv : AEMeasurable v (lebesgue N))
    (a : Space N) (h : u =ᵐ[lebesgue N] TfcTf000.translate a v) :
    IdentDistrib u v (lebesgue N) (lebesgue N) :=
  (IdentDistrib.of_ae_eq hu h).trans (identDistrib_translate hv a)

theorem fullP_minimizer_has_rearrangement {params : Parameters}
    {u : Profile params.N} (hu : Minimizer params u) :
    ∃ a : Space params.N, ∃ v : Profile params.N,
      Minimizer params v ∧ IsSymmetricDecreasingRearrangement u v ∧
      u =ᵐ[lebesgue params.N] TfcTf000.translate a v := by
  obtain ⟨v, hv, htrans, hw⟩ := has_translated_weakRadialWitness hu
  obtain ⟨w⟩ := hw
  obtain ⟨a, ha⟩ := htrans
  let vstar : Profile params.N := radialRepresentative w.radial
  have hwstar : v =ᵐ[lebesgue params.N] vstar :=
    weakRadialWitness_ae_radialRepresentative hu.parameters.1 w
  have hvstar : Minimizer params vstar := hv.congr_ae hwstar
  have hut : u =ᵐ[lebesgue params.N] TfcTf000.translate a vstar :=
    ha.trans (translate_ae_eq a hwstar)
  have hum : AEMeasurable u (lebesgue params.N) :=
    hu.competitor.1.1.aestronglyMeasurable.aemeasurable
  have hvm : AEMeasurable vstar (lebesgue params.N) :=
    hvstar.competitor.1.1.aestronglyMeasurable.aemeasurable
  have hid := identDistrib_of_ae_translation hum hvm a hut
  have hrepr : IsSymmetricDecreasingRearrangement u vstar := by
    refine ⟨hum, hu.nonnegative, fun _ ht =>
      positive_superlevel_finite hu.competitor.1 hu.nonnegative ht,
      hvm, radialRepresentative_nonnegative w.nonnegative, ?_, ?_⟩
    · refine ⟨w.radial, w.antitone, w.nonnegative, ?_⟩
      intro x hx
      simp only [vstar, radialRepresentative, if_neg hx]
    · intro t ht
      exact (hid.measure_mem_eq measurableSet_Ioi).symm
  exact ⟨a, vstar, hvstar, hrepr, hut⟩

/-- At a fixed threshold, two centered decreasing radial superlevels are
nested. This is proved on the genuine positive-radius profiles. -/
theorem radial_superlevels_comparable {N : ℕ} (hN : 1 ≤ N)
    {u v : Profile N} {f g : ℝ → ℝ}
    (hf : AntitoneOn f (Ioi 0)) (hg : AntitoneOn g (Ioi 0))
    (huf : ∀ x : Space N, x ≠ 0 → u x = f ‖x‖)
    (hvg : ∀ x : Space N, x ≠ 0 → v x = g ‖x‖) (t : ℝ) :
    ({x | t < u x} : Set (Space N)) ≤ᵐ[lebesgue N] {x | t < v x} ∨
      ({x | t < v x} : Set (Space N)) ≤ᵐ[lebesgue N] {x | t < u x} := by
  have hcmp : (∀ r : ℝ, 0 < r → t < f r → t < g r) ∨
      (∀ r : ℝ, 0 < r → t < g r → t < f r) := by
    by_cases hsub : ∀ r : ℝ, 0 < r → t < f r → t < g r
    · exact Or.inl hsub
    · right
      intro s hs hgs
      by_contra! hfs
      apply hsub
      intro r hr hfr
      by_cases hrs : s ≤ r
      · exact False.elim ((not_lt_of_ge ((hf hs hr hrs).trans hfs)) hfr)
      · exact hgs.trans_le (hg hr hs (le_of_not_ge hrs))
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  rcases hcmp with h | h
  · left
    filter_upwards [hne] with x hx
    change t < u x → t < v x
    rw [huf x hx, hvg x hx]
    exact h ‖x‖ (norm_pos_iff.mpr hx)
  · right
    filter_upwards [hne] with x hx
    change t < v x → t < u x
    rw [huf x hx, hvg x hx]
    exact h ‖x‖ (norm_pos_iff.mpr hx)

theorem IsSymmetricDecreasingRearrangement.superlevels_ae_eq {N : ℕ}
    (hN : 1 ≤ N) {u v w : Profile N}
    (hv : IsSymmetricDecreasingRearrangement u v)
    (hw : IsSymmetricDecreasingRearrangement u w) {t : ℝ} (ht : 0 < t) :
    ({x | t < v x} : Set (Space N)) =ᵐ[lebesgue N] {x | t < w x} := by
  obtain ⟨f, hf, hfnn, hvf⟩ := hv.target_radial
  obtain ⟨g, hg, hgnn, hwg⟩ := hw.target_radial
  let sv : Set (Space N) := v ⁻¹' Ioi t
  let sw : Set (Space N) := w ⁻¹' Ioi t
  change sv =ᵐ[lebesgue N] sw
  have hvmeas : lebesgue N sv = lebesgue N {x | t < u x} := hv.superlevel_measure t ht
  have hwmeas : lebesgue N sw = lebesgue N {x | t < u x} := hw.superlevel_measure t ht
  have heq := hvmeas.trans hwmeas.symm
  have hfinite := hv.source_positive_superlevels_finite t ht
  have hvfin : lebesgue N sv < ∞ := hvmeas ▸ hfinite
  have hwfin : lebesgue N sw < ∞ := hwmeas ▸ hfinite
  have hvm : NullMeasurableSet sv (lebesgue N) :=
    hv.target_measurable.nullMeasurableSet_preimage (s := Ioi t) measurableSet_Ioi
  have hwm : NullMeasurableSet sw (lebesgue N) :=
    hw.target_measurable.nullMeasurableSet_preimage (s := Ioi t) measurableSet_Ioi
  have hcompare : sv ≤ᵐ[lebesgue N] sw ∨ sw ≤ᵐ[lebesgue N] sv :=
    radial_superlevels_comparable (u := v) (v := w) (f := f) (g := g) hN hf hg hvf hwg t
  rcases hcompare with h | h
  · exact ae_eq_of_ae_subset_of_measure_ge (μ := lebesgue N) (s := sv) (t := sw) h heq.symm.le hvm hwfin.ne
  · exact (ae_eq_of_ae_subset_of_measure_ge (μ := lebesgue N) (s := sw) (t := sv) h heq.le hwm hvfin.ne).symm

/-- Full standard rearrangement content determines one AE class. The proof
uses only countably many thresholds, not an uncountable AE intersection. -/
theorem IsSymmetricDecreasingRearrangement.unique_ae {N : ℕ}
    (hN : 1 ≤ N) {u v w : Profile N}
    (hv : IsSymmetricDecreasingRearrangement u v)
    (hw : IsSymmetricDecreasingRearrangement u w) : v =ᵐ[lebesgue N] w := by
  have hrat : ∀ᵐ x ∂lebesgue N, ∀ r : ℚ, 0 < (r : ℝ) →
      ((r : ℝ) < v x ↔ (r : ℝ) < w x) := by
    apply ae_all_iff.mpr
    intro r
    by_cases hr : 0 < (r : ℝ)
    · filter_upwards [hv.superlevels_ae_eq hN hw hr] with x hx
      exact fun _ => hx
    · exact Eventually.of_forall fun _ h => False.elim (hr h)
  filter_upwards [hrat] with x hx
  apply le_antisymm
  · by_contra! h
    obtain ⟨r, hwr, hrv⟩ := exists_rat_btwn h
    have hr : 0 < (r : ℝ) := lt_of_le_of_lt (hw.target_nonnegative x) hwr
    exact (not_lt_of_ge hwr.le) ((hx r hr).mp hrv)
  · by_contra! h
    obtain ⟨r, hvr, hrw⟩ := exists_rat_btwn h
    have hr : 0 < (r : ℝ) := lt_of_le_of_lt (hv.target_nonnegative x) hvr
    exact (not_lt_of_ge hvr.le) ((hx r hr).mpr hrw)

/-- A representative of the unique standard Schwarz rearrangement AE class.
The default is used only when that full criterion is not inhabited. The
original full-P minimizer theorem below proves actual habitation. -/
def schwarzRearrangement {N : ℕ} (u : Profile N) : Profile N := by
  classical
  exact if h : ∃ v : Profile N, IsSymmetricDecreasingRearrangement u v then
    Classical.choose h else 0

theorem schwarzRearrangement_spec {N : ℕ} {u : Profile N}
    (h : ∃ v : Profile N, IsSymmetricDecreasingRearrangement u v) :
    IsSymmetricDecreasingRearrangement u (schwarzRearrangement u) := by
  classical
  simpa only [schwarzRearrangement, dif_pos h] using Classical.choose_spec h

theorem schwarzRearrangement_ae_eq_of_spec {N : ℕ} (hN : 1 ≤ N)
    {u v : Profile N} (hv : IsSymmetricDecreasingRearrangement u v) :
    schwarzRearrangement u =ᵐ[lebesgue N] v :=
  (schwarzRearrangement_spec ⟨v, hv⟩).unique_ae hN hv

/-- The full literal TF000 consumer: every original nonnegative full-real
own-P minimizer is a translation of its own standard rearrangement AE class.
The rearranged profile remains an actual minimizer of the same full class. -/
theorem fullP_minimizer_is_translate_of_rearrangement {params : Parameters}
    {u : Profile params.N} (hu : Minimizer params u) :
    ∃ a : Space params.N,
      u =ᵐ[lebesgue params.N] TfcTf000.translate a (schwarzRearrangement u) ∧
      IsSymmetricDecreasingRearrangement u (schwarzRearrangement u) ∧
      Minimizer params (schwarzRearrangement u) := by
  obtain ⟨a, v, hv, hrepr, hae⟩ := fullP_minimizer_has_rearrangement hu
  have hcanon := schwarzRearrangement_spec ⟨v, hrepr⟩
  have hvcanon : v =ᵐ[lebesgue params.N] schwarzRearrangement u :=
    (hcanon.unique_ae hu.parameters.1 hrepr).symm
  exact ⟨a, hae.trans (translate_ae_eq a hvcanon), hcanon, hv.congr_ae hvcanon⟩

/-- Actual translation also preserves the entire image measure, including
zero atoms. This stronger output is not postulated from positive levels. -/
theorem fullP_minimizer_identDistrib_rearrangement {params : Parameters}
    {u : Profile params.N} (hu : Minimizer params u) :
    IdentDistrib u (schwarzRearrangement u) (lebesgue params.N) (lebesgue params.N) := by
  obtain ⟨a, hae, hrepr, hmin⟩ := fullP_minimizer_is_translate_of_rearrangement hu
  exact identDistrib_of_ae_translation hrepr.source_measurable hrepr.target_measurable a hae

/-- If the original input additionally is a ground state, actual AE
translation transfers its equation to the same canonical rearrangement. -/
theorem original_ground_rearrangement {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) :
    IsGroundState params (schwarzRearrangement u) ∧
      IsSymmetricDecreasingRearrangement u (schwarzRearrangement u) ∧
      ∃ a : Space params.N,
        u =ᵐ[lebesgue params.N] TfcTf000.translate a (schwarzRearrangement u) := by
  obtain ⟨a, hae, hrepr, hmin⟩ :=
    fullP_minimizer_is_translate_of_rearrangement (minimizer_of_ground hu)
  have htrans : TranslationEquivalent u (schwarzRearrangement u) := ⟨a, hae⟩
  exact ⟨htrans.isGroundState_iff.mp hu, hrepr, a, hae⟩

end TfcTf000.OriginalRearrangement
