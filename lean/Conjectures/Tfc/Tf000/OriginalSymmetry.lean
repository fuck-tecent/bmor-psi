import Conjectures.Tfc.Tf000.BallRadial
import Conjectures.Tfc.Tf000.RadialBoundary
import Conjectures.Tfc.Tf000.ShellAverages
import Conjectures.Tfc.Tf000.Representatives
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Original-ground translation to a weak radial nonincreasing representative

Claim TfcTf000-F029. This consumer inverts the original-L2 bounded transform.
Antitonicity and the actual a.e. representative force every positive-radius
transform value to be strictly below one; the source's full weak radial
class can still be unbounded at the origin. All reflection-order and
classification premises come from the preceding actual original-ground
consumers. No rearrangement equality theorem, center, radiality, origin
bound, density L1 or stronger competitor class is an input.

The result uses only translation and the unchanged original ground
predicate. It does not claim the separate stronger all-radii wrapper.
Root owns actual checks; independent acceptance is a separate audit.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Classical Topology

namespace TfcTf000.OriginalSymmetry

open PolarizationTransform BallRadial RadialBoundary ShellAverages

def scalarInverse (s : ℝ) : ℝ := Real.sqrt (s / (1 - s))

theorem scalarInverse_nonneg (s : ℝ) : 0 ≤ scalarInverse s := Real.sqrt_nonneg _

theorem scalarInverse_boundedScalar {s : ℝ} (hs : 0 ≤ s) :
    scalarInverse (boundedScalar s) = s := by
  have hden : 0 < 1 + s ^ 2 := by positivity
  have hdiff : 1 - boundedScalar s = (1 + s ^ 2)⁻¹ := by
    unfold boundedScalar
    field_simp [hden.ne'] <;> ring
  have hratio : boundedScalar s / (1 - boundedScalar s) = s ^ 2 := by
    rw [hdiff]
    unfold boundedScalar
    field_simp [hden.ne'] <;> ring
  rw [scalarInverse, hratio, Real.sqrt_sq hs]

theorem scalarInverse_mono_below_one {s t : ℝ} (hs : s < 1) (ht : t < 1)
    (hst : s ≤ t) : scalarInverse s ≤ scalarInverse t := by
  apply Real.sqrt_le_sqrt
  apply (div_le_div_iff₀ (sub_pos.mpr hs) (sub_pos.mpr ht)).mpr
  nlinarith

theorem positive_radial_transform_lt_one {N : ℕ} (hN : 1 ≤ N)
    {g : Profile N} (a : Space N) {f : ℝ → ℝ}
    (hanti : AntitoneOn f (Ioi 0)) (hlt : ∀ x : Space N, g x < 1)
    (hae : g =ᵐ[lebesgue N] fun x => f ‖x - a‖) {r : ℝ} (hr : 0 < r) :
    f r < 1 := by
  have hmp : MeasurePreserving (fun x : Space N => x + a)
      (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact measurePreserving_add_right volume a
  have hshift : ∀ᵐ x ∂lebesgue N, g (x + a) = f ‖x‖ := by
    have h := hmp.quasiMeasurePreserving.ae hae
    filter_upwards [h] with x hx
    simpa only [add_sub_cancel_right] using hx
  obtain ⟨x, hxstrip, hx⟩ := exists_mem_innerStrip_of_ae hN hr (half_pos hr)
    (half_lt_self hr) hshift
  have hxnorm : 0 < ‖x‖ := by
    have hxlo : r - r / 2 < ‖x‖ := hxstrip.1
    linarith
  have hxr : ‖x‖ < r := hxstrip.2
  have hle : f r ≤ f ‖x‖ := hanti hxnorm hr hxr.le
  rw [← hx] at hle
  exact hle.trans_lt (hlt (x + a))

theorem original_ground_translated_weak_radial {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) :
    ∃ a : Space params.N, ∃ f : ℝ → ℝ,
      AntitoneOn f (Ioi 0) ∧ (∀ r : ℝ, 0 < r → 0 ≤ f r) ∧
      u =ᵐ[lebesgue params.N] fun x => f ‖x - a‖ := by
  obtain ⟨a, g, hanti, hb, hae⟩ := original_ground_radial_transform hu
  have hlt : ∀ r : ℝ, 0 < r → g r < 1 := fun _ hr =>
    positive_radial_transform_lt_one hu.isAdmissible.1 a hanti
      (fun x => (boundedProfile_bounds u x).2) hae hr
  let f : ℝ → ℝ := scalarInverse ∘ g
  have hfanti : AntitoneOn f (Ioi 0) := by
    intro r hr s hs hrs
    exact scalarInverse_mono_below_one (hlt s hs) (hlt r hr) (hanti hr hs hrs)
  have hfnonneg : ∀ r : ℝ, 0 < r → 0 ≤ f r :=
    fun _ _ => scalarInverse_nonneg _
  have hfAE : u =ᵐ[lebesgue params.N] fun x => f ‖x - a‖ := by
    filter_upwards [hae, hu.isSolution.2.1] with x hx hxnonneg
    change u x = scalarInverse (g ‖x - a‖)
    rw [← hx]
    exact (scalarInverse_boundedScalar hxnonneg).symm
  exact ⟨a, f, hfanti, hfnonneg, hfAE⟩

theorem original_ground_has_translated_weakRadialWitness {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) :
    ∃ v : Profile params.N, IsGroundState params v ∧ TranslationEquivalent u v ∧
      Nonempty (WeakRadialWitness v) := by
  obtain ⟨a, f, hanti, hnonneg, hae⟩ := original_ground_translated_weak_radial hu
  have hmp : MeasurePreserving (fun x : Space params.N => x + a)
      (lebesgue params.N) (lebesgue params.N) := by
    unfold lebesgue
    exact measurePreserving_add_right volume a
  have hshift : translate (-a) u =ᵐ[lebesgue params.N] fun x => f ‖x‖ := by
    have h := hmp.quasiMeasurePreserving.ae hae
    filter_upwards [h] with x hx
    simpa only [translate, sub_neg_eq_add, add_sub_cancel_right] using hx
  have hw : Nonempty (WeakRadialWitness (translate (-a) u)) :=
    ⟨{ radial := f, antitone := hanti, nonnegative := hnonneg, ae_eq := hshift }⟩
  refine ⟨translate (-a) u, (isGroundState_translate_iff params (-a) u).mpr hu, ?_, hw⟩
  refine ⟨a, Eventually.of_forall ?_⟩
  intro x
  simp [translate]

end TfcTf000.OriginalSymmetry
