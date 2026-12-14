import Conjectures.Tfc.Tf000.GroundPolarization
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Actual mass-balanced reflection planes

Claim TfcTf000-F029. This is the Euclidean mass-balance step in the complete
pinned Burchard--Schmuckenschlaeger Lemma 2.8 proof, pp. 17--18. The input
function is merely integrable. Original grounds supply the bounded
integrable transform from their unchanged L2 class; no first moment or
integrable ground density is assumed. Reflection symmetry is derived from
the already proved one-sided order and the actual mass balance.

The common-center and weak radial representative construction remains a
separate consumer. Root owns promotion and guarded formal checking.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Classical Topology

namespace TfcTf000.ReflectionMass

open HalfspacePolarization PolarizationTransform GroundPolarization

def halfspaceMass {N : ℕ} (g : Profile N) (n : Space N) (t : ℝ) : ℝ :=
  ∫ x in side n t, g x ∂lebesgue N

theorem height_plane_volume_zero {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) : lebesgue N {x : Space N | ⟪n, x⟫_ℝ = t} = 0 := by
  let K : Submodule ℝ (Space N) := (ℝ ∙ n)ᗮ
  have hK : K ≠ ⊤ := by
    intro htop
    have hnK : n ∈ K := by rw [htop]; exact Submodule.mem_top
    have hz : ⟪n, n⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hnK
    rw [real_inner_self_eq_norm_sq, hn] at hz
    norm_num at hz
  have hnull : lebesgue N (K : Set (Space N)) = 0 := by
    unfold lebesgue
    exact Measure.addHaar_submodule volume K hK
  have hpre : {x : Space N | ⟪n, x⟫_ℝ = t} =
      (fun x : Space N => x - t • n) ⁻¹' (K : Set (Space N)) := by
    ext x
    change (⟪n, x⟫_ℝ = t) ↔ x - t • n ∈ (ℝ ∙ n)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
    simp only [one_pow, mul_one]
    exact (sub_eq_zero : ⟪n, x⟫_ℝ - t = 0 ↔ ⟪n, x⟫_ℝ = t).symm
  have hmp : MeasurePreserving (fun x : Space N => x - t • n)
      (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact measurePreserving_sub_right volume (t • n)
  rw [hpre, hmp.measure_preimage
    ((ℝ ∙ n).isClosed_orthogonal.measurableSet.nullMeasurableSet), hnull]

theorem ae_height_ne {N : ℕ} {n : Space N} (hn : ‖n‖ = 1) (t : ℝ) :
    ∀ᵐ x ∂lebesgue N, ⟪n, x⟫_ℝ ≠ t := by
  rw [ae_iff]
  simpa only [not_not] using height_plane_volume_zero hn t

theorem side_compl_ae_preimage {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) : (side n t)ᶜ =ᵐ[lebesgue N] reflection n t ⁻¹' side n t := by
  filter_upwards [ae_height_ne hn t] with x hx
  change (¬ t < ⟪n, x⟫_ℝ) ↔ (t < ⟪n, reflection n t x⟫_ℝ)
  rw [reflection_height hn]
  constructor
  · intro h
    have hle : ⟪n, x⟫_ℝ ≤ t := le_of_not_gt h
    have hlt : ⟪n, x⟫_ℝ < t := lt_of_le_of_ne hle hx
    linarith
  · intro h hgt
    linarith

theorem reflected_halfspaceMass {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) :
    (∫ x in side n t, g (reflection n t x) ∂lebesgue N) =
      (∫ x, g x ∂lebesgue N) - halfspaceMass g n t := by
  have hset : side n t =ᵐ[lebesgue N] reflection n t ⁻¹' (side n t)ᶜ := by
    filter_upwards [side_compl_ae_preimage hn t] with x hx
    change (¬ x ∈ side n t) ↔ (reflection n t x ∈ side n t) at hx
    change (x ∈ side n t) ↔ (¬ reflection n t x ∈ side n t)
    constructor
    · intro h hsx
      exact (hx.mpr hsx) h
    · intro h
      by_contra hnx
      exact h (hx.mp hnx)
  rw [setIntegral_congr_set hset,
    (reflection_measurePreserving n t).setIntegral_preimage_emb
      (reflection_measurableEmbedding n t) g ((side n t)ᶜ),
    setIntegral_compl (side_measurable n t) hg]
  rfl

theorem halfspaceMass_continuous {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) {n : Space N} (hn : ‖n‖ = 1) :
    Continuous (halfspaceMass g n) := by
  rw [continuous_iff_continuousAt]
  intro t0
  have hcont : ∀ᵐ x ∂lebesgue N,
      ContinuousAt (fun t : ℝ => (side n t).indicator g x) t0 := by
    filter_upwards [ae_height_ne hn t0] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) t0).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hlt] with t ht
      exact indicator_of_notMem (show x ∉ side n t by
        change ¬ t < ⟪n, x⟫_ℝ; exact not_lt.mpr ht.le) g
    · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => g x) t0).congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds hgt] with t ht
      exact indicator_of_mem (show x ∈ side n t from ht) g
  have hi : ContinuousAt
      (fun t : ℝ => ∫ x, (side n t).indicator g x ∂lebesgue N) t0 :=
    continuousAt_of_dominated
      (Eventually.of_forall fun t =>
        hg.aestronglyMeasurable.indicator (side_measurable n t))
      (Eventually.of_forall fun t => Eventually.of_forall fun x =>
        norm_indicator_le_norm_self (s := side n t) g x) hg.norm hcont
  have hfun : (fun t : ℝ => ∫ x, (side n t).indicator g x ∂lebesgue N) =
      halfspaceMass g n := funext fun t => integral_indicator (side_measurable n t)
  rwa [hfun] at hi

theorem halfspaceMass_tendsto_atTop {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (n : Space N) :
    Tendsto (halfspaceMass g n) atTop (𝓝 0) := by
  have hlim : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun t : ℝ => (side n t).indicator g x) atTop (𝓝 0) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop ⟪n, x⟫_ℝ] with t ht
    exact (indicator_of_notMem (show x ∉ side n t by
      change ¬ t < ⟪n, x⟫_ℝ; exact not_lt.mpr ht.le) g).symm
  have hi := tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖g x‖)
    (Eventually.of_forall fun t =>
      hg.aestronglyMeasurable.indicator (side_measurable n t))
    (Eventually.of_forall fun t => Eventually.of_forall fun x =>
      norm_indicator_le_norm_self (s := side n t) g x) hg.norm hlim
  have hfun : (fun t : ℝ => ∫ x, (side n t).indicator g x ∂lebesgue N) =
      halfspaceMass g n := funext fun t => integral_indicator (side_measurable n t)
  simpa only [hfun, integral_zero] using hi

theorem halfspaceMass_tendsto_atBot {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (n : Space N) :
    Tendsto (halfspaceMass g n) atBot (𝓝 (∫ x, g x ∂lebesgue N)) := by
  have hlim : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun t : ℝ => (side n t).indicator g x) atBot (𝓝 (g x)) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot ⟪n, x⟫_ℝ] with t ht
    exact (indicator_of_mem (show x ∈ side n t from ht) g).symm
  have hi := tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖g x‖)
    (Eventually.of_forall fun t =>
      hg.aestronglyMeasurable.indicator (side_measurable n t))
    (Eventually.of_forall fun t => Eventually.of_forall fun x =>
      norm_indicator_le_norm_self (s := side n t) g x) hg.norm hlim
  have hfun : (fun t : ℝ => ∫ x, (side n t).indicator g x ∂lebesgue N) =
      halfspaceMass g n := funext fun t => integral_indicator (side_measurable n t)
  rwa [hfun] at hi

theorem exists_balanced_plane {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (hpos : 0 < ∫ x, g x ∂lebesgue N)
    {n : Space N} (hn : ‖n‖ = 1) :
    ∃ t : ℝ, halfspaceMass g n t = (∫ x, g x ∂lebesgue N) / 2 := by
  have hh : 0 < (∫ x, g x ∂lebesgue N) / 2 := half_pos hpos
  have hless : ∀ᶠ t : ℝ in atTop,
      halfspaceMass g n t < (∫ x, g x ∂lebesgue N) / 2 :=
    (halfspaceMass_tendsto_atTop hg n).eventually (eventually_lt_nhds hh)
  have hgreater : ∀ᶠ t : ℝ in atBot,
      (∫ x, g x ∂lebesgue N) / 2 < halfspaceMass g n t :=
    (halfspaceMass_tendsto_atBot hg n).eventually
      (eventually_gt_nhds (by linarith :
        (∫ x, g x ∂lebesgue N) / 2 < ∫ x, g x ∂lebesgue N))
  exact intermediate_value_univ₂_eventually₂ (halfspaceMass_continuous hg hn)
    continuous_const (hless.mono fun _ h => h.le) (hgreater.mono fun _ h => h.le)

theorem ae_reflection_of_balanced_oneSidedOrder {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) {n : Space N} (hn : ‖n‖ = 1) (t : ℝ)
    (horder : OneSidedOrder (reflection n t) (side n t) g)
    (hbalance : halfspaceMass g n t = (∫ x, g x ∂lebesgue N) / 2) :
    g =ᵐ[lebesgue N] g ∘ reflection n t := by
  have hr : Integrable (g ∘ reflection n t) (lebesgue N) :=
    ((reflection_measurePreserving n t).integrable_comp_emb
      (reflection_measurableEmbedding n t)).mpr hg
  have heq : (∫ x in side n t, g x ∂lebesgue N) =
      ∫ x in side n t, g (reflection n t x) ∂lebesgue N := by
    rw [reflected_halfspaceMass hg hn t]
    change halfspaceMass g n t = _
    rw [hbalance]
    ring
  have hside : ∀ᵐ x ∂lebesgue N, x ∈ side n t → g x = g (reflection n t x) := by
    rw [← ae_restrict_iff' (side_measurable n t)]
    rcases horder with horder | horder
    · have hle : (g ∘ reflection n t) ≤ᵐ[(lebesgue N).restrict (side n t)] g :=
        (ae_restrict_iff' (side_measurable n t)).mpr horder
      exact ((integral_eq_iff_of_ae_le hr.integrableOn hg.integrableOn hle).mp heq.symm).symm
    · have hle : g ≤ᵐ[(lebesgue N).restrict (side n t)] g ∘ reflection n t :=
        (ae_restrict_iff' (side_measurable n t)).mpr horder
      exact (integral_eq_iff_of_ae_le hg.integrableOn hr.integrableOn hle).mp heq
  have href := (reflection_measurePreserving n t).quasiMeasurePreserving.ae hside
  filter_upwards [hside, href] with x hx hsx
  change g x = g (reflection n t x)
  by_cases hheight : ⟪n, x⟫_ℝ = t
  · rw [reflection_eq_self_of_height hn hheight]
  · by_cases hxs : x ∈ side n t
    · exact hx hxs
    · have hsxs : reflection n t x ∈ side n t := by
        change t < ⟪n, reflection n t x⟫_ℝ
        rw [reflection_height hn]
        have hle : ⟪n, x⟫_ℝ ≤ t := le_of_not_gt hxs
        have hlt : ⟪n, x⟫_ℝ < t := lt_of_le_of_ne hle hheight
        linarith
      have h := hsx hsxs
      rw [reflection_involutive n t x] at h
      exact h.symm

theorem original_ground_exists_symmetry_plane {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u)
    {n : Space params.N} (hn : ‖n‖ = 1) :
    ∃ t : ℝ, boundedProfile u =ᵐ[lebesgue params.N]
      boundedProfile u ∘ reflection n t := by
  have hg := boundedProfile_integrable hu.isSolution.1
  have hpos := boundedProfile_integral_pos hu.isSolution.1 hu.isSolution.2.2.1
  obtain ⟨t, ht⟩ := exists_balanced_plane hg hpos hn
  exact ⟨t, ae_reflection_of_balanced_oneSidedOrder hg hn t
    (original_ground_bounded_oneSidedOrder hu hn t) ht⟩

end TfcTf000.ReflectionMass
