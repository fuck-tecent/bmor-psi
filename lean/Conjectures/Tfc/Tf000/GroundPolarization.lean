import Conjectures.Tfc.Tf000.PolarizationOrbit
import Conjectures.Tfc.Tf000.PolarizationTransform
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Original-ground polarization equality and the exact classification premises

Claim TfcTf000-F029. Source symmetry argument Sections 2--4 and the pinned
two-point polarization proof. Every interaction-finiteness and restoration
input here follows from the unchanged original ground predicate. This file
does not assume interaction equality or a reflection-order conclusion.

The final result gives all literal bounded-integrable polarization premises
of the source's measurable characterization lemma. Its center/radial-profile
construction is still a separate unpaid consumer. Root owns actual checks.
-/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Classical ENNReal

namespace TfcTf000.GroundPolarization

open HalfspacePolarization PolarizationOrbit PolarizationTransform

theorem abs_rpow_max {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    |max a b| ^ p = max (|a| ^ p) (|b| ^ p) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (max_eq_right (Real.rpow_le_rpow ha h hp.le)).symm
  · rw [max_eq_left h, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (max_eq_left (Real.rpow_le_rpow hb h hp.le)).symm

theorem abs_rpow_min {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    |min a b| ^ p = min (|a| ^ p) (|b| ^ p) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (min_eq_left (Real.rpow_le_rpow ha h hp.le)).symm
  · rw [min_eq_right h, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (min_eq_right (Real.rpow_le_rpow hb h hp.le)).symm

theorem density_polarize_ae {N : ℕ} {u : Profile N} {p : ℝ}
    (hp : 0 < p) (hu : NonnegativeAE u) (n : Space N) (t : ℝ) :
    absPow p (polarize n t u) =ᵐ[lebesgue N] polarize n t (absPow p u) := by
  have href := (reflection_measurePreserving n t).quasiMeasurePreserving.ae hu
  filter_upwards [hu, href] with x hx hsx
  change |(if x ∈ side n t then max (u x) (u (reflection n t x))
      else min (u x) (u (reflection n t x)))| ^ p =
    (if x ∈ side n t then max (|u x| ^ p) (|u (reflection n t x)| ^ p)
      else min (|u x| ^ p) (|u (reflection n t x)| ^ p))
  split_ifs
  · exact abs_rpow_max hx hsx hp
  · exact abs_rpow_min hx hsx hp

theorem pairIntegrand_congr_ae {params : Parameters} {rho eta : Profile params.N}
    (h : rho =ᵐ[lebesgue params.N] eta) :
    pairIntegrand params rho =ᵐ[(lebesgue params.N).prod (lebesgue params.N)]
      pairIntegrand params eta := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hf : ∀ᵐ z ∂(lebesgue params.N).prod (lebesgue params.N), rho z.1 = eta z.1 :=
    (MeasureTheory.Measure.quasiMeasurePreserving_fst
      (μ := lebesgue params.N) (ν := lebesgue params.N)).ae h
  have hs : ∀ᵐ z ∂(lebesgue params.N).prod (lebesgue params.N), rho z.2 = eta z.2 :=
    (MeasureTheory.Measure.quasiMeasurePreserving_snd
      (μ := lebesgue params.N) (ν := lebesgue params.N)).ae h
  filter_upwards [hf, hs] with z hzf hzs
  simp only [pairIntegrand, hzf, hzs]

theorem polarized_density_integrable {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    (hunn : NonnegativeAE u) (n : Space params.N) (t : ℝ) :
    Integrable (pairIntegrand params (polarize n t (absPow params.p u)))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  have hv := polarize_admissible hu n t
  have hbase : Integrable (pairIntegrand params (absPow params.p (polarize n t u)))
      ((lebesgue params.N).prod (lebesgue params.N)) := hv.coulomb_integrable hp
  exact hbase.congr (pairIntegrand_congr_ae (density_polarize_ae hp.p_pos hunn n t))

theorem interaction_polarize_eq_density_integral {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    (hunn : NonnegativeAE u) (n : Space params.N) (t : ℝ) :
    interaction params (polarize n t u) =
      ∫ z, pairIntegrand params (polarize n t (absPow params.p u)) z
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
  rw [(polarize_admissible hu n t).interaction_eq_coulomb hp]
  exact integral_congr_ae
    (pairIntegrand_congr_ae (density_polarize_ae hp.p_pos hunn n t))

/-- Both inequalities now come from proved original-premise consumers:
the exact quartet comparison and the original full-real minimizer comparison. -/
theorem original_ground_interaction_eq {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    interaction params (polarize n t u) = interaction params u := by
  have hp := hu.isAdmissible
  have had := hu.isSolution.1
  have hnn := hu.isSolution.2.1
  have hi : Integrable (pairIntegrand params (absPow params.p u))
      ((lebesgue params.N).prod (lebesgue params.N)) := had.coulomb_integrable hp
  have hpoli := polarized_density_integrable had hp hnn n t
  have hinc := integral_polarize_ge hp hn t hi hpoli
  have hbridge := interaction_polarize_eq_density_integral had hp hnn n t
  have hless : interaction params u ≤ interaction params (polarize n t u) := by
    rw [had.interaction_eq_coulomb hp, hbridge]
    exact hinc
  exact le_antisymm (original_ground_interaction_le hu hn t) hless

/-- Every reflection of an original ground density has a single a.e.
orientation. No extra equality or symmetry premise appears. -/
theorem original_ground_density_oneSidedOrder {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u)
    {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    OneSidedOrder (reflection n t) (side n t) (absPow params.p u) := by
  have hp := hu.isAdmissible
  have had := hu.isSolution.1
  have hnn := hu.isSolution.2.1
  have hi : Integrable (pairIntegrand params (absPow params.p u))
      ((lebesgue params.N).prod (lebesgue params.N)) := had.coulomb_integrable hp
  have hpoli := polarized_density_integrable had hp hnn n t
  have heq : (∫ z, pairIntegrand params (polarize n t (absPow params.p u)) z
        ∂((lebesgue params.N).prod (lebesgue params.N))) =
      ∫ z, pairIntegrand params (absPow params.p u) z
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
    exact (interaction_polarize_eq_density_integral had hp hnn n t).symm.trans
      ((original_ground_interaction_eq hu hn t).trans (had.interaction_eq_coulomb hp))
  exact oneSidedOrder_of_integral_eq hp hn t hi hpoli heq

theorem original_ground_bounded_oneSidedOrder {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u)
    {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    OneSidedOrder (reflection n t) (side n t) (boundedProfile u) :=
  (oneSidedOrder_boundedProfile_iff_absPow hu.isAdmissible.p_pos
      hu.isSolution.2.1 (reflection n t) (side n t)
      (reflection_measurePreserving n t)).mpr
    (original_ground_density_oneSidedOrder hu hn t)

/-- Convert the actual halfspace order into the source's literal global
polarization branches. Pulling back the a.e. hypothesis is essential; no
pointwise version is substituted for the measurable source statement. -/
theorem polarized_eq_or_reflected_ae_of_oneSidedOrder {N : ℕ} {rho : Profile N}
    {n : Space N} (hn : ‖n‖ = 1) (t : ℝ)
    (h : OneSidedOrder (reflection n t) (side n t) rho) :
    (polarize n t rho =ᵐ[lebesgue N] rho) ∨
      (polarize n t rho =ᵐ[lebesgue N] rho ∘ reflection n t) := by
  rcases h with h | h
  · left
    have href := (reflection_measurePreserving n t).quasiMeasurePreserving.ae h
    filter_upwards [h, href] with x hx hsx
    by_cases hheight : ⟪n, x⟫_ℝ = t
    · have hfix := reflection_eq_self_of_height hn hheight
      simp [polarize, hfix]
    · by_cases hside : x ∈ side n t
      · simp only [polarize, hside, if_true]
        exact max_eq_left (hx hside)
      · have hsidesigma : reflection n t x ∈ side n t := by
          change t < ⟪n, reflection n t x⟫_ℝ
          rw [reflection_height hn]
          have hxle : ⟪n, x⟫_ℝ ≤ t := le_of_not_gt hside
          have hxlt : ⟪n, x⟫_ℝ < t := lt_of_le_of_ne hxle hheight
          linarith
        have hle := hsx hsidesigma
        rw [reflection_involutive n t x] at hle
        simp only [polarize, hside, if_false]
        exact min_eq_left hle
  · right
    have href := (reflection_measurePreserving n t).quasiMeasurePreserving.ae h
    filter_upwards [h, href] with x hx hsx
    change polarize n t rho x = rho (reflection n t x)
    by_cases hheight : ⟪n, x⟫_ℝ = t
    · have hfix := reflection_eq_self_of_height hn hheight
      simp [polarize, hfix]
    · by_cases hside : x ∈ side n t
      · simp only [polarize, hside, if_true]
        exact max_eq_right (hx hside)
      · have hsidesigma : reflection n t x ∈ side n t := by
          change t < ⟪n, reflection n t x⟫_ℝ
          rw [reflection_height hn]
          have hxle : ⟪n, x⟫_ℝ ≤ t := le_of_not_gt hside
          have hxlt : ⟪n, x⟫_ℝ < t := lt_of_le_of_ne hxle hheight
          linarith
        have hle := hsx hsidesigma
        rw [reflection_involutive n t x] at hle
        simp only [polarize, hside, if_false]
        exact min_eq_right hle

theorem original_ground_bounded_polarization_branches {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u)
    {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    (polarize n t (boundedProfile u) =ᵐ[lebesgue params.N] boundedProfile u) ∨
      (polarize n t (boundedProfile u) =ᵐ[lebesgue params.N]
        boundedProfile u ∘ reflection n t) :=
  polarized_eq_or_reflected_ae_of_oneSidedOrder hn t
    (original_ground_bounded_oneSidedOrder hu hn t)

/-- A genuine original-ground consumer for every premise of the source's
bounded nonnegative measurable reflection characterization. The existence
of a common center and a weak radial representative is not asserted here. -/
theorem original_ground_classification_premises {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) :
    Integrable (boundedProfile u) (lebesgue params.N) ∧
      NonnegativeAE (boundedProfile u) ∧ NonzeroAE (boundedProfile u) ∧
      (∀ x, 0 ≤ boundedProfile u x ∧ boundedProfile u x < 1) ∧
      (0 < ∫ x, boundedProfile u x ∂lebesgue params.N) ∧
      (∀ t : ℝ, 0 < t → lebesgue params.N {x | t < boundedProfile u x} < ∞) ∧
      (∀ n : Space params.N, ‖n‖ = 1 → ∀ t : ℝ,
        (polarize n t (boundedProfile u) =ᵐ[lebesgue params.N] boundedProfile u) ∨
          (polarize n t (boundedProfile u) =ᵐ[lebesgue params.N]
            boundedProfile u ∘ reflection n t)) := by
  rcases original_ground_transform hu with ⟨hi, hnn, hne, hb, hpos, hlevels⟩
  exact ⟨hi, hnn, hne, hb, hpos, hlevels,
    fun _ hn t => original_ground_bounded_polarization_branches hu hn t⟩

end TfcTf000.GroundPolarization
