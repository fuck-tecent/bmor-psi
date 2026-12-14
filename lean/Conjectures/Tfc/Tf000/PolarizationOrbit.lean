import Conjectures.Tfc.Tf000.PolarizationAlgebra
import Conjectures.Tfc.Tf000.PolarizationTransform
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Actual Gamma-Riesz reflection-orbit comparison and finite equality criterion

Claim TfcTf000-F029, the two-function self-interaction specialization of the
pinned polarization proof. Four real integrable terms, not a totalized
undefined integral, are used throughout the equality consumer. Generic
finiteness inputs will be discharged from the original L2/Lq domain in the
next original-ground consumer. No radial conclusion or characterization
theorem is postulated. Root owns promotion and machine checking.
-/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TfcTf000.PolarizationOrbit

open HalfspacePolarization PolarizationAlgebra

def pairIntegrand (params : Parameters) (rho : Profile params.N)
    (z : Space params.N × Space params.N) : ℝ :=
  rho z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * rho z.2)

def orbit (params : Parameters) (rho : Profile params.N) (n : Space params.N)
    (t : ℝ) (x y : Space params.N) : ℝ :=
  pairIntegrand params rho (x, y) +
    pairIntegrand params rho (reflection n t x, y) +
    pairIntegrand params rho (x, reflection n t y) +
    pairIntegrand params rho (reflection n t x, reflection n t y)

theorem kernel_eq_of_norm_eq {N : ℕ} {alpha : ℝ} {x y : Space N}
    (h : ‖x‖ = ‖y‖) : rieszKernel N alpha x = rieszKernel N alpha y := by
  by_cases hx : x = 0
  · have hy : y = 0 := norm_eq_zero.mp (by simpa [hx] using h.symm)
    simp [hx, hy]
  · have hy : y ≠ 0 := by
      intro hy
      exact hx (norm_eq_zero.mp (by simpa [hy] using h))
    rw [rieszKernel_eq_of_ne_zero _ _ hx, rieszKernel_eq_of_ne_zero _ _ hy, h]

theorem kernel_reflection_both {N : ℕ} (alpha : ℝ) (n : Space N) (t : ℝ)
    (x y : Space N) :
    rieszKernel N alpha (reflection n t x - reflection n t y) =
      rieszKernel N alpha (x - y) :=
  kernel_eq_of_norm_eq (reflection_sub_norm n t x y)

theorem kernel_reflection_left {N : ℕ} (alpha : ℝ) (n : Space N) (t : ℝ)
    (x y : Space N) :
    rieszKernel N alpha (reflection n t x - y) =
      rieszKernel N alpha (x - reflection n t y) := by
  have h := reflection_sub_norm n t x (reflection n t y)
  rw [reflection_involutive n t y] at h
  exact kernel_eq_of_norm_eq h

theorem orbit_eq_quartet (params : Parameters) (rho : Profile params.N)
    (n : Space params.N) (t : ℝ) (x y : Space params.N) :
    orbit params rho n t x y =
      quartet (rieszKernel params.N params.alpha (x - y))
        (rieszKernel params.N params.alpha (x - reflection n t y))
        (rho x) (rho (reflection n t x)) (rho y) (rho (reflection n t y)) := by
  unfold orbit pairIntegrand quartet
  rw [kernel_reflection_both, kernel_reflection_left]
  ring

theorem orbit_reflection_left (params : Parameters) (rho : Profile params.N)
    (n : Space params.N) (t : ℝ) (x y : Space params.N) :
    orbit params rho n t (reflection n t x) y = orbit params rho n t x y := by
  unfold orbit
  rw [reflection_involutive n t x]
  ring

theorem orbit_reflection_right (params : Parameters) (rho : Profile params.N)
    (n : Space params.N) (t : ℝ) (x y : Space params.N) :
    orbit params rho n t x (reflection n t y) = orbit params rho n t x y := by
  unfold orbit
  rw [reflection_involutive n t y]
  ring

theorem polarize_of_height_ge {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} {x : Space N} (hx : t ≤ ⟪n, x⟫_ℝ) (rho : Profile N) :
    polarize n t rho x = max (rho x) (rho (reflection n t x)) := by
  by_cases heq : ⟪n, x⟫_ℝ = t
  · have hfix := reflection_eq_self_of_height hn heq
    simp [polarize, hfix]
  · have hside : x ∈ side n t := lt_of_le_of_ne hx (fun h => heq h.symm)
    simp [polarize, hside]

theorem polarize_reflection_of_height_ge {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} {x : Space N} (hx : t ≤ ⟪n, x⟫_ℝ) (rho : Profile N) :
    polarize n t rho (reflection n t x) = min (rho x) (rho (reflection n t x)) := by
  have hnot : reflection n t x ∉ side n t := by
    change ¬ t < ⟪n, reflection n t x⟫_ℝ
    rw [reflection_height hn]
    linarith
  simp [polarize, hnot, reflection_involutive n t x, min_comm]

theorem orbit_polarize_eq_sorted (params : Parameters) (rho : Profile params.N)
    {n : Space params.N} (hn : ‖n‖ = 1) {t : ℝ} {x y : Space params.N}
    (hx : t ≤ ⟪n, x⟫_ℝ) (hy : t ≤ ⟪n, y⟫_ℝ) :
    orbit params (polarize n t rho) n t x y =
      sortedQuartet (rieszKernel params.N params.alpha (x - y))
        (rieszKernel params.N params.alpha (x - reflection n t y))
        (rho x) (rho (reflection n t x)) (rho y) (rho (reflection n t y)) := by
  rw [orbit_eq_quartet, polarize_of_height_ge hn hx, polarize_of_height_ge hn hy,
    polarize_reflection_of_height_ge hn hx, polarize_reflection_of_height_ge hn hy]
  rfl

theorem sortedQuartet_same_pair (kSame kCross a b : ℝ) :
    sortedQuartet kSame kCross a b a b = quartet kSame kCross a b a b := by
  unfold sortedQuartet quartet
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]
    ring
  · rw [max_eq_left h, min_eq_right h]

theorem closed_same_side_distance_le {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} {x y : Space N} (hx : t ≤ ⟪n, x⟫_ℝ) (hy : t ≤ ⟪n, y⟫_ℝ) :
    ‖x - y‖ ≤ ‖x - reflection n t y‖ := by
  have hprod : 0 ≤ 4 * (⟪n, x⟫_ℝ - t) * (⟪n, y⟫_ℝ - t) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (sub_nonneg.mpr hy)
  have hgap := cross_distance_sq_gap hn t x y
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  linarith

theorem closed_riesz_cross_le_same {params : Parameters} (hp : params.IsAdmissible)
    {n : Space params.N} (hn : ‖n‖ = 1) {t : ℝ} {x y : Space params.N}
    (hx : t ≤ ⟪n, x⟫_ℝ) (hy : t ≤ ⟪n, y⟫_ℝ) (hxy : x ≠ y) :
    rieszKernel params.N params.alpha (x - reflection n t y) ≤
      rieszKernel params.N params.alpha (x - y) := by
  have hdist := closed_same_side_distance_le hn hx hy
  have hsame : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hsamepos : 0 < ‖x - y‖ := norm_pos_iff.mpr hsame
  have hcross : x - reflection n t y ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le hsamepos hdist)
  rw [rieszKernel_eq_of_ne_zero _ _ hcross, rieszKernel_eq_of_ne_zero _ _ hsame]
  apply mul_le_mul_of_nonneg_left _ (rieszConstant_pos hp.alpha_pos hp.alpha_lt_N).le
  exact Real.rpow_le_rpow_of_nonpos hsamepos hdist (sub_nonpos.mpr hp.alpha_lt_N.le)

theorem orbit_polarize_ge_closed {params : Parameters} (hp : params.IsAdmissible)
    (rho : Profile params.N) {n : Space params.N} (hn : ‖n‖ = 1)
    {t : ℝ} {x y : Space params.N} (hx : t ≤ ⟪n, x⟫_ℝ) (hy : t ≤ ⟪n, y⟫_ℝ) :
    orbit params rho n t x y ≤ orbit params (polarize n t rho) n t x y := by
  rw [orbit_eq_quartet, orbit_polarize_eq_sorted params rho hn hx hy]
  by_cases heq : x = y
  · subst y
    exact (sortedQuartet_same_pair _ _ _ _).ge
  · exact sortedQuartet_ge (closed_riesz_cross_le_same hp hn hx hy heq)

/-- The inequality also handles the singular diagonal: there the two
density pairs coincide and the quartet gain is identically zero. -/
theorem orbit_polarize_ge {params : Parameters} (hp : params.IsAdmissible)
    (rho : Profile params.N) {n : Space params.N} (hn : ‖n‖ = 1)
    (t : ℝ) (x y : Space params.N) :
    orbit params rho n t x y ≤ orbit params (polarize n t rho) n t x y := by
  by_cases hx : t ≤ ⟪n, x⟫_ℝ
  · by_cases hy : t ≤ ⟪n, y⟫_ℝ
    · exact orbit_polarize_ge_closed hp rho hn hx hy
    · have hyr : t ≤ ⟪n, reflection n t y⟫_ℝ := by
        rw [reflection_height hn]
        linarith
      simpa only [orbit_reflection_right] using orbit_polarize_ge_closed hp rho hn hx hyr
  · have hxr : t ≤ ⟪n, reflection n t x⟫_ℝ := by
      rw [reflection_height hn]
      linarith
    by_cases hy : t ≤ ⟪n, y⟫_ℝ
    · simpa only [orbit_reflection_left] using orbit_polarize_ge_closed hp rho hn hxr hy
    · have hyr : t ≤ ⟪n, reflection n t y⟫_ℝ := by
        rw [reflection_height hn]
        linarith
      simpa only [orbit_reflection_left, orbit_reflection_right] using
        orbit_polarize_ge_closed hp rho hn hxr hyr

theorem orbit_integrable {params : Parameters} {rho : Profile params.N}
    (h : Integrable (pairIntegrand params rho)
      ((lebesgue params.N).prod (lebesgue params.N))) (n : Space params.N) (t : ℝ) :
    Integrable (fun z : Space params.N × Space params.N => orbit params rho n t z.1 z.2)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hmp := reflection_measurePreserving n t
  have hl := (hmp.prod (MeasurePreserving.id (lebesgue params.N))).integrable_comp_of_integrable h
  have hr := ((MeasurePreserving.id (lebesgue params.N)).prod hmp).integrable_comp_of_integrable h
  have hb := (hmp.prod hmp).integrable_comp_of_integrable h
  exact (((h.add hl).add hr).add hb).congr
    (Filter.Eventually.of_forall fun z => by rfl)

theorem orbit_integral_eq_four {params : Parameters} {rho : Profile params.N}
    (h : Integrable (pairIntegrand params rho)
      ((lebesgue params.N).prod (lebesgue params.N))) (n : Space params.N) (t : ℝ) :
    (∫ z, orbit params rho n t z.1 z.2 ∂((lebesgue params.N).prod (lebesgue params.N))) =
      4 * ∫ z, pairIntegrand params rho z ∂((lebesgue params.N).prod (lebesgue params.N)) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hmp := reflection_measurePreserving n t
  have hme := reflection_measurableEmbedding n t
  have hmpl := hmp.prod (MeasurePreserving.id (lebesgue params.N))
  have hmpr := (MeasurePreserving.id (lebesgue params.N)).prod hmp
  have hmpb := hmp.prod hmp
  have hl := hmpl.integrable_comp_of_integrable h
  have hr := hmpr.integrable_comp_of_integrable h
  have hb := hmpb.integrable_comp_of_integrable h
  change (∫ z, (((pairIntegrand params rho +
      pairIntegrand params rho ∘ Prod.map (reflection n t) id) +
      pairIntegrand params rho ∘ Prod.map id (reflection n t)) +
      pairIntegrand params rho ∘ Prod.map (reflection n t) (reflection n t)) z
      ∂((lebesgue params.N).prod (lebesgue params.N))) = _
  rw [integral_add' ((h.add hl).add hr) hb, integral_add' (h.add hl) hr, integral_add' h hl]
  simp only [Function.comp_def]
  rw [hmpl.integral_comp (hme.prodMap MeasurableEmbedding.id),
    hmpr.integral_comp (MeasurableEmbedding.id.prodMap hme),
    hmpb.integral_comp (hme.prodMap hme)]
  ring

theorem integral_polarize_ge {params : Parameters} (hp : params.IsAdmissible)
    {rho : Profile params.N} {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ)
    (h : Integrable (pairIntegrand params rho) ((lebesgue params.N).prod (lebesgue params.N)))
    (hpol : Integrable (pairIntegrand params (polarize n t rho))
      ((lebesgue params.N).prod (lebesgue params.N))) :
    (∫ z, pairIntegrand params rho z ∂((lebesgue params.N).prod (lebesgue params.N))) ≤
      ∫ z, pairIntegrand params (polarize n t rho) z
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
  have hineq := integral_mono_ae (orbit_integrable h n t) (orbit_integrable hpol n t)
    (Filter.Eventually.of_forall (fun z => orbit_polarize_ge hp rho hn t z.1 z.2))
  rw [orbit_integral_eq_four h, orbit_integral_eq_four hpol] at hineq
  linarith

/-- Finite actual equality forces one coherent density orientation for this
actual Euclidean reflection, using the strict interior Gamma coefficient.
This is the exact local equality condition, not a radial characterization. -/
theorem oneSidedOrder_of_integral_eq {params : Parameters} (hp : params.IsAdmissible)
    {rho : Profile params.N} {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ)
    (h : Integrable (pairIntegrand params rho) ((lebesgue params.N).prod (lebesgue params.N)))
    (hpol : Integrable (pairIntegrand params (polarize n t rho))
      ((lebesgue params.N).prod (lebesgue params.N)))
    (heq : (∫ z, pairIntegrand params (polarize n t rho) z
        ∂((lebesgue params.N).prod (lebesgue params.N))) =
      ∫ z, pairIntegrand params rho z ∂((lebesgue params.N).prod (lebesgue params.N))) :
    PolarizationTransform.OneSidedOrder (reflection n t) (side n t) rho := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hgainint := (orbit_integrable hpol n t).sub (orbit_integrable h n t)
  have hnonneg : 0 ≤ᵐ[(lebesgue params.N).prod (lebesgue params.N)]
      (fun z : Space params.N × Space params.N =>
        orbit params (polarize n t rho) n t z.1 z.2 - orbit params rho n t z.1 z.2) :=
    Filter.Eventually.of_forall (fun z => sub_nonneg.mpr (orbit_polarize_ge hp rho hn t z.1 z.2))
  have hzero : (∫ z, orbit params (polarize n t rho) n t z.1 z.2 -
      orbit params rho n t z.1 z.2 ∂((lebesgue params.N).prod (lebesgue params.N))) = 0 := by
    rw [integral_sub (orbit_integrable hpol n t) (orbit_integrable h n t),
      orbit_integral_eq_four hpol, orbit_integral_eq_four h, heq, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hgainint).1 hzero
  have hpair : ∀ᵐ z ∂(lebesgue params.N).prod (lebesgue params.N),
      z.1 ∈ side n t → z.2 ∈ side n t →
        0 ≤ (rho z.1 - rho (reflection n t z.1)) *
          (rho z.2 - rho (reflection n t z.2)) := by
    filter_upwards [hae] with z hz
    intro hx hy
    by_cases hxy : z.1 = z.2
    · simpa only [hxy] using mul_self_nonneg (rho z.2 - rho (reflection n t z.2))
    · change orbit params (polarize n t rho) n t z.1 z.2 - orbit params rho n t z.1 z.2 = 0 at hz
      have hq := sub_eq_zero.mp hz
      rw [orbit_polarize_eq_sorted params rho hn hx.le hy.le, orbit_eq_quartet] at hq
      exact (sortedQuartet_eq_iff_orientation (riesz_cross_lt_same hp hn hx hy hxy)).1 hq
  rcases oneSidedSign_of_pairwise_nonneg (lebesgue params.N) (side n t)
      (fun x => rho x - rho (reflection n t x)) hpair with hpos | hneg
  · left
    filter_upwards [hpos] with x hx
    intro hside
    exact sub_nonneg.mp (hx hside)
  · right
    filter_upwards [hneg] with x hx
    intro hside
    exact sub_nonpos.mp (hx hside)

end TfcTf000.PolarizationOrbit
