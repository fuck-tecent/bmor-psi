import Conjectures.Tfc.Tf028.CriticalLogContinuousProfile
import Conjectures.Tfc.Tf028.CriticalProfilePolarizationRadial
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual pointwise radial content of the continuous log representative

F045 / TF028, original Section 4 after (4.3). The source centered radial
witness is only AE and lives on positive radii. A genuine dense product
set and continuity pay pointwise strict-norm order. The frozen unrestricted
inward-polarization geometry pays equal radii and the origin. No height,
support, moments, selected branch or continuous radial witness is assumed.
The final source consumer derives continuity from actual log maximality.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TfcTf000.CriticalLog
open HalfspacePolarization PolarizationOrbit

/-- A strict pointwise order violation would be an open product
neighborhood meeting the actual full-measure radial witness set. -/
theorem CenteredRadial.strict_norm_order_of_continuous {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrad : CenteredRadial rho) (hcont : Continuous rho)
    {x y : Space N} (hxy : ‖x‖ < ‖y‖) : rho y ≤ rho x := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsOpenPosMeasure := by unfold lebesgue; infer_instance
  obtain ⟨U, hanti, _hnonneg, hrepr⟩ := hrad
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hgood : ∀ᵐ z ∂lebesgue N, rho z = U ‖z‖ ∧ 0 < ‖z‖ := by
    filter_upwards [hrepr, hne] with z hz hz0
    refine ⟨?_, norm_pos_iff.mpr hz0⟩
    simpa only [OriginalRearrangement.radialRepresentative, if_neg hz0] using hz
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae hgood
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae hgood
  have hpair : ∀ᵐ z ∂(lebesgue N).prod (lebesgue N),
      ‖z.1‖ < ‖z.2‖ → rho z.2 ≤ rho z.1 := by
    filter_upwards [hfst, hsnd] with z hz1 hz2
    intro hnorm
    rw [hz1.1, hz2.1]
    exact hanti hz1.2 hz2.2 hnorm.le
  let B : Set (Space N × Space N) :=
    {z | ‖z.1‖ < ‖z.2‖ ∧ rho z.1 < rho z.2}
  have hB : IsOpen B :=
    (isOpen_lt continuous_fst.norm continuous_snd.norm).inter
      (isOpen_lt (hcont.comp continuous_fst) (hcont.comp continuous_snd))
  have hdense := Measure.dense_of_ae hpair
  by_contra hnot
  have hgt : rho x < rho y := lt_of_not_ge hnot
  obtain ⟨z, hzgood, hzbad⟩ := hdense.exists_mem_open hB ⟨(x, y), hxy, hgt⟩
  change (‖z.1‖ < ‖z.2‖ → rho z.2 ≤ rho z.1) at hzgood
  change ‖z.1‖ < ‖z.2‖ ∧ rho z.1 < rho z.2 at hzbad
  exact (not_lt_of_ge (hzgood hzbad.1)) hzbad.2

/-- Actual strict reflected norm gaps pay both inward sides. The true
fixed-plane identity pays the equality case without a radial limit claim. -/
theorem CenteredRadial.fixed_inward_of_continuous {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrad : CenteredRadial rho) (hcont : Continuous rho)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : t < 0) :
    polarize n t rho = rho := by
  classical
  funext x
  have hgap := CriticalProfile.reflection_norm_sq_gap hn t x
  by_cases hx : t < ⟪n, x⟫_ℝ
  · have hpos : 0 < 4 * (⟪n, x⟫_ℝ - t) * (-t) :=
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx)) (neg_pos.mpr ht)
    have hsq : ‖x‖ ^ 2 < ‖reflection n t x‖ ^ 2 := by linarith only [hgap, hpos]
    have hnorm : ‖x‖ < ‖reflection n t x‖ :=
      (sq_lt_sq₀ (norm_nonneg x) (norm_nonneg (reflection n t x))).mp hsq
    have horder : rho (reflection n t x) ≤ rho x :=
      CenteredRadial.strict_norm_order_of_continuous hN hrad hcont hnorm
    rw [polarize_of_height_ge hn hx.le, max_eq_left horder]
  · rw [polarize, if_neg (show x ∉ side n t from hx)]
    have hle : ⟪n, x⟫_ℝ ≤ t := le_of_not_gt hx
    by_cases heq : ⟪n, x⟫_ℝ = t
    · rw [reflection_eq_self_of_height hn heq, min_self]
    · have hlt : ⟪n, x⟫_ℝ < t := lt_of_le_of_ne hle heq
      have hneg : 4 * (⟪n, x⟫_ℝ - t) * (-t) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hlt))
          (neg_pos.mpr ht)
      have hsq : ‖reflection n t x‖ ^ 2 < ‖x‖ ^ 2 := by linarith only [hgap, hneg]
      have hnorm : ‖reflection n t x‖ < ‖x‖ :=
        (sq_lt_sq₀ (norm_nonneg (reflection n t x)) (norm_nonneg x)).mp hsq
      have horder : rho x ≤ rho (reflection n t x) :=
        CenteredRadial.strict_norm_order_of_continuous hN hrad hcont hnorm
      rw [min_eq_left horder]

/-- Reuse the frozen continuous inward geometry for equal radii and
the origin. Its literal interface has no TF029 moment-class condition. -/
theorem CenteredRadial.norm_order_of_continuous {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrad : CenteredRadial rho) (hcont : Continuous rho)
    {x y : Space N} (hxy : ‖x‖ ≤ ‖y‖) : rho y ≤ rho x :=
  CriticalProfile.norm_order_of_fixed_inward hcont
    (fun _n hn _t ht => CenteredRadial.fixed_inward_of_continuous hN hrad hcont hn ht) hxy

/-- Origin reflection follows pointwise from actual norm order.
No uncountable intersection of spatial AE equalities is used. -/
theorem CenteredRadial.origin_reflection_of_continuous {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrad : CenteredRadial rho) (hcont : Continuous rho)
    {n : Space N} (hn : ‖n‖ = 1) : rho = rho ∘ reflection n 0 := by
  funext x
  change rho x = rho (reflection n 0 x)
  have hzero : reflection n 0 (0 : Space N) = 0 := by simp [reflection_apply hn]
  have hnorm : ‖reflection n 0 x‖ = ‖x‖ := by
    have h := reflection_sub_norm n 0 x (0 : Space N)
    simpa only [hzero, sub_zero] using h
  exact le_antisymm
    (CenteredRadial.norm_order_of_continuous hN hrad hcont hnorm.le)
    (CenteredRadial.norm_order_of_continuous hN hrad hcont hnorm.symm.le)

/-- The original maximizer consumer constructs every needed continuity
input rather than assuming profile regularity or selecting one branch. -/
theorem IsGlobalMaximizer.logContinuousRepresentative_norm_order {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hmax : IsGlobalMaximizer N beta rho) (hrad : CenteredRadial rho)
    {x y : Space N} (hxy : ‖x‖ ≤ ‖y‖) :
    logContinuousRepresentative N beta rho y ≤ logContinuousRepresentative N beta rho x :=
  CenteredRadial.norm_order_of_continuous hN
    (CenteredRadial.logContinuousRepresentative hN hb hrad hmax)
    (hmax.logContinuousRepresentative_continuous hN hb) hxy

end TfcTf000.CriticalLog
