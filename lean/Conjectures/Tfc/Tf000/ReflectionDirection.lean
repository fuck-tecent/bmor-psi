import Conjectures.Tfc.Tf000.ReflectionCenter
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# The source's integrability exclusion of the increasing orientation

Claim TfcTf000-F029. A nonzero-integral L1 function cannot be invariant under a
translation with positive normal component: its halfspace mass would be
periodic and also tend to zero. Combining two parallel reflection
symmetries produces exactly that translation. Therefore the original
one-sided order on a plane outside the common center has the direction
towards the center. No periodicity theorem or radiality is assumed.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Classical Topology

namespace TfcTf000.ReflectionDirection

open HalfspacePolarization PolarizationTransform GroundPolarization ReflectionMass
open ReflectionCenter

theorem halfspaceMass_translation_period {N : ℕ} {g : Profile N}
    {v n : Space N} (hinv : g =ᵐ[lebesgue N] g ∘ (fun x => x + v)) (t : ℝ) :
    halfspaceMass g n t = halfspaceMass g n (t + ⟪n, v⟫_ℝ) := by
  have hmp : MeasurePreserving (fun x : Space N => x + v)
      (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact measurePreserving_add_right volume v
  have hemb : MeasurableEmbedding (fun x : Space N => x + v) := by
    simpa only [MeasurableEquiv.coe_addRight] using
      (MeasurableEquiv.addRight v).measurableEmbedding
  have hpre : (fun x : Space N => x + v) ⁻¹' side n (t + ⟪n, v⟫_ℝ) = side n t := by
    ext x
    simp only [mem_preimage, side, mem_setOf_eq, inner_add_right]
    exact add_lt_add_iff_right _
  change (∫ x in side n t, g x ∂lebesgue N) = _
  calc
    _ = ∫ x in side n t, g (x + v) ∂lebesgue N :=
      setIntegral_congr_ae (side_measurable n t) (hinv.mono fun _ h _ => h)
    _ = ∫ x in (fun x : Space N => x + v) ⁻¹' side n (t + ⟪n, v⟫_ℝ),
        g (x + v) ∂lebesgue N := by rw [hpre]
    _ = halfspaceMass g n (t + ⟪n, v⟫_ℝ) :=
      hmp.setIntegral_preimage_emb hemb g _

theorem integral_zero_of_translation_invariance {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) {v n : Space N} (hv : 0 < ⟪n, v⟫_ℝ)
    (hinv : g =ᵐ[lebesgue N] g ∘ (fun x => x + v)) :
    (∫ x, g x ∂lebesgue N) = 0 := by
  have hstep := halfspaceMass_translation_period (g := g) (v := v) (n := n) hinv
  have hnat (t : ℝ) (k : ℕ) :
      halfspaceMass g n (t + (k : ℝ) * ⟪n, v⟫_ℝ) = halfspaceMass g n t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      have heq : t + ((k : ℝ) + 1) * ⟪n, v⟫_ℝ =
          (t + (k : ℝ) * ⟪n, v⟫_ℝ) + ⟪n, v⟫_ℝ := by ring
      rw [heq, ← hstep, ih]
  have hzero (t : ℝ) : halfspaceMass g n t = 0 := by
    have hpath : Tendsto (fun k : ℕ => t + (k : ℝ) * ⟪n, v⟫_ℝ) atTop atTop :=
      tendsto_atTop_add_const_left atTop t (tendsto_natCast_atTop_atTop.atTop_mul_const hv)
    have hz := (halfspaceMass_tendsto_atTop hg n).comp hpath
    have hc : Tendsto (fun k : ℕ => halfspaceMass g n
        (t + (k : ℝ) * ⟪n, v⟫_ℝ)) atTop (𝓝 (halfspaceMass g n t)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hnat t k).symm)
    exact tendsto_nhds_unique hc hz
  have hz : Tendsto (halfspaceMass g n) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun t => (hzero t).symm)
  exact tendsto_nhds_unique (halfspaceMass_tendsto_atBot hg n) hz

theorem halfspaceMass_antitone {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (hnn : NonnegativeAE g) (n : Space N) :
    Antitone (halfspaceMass g n) := by
  intro s t hst
  exact setIntegral_mono_set hg.integrableOn (ae_restrict_of_ae hnn)
    (Eventually.of_forall fun x hx => lt_of_le_of_lt hst hx)

theorem halfspaceMass_eq_half_of_reflection {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) {n : Space N} (hn : ‖n‖ = 1) (t : ℝ)
    (hsym : g =ᵐ[lebesgue N] g ∘ reflection n t) :
    halfspaceMass g n t = (∫ x, g x ∂lebesgue N) / 2 := by
  have heq : (∫ x in side n t, g x ∂lebesgue N) =
      ∫ x in side n t, g (reflection n t x) ∂lebesgue N :=
    setIntegral_congr_ae (side_measurable n t) (hsym.mono fun _ h _ => h)
  rw [reflected_halfspaceMass hg hn t] at heq
  change halfspaceMass g n t = _
  change halfspaceMass g n t = (∫ x, g x ∂lebesgue N) - halfspaceMass g n t at heq
  linarith

theorem reflection_parallel_comp {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (s t : ℝ) (x : Space N) :
    reflection n t (reflection n s x) = x + (2 * (t - s)) • n := by
  rw [reflection_apply hn t, reflection_height hn s, reflection_apply hn s]
  module

theorem inward_order_of_centered_reflection {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (hnn : NonnegativeAE g)
    (hpos : 0 < ∫ x, g x ∂lebesgue N) {n : Space N} (hn : ‖n‖ = 1)
    {s t : ℝ} (hst : s < t) (hsym : g =ᵐ[lebesgue N] g ∘ reflection n s)
    (horder : OneSidedOrder (reflection n t) (side n t) g) :
    ∀ᵐ x ∂lebesgue N, x ∈ side n t → g x ≤ g (reflection n t x) := by
  rcases horder with hwrong | hright
  · have hupper : halfspaceMass g n t ≤ (∫ x, g x ∂lebesgue N) / 2 := by
      rw [← halfspaceMass_eq_half_of_reflection hg hn s hsym]
      exact halfspaceMass_antitone hg hnn n hst.le
    have hr : Integrable (g ∘ reflection n t) (lebesgue N) :=
      ((reflection_measurePreserving n t).integrable_comp_emb
        (reflection_measurableEmbedding n t)).mpr hg
    have hlower : (∫ x, g x ∂lebesgue N) - halfspaceMass g n t ≤ halfspaceMass g n t := by
      rw [← reflected_halfspaceMass hg hn t]
      exact integral_mono_ae hr.integrableOn hg.integrableOn
        ((ae_restrict_iff' (side_measurable n t)).mpr hwrong)
    have hbalance : halfspaceMass g n t = (∫ x, g x ∂lebesgue N) / 2 := by linarith
    have htsym := ae_reflection_of_balanced_oneSidedOrder hg hn t (Or.inl hwrong) hbalance
    have href := (reflection_measurePreserving n s).quasiMeasurePreserving.ae htsym
    have hinv : g =ᵐ[lebesgue N] g ∘ (fun x => x + (2 * (t - s)) • n) := by
      filter_upwards [hsym, href] with x hx hsx
      change g x = g (x + (2 * (t - s)) • n)
      change g (reflection n s x) = g (reflection n t (reflection n s x)) at hsx
      rw [reflection_parallel_comp hn s t x] at hsx
      exact hx.trans hsx
    have hv : 0 < ⟪n, (2 * (t - s)) • n⟫_ℝ := by
      simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
      exact mul_pos (by norm_num) (sub_pos.mpr hst)
    have hz := integral_zero_of_translation_invariance hg hv hinv
    exact False.elim (hpos.ne' hz)
  · exact hright

theorem original_ground_exists_center_and_inward_order {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) :
    ∃ a : Space params.N,
      (∀ n : Space params.N, ‖n‖ = 1 → boundedProfile u =ᵐ[lebesgue params.N]
        boundedProfile u ∘ reflection n ⟪n, a⟫_ℝ) ∧
      (∀ n : Space params.N, ‖n‖ = 1 → ∀ t : ℝ, ⟪n, a⟫_ℝ < t →
        ∀ᵐ x ∂lebesgue params.N, x ∈ side n t →
          boundedProfile u x ≤ boundedProfile u (reflection n t x)) := by
  obtain ⟨a, ha⟩ := original_ground_exists_common_reflection_center hu
  exact ⟨a, ha, fun n hn t ht => inward_order_of_centered_reflection
    (boundedProfile_integrable hu.isSolution.1) (boundedProfile_nonnegative u)
    (boundedProfile_integral_pos hu.isSolution.1 hu.isSolution.2.2.1) hn ht
    (ha n hn) (original_ground_bounded_oneSidedOrder hu hn t)⟩

end TfcTf000.ReflectionDirection
