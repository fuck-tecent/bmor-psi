import Conjectures.Tfc.Tf074.Tf000Group1
import Conjectures.Tfc.Tf074.Tf000Group2
import Mathlib
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.UniformSpace.HeineCantor
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf000 by kamyururi (0190f8f44), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf000.BallRadial
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# A measurable radial representative constructed from actual ball averages

Claim TfcTf000-F029. The individually quantified centered a.e. symmetries are
used in measure-preserving integral identities for each ball. Lebesgue
differentiation recovers the original function a.e. from a single sequence
of shrinking ball averages. Limsup supplies a value at every positive
radius, including exceptional radii, and the actual inward reflection
orders prove its antitonicity. No uncountable intersection of null-set
complements or an assumed radial characterization is used.
-/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace Classical Topology

namespace TfcTf000.BallRadial

open HalfspacePolarization PolarizationTransform GroundPolarization ReflectionMass
open ReflectionCenter ReflectionDirection

def shrinkingRadius (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

def ballAverage {N : ℕ} (g : Profile N) (eps : ℝ) (x : Space N) : ℝ :=
  ⨍ y in closedBall x eps, g y ∂lebesgue N

def radialLimit {N : ℕ} (g : Profile N) (a e : Space N) (r : ℝ) : ℝ :=
  limsup (fun k : ℕ => ballAverage g (shrinkingRadius k) (a + r • e)) atTop

theorem shrinkingRadius_pos (k : ℕ) : 0 < shrinkingRadius k := by
  unfold shrinkingRadius
  positivity

theorem shrinkingRadius_tendsto_zero : Tendsto shrinkingRadius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem reflection_preimage_closedBall {N : ℕ} (n : Space N) (t : ℝ)
    (x : Space N) (eps : ℝ) :
    reflection n t ⁻¹' closedBall x eps = closedBall (reflection n t x) eps := by
  ext z
  have hdist : ‖reflection n t z - x‖ = ‖z - reflection n t x‖ := by
    simpa only [reflection_involutive n t x] using
      reflection_sub_norm n t z (reflection n t x)
  simp only [mem_preimage, mem_closedBall, dist_eq_norm]
  rw [hdist]

theorem ballAverage_reflection {N : ℕ} {g : Profile N}
    (n : Space N) (t : ℝ) (hsym : g =ᵐ[lebesgue N] g ∘ reflection n t)
    (eps : ℝ) (x : Space N) :
    ballAverage g eps x = ballAverage g eps (reflection n t x) := by
  have hint : (∫ y in closedBall x eps, g y ∂lebesgue N) =
      ∫ y in closedBall (reflection n t x) eps, g y ∂lebesgue N := by
    calc
      _ = ∫ y in closedBall x eps, g (reflection n t y) ∂lebesgue N :=
        setIntegral_congr_ae measurableSet_closedBall (hsym.mono fun _ h _ => h)
      _ = ∫ y in reflection n t ⁻¹' closedBall (reflection n t x) eps,
          g (reflection n t y) ∂lebesgue N := by
        rw [reflection_preimage_closedBall, reflection_involutive]
      _ = _ := (reflection_measurePreserving n t).setIntegral_preimage_emb
        (reflection_measurableEmbedding n t) g _
  have hvol : (lebesgue N).real (closedBall x eps) =
      (lebesgue N).real (closedBall (reflection n t x) eps) := by
    unfold lebesgue
    exact (Measure.addHaar_real_closedBall_center volume x eps).trans
      (Measure.addHaar_real_closedBall_center volume (reflection n t x) eps).symm
  simp only [ballAverage, setAverage_eq, hvol, hint]

theorem exists_reflection_of_same_center_norm {N : ℕ} {a x y : Space N}
    (hxy : x ≠ y) (hr : ‖x - a‖ = ‖y - a‖) :
    ∃ n : Space N, ‖n‖ = 1 ∧ reflection n ⟪n, a⟫_ℝ x = y := by
  let d : Space N := x - y
  let c : ℝ := ‖d‖
  have hc : 0 < c := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let n : Space N := c⁻¹ • d
  have hn : ‖n‖ = 1 := by
    simp only [n, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc]
    change c⁻¹ * c = 1
    exact inv_mul_cancel₀ hc.ne'
  have hinner : 2 * ⟪d, x - a⟫_ℝ = c ^ 2 := by
    have heq : ‖x - a‖ ^ 2 = ‖y - a‖ ^ 2 := congrArg (fun r : ℝ => r ^ 2) hr
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at heq
    change 2 * ⟪x - y, x - a⟫_ℝ = ‖x - y‖ ^ 2
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right] at heq ⊢
    simp only [real_inner_comm y x, real_inner_comm a x, real_inner_comm a y] at heq ⊢
    linarith
  have hcoeff : 2 * (⟪n, x⟫_ℝ - ⟪n, a⟫_ℝ) = c := by
    have hinner' : 2 * (⟪d, x⟫_ℝ - ⟪d, a⟫_ℝ) = c ^ 2 := by
      simpa only [inner_sub_right] using hinner
    simp only [n, real_inner_smul_left]
    field_simp [hc.ne']
    nlinarith [hinner']
  refine ⟨n, hn, ?_⟩
  rw [reflection_apply hn, hcoeff]
  change x - c • (c⁻¹ • d) = y
  rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  dsimp [d]
  abel

theorem ballAverage_same_center_norm {N : ℕ} {g : Profile N} (a : Space N)
    (hcenter : ∀ n : Space N, ‖n‖ = 1 → g =ᵐ[lebesgue N] g ∘ reflection n ⟪n, a⟫_ℝ)
    {x y : Space N} (hr : ‖x - a‖ = ‖y - a‖) (eps : ℝ) :
    ballAverage g eps x = ballAverage g eps y := by
  by_cases hxy : x = y
  · rw [hxy]
  · obtain ⟨n, hn, hswap⟩ := exists_reflection_of_same_center_norm hxy hr
    simpa only [hswap] using ballAverage_reflection n ⟪n, a⟫_ℝ (hcenter n hn) eps x

theorem ray_center_norm {N : ℕ} (a : Space N) {e : Space N} (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) : ‖a + r • e - a‖ = r := by
  have hvec : a + r • e - a = r • e := by abel
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, he, mul_one]

theorem ae_shrinking_ballAverage_tendsto {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) :
    ∀ᵐ x ∂lebesgue N,
      Tendsto (fun k : ℕ => ballAverage g (shrinkingRadius k) x) atTop (𝓝 (g x)) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : IsLocallyFiniteMeasure (lebesgue N) := by unfold lebesgue; infer_instance
  have hrad : Tendsto shrinkingRadius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨shrinkingRadius_tendsto_zero,
      Eventually.of_forall shrinkingRadius_pos⟩
  filter_upwards [(Besicovitch.vitaliFamily (lebesgue N)).ae_tendsto_average
    hg.locallyIntegrable] with x hx
  exact (hx.comp (Besicovitch.tendsto_filterAt (lebesgue N) x)).comp hrad

theorem ae_eq_radialLimit {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (a : Space N) {e : Space N} (he : ‖e‖ = 1)
    (hcenter : ∀ n : Space N, ‖n‖ = 1 → g =ᵐ[lebesgue N] g ∘ reflection n ⟪n, a⟫_ℝ) :
    g =ᵐ[lebesgue N] fun x => radialLimit g a e ‖x - a‖ := by
  filter_upwards [ae_shrinking_ballAverage_tendsto hg] with x hx
  have hr : ‖x - a‖ = ‖a + ‖x - a‖ • e - a‖ :=
    (ray_center_norm a he (norm_nonneg _)).symm
  have hseq : (fun k : ℕ => ballAverage g (shrinkingRadius k) x) =
      fun k : ℕ => ballAverage g (shrinkingRadius k) (a + ‖x - a‖ • e) :=
    funext fun k => ballAverage_same_center_norm a hcenter hr _
  change g x = limsup (fun k : ℕ =>
    ballAverage g (shrinkingRadius k) (a + ‖x - a‖ • e)) atTop
  rw [← hseq]
  exact hx.limsup_eq.symm

theorem ballAverage_bounds {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N))
    (hb : ∀ᵐ x ∂lebesgue N, 0 ≤ g x ∧ g x ≤ 1) {eps : ℝ} (heps : 0 < eps)
    (x : Space N) : 0 ≤ ballAverage g eps x ∧ ballAverage g eps x ≤ 1 := by
  have hvol : 0 < lebesgue N (closedBall x eps) := by
    unfold lebesgue
    exact measure_closedBall_pos volume x heps
  have hfin : lebesgue N (closedBall x eps) < ∞ := by
    unfold lebesgue
    exact measure_closedBall_lt_top
  have hconst : IntegrableOn (fun _ : Space N => (1 : ℝ)) (closedBall x eps)
      (lebesgue N) := integrableOn_const hfin.ne
  have hle : (∫ y in closedBall x eps, g y ∂lebesgue N) ≤
      ∫ y in closedBall x eps, (1 : ℝ) ∂lebesgue N :=
    integral_mono_ae hg.integrableOn hconst (ae_restrict_of_ae (hb.mono fun _ h => h.2))
  have hnonneg : 0 ≤ ∫ y in closedBall x eps, g y ∂lebesgue N :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hb.mono fun _ h => h.1))
  constructor
  · rw [ballAverage, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hnonneg
  · rw [ballAverage, setAverage_eq, smul_eq_mul]
    calc
      _ ≤ ((lebesgue N).real (closedBall x eps))⁻¹ *
          (∫ y in closedBall x eps, (1 : ℝ) ∂lebesgue N) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ENNReal.toReal_nonneg)
      _ = 1 := by
        have havg : (⨍ y in closedBall x eps, (1 : ℝ) ∂lebesgue N) = 1 :=
          setAverage_const hvol.ne' hfin.ne (1 : ℝ)
        rw [setAverage_eq, smul_eq_mul] at havg
        exact havg

theorem ballAverage_inward_ray_le {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (a : Space N) {e : Space N} (he : ‖e‖ = 1)
    (hinward : ∀ t : ℝ, ⟪e, a⟫_ℝ < t →
      ∀ᵐ z ∂lebesgue N, z ∈ side e t → g z ≤ g (reflection e t z))
    {r s eps : ℝ} (hr : 0 ≤ r) (hrs : r < s) (heps : eps < (s - r) / 2) :
    ballAverage g eps (a + s • e) ≤ ballAverage g eps (a + r • e) := by
  let t : ℝ := ⟪e, a⟫_ℝ + (r + s) / 2
  have ht : ⟪e, a⟫_ℝ < t := by dsimp [t]; linarith
  have hswap : reflection e t (a + s • e) = a + r • e := by
    rw [reflection_apply he]
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      he, one_pow, mul_one]
    dsimp [t]
    module
  have hball : closedBall (a + s • e) eps ⊆ side e t := by
    intro z hz
    have hdist : ‖a + s • e - z‖ ≤ eps := by
      simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
    have hinner := real_inner_le_norm e (a + s • e - z)
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, one_pow, one_mul, mul_one] at hinner
    change t < ⟪e, z⟫_ℝ
    dsimp [t]
    linarith
  have hrefint : Integrable (g ∘ reflection e t) (lebesgue N) :=
    ((reflection_measurePreserving e t).integrable_comp_emb
      (reflection_measurableEmbedding e t)).mpr hg
  have hrow : ∀ᵐ z ∂(lebesgue N).restrict (closedBall (a + s • e) eps),
      g z ≤ g (reflection e t z) :=
    (ae_restrict_iff' measurableSet_closedBall).mpr
      ((hinward t ht).mono fun z hz hzball => hz (hball hzball))
  have hi : (∫ z in closedBall (a + s • e) eps, g z ∂lebesgue N) ≤
      ∫ z in closedBall (a + r • e) eps, g z ∂lebesgue N := by
    calc
      _ ≤ ∫ z in closedBall (a + s • e) eps, g (reflection e t z) ∂lebesgue N :=
        integral_mono_ae hg.integrableOn hrefint.integrableOn hrow
      _ = ∫ z in reflection e t ⁻¹' closedBall (a + r • e) eps,
          g (reflection e t z) ∂lebesgue N := by
        rw [← hswap, reflection_preimage_closedBall, reflection_involutive]
      _ = _ := (reflection_measurePreserving e t).setIntegral_preimage_emb
        (reflection_measurableEmbedding e t) g _
  have hvol : (lebesgue N).real (closedBall (a + s • e) eps) =
      (lebesgue N).real (closedBall (a + r • e) eps) := by
    unfold lebesgue
    exact (Measure.addHaar_real_closedBall_center volume _ eps).trans
      (Measure.addHaar_real_closedBall_center volume _ eps).symm
  simp only [ballAverage, setAverage_eq, smul_eq_mul, hvol]
  exact mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr ENNReal.toReal_nonneg)

theorem radialLimit_bounds {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (hb : ∀ᵐ x ∂lebesgue N, 0 ≤ g x ∧ g x ≤ 1)
    (a e : Space N) (r : ℝ) : 0 ≤ radialLimit g a e r ∧ radialLimit g a e r ≤ 1 := by
  have hbseq (k : ℕ) := ballAverage_bounds hg hb (shrinkingRadius_pos k) (a + r • e)
  have hub : atTop.IsBoundedUnder (· ≤ ·)
      (fun k : ℕ => ballAverage g (shrinkingRadius k) (a + r • e)) :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun k : ℕ => (hbseq k).2)
  have hlb : atTop.IsBoundedUnder (· ≥ ·)
      (fun k : ℕ => ballAverage g (shrinkingRadius k) (a + r • e)) :=
    isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun k : ℕ => (hbseq k).1)
  constructor
  · apply le_limsup_of_le hub
    intro b hb'
    obtain ⟨k, hk⟩ := hb'.exists
    exact (hbseq k).1.trans hk
  · exact limsup_le_of_le hlb.isCoboundedUnder_le
      (Eventually.of_forall fun k => (hbseq k).2)

theorem radialLimit_antitoneOn {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (hb : ∀ᵐ x ∂lebesgue N, 0 ≤ g x ∧ g x ≤ 1)
    (a : Space N) {e : Space N} (he : ‖e‖ = 1)
    (hinward : ∀ t : ℝ, ⟪e, a⟫_ℝ < t →
      ∀ᵐ z ∂lebesgue N, z ∈ side e t → g z ≤ g (reflection e t z)) :
    AntitoneOn (radialLimit g a e) (Ioi 0) := by
  intro r hr s hs hrs
  rcases hrs.eq_or_lt with h | h
  · rw [h]
  · have heps : ∀ᶠ k : ℕ in atTop, shrinkingRadius k < (s - r) / 2 :=
      shrinkingRadius_tendsto_zero.eventually
        (eventually_lt_nhds (half_pos (sub_pos.mpr h)))
    have hle : (fun k : ℕ => ballAverage g (shrinkingRadius k) (a + s • e)) ≤ᶠ[atTop]
        (fun k : ℕ => ballAverage g (shrinkingRadius k) (a + r • e)) :=
      heps.mono fun _ heps' => ballAverage_inward_ray_le hg a he hinward hr.le h heps'
    have hub : atTop.IsBoundedUnder (· ≤ ·)
        (fun k : ℕ => ballAverage g (shrinkingRadius k) (a + r • e)) :=
      isBoundedUnder_of_eventually_le
        (Eventually.of_forall fun k : ℕ =>
          (ballAverage_bounds hg hb (shrinkingRadius_pos k) _).2)
    have hlb : atTop.IsBoundedUnder (· ≥ ·)
        (fun k : ℕ => ballAverage g (shrinkingRadius k) (a + s • e)) :=
      isBoundedUnder_of_eventually_ge
        (Eventually.of_forall fun k : ℕ =>
          (ballAverage_bounds hg hb (shrinkingRadius_pos k) _).1)
    exact limsup_le_limsup hle hlb.isCoboundedUnder_le hub

theorem original_ground_radial_transform {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) :
    ∃ a : Space params.N, ∃ f : ℝ → ℝ,
      AntitoneOn f (Ioi 0) ∧ (∀ r : ℝ, 0 ≤ f r ∧ f r ≤ 1) ∧
      boundedProfile u =ᵐ[lebesgue params.N] fun x => f ‖x - a‖ := by
  obtain ⟨a, hcenter, hinward⟩ := original_ground_exists_center_and_inward_order hu
  have hN : 1 ≤ params.N := hu.isAdmissible.1
  let i : Fin params.N := ⟨0, by omega⟩
  let e : Space params.N := axis i
  have he : ‖e‖ = 1 := axis_norm i
  have hg := boundedProfile_integrable hu.isSolution.1
  have hb : ∀ᵐ x ∂lebesgue params.N,
      0 ≤ boundedProfile u x ∧ boundedProfile u x ≤ 1 :=
    Eventually.of_forall fun x =>
      ⟨(boundedProfile_bounds u x).1, (boundedProfile_bounds u x).2.le⟩
  exact ⟨a, radialLimit (boundedProfile u) a e,
    radialLimit_antitoneOn hg hb a he (hinward e he),
    radialLimit_bounds hg hb a e, ae_eq_radialLimit hg a he hcenter⟩

end TfcTf000.BallRadial
end
end

-- Conjectures.Tfc.Tf000.Representatives
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Almost-everywhere representatives and original translation consumers

Claim TfcTf000-F011-representatives-and-translations, source interface WD-05.
All functionals and classes are the frozen original definitions. The a.e.
and translation bridges hold on the full real function class; no extra HLS,
regularity, mass, sign or finiteness hypothesis is added to competitors.

The integral identities use Mathlib's totalized Bochner integral. They do not
prove universal interaction finiteness or the full source double-integral
interpretation. No radial symmetry, existence or uniqueness is asserted.
The existing Covariance module owns dilation; no dilation is an equivalence
of the original fixed-coefficient equation here.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TfcTf000

theorem absPow_congr_ae {N : ℕ} {u v : Profile N}
    (h : u =ᵐ[lebesgue N] v) (r : ℝ) :
    absPow r u =ᵐ[lebesgue N] absPow r v := by
  filter_upwards [h] with x hx
  simp only [absPow, hx]

theorem potentialIntegrand_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) (x : Space params.N) :
    (fun y => rieszKernel params.N params.alpha (x - y) * absPow params.p u y)
      =ᵐ[lebesgue params.N]
    (fun y => rieszKernel params.N params.alpha (x - y) * absPow params.p v y) := by
  filter_upwards [absPow_congr_ae h params.p] with y hy
  rw [hy]

/-- Changing the density on a null set preserves the potential at every x. -/
theorem potential_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) (x : Space params.N) :
    potential params u x = potential params v x :=
  integral_congr_ae (potentialIntegrand_congr_ae h x)

theorem interactionIntegrand_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) :
    (fun x => potential params u x * absPow params.p u x)
      =ᵐ[lebesgue params.N]
    (fun x => potential params v x * absPow params.p v x) := by
  filter_upwards [absPow_congr_ae h params.p] with x hx
  rw [potential_congr_ae h x, hx]

theorem massL2_congr_ae {N : ℕ} {u v : Profile N}
    (h : u =ᵐ[lebesgue N] v) : massL2 u = massL2 v := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem localLq_congr_ae {N : ℕ} {u v : Profile N}
    (h : u =ᵐ[lebesgue N] v) (q : ℝ) : localLq q u = localLq q v :=
  integral_congr_ae (absPow_congr_ae h q)

theorem interaction_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) : interaction params u = interaction params v :=
  integral_congr_ae (interactionIntegrand_congr_ae h)

theorem localEnergy_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) : localEnergy params u = localEnergy params v := by
  unfold localEnergy
  rw [massL2_congr_ae h, localLq_congr_ae h params.q]

theorem energy_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) : energy params u = energy params v := by
  unfold energy
  rw [localEnergy_congr_ae h, interaction_congr_ae h]

theorem pohozaev_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) : pohozaev params u = pohozaev params v := by
  unfold pohozaev
  rw [massL2_congr_ae h, localLq_congr_ae h params.q, interaction_congr_ae h]

theorem admissibleFunction_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) :
    AdmissibleFunction params u ↔ AdmissibleFunction params v :=
  and_congr (memLp_congr_ae h) (memLp_congr_ae h)

theorem nonnegativeAE_congr_ae {N : ℕ} {u v : Profile N}
    (h : u =ᵐ[lebesgue N] v) : NonnegativeAE u ↔ NonnegativeAE v := by
  unfold NonnegativeAE
  apply Filter.eventually_congr
  filter_upwards [h] with x hx
  rw [hx]

theorem nonzeroAE_congr_ae {N : ℕ} {u v : Profile N}
    (h : u =ᵐ[lebesgue N] v) : NonzeroAE u ↔ NonzeroAE v := by
  constructor
  · intro hu hv
    exact hu (h.trans hv)
  · intro hv hu
    exact hv (h.symm.trans hu)

theorem satisfiesEquation_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) :
    SatisfiesEquation params u ↔ SatisfiesEquation params v := by
  unfold SatisfiesEquation
  apply Filter.eventually_congr
  filter_upwards [h] with x hx
  rw [hx, potential_congr_ae h x]

theorem satisfiesSignedEquation_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) :
    SatisfiesSignedEquation params u ↔ SatisfiesSignedEquation params v := by
  unfold SatisfiesSignedEquation
  apply Filter.eventually_congr
  filter_upwards [h] with x hx
  rw [hx, potential_congr_ae h x]

theorem isSolution_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) : IsSolution params u ↔ IsSolution params v := by
  simp only [IsSolution, admissibleFunction_congr_ae h, nonnegativeAE_congr_ae h,
    nonzeroAE_congr_ae h, satisfiesEquation_congr_ae h]

theorem isPohozaevCompetitor_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) :
    IsPohozaevCompetitor params u ↔ IsPohozaevCompetitor params v := by
  simp only [IsPohozaevCompetitor, admissibleFunction_congr_ae h,
    nonzeroAE_congr_ae h, pohozaev_congr_ae h]

/-- The quantified full-real own-P competitor class is unchanged. -/
theorem isGroundState_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) : IsGroundState params u ↔ IsGroundState params v := by
  unfold IsGroundState
  rw [isSolution_congr_ae h, isPohozaevCompetitor_congr_ae h, energy_congr_ae h]

theorem interactionWellDefined_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) :
    InteractionWellDefined params u ↔ InteractionWellDefined params v := by
  unfold InteractionWellDefined
  refine and_congr ?_ (integrable_congr (interactionIntegrand_congr_ae h))
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall fun x => integrable_congr (potentialIntegrand_congr_ae h x)

theorem radialAtOrigin_congr_ae {N : ℕ} {u v : Profile N}
    (h : u =ᵐ[lebesgue N] v) : RadialAtOrigin u ↔ RadialAtOrigin v := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, h.symm.trans hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, h.trans hf⟩

theorem radialNonincreasingAtOrigin_congr_ae {N : ℕ} {u v : Profile N}
    (h : u =ᵐ[lebesgue N] v) :
    RadialNonincreasingAtOrigin u ↔ RadialNonincreasingAtOrigin v := by
  constructor
  · rintro ⟨f, hf, hrep⟩
    exact ⟨f, hf, h.symm.trans hrep⟩
  · rintro ⟨f, hf, hrep⟩
    exact ⟨f, hf, h.trans hrep⟩

@[simp] theorem translate_zero {N : ℕ} (u : Profile N) : translate 0 u = u := by
  funext x
  simp only [translate, sub_zero]

theorem translate_translate {N : ℕ} (a b : Space N) (u : Profile N) :
    translate a (translate b u) = translate (a + b) u := by
  funext x
  simp only [translate, sub_sub]

@[simp] theorem translate_neg_translate {N : ℕ} (a : Space N) (u : Profile N) :
    translate (-a) (translate a u) = u := by
  rw [translate_translate, neg_add_cancel, translate_zero]

/-- Lebesgue transport is proved for the actual frozen measure, not postulated. -/
theorem measurePreserving_translate {N : ℕ} (a : Space N) :
    MeasurePreserving (fun x : Space N => x - a) (lebesgue N) (lebesgue N) := by
  simpa only [lebesgue] using measurePreserving_sub_right (volume : Measure (Space N)) a

theorem ae_translate_iff {N : ℕ} (a : Space N) {P : Space N → Prop} :
    (∀ᵐ x ∂lebesgue N, P (x - a)) ↔ ∀ᵐ x ∂lebesgue N, P x := by
  simpa only [lebesgue] using
    (eventually_sub_right_iff (volume : Measure (Space N)) a (p := P))

theorem translate_ae_eq {N : ℕ} (a : Space N) {u v : Profile N}
    (h : u =ᵐ[lebesgue N] v) : translate a u =ᵐ[lebesgue N] translate a v := by
  exact (ae_translate_iff a (P := fun x => u x = v x)).2 h

theorem translate_ae_eq_iff {N : ℕ} (a : Space N) {u v : Profile N} :
    translate a u =ᵐ[lebesgue N] translate a v ↔ u =ᵐ[lebesgue N] v :=
  ae_translate_iff a (P := fun x => u x = v x)

theorem memLp_translate {N : ℕ} {u : Profile N} {r : ℝ≥0∞}
    (h : MemLp u r (lebesgue N)) (a : Space N) :
    MemLp (translate a u) r (lebesgue N) := by
  change MemLp (u ∘ fun x : Space N => x - a) r (lebesgue N)
  exact h.comp_measurePreserving (measurePreserving_translate a)

theorem memLp_translate_iff {N : ℕ} (a : Space N) {u : Profile N} {r : ℝ≥0∞} :
    MemLp (translate a u) r (lebesgue N) ↔ MemLp u r (lebesgue N) := by
  constructor
  · intro h
    simpa only [translate_neg_translate] using memLp_translate h (-a)
  · intro h
    exact memLp_translate h a

theorem integrable_translate_iff {N : ℕ} (a : Space N) {u : Profile N} :
    Integrable (translate a u) (lebesgue N) ↔ Integrable u (lebesgue N) := by
  simp only [← memLp_one_iff_integrable, memLp_translate_iff]

theorem massL2_translate {N : ℕ} (a : Space N) (u : Profile N) :
    massL2 (translate a u) = massL2 u := by
  simpa only [massL2, translate, lebesgue] using
    (integral_sub_right_eq_self (μ := (volume : Measure (Space N)))
      (fun x => |u x| ^ (2 : ℕ)) a)

theorem localLq_translate {N : ℕ} (a : Space N) (q : ℝ) (u : Profile N) :
    localLq q (translate a u) = localLq q u := by
  simpa only [localLq, absPow, translate, lebesgue] using
    (integral_sub_right_eq_self (μ := (volume : Measure (Space N)))
      (fun x => |u x| ^ q) a)

theorem potentialIntegrand_translate {params : Parameters} (a : Space params.N)
    (u : Profile params.N) (x : Space params.N) :
    (fun y => rieszKernel params.N params.alpha (x - y) * absPow params.p (translate a u) y) =
      translate a (fun y => rieszKernel params.N params.alpha ((x - a) - y) *
        absPow params.p u y) := by
  funext y
  have hxy : x - y = (x - a) - (y - a) := by abel
  simp only [translate, absPow, hxy]

/-- The original convolution translates at every point, including zero sets. -/
theorem potential_translate (params : Parameters) (a : Space params.N)
    (u : Profile params.N) (x : Space params.N) :
    potential params (translate a u) x = potential params u (x - a) := by
  unfold potential
  rw [potentialIntegrand_translate a u x]
  unfold translate
  simpa only [lebesgue] using
    (integral_sub_right_eq_self (μ := (volume : Measure (Space params.N)))
      (fun y => rieszKernel params.N params.alpha ((x - a) - y) * absPow params.p u y) a)

theorem interactionIntegrand_translate (params : Parameters) (a : Space params.N)
    (u : Profile params.N) :
    (fun x => potential params (translate a u) x * absPow params.p (translate a u) x) =
      translate a (fun x => potential params u x * absPow params.p u x) := by
  funext x
  rw [potential_translate]
  rfl

theorem interaction_translate (params : Parameters) (a : Space params.N)
    (u : Profile params.N) : interaction params (translate a u) = interaction params u := by
  unfold interaction
  rw [interactionIntegrand_translate]
  unfold translate
  simpa only [lebesgue] using
    (integral_sub_right_eq_self (μ := (volume : Measure (Space params.N)))
      (fun x => potential params u x * absPow params.p u x) a)

theorem localEnergy_translate (params : Parameters) (a : Space params.N)
    (u : Profile params.N) : localEnergy params (translate a u) = localEnergy params u := by
  unfold localEnergy
  rw [massL2_translate, localLq_translate]

theorem energy_translate (params : Parameters) (a : Space params.N)
    (u : Profile params.N) : energy params (translate a u) = energy params u := by
  unfold energy
  rw [localEnergy_translate, interaction_translate]

theorem pohozaev_translate (params : Parameters) (a : Space params.N)
    (u : Profile params.N) : pohozaev params (translate a u) = pohozaev params u := by
  unfold pohozaev
  rw [massL2_translate, localLq_translate, interaction_translate]

theorem admissibleFunction_translate_iff {params : Parameters} (a : Space params.N)
    (u : Profile params.N) : AdmissibleFunction params (translate a u) ↔ AdmissibleFunction params u :=
  and_congr (memLp_translate_iff a) (memLp_translate_iff a)

theorem nonnegativeAE_translate_iff {N : ℕ} (a : Space N) (u : Profile N) :
    NonnegativeAE (translate a u) ↔ NonnegativeAE u :=
  ae_translate_iff a (P := fun x => 0 ≤ u x)

theorem nonzeroAE_translate_iff {N : ℕ} (a : Space N) (u : Profile N) :
    NonzeroAE (translate a u) ↔ NonzeroAE u :=
  not_congr (ae_translate_iff a (P := fun x => u x = 0))

theorem satisfiesEquation_translate_iff (params : Parameters) (a : Space params.N)
    (u : Profile params.N) : SatisfiesEquation params (translate a u) ↔ SatisfiesEquation params u := by
  unfold SatisfiesEquation
  simp only [potential_translate, translate]
  exact ae_translate_iff a (P := fun x =>
    u x + u x ^ (params.q - 1) = potential params u x * u x ^ (params.p - 1))

theorem satisfiesSignedEquation_translate_iff (params : Parameters) (a : Space params.N)
    (u : Profile params.N) :
    SatisfiesSignedEquation params (translate a u) ↔ SatisfiesSignedEquation params u := by
  unfold SatisfiesSignedEquation
  simp only [potential_translate, translate]
  exact ae_translate_iff a (P := fun x =>
    u x + |u x| ^ (params.q - 2) * u x =
      potential params u x * (|u x| ^ (params.p - 2) * u x))

theorem isSolution_translate_iff (params : Parameters) (a : Space params.N)
    (u : Profile params.N) : IsSolution params (translate a u) ↔ IsSolution params u := by
  simp only [IsSolution, admissibleFunction_translate_iff, nonnegativeAE_translate_iff,
    nonzeroAE_translate_iff, satisfiesEquation_translate_iff]

/-- Translation preserves the own-P manifold of all real competitors. -/
theorem isPohozaevCompetitor_translate_iff (params : Parameters) (a : Space params.N)
    (u : Profile params.N) :
    IsPohozaevCompetitor params (translate a u) ↔ IsPohozaevCompetitor params u := by
  simp only [IsPohozaevCompetitor, admissibleFunction_translate_iff,
    nonzeroAE_translate_iff, pohozaev_translate]

/-- A complete minimizer consumer with EVERY original real competitor retained. -/
theorem isGroundState_translate_iff (params : Parameters) (a : Space params.N)
    (u : Profile params.N) : IsGroundState params (translate a u) ↔ IsGroundState params u := by
  unfold IsGroundState
  rw [isSolution_translate_iff, isPohozaevCompetitor_translate_iff, energy_translate]

theorem interactionWellDefined_translate_iff (params : Parameters) (a : Space params.N)
    (u : Profile params.N) :
    InteractionWellDefined params (translate a u) ↔ InteractionWellDefined params u := by
  have hinner (x : Space params.N) :
      Integrable (fun y => rieszKernel params.N params.alpha (x - y) *
        absPow params.p (translate a u) y) (lebesgue params.N) ↔
      Integrable (fun y => rieszKernel params.N params.alpha ((x - a) - y) *
        absPow params.p u y) (lebesgue params.N) := by
    rw [potentialIntegrand_translate a u x]
    exact integrable_translate_iff a
  unfold InteractionWellDefined
  refine and_congr ?_ ?_
  · exact (Filter.eventually_congr (Filter.Eventually.of_forall hinner)).trans
      (ae_translate_iff a (P := fun x =>
        Integrable (fun y => rieszKernel params.N params.alpha (x - y) *
          absPow params.p u y) (lebesgue params.N)))
  · rw [interactionIntegrand_translate]
    exact integrable_translate_iff a

theorem TranslationEquivalent.symm {N : ℕ} {u v : Profile N}
    (h : TranslationEquivalent u v) : TranslationEquivalent v u := by
  obtain ⟨a, ha⟩ := h
  refine ⟨-a, ?_⟩
  simpa only [translate_neg_translate] using (translate_ae_eq (-a) ha).symm

theorem TranslationEquivalent.trans {N : ℕ} {u v w : Profile N}
    (h : TranslationEquivalent u v) (h' : TranslationEquivalent v w) :
    TranslationEquivalent u w := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨a + b, ?_⟩
  simpa only [translate_translate] using ha.trans (translate_ae_eq a hb)

theorem translationEquivalent_congr_ae {N : ℕ} {u u' v v' : Profile N}
    (hu : u =ᵐ[lebesgue N] u') (hv : v =ᵐ[lebesgue N] v') :
    TranslationEquivalent u v ↔ TranslationEquivalent u' v' := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, hu.symm.trans (ha.trans (translate_ae_eq a hv))⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, hu.trans (ha.trans (translate_ae_eq a hv.symm))⟩

theorem TranslationEquivalent.energy_eq {params : Parameters} {u v : Profile params.N}
    (h : TranslationEquivalent u v) : energy params u = energy params v := by
  obtain ⟨a, ha⟩ := h
  exact (energy_congr_ae ha).trans (energy_translate params a v)

theorem TranslationEquivalent.isSolution_iff {params : Parameters} {u v : Profile params.N}
    (h : TranslationEquivalent u v) : IsSolution params u ↔ IsSolution params v := by
  obtain ⟨a, ha⟩ := h
  exact (isSolution_congr_ae ha).trans (isSolution_translate_iff params a v)

theorem TranslationEquivalent.isPohozaevCompetitor_iff {params : Parameters}
    {u v : Profile params.N} (h : TranslationEquivalent u v) :
    IsPohozaevCompetitor params u ↔ IsPohozaevCompetitor params v := by
  obtain ⟨a, ha⟩ := h
  exact (isPohozaevCompetitor_congr_ae ha).trans (isPohozaevCompetitor_translate_iff params a v)

theorem TranslationEquivalent.isGroundState_iff {params : Parameters} {u v : Profile params.N}
    (h : TranslationEquivalent u v) : IsGroundState params u ↔ IsGroundState params v := by
  obtain ⟨a, ha⟩ := h
  exact (isGroundState_congr_ae ha).trans (isGroundState_translate_iff params a v)

end TfcTf000
end
end

-- Conjectures.Tfc.Tf000.BoundaryScalar
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Scalar conclusion of the two shell variations

This file translates S5 and its elementary inverse-nondegeneracy consequence
from the existing shell-boundary-law proof. The input inequalities are the
conclusions of S3 and S4. Their derivation from full Pohozaev minimality, shell
limits, and exact spatial restoration is not supplied by this scalar module.

All nonintegral powers are real powers. No ground-state conclusion is declared.
-/

namespace TfcTf000.BoundaryScalar

/-- The local cost of a shell carrying the boundary amplitude. -/
noncomputable def localCost (q lam : ℝ) : ℝ := lam ^ 2 / 2 + lam ^ q / q

/-- The scalar positive-region potential-amplitude relation. -/
noncomputable def boundaryNonlinearity (p q s : ℝ) : ℝ :=
  s ^ (2 - p) + s ^ (q - p)

/-- The threshold in the published source, in the fixed-coefficient normalization. -/
noncomputable def lambdaStar (p q : ℝ) : ℝ :=
  ((p - 2) / (q - p)) ^ (1 / (q - 2))

/-- The positive scalar root forced by both shell inequalities. -/
noncomputable def jumpValue (p q : ℝ) : ℝ :=
  (q * (p - 2) / (2 * (q - p))) ^ (1 / (q - 2))

/-- The distinct deletion and insertion inequalities yield equality. -/
theorem balance_of_shell_variations {p q lam V : ℝ}
    (hinner : 0 ≤ -localCost q lam + V * lam ^ p / p)
    (houter : 0 ≤ localCost q lam - V * lam ^ p / p) :
    localCost q lam = V * lam ^ p / p := by
  linarith

/-- Passing the positive-region equation to a positive trace gives this product identity. -/
theorem boundary_interaction {p q lam V : ℝ} (hlam : 0 < lam)
    (hV : V = boundaryNonlinearity p q lam) :
    V * lam ^ p = lam ^ 2 + lam ^ q := by
  have htwo : lam ^ (2 - p) * lam ^ p = lam ^ 2 := by
    rw [← Real.rpow_add hlam]
    rw [show (2 - p) + p = (2 : ℝ) by ring, Real.rpow_two]
  have hq : lam ^ (q - p) * lam ^ p = lam ^ q := by
    rw [← Real.rpow_add hlam, sub_add_cancel]
  rw [hV, boundaryNonlinearity, add_mul, htwo, hq]

/-- Exact coefficient identity, before dividing by the positive squared trace. -/
theorem boundary_scalar_balance {p q lam V : ℝ} (hp : 2 < p) (hpq : p < q)
    (hlam : 0 < lam) (hV : V = boundaryNonlinearity p q lam)
    (hinner : 0 ≤ -localCost q lam + V * lam ^ p / p)
    (houter : 0 ≤ localCost q lam - V * lam ^ p / p) :
    q * (p - 2) * lam ^ 2 = 2 * (q - p) * lam ^ q := by
  have hp0 : p ≠ 0 := ne_of_gt (by linarith : 0 < p)
  have hq0 : q ≠ 0 := ne_of_gt (by linarith : 0 < q)
  have hbalance := balance_of_shell_variations hinner houter
  rw [localCost, boundary_interaction hlam hV] at hbalance
  field_simp [hp0, hq0] at hbalance
  nlinarith only [hbalance]

/-- S5: the exact jump law follows from the two independent scalar variations and S0. -/
theorem boundary_scalar_power {p q lam V : ℝ} (hp : 2 < p) (hpq : p < q)
    (hlam : 0 < lam) (hV : V = boundaryNonlinearity p q lam)
    (hinner : 0 ≤ -localCost q lam + V * lam ^ p / p)
    (houter : 0 ≤ localCost q lam - V * lam ^ p / p) :
    lam ^ (q - 2) = q * (p - 2) / (2 * (q - p)) := by
  have hfactor : lam ^ q = lam ^ 2 * lam ^ (q - 2) := by
    calc
      lam ^ q = lam ^ ((2 : ℝ) + (q - 2)) := by congr 1 <;> ring
      _ = lam ^ 2 * lam ^ (q - 2) := by
        rw [Real.rpow_add hlam, Real.rpow_two]
  have hbalance := boundary_scalar_balance hp hpq hlam hV hinner houter
  rw [hfactor] at hbalance
  apply (eq_div_iff (by positivity : 2 * (q - p) ≠ 0)).2
  apply mul_left_cancel₀ (pow_ne_zero 2 hlam.ne')
  nlinarith only [hbalance]

/-- Uniqueness of the positive real root, with no integer-exponent restriction. -/
theorem positive_root_of_power {p q lam : ℝ} (hp : 2 < p) (hpq : p < q)
    (hlam : 0 < lam)
    (hlaw : lam ^ (q - 2) = q * (p - 2) / (2 * (q - p))) :
    lam = jumpValue p q := by
  have hq2 : 0 < q - 2 := by linarith
  have hq0 : 0 < q := by linarith
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hqp : 0 < q - p := sub_pos.mpr hpq
  have hbase : 0 ≤ q * (p - 2) / (2 * (q - p)) := by positivity
  unfold jumpValue
  rw [one_div]
  exact (Real.eq_rpow_inv hlam.le hbase hq2.ne').2 hlaw

/-- A positive threshold exists in the exact range q > p > 2. -/
theorem lambdaStar_pos {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    0 < lambdaStar p q := by
  unfold lambdaStar
  exact Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hp) (sub_pos.mpr hpq)) _

/-- The source threshold has the exact (q - 2)-power specified by its definition. -/
theorem lambdaStar_power {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    (lambdaStar p q) ^ (q - 2) = (p - 2) / (q - p) := by
  have hq2 : 0 < q - 2 := by linarith
  unfold lambdaStar
  rw [one_div, Real.rpow_inv_rpow (by positivity) hq2.ne']

/-- The positive root factors as the source threshold times the exact q/2 correction. -/
theorem factor_of_power {p q lam : ℝ} (hp : 2 < p) (hpq : p < q)
    (hlam : 0 < lam)
    (hlaw : lam ^ (q - 2) = q * (p - 2) / (2 * (q - p))) :
    lam = (q / 2) ^ (1 / (q - 2)) * lambdaStar p q := by
  have hq0 : 0 < q := by linarith
  have hbase : q * (p - 2) / (2 * (q - p)) =
      (q / 2) * ((p - 2) / (q - p)) := by
    field_simp
  rw [positive_root_of_power hp hpq hlam hlaw]
  unfold jumpValue lambdaStar
  rw [hbase, Real.mul_rpow (by positivity) (by positivity)]

/-- Strictness is a scalar consequence of q/2 > 1 and the positive threshold. -/
theorem strict_threshold_of_power {p q lam : ℝ} (hp : 2 < p) (hpq : p < q)
    (hlam : 0 < lam)
    (hlaw : lam ^ (q - 2) = q * (p - 2) / (2 * (q - p))) :
    lambdaStar p q < lam := by
  have hq2 : 0 < q - 2 := by linarith
  have hfactor : 1 < (q / 2) ^ (1 / (q - 2)) :=
    Real.one_lt_rpow (by linarith) (one_div_pos.mpr hq2)
  calc
    lambdaStar p q = 1 * lambdaStar p q := by ring
    _ < (q / 2) ^ (1 / (q - 2)) * lambdaStar p q :=
      mul_lt_mul_of_pos_right hfactor (lambdaStar_pos hp hpq)
    _ = lam := (factor_of_power hp hpq hlam hlaw).symm

/-- The exact derivative formula for the scalar potential-amplitude function. -/
theorem hasDerivAt_boundaryNonlinearity {p q lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (boundaryNonlinearity p q)
      (lam ^ (1 - p) * (-(p - 2) + (q - p) * lam ^ (q - 2))) lam := by
  have hd : HasDerivAt (boundaryNonlinearity p q)
      ((2 - p) * lam ^ ((2 - p) - 1) +
        (q - p) * lam ^ ((q - p) - 1)) lam :=
    (Real.hasDerivAt_rpow_const (p := 2 - p) (Or.inl hlam.ne')).add
      (Real.hasDerivAt_rpow_const (p := q - p) (Or.inl hlam.ne'))
  convert hd using 1
  rw [show (2 - p) - 1 = 1 - p by ring,
    show (q - p) - 1 = (1 - p) + (q - 2) by ring, Real.rpow_add hlam]
  ring

/-- At the exact jump value, the derivative is the explicit positive coefficient. -/
theorem hasDerivAt_of_power {p q lam : ℝ} (hp : 2 < p) (hpq : p < q)
    (hlam : 0 < lam)
    (hlaw : lam ^ (q - 2) = q * (p - 2) / (2 * (q - p))) :
    HasDerivAt (boundaryNonlinearity p q)
      (lam ^ (1 - p) * (p - 2) * (q - 2) / 2) lam := by
  have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
  have hbracket : -(p - 2) + (q - p) * lam ^ (q - 2) =
      (p - 2) * (q - 2) / 2 := by
    rw [hlaw]
    field_simp [hqp]
    ring
  convert hasDerivAt_boundaryNonlinearity hlam using 1
  rw [hbracket]
  ring

/-- The scalar inverse is nondegenerate at the trace forced by both shell variations. -/
theorem derivative_pos_of_power {p q lam : ℝ} (hp : 2 < p) (hpq : p < q)
    (hlam : 0 < lam)
    (hlaw : lam ^ (q - 2) = q * (p - 2) / (2 * (q - p))) :
    0 < deriv (boundaryNonlinearity p q) lam := by
  rw [(hasDerivAt_of_power hp hpq hlam hlaw).deriv]
  exact div_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos hlam _) (sub_pos.mpr hp))
      (by linarith : 0 < q - 2)) (by norm_num)

/-- The complete scalar chain; its analytic input consists of S0, S3c, and S4b. -/
theorem boundary_scalar_chain {p q lam V : ℝ} (hp : 2 < p) (hpq : p < q)
    (hlam : 0 < lam) (hV : V = boundaryNonlinearity p q lam)
    (hinner : 0 ≤ -localCost q lam + V * lam ^ p / p)
    (houter : 0 ≤ localCost q lam - V * lam ^ p / p) :
    lam ^ (q - 2) = q * (p - 2) / (2 * (q - p)) ∧
    lam = jumpValue p q ∧
    lam = (q / 2) ^ (1 / (q - 2)) * lambdaStar p q ∧
    lambdaStar p q < lam ∧
    0 < deriv (boundaryNonlinearity p q) lam := by
  have hlaw := boundary_scalar_power hp hpq hlam hV hinner houter
  exact ⟨hlaw, positive_root_of_power hp hpq hlam hlaw,
    factor_of_power hp hpq hlam hlaw, strict_threshold_of_power hp hpq hlam hlaw,
    derivative_pos_of_power hp hpq hlam hlaw⟩

/-- The exact p=5/2, q=4 prediction, relevant to the retained numerical-source tension. -/
theorem trace_power_p_five_halves_q_four {lam V : ℝ} (hlam : 0 < lam)
    (hV : V = boundaryNonlinearity (5 / 2) 4 lam)
    (hinner : 0 ≤ -localCost 4 lam + V * lam ^ (5 / 2 : ℝ) / (5 / 2))
    (houter : 0 ≤ localCost 4 lam - V * lam ^ (5 / 2 : ℝ) / (5 / 2)) :
    lam ^ 2 = (2 / 3 : ℝ) := by
  have hlaw := boundary_scalar_power (by norm_num : (2 : ℝ) < 5 / 2)
    (by norm_num : (5 / 2 : ℝ) < 4) hlam hV hinner houter
  norm_num [Real.rpow_two] at hlaw
  exact hlaw

end TfcTf000.BoundaryScalar
end

-- Conjectures.Tfc.Tf000.RadialBoundary
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Weak positive-radius radial inputs for the original TfcTf000 boundary

Claim TfcTf000-F023. A radial witness is antitone only on positive radii. No finite
upper bound at the origin is assumed, and no change is made to IsGroundState
or to its full real L2/Lq own-P competitor class.

This first initial segment proves original density L1, local density bounds, a genuine
essential tail condition, and the scalar positive-branch facts. Actual support,
trace and boundary consumers are added only with proved PotentialRegularity
and ShellAverages interfaces. There are no citation axioms.
-/

noncomputable section


open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.RadialBoundary

open TfcTf000.BoundaryScalar

/-- Source radial data on positive radii. The unconstrained value at zero does
not bound the function as the radius decreases to zero. -/
structure WeakRadialWitness {N : ℕ} (u : Profile N) where
  radial : ℝ → ℝ
  antitone : AntitoneOn radial (Ioi 0)
  nonnegative : ∀ r : ℝ, 0 < r → 0 ≤ radial r
  ae_eq : u =ᵐ[lebesgue N] fun x => radial ‖x‖

/-- Original p>2 density L1 follows from the existing L2/Lq interpolation. -/
theorem density_integrable {params : Parameters} {u : Profile params.N}
    (hp : params.IsAdmissible) (hu : AdmissibleFunction params u)
    (hp2 : 2 < params.p) :
    Integrable (absPow params.p u) (lebesgue params.N) :=
  hu.absPow_integrable_between hp hp2.le hp.q_gt_p.le

/-- A weak radial witness controls the density outside any positive radius. -/
theorem WeakRadialWitness.density_bound_tail {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    ∀ᵐ x ∂lebesgue N, r ≤ ‖x‖ → ‖absPow p u x‖ ≤ w.radial r ^ p := by
  filter_upwards [w.ae_eq] with x hx hxr
  have hxpos : 0 < ‖x‖ := hr.trans_le hxr
  have hxnonneg := w.nonnegative ‖x‖ hxpos
  have hle : w.radial ‖x‖ ≤ w.radial r :=
    w.antitone hr hxpos hxr
  calc
    ‖absPow p u x‖ = |u x| ^ p := by
      rw [Real.norm_eq_abs, absPow, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    _ = w.radial ‖x‖ ^ p := by rw [hx, abs_of_nonneg hxnonneg]
    _ ≤ w.radial r ^ p := Real.rpow_le_rpow hxnonneg hle hp

/-- This is local boundedness away from zero, with no origin assumption. -/
theorem WeakRadialWitness.density_locally_bounded {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) {p : ℝ} (hp : 0 ≤ p)
    {x0 : Space N} (hx0 : x0 ≠ 0) :
    ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x0 R → ‖absPow p u y‖ ≤ K := by
  have hnorm : 0 < ‖x0‖ := norm_pos_iff.mpr hx0
  have hR : 0 < ‖x0‖ / 2 := half_pos hnorm
  refine ⟨‖x0‖ / 2, hR, w.radial (‖x0‖ / 2) ^ p,
    Real.rpow_nonneg (w.nonnegative _ hR) _, ?_⟩
  filter_upwards [w.density_bound_tail hp hR] with y hy hball
  apply hy
  have hdist : ‖y - x0‖ < ‖x0‖ / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hball
  have htriangle := norm_le_norm_add_norm_sub y x0
  linarith

/-- A nonzero positive constant cannot be dominated a.e. by an L1 density on
the nontrivial Euclidean space. This proves an actual radial tail premise. -/
theorem WeakRadialWitness.exists_radius_density_lt {N : ℕ} (hN : 1 ≤ N)
    {u : Profile N} (w : WeakRadialWitness u) {p : ℝ}
    (hrho : Integrable (absPow p u) (lebesgue N))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, w.radial r ^ p < ε := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  by_contra h
  push Not at h
  have hdom : ∀ᵐ x ∂lebesgue N, ‖(fun _ : Space N => ε) x‖ ≤ ‖absPow p u x‖ := by
    filter_upwards [w.ae_eq, hne] with x hx hxne
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hxnonneg := w.nonnegative ‖x‖ hxpos
    rw [Real.norm_eq_abs, abs_of_pos hε, Real.norm_eq_abs, absPow,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hx, abs_of_nonneg hxnonneg]
    exact h ‖x‖ hxpos
  have hc : Integrable (fun _ : Space N => ε) (lebesgue N) :=
    hrho.norm.mono' aestronglyMeasurable_const hdom
  have hf : IsFiniteMeasure (lebesgue N) :=
    (integrable_const_iff_isFiniteMeasure hε.ne').mp hc
  letI : IsFiniteMeasure (lebesgue N) := hf
  have htop : lebesgue N (univ : Set (Space N)) = ∞ :=
    measure_univ_of_isAddLeftInvariant (lebesgue N)
  exact (ne_of_lt (IsFiniteMeasure.measure_univ_lt_top (μ := lebesgue N))) htop

/-- Exact essential tail condition consumed by PotentialRegularity's decay
theorem. The original profile need not be bounded near the origin. -/
theorem WeakRadialWitness.density_tail_small {N : ℕ} (hN : 1 ≤ N)
    {u : Profile N} (w : WeakRadialWitness u) {p : ℝ} (hp : 0 ≤ p)
    (hrho : Integrable (absPow p u) (lebesgue N)) :
    ∀ ε > 0, ∃ R > 0,
      ∀ᵐ y ∂lebesgue N, R ≤ ‖y‖ → ‖absPow p u y‖ ≤ ε := by
  intro ε hε
  obtain ⟨R, hR, hsmall⟩ := w.exists_radius_density_lt hN hrho hε
  refine ⟨R, hR, ?_⟩
  filter_upwards [w.density_bound_tail hp hR] with y hy htail
  exact (hy htail).trans hsmall.le

/-- The positive branch has a fixed positive lower bound. No global profile
bound is needed to combine this fact with a potential tending to zero. -/
theorem one_le_boundaryNonlinearity {p q s : ℝ} (hp : 2 < p) (hpq : p < q)
    (hs : 0 < s) :
    1 ≤ boundaryNonlinearity p q s := by
  unfold boundaryNonlinearity
  by_cases hs1 : s ≤ 1
  · have hpow : 1 ≤ s ^ (2 - p) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs1 (by linarith)
    exact hpow.trans (le_add_of_nonneg_right (Real.rpow_nonneg hs.le _))
  · have hpow : 1 ≤ s ^ (q - p) :=
      Real.one_le_rpow (le_of_not_ge hs1) (sub_nonneg.mpr hpq.le)
    exact hpow.trans (le_add_of_nonneg_left (Real.rpow_nonneg hs.le _))

/-- Divide the literal core equation only at a strictly positive scalar. -/
theorem boundaryNonlinearity_of_equation {p q s V : ℝ} (hs : 0 < s)
    (heq : s + s ^ (q - 1) = V * s ^ (p - 1)) :
    V = boundaryNonlinearity p q s := by
  have hpow : s ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  apply mul_right_cancel₀ hpow
  unfold boundaryNonlinearity
  calc
    V * s ^ (p - 1) = s + s ^ (q - 1) := heq.symm
    _ = (s ^ (2 - p) + s ^ (q - p)) * s ^ (p - 1) := by
      rw [add_mul, ← Real.rpow_add hs, ← Real.rpow_add hs]
      have h1 : (2 - p) + (p - 1) = 1 := by ring
      have hq : (q - p) + (p - 1) = q - 1 := by ring
      rw [h1, hq, Real.rpow_one]

/-- Truncation below a positive radius is used only to apply scalar one-sided
limit APIs. It does not replace the original weak radial profile. -/
private theorem radial_cut_antitone {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) {a : ℝ} (ha : 0 < a) :
    Antitone (fun r : ℝ => w.radial (max a r)) := by
  intro r s hrs
  exact w.antitone (ha.trans_le (le_max_left _ _))
    (ha.trans_le (le_max_left _ _)) (max_le_max_left _ hrs)

/-- The finite scalar inner limit is taken after a local radial truncation
strictly below the positive boundary radius. -/
def WeakRadialWitness.innerTrace {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (R : ℝ) : ℝ :=
  Function.leftLim (fun r : ℝ => w.radial (max (R / 2) r)) R

/-- A weak positive-radius antitone profile has a genuine finite inner limit at
each positive radius, even if the profile is unbounded near zero. -/
theorem WeakRadialWitness.tendsto_innerTrace {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) {R : ℝ} (hR : 0 < R) :
    Tendsto w.radial (𝓝[<] R) (𝓝 (w.innerTrace R)) := by
  have hcut := radial_cut_antitone w (half_pos hR)
  have hlim :
      Tendsto (fun r : ℝ => w.radial (max (R / 2) r))
        (𝓝[<] R) (𝓝 (w.innerTrace R)) := hcut.tendsto_leftLim R
  have hnear : Ioi (R / 2) ∈ 𝓝[<] R :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self hR))
  apply Filter.Tendsto.congr' ?_ hlim
  filter_upwards [hnear] with r hr
  rw [max_eq_right (le_of_lt hr)]

theorem WeakRadialWitness.innerTrace_nonnegative {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) {R : ℝ} (hR : 0 < R) :
    0 ≤ w.innerTrace R := by
  have hcut := radial_cut_antitone w (half_pos hR)
  have hlim :
      Tendsto (fun r : ℝ => w.radial (max (R / 2) r))
        (𝓝[<] R) (𝓝 (w.innerTrace R)) := hcut.tendsto_leftLim R
  apply ge_of_tendsto' hlim
  intro r
  exact w.nonnegative _ ((half_pos hR).trans_le (le_max_left _ _))

/-- Every positive interior radial value dominates the genuine inner limit. -/
theorem WeakRadialWitness.innerTrace_le_radial {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) {R r : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hrR : r < R) :
    w.innerTrace R ≤ w.radial r := by
  have hcut := radial_cut_antitone w (half_pos hR)
  calc
    w.innerTrace R ≤ w.radial (max (R / 2) r) := hcut.leftLim_le hrR
    _ ≤ w.radial r :=
      w.antitone hr ((half_pos hR).trans_le (le_max_left _ _)) (le_max_right _ _)

theorem WeakRadialWitness.innerTrace_le_midpoint {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) {R : ℝ} (hR : 0 < R) :
    w.innerTrace R ≤ w.radial (R / 2) :=
  w.innerTrace_le_radial hR (half_pos hR) (half_lt_self hR)

end TfcTf000.RadialBoundary
end
end

-- Conjectures.Tfc.Tf000.ShellAverages
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.



noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.ShellAverages

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

def innerStrip (N : ℕ) (R delta : ℝ) : Set (Space N) :=
  {x | R - delta < ‖x‖ ∧ ‖x‖ < R}

theorem innerStrip_eq_sdiff (N : ℕ) (R delta : ℝ) :
    innerStrip N R delta =
      Metric.ball (0 : Space N) R \ Metric.closedBall 0 (R - delta) := by
  ext x
  simp only [innerStrip, mem_setOf_eq, mem_diff, Metric.mem_ball,
    Metric.mem_closedBall, dist_zero_right, not_le]
  exact and_comm

theorem innerStrip_volume_finite (N : ℕ) (R delta : ℝ) :
    lebesgue N (innerStrip N R delta) < ∞ := by
  rw [innerStrip_eq_sdiff]
  exact lt_of_le_of_lt (measure_mono diff_subset) measure_ball_lt_top

private theorem ball_real (N : ℕ) {r : ℝ} (hr : 0 < r) :
    (lebesgue N).real (Metric.ball (0 : Space N) r) =
      r ^ N * (lebesgue N).real (Metric.ball (0 : Space N) 1) := by
  have h := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) hr
  change (lebesgue N (Metric.ball 0 r)).toReal =
    r ^ N * (lebesgue N (Metric.ball 0 1)).toReal
  simpa only [finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)] using congrArg ENNReal.toReal h

private theorem unitBall_real_pos (N : ℕ) :
    0 < (lebesgue N).real (Metric.ball (0 : Space N) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 zero_lt_one).ne'
    measure_ball_lt_top.ne

theorem innerStrip_real_eq {N : ℕ} {R delta : ℝ} (hR : 0 < R)
    (hdelta : 0 < delta) (hdeltaR : delta < R) :
    (lebesgue N).real (innerStrip N R delta) =
      (R ^ N - (R - delta) ^ N) * (lebesgue N).real (Metric.ball (0 : Space N) 1) := by
  rw [innerStrip_eq_sdiff,
    measureReal_sdiff (Metric.closedBall_subset_ball (by linarith))
      measurableSet_closedBall measure_ball_lt_top.ne,
    ball_real N hR, Measure.addHaar_real_closedBall (lebesgue N) 0 (by linarith)]
  simp only [finrank_euclideanSpace_fin]
  ring

theorem innerStrip_real_pos {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ} (hR : 0 < R)
    (hdelta : 0 < delta) (hdeltaR : delta < R) :
    0 < (lebesgue N).real (innerStrip N R delta) := by
  rw [innerStrip_real_eq hR hdelta hdeltaR]
  exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (by linarith)
    (by omega : N ≠ 0))) (unitBall_real_pos N)

theorem innerStrip_volume_pos {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ} (hR : 0 < R)
    (hdelta : 0 < delta) (hdeltaR : delta < R) : 0 < lebesgue N (innerStrip N R delta) := by
  exact ((measureReal_ne_zero_iff (innerStrip_volume_finite N R delta).ne).mp
    (innerStrip_real_pos hN hR hdelta hdeltaR).ne').bot_lt

theorem exists_mem_innerStrip_of_ae {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ}
    (hR : 0 < R) (hdelta : 0 < delta) (hdeltaR : delta < R) {P : Space N → Prop}
    (hP : ∀ᵐ x ∂lebesgue N, P x) : ∃ x, x ∈ innerStrip N R delta ∧ P x :=
  Measure.exists_mem_of_measure_ne_zero_of_ae
    (innerStrip_volume_pos hN hR hdelta hdeltaR).ne' (ae_restrict_of_ae hP)

end TfcTf000.ShellAverages
end
end

-- Conjectures.Tfc.Tf000.OriginalSymmetry
section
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
end
end

-- Conjectures.Tfc.Tf000.FullPSymmetry
section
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
end
end

-- Conjectures.Tfc.Tf000.OriginalRearrangement
section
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
end
end

-- Conjectures.Tfc.Tf000
section
open MeasureTheory
open scoped ENNReal

theorem Conjectures.Tfc.Tf000 : (by
    classical
    exact
    ∀ (N:ℕ) (α p q:ℝ),
    let X := EuclideanSpace ℝ (Fin N);
    let n : ℝ := N;
    let adm := 1 ≤ N ∧ 0 < α ∧ α < n ∧ (n+α)/n < p ∧ 2*n*p/(n+α) < q;
    let k := fun z : X => if z=0 then 0 else Real.Gamma ((n-α)/2) /
      (Real.pi^(n/2)*(2 : ℝ)^α*Real.Gamma (α/2)) * ‖z‖^(α-n);
    let V := fun (u : X → ℝ) (x : X) => ∫ y : X, k (x-y)*|u y|^p;
    let A := fun u : X → ℝ => ∫ x : X, |u x|^(2 : ℕ);
    let B := fun u : X → ℝ => ∫ x : X, |u x|^q;
    let D := fun u : X → ℝ => ∫ x : X, V u x*|u x|^p;
    let E := fun u => A u/2 + B u/q - D u/(2*p);
    let P := fun u => n*A u/2 + n*B u/q - (n+α)*D u/(2*p);
    let space := fun u : X → ℝ => MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume;
    let nz := fun u : X → ℝ => ¬ u =ᵐ[MeasureTheory.volume] 0;
    let sol := fun u : X → ℝ => space u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧ nz u ∧
      (∀ᵐ x ∂MeasureTheory.volume, u x+(u x)^(q-1)=V u x*(u x)^(p-1));
    let feasible := fun u : X → ℝ => space u ∧ nz u ∧ P u=0;
    let ground := fun u : X → ℝ => adm ∧ sol u ∧ feasible u ∧ ∀ w, feasible w → E u ≤ E w;
    let equiv := fun u v : X → ℝ => ∃ a : X, u =ᵐ[MeasureTheory.volume] (fun x => v (x-a));
    let rearrRel := fun (u v:X→ℝ) => AEMeasurable u MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
      (∀ t:ℝ, 0<t → MeasureTheory.volume {x | t<u x} < ⊤) ∧ AEMeasurable v MeasureTheory.volume ∧
      (∀ x,0≤v x) ∧ (∃ f:ℝ→ℝ, AntitoneOn f (Set.Ioi 0) ∧ (∀ r:ℝ,0<r → 0≤f r) ∧
        ∀ x:X, x≠0 → v x=f ‖x‖) ∧
      (∀ t:ℝ,0<t → MeasureTheory.volume {x | t<v x}=MeasureTheory.volume {x | t<u x});
    let rearr := fun u:X→ℝ =>
      if h : ∃ v:X→ℝ, rearrRel u v then Classical.choose h else 0;
    let minim := fun u:X→ℝ => adm ∧ (∀ᵐ x ∂MeasureTheory.volume, 0≤u x) ∧ feasible u ∧
      ∀ v, feasible v → E u ≤ E v;
    ∀ u:X→ℝ, minim u → ∃ a:X, u =ᵐ[MeasureTheory.volume] (fun x => rearr u (x-a)) ∧
      rearrRel u (rearr u) ∧ minim (rearr u)) := by
  classical
  intro N α p q X n adm k V A B D E P space nz sol feasible ground equiv rearrRel rearr minim u hu
  let params : TfcTf000.Parameters := ⟨N, α, p, q⟩
  have hA (j : X → ℝ) : TfcTf000.massL2 j = A j := by
    unfold TfcTf000.massL2 TfcTf000.lebesgue
    rfl
  have hP (j : X → ℝ) : TfcTf000.pohozaev params j = P j := by
    unfold TfcTf000.pohozaev
    rw [hA]
    rfl
  have hE (j : X → ℝ) : TfcTf000.energy params j = E j := by
    unfold TfcTf000.energy TfcTf000.localEnergy
    rw [hA]
    rfl
  have hfeasible (j : X → ℝ) : TfcTf000.IsPohozaevCompetitor params j ↔ feasible j := by
    unfold TfcTf000.IsPohozaevCompetitor
    rw [hP]
    rfl
  have hminim (j : X → ℝ) : TfcTf000.FullP.Minimizer params j ↔ minim j := by
    constructor
    · intro h
      refine ⟨h.parameters, h.nonnegative, (hfeasible j).mp h.competitor, fun w hw => ?_⟩
      simpa only [hE] using h.minimizes w ((hfeasible w).mpr hw)
    · rintro ⟨hadm, hnonneg, hfeas, hleast⟩
      refine ⟨hadm, hnonneg, (hfeasible j).mpr hfeas, fun w hw => ?_⟩
      simpa only [hE] using hleast w ((hfeasible w).mp hw)
  have hrel (j : X → ℝ) : TfcTf000.OriginalRearrangement.IsSymmetricDecreasingRearrangement u j ↔
      rearrRel u j := by
    constructor
    · rintro ⟨huM, hu₀, hfinite, hjM, hj₀, hrad, hmeasure⟩
      exact ⟨huM, hu₀, hfinite, hjM, hj₀, hrad, hmeasure⟩
    · rintro ⟨huM, hu₀, hfinite, hjM, hj₀, hrad, hmeasure⟩
      exact ⟨huM, hu₀, hfinite, hjM, hj₀, hrad, hmeasure⟩
  let v := TfcTf000.OriginalRearrangement.schwarzRearrangement u
  obtain ⟨a, haut, hvrel, hvmin⟩ :=
    TfcTf000.OriginalRearrangement.fullP_minimizer_is_translate_of_rearrangement ((hminim u).mpr hu)
  have hex : ∃ j : X → ℝ, rearrRel u j := ⟨v, (hrel v).mp hvrel⟩
  have hr : rearrRel u (rearr u) := by
    change rearrRel u (if h : ∃ j, rearrRel u j then Classical.choose h else 0)
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hae : v =ᵐ[TfcTf000.lebesgue N] rearr u :=
    hvrel.unique_ae hu.1.1 ((hrel (rearr u)).mpr hr)
  exact ⟨a, haut.trans (TfcTf000.translate_ae_eq a hae), hr,
    (hminim (rearr u)).mp (hvmin.congr_ae hae)⟩
end

end TF075Prior
