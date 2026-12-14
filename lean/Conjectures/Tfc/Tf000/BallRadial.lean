import Conjectures.Tfc.Tf000.ReflectionDirection
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic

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
