import Conjectures.Tfc.Tf000.PolarizationOrbit
import Conjectures.Tfc.Tf028.CriticalProfileSchwarz
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual compactness of the finite inward-polarization test orbit

F042 / TF029's classical non-strict rearrangement dependency. Burchard's
bound source Lemma 2.5 and Proposition 2.13 first use continuous compact
test functions. Here their dense Lipschitz subclass has the SAME constant,
finite support ball and value bound after EVERY finite inward polarization.
Actual Arzela-Ascoli on the genuine closed ball gives a uniform subsequence
on the WHOLE original Euclidean space. No assumed orbit compactness,
rearrangement convergence, original ground or optimizer is a premise.
The general finite-power approximation and Riesz comparison remain separate.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TfcTf000.CriticalProfile

open HalfspacePolarization PolarizationOrbit

/-- The frozen actual affine reflection is a Euclidean isometry. -/
theorem reflection_isometry {N : ℕ} (n : Space N) (t : ℝ) :
    Isometry (reflection n t) :=
  Isometry.of_dist_eq fun x y => by
    simp only [dist_eq_norm, reflection_sub_norm]

/-- The same actual reflection gives the origin-side norm comparison. -/
theorem inward_reflection_norm_le {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} (ht : t ≤ 0) {x : Space N} (hx : t ≤ ⟪n, x⟫_ℝ) :
    ‖x‖ ≤ ‖reflection n t x‖ := by
  have hg := cross_distance_sq_gap hn t x (0 : Space N)
  have heq : ‖x - reflection n t (0 : Space N)‖ = ‖reflection n t x‖ := by
    have h := reflection_sub_norm n t x (reflection n t (0 : Space N))
    simpa only [reflection_involutive n t (0 : Space N), sub_zero] using h.symm
  simp only [sub_zero, inner_zero_right] at hg
  rw [heq] at hg
  have hprod : 0 ≤ 4 * (⟪n, x⟫_ℝ - t) * (0 - t) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (sub_nonneg.mpr ht)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith

/-- Cross-plane reflected distances are no larger than the original
distance. This pays the mixed-side part of the continuity-modulus proof. -/
theorem cross_plane_reflection_dist_le {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} {x y : Space N} (hx : t ≤ ⟪n, x⟫_ℝ) (hy : ⟪n, y⟫_ℝ ≤ t) :
    dist x (reflection n t y) ≤ dist x y := by
  have hyr : t ≤ ⟪n, reflection n t y⟫_ℝ := by
    rw [reflection_height hn]
    linarith
  have h := closed_same_side_distance_le hn hx hyr
  simpa only [reflection_involutive n t y, dist_eq_norm] using h

/-- Actual polarization preserves the SAME Lipschitz constant, with
mixed-side points paid by the genuine Euclidean reflected distances. -/
theorem polarize_lipschitz {N : ℕ} {K : NNReal} {f : Profile N}
    (hf : LipschitzWith K f) {n : Space N} (hn : ‖n‖ = 1) (t : ℝ) :
    LipschitzWith K (polarize n t f) := by
  have hreflection := reflection_isometry n t
  have hfr : LipschitzWith K (fun x => f (reflection n t x)) := by
    simpa only [Function.comp_def, mul_one] using hf.comp hreflection.lipschitz
  have hmax : LipschitzWith K (fun x => max (f x) (f (reflection n t x))) := by
    simpa only [max_self] using hf.max hfr
  have hmin : LipschitzWith K (fun x => min (f x) (f (reflection n t x))) := by
    simpa only [max_self] using hf.min hfr
  have hcross (x y : Space N) (hx : t ≤ ⟪n, x⟫_ℝ) (hy : ⟪n, y⟫_ℝ ≤ t) :
      dist (polarize n t f x) (polarize n t f y) ≤ (K : ℝ) * dist x y := by
    have hxy := cross_plane_reflection_dist_le hn hx hy
    have hxy' : dist (reflection n t x) y ≤ dist x y := by
      have heq := hreflection.dist_eq x (reflection n t y)
      rw [reflection_involutive n t y] at heq
      rw [heq]
      exact hxy
    rcases polarize_eq_one_of_pair n t f x with hpx | hpx <;>
      rcases polarize_eq_one_of_pair n t f y with hpy | hpy
    · rw [hpx, hpy]
      exact hf.dist_le_mul x y
    · rw [hpx, hpy]
      exact (hf.dist_le_mul x (reflection n t y)).trans
        (mul_le_mul_of_nonneg_left hxy K.coe_nonneg)
    · rw [hpx, hpy]
      exact (hf.dist_le_mul (reflection n t x) y).trans
        (mul_le_mul_of_nonneg_left hxy' K.coe_nonneg)
    · rw [hpx, hpy]
      simpa only [hreflection.dist_eq] using hf.dist_le_mul (reflection n t x) (reflection n t y)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : x ∈ side n t
  · by_cases hy : y ∈ side n t
    · simpa only [polarize, if_pos hx, if_pos hy] using hmax.dist_le_mul x y
    · have hxt : t ≤ ⟪n, x⟫_ℝ := le_of_lt hx
      have hyt : ⟪n, y⟫_ℝ ≤ t := le_of_not_gt hy
      exact hcross x y hxt hyt
  · by_cases hy : y ∈ side n t
    · have hyt : t ≤ ⟪n, y⟫_ℝ := le_of_lt hy
      have hxt : ⟪n, x⟫_ℝ ≤ t := le_of_not_gt hx
      simpa only [dist_comm] using hcross y x hyt hxt
    · simpa only [polarize, if_neg hx, if_neg hy] using hmin.dist_le_mul x y

/-- The source's origin-preferred polarization preserves the SAME actual
support ball; no larger support bound is silently substituted. -/
theorem polarize_zero_exterior {N : ℕ} {f : Profile N} {R : ℝ}
    (hnn : ∀ x, 0 ≤ f x) (hsupport : ∀ x, R < ‖x‖ → f x = 0)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : t ≤ 0) :
    ∀ x, R < ‖x‖ → polarize n t f x = 0 := by
  intro x hx
  have hfx := hsupport x hx
  by_cases hside : x ∈ side n t
  · have hnorm := inward_reflection_norm_le hn ht (le_of_lt hside)
    have hfr := hsupport (reflection n t x) (hx.trans_le hnorm)
    simp only [polarize, if_pos hside, hfx, hfr, max_self]
  · simp only [polarize, if_neg hside, hfx, min_eq_left (hnn (reflection n t x))]

/-- Both pointwise nonnegative value bounds are ACTUALLY preserved. -/
theorem polarize_value_bounds {N : ℕ} {f : Profile N} {B : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ B) (n : Space N) (t : ℝ) :
    ∀ x, 0 ≤ polarize n t f x ∧ polarize n t f x ≤ B := by
  intro x
  rcases polarize_eq_one_of_pair n t f x with h | h
  · rw [h]
    exact hf x
  · rw [h]
    exact hf (reflection n t x)

/-- Literal finite inward iterates of the frozen max/min operator. The
empty word is included and each step pays its actual unit normal. -/
inductive FiniteInwardPolarization {N : ℕ} (f : Profile N) : Profile N → Prop
  | refl : FiniteInwardPolarization f f
  | step {g : Profile N} (hg : FiniteInwardPolarization f g)
      (n : Space N) (t : ℝ) (hn : ‖n‖ = 1) (ht : t ≤ 0) :
      FiniteInwardPolarization f (polarize n t g)

/-- Every finite word preserves the same source test-class constants. -/
theorem FiniteInwardPolarization.test_class {N : ℕ} {f g : Profile N}
    (h : FiniteInwardPolarization f g) {K : NNReal} {B R : ℝ}
    (hf : LipschitzWith K f) (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hR : ∀ x, R < ‖x‖ → f x = 0) :
    LipschitzWith K g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ B) ∧
      (∀ x, R < ‖x‖ → g x = 0) := by
  induction h with
  | refl => exact ⟨hf, hB, hR⟩
  | @step g hg n t hn ht ih =>
    exact ⟨polarize_lipschitz ih.1 hn t, polarize_value_bounds ih.2.1 n t,
      polarize_zero_exterior (fun x => (ih.2.1 x).1) ih.2.2 hn ht⟩

/-- Actual Arzela-Ascoli, on the literal compact closed support ball,
produces a whole-space uniform subsequence for ANY finite inward orbit
sequence. Continuity, nonnegative bounds and the zero exterior of the
limit are derived. No rearrangement or Riesz-limit oracle is supplied. -/
theorem finite_inward_orbit_uniform_subsequence {N : ℕ} {f : Profile N}
    {K : NNReal} {B R : ℝ} (hf : LipschitzWith K f)
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hR : ∀ x, R < ‖x‖ → f x = 0)
    {g : ℕ → Profile N} (hg : ∀ n, FiniteInwardPolarization f (g n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      LipschitzWith K v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ B) ∧
      (∀ x, R < ‖x‖ → v x = 0) ∧
      TendstoUniformly (fun n => g (sigma n)) v atTop := by
  classical
  let S : Set (Space N) := Metric.closedBall (0 : Space N) R
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Space N) R)
  have hdata (n : ℕ) := (hg n).test_class hf hB hR
  let u : ℕ → BoundedContinuousFunction S ℝ := fun n => BoundedContinuousFunction.mkOfCompact
    ⟨fun x => g n x, (hdata n).1.continuous.comp continuous_subtype_val⟩
  let A : Set (BoundedContinuousFunction S ℝ) := {w | LipschitzWith K (w : S → ℝ) ∧ ∀ x, w x ∈ Icc (0 : ℝ) B}
  have hmod : Tendsto (fun r : ℝ => (K : ℝ) * r) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using ((tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0)).const_mul (K : ℝ))
  have hequi : Equicontinuous ((↑) : A → S → ℝ) :=
    Metric.equicontinuous_of_continuity_modulus (fun r => (K : ℝ) * r) hmod
      ((↑) : A → S → ℝ) (fun x y w => w.2.1.dist_le_mul x y)
  have hcompact : IsCompact (closure A) := BoundedContinuousFunction.arzela_ascoli
    (Icc (0 : ℝ) B) isCompact_Icc A (fun w x hw => hw.2 x) hequi
  have hu (n : ℕ) : u n ∈ closure A := by
    apply subset_closure
    constructor
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      exact (hdata n).1.dist_le_mul x y
    · intro x
      exact (hdata n).2.1 x
  obtain ⟨w, hw, sigma, hsigma, hlim⟩ := hcompact.tendsto_subseq hu
  have hballUniform : TendstoUniformly (fun n => u (sigma n)) w atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  let v : Profile N := fun x => if hx : x ∈ S then w ⟨x, hx⟩ else 0
  have hwhole : TendstoUniformly (fun n => g (sigma n)) v atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro epsilon hepsilon
    filter_upwards [Metric.tendstoUniformly_iff.mp hballUniform epsilon hepsilon] with n hn
    intro x
    by_cases hx : x ∈ S
    · simpa only [v, dif_pos hx, u, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using hn ⟨x, hx⟩
    · have hxnorm : R < ‖x‖ := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      simp only [v, dif_neg hx, (hdata (sigma n)).2.2 x hxnorm, dist_self]
      exact hepsilon
  have hvLip : LipschitzWith K v := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto ((hwhole.tendsto_at x).dist (hwhole.tendsto_at y))
      (Eventually.of_forall fun n => (hdata (sigma n)).1.dist_le_mul x y)
  have hvB (x : Space N) : 0 ≤ v x ∧ v x ≤ B := by
    constructor
    · exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hwhole.tendsto_at x)
        (fun n => ((hdata (sigma n)).2.1 x).1)
    · exact le_of_tendsto (hwhole.tendsto_at x)
        (Eventually.of_forall fun n => ((hdata (sigma n)).2.1 x).2)
  have hvR (x : Space N) (hx : R < ‖x‖) : v x = 0 := by
    have hnot : x ∉ S := by
      simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hx
    simp only [v, dif_neg hnot]
  exact ⟨sigma, hsigma, v, hvLip, hvB, hvR, hwhole⟩

end TfcTf000.CriticalProfile
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual weighted score for the classical inward-polarization construction

TF029 Section 1's classical rearrangement dependency, Burchard Proposition
2.13. On the SAME compact support ball, -norm(x)^2 is a genuine strictly
radially decreasing weight. Its actual integrability, quadratic orbit gain,
strict equality consumer and uniform-limit continuity are proved. This is
the temporary continuous compact test stage, not an extra hypothesis on the
original finite-power density class. No maximizing or rearrangement oracle.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TfcTf000.CriticalProfile
open HalfspacePolarization PolarizationOrbit

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsOpenPosMeasure := by
  unfold lebesgue
  infer_instance

def radialScoreIntegrand {N : ℕ} (f : Profile N) (x : Space N) : ℝ :=
  -(‖x‖ ^ 2) * f x

def radialScore {N : ℕ} (f : Profile N) : ℝ :=
  ∫ x, radialScoreIntegrand f x ∂lebesgue N

def radialScoreOrbit {N : ℕ} (f : Profile N) (n : Space N) (t : ℝ)
    (x : Space N) : ℝ :=
  radialScoreIntegrand f x + radialScoreIntegrand f (reflection n t x)

def radialScoreGain {N : ℕ} (f : Profile N) (n : Space N) (t : ℝ)
    (x : Space N) : ℝ :=
  radialScoreOrbit (polarize n t f) n t x - radialScoreOrbit f n t x

theorem continuous_radialScoreIntegrand {N : ℕ} {f : Profile N} (hf : Continuous f) :
    Continuous (radialScoreIntegrand f) :=
  ((continuous_norm.pow 2).neg).mul hf

/-- The actual common support ball pays score integrability. -/
theorem radialScoreIntegrand_integrable {N : ℕ} {f : Profile N} {R : ℝ}
    (hf : Continuous f) (hR : ∀ x, R < ‖x‖ → f x = 0) :
    Integrable (radialScoreIntegrand f) (lebesgue N) := by
  apply (continuous_radialScoreIntegrand hf).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space N) R)
  intro x hx
  have hxr : R < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  simp only [radialScoreIntegrand, hR x hxr, mul_zero]

theorem radialScore_nonpos {N : ℕ} {f : Profile N} (hf : ∀ x, 0 ≤ f x) :
    radialScore f ≤ 0 :=
  integral_nonpos fun x =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖x‖)) (hf x)

theorem reflection_norm_sq_gap {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (x : Space N) :
    ‖reflection n t x‖ ^ 2 - ‖x‖ ^ 2 = 4 * (⟪n, x⟫_ℝ - t) * (-t) := by
  have hg := cross_distance_sq_gap hn t x (0 : Space N)
  have heq : ‖x - reflection n t (0 : Space N)‖ = ‖reflection n t x‖ := by
    have h := reflection_sub_norm n t x (reflection n t (0 : Space N))
    simpa only [reflection_involutive n t (0 : Space N), sub_zero] using h.symm
  simpa only [sub_zero, inner_zero_right, zero_sub, heq] using hg

theorem radialScoreGain_reflection {N : ℕ} (f : Profile N) (n : Space N)
    (t : ℝ) (x : Space N) :
    radialScoreGain f n t (reflection n t x) = radialScoreGain f n t x := by
  simp only [radialScoreGain, radialScoreOrbit, reflection_involutive n t x]
  ring

/-- This is the genuine weighted pair gain, not an auxiliary expression
silently substituted for the actual integral. -/
theorem radialScoreGain_of_height_ge {N : ℕ} (f : Profile N)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} {x : Space N}
    (hx : t ≤ ⟪n, x⟫_ℝ) :
    radialScoreGain f n t x =
      (‖reflection n t x‖ ^ 2 - ‖x‖ ^ 2) *
        (max (f x) (f (reflection n t x)) - f x) := by
  have hmin : min (f x) (f (reflection n t x)) =
      f x + f (reflection n t x) - max (f x) (f (reflection n t x)) := by
    linarith [min_add_max (f x) (f (reflection n t x))]
  unfold radialScoreGain radialScoreOrbit radialScoreIntegrand
  rw [polarize_of_height_ge hn hx, polarize_reflection_of_height_ge hn hx, hmin]
  ring

theorem radialScoreGain_nonnegative {N : ℕ} (f : Profile N)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : t ≤ 0) :
    ∀ x, 0 ≤ radialScoreGain f n t x := by
  have hp (x : Space N) (hx : t ≤ ⟪n, x⟫_ℝ) :
      0 ≤ radialScoreGain f n t x := by
    rw [radialScoreGain_of_height_ge f hn hx, reflection_norm_sq_gap hn]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (neg_nonneg.mpr ht))
      (sub_nonneg.mpr (le_max_left _ _))
  intro x
  by_cases hx : t ≤ ⟪n, x⟫_ℝ
  · exact hp x hx
  · have hrx : t ≤ ⟪n, reflection n t x⟫_ℝ := by
      rw [reflection_height hn]
      linarith
    simpa only [radialScoreGain_reflection] using hp (reflection n t x) hrx

private theorem integrable_orbit_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (r : X → X) (hr : MeasurePreserving r μ μ) (k : X → ℝ) (hk : Integrable k μ) :
    Integrable (fun x => k x + k (r x)) μ :=
  hk.add (hr.integrable_comp_of_integrable hk)

theorem radialScoreOrbit_integrable {N : ℕ} {f : Profile N}
    (hf : Integrable (radialScoreIntegrand f) (lebesgue N))
    (n : Space N) (t : ℝ) :
    Integrable (radialScoreOrbit f n t) (lebesgue N) :=
  integrable_orbit_sum (reflection n t) (reflection_measurePreserving n t) (radialScoreIntegrand f) hf

theorem radialScoreOrbit_integral {N : ℕ} {f : Profile N}
    (hf : Integrable (radialScoreIntegrand f) (lebesgue N))
    (n : Space N) (t : ℝ) :
    (∫ x, radialScoreOrbit f n t x ∂lebesgue N) = 2 * radialScore f := by
  have hfr : Integrable (fun x => radialScoreIntegrand f (reflection n t x)) (lebesgue N) := by
    simpa only [Function.comp_def] using
      (reflection_measurePreserving n t).integrable_comp_of_integrable hf
  change (∫ x, radialScoreIntegrand f x + radialScoreIntegrand f (reflection n t x)
    ∂lebesgue N) = _
  rw [integral_add hf hfr,
    (reflection_measurePreserving n t).integral_comp
      (reflection_measurableEmbedding n t) (radialScoreIntegrand f)]
  unfold radialScore
  ring

theorem radialScoreGain_integral {N : ℕ} {f : Profile N}
    (n : Space N) (t : ℝ)
    (hf : Integrable (radialScoreIntegrand f) (lebesgue N))
    (hp : Integrable (radialScoreIntegrand (polarize n t f)) (lebesgue N)) :
    (∫ x, radialScoreGain f n t x ∂lebesgue N) =
      2 * (radialScore (polarize n t f) - radialScore f) := by
  change (∫ x, radialScoreOrbit (polarize n t f) n t x - radialScoreOrbit f n t x
    ∂lebesgue N) = _
  rw [integral_sub (radialScoreOrbit_integrable hp n t)
    (radialScoreOrbit_integrable hf n t), radialScoreOrbit_integral hp,
    radialScoreOrbit_integral hf]
  ring

theorem radialScore_polarize_ge {N : ℕ} {f : Profile N} {K : NNReal} {R : ℝ}
    (hf : LipschitzWith K f) (hnn : ∀ x, 0 ≤ f x)
    (hR : ∀ x, R < ‖x‖ → f x = 0)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : t ≤ 0) :
    radialScore f ≤ radialScore (polarize n t f) := by
  have hI := radialScoreIntegrand_integrable hf.continuous hR
  have hP := radialScoreIntegrand_integrable (polarize_lipschitz hf hn t).continuous
    (polarize_zero_exterior hnn hR hn ht)
  have hpos : 0 ≤ ∫ x, radialScoreGain f n t x ∂lebesgue N :=
    MeasureTheory.integral_nonneg (radialScoreGain_nonnegative f hn ht)
  rw [radialScoreGain_integral n t hI hP] at hpos
  linarith

/-- Strict inward offset makes actual weighted equality force pointwise
fixedness. No false strictness on a plane through the origin is used. -/
theorem polarize_eq_of_radialScore_eq {N : ℕ} {f : Profile N} {K : NNReal} {R : ℝ}
    (hf : LipschitzWith K f) (hnn : ∀ x, 0 ≤ f x)
    (hR : ∀ x, R < ‖x‖ → f x = 0)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : t < 0)
    (heq : radialScore (polarize n t f) = radialScore f) :
    polarize n t f = f := by
  have hI := radialScoreIntegrand_integrable hf.continuous hR
  have hP := radialScoreIntegrand_integrable (polarize_lipschitz hf hn t).continuous
    (polarize_zero_exterior hnn hR hn ht.le)
  have hG : Integrable (radialScoreGain f n t) (lebesgue N) :=
    (radialScoreOrbit_integrable hP n t).sub (radialScoreOrbit_integrable hI n t)
  have hGcont : Continuous (radialScoreGain f n t) :=
    ((continuous_radialScoreIntegrand (polarize_lipschitz hf hn t).continuous).add
      ((continuous_radialScoreIntegrand (polarize_lipschitz hf hn t).continuous).comp
        (reflection_continuous n t))).sub
      ((continuous_radialScoreIntegrand hf.continuous).add
        ((continuous_radialScoreIntegrand hf.continuous).comp (reflection_continuous n t)))
  have hGI : (∫ x, radialScoreGain f n t x ∂lebesgue N) = 0 := by
    rw [radialScoreGain_integral n t hI hP, heq, sub_self, mul_zero]
  have hGae : radialScoreGain f n t =ᵐ[lebesgue N] 0 :=
    (integral_eq_zero_iff_of_nonneg (radialScoreGain_nonnegative f hn ht.le) hG).mp hGI
  have hGzero : radialScoreGain f n t = 0 :=
    MeasureTheory.Measure.eq_of_ae_eq hGae hGcont continuous_const
  have horder (x : Space N) (hx : t < ⟪n, x⟫_ℝ) : f (reflection n t x) ≤ f x := by
    have hgap : 0 < ‖reflection n t x‖ ^ 2 - ‖x‖ ^ 2 := by
      rw [reflection_norm_sq_gap hn]
      exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx)) (neg_pos.mpr ht)
    have hz : radialScoreGain f n t x = 0 := congrFun hGzero x
    rw [radialScoreGain_of_height_ge f hn hx.le] at hz
    have hmax : max (f x) (f (reflection n t x)) = f x :=
      sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hgap.ne')
    rw [← hmax]
    exact le_max_right _ _
  funext x
  by_cases hx : x ∈ side n t
  · simp only [polarize, if_pos hx, max_eq_left (horder x hx)]
  · by_cases hxe : ⟪n, x⟫_ℝ = t
    · simp only [polarize, if_neg hx, reflection_eq_self_of_height hn hxe, min_self]
    · have hrx : t < ⟪n, reflection n t x⟫_ℝ := by
        rw [reflection_height hn]
        have hxlt : ⟪n, x⟫_ℝ < t := lt_of_le_of_ne (le_of_not_gt hx) hxe
        linarith
      have hle := horder (reflection n t x) hrx
      rw [reflection_involutive n t x] at hle
      simp only [polarize, if_neg hx, min_eq_left hle]

/-- Max/min pair estimates pay actual uniform nonexpansion of the
polarization operator. No spatial regularity of the varying sequence is
assumed in this statement. -/
theorem polarize_tendstoUniformly {N : ℕ} {f : ℕ → Profile N} {v : Profile N}
    (h : TendstoUniformly f v atTop) (n : Space N) (t : ℝ) :
    TendstoUniformly (fun j => polarize n t (f j)) (polarize n t v) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro epsilon hepsilon
  filter_upwards [Metric.tendstoUniformly_iff.mp h epsilon hepsilon] with j hj
  intro x
  have hx : |v x - f j x| < epsilon := by simpa only [Real.dist_eq] using hj x
  have hr : |v (reflection n t x) - f j (reflection n t x)| < epsilon := by
    simpa only [Real.dist_eq] using hj (reflection n t x)
  by_cases hs : x ∈ side n t
  · simp only [polarize, if_pos hs, Real.dist_eq]
    exact (abs_max_sub_max_le_max _ _ _ _).trans_lt (max_lt hx hr)
  · simp only [polarize, if_neg hs, Real.dist_eq]
    exact (abs_min_sub_min_le_max _ _ _ _).trans_lt (max_lt hx hr)

/-- The actual score is continuous along the genuine uniformly converging
test sequence by dominated convergence on its SAME finite ball. -/
theorem radialScore_tendsto_of_uniform {N : ℕ} {f : ℕ → Profile N} {v : Profile N}
    {B R : ℝ} (hR : 0 ≤ R) (hc : ∀ j, Continuous (f j))
    (hB : ∀ j x, 0 ≤ f j x ∧ f j x ≤ B)
    (hsupport : ∀ j x, R < ‖x‖ → f j x = 0)
    (h : TendstoUniformly f v atTop) :
    Tendsto (fun j => radialScore (f j)) atTop (𝓝 (radialScore v)) := by
  classical
  let S : Set (Space N) := Metric.closedBall 0 R
  let bound : Profile N := S.indicator (fun _ => R ^ 2 * B)
  have hbI : Integrable bound (lebesgue N) :=
    (integrableOn_const (isCompact_closedBall (0 : Space N) R).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hbound (j : ℕ) : ∀ᵐ x ∂lebesgue N, ‖radialScoreIntegrand (f j) x‖ ≤ bound x := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ S
    · have hnorm : ‖x‖ ≤ R := by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hx
      have hsq := (sq_le_sq₀ (norm_nonneg x) hR).mpr hnorm
      change ‖radialScoreIntegrand (f j) x‖ ≤ S.indicator (fun _ => R ^ 2 * B) x
      rw [indicator_of_mem hx]
      simp only [radialScoreIntegrand, norm_mul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (sq_nonneg ‖x‖), abs_of_nonneg (hB j x).1]
      exact mul_le_mul hsq (hB j x).2 (hB j x).1 (sq_nonneg R)
    · have hxnorm : R < ‖x‖ := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      simp only [radialScoreIntegrand, hsupport j x hxnorm, mul_zero, norm_zero,
        bound, indicator_of_notMem hx, le_refl]
  exact tendsto_integral_of_dominated_convergence bound
    (fun j => (continuous_radialScoreIntegrand (hc j)).aestronglyMeasurable)
    hbI hbound (Eventually.of_forall fun x => (h.tendsto_at x).const_mul (-(‖x‖ ^ 2)))

end TfcTf000.CriticalProfile
end
end
