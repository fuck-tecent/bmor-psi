import Conjectures.Tfc.Tf029.CriticalProfileSchwarz
import Conjectures.Tfc.Tf000.PolarizationOrbit
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Sequences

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
