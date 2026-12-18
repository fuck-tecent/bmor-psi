import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.LocallyConvex.Separation
import Conjectures.ArxivProblems.KrzyzCoefficients.Part09

/-
Mira and contributors, Krzyz coefficient conjecture.
https://github.com/Mira-Cult/math/tree/7f4b795ce07c9d5318fa052b767281559d46b321/notes/analysis/krzyz/lean

MIT License

Copyright (c) 2026 Mira and the respective contributors

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the 'Software'), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial
portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

/- Original module Krzyz.HullClosed. -/
section SourceHullClosed

/-!
# From radial Fourier moments to a finite convex hull

Carathéodory's bound presents the hull as a finite union of compact
images. Separation then puts every positive weighted average of circle
vectors in the same hull. The radial limit uses its closedness.
-/

open Set MeasureTheory Filter Topology Complex
open scoped Real

section
noncomputable section
namespace Krzyz.Jet

private def weights (k : ℕ) : Set (Fin k → ℝ) :=
  Icc 0 1 ∩ {m | ∑ i, m i = 1}

private lemma weights_compact (k : ℕ) : IsCompact (weights k) := by
  apply IsCompact.inter_right isCompact_Icc
  exact isClosed_eq (by fun_prop) continuous_const

private def combinations (d k : ℕ) : Set (Fin d → ℂ) :=
  (fun a : (Fin k → ℝ) × (Fin k → ℂ) => ∑ i, a.1 i • vector d (a.2 i)) ''
    (weights k ×ˢ {v : Fin k → ℂ | ∀ i, ‖v i‖ = 1})

private lemma vector_continuous (d : ℕ) : Continuous (vector d) := by
  unfold vector
  fun_prop

private lemma combinations_compact (d k : ℕ) : IsCompact (combinations d k) := by
  have hunit : IsCompact {u : ℂ | ‖u‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : ℂ) 1
  have hvec : IsCompact {v : Fin k → ℂ | ∀ i, ‖v i‖ = 1} :=
    isCompact_pi_infinite (s := fun _ : Fin k => {u : ℂ | ‖u‖ = 1}) (fun _ => hunit)
  apply ((weights_compact k).prod hvec).image
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_fst).smul
    ((vector_continuous d).comp ((continuous_apply i).comp continuous_snd))

theorem isCompact_hull (d : ℕ) : IsCompact (hull d) := by
  have he : hull d = ⋃ k : Fin (dimension d + 1), combinations d k.val := by
    ext z
    rw [mem_iUnion]
    constructor
    · intro hz
      obtain ⟨k, hk, v, m, hv, hm, he, hs⟩ := hull_weights hz
      have hm1 : m ≤ 1 := by
        intro i
        exact (Finset.single_le_sum (f := m) (fun j _ => (hm j).le)
          (Finset.mem_univ i)).trans he.le
      have hm0 : 0 ≤ m := fun i => (hm i).le
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, (m, v), ⟨⟨⟨hm0, hm1⟩, he⟩, hv⟩, hs.symm⟩
    · rintro ⟨k, ⟨m, v⟩, ⟨⟨⟨hm, _⟩, he⟩, hv⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype m (fun i => vector d (v i)) hm he
        (fun i => ⟨v i, hv i, rfl⟩) rfl
  rw [he]
  exact isCompact_iUnion fun k => combinations_compact d k.val

private lemma direction_mem (d : ℕ) (t : ℝ) : vector d (direction t) ∈ hull d := by
  apply subset_convexHull ℝ _
  exact ⟨direction t, by simp [direction, Complex.norm_exp], rfl⟩

private lemma vector_curve_continuous (d : ℕ) :
    Continuous (fun t => vector d (direction t)) := by
  apply (vector_continuous d).comp
  unfold direction
  fun_prop

/-- Any continuous nonnegative density of positive total mass gives
a point of the hull. A strict separator would contradict monotonicity
of the scalar integral. -/
theorem weighted_average_mem (d : ℕ) {w : ℝ → ℝ} (hw : Continuous w)
    (hn : ∀ t, 0 ≤ w t) {a : ℝ} (ha : 0 < a)
    (he : (∫ t in (0 : ℝ)..2 * π, w t) = a) :
    a⁻¹ • (∫ t in (0 : ℝ)..2 * π, w t • vector d (direction t)) ∈ hull d := by
  by_contra hx
  obtain ⟨f, c, hf, hsep⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) (isCompact_hull d).isClosed hx
  let g (t : ℝ) := w t • vector d (direction t)
  have hg : Continuous g := hw.smul (vector_curve_continuous d)
  have hm : (∫ t in (0 : ℝ)..2 * π, f (g t)) ≤ ∫ t in (0 : ℝ)..2 * π, w t * c := by
    apply intervalIntegral.integral_mono_on (by positivity)
      ((f.continuous.comp hg).intervalIntegrable _ _)
      ((hw.mul continuous_const).intervalIntegrable _ _)
    intro t _
    change f (w t • vector d (direction t)) ≤ w t * c
    rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hf _ (direction_mem d t)).le (hn t)
  rw [f.intervalIntegral_comp_comm (hg.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, he] at hm
  rw [map_smul, smul_eq_mul] at hsep
  exact hsep.not_ge ((inv_mul_le_iff₀ ha).mpr hm)

private lemma circle_in_disk {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    circleMap 0 r t ∈ Metric.ball (0 : ℂ) 1 :=
  Metric.sphere_subset_ball hr.2 (circleMap_mem_sphere 0 hr.1.le t)

private lemma weight_continuous {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : Continuous (weight p r) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hd := hp.differentiableAt (Metric.isOpen_ball.mem_nhds (circle_in_disk hr t))
  exact Complex.continuous_re.continuousAt.comp
    (hd.continuousAt.comp (continuous_circleMap 0 r).continuousAt)

/-- Multiplying the `k`th moment by `r^k` gives the average over a
circle of radius `r`. Coordinate evaluation is real-linear. -/
theorem radial_moments_mem_hull {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (h0 : (∫ t in (0 : ℝ)..2 * π, weight p r t) = 2 * π * (p 0).re)
    (hm : ∀ k : ℕ, 1 ≤ k →
      (∫ t in (0 : ℝ)..2 * π, (weight p r t : ℂ) * direction t ^ k) =
        (π : ℂ) * r ^ k * coeff k p) (d : ℕ) :
    (fun i : Fin d => (r : ℂ) ^ ((i : ℕ) + 1) * moments p d i) ∈ hull d := by
  have hp0 := hpos 0 (Metric.mem_ball_self zero_lt_one)
  have hw := weight_continuous hp hr
  have he : (fun i : Fin d => (r : ℂ) ^ ((i : ℕ) + 1) * moments p d i) =
      (2 * π * (p 0).re)⁻¹ • (∫ t in (0 : ℝ)..2 * π, weight p r t • vector d (direction t)) := by
    have hi : IntervalIntegrable (fun t => weight p r t • vector d (direction t))
        volume (0 : ℝ) (2 * π) := (hw.smul (vector_curve_continuous d)).intervalIntegrable _ _
    funext i
    have hproj := (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℝ] ℂ).intervalIntegral_comp_comm hi
    simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, vector, Complex.real_smul] at hproj
    rw [Pi.smul_apply, Complex.real_smul, ← hproj, hm _ (Nat.succ_pos _), moments]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc := Complex.ofReal_ne_zero.mpr hp0.ne'
    push_cast
    field_simp
  rw [he]
  exact weighted_average_mem d hw
    (fun t => (hpos _ (circle_in_disk hr t)).le) (by positivity) h0

/-- The Fourier identities give all of the normalized moments at once
by passing to the limit `r → 1⁻` in the compact convex hull. -/
theorem moments_mem_hull {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re)
    (h0 : ∀ r ∈ Ioo (0 : ℝ) 1, (∫ t in (0 : ℝ)..2 * π, weight p r t) = 2 * π * (p 0).re)
    (hm : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
      (∫ t in (0 : ℝ)..2 * π, (weight p r t : ℂ) * direction t ^ k) =
        (π : ℂ) * r ^ k * coeff k p) (d : ℕ) :
    moments p d ∈ hull d := by
  let v (r : ℝ) : Fin d → ℂ := fun i => (r : ℂ) ^ ((i : ℕ) + 1) * moments p d i
  have hc : Continuous v := by
    unfold v
    fun_prop
  have hv : v 1 = moments p d := by
    funext i
    simp [v]
  have ht : Tendsto v (𝓝[<] (1 : ℝ)) (𝓝 (moments p d)) := by
    rw [← hv]
    exact tendsto_nhdsWithin_of_tendsto_nhds hc.continuousAt
  apply (isCompact_hull d).isClosed.mem_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  exact radial_moments_mem_hull hp hpos hr (h0 r hr) (hm r hr) d

end Krzyz.Jet
end
end

end SourceHullClosed

/- Original module Krzyz.MomentFourier. -/
section SourceMomentFourier

/-! Circle Fourier moments of holomorphic disk data. -/

open Set Filter Topology Complex ComplexConjugate MeasureTheory Metric
open scoped Interval
section
noncomputable section
namespace Krzyz.Jet

private theorem circle_eq (r t : ℝ) :
    circleMap 0 r t = (r : ℂ) * exp (I * (t : ℂ)) := by
  simp [circleMap, mul_comm]

private theorem circle_dir (r t : ℝ) :
    circleMap 0 r t * direction t = (r : ℂ) := by
  simp only [circleMap, zero_add, direction]
  rw [mul_comm (t : ℂ) I]
  rw [mul_assoc, ← Complex.exp_add]
  simp

private theorem circle_ne_zero {r : ℝ} (hr : 0 < r) (t : ℝ) :
    circleMap 0 r t ≠ 0 := by
  simp [circleMap, hr.ne']

private theorem circle_integrand_negative {r : ℝ} (hr : 0 < r)
    (p : ℂ → ℂ) (k : ℕ) (t : ℝ) :
    deriv (circleMap 0 r) t *
      ((1 / (circleMap 0 r t - 0) ^ (k + 1)) * p (circleMap 0 r t)) =
      I * (r : ℂ)⁻¹ ^ k * (p (circleMap 0 r t) * direction t ^ k) := by
  have hz := circle_ne_zero hr t
  have hc := circle_dir r t
  rw [deriv_circleMap]
  simp only [sub_zero]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpow : (circleMap 0 r t)^k * direction t ^ k = (r : ℂ)^k := by
    simpa only [mul_pow] using congrArg (fun z : ℂ => z ^ k) hc
  field_simp [hz, hrC]
  calc
    circleMap 0 r t * p (circleMap 0 r t) =
      circleMap 0 r t * p (circleMap 0 r t) *
        (((circleMap 0 r t)^k * direction t ^ k) * (1 / (r : ℂ))^k) := by
          rw [hpow]
          simp [hrC]
    _ = circleMap 0 r t ^ (k + 1) * p (circleMap 0 r t) *
        (1 / (r : ℂ))^k * direction t ^ k := by rw [pow_succ]; ring

private theorem circle_moment_p (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      p (circleMap 0 r t) * direction t ^ k) =
      (2 * Real.pi : ℂ) * (r : ℂ)^k * coeff k p := by
  have hd : DiffContOnCl ℂ p (Metric.ball (0 : ℂ) r) :=
    hp.diffContOnCl_ball (Metric.closedBall_subset_ball hr.2)
  have hc := hd.circleIntegral_one_div_sub_center_pow_smul hr.1 k
  have hcircle : (∮ z in C((0 : ℂ), r),
      (1 / (z - 0) ^ (k + 1)) • p z) =
      (I * (r : ℂ)⁻¹ ^ k) *
        (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          p (circleMap 0 r t) * direction t ^ k) := by
    rw [circleIntegral]
    simp only [smul_eq_mul]
    simp_rw [circle_integrand_negative hr.1 p k]
    rw [← intervalIntegral.integral_const_mul]
  rw [hcircle] at hc
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  have hfactor : I * (r : ℂ)⁻¹ ^ k ≠ 0 :=
    mul_ne_zero I_ne_zero (pow_ne_zero _ (inv_ne_zero hrC))
  apply mul_left_cancel₀ hfactor
  calc
    (I * (r : ℂ)⁻¹ ^ k) *
        (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          p (circleMap 0 r t) * direction t ^ k) =
        (2 * Real.pi * I / k.factorial) * iteratedDeriv k p 0 := by
          simpa only [smul_eq_mul] using hc
    _ = (I * (r : ℂ)⁻¹ ^ k) *
        ((2 * Real.pi : ℂ) * (r : ℂ)^k * coeff k p) := by
          unfold coeff
          field_simp [hrC]
          have hu : (r : ℂ)^k * (r : ℂ)⁻¹ ^ k = 1 := by
            rw [← mul_pow]
            simp [hrC]
          calc
            iteratedDeriv k p 0 / ↑k.factorial =
                ((r : ℂ)^k * (r : ℂ)⁻¹ ^ k) *
                  (iteratedDeriv k p 0 / ↑k.factorial) := by rw [hu]; ring
            _ = (r : ℂ)^k * ((r : ℂ)⁻¹ ^ k * iteratedDeriv k p 0) /
                  ↑k.factorial := by ring
            _ = iteratedDeriv k p 0 * (1 / (r : ℂ))^k * (r : ℂ)^k /
                  ↑k.factorial := by simp only [one_div]; ring

private theorem circle_integrand_positive {r : ℝ} (p : ℂ → ℂ)
    {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    deriv (circleMap 0 r) t *
      (p (circleMap 0 r t) * (circleMap 0 r t) ^ (k - 1)) =
      I * (r : ℂ)^k *
        (p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) := by
  rw [deriv_circleMap]
  calc
    circleMap 0 r t * I *
        (p (circleMap 0 r t) * (circleMap 0 r t) ^ (k - 1)) =
      I * p (circleMap 0 r t) *
        ((circleMap 0 r t) ^ (k - 1) * circleMap 0 r t) := by ring
    _ = I * p (circleMap 0 r t) * (circleMap 0 r t)^k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    _ = I * (r : ℂ)^k *
        (p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) := by
      rw [circle_eq, mul_pow]
      ring

private theorem circle_positive_zero (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) = 0 := by
  have hp' : DifferentiableOn ℂ
      (fun z : ℂ => p z * z^(k - 1)) (Metric.ball 0 1) :=
    hp.mul (by fun_prop)
  have hd : DiffContOnCl ℂ
      (fun z : ℂ => p z * z^(k - 1)) (Metric.ball 0 r) :=
    hp'.diffContOnCl_ball (Metric.closedBall_subset_ball hr.2)
  have hc := hd.circleIntegral_eq_zero hr.1.le
  have hcircle : (∮ z in C((0 : ℂ), r), p z * z^(k - 1)) =
      (I * (r : ℂ)^k) *
        (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) := by
    rw [circleIntegral]
    simp only [smul_eq_mul]
    simp_rw [circle_integrand_positive p hk]
    rw [← intervalIntegral.integral_const_mul]
  rw [hcircle] at hc
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero I_ne_zero (pow_ne_zero _ hrC))

private theorem conj_exp_direction (t : ℝ) :
    conj (exp (I * (t : ℂ))) = direction t := by
  rw [← Complex.exp_conj]
  simp [direction]

private theorem circle_conj_zero (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      conj (p (circleMap 0 r t)) * direction t ^ k) = 0 := by
  calc
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      conj (p (circleMap 0 r t)) * direction t ^ k) =
      ∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
        conj (p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) := by
        congr 1
        funext t
        rw [map_mul, map_pow, conj_exp_direction]
    _ = conj (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
        p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) := by
          rw [intervalIntegral.intervalIntegral_conj]
    _ = 0 := by rw [circle_positive_zero p hp hr hk]; simp

private theorem circle_continuous (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Continuous (fun t : ℝ => p (circleMap 0 r t)) := by
  have hmem (t : ℝ) : circleMap 0 r t ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_circleMap_zero,
      abs_of_pos hr.1] using hr.2
  have hc : Continuous (fun t : ℝ => circleMap 0 r t) := by fun_prop
  exact hp.continuousOn.comp_continuous hc hmem

/-- The zeroth circle moment of the real part of a holomorphic function. -/
theorem weight_mean (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi, weight p r t) =
      2 * Real.pi * (p 0).re := by
  have hmean : (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      p (circleMap 0 r t)) = (2 * Real.pi : ℂ) * p 0 := by
    simpa using circle_moment_p p hp hr 0
  have hc := circle_continuous p hp hr
  have hi : IntervalIntegrable (fun t : ℝ => p (circleMap 0 r t)) volume
      0 (2 * Real.pi) := hc.intervalIntegrable _ _
  have hre := intervalIntegral.intervalIntegral_re hi
  simp only [RCLike.re_eq_complex_re] at hre
  calc
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi, weight p r t) =
      (∫ t : ℝ in (0 : ℝ)..2 * Real.pi, p (circleMap 0 r t)).re := by
        simpa only [weight] using hre
    _ = 2 * Real.pi * (p 0).re := by
      rw [hmean]
      simp [Complex.mul_re]

private theorem two_re (z : ℂ) : (2 : ℂ) * (z.re : ℂ) = z + conj z := by
  apply Complex.ext
  · simp
    ring
  · simp

/-- Every positive Fourier moment of the circle weight is its Taylor coefficient. -/
theorem weight_moment (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (k : ℕ) (hk : 1 ≤ k) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      (weight p r t : ℂ) * direction t ^ k) =
      (Real.pi : ℂ) * (r : ℂ)^k * coeff k p := by
  have hcP := circle_continuous p hp hr
  have hcDir : Continuous (fun t : ℝ => direction t ^ k) := by
    unfold direction
    fun_prop
  have hiP : IntervalIntegrable
      (fun t : ℝ => p (circleMap 0 r t) * direction t ^ k) volume
      0 (2 * Real.pi) := (hcP.mul hcDir).intervalIntegrable _ _
  have hiConj : IntervalIntegrable
      (fun t : ℝ => conj (p (circleMap 0 r t)) * direction t ^ k) volume
      0 (2 * Real.pi) :=
    ((Complex.continuous_conj.comp hcP).mul hcDir).intervalIntegrable _ _
  have hpoint (t : ℝ) :
      (2 : ℂ) * ((weight p r t : ℂ) * direction t ^ k) =
      p (circleMap 0 r t) * direction t ^ k +
        conj (p (circleMap 0 r t)) * direction t ^ k := by
    rw [← add_mul, ← two_re]
    simp only [weight]
    ring
  have he : (2 : ℂ) * (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      (weight p r t : ℂ) * direction t ^ k) =
      (2 * Real.pi : ℂ) * (r : ℂ)^k * coeff k p := by
    calc
      _ = ∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          (2 : ℂ) * ((weight p r t : ℂ) * direction t ^ k) := by
            rw [intervalIntegral.integral_const_mul]
      _ = ∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          p (circleMap 0 r t) * direction t ^ k +
          conj (p (circleMap 0 r t)) * direction t ^ k := by
            congr 1
            funext t
            exact hpoint t
      _ = (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          p (circleMap 0 r t) * direction t ^ k) +
          (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          conj (p (circleMap 0 r t)) * direction t ^ k) :=
            intervalIntegral.integral_add hiP hiConj
      _ = (2 * Real.pi : ℂ) * (r : ℂ)^k * coeff k p := by
        rw [circle_moment_p p hp hr k, circle_conj_zero p hp hr hk]
        ring
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  calc
    (2 : ℂ) * (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      (weight p r t : ℂ) * direction t ^ k) =
      (2 * Real.pi : ℂ) * (r : ℂ)^k * coeff k p := he
    _ = (2 : ℂ) * ((Real.pi : ℂ) * (r : ℂ)^k * coeff k p) := by ring

end Krzyz.Jet
end
end

end SourceMomentFourier

/- Original module Krzyz.AtomicJets. -/
section SourceAtomicJets

/-!
# Exact finite representations

If the value at zero is positive real, the logarithm has no constant
phase. Take a finite representation of its moment vector and exponentiate.
No assumption of existence or atomicity of extremizers is involved.
-/

open Set Filter Topology Complex
open Krzyz.Trace
section
noncomputable section
namespace Krzyz.Jet

lemma normalized_log {f : ℂ → ℂ} (hf : Admissible f) (h0 : f 0 = (‖f 0‖ : ℂ)) :
    ∃ p : ℂ → ℂ, DifferentiableOn ℂ p (Metric.ball 0 1) ∧ (p 0).im = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re) ∧
      EqOn f (fun z => exp (-p z)) (Metric.ball 0 1) := by
  obtain ⟨ζ, p, hζ, hp, him, hpos, he⟩ := exists_log hf
  have hzero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hreal : ((p 0).re : ℂ) = p 0 := by apply Complex.ext <;> simp [him]
  have hphase : ζ = 1 := by
    apply mul_right_cancel₀ (Complex.exp_ne_zero (-p 0))
    rw [one_mul, ← he _ hzero, h0, he _ hzero, norm_mul, hζ, one_mul, Complex.norm_exp,
      Complex.neg_re, Complex.ofReal_exp, Complex.ofReal_neg, hreal]
  refine ⟨p, hp, him, hpos, ?_⟩
  intro z hz
  simp only [he z hz, hphase, one_mul]

theorem atomic_jets : AtomicJets := by
  intro d f hf h0
  obtain ⟨p, hp, him, hpos, he⟩ := normalized_log hf h0
  have hzero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have h := moments_mem_hull hp hpos (fun _ hr => weight_mean p hp hr)
    (fun _ hr => weight_moment p hp hr) d
  obtain ⟨k, hk, v, m, hv, hm, hs, hc⟩ := exists_atoms_of_mem_hull h him (hpos 0 hzero)
  refine ⟨k, hk, v, m, hv, hm, ?_⟩
  have ha := hp.analyticOnNhd Metric.isOpen_ball 0 hzero
  have hlocal : f =ᶠ[𝓝 (0 : ℂ)] fun z => exp (-p z) :=
    he.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzero)
  intro j hj
  refine Eq.trans ?_ (match_exp_neg_atom ha him hs hc j hj)
  unfold Krzyz.coeff
  rw [hlocal.iteratedDeriv_eq j]

end Krzyz.Jet
end
end

end SourceAtomicJets

/- Original module Krzyz.JetLimit. -/
section SourceJetLimit

/-!
# Passing from finite jets to one atomic configuration

When the support size and total mass have uniform upper bounds, the
attainable sequences of Taylor coefficients form a closed set in the
product topology. Each coefficient of a jet of increasing order is
eventually fixed.
-/

open Set Filter Topology
open Krzyz.Trace
section
noncomputable section
namespace Krzyz.Jet

/-- The same configuration can match every coefficient if each finite
jet admits a configuration with the same size and mass bounds. -/
theorem match_all {n : ℕ} {L : ℝ} {f : ℂ → ℂ}
    (h : ∀ d : ℕ, ∃ k, k ≤ n ∧ ∃ p ∈ Trace.domain k L,
      Match d f (Trace.atomFn 1 p.1 p.2)) :
    ∃ k, k ≤ n ∧ ∃ p ∈ Trace.domain k L,
      ∀ j : ℕ, coeff j f = coeff j (Trace.atomFn 1 p.1 p.2) := by
  let J (k : ℕ) (p : Params k) (j : ℕ) := coeff j (atomFn 1 p.1 p.2)
  have hc (k : ℕ) : Continuous (J k) := by
    apply continuous_pi
    intro j
    let normalizedParam : Params k → ℂ × Params k := fun p => (1, p)
    have hp : Continuous normalizedParam := continuous_const.prodMk continuous_id
    have hj := (continuous_atomFn_coeff k j).comp hp
    simpa only [normalizedParam, Function.comp_def, J] using hj
  have hclosed : IsClosed (⋃ k ∈ Iic n, J k '' domain k L) :=
    (finite_Iic n).isClosed_biUnion fun k _ => ((compact_domain k L).image (hc k)).isClosed
  choose k hk p hp hm using h
  have ht : Tendsto (fun d => J (k d) (p d)) atTop (𝓝 fun j => coeff j f) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with d hd using hm d j hd
  have hmem := hclosed.mem_of_tendsto ht (Eventually.of_forall fun d =>
    mem_iUnion₂.mpr ⟨k d, hk d, p d, hp d, rfl⟩)
  obtain ⟨m, hmn, q, hq, he⟩ := mem_iUnion₂.mp hmem
  exact ⟨m, hmn, q, hq, fun j => congrFun he.symm j⟩

end Krzyz.Jet
end
end

end SourceJetLimit

/- Original module Krzyz.SupportJet. -/
section SourceSupportJet

/-! Small atomic jet witnesses for normalized coefficient extremizers. -/

open Complex Set Filter Topology
section
noncomputable section
namespace Krzyz.Jet

/-- Every irredundant atomic representation of a normalized extremizer has at most
`n` nodes. -/
theorem card_le {n k : ℕ} {f : ℂ → ℂ} (a : Atoms k f)
    (hn : 1 ≤ n) (hf : IsExtremal n f) (hnorm : Normalized n f) : k ≤ n := by
  let S : Finset ℂ := Finset.univ.image a.node
  have hcard : S.card = k := by
    simp [S, Finset.card_image_of_injective _ a.distinct]
  have hz : ∀ z ∈ S, ‖z‖ = 1 ∧ tau n f z = 0 := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨a.unit i, a.tau_node hf hnorm i⟩
  exact hcard ▸ tau_zero_count hn hf hnorm S hz

/-- Atomic jets at any finite order may be chosen with at most `n` atoms for
an extremizer of the `n`th coefficient. -/
theorem small_jets {n : ℕ} {f : ℂ → ℂ} {L : ℝ}
    (hn : 1 ≤ n) (h : AtomicJets) (hf : IsExtremal n f)
    (hnorm : Normalized n f) (cut : Trace.Cutoff n L) (d : ℕ) :
    ∃ k, k ≤ n ∧ ∃ p ∈ Trace.domain k L,
      Match d f (Trace.atomFn 1 p.1 p.2) := by
  obtain ⟨K, _, v, m, hv, hm, hmatch⟩ :=
    h (max d n) f hf.1 hnorm.1
  let g : ℂ → ℂ := Trace.atomFn 1 v m
  have hpos : ∃ i : Fin K, 0 < m i := by
    by_contra hnone
    have hk : K = 0 := by
      by_contra hK
      exact hnone ⟨⟨0, Nat.pos_of_ne_zero hK⟩, hm _⟩
    have hzero : f 0 = g 0 := by
      simpa [Match, coeff_zero] using hmatch 0 (Nat.zero_le _)
    have hgzero : g 0 = 1 := by
      subst K
      simp [g, Trace.atomFn]
    have hfsmall := (hf.1.2 0 (Metric.mem_ball_self zero_lt_one)).2
    rw [hzero, hgzero] at hfsmall
    simp at hfsmall
  have hgadm : Admissible g :=
    Trace.atomFn_admissible 1 v m (by simp) hv (fun i => (hm i).le) hpos
  have hcoeff : coeff n f = coeff n g := hmatch n (Nat.le_max_right d n)
  have hgext : IsExtremal n g := by
    refine ⟨hgadm, ?_⟩
    intro q hq
    rw [← hcoeff]
    exact hf.2 q hq
  have hgnorm : Normalized n g := by
    constructor
    · have hzero : f 0 = g 0 := by
        simpa [Match, coeff_zero] using hmatch 0 (Nat.zero_le _)
      rw [← hzero]
      exact hnorm.1
    · rw [← hcoeff]
      exact hnorm.2
  obtain ⟨k, _, _, ⟨a⟩⟩ := Trace.compress hv (fun i => (hm i).le)
  have hkn : k ≤ n := card_le a hn hgext hgnorm
  refine ⟨k, hkn, (a.node, a.mass), cut.mem hn hgext a, ?_⟩
  have he : Trace.atomFn 1 a.node a.mass =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    change Trace.atomFn 1 a.node a.mass z = Trace.atomFn 1 v m z
    rw [a.repr z hz]
    simp [Trace.atomFn, Krzyz.herglotz]
  intro j hj
  have hjmatch := hmatch j (hj.trans (Nat.le_max_left d n))
  have hjcoeff : coeff j g = coeff j (Trace.atomFn 1 a.node a.mass) := by
    simp only [coeff, he.iteratedDeriv_eq j]
  exact hjmatch.trans hjcoeff

end Krzyz.Jet
end
end

end SourceSupportJet
