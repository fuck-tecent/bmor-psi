import Conjectures.Tfc.RedRadiusCompactGraph.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.Ascoli

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology Classical

namespace RedRadius

private def linRefl (n : X) : X ≃ₗᵢ[ℝ] X :=
  (ℝ ∙ n)ᗮ.reflection

private def refl (n : X) (t : ℝ) (x : X) : X :=
  linRefl n (x - t • n) + t • n

private def halfSide (n : X) (t : ℝ) : Set X :=
  {x : X | t < ⟪n, x⟫_ℝ}

private def polarize (n : X) (t : ℝ) (u : X → ℝ) (x : X) : ℝ :=
  if x ∈ halfSide n t then max (u x) (u (refl n t x))
  else min (u x) (u (refl n t x))

private lemma refl_involutive (n : X) (t : ℝ) : Function.Involutive (refl n t) := by
  intro x; simp [refl, linRefl]

private lemma refl_continuous (n : X) (t : ℝ) : Continuous (refl n t) :=
  ((linRefl n).continuous.comp (continuous_id.sub continuous_const)).add continuous_const

private lemma refl_measurableEmbedding (n : X) (t : ℝ) : MeasurableEmbedding (refl n t) := by
  have h : refl n t = (MeasurableEquiv.addRight (t • n)) ∘ (linRefl n).toMeasurableEquiv ∘
      (MeasurableEquiv.addRight (-(t • n))) := by
    ext x; simp [refl, sub_eq_add_neg]
  rw [h]
  exact (MeasurableEquiv.addRight (t • n)).measurableEmbedding.comp
    ((linRefl n).toMeasurableEquiv.measurableEmbedding.comp
      (MeasurableEquiv.addRight (-(t • n))).measurableEmbedding)

private lemma refl_measurePreserving (n : X) (t : ℝ) : MeasurePreserving (refl n t) μ μ := by
  have h1 : MeasurePreserving (linRefl n) μ μ := (linRefl n).measurePreserving
  have h2 : MeasurePreserving (fun x : X => x - t • n) μ μ := measurePreserving_sub_right volume (t • n)
  have h3 : MeasurePreserving (fun x : X => x + t • n) μ μ := measurePreserving_add_right volume (t • n)
  exact h3.comp (h1.comp h2)

private lemma refl_apply {n : X} (hn : ‖n‖ = 1) (t : ℝ) (x : X) :
    refl n t x = x - (2 * (⟪n, x⟫_ℝ - t)) • n := by
  unfold refl linRefl
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hn]
  simp only [RCLike.ofReal_one, one_pow, div_one, neg_sub, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hn, mul_one]
  rw [two_smul ℕ, ← add_smul, ← two_mul]
  abel

private lemma refl_height {n : X} (hn : ‖n‖ = 1) (t : ℝ) (x : X) :
    ⟪n, refl n t x⟫_ℝ = 2 * t - ⟪n, x⟫_ℝ := by
  rw [refl_apply hn]
  simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  ring

private lemma refl_sub_norm (n : X) (t : ℝ) (x y : X) :
    ‖refl n t x - refl n t y‖ = ‖x - y‖ := by
  have h : refl n t x - refl n t y = linRefl n (x - y) := by
    simp only [refl, map_sub]; abel
  rw [h, (linRefl n).norm_map]

private lemma cross_dist_sq {n : X} (hn : ‖n‖ = 1) (t : ℝ) (x y : X) :
    ‖x - refl n t y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * (⟪n, x⟫_ℝ - t) * (⟪n, y⟫_ℝ - t) := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, refl_apply hn]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, sq_abs, hn, one_pow, mul_one]
  rw [real_inner_comm x n, real_inner_comm y n]
  ring

private lemma norm_refl_sq_sub {n : X} (hn : ‖n‖ = 1) (t : ℝ) (x : X) :
    ‖refl n t x‖ ^ 2 - ‖x‖ ^ 2 = -4 * t * (⟪n, x⟫_ℝ - t) := by
  have h := cross_dist_sq hn t 0 x
  simp only [zero_sub, norm_neg, inner_zero_right] at h
  linarith

private lemma polarize_pair_sum {n : X} (hn : ‖n‖ = 1) (t : ℝ) (u : X → ℝ) (φ : ℝ → ℝ) (x : X) :
    φ (polarize n t u x) + φ (polarize n t u (refl n t x)) = φ (u x) + φ (u (refl n t x)) := by
  unfold polarize
  have hinv := refl_involutive n t x
  rw [hinv]
  have hh := refl_height hn t x
  rcases lt_trichotomy t ⟪n, x⟫_ℝ with hlt | heq | hgt
  · have h1 : x ∈ halfSide n t := hlt
    have h2 : refl n t x ∉ halfSide n t := by
      show ¬ (t < ⟪n, refl n t x⟫_ℝ); rw [hh]; linarith
    simp only [h1, h2, ite_true, ite_false]
    rcases le_total (u x) (u (refl n t x)) with hle | hle
    · rw [max_eq_right hle, min_eq_right hle, add_comm]
    · rw [max_eq_left hle, min_eq_left hle]
  · have hfix : refl n t x = x := by rw [refl_apply hn, ← heq]; simp
    have hnot : x ∉ halfSide n t := by show ¬ (t < ⟪n, x⟫_ℝ); linarith
    simp only [hfix, hnot, ite_false, min_self]
  · have h1 : x ∉ halfSide n t := by show ¬ (t < ⟪n, x⟫_ℝ); linarith
    have h2 : refl n t x ∈ halfSide n t := by show t < ⟪n, refl n t x⟫_ℝ; rw [hh]; linarith
    simp only [h1, h2, ite_true, ite_false]
    rcases le_total (u x) (u (refl n t x)) with hle | hle
    · rw [min_eq_left hle, max_eq_left hle]
    · rw [min_eq_right hle, max_eq_right hle, add_comm]

private lemma integral_polarize_comp {n : X} (hn : ‖n‖ = 1) (t : ℝ) {u : X → ℝ} {φ : ℝ → ℝ}
    (hu : Integrable (fun x => φ (u x)) μ)
    (hp : Integrable (fun x => φ (polarize n t u x)) μ) :
    ∫ x : X, φ (polarize n t u x) = ∫ x : X, φ (u x) := by
  have hmp := refl_measurePreserving n t
  have hemb := refl_measurableEmbedding n t
  have hu_r : Integrable (fun x => φ (u (refl n t x))) μ :=
    (hmp.integrable_comp_emb hemb (g := fun y => φ (u y))).mpr hu
  have hp_r : Integrable (fun x => φ (polarize n t u (refl n t x))) μ :=
    (hmp.integrable_comp_emb hemb (g := fun y => φ (polarize n t u y))).mpr hp
  have heq_p : ∫ x : X, φ (polarize n t u (refl n t x)) = ∫ x : X, φ (polarize n t u x) :=
    hmp.integral_comp hemb (fun y => φ (polarize n t u y))
  have heq_u : ∫ x : X, φ (u (refl n t x)) = ∫ x : X, φ (u x) :=
    hmp.integral_comp hemb (fun y => φ (u y))
  have hsum : ∫ x : X, (φ (polarize n t u x) + φ (polarize n t u (refl n t x))) =
      ∫ x : X, (φ (u x) + φ (u (refl n t x))) :=
    integral_congr_ae (Eventually.of_forall fun x => polarize_pair_sum hn t u φ x)
  rw [integral_add hp hp_r, integral_add hu hu_r, heq_p, heq_u] at hsum
  linarith

private lemma polarize_lipschitz {n : X} (hn : ‖n‖ = 1) (t : ℝ) {u : X → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : X, |u x - u y| ≤ L * ‖x - y‖) :
    ∀ x y : X, |polarize n t u x - polarize n t u y| ≤ L * ‖x - y‖ := by
  have hmax_sub : ∀ a b c d : ℝ, |max a b - max c d| ≤ max |a - c| |b - d| := by
    intro a b c d
    rw [abs_le]
    constructor
    · have h1 := neg_abs_le (a - c)
      have h2 := neg_abs_le (b - d)
      have := le_max_left |a - c| |b - d|
      have := le_max_right |a - c| |b - d|
      rcases le_total c d with hcd | hcd
      · rw [max_eq_right hcd]; linarith [le_max_right a b]
      · rw [max_eq_left hcd]; linarith [le_max_left a b]
    · have h1 := le_abs_self (a - c)
      have h2 := le_abs_self (b - d)
      have := le_max_left |a - c| |b - d|
      have := le_max_right |a - c| |b - d|
      rcases le_total a b with hab | hab
      · rw [max_eq_right hab]; linarith [le_max_right c d]
      · rw [max_eq_left hab]; linarith [le_max_left c d]
  have hmin_sub : ∀ a b c d : ℝ, |min a b - min c d| ≤ max |a - c| |b - d| := by
    intro a b c d
    rw [abs_le]
    constructor
    · have h1 := neg_abs_le (a - c)
      have h2 := neg_abs_le (b - d)
      have := le_max_left |a - c| |b - d|
      have := le_max_right |a - c| |b - d|
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab]; linarith [min_le_left c d]
      · rw [min_eq_right hab]; linarith [min_le_right c d]
    · have h1 := le_abs_self (a - c)
      have h2 := le_abs_self (b - d)
      have := le_max_left |a - c| |b - d|
      have := le_max_right |a - c| |b - d|
      rcases le_total c d with hcd | hcd
      · rw [min_eq_left hcd]; linarith [min_le_left a b]
      · rw [min_eq_right hcd]; linarith [min_le_right a b]
  intro x y
  unfold polarize
  by_cases hx : x ∈ halfSide n t <;> by_cases hy : y ∈ halfSide n t
  · simp only [hx, hy, ite_true]
    calc |max (u x) (u (refl n t x)) - max (u y) (u (refl n t y))|
        ≤ max |u x - u y| |u (refl n t x) - u (refl n t y)| := hmax_sub _ _ _ _
      _ ≤ L * ‖x - y‖ := max_le (hlip x y) (by simpa only [refl_sub_norm] using hlip (refl n t x) (refl n t y))
  · simp only [hx, hy, ite_true, ite_false]
    have hx' : t < ⟪n, x⟫_ℝ := hx
    have hy' : ⟪n, y⟫_ℝ ≤ t := not_lt.mp hy
    have hcross1 : ‖x - refl n t y‖ ≤ ‖x - y‖ := by
      have hgap := cross_dist_sq hn t x y
      have hnonpos : 4 * (⟪n, x⟫_ℝ - t) * (⟪n, y⟫_ℝ - t) ≤ 0 := by nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    have hcross2 : ‖refl n t x - y‖ ≤ ‖x - y‖ := by
      have h := cross_dist_sq hn t y x
      have hnonpos : 4 * (⟪n, y⟫_ℝ - t) * (⟪n, x⟫_ℝ - t) ≤ 0 := by nlinarith
      rw [norm_sub_rev (refl n t x) y, norm_sub_rev x y]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    have hac : |u x - u y| ≤ L * ‖x - y‖ := hlip x y
    have hbd : |u (refl n t x) - u (refl n t y)| ≤ L * ‖x - y‖ := by
      simpa only [refl_sub_norm] using hlip (refl n t x) (refl n t y)
    have had : |u x - u (refl n t y)| ≤ L * ‖x - y‖ :=
      (hlip x (refl n t y)).trans (mul_le_mul_of_nonneg_left hcross1 hL)
    have hbc : |u (refl n t x) - u y| ≤ L * ‖x - y‖ :=
      (hlip (refl n t x) y).trans (mul_le_mul_of_nonneg_left hcross2 hL)
    rw [abs_le]
    rw [abs_le] at hac hbd had hbc
    constructor
    · rcases le_total (u x) (u (refl n t x)) with h1 | h1 <;>
        rcases le_total (u y) (u (refl n t y)) with h2 | h2 <;>
        simp [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h1, h2] <;> linarith
    · rcases le_total (u x) (u (refl n t x)) with h1 | h1 <;>
        rcases le_total (u y) (u (refl n t y)) with h2 | h2 <;>
        simp [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h1, h2] <;> linarith
  · simp only [hx, hy, ite_true, ite_false]
    have hx' : ⟪n, x⟫_ℝ ≤ t := not_lt.mp hx
    have hy' : t < ⟪n, y⟫_ℝ := hy
    have hcross1 : ‖x - refl n t y‖ ≤ ‖x - y‖ := by
      have hgap := cross_dist_sq hn t x y
      have hnonpos : 4 * (⟪n, x⟫_ℝ - t) * (⟪n, y⟫_ℝ - t) ≤ 0 := by nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    have hcross2 : ‖refl n t x - y‖ ≤ ‖x - y‖ := by
      have h := cross_dist_sq hn t y x
      have hnonpos : 4 * (⟪n, y⟫_ℝ - t) * (⟪n, x⟫_ℝ - t) ≤ 0 := by nlinarith
      rw [norm_sub_rev (refl n t x) y, norm_sub_rev x y]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    have hac : |u x - u y| ≤ L * ‖x - y‖ := hlip x y
    have hbd : |u (refl n t x) - u (refl n t y)| ≤ L * ‖x - y‖ := by
      simpa only [refl_sub_norm] using hlip (refl n t x) (refl n t y)
    have had : |u x - u (refl n t y)| ≤ L * ‖x - y‖ :=
      (hlip x (refl n t y)).trans (mul_le_mul_of_nonneg_left hcross1 hL)
    have hbc : |u (refl n t x) - u y| ≤ L * ‖x - y‖ :=
      (hlip (refl n t x) y).trans (mul_le_mul_of_nonneg_left hcross2 hL)
    rw [abs_le]
    rw [abs_le] at hac hbd had hbc
    constructor
    · rcases le_total (u x) (u (refl n t x)) with h1 | h1 <;>
        rcases le_total (u y) (u (refl n t y)) with h2 | h2 <;>
        simp [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h1, h2] <;> linarith
    · rcases le_total (u x) (u (refl n t x)) with h1 | h1 <;>
        rcases le_total (u y) (u (refl n t y)) with h2 | h2 <;>
        simp [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h1, h2] <;> linarith
  · simp only [hx, hy, ite_false]
    calc |min (u x) (u (refl n t x)) - min (u y) (u (refl n t y))|
        ≤ max |u x - u y| |u (refl n t x) - u (refl n t y)| := hmin_sub _ _ _ _
      _ ≤ L * ‖x - y‖ := max_le (hlip x y) (by simpa only [refl_sub_norm] using hlip (refl n t x) (refl n t y))

private lemma polarize_support {n : X} (hn : ‖n‖ = 1) {t : ℝ} (ht : t < 0)
    {u : X → ℝ} {R : ℝ} (hnn : ∀ x, 0 ≤ u x) (hsupp : ∀ x, R ≤ ‖x‖ → u x = 0) :
    ∀ x, R ≤ ‖x‖ → polarize n t u x = 0 := by
  intro x hx
  unfold polarize
  split_ifs with hside
  · have hgt : t < ⟪n, x⟫_ℝ := hside
    have hsq := norm_refl_sq_sub hn t x
    have hpos : 0 < -4 * t * (⟪n, x⟫_ℝ - t) := by nlinarith
    have hnorm : ‖x‖ ≤ ‖refl n t x‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    rw [hsupp x hx, hsupp (refl n t x) (hx.trans hnorm), max_self]
  · rw [hsupp x hx, min_eq_left (hnn (refl n t x))]

private lemma polarize_bounds (n : X) (t : ℝ) {u : X → ℝ} {M : ℝ}
    (hb : ∀ x, 0 ≤ u x ∧ u x ≤ M) :
    ∀ x, 0 ≤ polarize n t u x ∧ polarize n t u x ≤ M := by
  intro x
  unfold polarize
  split_ifs
  · exact ⟨le_max_of_le_left (hb x).1, max_le (hb x).2 (hb (refl n t x)).2⟩
  · exact ⟨le_min (hb x).1 (hb (refl n t x)).1, (min_le_left _ _).trans (hb x).2⟩

private lemma quartet_ineq {k1 k2 a b c d : ℝ} (hk : k2 ≤ k1) :
    k1 * (a * c + b * d) + k2 * (a * d + b * c) ≤
      k1 * (max a b * max c d + min a b * min c d) +
        k2 * (max a b * min c d + min a b * max c d) := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · rw [max_eq_right hab, min_eq_left hab, max_eq_right hcd, min_eq_left hcd]; linarith
  · rw [max_eq_right hab, min_eq_left hab, max_eq_left hcd, min_eq_right hcd]
    have h1 : 0 ≤ (b - a) * (c - d) := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)
    have h2 : 0 ≤ (k1 - k2) * ((b - a) * (c - d)) := mul_nonneg (sub_nonneg.mpr hk) h1
    linarith
  · rw [max_eq_left hab, min_eq_right hab, max_eq_right hcd, min_eq_left hcd]
    have h1 : 0 ≤ (a - b) * (d - c) := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)
    have h2 : 0 ≤ (k1 - k2) * ((a - b) * (d - c)) := mul_nonneg (sub_nonneg.mpr hk) h1
    linarith
  · rw [max_eq_left hab, min_eq_right hab, max_eq_left hcd, min_eq_right hcd]

private lemma D_polarize_ge {n : X} (hn : ‖n‖ = 1) (t : ℝ) {u : X → ℝ} {q : ℝ} (hq : 9 ≤ q)
    (hnn : ∀ x, 0 ≤ u x) (hu2 : MemLp u 2 μ) (huq : MemLp u (ENNReal.ofReal q) μ)
    (hp2 : MemLp (polarize n t u) 2 μ) (hpq : MemLp (polarize n t u) (ENNReal.ofReal q) μ) :
    D u ≤ D (polarize n t u) := by
  rw [D_eq_prod hq hu2 huq, D_eq_prod hq hp2 hpq]
  let f : X → ℝ := fun x => |u x| ^ (6 : ℝ)
  let fp : X → ℝ := fun x => |polarize n t u x| ^ (6 : ℝ)
  have hfp_eq : ∀ x : X, fp x = polarize n t f x := by
    intro x
    dsimp only [fp, f, polarize]
    have hmono : MonotoneOn (fun r : ℝ => r ^ (6 : ℝ)) (Ici 0) :=
      fun a ha b hb hab => Real.rpow_le_rpow ha hab (by norm_num)
    split_ifs
    · rw [abs_of_nonneg (le_max_of_le_left (hnn x)), abs_of_nonneg (hnn x),
        abs_of_nonneg (hnn (refl n t x))]
      rcases le_total (u x) (u (refl n t x)) with h | h
      · rw [max_eq_right h, max_eq_right (hmono (hnn x) (hnn (refl n t x)) h)]
      · rw [max_eq_left h, max_eq_left (hmono (hnn (refl n t x)) (hnn x) h)]
    · rw [abs_of_nonneg (le_min (hnn x) (hnn (refl n t x))), abs_of_nonneg (hnn x),
        abs_of_nonneg (hnn (refl n t x))]
      rcases le_total (u x) (u (refl n t x)) with h | h
      · rw [min_eq_left h, min_eq_left (hmono (hnn x) (hnn (refl n t x)) h)]
      · rw [min_eq_right h, min_eq_right (hmono (hnn (refl n t x)) (hnn x) h)]
  let G : (X → ℝ) → X × X → ℝ := fun g z => K (z.1 - z.2) * (g z.1 * g z.2)
  have hint_f : Integrable (G f) (μ.prod μ) :=
    (hls_spec (memLp_abs_pow_six hq hu2 huq) (memLp_abs_pow_six hq hu2 huq)).1
  have hint_fp : Integrable (G fp) (μ.prod μ) :=
    (hls_spec (memLp_abs_pow_six hq hp2 hpq) (memLp_abs_pow_six hq hp2 hpq)).1
  have hmp := refl_measurePreserving n t
  have hemb := refl_measurableEmbedding n t
  have hmp_l : MeasurePreserving (fun z : X × X => (refl n t z.1, z.2)) (μ.prod μ) (μ.prod μ) :=
    hmp.prod (MeasurePreserving.id μ)
  have hmp_r : MeasurePreserving (fun z : X × X => (z.1, refl n t z.2)) (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).prod hmp
  have hmp_b : MeasurePreserving (fun z : X × X => (refl n t z.1, refl n t z.2)) (μ.prod μ) (μ.prod μ) :=
    hmp.prod hmp
  have hemb_l : MeasurableEmbedding (fun z : X × X => (refl n t z.1, z.2)) :=
    hemb.prodMap MeasurableEmbedding.id
  have hemb_r : MeasurableEmbedding (fun z : X × X => (z.1, refl n t z.2)) :=
    MeasurableEmbedding.id.prodMap hemb
  have hemb_b : MeasurableEmbedding (fun z : X × X => (refl n t z.1, refl n t z.2)) :=
    hemb.prodMap hemb
  let orb : (X → ℝ) → X × X → ℝ := fun g z =>
    G g z + G g (refl n t z.1, z.2) + G g (z.1, refl n t z.2) + G g (refl n t z.1, refl n t z.2)
  have horb_int : ∀ g, Integrable (G g) (μ.prod μ) → Integrable (orb g) (μ.prod μ) := fun g hg =>
    ((hg.add ((hmp_l.integrable_comp_emb hemb_l (g := G g)).mpr hg)).add
      ((hmp_r.integrable_comp_emb hemb_r (g := G g)).mpr hg)).add
      ((hmp_b.integrable_comp_emb hemb_b (g := G g)).mpr hg)
  have horb_eq : ∀ g, Integrable (G g) (μ.prod μ) →
      ∫ z : X × X, orb g z ∂(μ.prod μ) = 4 * ∫ z : X × X, G g z ∂(μ.prod μ) := by
    intro g hg
    have hl : Integrable (fun z : X × X => G g (refl n t z.1, z.2)) (μ.prod μ) :=
      (hmp_l.integrable_comp_emb hemb_l (g := G g)).mpr hg
    have hr : Integrable (fun z : X × X => G g (z.1, refl n t z.2)) (μ.prod μ) :=
      (hmp_r.integrable_comp_emb hemb_r (g := G g)).mpr hg
    have hb : Integrable (fun z : X × X => G g (refl n t z.1, refl n t z.2)) (μ.prod μ) :=
      (hmp_b.integrable_comp_emb hemb_b (g := G g)).mpr hg
    have h1 := hmp_l.integral_comp hemb_l (G g)
    have h2 := hmp_r.integral_comp hemb_r (G g)
    have h3 := hmp_b.integral_comp hemb_b (G g)
    have hsum1 := integral_add hg hl
    have hsum2 := integral_add (hg.add hl) hr
    have hsum3 := integral_add ((hg.add hl).add hr) hb
    dsimp only [Pi.add_apply] at hsum1 hsum2 hsum3
    change (∫ z : X × X, ((G g z + G g (refl n t z.1, z.2)) + G g (z.1, refl n t z.2)) +
        G g (refl n t z.1, refl n t z.2) ∂(μ.prod μ)) = _
    rw [hsum3, hsum2, hsum1, h1, h2, h3]
    ring
  -- Null sets: z.1 = z.2, z.1 = refl n t z.2, ⟪n, z.1⟫ = t, ⟪n, z.2⟫ = t
  have hae_ne1 : ∀ᵐ z : X × X ∂(μ.prod μ), z.1 ≠ z.2 := by
    have hm : MeasurableSet {z : X × X | z.1 ≠ z.2} :=
      (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet
    rw [Measure.ae_prod_iff_ae_ae hm]
    exact Eventually.of_forall fun x =>
      ((volume : Measure X).ae_ne x).mono fun y hy => hy.symm
  have hae_ne2 : ∀ᵐ z : X × X ∂(μ.prod μ), z.1 ≠ refl n t z.2 := by
    have hm : MeasurableSet {z : X × X | z.1 ≠ refl n t z.2} :=
      (isClosed_eq continuous_fst ((refl_continuous n t).comp continuous_snd)).isOpen_compl.measurableSet
    rw [Measure.ae_prod_iff_ae_ae hm]
    exact Eventually.of_forall fun x =>
      ((volume : Measure X).ae_ne (refl n t x)).mono fun y hy h =>
        hy (by rw [← refl_involutive n t y, ← h])
  have hplane_null : μ {x : X | ⟪n, x⟫_ℝ = t} = 0 := by
    let S : Submodule ℝ X := (ℝ ∙ n)ᗮ
    have hproper : S ≠ ⊤ := by
      intro htop
      have hnS : n ∈ S := htop ▸ Submodule.mem_top
      have h0 : ⟪n, n⟫_ℝ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hnS)
      rw [real_inner_self_eq_norm_sq, hn] at h0
      norm_num at h0
    have hsub : {x : X | ⟪n, x⟫_ℝ = t} = (fun x => x + t • n) '' (S : Set X) := by
      ext x
      simp only [mem_setOf_eq, mem_image, SetLike.mem_coe, S,
        Submodule.mem_orthogonal_singleton_iff_inner_right]
      constructor
      · intro hx
        refine ⟨x - t • n, ?_, by abel⟩
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, hx, sub_self]
      · rintro ⟨y, hy, rfl⟩
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, hy, zero_add]
    rw [hsub]
    have hmp_add : MeasurePreserving (fun x : X => x + t • n) μ μ := measurePreserving_add_right volume (t • n)
    have hpre : (fun x : X => x + t • n) ⁻¹' ((fun x : X => x + t • n) '' (S : Set X)) = (S : Set X) := by
      ext y; simp [add_left_inj]
    rw [← hmp_add.measure_preimage (MeasurableSet.nullMeasurableSet (by
      rw [← hsub]; exact isClosed_eq (continuous_const.inner continuous_id) continuous_const |>.measurableSet)), hpre]
    exact Measure.addHaar_submodule μ S hproper
  have hae_h1 : ∀ᵐ z : X × X ∂(μ.prod μ), ⟪n, z.1⟫_ℝ ≠ t := by
    have h1 : ∀ᵐ x : X ∂μ, ⟪n, x⟫_ℝ ≠ t := by rwa [ae_iff, show {x : X | ¬ ⟪n, x⟫_ℝ ≠ t} = {x : X | ⟪n, x⟫_ℝ = t} by ext x; simp]
    exact Measure.quasiMeasurePreserving_fst.ae h1
  have hae_h2 : ∀ᵐ z : X × X ∂(μ.prod μ), ⟪n, z.2⟫_ℝ ≠ t := by
    have h1 : ∀ᵐ x : X ∂μ, ⟪n, x⟫_ℝ ≠ t := by rwa [ae_iff, show {x : X | ¬ ⟪n, x⟫_ℝ ≠ t} = {x : X | ⟪n, x⟫_ℝ = t} by ext x; simp]
    exact Measure.quasiMeasurePreserving_snd.ae h1
  have horb_le : ∀ᵐ z : X × X ∂(μ.prod μ), orb f z ≤ orb fp z := by
    filter_upwards [hae_ne1, hae_ne2, hae_h1, hae_h2] with z hne1 hne2 hh1 hh2
    obtain ⟨x, y⟩ := z
    dsimp only [orb, G]
    have hk_eq1 : K (refl n t x - refl n t y) = K (x - y) := by
      unfold K
      have hne : refl n t x - refl n t y ≠ 0 := by
        intro h0; exact hne1 (refl_involutive n t |>.injective (sub_eq_zero.mp h0))
      have hne' : x - y ≠ 0 := sub_ne_zero.mpr hne1
      simp only [hne, hne', ite_false, refl_sub_norm]
    have hk_eq2 : K (refl n t x - y) = K (x - refl n t y) := by
      have h1 : refl n t x - y = refl n t x - refl n t (refl n t y) := by rw [refl_involutive]
      rw [h1]
      unfold K
      have hne' : x - refl n t y ≠ 0 := sub_ne_zero.mpr hne2
      have hne : refl n t x - refl n t (refl n t y) ≠ 0 := by
        intro h0; exact hne2 (refl_involutive n t |>.injective (sub_eq_zero.mp h0))
      simp only [hne, hne', ite_false, refl_sub_norm]
    rw [hk_eq1, hk_eq2, hfp_eq x, hfp_eq y, hfp_eq (refl n t x), hfp_eq (refl n t y)]
    have hinvx := refl_involutive n t x
    have hinvy := refl_involutive n t y
    have hrx : ⟪n, refl n t x⟫_ℝ = 2 * t - ⟪n, x⟫_ℝ := refl_height hn t x
    have hry : ⟪n, refl n t y⟫_ℝ = 2 * t - ⟪n, y⟫_ℝ := refl_height hn t y
    have hK_mono : ∀ u v : X, u ≠ 0 → v ≠ 0 → ‖u‖ ≤ ‖v‖ → K v ≤ K u := by
      intro u v hu hv hle
      unfold K
      simp only [hu, hv, ite_false]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hu) hle (by norm_num)) cK_pos.le
    rcases lt_or_gt_of_ne hh1 with hx_lt | hx_gt <;> rcases lt_or_gt_of_ne hh2 with hy_lt | hy_gt
    · -- both < t
      have hx1 : x ∉ halfSide n t := not_lt.mpr hx_lt.le
      have hx2 : refl n t x ∈ halfSide n t := by show t < ⟪n, refl n t x⟫_ℝ; linarith
      have hy1 : y ∉ halfSide n t := not_lt.mpr hy_lt.le
      have hy2 : refl n t y ∈ halfSide n t := by show t < ⟪n, refl n t y⟫_ℝ; linarith
      have hdist : ‖x - y‖ ≤ ‖x - refl n t y‖ := by
        have hgap := cross_dist_sq hn t x y
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)
      have hk : K (x - refl n t y) ≤ K (x - y) :=
        hK_mono (x - y) (x - refl n t y) (sub_ne_zero.mpr hne1) (sub_ne_zero.mpr hne2) hdist
      simp only [polarize, hx1, hx2, hy1, hy2, hinvx, hinvy, ite_true, ite_false]
      rw [max_comm (f (refl n t x)) (f x), max_comm (f (refl n t y)) (f y)]
      have hq := quartet_ineq (a := f x) (b := f (refl n t x)) (c := f y) (d := f (refl n t y)) hk
      linarith
    · -- x < t, y > t
      have hx1 : x ∉ halfSide n t := not_lt.mpr hx_lt.le
      have hx2 : refl n t x ∈ halfSide n t := by show t < ⟪n, refl n t x⟫_ℝ; linarith
      have hy1 : y ∈ halfSide n t := hy_gt
      have hy2 : refl n t y ∉ halfSide n t := by show ¬ (t < ⟪n, refl n t y⟫_ℝ); linarith
      have hdist : ‖x - refl n t y‖ ≤ ‖x - y‖ := by
        have hgap := cross_dist_sq hn t x y
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)
      have hk : K (x - y) ≤ K (x - refl n t y) :=
        hK_mono (x - refl n t y) (x - y) (sub_ne_zero.mpr hne2) (sub_ne_zero.mpr hne1) hdist
      simp only [polarize, hx1, hx2, hy1, hy2, hinvx, hinvy, ite_true, ite_false]
      rw [max_comm (f (refl n t x)) (f x), max_comm (f y) (f (refl n t y))]
      have hq := quartet_ineq (a := f x) (b := f (refl n t x)) (c := f (refl n t y)) (d := f y) hk
      linarith
    · -- x > t, y < t
      have hx1 : x ∈ halfSide n t := hx_gt
      have hx2 : refl n t x ∉ halfSide n t := by show ¬ (t < ⟪n, refl n t x⟫_ℝ); linarith
      have hy1 : y ∉ halfSide n t := not_lt.mpr hy_lt.le
      have hy2 : refl n t y ∈ halfSide n t := by show t < ⟪n, refl n t y⟫_ℝ; linarith
      have hdist : ‖x - refl n t y‖ ≤ ‖x - y‖ := by
        have hgap := cross_dist_sq hn t x y
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)
      have hk : K (x - y) ≤ K (x - refl n t y) :=
        hK_mono (x - refl n t y) (x - y) (sub_ne_zero.mpr hne2) (sub_ne_zero.mpr hne1) hdist
      simp only [polarize, hx1, hx2, hy1, hy2, hinvx, hinvy, ite_true, ite_false]
      rw [min_comm (f (refl n t x)) (f x), min_comm (f y) (f (refl n t y))]
      have hq := quartet_ineq (a := f x) (b := f (refl n t x)) (c := f (refl n t y)) (d := f y) hk
      linarith
    · -- both > t
      have hx1 : x ∈ halfSide n t := hx_gt
      have hx2 : refl n t x ∉ halfSide n t := by show ¬ (t < ⟪n, refl n t x⟫_ℝ); linarith
      have hy1 : y ∈ halfSide n t := hy_gt
      have hy2 : refl n t y ∉ halfSide n t := by show ¬ (t < ⟪n, refl n t y⟫_ℝ); linarith
      have hdist : ‖x - y‖ ≤ ‖x - refl n t y‖ := by
        have hgap := cross_dist_sq hn t x y
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)
      have hk : K (x - refl n t y) ≤ K (x - y) :=
        hK_mono (x - y) (x - refl n t y) (sub_ne_zero.mpr hne1) (sub_ne_zero.mpr hne2) hdist
      simp only [polarize, hx1, hx2, hy1, hy2, hinvx, hinvy, ite_true, ite_false]
      rw [min_comm (f (refl n t x)) (f x), min_comm (f (refl n t y)) (f y)]
      have hq := quartet_ineq (a := f x) (b := f (refl n t x)) (c := f y) (d := f (refl n t y)) hk
      linarith
  have hint_le := integral_mono_ae (horb_int f hint_f) (horb_int fp hint_fp) horb_le
  rw [horb_eq f hint_f, horb_eq fp hint_fp] at hint_le
  linarith

private def extBall (R : ℝ) (v : C(Metric.closedBall (0 : X) R, ℝ)) (x : X) : ℝ :=
  if hx : x ∈ Metric.closedBall (0 : X) R then v ⟨x, hx⟩ else 0

private lemma extBall_lipschitz {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (v : C(Metric.closedBall (0 : X) R, ℝ))
    (hbdy : ∀ x : Metric.closedBall (0 : X) R, ‖(x : X)‖ = R → v x = 0)
    (hlip : ∀ x y : Metric.closedBall (0 : X) R, |v x - v y| ≤ L * ‖(x : X) - (y : X)‖) :
    ∀ x y : X, |extBall R v x - extBall R v y| ≤ L * ‖x - y‖ := by
  have hproj : ∀ x y : X, ‖x‖ ≤ R → R < ‖y‖ →
      |extBall R v x - extBall R v y| ≤ L * ‖x - y‖ := by
    intro x y hx hy
    have hypos : 0 < ‖y‖ := hR.trans hy
    let c : ℝ := R / ‖y‖
    have hc0 : 0 < c := div_pos hR hypos
    have hc1 : c < 1 := (div_lt_one hypos).mpr hy
    let z : X := c • y
    have hznorm : ‖z‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hc0.le]
      exact div_mul_cancel₀ R hypos.ne'
    have hzx : z ∈ Metric.closedBall (0 : X) R := by
      rw [Metric.mem_closedBall, dist_zero_right, hznorm]
    have hxm : x ∈ Metric.closedBall (0 : X) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx
    have hym : y ∉ Metric.closedBall (0 : X) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hdist : ‖x - z‖ ≤ ‖x - y‖ := by
      have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      have hcy : ‖x‖ * ‖y‖ ≤ c * ‖y‖ ^ 2 := by
        have : c * ‖y‖ ^ 2 = R * ‖y‖ := by dsimp only [c]; field_simp [hypos.ne']
        rw [this]; exact mul_le_mul_of_nonneg_right hx hypos.le
      have hdiff : ‖x - y‖ ^ 2 - ‖x - z‖ ^ 2 =
          (1 - c) * ((1 + c) * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ) := by
        dsimp only [z]
        rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hc0.le,
          real_inner_smul_right]
        ring
      have hnn : 0 ≤ ‖x - y‖ ^ 2 - ‖x - z‖ ^ 2 := by
        rw [hdiff]
        exact mul_nonneg (by linarith) (by nlinarith [sq_nonneg ‖y‖])
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    rw [extBall, extBall, dif_pos hxm, dif_neg hym]
    rw [← hbdy ⟨z, hzx⟩ hznorm]
    exact (hlip ⟨x, hxm⟩ ⟨z, hzx⟩).trans (mul_le_mul_of_nonneg_left hdist hL)
  intro x y
  by_cases hx : x ∈ Metric.closedBall (0 : X) R <;> by_cases hy : y ∈ Metric.closedBall (0 : X) R
  · rw [extBall, extBall, dif_pos hx, dif_pos hy]
    exact hlip ⟨x, hx⟩ ⟨y, hy⟩
  · rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    exact hproj x y hx (lt_of_not_ge hy)
  · rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    rw [abs_sub_comm, norm_sub_rev]
    exact hproj y x hy (lt_of_not_ge hx)
  · rw [extBall, extBall, dif_neg hx, dif_neg hy, sub_self, abs_zero]
    exact mul_nonneg hL (norm_nonneg _)

private lemma continuousOn_extBall (R : ℝ) (v : C(Metric.closedBall (0 : X) R, ℝ)) :
    ContinuousOn (extBall R v) (Metric.closedBall (0 : X) R) := by
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  have heq : Set.domRestrict (Metric.closedBall (0 : X) R) (extBall R v) = v := by
    ext ⟨x, hx⟩; exact dif_pos hx
  rw [heq]; exact v.continuous

private lemma memLp_extBall {R : ℝ} (v : C(Metric.closedBall (0 : X) R, ℝ)) {r : ℝ} (hr : 0 < r) :
    MemLp (extBall R v) (ENNReal.ofReal r) μ := by
  haveI : CompactSpace (Metric.closedBall (0 : X) R) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  have hcont_on : ContinuousOn (extBall R v) (Metric.closedBall (0 : X) R) := continuousOn_extBall R v
  have haesm : AEStronglyMeasurable (extBall R v) μ := by
    have heq_ind : extBall R v = Set.indicator (Metric.closedBall (0 : X) R) (extBall R v) := by
      ext x; by_cases hx : x ∈ Metric.closedBall (0 : X) R
      · exact (Set.indicator_of_mem hx _).symm
      · rw [Set.indicator_of_notMem hx, extBall, dif_neg hx]
    rw [heq_ind]
    exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
      (hcont_on.aestronglyMeasurable measurableSet_closedBall)
  have hbd : ∀ x, |extBall R v x| ≤ ‖v‖ := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : X) R
    · rw [extBall, dif_pos hx]
      simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v ⟨x, hx⟩
    · rw [extBall, dif_neg hx, abs_zero]
      exact norm_nonneg v
  have hint : Integrable (fun x : X => |extBall R v x| ^ r) μ := by
    have hdom : Integrable (Set.indicator (Metric.closedBall (0 : X) R) (fun _ => ‖v‖ ^ r)) μ :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine hdom.mono' ((haesm.norm.aemeasurable.pow_const r).aestronglyMeasurable.congr
      (Eventually.of_forall fun x => by simp [Real.norm_eq_abs])) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases hx : x ∈ Metric.closedBall (0 : X) R
    · rw [Set.indicator_of_mem hx]
      exact Real.rpow_le_rpow (abs_nonneg _) (hbd x) hr.le
    · rw [Set.indicator_of_notMem hx, extBall, dif_neg hx, abs_zero, Real.zero_rpow hr.ne']
  exact memLp_of_integrable_rpow hr haesm hint

private lemma memLp2_extBall {R : ℝ} (v : C(Metric.closedBall (0 : X) R, ℝ)) :
    MemLp (extBall R v) 2 μ := by
  simpa only [ENNReal.ofReal_ofNat] using memLp_extBall v (r := 2) (by norm_num)

private lemma compact_lip_ball (M L R : ℝ) (hL : 0 ≤ L) (hR : 0 < R) :
    let Kball := Metric.closedBall (0 : X) R
    haveI : CompactSpace Kball := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : X) R)
    IsCompact {v : C(Kball, ℝ) | (∀ x : Kball, v x ∈ Icc 0 M) ∧
      (∀ x y : Kball, |v x - v y| ≤ L * ‖(x : X) - (y : X)‖)} := by
  intro Kball
  haveI : CompactSpace Kball := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : X) R)
  let S₀ : Set C(Kball, ℝ) :=
    {v | (∀ x : Kball, v x ∈ Icc 0 M) ∧ (∀ x y : Kball, |v x - v y| ≤ L * ‖(x : X) - (y : X)‖)}
  refine ArzelaAscoli.isCompact_of_equicontinuous S₀ ?_ ?_
  · have hsub : ContinuousMap.toFun '' S₀ ⊆ Set.pi Set.univ (fun _ : Kball => Icc (0 : ℝ) M) := by
      rintro _ ⟨v, hv, rfl⟩ x _; exact hv.1 x
    have hclosed : IsClosed (ContinuousMap.toFun '' S₀) := by
      have heq : ContinuousMap.toFun '' S₀ =
          {f : Kball → ℝ | (∀ x : Kball, f x ∈ Icc 0 M) ∧
            (∀ x y : Kball, |f x - f y| ≤ L * ‖(x : X) - (y : X)‖)} := by
        ext f
        constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · rintro ⟨h1, h2⟩
          have hcont : Continuous f := by
            rw [Metric.continuous_iff]
            intro x ε hε
            refine ⟨ε / (L + 1), by positivity, fun y hy => ?_⟩
            rw [Real.dist_eq]
            have hxy : ‖(y : X) - (x : X)‖ < ε / (L + 1) := by
              simpa [Subtype.dist_eq, dist_eq_norm] using hy
            calc |f y - f x| ≤ L * ‖(y : X) - (x : X)‖ := h2 y x
              _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hxy.le hL
              _ < (L + 1) * (ε / (L + 1)) := by nlinarith [div_pos hε (by linarith : 0 < L + 1)]
              _ = ε := mul_div_cancel₀ ε (by linarith)
          exact ⟨⟨f, hcont⟩, ⟨h1, h2⟩, rfl⟩
      rw [heq]
      have h1 : IsClosed {f : Kball → ℝ | ∀ x : Kball, f x ∈ Icc 0 M} := by
        rw [show {f : Kball → ℝ | ∀ x : Kball, f x ∈ Icc 0 M} =
              ⋂ x : Kball, (fun f : Kball → ℝ => f x) ⁻¹' Icc 0 M by ext; simp]
        exact isClosed_iInter fun x => isClosed_Icc.preimage (continuous_apply x)
      have h2 : IsClosed {f : Kball → ℝ | ∀ x y : Kball, |f x - f y| ≤ L * ‖(x : X) - (y : X)‖} := by
        rw [show {f : Kball → ℝ | ∀ x y : Kball, |f x - f y| ≤ L * ‖(x : X) - (y : X)‖} =
              ⋂ x : Kball, ⋂ y : Kball,
                (fun f : Kball → ℝ => |f x - f y|) ⁻¹' Iic (L * ‖(x : X) - (y : X)‖) by ext; simp]
        exact isClosed_iInter fun x => isClosed_iInter fun y =>
          isClosed_Iic.preimage (continuous_abs.comp ((continuous_apply x).sub (continuous_apply y)))
      exact h1.inter h2
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  · intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy v => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hxy : ‖(y : X) - (x : X)‖ < ε / (L + 1) := by
      simpa [Subtype.dist_eq, dist_eq_norm] using hy
    calc |v.1 y - v.1 x| ≤ L * ‖(y : X) - (x : X)‖ := v.2.2 y x
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hxy.le hL
      _ < (L + 1) * (ε / (L + 1)) := by nlinarith [div_pos hε (by linarith : 0 < L + 1)]
      _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma continuous_extBall_setIntegral (R : ℝ) (hR : 0 < R) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    let Kball := Metric.closedBall (0 : X) R
    haveI : CompactSpace Kball := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : X) R)
    Continuous (fun v : C(Kball, ℝ) => ∫ x in Metric.closedBall (0 : X) R, φ (extBall R v x) ∂μ) := by
  intro Kball
  haveI : CompactSpace Kball := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : X) R)
  haveI : Nonempty Kball := ⟨⟨0, Metric.mem_closedBall_self hR.le⟩⟩
  rw [Metric.continuous_iff]
  intro v ε hε
  let B : ℝ := ‖v‖ + 1
  have hunif := (isCompact_Icc (a := -B) (b := B)).uniformContinuousOn_of_continuous hφ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  let volR : ℝ := (μ (Metric.closedBall (0 : X) R)).toReal + 1
  have hvolR : 0 < volR := by positivity
  obtain ⟨δ, hδ, hδ_spec⟩ := hunif (ε / volR) (div_pos hε hvolR)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun u hu => ?_⟩
  have hdist_le : ∀ x : Kball, |u x - v x| < min δ 1 := fun x => by
    have := (ContinuousMap.dist_apply_le_dist x).trans_lt hu
    simpa [Real.dist_eq] using this
  have hint_u : IntegrableOn (fun x => φ (extBall R u x)) (Metric.closedBall (0 : X) R) μ :=
    (hφ.comp_continuousOn (continuousOn_extBall R u)).integrableOn_compact (isCompact_closedBall 0 R)
  have hint_v : IntegrableOn (fun x => φ (extBall R v x)) (Metric.closedBall (0 : X) R) μ :=
    (hφ.comp_continuousOn (continuousOn_extBall R v)).integrableOn_compact (isCompact_closedBall 0 R)
  rw [Real.dist_eq, ← integral_sub hint_u hint_v]
  calc |∫ x in Metric.closedBall (0 : X) R, (φ (extBall R u x) - φ (extBall R v x)) ∂μ|
      ≤ ∫ x in Metric.closedBall (0 : X) R, |φ (extBall R u x) - φ (extBall R v x)| ∂μ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x => φ (extBall R u x) - φ (extBall R v x))
    _ ≤ ∫ _ in Metric.closedBall (0 : X) R, (ε / volR) ∂μ := by
        refine integral_mono_ae (hint_u.sub hint_v).abs
          (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)) ?_
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
        rw [extBall, extBall, dif_pos hx, dif_pos hx]
        have hvx : |v ⟨x, hx⟩| ≤ ‖v‖ := by
          simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v ⟨x, hx⟩
        have hux : |u ⟨x, hx⟩| ≤ B := by
          have := (hdist_le ⟨x, hx⟩).trans_le (min_le_right _ _)
          have := abs_sub_abs_le_abs_sub (u ⟨x, hx⟩) (v ⟨x, hx⟩)
          dsimp only [B]; linarith
        have hvB : v ⟨x, hx⟩ ∈ Icc (-B) B := by
          rw [mem_Icc]; rw [abs_le] at hvx; dsimp only [B]; constructor <;> linarith
        have huB : u ⟨x, hx⟩ ∈ Icc (-B) B := by
          rw [mem_Icc]; rw [abs_le] at hux; exact hux
        have hlt : dist (u ⟨x, hx⟩) (v ⟨x, hx⟩) < δ := by
          rw [Real.dist_eq]; exact (hdist_le ⟨x, hx⟩).trans_le (min_le_left _ _)
        exact (hδ_spec _ huB _ hvB hlt).le
    _ = (μ (Metric.closedBall (0 : X) R)).toReal * (ε / volR) := by
        rw [setIntegral_const, smul_eq_mul]; rfl
    _ < volR * (ε / volR) :=
        mul_lt_mul_of_pos_right (by dsimp only [volR]; linarith) (div_pos hε hvolR)
    _ = ε := mul_div_cancel₀ ε hvolR.ne'

private lemma continuous_extBall_D (R : ℝ) (hR : 0 < R) :
    let Kball := Metric.closedBall (0 : X) R
    haveI : CompactSpace Kball := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : X) R)
    Continuous (fun v : C(Kball, ℝ) => D (extBall R v)) := by
  intro Kball
  haveI : CompactSpace Kball := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : X) R)
  haveI : Nonempty Kball := ⟨⟨0, Metric.mem_closedBall_self hR.le⟩⟩
  rw [Metric.continuous_iff]
  intro v ε hε
  have h6 : Continuous (fun r : ℝ => |r| ^ (6 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 6)).comp continuous_abs
  let B : ℝ := ‖v‖ + 1
  have hunif := (isCompact_Icc (a := -B) (b := B)).uniformContinuousOn_of_continuous h6.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  let volR : ℝ := (μ (Metric.closedBall (0 : X) R)).toReal + 1
  have hvolR : 0 < volR := by positivity
  let Mnorm : ℝ := 2 * (B ^ (9 : ℝ) * volR) ^ (2 / 3 : ℝ) + 1
  have hMnorm : 0 < Mnorm := by positivity
  let η : ℝ := ε / (CHLS * Mnorm * volR ^ (2 / 3 : ℝ))
  have hη : 0 < η := by have := CHLS_pos; positivity
  obtain ⟨δ, hδ, hδ_spec⟩ := hunif η hη
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun u hu => ?_⟩
  have hdist_le : ∀ x : Kball, |u x - v x| < min δ 1 := fun x => by
    have := (ContinuousMap.dist_apply_le_dist x).trans_lt hu
    simpa [Real.dist_eq] using this
  have hu6 := memLp_abs_pow_six (q := 10) (by norm_num) (memLp2_extBall u) (memLp_extBall u (by norm_num))
  have hv6 := memLp_abs_pow_six (q := 10) (by norm_num) (memLp2_extBall v) (memLp_extBall v (by norm_num))
  have hnorm_le : ∀ w' : C(Kball, ℝ), (∀ x : Kball, |w' x| ≤ B) →
      normT (fun x => |extBall R w' x| ^ (6 : ℝ)) ≤ (B ^ (9 : ℝ) * volR) ^ (2 / 3 : ℝ) := by
    intro w' hw'
    rw [normT_abs_pow_six (q := 10) (by norm_num) (memLp2_extBall w') (memLp_extBall w' (by norm_num))]
    refine Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_ (by norm_num)
    have hdom : Integrable (Set.indicator (Metric.closedBall (0 : X) R) (fun _ => B ^ (9 : ℝ))) μ :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    calc ∫ x : X, |extBall R w' x| ^ (9 : ℝ)
        ≤ ∫ x : X, Set.indicator (Metric.closedBall (0 : X) R) (fun _ => B ^ (9 : ℝ)) x := by
          refine integral_mono (integrable_rpow_between (q := 10) (by norm_num) (by norm_num)
            (memLp2_extBall w') (memLp_extBall w' (by norm_num))) hdom fun x => ?_
          by_cases hx : x ∈ Metric.closedBall (0 : X) R
          · rw [extBall, dif_pos hx, Set.indicator_of_mem hx]
            exact Real.rpow_le_rpow (abs_nonneg _) (hw' ⟨x, hx⟩) (by norm_num)
          · rw [extBall, dif_neg hx, Set.indicator_of_notMem hx, abs_zero, Real.zero_rpow (by norm_num : (9 : ℝ) ≠ 0)]
      _ = (μ (Metric.closedBall (0 : X) R)).toReal * B ^ (9 : ℝ) := by
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]; rfl
      _ ≤ B ^ (9 : ℝ) * volR := by
          have : (μ (Metric.closedBall (0 : X) R)).toReal ≤ volR := by dsimp only [volR]; linarith
          nlinarith [Real.rpow_nonneg (by dsimp only [B]; positivity : 0 ≤ B) (9 : ℝ)]
  have hvB : ∀ x : Kball, |v x| ≤ B := fun x => by
    have : |v x| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v x
    dsimp only [B]; linarith
  have huB : ∀ x : Kball, |u x| ≤ B := fun x => by
    have h1 := (hdist_le x).trans_le (min_le_right _ _)
    have h2 := abs_sub_abs_le_abs_sub (u x) (v x)
    have h3 : |v x| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v x
    dsimp only [B]; linarith
  have hdiff_le : normT (fun x => |extBall R u x| ^ (6 : ℝ) - |extBall R v x| ^ (6 : ℝ)) ≤
      η * volR ^ (2 / 3 : ℝ) := by
    have hsub_mem : MemLp (fun x => |extBall R u x| ^ (6 : ℝ) - |extBall R v x| ^ (6 : ℝ)) tHLS μ :=
      hu6.sub hv6
    rw [normT_eq_integral hsub_mem]
    have hdom : Integrable (Set.indicator (Metric.closedBall (0 : X) R) (fun _ => η ^ (3 / 2 : ℝ))) μ :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have hint_sub : Integrable (fun x : X => |(|extBall R u x| ^ (6 : ℝ) - |extBall R v x| ^ (6 : ℝ))| ^ (3 / 2 : ℝ)) μ := by
      have h := hsub_mem.integrable_norm_rpow tHLS_ne_zero tHLS_ne_top
      simpa only [Real.norm_eq_abs, tHLS_toReal] using h
    have hI : ∫ x : X, |(|extBall R u x| ^ (6 : ℝ) - |extBall R v x| ^ (6 : ℝ))| ^ (3 / 2 : ℝ) ≤
        η ^ (3 / 2 : ℝ) * volR := by
      calc ∫ x : X, |(|extBall R u x| ^ (6 : ℝ) - |extBall R v x| ^ (6 : ℝ))| ^ (3 / 2 : ℝ)
          ≤ ∫ x : X, Set.indicator (Metric.closedBall (0 : X) R) (fun _ => η ^ (3 / 2 : ℝ)) x := by
            refine integral_mono hint_sub hdom fun x => ?_
            by_cases hx : x ∈ Metric.closedBall (0 : X) R
            · rw [extBall, extBall, dif_pos hx, dif_pos hx, Set.indicator_of_mem hx]
              have hlt : dist (u ⟨x, hx⟩) (v ⟨x, hx⟩) < δ := by
                rw [Real.dist_eq]; exact (hdist_le ⟨x, hx⟩).trans_le (min_le_left _ _)
              have hpt := (hδ_spec _ (abs_le.mp (huB ⟨x, hx⟩)) _ (abs_le.mp (hvB ⟨x, hx⟩)) hlt).le
              rw [Real.dist_eq] at hpt
              exact Real.rpow_le_rpow (abs_nonneg _) hpt (by norm_num)
            · rw [extBall, extBall, dif_neg hx, dif_neg hx, Set.indicator_of_notMem hx,
                sub_self, abs_zero, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
        _ = (μ (Metric.closedBall (0 : X) R)).toReal * η ^ (3 / 2 : ℝ) := by
            rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]; rfl
        _ ≤ η ^ (3 / 2 : ℝ) * volR := by
            have : (μ (Metric.closedBall (0 : X) R)).toReal ≤ volR := by dsimp only [volR]; linarith
            nlinarith [Real.rpow_nonneg hη.le (3 / 2 : ℝ)]
    calc (∫ x : X, |(|extBall R u x| ^ (6 : ℝ) - |extBall R v x| ^ (6 : ℝ))| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
        ≤ (η ^ (3 / 2 : ℝ) * volR) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hI (by norm_num)
      _ = η * volR ^ (2 / 3 : ℝ) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hη.le _) hvolR.le, ← Real.rpow_mul hη.le]
          norm_num
  rw [Real.dist_eq]
  have hsum_lt : normT (fun x => |extBall R u x| ^ (6 : ℝ)) + normT (fun x => |extBall R v x| ^ (6 : ℝ)) < Mnorm := by
    have h1 := hnorm_le u huB
    have h2 := hnorm_le v hvB
    dsimp only [Mnorm]; linarith
  have hsum_nn : 0 ≤ normT (fun x => |extBall R u x| ^ (6 : ℝ)) + normT (fun x => |extBall R v x| ^ (6 : ℝ)) := by
    exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  calc |D (extBall R u) - D (extBall R v)|
      ≤ CHLS * normT (fun x => |extBall R u x| ^ (6 : ℝ) - |extBall R v x| ^ (6 : ℝ)) *
          (normT (fun x => |extBall R u x| ^ (6 : ℝ)) + normT (fun x => |extBall R v x| ^ (6 : ℝ))) :=
        abs_D_sub_le hu6 hv6
    _ ≤ CHLS * (η * volR ^ (2 / 3 : ℝ)) *
          (normT (fun x => |extBall R u x| ^ (6 : ℝ)) + normT (fun x => |extBall R v x| ^ (6 : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_le CHLS_pos.le) hsum_nn
    _ < CHLS * (η * volR ^ (2 / 3 : ℝ)) * Mnorm := by
        refine mul_lt_mul_of_pos_left hsum_lt ?_
        have := CHLS_pos; positivity
    _ = ε := by
        dsimp only [η]
        have h1 : CHLS ≠ 0 := CHLS_pos.ne'
        have h2 : Mnorm ≠ 0 := hMnorm.ne'
        have h3 : volR ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hvolR _).ne'
        field_simp [h1, h2, h3]

set_option maxHeartbeats 600000 in
theorem symmetrize_lipschitz_compact {q : ℝ} (hq : q ∈ I) {w : X → ℝ} {M L R : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hR : 0 < R)
    (hbd : ∀ x, 0 ≤ w x ∧ w x ≤ M)
    (hsupp : ∀ x, R ≤ ‖x‖ → w x = 0)
    (hlip : ∀ x y : X, |w x - w y| ≤ L * ‖x - y‖) :
    ∃ v : X → ℝ, Continuous v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ M) ∧
      (∀ x, R ≤ ‖x‖ → v x = 0) ∧
      (∀ x y : X, ‖x‖ ≤ ‖y‖ → v y ≤ v x) ∧
      mass2 v = mass2 w ∧ massQ q v = massQ q w ∧ V v = V w ∧ D w ≤ D v := by
  classical
  let Kball := Metric.closedBall (0 : X) R
  haveI : CompactSpace Kball := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : X) R)
  haveI : Nonempty Kball := ⟨⟨0, Metric.mem_closedBall_self hR.le⟩⟩
  let S₀ : Set C(Kball, ℝ) :=
    {v | (∀ x : Kball, v x ∈ Icc 0 M) ∧ (∀ x y : Kball, |v x - v y| ≤ L * ‖(x : X) - (y : X)‖)}
  have hS0_compact : IsCompact S₀ := compact_lip_ball M L R hL hR
  have hcont_mass2 : Continuous (fun v : C(Kball, ℝ) => mass2 (extBall R v)) := by
    have heq : (fun v : C(Kball, ℝ) => mass2 (extBall R v)) =
        fun v => ∫ x in Metric.closedBall (0 : X) R, |extBall R v x| ^ (2 : ℕ) ∂μ := by
      ext v
      unfold mass2
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ Metric.closedBall (0 : X) R
      · exact (Set.indicator_of_mem hx (fun y => |extBall R v y| ^ (2 : ℕ))).symm
      · rw [Set.indicator_of_notMem hx, extBall, dif_neg hx]; norm_num
    rw [heq]
    exact continuous_extBall_setIntegral R hR (fun r => |r| ^ (2 : ℕ)) (continuous_abs.pow 2)
  have hcont_massQ : Continuous (fun v : C(Kball, ℝ) => massQ q (extBall R v)) := by
    have heq : (fun v : C(Kball, ℝ) => massQ q (extBall R v)) =
        fun v => ∫ x in Metric.closedBall (0 : X) R, |extBall R v x| ^ q ∂μ := by
      ext v
      unfold massQ
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ Metric.closedBall (0 : X) R
      · exact (Set.indicator_of_mem hx (fun y => |extBall R v y| ^ q)).symm
      · rw [Set.indicator_of_notMem hx, extBall, dif_neg hx, abs_zero, Real.zero_rpow (q_pos hq).ne']
    rw [heq]
    exact continuous_extBall_setIntegral R hR (fun r => |r| ^ q) ((Real.continuous_rpow_const (q_pos hq).le).comp continuous_abs)
  have hcont_V : Continuous (fun v : C(Kball, ℝ) => V (extBall R v)) := by
    have heq : (fun v : C(Kball, ℝ) => V (extBall R v)) =
        fun v => ∫ x in Metric.closedBall (0 : X) R, min (1 : ℝ) ((extBall R v x) ^ 2) ∂μ := by
      ext v
      unfold V
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ Metric.closedBall (0 : X) R
      · exact (Set.indicator_of_mem hx (fun y => min (1 : ℝ) ((extBall R v y) ^ 2))).symm
      · rw [Set.indicator_of_notMem hx, extBall, dif_neg hx]; norm_num
    rw [heq]
    exact continuous_extBall_setIntegral R hR (fun r => min (1 : ℝ) (r ^ 2)) (continuous_const.min (continuous_pow 2))
  have hcont_D : Continuous (fun v : C(Kball, ℝ) => D (extBall R v)) := continuous_extBall_D R hR
  -- Define compact feasible set S ⊆ S₀
  let S : Set C(Kball, ℝ) :=
    S₀ ∩ {v | (∀ x : Kball, ‖(x : X)‖ = R → v x = 0) ∧
      mass2 (extBall R v) = mass2 w ∧ massQ q (extBall R v) = massQ q w ∧
      V (extBall R v) = V w ∧ D w ≤ D (extBall R v)}
  have hS_closed : IsClosed {v : C(Kball, ℝ) | (∀ x : Kball, ‖(x : X)‖ = R → v x = 0) ∧
      mass2 (extBall R v) = mass2 w ∧ massQ q (extBall R v) = massQ q w ∧
      V (extBall R v) = V w ∧ D w ≤ D (extBall R v)} := by
    have hcont_eval : ∀ x : Kball, Continuous (fun v : C(Kball, ℝ) => v x) := fun x => by
      rw [Metric.continuous_iff]
      exact fun v ε hε => ⟨ε, hε, fun u hu => (ContinuousMap.dist_apply_le_dist x).trans_lt hu⟩
    have h1 : IsClosed {v : C(Kball, ℝ) | ∀ x : Kball, ‖(x : X)‖ = R → v x = 0} := by
      rw [show {v : C(Kball, ℝ) | ∀ x : Kball, ‖(x : X)‖ = R → v x = 0} =
            ⋂ x : Kball, ⋂ (_ : ‖(x : X)‖ = R), (fun v : C(Kball, ℝ) => v x) ⁻¹' {0} by ext; simp]
      exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_singleton.preimage (hcont_eval x)
    have h2 : IsClosed {v : C(Kball, ℝ) | mass2 (extBall R v) = mass2 w} :=
      isClosed_eq hcont_mass2 continuous_const
    have h3 : IsClosed {v : C(Kball, ℝ) | massQ q (extBall R v) = massQ q w} :=
      isClosed_eq hcont_massQ continuous_const
    have h4 : IsClosed {v : C(Kball, ℝ) | V (extBall R v) = V w} :=
      isClosed_eq hcont_V continuous_const
    have h5 : IsClosed {v : C(Kball, ℝ) | D w ≤ D (extBall R v)} :=
      isClosed_le continuous_const hcont_D
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hS_compact : IsCompact S := hS0_compact.inter_right hS_closed
  -- w restricted to Kball belongs to S
  have hw_cont : Continuous w := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have hxy : ‖y - x‖ < ε / (L + 1) := by simpa [dist_eq_norm] using hy
    calc |w y - w x| ≤ L * ‖y - x‖ := hlip y x
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hxy.le hL
      _ < (L + 1) * (ε / (L + 1)) := by nlinarith [div_pos hε (by linarith : 0 < L + 1)]
      _ = ε := mul_div_cancel₀ ε (by linarith)
  let wC : C(Kball, ℝ) := ⟨fun x => w x.1, hw_cont.comp continuous_subtype_val⟩
  have hext_wC : extBall R wC = w := by
    ext x
    by_cases hx : x ∈ Metric.closedBall (0 : X) R
    · simp [extBall, wC, hx]
    · rw [Metric.mem_closedBall, dist_zero_right] at hx
      simp [extBall, hx, hsupp x (le_of_not_ge hx)]
  have hwC_mem : wC ∈ S := by
    refine ⟨⟨fun x => hbd x.1, fun x y => hlip x.1 y.1⟩, fun x hx => hsupp x.1 hx.ge, ?_, ?_, ?_, ?_⟩
    · rw [hext_wC]
    · rw [hext_wC]
    · rw [hext_wC]
    · rw [hext_wC]
  -- Maximize Gaussian weight Ψ(v) = ∫_{Kball} v(x) * exp(-‖x‖^2) on compact S
  let Ψ : C(Kball, ℝ) → ℝ := fun v =>
    ∫ x in Metric.closedBall (0 : X) R, extBall R v x * Real.exp (-(‖x‖ ^ 2)) ∂μ
  have hΨ_cont : Continuous Ψ := by
    rw [Metric.continuous_iff]
    intro v ε hε
    let volR : ℝ := (μ (Metric.closedBall (0 : X) R)).toReal + 1
    have hvolR : 0 < volR := by positivity
    refine ⟨ε / volR, div_pos hε hvolR, fun u hu => ?_⟩
    have hdist_le : ∀ x : Kball, |u x - v x| < ε / volR := fun x => by
      have := (ContinuousMap.dist_apply_le_dist x).trans_lt hu
      simpa [Real.dist_eq] using this
    have hint_w : ∀ z : C(Kball, ℝ),
        IntegrableOn (fun x => extBall R z x * Real.exp (-(‖x‖ ^ 2))) (Metric.closedBall (0 : X) R) μ := fun z =>
      ((continuousOn_extBall R z).mul
        (Real.continuous_exp.comp (continuous_norm.pow 2).neg).continuousOn).integrableOn_compact
        (isCompact_closedBall 0 R)
    rw [Real.dist_eq]
    dsimp only [Ψ]
    rw [← integral_sub (hint_w u) (hint_w v)]
    calc |∫ x in Metric.closedBall (0 : X) R,
            (extBall R u x * Real.exp (-(‖x‖ ^ 2)) - extBall R v x * Real.exp (-(‖x‖ ^ 2))) ∂μ|
        ≤ ∫ x in Metric.closedBall (0 : X) R,
            |extBall R u x * Real.exp (-(‖x‖ ^ 2)) - extBall R v x * Real.exp (-(‖x‖ ^ 2))| ∂μ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x => extBall R u x * Real.exp (-(‖x‖ ^ 2)) - extBall R v x * Real.exp (-(‖x‖ ^ 2)))
      _ ≤ ∫ _ in Metric.closedBall (0 : X) R, (ε / volR) ∂μ := by
          refine integral_mono_ae ((hint_w u).sub (hint_w v)).abs
            (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)) ?_
          filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
          rw [extBall, extBall, dif_pos hx, dif_pos hx]
          rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp1 : Real.exp (-(‖x‖ ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖x‖])
          calc |u ⟨x, hx⟩ - v ⟨x, hx⟩| * Real.exp (-(‖x‖ ^ 2))
              ≤ |u ⟨x, hx⟩ - v ⟨x, hx⟩| * 1 := mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
            _ ≤ ε / volR := by rw [mul_one]; exact (hdist_le ⟨x, hx⟩).le
      _ = (μ (Metric.closedBall (0 : X) R)).toReal * (ε / volR) := by
          rw [setIntegral_const, smul_eq_mul]; rfl
      _ < volR * (ε / volR) := mul_lt_mul_of_pos_right (by dsimp only [volR]; linarith) (div_pos hε hvolR)
      _ = ε := mul_div_cancel₀ ε hvolR.ne'
  obtain ⟨vC, hvC_mem, hvC_max⟩ := hS_compact.exists_isMaxOn ⟨wC, hwC_mem⟩ hΨ_cont.continuousOn
  let v : X → ℝ := extBall R vC
  have hv_lip : ∀ x y : X, |v x - v y| ≤ L * ‖x - y‖ :=
    extBall_lipschitz hR hL vC hvC_mem.2.1 hvC_mem.1.2
  have hv_cont : Continuous v := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have hxy : ‖y - x‖ < ε / (L + 1) := by simpa [dist_eq_norm] using hy
    calc |v y - v x| ≤ L * ‖y - x‖ := hv_lip y x
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hxy.le hL
      _ < (L + 1) * (ε / (L + 1)) := by nlinarith [div_pos hε (by linarith : 0 < L + 1)]
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hv_bd : ∀ x, 0 ≤ v x ∧ v x ≤ M := fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : X) R
    · dsimp only [v]; rw [extBall, dif_pos hx]; exact hvC_mem.1.1 ⟨x, hx⟩
    · dsimp only [v]; rw [extBall, dif_neg hx]; exact ⟨le_rfl, hM⟩
  have hv_supp : ∀ x, R ≤ ‖x‖ → v x = 0 := fun x hx => by
    by_cases hxm : x ∈ Metric.closedBall (0 : X) R
    · dsimp only [v]; rw [extBall, dif_pos hxm]
      have hle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxm
      exact hvC_mem.2.1 ⟨x, hxm⟩ (le_antisymm hle hx)
    · dsimp only [v]; rw [extBall, dif_neg hxm]
  -- Polarization optimality forces v (refl n t x) ≤ v x for all ‖n‖ = 1, t < 0, x ∈ halfSide n t
  have hpol_ord : ∀ (n : X), ‖n‖ = 1 → ∀ t : ℝ, t < 0 → ∀ x ∈ halfSide n t, v (refl n t x) ≤ v x := by
    intro n hn t ht
    let vp : X → ℝ := polarize n t v
    have hvp_lip : ∀ x y : X, |vp x - vp y| ≤ L * ‖x - y‖ := polarize_lipschitz hn t hL hv_lip
    have hvp_cont : Continuous vp := by
      rw [Metric.continuous_iff]
      intro x ε hε
      refine ⟨ε / (L + 1), by positivity, fun y hy => ?_⟩
      rw [Real.dist_eq]
      have hxy : ‖y - x‖ < ε / (L + 1) := by simpa [dist_eq_norm] using hy
      calc |vp y - vp x| ≤ L * ‖y - x‖ := hvp_lip y x
        _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hxy.le hL
        _ < (L + 1) * (ε / (L + 1)) := by nlinarith [div_pos hε (by linarith : 0 < L + 1)]
        _ = ε := mul_div_cancel₀ ε (by linarith)
    have hvp_bd : ∀ x, 0 ≤ vp x ∧ vp x ≤ M := polarize_bounds n t hv_bd
    have hvp_supp : ∀ x, R ≤ ‖x‖ → vp x = 0 := polarize_support hn ht (fun x => (hv_bd x).1) hv_supp
    let vpC : C(Kball, ℝ) := ⟨fun x => vp x.1, hvp_cont.comp continuous_subtype_val⟩
    have hext_vpC : extBall R vpC = vp := by
      ext x
      by_cases hx : x ∈ Metric.closedBall (0 : X) R
      · simp [extBall, vpC, hx]
      · rw [Metric.mem_closedBall, dist_zero_right] at hx
        simp [extBall, hx, hvp_supp x (le_of_not_ge hx)]
    have hv2 : MemLp v 2 μ := memLp2_extBall vC
    have hvq : MemLp v (ENNReal.ofReal q) μ := memLp_extBall vC (q_pos hq)
    have hvp2 : MemLp vp 2 μ := by rw [← hext_vpC]; exact memLp2_extBall vpC
    have hvpq : MemLp vp (ENNReal.ofReal q) μ := by rw [← hext_vpC]; exact memLp_extBall vpC (q_pos hq)
    have hvp_mass2 : mass2 vp = mass2 v :=
      integral_polarize_comp hn t (φ := fun r => |r| ^ (2 : ℕ))
        (integrable_sq_of_memLp hv2) (integrable_sq_of_memLp hvp2)
    have hvp_massQ : massQ q vp = massQ q v :=
      integral_polarize_comp hn t (φ := fun r => |r| ^ q)
        (integrable_rpow_of_memLp (q_pos hq) hvq)
        (integrable_rpow_of_memLp (q_pos hq) hvpq)
    have hvp_V : V vp = V v := by
      have hint_V : ∀ z : X → ℝ, MemLp z 2 μ → Integrable (fun x => min (1 : ℝ) ((z x) ^ 2)) μ := by
        intro z hz
        refine (integrable_sq_of_memLp hz).mono'
          ((continuous_const.min (continuous_pow 2)).comp_aestronglyMeasurable hz.aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _)), sq_abs]
        exact min_le_right _ _
      exact integral_polarize_comp hn t (φ := fun r => min (1 : ℝ) (r ^ 2)) (hint_V v hv2) (hint_V vp hvp2)
    have hvp_D : D v ≤ D vp := D_polarize_ge hn t (q_gt_nine hq).le (fun x => (hv_bd x).1) hv2 hvq hvp2 hvpq
    have hvpC_mem : vpC ∈ S := by
      refine ⟨⟨fun x => hvp_bd x.1, fun x y => hvp_lip x.1 y.1⟩, fun x hx => hvp_supp x.1 hx.ge, ?_, ?_, ?_, ?_⟩
      · rw [hext_vpC, hvp_mass2]; exact hvC_mem.2.2.1
      · rw [hext_vpC, hvp_massQ]; exact hvC_mem.2.2.2.1
      · rw [hext_vpC, hvp_V]; exact hvC_mem.2.2.2.2.1
      · rw [hext_vpC]; exact hvC_mem.2.2.2.2.2.trans hvp_D
    have hΨ_le : Ψ vpC ≤ Ψ vC := hvC_max hvpC_mem
    -- Express Ψ as integral over whole X
    have hΨ_whole : ∀ zC : C(Kball, ℝ),
        Ψ zC = ∫ x : X, extBall R zC x * Real.exp (-(‖x‖ ^ 2)) := by
      intro zC
      dsimp only [Ψ]
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ Metric.closedBall (0 : X) R
      · exact Set.indicator_of_mem hx _
      · rw [Set.indicator_of_notMem hx, extBall, dif_neg hx, zero_mul]
    rw [hΨ_whole vpC, hΨ_whole vC, hext_vpC] at hΨ_le
    let Gwt : (X → ℝ) → X → ℝ := fun f x => f x * Real.exp (-(‖x‖ ^ 2))
    have hint_G : ∀ f : X → ℝ, Continuous f → (∀ x, R ≤ ‖x‖ → f x = 0) → Integrable (Gwt f) μ := by
      intro f hf hfs
      have heq : Gwt f = Set.indicator (Metric.closedBall (0 : X) R) (Gwt f) := by
        ext x
        by_cases hx : x ∈ Metric.closedBall (0 : X) R
        · simp [hx]
        · rw [Metric.mem_closedBall, dist_zero_right] at hx
          simp [Gwt, hx, hfs x (le_of_not_ge hx)]
      rw [heq]
      exact (hf.mul (Real.continuous_exp.comp (continuous_norm.pow 2).neg)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R) |>.integrable_indicator measurableSet_closedBall
    have hGv : Integrable (Gwt v) μ := hint_G v hv_cont hv_supp
    have hGvp : Integrable (Gwt vp) μ := hint_G vp hvp_cont hvp_supp
    have hmp := refl_measurePreserving n t
    have hemb := refl_measurableEmbedding n t
    let gap : X → ℝ := fun x =>
      (Gwt vp x + Gwt vp (refl n t x)) - (Gwt v x + Gwt v (refl n t x))
    have hGvp_r : Integrable (fun x => Gwt vp (refl n t x)) μ :=
      (hmp.integrable_comp_emb hemb (g := Gwt vp)).mpr hGvp
    have hGv_r : Integrable (fun x => Gwt v (refl n t x)) μ :=
      (hmp.integrable_comp_emb hemb (g := Gwt v)).mpr hGv
    have hgap_int : Integrable gap μ :=
      (hGvp.add hGvp_r).sub (hGv.add hGv_r)
    have hgap_nonneg : ∀ x : X, 0 ≤ gap x := by
      intro x
      dsimp only [gap, Gwt, vp, polarize]
      have hinv := refl_involutive n t x
      have hh := refl_height hn t x
      rw [hinv]
      rcases lt_trichotomy t ⟪n, x⟫_ℝ with hlt | heq | hgt
      · have h1 : x ∈ halfSide n t := hlt
        have h2 : refl n t x ∉ halfSide n t := by show ¬ (t < ⟪n, refl n t x⟫_ℝ); linarith
        simp only [h1, h2, ite_true, ite_false]
        have hsq := norm_refl_sq_sub hn t x
        have hlt_n : ‖x‖ ^ 2 < ‖refl n t x‖ ^ 2 := by nlinarith
        have hexp : Real.exp (-(‖refl n t x‖ ^ 2)) < Real.exp (-(‖x‖ ^ 2)) :=
          Real.exp_lt_exp.mpr (by linarith)
        rcases le_total (v x) (v (refl n t x)) with hle | hle
        · rw [max_eq_right hle, min_eq_right hle]; nlinarith
        · rw [max_eq_left hle, min_eq_left hle]; linarith
      · have hfix : refl n t x = x := by rw [refl_apply hn, ← heq]; simp
        have hnot : x ∉ halfSide n t := by show ¬ (t < ⟪n, x⟫_ℝ); linarith
        simp [hfix, hnot]
      · have h1 : x ∉ halfSide n t := by show ¬ (t < ⟪n, x⟫_ℝ); linarith
        have h2 : refl n t x ∈ halfSide n t := by show t < ⟪n, refl n t x⟫_ℝ; linarith
        simp only [h1, h2, ite_true, ite_false]
        have hsq := norm_refl_sq_sub hn t x
        have hlt_n : ‖refl n t x‖ ^ 2 < ‖x‖ ^ 2 := by nlinarith
        have hexp : Real.exp (-(‖x‖ ^ 2)) < Real.exp (-(‖refl n t x‖ ^ 2)) :=
          Real.exp_lt_exp.mpr (by linarith)
        rcases le_total (v x) (v (refl n t x)) with hle | hle
        · rw [min_eq_left hle, max_eq_left hle]; linarith
        · rw [min_eq_right hle, max_eq_right hle]; nlinarith
    have hgap_int_le : ∫ x : X, gap x ≤ 0 := by
      have hsub := integral_sub (hGvp.add hGvp_r) (hGv.add hGv_r)
      have ha1 := integral_add hGvp hGvp_r
      have ha2 := integral_add hGv hGv_r
      dsimp only [Pi.sub_apply, Pi.add_apply] at hsub ha1 ha2
      have h1 := hmp.integral_comp hemb (Gwt vp)
      have h2 := hmp.integral_comp hemb (Gwt v)
      change (∫ x : X, (Gwt vp x + Gwt vp (refl n t x)) - (Gwt v x + Gwt v (refl n t x))) ≤ 0
      rw [hsub, ha1, ha2, h1, h2]
      linarith
    have hgap_ae0 : gap =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hgap_nonneg) hgap_int).1
        (le_antisymm hgap_int_le (integral_nonneg hgap_nonneg))
    intro x hx
    by_contra hlt
    push Not at hlt
    have hgap_cont : Continuous gap := by
      have hGcont : ∀ f : X → ℝ, Continuous f → Continuous (Gwt f) := fun f hf =>
        hf.mul (Real.continuous_exp.comp (continuous_norm.pow 2).neg)
      exact ((hGcont vp hvp_cont).add ((hGcont vp hvp_cont).comp (refl_continuous n t))).sub
        ((hGcont v hv_cont).add ((hGcont v hv_cont).comp (refl_continuous n t)))
    have hgap_pos : 0 < gap x := by
      dsimp only [gap, Gwt, vp, polarize]
      have hinv := refl_involutive n t x
      have hh := refl_height hn t x
      have h1 : x ∈ halfSide n t := hx
      have h2 : refl n t x ∉ halfSide n t := by
        show ¬ (t < ⟪n, refl n t x⟫_ℝ); have : t < ⟪n, x⟫_ℝ := hx; linarith
      rw [hinv]
      simp only [h1, h2, ite_true, ite_false, max_eq_right hlt.le, min_eq_right hlt.le]
      have hsq := norm_refl_sq_sub hn t x
      have hgt_t : t < ⟪n, x⟫_ℝ := hx
      have hlt_n : ‖x‖ ^ 2 < ‖refl n t x‖ ^ 2 := by nlinarith
      have hexp : Real.exp (-(‖refl n t x‖ ^ 2)) < Real.exp (-(‖x‖ ^ 2)) :=
        Real.exp_lt_exp.mpr (by linarith)
      nlinarith
    have hopen : IsOpen {y : X | 0 < gap y} := isOpen_lt continuous_const hgap_cont
    have hpos_meas : 0 < μ {y : X | 0 < gap y} := hopen.measure_pos μ ⟨x, hgap_pos⟩
    have hzero_meas : μ {y : X | 0 < gap y} = 0 := by
      have hsub : {y : X | 0 < gap y} ⊆ {y : X | gap y ≠ 0} := fun y hy => ne_of_gt hy
      have hnull : μ {y : X | gap y ≠ 0} = 0 := by
        simpa only [Filter.EventuallyEq, ae_iff, Pi.zero_apply] using hgap_ae0
      exact measure_mono_null hsub hnull
    exact hpos_meas.ne' hzero_meas
  -- Deduce radial nonincreasing property everywhere
  have hv_rad_strict : ∀ x y : X, ‖x‖ < ‖y‖ → v y ≤ v x := by
    intro x y hxy
    have hne : x - y ≠ 0 := by
      intro h; rw [sub_eq_zero.mp h] at hxy; exact lt_irrefl _ hxy
    let n : X := ‖x - y‖⁻¹ • (x - y)
    have hn : ‖n‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_pos_iff.mpr hne).ne']
    let t : ℝ := (‖x‖ ^ 2 - ‖y‖ ^ 2) / (2 * ‖x - y‖)
    have ht : t < 0 := by
      dsimp only [t]
      have hnum : ‖x‖ ^ 2 - ‖y‖ ^ 2 < 0 := by
        have := sq_lt_sq₀ (norm_nonneg x) (norm_nonneg y) |>.mpr hxy; linarith
      exact div_neg_of_neg_of_pos hnum (by positivity)
    have hnx : ⟪n, x⟫_ℝ - t = ‖x - y‖ / 2 := by
      dsimp only [n, t]
      rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm x y]
      have hsq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y x]
        ring
      have hnpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
      field_simp [hnpos.ne']
      linarith
    have hx_side : x ∈ halfSide n t := by
      show t < ⟪n, x⟫_ℝ
      have hnpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
      linarith
    have hrefl_xy : refl n t x = y := by
      rw [refl_apply hn, hnx]
      dsimp only [n]
      rw [show 2 * (‖x - y‖ / 2) = ‖x - y‖ by ring, smul_smul,
        mul_inv_cancel₀ (norm_pos_iff.mpr hne).ne', one_smul]
      abel
    have hle := hpol_ord n hn t ht x hx_side
    rwa [hrefl_xy] at hle
  have hv_rad : ∀ x y : X, ‖x‖ ≤ ‖y‖ → v y ≤ v x := by
    intro x y hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · by_cases hy : y = 0
      · have hx : x = 0 := norm_eq_zero.mp (heq.trans (by simp [hy]))
        rw [hx, hy]
      · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        have hseq : ∀ k : ℕ, v ((1 + 1 / ((k : ℝ) + 1)) • y) ≤ v x := fun k => by
          refine hv_rad_strict x _ ?_
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          nlinarith
        have htend : Tendsto (fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) • y) atTop (nhds y) := by
          have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (nhds 1) := by
            simpa only [add_zero] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          simpa only [one_smul] using h1.smul_const y
        exact le_of_tendsto (hv_cont.continuousAt.tendsto.comp htend) (Eventually.of_forall hseq)
    · exact hv_rad_strict x y hlt
  exact ⟨v, hv_cont, hv_bd, hv_supp, hv_rad, hvC_mem.2.2.1, hvC_mem.2.2.2.1,
    hvC_mem.2.2.2.2.1, hvC_mem.2.2.2.2.2⟩

end RedRadius
