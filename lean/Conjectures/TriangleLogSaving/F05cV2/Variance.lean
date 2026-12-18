import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.F05cV2.Cutoff
import Conjectures.TriangleLogSaving.F05cV2.Core

namespace Conjectures.TriangleLogSaving.F05cV2

open Finset Real MeasureTheory Conjectures.TriangleLogSaving.SV3Aux
open Conjectures.TriangleLogSaving.F05cV2Core

noncomputable section

/-- Uniform bound `0 ≤ svM a ≤ exp 3` for all `a ≥ 1`. -/
lemma svM_bounds {a : ℕ} (ha : 1 ≤ a) : 0 ≤ svM a ∧ svM a ≤ Real.exp 3 := by
  obtain ⟨C, hC, hSV⟩ := Conjectures.TriangleLogSaving.SV1.2.2.2
  have htend : Filter.Tendsto (fun Y : ℕ => (∑ q ∈ Finset.Icc 1 Y, svV a q) / (Y : ℝ))
      Filter.atTop (nhds (svM a)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K : ℝ := C * svP (1 / 2) a
    have hK0 : 0 ≤ K := mul_nonneg hC.le (le_trans zero_le_one (svP_ge_one (by norm_num) a))
    refine ⟨max 1 (⌈(K / ε + 1) ^ 2⌉₊), fun Y hY => ?_⟩
    have hY1 : 1 ≤ Y := le_trans (le_max_left _ _) hY
    have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
    have hYsq : (K / ε + 1) ^ 2 ≤ (Y : ℝ) := by
      have h1 : ⌈(K / ε + 1) ^ 2⌉₊ ≤ Y := le_trans (le_max_right _ _) hY
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hsqrt : K / ε + 1 ≤ Real.sqrt (Y : ℝ) := by
      rw [Real.le_sqrt (by positivity) hY0.le]; exact hYsq
    have hSVY := hSV a Y ha hY1
    rw [Real.dist_eq]
    have hdiv : (∑ q ∈ Finset.Icc 1 Y, svV a q) / (Y : ℝ) - svM a =
        ((∑ q ∈ Finset.Icc 1 Y, svV a q) - svM a * (Y : ℝ)) / (Y : ℝ) := by
      field_simp [hY0.ne']
    rw [hdiv, abs_div, abs_of_pos hY0]
    have h1 : |(∑ q ∈ Finset.Icc 1 Y, svV a q) - svM a * (Y : ℝ)| / (Y : ℝ) ≤
        K / Real.sqrt (Y : ℝ) := by
      rw [div_le_div_iff₀ hY0 (Real.sqrt_pos.mpr hY0)]
      have hsqY : Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) = (Y : ℝ) := Real.mul_self_sqrt hY0.le
      have hbound : |(∑ q ∈ Finset.Icc 1 Y, svV a q) - svM a * (Y : ℝ)| ≤ K * Real.sqrt (Y : ℝ) := by
        have hSVY' : |(∑ q ∈ Finset.Icc 1 Y, svV a q) - svM a * (Y : ℝ)| ≤
            C * Real.sqrt (Y : ℝ) * svP (1 / 2) a := hSVY
        exact hSVY'.trans_eq (by unfold K; ring)
      nlinarith [Real.sqrt_pos.mpr hY0]
    have h2 : K / Real.sqrt (Y : ℝ) < ε := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr hY0)]
      have h3 : K / ε < Real.sqrt (Y : ℝ) := by linarith
      have h4 := (div_lt_iff₀ hε).mp h3
      linarith
    exact lt_of_le_of_lt h1 h2
  have hge0 : ∀ᶠ Y : ℕ in Filter.atTop, (0 : ℝ) ≤ (∑ q ∈ Finset.Icc 1 Y, svV a q) / (Y : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with Y hY
    refine div_nonneg (Finset.sum_nonneg (fun q _ => svV_nonneg a q)) (Nat.cast_nonneg Y)
  have hleE : ∀ᶠ Y : ℕ in Filter.atTop, (∑ q ∈ Finset.Icc 1 Y, svV a q) / (Y : ℝ) ≤ Real.exp 3 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with Y hY
    have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    rw [div_le_iff₀ hY0]
    have hle : ∑ q ∈ Finset.Icc 1 Y, svV a q ≤ ∑ q ∈ Finset.Icc 1 Y, ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum (fun q _ => ?_)
      unfold svV
      split_ifs
      · exact le_rfl
      · positivity
    exact hle.trans (sum_sq_ratio_le Y)
  exact ⟨ge_of_tendsto htend hge0, le_of_tendsto htend hleE⟩

/-- Piecewise-linear trapezoid cutoff: `1` on `[1/2, 2]`, `0` outside `(1/4, 3)`, 4-Lipschitz. -/
def trapCutoff (r : ℝ) : ℝ :=
  min 1 (max 0 (min (4 * r - 1) (3 - r)))

lemma trapCutoff_bounds (r : ℝ) : 0 ≤ trapCutoff r ∧ trapCutoff r ≤ 1 := by
  unfold trapCutoff
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma trapCutoff_eq_one {r : ℝ} (h1 : 1 / 2 ≤ r) (h2 : r ≤ 2) : trapCutoff r = 1 := by
  unfold trapCutoff
  have hA : (1 : ℝ) ≤ 4 * r - 1 := by linarith
  have hB : (1 : ℝ) ≤ 3 - r := by linarith
  have hm : (1 : ℝ) ≤ min (4 * r - 1) (3 - r) := le_min hA hB
  rw [max_eq_right (le_trans zero_le_one hm), min_eq_left hm]

lemma trapCutoff_eq_zero_left {r : ℝ} (h : r ≤ 1 / 4) : trapCutoff r = 0 := by
  unfold trapCutoff
  have h1 : min (4 * r - 1) (3 - r) ≤ 0 := (min_le_left _ _).trans (by linarith)
  rw [max_eq_left h1, min_eq_right zero_le_one]

lemma trapCutoff_eq_zero_right {r : ℝ} (h : 3 ≤ r) : trapCutoff r = 0 := by
  unfold trapCutoff
  have h1 : min (4 * r - 1) (3 - r) ≤ 0 := (min_le_right _ _).trans (by linarith)
  rw [max_eq_left h1, min_eq_right zero_le_one]

lemma trapCutoff_lip (r r' : ℝ) : |trapCutoff r' - trapCutoff r| ≤ 4 * |r' - r| := by
  unfold trapCutoff
  have hmin_lip : ∀ a b c d : ℝ, |min a b - min c d| ≤ max |a - c| |b - d| := by
    intro a b c d
    rw [abs_le]
    have hac := abs_le.mp (le_max_left |a - c| |b - d|)
    have hbd := abs_le.mp (le_max_right |a - c| |b - d|)
    constructor
    · rw [le_sub_iff_add_le]
      refine le_min ?_ ?_
      · linarith [min_le_left c d]
      · linarith [min_le_right c d]
    · refine sub_le_iff_le_add.mpr (min_le_iff.mpr ?_)
      rcases le_total c d with h | h
      · left; rw [min_eq_left h]; linarith [min_le_left a b]
      · right; rw [min_eq_right h]; linarith [min_le_right a b]
  have hmax_lip : ∀ a b c d : ℝ, |max a b - max c d| ≤ max |a - c| |b - d| := by
    intro a b c d
    have heq : max a b - max c d = -(min (-a) (-b) - min (-c) (-d)) := by
      simp [min_neg_neg]; ring
    rw [heq, abs_neg]
    have h := hmin_lip (-a) (-b) (-c) (-d)
    have h1 : |-a - -c| = |a - c| := by rw [show -a - -c = -(a - c) by ring, abs_neg]
    have h2 : |-b - -d| = |b - d| := by rw [show -b - -d = -(b - d) by ring, abs_neg]
    rwa [h1, h2] at h
  calc |min 1 (max 0 (min (4 * r' - 1) (3 - r'))) - min 1 (max 0 (min (4 * r - 1) (3 - r)))|
      ≤ max |(1 : ℝ) - 1| |max 0 (min (4 * r' - 1) (3 - r')) - max 0 (min (4 * r - 1) (3 - r))| :=
        hmin_lip _ _ _ _
    _ = |max 0 (min (4 * r' - 1) (3 - r')) - max 0 (min (4 * r - 1) (3 - r))| := by
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    _ ≤ max |(0 : ℝ) - 0| |min (4 * r' - 1) (3 - r') - min (4 * r - 1) (3 - r)| := hmax_lip _ _ _ _
    _ = |min (4 * r' - 1) (3 - r') - min (4 * r - 1) (3 - r)| := by
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    _ ≤ max |(4 * r' - 1) - (4 * r - 1)| |(3 - r') - (3 - r)| := hmin_lip _ _ _ _
    _ = max (4 * |r' - r|) |r' - r| := by
        rw [show (4 * r' - 1) - (4 * r - 1) = 4 * (r' - r) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 4),
          show (3 - r') - (3 - r) = -(r' - r) by ring, abs_neg]
    _ = 4 * |r' - r| := max_eq_left (by linarith [abs_nonneg (r' - r)])

lemma trapCutoff_continuous : Continuous trapCutoff := by
  unfold trapCutoff; fun_prop

/-- Point-dependent kernel matching `(wCut W Q₀ q) * (N / q^2) * phiHat(N * (a/q - a/u))` via `(N / u^2) * kVar`. -/
def kVar (Φ W : ℝ → ℝ) (N Q₀ a : ℕ) (s₀ u t : ℝ) : ℂ :=
  let r := 1 + t / (u * s₀)
  if r ≤ 1 / 4 then 0
  else ((trapCutoff r * wCut W (Q₀ : ℝ) (u * r) / r ^ 2 : ℝ) : ℂ) *
    phiHat Φ ((N : ℝ) * ((a : ℝ) / (u * r) - (a : ℝ) / u))

lemma kVar_eq_zero_of_outside (Φ W : ℝ → ℝ) (N Q₀ a : ℕ) (s₀ u t : ℝ)
    (hout : 1 + t / (u * s₀) ≤ 1 / 4 ∨ 3 ≤ 1 + t / (u * s₀)) :
    kVar Φ W N Q₀ a s₀ u t = 0 := by
  unfold kVar
  dsimp only
  rcases hout with h1 | h2
  · rw [ite_eq_left h1]
  · split_ifs
    · rfl
    · rw [trapCutoff_eq_zero_right h2]; simp

lemma kVar_eq_weighted_term (Φ W : ℝ → ℝ) (N Q₀ a q : ℕ) (s₀ u : ℝ)
    (hu : 0 < u) (hs₀ : 0 < s₀) (hq1 : (1 / 2 : ℝ) * u ≤ (q : ℝ)) (hq2 : (q : ℝ) ≤ 2 * u) :
    (((N : ℝ) / u ^ 2 : ℝ) : ℂ) * kVar Φ W N Q₀ a s₀ u (((q : ℝ) - u) * s₀) =
      (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((N : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) *
        phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - (a : ℝ) / u)) := by
  have hr : 1 + ((q : ℝ) - u) * s₀ / (u * s₀) = (q : ℝ) / u := by
    field_simp [hu.ne', hs₀.ne']; ring
  have hr1 : 1 / 2 ≤ (q : ℝ) / u := (le_div_iff₀ hu).mpr hq1
  have hr2 : (q : ℝ) / u ≤ 2 := (div_le_iff₀ hu).mpr hq2
  have hnot : ¬ (q : ℝ) / u ≤ 1 / 4 := by linarith
  have hur : u * ((q : ℝ) / u) = (q : ℝ) := mul_div_cancel₀ _ hu.ne'
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  unfold kVar
  dsimp only
  rw [hr, ite_eq_right hnot, trapCutoff_eq_one hr1 hr2, one_mul, hur]
  push_cast
  field_simp [hu.ne', hq0]

/-- Lipschitz bound on the real scalar prefactor `G(t)` of `kVar`. -/
private lemma kVar_G_lip {W : ℝ → ℝ} (hW : ∀ n : ℕ, ContDiff ℝ n W)
    (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x)
    {Cw : ℝ} (hCw : 0 < Cw)
    (hWder : ∀ (Q₀ : ℝ), 0 < Q₀ →
      let w1 : ℝ → ℝ := fun t => -(2 * Q₀ / t ^ 2) * iteratedDeriv 1 (etaCut W) (2 * Q₀ / t)
      let w2 : ℝ → ℝ := fun t =>
        (4 * Q₀ / t ^ 3) * iteratedDeriv 1 (etaCut W) (2 * Q₀ / t) +
        (4 * Q₀ ^ 2 / t ^ 4) * iteratedDeriv 2 (etaCut W) (2 * Q₀ / t)
      (∀ t : ℝ, 0 < t → HasDerivAt (wCut W Q₀) (w1 t) t) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt w1 (w2 t) t) ∧
      ContinuousOn w2 (Set.Ici (1 : ℝ)) ∧
      (∀ t : ℝ, 0 < t → |w1 t| ≤ Cw / t) ∧
      (∀ t : ℝ, 0 < t → |w2 t| ≤ Cw / t ^ 2))
    {Q₀ : ℕ} {u s₀ : ℝ} (hQ₀ : 2 ≤ Q₀) (hu0 : 0 < u) (hRge4 : 4 ≤ u * s₀) :
    let G : ℝ → ℝ := fun t =>
      let r := 1 + t / (u * s₀)
      if r ≤ 1 / 4 then 0 else trapCutoff r * wCut W (Q₀ : ℝ) (u * r) / r ^ 2
    ∀ t t' : ℝ, |G t' - G t| ≤ (1000 + 64 * Cw) * |t' - t| := by
  intro G t t'
  have hQ0 : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (show 0 < Q₀ by omega)
  have hRpos : 0 < u * s₀ := by linarith
  obtain ⟨hw1_d, _, _, hbw1, _⟩ := hWder (Q₀ : ℝ) hQ0
  have hw_lip : ∀ r r' : ℝ, 1 / 4 ≤ r → 1 / 4 ≤ r' →
      |wCut W (Q₀ : ℝ) (u * r') - wCut W (Q₀ : ℝ) (u * r)| ≤ 4 * Cw * |r' - r| := by
    intro r r' hr hr'
    have hdiff : ∀ s ∈ Set.Icc (min r r') (max r r'),
        HasDerivAt (fun y : ℝ => wCut W (Q₀ : ℝ) (u * y))
          ((-(2 * (Q₀ : ℝ) / (u * s) ^ 2) * iteratedDeriv 1 (etaCut W) (2 * (Q₀ : ℝ) / (u * s))) * u) s := by
      intro s hs
      have hs0 : 0 < s := by
        have : 1 / 4 ≤ min r r' := le_min hr hr'
        linarith [hs.1]
      have hmul : HasDerivAt (fun y : ℝ => u * y) u s := by simpa using (hasDerivAt_id s).const_mul u
      exact (hw1_d (u * s) (mul_pos hu0 hs0)).comp s hmul
    have hbd : ∀ s ∈ Set.Icc (min r r') (max r r'),
        ‖deriv (fun y : ℝ => wCut W (Q₀ : ℝ) (u * y)) s‖ ≤ 4 * Cw := by
      intro s hs
      have hs14 : 1 / 4 ≤ s := le_trans (le_min hr hr') hs.1
      have hs0 : 0 < s := by linarith
      rw [(hdiff s hs).deriv, Real.norm_eq_abs, abs_mul, abs_of_pos hu0]
      have hb := hbw1 (u * s) (mul_pos hu0 hs0)
      calc |-(2 * (Q₀ : ℝ) / (u * s) ^ 2) * iteratedDeriv 1 (etaCut W) (2 * (Q₀ : ℝ) / (u * s))| * u
          ≤ (Cw / (u * s)) * u := mul_le_mul_of_nonneg_right hb hu0.le
        _ = Cw / s := by field_simp [hu0.ne', hs0.ne']
        _ ≤ Cw / (1 / 4) := div_le_div_of_nonneg_left hCw.le (by norm_num) hs14
        _ = 4 * Cw := by ring
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (hdiff s hs).differentiableAt) hbd (convex_Icc _ _)
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    simpa [Real.norm_eq_abs] using hmv
  let r := 1 + t / (u * s₀)
  let r' := 1 + t' / (u * s₀)
  have hr_diff : |r' - r| ≤ |t' - t| / 4 := by
    unfold r r'
    rw [show (1 + t' / (u * s₀)) - (1 + t / (u * s₀)) = (t' - t) / (u * s₀) by ring,
      abs_div, abs_of_pos hRpos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hRge4
  have hG_core : ∀ a b : ℝ, 1 / 4 ≤ a → 1 / 4 ≤ b →
      |trapCutoff b * wCut W (Q₀ : ℝ) (u * b) / b ^ 2 -
       trapCutoff a * wCut W (Q₀ : ℝ) (u * a) / a ^ 2| ≤ (4000 + 256 * Cw) * |b - a| := by
    intro a b ha' hb'
    have ha0' : 0 < a := by linarith
    have hb0' : 0 < b := by linarith
    have htb := trapCutoff_bounds b
    have hwa := wCut_bounds (hW 0).continuous hWsupp hW0 hWpos (Q₀ : ℝ) (u * a)
    have hwb := wCut_bounds (hW 0).continuous hWsupp hW0 hWpos (Q₀ : ℝ) (u * b)
    have hta := trapCutoff_bounds a
    have hinv_lip : |1 / b ^ 2 - 1 / a ^ 2| ≤ 128 * |b - a| := by
      have heq : 1 / b ^ 2 - 1 / a ^ 2 = -(b - a) * (b + a) / (a ^ 2 * b ^ 2) := by
        field_simp [ha0'.ne', hb0'.ne']; ring
      rw [heq, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < b + a),
        abs_of_pos (by positivity : 0 < a ^ 2 * b ^ 2)]
      have h1 : (b + a) / (a ^ 2 * b ^ 2) = 1 / (a ^ 2 * b) + 1 / (a * b ^ 2) := by
        field_simp [ha0'.ne', hb0'.ne']
      have ha2 : (1 / 16 : ℝ) ≤ a ^ 2 := by nlinarith
      have hb2 : (1 / 16 : ℝ) ≤ b ^ 2 := by nlinarith
      have h2 : 1 / (a ^ 2 * b) ≤ 64 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 / 64 : ℝ) ≤ a ^ 2 * b := by nlinarith
        linarith
      have h3 : 1 / (a * b ^ 2) ≤ 64 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 / 64 : ℝ) ≤ a * b ^ 2 := by nlinarith
        linarith
      rw [mul_div_assoc, h1]
      exact (mul_le_mul_of_nonneg_left (show 1 / (a ^ 2 * b) + 1 / (a * b ^ 2) ≤ 128 by linarith)
        (abs_nonneg _)).trans_eq (by ring)
    have hnum_lip : |trapCutoff b * wCut W (Q₀ : ℝ) (u * b) -
        trapCutoff a * wCut W (Q₀ : ℝ) (u * a)| ≤ (4 + 4 * Cw) * |b - a| := by
      have hsplit : trapCutoff b * wCut W (Q₀ : ℝ) (u * b) -
          trapCutoff a * wCut W (Q₀ : ℝ) (u * a) =
          (trapCutoff b - trapCutoff a) * wCut W (Q₀ : ℝ) (u * b) +
          trapCutoff a * (wCut W (Q₀ : ℝ) (u * b) - wCut W (Q₀ : ℝ) (u * a)) := by ring
      rw [hsplit]
      calc |(trapCutoff b - trapCutoff a) * wCut W (Q₀ : ℝ) (u * b) +
            trapCutoff a * (wCut W (Q₀ : ℝ) (u * b) - wCut W (Q₀ : ℝ) (u * a))|
          ≤ |(trapCutoff b - trapCutoff a) * wCut W (Q₀ : ℝ) (u * b)| +
            |trapCutoff a * (wCut W (Q₀ : ℝ) (u * b) - wCut W (Q₀ : ℝ) (u * a))| := abs_add_le _ _
        _ ≤ 4 * |b - a| * 1 + 1 * (4 * Cw * |b - a|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hwb.1, abs_of_nonneg hta.1]
            exact add_le_add
              (mul_le_mul (trapCutoff_lip a b) hwb.2 hwb.1 (by positivity))
              (mul_le_mul hta.2 (hw_lip a b ha' hb') (abs_nonneg _) zero_le_one)
        _ = (4 + 4 * Cw) * |b - a| := by ring
    have hsplit : trapCutoff b * wCut W (Q₀ : ℝ) (u * b) / b ^ 2 -
        trapCutoff a * wCut W (Q₀ : ℝ) (u * a) / a ^ 2 =
        (trapCutoff b * wCut W (Q₀ : ℝ) (u * b) - trapCutoff a * wCut W (Q₀ : ℝ) (u * a)) / b ^ 2 +
        (trapCutoff a * wCut W (Q₀ : ℝ) (u * a)) * (1 / b ^ 2 - 1 / a ^ 2) := by ring
    rw [hsplit]
    have h1b2 : 1 / b ^ 2 ≤ 16 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have hprod_le1 : |trapCutoff a * wCut W (Q₀ : ℝ) (u * a)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hta.1 hwa.1)]; nlinarith [hta.2, hwa.2]
    calc |(trapCutoff b * wCut W (Q₀ : ℝ) (u * b) - trapCutoff a * wCut W (Q₀ : ℝ) (u * a)) / b ^ 2 +
          (trapCutoff a * wCut W (Q₀ : ℝ) (u * a)) * (1 / b ^ 2 - 1 / a ^ 2)|
        ≤ |(trapCutoff b * wCut W (Q₀ : ℝ) (u * b) - trapCutoff a * wCut W (Q₀ : ℝ) (u * a)) / b ^ 2| +
          |(trapCutoff a * wCut W (Q₀ : ℝ) (u * a)) * (1 / b ^ 2 - 1 / a ^ 2)| := abs_add_le _ _
      _ ≤ (4 + 4 * Cw) * |b - a| * 16 + 1 * (128 * |b - a|) := by
          rw [abs_div, abs_of_pos (by positivity : 0 < b ^ 2), abs_mul, div_eq_mul_inv]
          refine add_le_add ?_ ?_
          · exact mul_le_mul hnum_lip (by simpa [one_div] using h1b2) (by positivity) (by positivity)
          · exact mul_le_mul hprod_le1 hinv_lip (abs_nonneg _) zero_le_one
      _ = (192 + 64 * Cw) * |b - a| := by ring
      _ ≤ (4000 + 256 * Cw) * |b - a| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hG_clamp : ∀ s : ℝ, G s =
      trapCutoff (max (1 / 4) (1 + s / (u * s₀))) *
        wCut W (Q₀ : ℝ) (u * max (1 / 4) (1 + s / (u * s₀))) /
        (max (1 / 4) (1 + s / (u * s₀))) ^ 2 := by
    intro s
    unfold G; dsimp only
    by_cases hs : 1 + s / (u * s₀) ≤ 1 / 4
    · rw [ite_eq_left hs, max_eq_left hs, trapCutoff_eq_zero_left le_rfl]; simp
    · push Not at hs
      rw [ite_eq_right (by linarith), max_eq_right hs.le]
  rw [hG_clamp t', hG_clamp t]
  have hmax_lip : |max (1 / 4 : ℝ) r' - max (1 / 4 : ℝ) r| ≤ |r' - r| := by
    rcases le_total r (1 / 4) with h1 | h1 <;> rcases le_total r' (1 / 4) with h2 | h2
    · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
    · rw [max_eq_left h1, max_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_right h1, max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_right h1, max_eq_right h2]
  calc _ ≤ (4000 + 256 * Cw) * |max (1 / 4 : ℝ) r' - max (1 / 4 : ℝ) r| :=
          hG_core _ _ (le_max_left _ _) (le_max_left _ _)
    _ ≤ (4000 + 256 * Cw) * |r' - r| := mul_le_mul_of_nonneg_left hmax_lip (by positivity)
    _ ≤ (4000 + 256 * Cw) * (|t' - t| / 4) := mul_le_mul_of_nonneg_left hr_diff (by positivity)
    _ = (1000 + 64 * Cw) * |t' - t| := by ring

/-- Lipschitz bound `hk2` for `kVar` on `u ∈ [Q, (3/2) Q]`. -/
private lemma kVar_lip_bound {Φ W : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hΦsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {C0 C1 Cw Ck lam : ℝ} (hC0 : 0 < C0) (hC1 : 0 < C1) (hCw : 0 < Cw) (hCk : 0 < Ck)
    (hb1 : ∀ u : ℝ, ‖deriv (phiHat Φ) u‖ ≤ C1 / (1 + |u|) ^ 3)
    (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 9 / 4)
    (hCk_ge : (1000 + 64 * Cw) * 648 * C0 + 16 * (111 ^ 3 * 36 * C1) ≤ Ck)
    {N Q₀ a : ℕ} {s₀ u : ℝ}
    (harg_eq : ∀ t : ℝ, let r := 1 + t / (u * s₀); r ≠ 0 →
      (N : ℝ) * ((a : ℝ) / (u * r) - (a : ℝ) / u) = -lam * t / r)
    (hphi_bound : ∀ t : ℝ, let r := 1 + t / (u * s₀); 1 / 4 ≤ r → r ≤ 3 →
      ‖phiHat Φ ((N : ℝ) * ((a : ℝ) / (u * r) - (a : ℝ) / u))‖ ≤ 81 * C0 / (1 + |t|) ^ 4)
    (hG_bound : ∀ t : ℝ,
      let G : ℝ → ℝ := fun s =>
        let r := 1 + s / (u * s₀)
        if r ≤ 1 / 4 then 0 else trapCutoff r * wCut W (Q₀ : ℝ) (u * r) / r ^ 2
      0 ≤ G t ∧ G t ≤ 16)
    (hG_lip : ∀ t t' : ℝ,
      let G : ℝ → ℝ := fun s =>
        let r := 1 + s / (u * s₀)
        if r ≤ 1 / 4 then 0 else trapCutoff r * wCut W (Q₀ : ℝ) (u * r) / r ^ 2
      |G t' - G t| ≤ (1000 + 64 * Cw) * |t' - t|) :
    ∀ t t' : ℝ, |t' - t| ≤ 1 →
      ‖kVar Φ W N Q₀ a s₀ u t' - kVar Φ W N Q₀ a s₀ u t‖ ≤ Ck * |t' - t| / (1 + |t|) ^ 3 := by
  let G : ℝ → ℝ := fun s =>
    let r := 1 + s / (u * s₀)
    if r ≤ 1 / 4 then 0 else trapCutoff r * wCut W (Q₀ : ℝ) (u * r) / r ^ 2
  intro t t' hdt
  let r := 1 + t / (u * s₀)
  let r' := 1 + t' / (u * s₀)
  have h1tt' : 1 + |t| ≤ 2 * (1 + |t'|) := by
    have htri : |t| ≤ |t'| + |t' - t| := by
      have : t = t' - (t' - t) := by ring
      conv_lhs => rw [this]
      exact abs_sub t' (t' - t)
    linarith [abs_nonneg t']
  by_cases hr_in : 1 / 4 < r ∧ r < 3
  · by_cases hr'_in : 1 / 4 < r' ∧ r' < 3
    · -- Both `r` and `r'` are in `(1/4, 3)`
      let arg : ℝ → ℝ := fun s => (N : ℝ) * ((a : ℝ) / (u * (1 + s / (u * s₀))) - (a : ℝ) / u)
      have hkeq_t : kVar Φ W N Q₀ a s₀ u t = (G t : ℂ) * phiHat Φ (arg t) := by
        unfold kVar G arg; dsimp only; rw [ite_eq_right (by linarith [hr_in.1]), ite_eq_right (by linarith [hr_in.1])]
      have hkeq_t' : kVar Φ W N Q₀ a s₀ u t' = (G t' : ℂ) * phiHat Φ (arg t') := by
        unfold kVar G arg; dsimp only; rw [ite_eq_right (by linarith [hr'_in.1]), ite_eq_right (by linarith [hr'_in.1])]
      rw [hkeq_t', hkeq_t]
      have hsplit : (G t' : ℂ) * phiHat Φ (arg t') - (G t : ℂ) * phiHat Φ (arg t) =
          ((G t' - G t : ℝ) : ℂ) * phiHat Φ (arg t) +
          (G t' : ℂ) * (phiHat Φ (arg t') - phiHat Φ (arg t)) := by push_cast; ring
      rw [hsplit]
      -- Term 1: `|G t' - G t| * ‖phiHat (arg t)‖`
      have ht1 : ‖((G t' - G t : ℝ) : ℂ) * phiHat Φ (arg t)‖ ≤
          (1000 + 64 * Cw) * 81 * C0 * |t' - t| / (1 + |t|) ^ 3 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hpb := (hphi_bound t hr_in.1.le hr_in.2.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by norm_num : 3 ≤ 4)))
        calc |G t' - G t| * ‖phiHat Φ (arg t)‖
            ≤ ((1000 + 64 * Cw) * |t' - t|) * (81 * C0 / (1 + |t|) ^ 3) :=
              mul_le_mul (hG_lip t t') hpb (norm_nonneg _) (by positivity)
          _ = (1000 + 64 * Cw) * 81 * C0 * |t' - t| / (1 + |t|) ^ 3 := by ring
      -- Term 2: `G t' * ‖phiHat (arg t') - phiHat (arg t)‖` via MVT on `phiHat`
      have hrpos : 0 < r := by linarith [hr_in.1]
      have hr'pos : 0 < r' := by linarith [hr'_in.1]
      have harg_diff : |arg t' - arg t| ≤ 36 * |t' - t| := by
        unfold arg
        rw [harg_eq t' hr'pos.ne', harg_eq t hrpos.ne']
        have heq : -lam * t' / r' - -lam * t / r = -lam * (t' - t) / (r * r') := by
          have hnum : t' * r - t * r' = t' - t := by unfold r r'; ring
          field_simp [hrpos.ne', hr'pos.ne']
          linear_combination -lam * hnum
        rw [heq, abs_div, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < lam),
          abs_of_pos (mul_pos hrpos hr'pos)]
        rw [div_le_iff₀ (mul_pos hrpos hr'pos)]
        have hrr : (1 / 16 : ℝ) ≤ r * r' := by nlinarith [hr_in.1, hr'_in.1]
        nlinarith [abs_nonneg (t' - t)]
      have hphi_diff : ‖phiHat Φ (arg t') - phiHat Φ (arg t)‖ ≤
          (111 ^ 3 * 36 * C1) * |t' - t| / (1 + |t|) ^ 3 := by
        have hdiff : ∀ ξ ∈ Set.Icc (min (arg t) (arg t')) (max (arg t) (arg t')),
            DifferentiableAt ℝ (phiHat Φ) ξ :=
          fun ξ _ => (phiHat_contDiff hΦ hΦsupp 1).differentiable (by simp) ξ
        have hbd : ∀ ξ ∈ Set.Icc (min (arg t) (arg t')) (max (arg t) (arg t')),
            ‖deriv (phiHat Φ) ξ‖ ≤ 111 ^ 3 * C1 / (1 + |t|) ^ 3 := by
          intro ξ hξ
          have hξ_close : |ξ - arg t| ≤ 36 := by
            have h36 : |arg t' - arg t| ≤ 36 := harg_diff.trans (by linarith)
            rw [abs_le] at h36 ⊢
            rcases le_total (arg t) (arg t') with hle | hle
            · rw [min_eq_left hle, max_eq_right hle] at hξ; constructor <;> linarith [hξ.1, hξ.2]
            · rw [min_eq_right hle, max_eq_left hle] at hξ; constructor <;> linarith [hξ.1, hξ.2]
          have hargt_ge : |t| / 3 ≤ |arg t| := by
            unfold arg; rw [harg_eq t hrpos.ne', abs_div, abs_mul, abs_neg,
              abs_of_pos (by linarith : 0 < lam), abs_of_pos hrpos]
            rw [div_le_div_iff₀ (by norm_num) hrpos]
            nlinarith [abs_nonneg t, hr_in.2]
          have htri : |arg t| ≤ |ξ| + |ξ - arg t| := by
            have heq : arg t = ξ - (ξ - arg t) := by ring
            conv_lhs => rw [heq]
            exact abs_sub ξ (ξ - arg t)
          have h111 : 1 + |t| ≤ 111 * (1 + |ξ|) := by linarith [abs_nonneg ξ]
          have hp3 : (1 + |t|) ^ 3 ≤ 111 ^ 3 * (1 + |ξ|) ^ 3 := by
            calc (1 + |t|) ^ 3 ≤ (111 * (1 + |ξ|)) ^ 3 := pow_le_pow_left₀ (by positivity) h111 3
              _ = 111 ^ 3 * (1 + |ξ|) ^ 3 := mul_pow _ _ _
          calc ‖deriv (phiHat Φ) ξ‖ ≤ C1 / (1 + |ξ|) ^ 3 := hb1 ξ
            _ ≤ 111 ^ 3 * C1 / (1 + |t|) ^ 3 := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hp3]
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbd (convex_Icc _ _)
          ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
        rw [Real.norm_eq_abs] at hmv
        calc ‖phiHat Φ (arg t') - phiHat Φ (arg t)‖
            ≤ (111 ^ 3 * C1 / (1 + |t|) ^ 3) * |arg t' - arg t| := hmv
          _ ≤ (111 ^ 3 * C1 / (1 + |t|) ^ 3) * (36 * |t' - t|) :=
              mul_le_mul_of_nonneg_left harg_diff (by positivity)
          _ = (111 ^ 3 * 36 * C1) * |t' - t| / (1 + |t|) ^ 3 := by ring
      have ht2 : ‖(G t' : ℂ) * (phiHat Φ (arg t') - phiHat Φ (arg t))‖ ≤
          16 * (111 ^ 3 * 36 * C1) * |t' - t| / (1 + |t|) ^ 3 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hG_bound t').1]
        calc G t' * ‖phiHat Φ (arg t') - phiHat Φ (arg t)‖
            ≤ 16 * ((111 ^ 3 * 36 * C1) * |t' - t| / (1 + |t|) ^ 3) :=
              mul_le_mul (hG_bound t').2 hphi_diff (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      refine (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans ?_)
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hcoef : (1000 + 64 * Cw) * 81 * C0 + 16 * (111 ^ 3 * 36 * C1) ≤ Ck := by
        have : (1000 + 64 * Cw) * 81 * C0 ≤ (1000 + 64 * Cw) * 648 * C0 := by
          have : 0 ≤ (1000 + 64 * Cw) * C0 := by positivity
          linarith
        linarith [hCk_ge]
      have : (1000 + 64 * Cw) * 81 * C0 * |t' - t| + 16 * (111 ^ 3 * 36 * C1) * |t' - t| =
          ((1000 + 64 * Cw) * 81 * C0 + 16 * (111 ^ 3 * 36 * C1)) * |t' - t| := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
    · -- `r` in `(1/4, 3)`, `r'` outside `(1/4, 3)` => `kVar ... t' = 0` and `G t' = 0`!
      have hr'_out : r' ≤ 1 / 4 ∨ 3 ≤ r' := by
        simp only [not_and_or, not_lt] at hr'_in; exact hr'_in
      have hk'_zero : kVar Φ W N Q₀ a s₀ u t' = 0 := kVar_eq_zero_of_outside Φ W N Q₀ a s₀ u t' hr'_out
      have hG'_zero : G t' = 0 := by
        unfold G; dsimp only
        rcases hr'_out with h1 | h2
        · rw [ite_eq_left h1]
        · split_ifs
          · rfl
          · rw [trapCutoff_eq_zero_right h2]; simp
      have hkeq_t : kVar Φ W N Q₀ a s₀ u t =
          (G t : ℂ) * phiHat Φ ((N : ℝ) * ((a : ℝ) / (u * r) - (a : ℝ) / u)) := by
        unfold kVar G; dsimp only; rw [ite_eq_right (by linarith [hr_in.1]), ite_eq_right (by linarith [hr_in.1])]
      rw [hk'_zero, zero_sub, norm_neg, hkeq_t, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hGt : |G t| = |G t' - G t| := by rw [hG'_zero, zero_sub, abs_neg]
      rw [hGt]
      have hpb := (hphi_bound t hr_in.1.le hr_in.2.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by norm_num : 3 ≤ 4)))
      calc |G t' - G t| * ‖phiHat Φ ((N : ℝ) * ((a : ℝ) / (u * r) - (a : ℝ) / u))‖
          ≤ ((1000 + 64 * Cw) * |t' - t|) * (81 * C0 / (1 + |t|) ^ 3) :=
            mul_le_mul (hG_lip t t') hpb (norm_nonneg _) (by positivity)
        _ ≤ Ck * |t' - t| / (1 + |t|) ^ 3 := by
            rw [mul_div_assoc']
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have hcoef : (1000 + 64 * Cw) * 81 * C0 ≤ Ck := by
              have hnn : 0 ≤ 16 * (111 ^ 3 * 36 * C1) := by positivity
              have : (1000 + 64 * Cw) * 81 * C0 ≤ (1000 + 64 * Cw) * 648 * C0 := by
                have : 0 ≤ (1000 + 64 * Cw) * C0 := by positivity
                linarith
              linarith [hCk_ge]
            have : (1000 + 64 * Cw) * |t' - t| * (81 * C0) =
                ((1000 + 64 * Cw) * 81 * C0) * |t' - t| := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  · -- `r` outside `(1/4, 3)` => `kVar ... t = 0` and `G t = 0`!
    have hr_out : r ≤ 1 / 4 ∨ 3 ≤ r := by
      simp only [not_and_or, not_lt] at hr_in; exact hr_in
    have hk_zero : kVar Φ W N Q₀ a s₀ u t = 0 := kVar_eq_zero_of_outside Φ W N Q₀ a s₀ u t hr_out
    have hG_zero : G t = 0 := by
      unfold G; dsimp only
      rcases hr_out with h1 | h2
      · rw [ite_eq_left h1]
      · split_ifs
        · rfl
        · rw [trapCutoff_eq_zero_right h2]; simp
    by_cases hr'_in : 1 / 4 < r' ∧ r' < 3
    · have hkeq_t' : kVar Φ W N Q₀ a s₀ u t' =
          (G t' : ℂ) * phiHat Φ ((N : ℝ) * ((a : ℝ) / (u * r') - (a : ℝ) / u)) := by
        unfold kVar G; dsimp only; rw [ite_eq_right (by linarith [hr'_in.1]), ite_eq_right (by linarith [hr'_in.1])]
      rw [hk_zero, sub_zero, hkeq_t', norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hGt' : |G t'| = |G t' - G t| := by rw [hG_zero, sub_zero]
      rw [hGt']
      have hpb' := (hphi_bound t' hr'_in.1.le hr'_in.2.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by linarith [abs_nonneg t']) (by norm_num : 3 ≤ 4)))
      have hp3 : (1 + |t|) ^ 3 ≤ 8 * (1 + |t'|) ^ 3 := by
        calc (1 + |t|) ^ 3 ≤ (2 * (1 + |t'|)) ^ 3 := pow_le_pow_left₀ (by positivity) h1tt' 3
          _ = 8 * (1 + |t'|) ^ 3 := by rw [mul_pow]; norm_num
      have hpb : ‖phiHat Φ ((N : ℝ) * ((a : ℝ) / (u * r') - (a : ℝ) / u))‖ ≤
          648 * C0 / (1 + |t|) ^ 3 := by
        refine hpb'.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hp3]
      calc |G t' - G t| * ‖phiHat Φ ((N : ℝ) * ((a : ℝ) / (u * r') - (a : ℝ) / u))‖
          ≤ ((1000 + 64 * Cw) * |t' - t|) * (648 * C0 / (1 + |t|) ^ 3) :=
            mul_le_mul (hG_lip t t') hpb (norm_nonneg _) (by positivity)
        _ ≤ Ck * |t' - t| / (1 + |t|) ^ 3 := by
            rw [mul_div_assoc']
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have hcoef : (1000 + 64 * Cw) * 648 * C0 ≤ Ck := by
              have hnn : 0 ≤ 16 * (111 ^ 3 * 36 * C1) := by positivity
              linarith [hCk_ge]
            have : (1000 + 64 * Cw) * |t' - t| * (648 * C0) =
                ((1000 + 64 * Cw) * 648 * C0) * |t' - t| := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
    · have hr'_out : r' ≤ 1 / 4 ∨ 3 ≤ r' := by
        simp only [not_and_or, not_lt] at hr'_in; exact hr'_in
      rw [hk_zero, kVar_eq_zero_of_outside Φ W N Q₀ a s₀ u t' hr'_out, sub_self, norm_zero]
      positivity

/-- Uniform kernel decay and Lipschitz bounds for `kVar` on `u ∈ [Q, (3/2) Q]`. -/
lemma kVar_kernel_bounds {Φ W : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hΦsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hW : ∀ n : ℕ, ContDiff ℝ n W) (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) :
    ∃ Ck : ℝ, 0 < Ck ∧ ∀ (N Q₀ a : ℕ) (θ' u : ℝ),
      1 ≤ N → 2 ≤ Q₀ → 1 ≤ a → 0 < θ' →
      let Q : ℝ := (2 / 3 : ℝ) * (a : ℝ) / θ'
      let s₀ : ℝ := (N : ℝ) * θ' ^ 2 / (a : ℝ)
      4 ≤ Q * s₀ → u ∈ Set.Icc Q ((3 / 2 : ℝ) * Q) →
      (∀ t : ℝ, ‖kVar Φ W N Q₀ a s₀ u t‖ ≤ Ck / (1 + |t|) ^ 4) ∧
      (∀ t t' : ℝ, |t' - t| ≤ 1 →
        ‖kVar Φ W N Q₀ a s₀ u t' - kVar Φ W N Q₀ a s₀ u t‖ ≤ Ck * |t' - t| / (1 + |t|) ^ 3) := by
  obtain ⟨C0, hC0, hb0⟩ := phiHat_decay hΦ hΦsupp 4
  obtain ⟨C1, hC1, hb1⟩ := phiHat_deriv_decay hΦ hΦsupp 3
  obtain ⟨Cw, hCw, hWder⟩ := wCut_deriv_bounds hW hWsupp hW0 hWpos
  let Ck : ℝ := 1000000000 * (1 + Cw) * (C0 + C1)
  refine ⟨Ck, by positivity, ?_⟩
  intro N Q₀ a θ' u hN hQ₀ ha hθ' Q s₀ hQs hu
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hQpos : 0 < Q := by unfold Q; positivity
  have hs₀ : 0 < s₀ := by unfold s₀; positivity
  have hu0 : 0 < u := lt_of_lt_of_le hQpos hu.1
  have hRge4 : 4 ≤ u * s₀ := hQs.trans (mul_le_mul_of_nonneg_right hu.1 hs₀.le)
  -- Scale ratio `lam := N * a / (u^2 * s₀) ∈ [1, 9/4]`
  let lam : ℝ := (N : ℝ) * (a : ℝ) / (u ^ 2 * s₀)
  have hlam_eq : lam = ((a : ℝ) / (u * θ')) ^ 2 := by
    unfold lam s₀; field_simp [hN0.ne', ha0.ne', hu0.ne', hθ'.ne']
  have huθ1 : 2 / 3 ≤ u * θ' / (a : ℝ) := by
    have : (2 / 3 : ℝ) * (a : ℝ) / θ' ≤ u := hu.1
    rw [le_div_iff₀ ha0]; have := (div_le_iff₀ hθ').mp this; linarith
  have huθ2 : u * θ' / (a : ℝ) ≤ 1 := by
    have h2 : u ≤ (a : ℝ) / θ' := by
      have : u ≤ (3 / 2 : ℝ) * ((2 / 3 : ℝ) * (a : ℝ) / θ') := hu.2
      have hrw : (3 / 2 : ℝ) * ((2 / 3 : ℝ) * (a : ℝ) / θ') = (a : ℝ) / θ' := by ring
      linarith
    rw [div_le_one ha0]; exact (le_div_iff₀ hθ').mp h2
  have hlam1 : 1 ≤ lam := by
    rw [hlam_eq]
    have h1 : 1 ≤ (a : ℝ) / (u * θ') := (one_le_div (by positivity)).mpr (by
      have := (div_le_one ha0).mp huθ2; linarith)
    nlinarith
  have hlam2 : lam ≤ 9 / 4 := by
    rw [hlam_eq]
    have h1 : (a : ℝ) / (u * θ') ≤ 3 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := (le_div_iff₀ ha0).mp huθ1; linarith
    have h0 : 0 ≤ (a : ℝ) / (u * θ') := by positivity
    nlinarith
  -- Argument identity: `N * (a / (u * r) - a / u) = -lam * t / r`
  have harg_eq : ∀ t : ℝ, let r := 1 + t / (u * s₀); r ≠ 0 →
      (N : ℝ) * ((a : ℝ) / (u * r) - (a : ℝ) / u) = -lam * t / r := by
    intro t r hr
    dsimp only [lam, r] at hr ⊢
    have hden : u * s₀ + t ≠ 0 := by
      intro h0
      apply hr
      have h1 : 1 + t / (u * s₀) = (u * s₀ + t) / (u * s₀) := by field_simp [hu0.ne', hs₀.ne']
      rw [h1, h0, zero_div]
    field_simp [hu0.ne', hs₀.ne', hden]
    ring
  -- Helper decay for `phiHat` when `1/4 ≤ r ≤ 3`
  have hphi_bound : ∀ t : ℝ, let r := 1 + t / (u * s₀); 1 / 4 ≤ r → r ≤ 3 →
      ‖phiHat Φ ((N : ℝ) * ((a : ℝ) / (u * r) - (a : ℝ) / u))‖ ≤ 81 * C0 / (1 + |t|) ^ 4 := by
    intro t r hr1 hr2
    have hr0 : 0 < r := by linarith
    rw [harg_eq t hr0.ne']
    have habs : |t| / 3 ≤ |-lam * t / r| := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < lam), abs_of_pos hr0]
      rw [div_le_div_iff₀ (by norm_num) hr0]
      nlinarith [abs_nonneg t]
    have h13 : 1 + |t| ≤ 3 * (1 + |-lam * t / r|) := by linarith
    have hp4 : (1 + |t|) ^ 4 ≤ 81 * (1 + |-lam * t / r|) ^ 4 := by
      calc (1 + |t|) ^ 4 ≤ (3 * (1 + |-lam * t / r|)) ^ 4 := pow_le_pow_left₀ (by positivity) h13 4
        _ = 81 * (1 + |-lam * t / r|) ^ 4 := by rw [mul_pow]; norm_num
    calc ‖phiHat Φ (-lam * t / r)‖ ≤ C0 / (1 + |-lam * t / r|) ^ 4 := hb0 _
      _ ≤ 81 * C0 / (1 + |t|) ^ 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hp4]
  -- Define real scalar prefactor `G(t)`
  let G : ℝ → ℝ := fun t =>
    let r := 1 + t / (u * s₀)
    if r ≤ 1 / 4 then 0 else trapCutoff r * wCut W (Q₀ : ℝ) (u * r) / r ^ 2
  have hG_bound : ∀ t : ℝ, 0 ≤ G t ∧ G t ≤ 16 := by
    intro t
    unfold G; dsimp only
    split_ifs with h
    · norm_num
    · push Not at h
      have htb := trapCutoff_bounds (1 + t / (u * s₀))
      have hwb := wCut_bounds (hW 0).continuous hWsupp hW0 hWpos (Q₀ : ℝ) (u * (1 + t / (u * s₀)))
      have hr2 : (1 / 16 : ℝ) ≤ (1 + t / (u * s₀)) ^ 2 := by nlinarith
      constructor
      · exact div_nonneg (mul_nonneg htb.1 hwb.1) (sq_nonneg _)
      · rw [div_le_iff₀ (by positivity)]
        have hmul : trapCutoff (1 + t / (u * s₀)) * wCut W (Q₀ : ℝ) (u * (1 + t / (u * s₀))) ≤ 1 := by
          nlinarith [htb.1, htb.2, hwb.1, hwb.2]
        linarith
  have hCk_ge : (1000 + 64 * Cw) * 648 * C0 + 16 * (111 ^ 3 * 36 * C1) ≤ Ck := by
    have h1 : (1000 + 64 * Cw) * 648 ≤ 1000000000 * (1 + Cw) := by linarith
    have h2 : (16 * (111 ^ 3 * 36) : ℝ) ≤ 1000000000 * (1 + Cw) := by linarith
    have ht1 : (1000 + 64 * Cw) * 648 * C0 ≤ 1000000000 * (1 + Cw) * C0 :=
      mul_le_mul_of_nonneg_right h1 hC0.le
    have ht2 : 16 * (111 ^ 3 * 36 * C1) ≤ 1000000000 * (1 + Cw) * C1 := by
      have : 16 * (111 ^ 3 * 36 * C1) = (16 * (111 ^ 3 * 36)) * C1 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h2 hC1.le
    unfold Ck
    linarith [show 1000000000 * (1 + Cw) * (C0 + C1) =
      1000000000 * (1 + Cw) * C0 + 1000000000 * (1 + Cw) * C1 by ring]
  -- Part 1: `hk1`
  have hk1 : ∀ t : ℝ, ‖kVar Φ W N Q₀ a s₀ u t‖ ≤ Ck / (1 + |t|) ^ 4 := by
    intro t
    by_cases h1 : 1 + t / (u * s₀) ≤ 1 / 4
    · rw [kVar_eq_zero_of_outside Φ W N Q₀ a s₀ u t (Or.inl h1), norm_zero]; positivity
    · by_cases h2 : 3 ≤ 1 + t / (u * s₀)
      · rw [kVar_eq_zero_of_outside Φ W N Q₀ a s₀ u t (Or.inr h2), norm_zero]; positivity
      · push Not at h1 h2
        have hkeq : kVar Φ W N Q₀ a s₀ u t = (G t : ℂ) * phiHat Φ ((N : ℝ) * ((a : ℝ) / (u * (1 + t / (u * s₀))) - (a : ℝ) / u)) := by
          unfold kVar G; dsimp only; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
        rw [hkeq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hG_bound t).1]
        have hpb := hphi_bound t h1.le h2.le
        calc G t * ‖phiHat Φ ((N : ℝ) * ((a : ℝ) / (u * (1 + t / (u * s₀))) - (a : ℝ) / u))‖
            ≤ 16 * (81 * C0 / (1 + |t|) ^ 4) := mul_le_mul (hG_bound t).2 hpb (norm_nonneg _) (by norm_num)
          _ ≤ Ck / (1 + |t|) ^ 4 := by
              rw [mul_div_assoc']
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              have hnn1 : 0 ≤ 64 * Cw * 648 * C0 := by positivity
              have hnn2 : 0 ≤ 16 * (111 ^ 3 * 36 * C1) := by positivity
              linarith [hCk_ge, show (1000 + 64 * Cw) * 648 * C0 = 648000 * C0 + 64 * Cw * 648 * C0 by ring]
  -- Lipschitz bound on `G`
  have hG_lip : ∀ t t' : ℝ, |G t' - G t| ≤ (1000 + 64 * Cw) * |t' - t| :=
    kVar_G_lip hW hWsupp hW0 hWpos hCw hWder hQ₀ hu0 hRge4
  -- Part 2: `hk2`
  have hk2 : ∀ t t' : ℝ, |t' - t| ≤ 1 →
      ‖kVar Φ W N Q₀ a s₀ u t' - kVar Φ W N Q₀ a s₀ u t‖ ≤ Ck * |t' - t| / (1 + |t|) ^ 3 :=
    kVar_lip_bound hΦ hΦsupp hC0 hC1 hCw (by positivity) hb1 hlam1 hlam2 hCk_ge harg_eq hphi_bound hG_bound hG_lip
  exact ⟨hk1, hk2⟩

lemma kVar_continuousOn_u {Φ W : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hΦsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (_hW : ∀ n : ℕ, ContDiff ℝ n W) (_hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (N Q₀ a n : ℕ) {s₀ Q : ℝ} (hs₀ : 0 < s₀) (hQ : 0 < Q) :
    ContinuousOn (fun u : ℝ => kVar Φ W N Q₀ a s₀ u ((((n + 1 : ℕ) : ℝ) - u) * s₀))
      (Set.Icc Q ((3 / 2 : ℝ) * Q)) := by
  have heq : ∀ u ∈ Set.Icc Q ((3 / 2 : ℝ) * Q),
      kVar Φ W N Q₀ a s₀ u ((((n + 1 : ℕ) : ℝ) - u) * s₀) =
        ((trapCutoff (((n + 1 : ℕ) : ℝ) / u) * wCut W (Q₀ : ℝ) ((n + 1 : ℕ) : ℝ) /
          (((n + 1 : ℕ) : ℝ) / u) ^ 2 : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * ((a : ℝ) / ((n + 1 : ℕ) : ℝ) - (a : ℝ) / u)) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hQ hu.1
    have hr : 1 + (((n + 1 : ℕ) : ℝ) - u) * s₀ / (u * s₀) = ((n + 1 : ℕ) : ℝ) / u := by
      field_simp [hu0.ne', hs₀.ne']; ring
    have hur : u * (((n + 1 : ℕ) : ℝ) / u) = ((n + 1 : ℕ) : ℝ) := mul_div_cancel₀ _ hu0.ne'
    unfold kVar; dsimp only
    rw [hr, hur]
    by_cases hle : ((n + 1 : ℕ) : ℝ) / u ≤ 1 / 4
    · rw [ite_eq_left hle, trapCutoff_eq_zero_left hle]; simp
    · rw [ite_eq_right hle]
  refine ContinuousOn.congr ?_ heq
  have hdiv : ContinuousOn (fun u : ℝ => ((n + 1 : ℕ) : ℝ) / u) (Set.Icc Q ((3 / 2 : ℝ) * Q)) :=
    continuousOn_const.div continuousOn_id (fun u hu => (lt_of_lt_of_le hQ hu.1).ne')
  have hdiv_ne : ∀ u ∈ Set.Icc Q ((3 / 2 : ℝ) * Q), (((n + 1 : ℕ) : ℝ) / u) ^ 2 ≠ 0 := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hQ hu.1
    have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    exact pow_ne_zero 2 (div_ne_zero hn0.ne' hu0.ne')
  have hpre : ContinuousOn (fun u : ℝ =>
      trapCutoff (((n + 1 : ℕ) : ℝ) / u) * wCut W (Q₀ : ℝ) ((n + 1 : ℕ) : ℝ) /
        (((n + 1 : ℕ) : ℝ) / u) ^ 2) (Set.Icc Q ((3 / 2 : ℝ) * Q)) :=
    ((trapCutoff_continuous.comp_continuousOn hdiv).mul continuousOn_const).div (hdiv.pow 2) hdiv_ne
  have harg : ContinuousOn (fun u : ℝ => (N : ℝ) * ((a : ℝ) / ((n + 1 : ℕ) : ℝ) - (a : ℝ) / u))
      (Set.Icc Q ((3 / 2 : ℝ) * Q)) :=
    continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.div continuousOn_id (fun u hu => (lt_of_lt_of_le hQ hu.1).ne')))
  exact (Complex.continuous_ofReal.comp_continuousOn hpre).mul
    ((phiHat_continuous hΦ hΦsupp).comp_continuousOn harg)

/-- Variance bound on a single `a` over `[θ', (3/2) * θ']` via `core_varying` and change of variable `u = a / x`. -/
lemma single_a_interval_bound (hRH : RiemannHypothesis) {Φ W : ℝ → ℝ}
    (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ) (hΦsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hW : ∀ n : ℕ, ContDiff ℝ n W) (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Q₀ a : ℕ) (θ' : ℝ),
      1 ≤ N → 2 ≤ Q₀ → 1 ≤ a → 0 < θ' →
      let s₀ : ℝ := (N : ℝ) * θ' ^ 2 / (a : ℝ)
      let Q : ℝ := (2 / 3 : ℝ) * (a : ℝ) / θ'
      s₀ ≤ 1 → 16 ≤ Q → 4 ≤ Q * s₀ →
      let Ua : ℝ → ℂ := fun x =>
        (((N : ℝ) / ((a : ℝ) / x) ^ 2 : ℝ) : ℂ) *
          ∑' n : ℕ, ((svV a (n + 1) - svM a : ℝ) : ℂ) *
            kVar Φ W N Q₀ a s₀ ((a : ℝ) / x) ((((n + 1 : ℕ) : ℝ) - (a : ℝ) / x) * s₀)
      MeasureTheory.IntegrableOn (fun x => ‖Ua x‖ ^ 2) (Set.Icc θ' ((3 / 2 : ℝ) * θ')) ∧
      (∫ x in Set.Icc θ' ((3 / 2 : ℝ) * θ'), ‖Ua x‖ ^ 2) ≤
        C * θ' * ((N : ℝ) * θ' ^ 2) ^ ((3 / 2 : ℝ) - δ / 4) * (a : ℝ) ^ ((-7 / 2 : ℝ) + δ / 2) := by
  have hδ4 : 0 < δ / 4 := by linarith
  have hδ4le : δ / 4 ≤ 1 / 2 := by linarith
  obtain ⟨K, hK, HK⟩ := Conjectures.TriangleLogSaving.F05cV2Core.arith hRH hδ4 hδ4le
  obtain ⟨cP, hcP, HP⟩ := Conjectures.TriangleLogSaving.F05cV2Core.P_bound (δ := δ / 8) (by linarith)
  obtain ⟨Ck, hCk, Hk⟩ := kVar_kernel_bounds hΦ hΦsupp hW hWsupp hW0 hWpos
  refine ⟨100 * (5000000000 * Ck ^ 2 * K * cP ^ 2), by positivity, ?_⟩
  intro N Q₀ a θ' hN hQ₀ ha hθ' s₀ Q hs₀1 hQ16 hQs4 Ua
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hs₀ : 0 < s₀ := by unfold s₀; positivity
  have hQpos : 0 < Q := by unfold Q; positivity
  let kfn : ℝ → ℝ → ℂ := kVar Φ W N Q₀ a s₀
  let G : ℝ → ℝ := fun u =>
    ‖∑' n : ℕ, ((svV a (n + 1) - svM a : ℝ) : ℂ) *
      kfn u ((((n + 1 : ℕ) : ℝ) - u) * s₀)‖ ^ 2
  have hkb := fun u hu => Hk N Q₀ a θ' u hN hQ₀ ha hθ' hQs4 hu
  have hsum_u : ∀ u ∈ Set.Icc Q ((3 / 2 : ℝ) * Q),
      Summable (fun n : ℕ => ((svV a (n + 1) - svM a : ℝ) : ℂ) *
        kfn u ((((n + 1 : ℕ) : ℝ) - u) * s₀)) := fun u hu =>
    (f_summable a (kfn u) Ck hCk.le (hkb u hu).1 s₀ u hs₀).of_norm
  -- Measurability of `G` on `[Q, (3/2) Q]`
  have hmeasG : AEStronglyMeasurable G (volume.restrict (Set.Icc Q ((3 / 2 : ℝ) * Q))) := by
    let S : ℕ → ℝ → ℂ := fun M u =>
      ∑ n ∈ Finset.range M, ((svV a (n + 1) - svM a : ℝ) : ℂ) *
        kfn u ((((n + 1 : ℕ) : ℝ) - u) * s₀)
    have hmeasS : ∀ M : ℕ, AEStronglyMeasurable (S M) (volume.restrict (Set.Icc Q ((3 / 2 : ℝ) * Q))) := by
      intro M
      have hcont : ContinuousOn (S M) (Set.Icc Q ((3 / 2 : ℝ) * Q)) :=
        continuousOn_finsetSum _ (fun n _ => continuousOn_const.mul
          (kVar_continuousOn_u hΦ hΦsupp hW hWsupp N Q₀ a n hs₀ hQpos))
      exact hcont.aestronglyMeasurable measurableSet_Icc
    have hlim : ∀ᵐ u ∂(volume.restrict (Set.Icc Q ((3 / 2 : ℝ) * Q))),
        Filter.Tendsto (fun M => S M u) Filter.atTop
          (nhds (∑' n : ℕ, ((svV a (n + 1) - svM a : ℝ) : ℂ) *
            kfn u ((((n + 1 : ℕ) : ℝ) - u) * s₀))) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact (hsum_u u hu).hasSum.tendsto_sum_nat
    have hmeasT : AEStronglyMeasurable
        (fun u => ∑' n : ℕ, ((svV a (n + 1) - svM a : ℝ) : ℂ) *
          kfn u ((((n + 1 : ℕ) : ℝ) - u) * s₀))
        (volume.restrict (Set.Icc Q ((3 / 2 : ℝ) * Q))) :=
      aestronglyMeasurable_of_tendsto_ae Filter.atTop hmeasS hlim
    exact (hmeasT.norm).pow 2
  obtain ⟨hA1, hA2, hA3⟩ := HK a ha
  have hP1 : 1 ≤ svP (1 / 4) a := svP_ge_one (by norm_num) a
  have h32 : (1 + (1 / 2 : ℝ)) = 3 / 2 := by norm_num
  have hcore := core_varying a K (svP (1 / 4) a) (δ / 4) Ck hK hP1 hδ4 hδ4le hCk
    hA1 hA2 hA3 kfn s₀ Q (1 / 2) hs₀ hs₀1 hQ16 (by linarith) (by norm_num) (by norm_num)
    (by rw [h32]; exact hmeasG)
    (fun u hu => (hkb u (by rw [h32] at hu; exact hu)).1)
    (fun u hu => (hkb u (by rw [h32] at hu; exact hu)).2)
  have hG_int : IntegrableOn G (Set.Icc Q ((3 / 2 : ℝ) * Q)) := by
    have h1 := hcore.1; rw [h32] at h1; exact h1
  have hG_bd : (∫ u in Set.Icc Q ((3 / 2 : ℝ) * Q), G u) ≤
      5000000000 * Ck ^ 2 * K * svP (1 / 4) a ^ 2 * Q * (1 / s₀) ^ ((1 / 2 : ℝ) + δ / 4) := by
    have h2 := hcore.2; rw [h32] at h2; exact h2
  -- Change of variable `u(x) = a / x` from `x ∈ [θ', (3/2) θ']` to `u ∈ [Q, (3/2) Q]`
  have hMap : Set.MapsTo (fun x : ℝ => (a : ℝ) / x) (Set.Icc θ' ((3 / 2 : ℝ) * θ'))
      (Set.Icc Q ((3 / 2 : ℝ) * Q)) := by
    intro x hx
    unfold Q
    have hx0 : 0 < x := lt_of_lt_of_le hθ' hx.1
    constructor
    · rw [div_le_div_iff₀ hθ' hx0]; nlinarith [hx.2]
    · rw [show (3 / 2 : ℝ) * ((2 / 3 : ℝ) * (a : ℝ) / θ') = (a : ℝ) / θ' by ring]
      exact div_le_div_of_nonneg_left ha0.le hθ' hx.1
  -- Pointwise bound: `‖Ua x‖^2 ≤ (9/4 * N * θ'^2 / a^2)^2 * G(a / x) ≤ ... * G(a/x) * (a / x^2)`
  have hUa_eq : ∀ x ∈ Set.Icc θ' ((3 / 2 : ℝ) * θ'),
      ‖Ua x‖ ^ 2 = ((N : ℝ) * x ^ 2 / (a : ℝ) ^ 2) ^ 2 * G ((a : ℝ) / x) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hθ' hx.1
    unfold Ua G
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have : (N : ℝ) / ((a : ℝ) / x) ^ 2 = (N : ℝ) * x ^ 2 / (a : ℝ) ^ 2 := by
      field_simp [ha0.ne', hx0.ne']
    rw [this]
  -- Pull back `IntegrableOn G` along `x ↦ a / x` via `MeasureTheory.integral_comp_abs_deriv` (or `integral_image_eq_integral_abs_deriv_smul`)
  have hφ_inj : Set.InjOn (fun x : ℝ => (a : ℝ) / x) (Set.Icc θ' ((3 / 2 : ℝ) * θ')) := by
    intro x1 hx1 x2 hx2 heq
    have hx1' : x1 ≠ 0 := (lt_of_lt_of_le hθ' hx1.1).ne'
    have hx2' : x2 ≠ 0 := (lt_of_lt_of_le hθ' hx2.1).ne'
    have h1 := congrArg (fun z => (a : ℝ) / z) heq
    dsimp only at h1
    rw [div_div_cancel₀ ha0.ne', div_div_cancel₀ ha0.ne'] at h1
    exact h1
  have hφ_img : (fun x : ℝ => (a : ℝ) / x) '' Set.Icc θ' ((3 / 2 : ℝ) * θ') =
      Set.Icc Q ((3 / 2 : ℝ) * Q) := by
    apply Set.Subset.antisymm (hMap.image_subset)
    intro u hu
    refine ⟨(a : ℝ) / u, ?_, div_div_cancel₀ ha0.ne'⟩
    have hu0 : 0 < u := lt_of_lt_of_le hQpos hu.1
    unfold Q at hu
    constructor
    · rw [le_div_iff₀ hu0]
      have : u ≤ (a : ℝ) / θ' := by linarith [hu.2, show (3 / 2 : ℝ) * ((2 / 3 : ℝ) * (a : ℝ) / θ') = (a : ℝ) / θ' by ring]
      have := (le_div_iff₀ hθ').mp this; linarith
    · rw [div_le_iff₀ hu0]
      have := (div_le_iff₀ hθ').mp hu.1; linarith
  have hφ_deriv : ∀ x ∈ Set.Icc θ' ((3 / 2 : ℝ) * θ'),
      HasDerivWithinAt (fun t : ℝ => (a : ℝ) / t) (-(a : ℝ) / x ^ 2) (Set.Icc θ' ((3 / 2 : ℝ) * θ')) x := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hθ' hx.1).ne'
    have h := (hasDerivAt_inv hx0).const_mul (a : ℝ)
    have h' : HasDerivAt (fun t : ℝ => (a : ℝ) / t) (-(a : ℝ) / x ^ 2) x := by
      convert h using 1
      · ext t; simp [div_eq_mul_inv]
      · field_simp [hx0]
    exact h'.hasDerivWithinAt
  have hpull := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc
    hφ_deriv hφ_inj (g := G)
  rw [hφ_img] at hpull
  have hcomp_int : IntegrableOn (fun x : ℝ => ((a : ℝ) / x ^ 2) * G ((a : ℝ) / x))
      (Set.Icc θ' ((3 / 2 : ℝ) * θ')) := by
    have h1 := hpull.mp hG_int
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Icc
    have hx0 : 0 < x := lt_of_lt_of_le hθ' hx.1
    simp only [smul_eq_mul, neg_div, abs_neg, abs_of_pos (by positivity : 0 < (a : ℝ) / x ^ 2)]
  have hpull_eq : (∫ x in Set.Icc θ' ((3 / 2 : ℝ) * θ'), ((a : ℝ) / x ^ 2) * G ((a : ℝ) / x)) =
      ∫ u in Set.Icc Q ((3 / 2 : ℝ) * Q), G u := by
    have h1 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      hφ_deriv hφ_inj G
    rw [hφ_img] at h1
    rw [h1]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
    have hx0 : 0 < x := lt_of_lt_of_le hθ' hx.1
    simp only [smul_eq_mul, neg_div, abs_neg, abs_of_pos (by positivity : 0 < (a : ℝ) / x ^ 2)]
  let Mfac : ℝ := (9 / 4 : ℝ) ^ 3 * ((N : ℝ) ^ 2 * θ' ^ 6 / (a : ℝ) ^ 5)
  have hpt_dom : ∀ x ∈ Set.Icc θ' ((3 / 2 : ℝ) * θ'),
      ‖Ua x‖ ^ 2 ≤ Mfac * (((a : ℝ) / x ^ 2) * G ((a : ℝ) / x)) := by
    intro x hx
    rw [hUa_eq x hx]
    have hx0 : 0 < x := lt_of_lt_of_le hθ' hx.1
    have hx6 : x ^ 6 ≤ ((3 / 2 : ℝ) * θ') ^ 6 := pow_le_pow_left₀ hx0.le hx.2 6
    have hcoef : ((N : ℝ) * x ^ 2 / (a : ℝ) ^ 2) ^ 2 ≤ Mfac * ((a : ℝ) / x ^ 2) := by
      unfold Mfac
      rw [div_pow, mul_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h94 : ((3 / 2 : ℝ) * θ') ^ 6 = (9 / 4 : ℝ) ^ 3 * θ' ^ 6 := by ring
      rw [h94] at hx6
      have hL : (N : ℝ) ^ 2 * (x ^ 2) ^ 2 * x ^ 2 = (N : ℝ) ^ 2 * x ^ 6 := by ring
      have hR : (9 / 4 : ℝ) ^ 3 * ((N : ℝ) ^ 2 * θ' ^ 6 / (a : ℝ) ^ 5) * (a : ℝ) * ((a : ℝ) ^ 2) ^ 2 =
          (N : ℝ) ^ 2 * ((9 / 4 : ℝ) ^ 3 * θ' ^ 6) := by field_simp [ha0.ne']
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left hx6 (by positivity)
    have hGnn : 0 ≤ G ((a : ℝ) / x) := sq_nonneg _
    calc ((N : ℝ) * x ^ 2 / (a : ℝ) ^ 2) ^ 2 * G ((a : ℝ) / x)
        ≤ (Mfac * ((a : ℝ) / x ^ 2)) * G ((a : ℝ) / x) := mul_le_mul_of_nonneg_right hcoef hGnn
      _ = Mfac * (((a : ℝ) / x ^ 2) * G ((a : ℝ) / x)) := by ring
  have hUa_meas : AEStronglyMeasurable (fun x : ℝ => ‖Ua x‖ ^ 2)
      (volume.restrict (Set.Icc θ' ((3 / 2 : ℝ) * θ'))) := by
    have hfac_m : AEStronglyMeasurable (fun x : ℝ => ((N : ℝ) * x ^ 2 / (a : ℝ) ^ 2) ^ 2)
        (volume.restrict (Set.Icc θ' ((3 / 2 : ℝ) * θ'))) :=
      (by fun_prop : Continuous (fun x : ℝ => ((N : ℝ) * x ^ 2 / (a : ℝ) ^ 2) ^ 2)).aestronglyMeasurable
    have hGcomp_m : AEStronglyMeasurable (fun x : ℝ => G ((a : ℝ) / x))
        (volume.restrict (Set.Icc θ' ((3 / 2 : ℝ) * θ'))) := by
      have hdiv_m : AEStronglyMeasurable (fun x : ℝ => x ^ 2 / (a : ℝ))
          (volume.restrict (Set.Icc θ' ((3 / 2 : ℝ) * θ'))) :=
        (by fun_prop : Continuous (fun x : ℝ => x ^ 2 / (a : ℝ))).aestronglyMeasurable
      have hmul_m := hdiv_m.mul hcomp_int.aestronglyMeasurable
      refine hmul_m.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hx0 : x ≠ 0 := (lt_of_lt_of_le hθ' hx.1).ne'
      dsimp only [Pi.mul_apply]
      field_simp [ha0.ne', hx0]
    refine (hfac_m.mul hGcomp_m).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (hUa_eq x hx).symm
  have hUa_int : IntegrableOn (fun x => ‖Ua x‖ ^ 2) (Set.Icc θ' ((3 / 2 : ℝ) * θ')) := by
    refine (hcomp_int.const_mul Mfac).mono' hUa_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt_dom x hx
  refine ⟨hUa_int, ?_⟩
  have hint_le : (∫ x in Set.Icc θ' ((3 / 2 : ℝ) * θ'), ‖Ua x‖ ^ 2) ≤
      Mfac * (∫ u in Set.Icc Q ((3 / 2 : ℝ) * Q), G u) := by
    calc (∫ x in Set.Icc θ' ((3 / 2 : ℝ) * θ'), ‖Ua x‖ ^ 2)
        ≤ ∫ x in Set.Icc θ' ((3 / 2 : ℝ) * θ'), Mfac * (((a : ℝ) / x ^ 2) * G ((a : ℝ) / x)) :=
          MeasureTheory.setIntegral_mono_on hUa_int (hcomp_int.const_mul Mfac) measurableSet_Icc hpt_dom
      _ = Mfac * ∫ x in Set.Icc θ' ((3 / 2 : ℝ) * θ'), ((a : ℝ) / x ^ 2) * G ((a : ℝ) / x) :=
          integral_const_mul _ _
      _ = Mfac * ∫ u in Set.Icc Q ((3 / 2 : ℝ) * Q), G u := by rw [hpull_eq]
  -- Simplify algebra on the RHS
  have hPa2 : svP (1 / 4) a ^ 2 ≤ cP ^ 2 * (a : ℝ) ^ (δ / 4) := by
    have h1 := HP a ha
    have hsq : svP (1 / 4) a ^ 2 ≤ (cP * (a : ℝ) ^ (δ / 8)) ^ 2 :=
      pow_le_pow_left₀ (le_trans zero_le_one (svP_ge_one (by norm_num) a)) h1 2
    rw [mul_pow, ← Real.rpow_natCast ((a : ℝ) ^ (δ / 8)) 2, ← Real.rpow_mul ha0.le] at hsq
    rwa [show δ / 8 * ((2 : ℕ) : ℝ) = δ / 4 by push_cast; ring] at hsq
  have hMfac_Q : Mfac * Q = (2 / 3 : ℝ) * (9 / 4 : ℝ) ^ 3 * (θ' * ((N : ℝ) * θ' ^ 2) ^ 2 / (a : ℝ) ^ 4) := by
    unfold Mfac Q; field_simp [hθ'.ne', ha0.ne']
  have h1s : (1 / s₀) ^ ((1 / 2 : ℝ) + δ / 4) =
      (a : ℝ) ^ ((1 / 2 : ℝ) + δ / 4) * ((N : ℝ) * θ' ^ 2) ^ (-(1 / 2 : ℝ) - δ / 4) := by
    unfold s₀
    rw [one_div_div, Real.div_rpow ha0.le (by positivity : 0 ≤ (N : ℝ) * θ' ^ 2),
      div_eq_mul_inv, ← Real.rpow_neg (by positivity : 0 ≤ (N : ℝ) * θ' ^ 2)]
    congr 2; ring
  have hpow_Nθ : ((N : ℝ) * θ' ^ 2) ^ 2 * ((N : ℝ) * θ' ^ 2) ^ (-(1 / 2 : ℝ) - δ / 4) =
      ((N : ℝ) * θ' ^ 2) ^ ((3 / 2 : ℝ) - δ / 4) := by
    rw [← Real.rpow_natCast ((N : ℝ) * θ' ^ 2) 2, ← Real.rpow_add (by positivity : 0 < (N : ℝ) * θ' ^ 2)]
    congr 1; push_cast; ring
  have hpow_a : (a : ℝ) ^ (δ / 4) * (a : ℝ) ^ ((1 / 2 : ℝ) + δ / 4) / (a : ℝ) ^ 4 =
      (a : ℝ) ^ ((-7 / 2 : ℝ) + δ / 2) := by
    rw [← Real.rpow_add ha0, ← Real.rpow_natCast (a : ℝ) 4, ← Real.rpow_sub ha0]
    congr 1; push_cast; ring
  have hconst_le : (2 / 3 : ℝ) * (9 / 4 : ℝ) ^ 3 ≤ 100 := by norm_num
  calc (∫ x in Set.Icc θ' ((3 / 2 : ℝ) * θ'), ‖Ua x‖ ^ 2)
      ≤ Mfac * (5000000000 * Ck ^ 2 * K * svP (1 / 4) a ^ 2 * Q * (1 / s₀) ^ ((1 / 2 : ℝ) + δ / 4)) :=
        hint_le.trans (mul_le_mul_of_nonneg_left hG_bd (by unfold Mfac; positivity))
    _ ≤ Mfac * (5000000000 * Ck ^ 2 * K * (cP ^ 2 * (a : ℝ) ^ (δ / 4)) * Q * (1 / s₀) ^ ((1 / 2 : ℝ) + δ / 4)) := by
        gcongr
    _ = (5000000000 * Ck ^ 2 * K * cP ^ 2) * (Mfac * Q) * (a : ℝ) ^ (δ / 4) * (1 / s₀) ^ ((1 / 2 : ℝ) + δ / 4) := by ring
    _ = ((2 / 3 : ℝ) * (9 / 4 : ℝ) ^ 3) * (5000000000 * Ck ^ 2 * K * cP ^ 2) *
          θ' * (((N : ℝ) * θ' ^ 2) ^ 2 * ((N : ℝ) * θ' ^ 2) ^ (-(1 / 2 : ℝ) - δ / 4)) *
          ((a : ℝ) ^ (δ / 4) * (a : ℝ) ^ ((1 / 2 : ℝ) + δ / 4) / (a : ℝ) ^ 4) := by
        rw [hMfac_Q, h1s]; ring
    _ = ((2 / 3 : ℝ) * (9 / 4 : ℝ) ^ 3) * (5000000000 * Ck ^ 2 * K * cP ^ 2) *
          θ' * ((N : ℝ) * θ' ^ 2) ^ ((3 / 2 : ℝ) - δ / 4) * (a : ℝ) ^ ((-7 / 2 : ℝ) + δ / 2) := by
        rw [hpow_Nθ, hpow_a]
    _ ≤ 100 * (5000000000 * Ck ^ 2 * K * cP ^ 2) *
          θ' * ((N : ℝ) * θ' ^ 2) ^ ((3 / 2 : ℝ) - δ / 4) * (a : ℝ) ^ ((-7 / 2 : ℝ) + δ / 2) := by
        gcongr

/-- Auxiliary sum bound: `∑ k ∈ range M, 1 / (1 + k)^2 ≤ 2`. -/
lemma sum_inv_succ_sq_le_two (M : ℕ) :
    (∑ k ∈ Finset.range M, (1 : ℝ) / (1 + (k : ℝ)) ^ 2) ≤ 2 := by
  have htele : ∀ m : ℕ, 1 ≤ m → (∑ k ∈ Finset.range m, (1 : ℝ) / (1 + (k : ℝ)) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases h0 : r = 0
      · subst h0; simp; norm_num
      · have hr1 : 1 ≤ r := by omega
        have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        have hr1' : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        rw [Finset.sum_range_succ]
        have hstep : (1 : ℝ) / (1 + (r : ℝ)) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r : ℝ) + 1) := by
          rw [div_sub_div _ _ hr0.ne' hr1'.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have ih' := ih hr1
        push_cast
        linarith
  by_cases hM : M = 0
  · subst hM; simp
  · have h1 := htele M (by omega)
    have hpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

/-- Sum of `1 / (1 + |q - y|)^2` over any `S : Finset ℕ` is at most `4` for `0 ≤ y`. -/
lemma sum_inv_dist_sq_le_four (S : Finset ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (∑ q ∈ S, (1 : ℝ) / (1 + |(q : ℝ) - y|) ^ 2) ≤ 4 := by
  classical
  let m : ℕ := ⌊y⌋₊
  have hm1 : (m : ℝ) ≤ y := Nat.floor_le hy
  have hm2 : y < (m : ℝ) + 1 := Nat.lt_floor_add_one y
  let S1 := S.filter (fun q => q ≤ m)
  let S2 := S.filter (fun q => m < q)
  have hsplit : (∑ q ∈ S, (1 : ℝ) / (1 + |(q : ℝ) - y|) ^ 2) =
      (∑ q ∈ S1, (1 : ℝ) / (1 + |(q : ℝ) - y|) ^ 2) +
      (∑ q ∈ S2, (1 : ℝ) / (1 + |(q : ℝ) - y|) ^ 2) := by
    have := (Finset.sum_filter_add_sum_filter_not S (fun q => q ≤ m)
      (fun q => (1 : ℝ) / (1 + |(q : ℝ) - y|) ^ 2)).symm
    rw [this]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q; simp only [S2, Finset.mem_filter, not_le]
  rw [hsplit]
  have hS1 : (∑ q ∈ S1, (1 : ℝ) / (1 + |(q : ℝ) - y|) ^ 2) ≤ 2 := by
    have hle : (∑ q ∈ S1, (1 : ℝ) / (1 + |(q : ℝ) - y|) ^ 2) ≤
        ∑ q ∈ S1, (1 : ℝ) / (1 + ((m - q : ℕ) : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      have hqm : q ≤ m := (Finset.mem_filter.mp hq).2
      have hqmR : ((m - q : ℕ) : ℝ) = (m : ℝ) - (q : ℝ) := by
        have : m - q + q = m := Nat.sub_add_cancel hqm
        have hR : ((m - q : ℕ) : ℝ) + (q : ℝ) = (m : ℝ) := by exact_mod_cast this
        linarith
      have hdist : ((m - q : ℕ) : ℝ) ≤ |(q : ℝ) - y| := by
        rw [hqmR]
        have : y - (q : ℝ) ≤ |(q : ℝ) - y| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have hinj : (∑ q ∈ S1, (1 : ℝ) / (1 + ((m - q : ℕ) : ℝ)) ^ 2) ≤
        ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / (1 + (k : ℝ)) ^ 2 := by
      rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (1 + (k : ℝ)) ^ 2) (g := fun q => m - q)]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro k hk
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
        have hqm : q ≤ m := (Finset.mem_filter.mp hq).2
        exact Finset.mem_range.mpr (by omega)
      · intro q1 hq1 q2 hq2 heq
        have h1 : q1 ≤ m := (Finset.mem_filter.mp (Finset.mem_coe.mp hq1)).2
        have h2 : q2 ≤ m := (Finset.mem_filter.mp (Finset.mem_coe.mp hq2)).2
        dsimp only at heq
        omega
    exact hle.trans (hinj.trans (sum_inv_succ_sq_le_two (m + 1)))
  have hS2 : (∑ q ∈ S2, (1 : ℝ) / (1 + |(q : ℝ) - y|) ^ 2) ≤ 2 := by
    let B : ℕ := S2.sup id + 1
    have hle : (∑ q ∈ S2, (1 : ℝ) / (1 + |(q : ℝ) - y|) ^ 2) ≤
        ∑ q ∈ S2, (1 : ℝ) / (1 + ((q - (m + 1) : ℕ) : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      have hqm : m + 1 ≤ q := (Finset.mem_filter.mp hq).2
      have hqmR : ((q - (m + 1) : ℕ) : ℝ) = (q : ℝ) - ((m : ℝ) + 1) := by
        have : q - (m + 1) + (m + 1) = q := Nat.sub_add_cancel hqm
        have hR : ((q - (m + 1) : ℕ) : ℝ) + ((m : ℝ) + 1) = (q : ℝ) := by exact_mod_cast this
        linarith
      have hdist : ((q - (m + 1) : ℕ) : ℝ) ≤ |(q : ℝ) - y| := by
        rw [hqmR]
        exact (by linarith : (q : ℝ) - ((m : ℝ) + 1) ≤ (q : ℝ) - y).trans (le_abs_self _)
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have hinj : (∑ q ∈ S2, (1 : ℝ) / (1 + ((q - (m + 1) : ℕ) : ℝ)) ^ 2) ≤
        ∑ k ∈ Finset.range B, (1 : ℝ) / (1 + (k : ℝ)) ^ 2 := by
      rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (1 + (k : ℝ)) ^ 2) (g := fun q => q - (m + 1))]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro k hk
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
        have hqb : q ≤ S2.sup id := Finset.le_sup (f := id) hq
        exact Finset.mem_range.mpr (by unfold B; omega)
      · intro q1 hq1 q2 hq2 heq
        have h1 : m < q1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq1)).2
        have h2 : m < q2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq2)).2
        dsimp only at heq
        omega
    exact hle.trans (hinj.trans (sum_inv_succ_sq_le_two B))
  linarith

/-- Weighted Cauchy-Schwarz for finite sums of real nonnegative weights `w` and values `v`. -/
lemma weighted_sq_sum_le {ι : Type*} (s : Finset ι) (w v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * v i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * v i ^ 2) := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (v i - v j) ^ 2 :=
    Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)))
  have hexp : (∑ i ∈ s, ∑ j ∈ s, w i * w j * (v i - v j) ^ 2) =
      2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * v i ^ 2) - (∑ i ∈ s, w i * v i) ^ 2) := by
    have hterm : ∀ i j, w i * w j * (v i - v j) ^ 2 =
        (w i * v i ^ 2) * w j + w i * (w j * v j ^ 2) - 2 * ((w i * v i) * (w j * v j)) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Elementary L² bound for the single `a = 1` term when `9/16 ≤ N * θ^2 ≤ 1`. -/
lemma small_a1_high_z_bound {Φ W : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hΦsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hWc : Continuous W) (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Q₀ : ℕ) (θ : ℝ),
      1 ≤ N → 2 ≤ Q₀ → 0 < θ → θ ≤ 1 / 8 → (9 / 16 : ℝ) ≤ (N : ℝ) * θ ^ 2 → (N : ℝ) * θ ^ 2 ≤ 1 →
      let T1 : ℝ → ℂ := fun x =>
        ∑ q ∈ (Finset.Icc 1 (2 * Q₀)).filter (fun q : ℕ => (1 / 4 : ℝ) / θ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 / θ),
          (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
            phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))
      (∫ x in Set.Icc θ (2 * θ), ‖T1 x‖ ^ 2) ≤ C * (N : ℝ) * θ ^ 3 := by
  obtain ⟨C0, hC0, hb0⟩ := phiHat_decay hΦ hΦsupp 2
  refine ⟨20000000 * Real.pi * C0 ^ 2 * Real.exp 15, by positivity, ?_⟩
  intro N Q₀ θ hN hQ₀ hθ hθ8 hzlo hzhi T1
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let S := (Finset.Icc 1 (2 * Q₀)).filter (fun q : ℕ => (1 / 4 : ℝ) / θ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 / θ)
  have hwt_sum : ∀ x ∈ Set.Icc θ (2 * θ),
      (∑ q ∈ S, ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖) ≤ 16384 * C0 := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hθ hx.1
    have hstep : ∀ q ∈ S, |(q : ℝ) - 1 / x| / 64 ≤ |(N : ℝ) * (1 / (q : ℝ) - x)| := by
      intro q hq
      have hqb := (Finset.mem_filter.mp hq).2
      have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) hqb.1
      have heq : (N : ℝ) * (1 / (q : ℝ) - x) = -((N : ℝ) * x / (q : ℝ)) * ((q : ℝ) - 1 / x) := by
        field_simp [hq0.ne', hx0.ne']; ring
      rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (N : ℝ) * x / (q : ℝ))]
      have hNxq : (1 / 64 : ℝ) ≤ (N : ℝ) * x / (q : ℝ) := by
        rw [le_div_iff₀ hq0]
        have h1 : (q : ℝ) / 64 ≤ (4 / θ) / 64 := div_le_div_of_nonneg_right hqb.2 (by norm_num)
        have h2 : (4 / θ) / 64 = 1 / (16 * θ) := by ring
        have h3 : 1 / (16 * θ) ≤ (N : ℝ) * θ := by rw [div_le_iff₀ (by positivity)]; nlinarith
        nlinarith [hx.1]
      nlinarith [abs_nonneg ((q : ℝ) - 1 / x)]
    have hle1 : (∑ q ∈ S, ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖) ≤
        ∑ q ∈ S, 4096 * C0 * ((1 : ℝ) / (1 + |(q : ℝ) - 1 / x|) ^ 2) := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      have h164 : 1 + |(q : ℝ) - 1 / x| ≤ 64 * (1 + |(N : ℝ) * (1 / (q : ℝ) - x)|) := by
        linarith [hstep q hq]
      have hp2 : (1 + |(q : ℝ) - 1 / x|) ^ 2 ≤ 4096 * (1 + |(N : ℝ) * (1 / (q : ℝ) - x)|) ^ 2 := by
        calc (1 + |(q : ℝ) - 1 / x|) ^ 2 ≤ (64 * (1 + |(N : ℝ) * (1 / (q : ℝ) - x)|)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h164 2
          _ = 4096 * (1 + |(N : ℝ) * (1 / (q : ℝ) - x)|) ^ 2 := by rw [mul_pow]; norm_num
      calc ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖
          ≤ C0 / (1 + |(N : ℝ) * (1 / (q : ℝ) - x)|) ^ 2 := hb0 _
        _ ≤ 4096 * C0 / (1 + |(q : ℝ) - 1 / x|) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hp2]
        _ = 4096 * C0 * ((1 : ℝ) / (1 + |(q : ℝ) - 1 / x|) ^ 2) := by ring
    calc (∑ q ∈ S, ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖)
        ≤ 4096 * C0 * ∑ q ∈ S, (1 : ℝ) / (1 + |(q : ℝ) - 1 / x|) ^ 2 := by
          rw [Finset.mul_sum]; exact hle1
      _ ≤ 4096 * C0 * 4 := mul_le_mul_of_nonneg_left (sum_inv_dist_sq_le_four S (by positivity)) (by positivity)
      _ = 16384 * C0 := by ring
  -- Pointwise Cauchy-Schwarz bound on `‖T1 x‖^2`
  have hpt : ∀ x ∈ Set.Icc θ (2 * θ),
      ‖T1 x‖ ^ 2 ≤ (16384 * C0) *
        ∑ q ∈ S, (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2 * ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖ := by
    intro x hx
    have hnorm : ‖T1 x‖ ≤ ∑ q ∈ S, ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖ *
        (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) := by
      unfold T1
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun q _ => ?_))
      have hwb := wCut_bounds hWc hWsupp hW0 hWpos (Q₀ : ℝ) (q : ℝ)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwb.1,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
          have := svV_nonneg 1 q; positivity)]
      calc wCut W (Q₀ : ℝ) (q : ℝ) * (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) *
            ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖
          ≤ 1 * (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) *
            ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hwb.2
                  (div_nonneg (mul_nonneg (svV_nonneg 1 q) hN0.le) (sq_nonneg _)))
                (norm_nonneg _)
        _ = ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖ * (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) := by ring
    have hcs := weighted_sq_sum_le S (fun q => ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖)
      (fun q => svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) (fun _ _ => norm_nonneg _)
    calc ‖T1 x‖ ^ 2
        ≤ (∑ q ∈ S, ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖ *
            (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (∑ q ∈ S, ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖) *
            (∑ q ∈ S, ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖ *
              (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2) := hcs
      _ ≤ (16384 * C0) * ∑ q ∈ S, (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2 *
            ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖ := by
          have hcomm : (∑ q ∈ S, ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖ *
              (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2) =
              ∑ q ∈ S, (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2 *
                ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖ :=
            Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
          rw [hcomm]
          exact mul_le_mul_of_nonneg_right (hwt_sum x hx)
            (Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)))
  -- Bound each `x`-integral of `‖phiHat(N*(1/q - x))‖` by `C0 * π / N`
  have hq_int : ∀ q : ℕ,
      (∫ x in Set.Icc θ (2 * θ), ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖) ≤ C0 * Real.pi / (N : ℝ) := by
    intro q
    have hcont : Continuous (fun x : ℝ => ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖) :=
      ((phiHat_continuous hΦ hΦsupp).comp (by fun_prop)).norm
    have hdom_cont : Continuous (fun x : ℝ => C0 / (1 + |(N : ℝ) * (1 / (q : ℝ) - x)|) ^ 2) :=
      continuous_const.div ((continuous_const.add ((by fun_prop : Continuous (fun x : ℝ => (N : ℝ) * (1 / (q : ℝ) - x))).abs)).pow 2)
        (fun x => pow_ne_zero 2 (show 1 + |(N : ℝ) * (1 / (q : ℝ) - x)| ≠ 0 by positivity))
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := θ) (b := 2 * θ)
      (f := fun x : ℝ => (N : ℝ) * (1 / (q : ℝ) - x))
      (f' := fun _ => -(N : ℝ))
      (g := fun u : ℝ => C0 / (1 + |u|) ^ 2)
      (fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => 1 / (q : ℝ) - t) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (1 / (q : ℝ))
        have h2 := h1.const_mul (N : ℝ)
        simpa using h2)
      continuousOn_const
      (continuous_const.div ((continuous_const.add continuous_abs).pow 2)
        (fun u => pow_ne_zero 2 (show 1 + |u| ≠ 0 by positivity)))
    have hle_u : (N : ℝ) * (1 / (q : ℝ) - 2 * θ) ≤ (N : ℝ) * (1 / (q : ℝ) - θ) := by nlinarith
    have hint_eq : (∫ x in θ..(2 * θ), C0 / (1 + |(N : ℝ) * (1 / (q : ℝ) - x)|) ^ 2) =
        (1 / (N : ℝ)) * ∫ u in ((N : ℝ) * (1 / (q : ℝ) - 2 * θ))..((N : ℝ) * (1 / (q : ℝ) - θ)),
          C0 / (1 + |u|) ^ 2 := by
      simp only [Function.comp_def] at hsub
      have hneg : (∫ x in θ..(2 * θ), (C0 / (1 + |(N : ℝ) * (1 / (q : ℝ) - x)|) ^ 2) * (-(N : ℝ))) =
          -(N : ℝ) * ∫ x in θ..(2 * θ), C0 / (1 + |(N : ℝ) * (1 / (q : ℝ) - x)|) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
      rw [hneg] at hsub
      rw [intervalIntegral.integral_symm ((N : ℝ) * (1 / (q : ℝ) - θ)) ((N : ℝ) * (1 / (q : ℝ) - 2 * θ))]
      field_simp [hN0.ne']
      linarith
    have hdom_int : Integrable (fun u : ℝ => C0 / (1 + |u|) ^ 2) := by
      simpa [div_eq_mul_inv] using integral_inv_one_add_abs_sq_le.1.const_mul C0
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    calc (∫ x in θ..(2 * θ), ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖)
        ≤ ∫ x in θ..(2 * θ), C0 / (1 + |(N : ℝ) * (1 / (q : ℝ) - x)|) ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
            (hdom_cont.intervalIntegrable _ _) (fun x _ => hb0 _)
      _ = (1 / (N : ℝ)) * ∫ u in Set.Ioc ((N : ℝ) * (1 / (q : ℝ) - 2 * θ)) ((N : ℝ) * (1 / (q : ℝ) - θ)),
            C0 / (1 + |u|) ^ 2 := by rw [hint_eq, intervalIntegral.integral_of_le hle_u]
      _ ≤ (1 / (N : ℝ)) * ∫ u : ℝ, C0 / (1 + |u|) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (MeasureTheory.setIntegral_le_integral hdom_int (Filter.Eventually.of_forall (fun _ => by positivity)))
            (by positivity)
      _ = (C0 / (N : ℝ)) * ∫ u : ℝ, (1 : ℝ) / (1 + |u|) ^ 2 := by
          have : (fun u : ℝ => C0 / (1 + |u|) ^ 2) = fun u => C0 * ((1 : ℝ) / (1 + |u|) ^ 2) := by
            ext u; ring
          rw [this, integral_const_mul]; ring
      _ ≤ (C0 / (N : ℝ)) * Real.pi := mul_le_mul_of_nonneg_left integral_inv_one_add_abs_sq_le.2 (by positivity)
      _ = C0 * Real.pi / (N : ℝ) := by ring
  -- Integrate hpt over `Set.Icc θ (2 * θ)`
  have hT1c : Continuous T1 := by
    unfold T1
    exact continuous_finsetSum _ (fun q _ => continuous_const.mul ((phiHat_continuous hΦ hΦsupp).comp (by fun_prop)))
  have hterm_c : ∀ q : ℕ, Continuous (fun x : ℝ =>
      (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2 * ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖) :=
    fun q => continuous_const.mul (((phiHat_continuous hΦ hΦsupp).comp (by fun_prop)).norm)
  have hRHS_int : IntegrableOn (fun x => (16384 * C0) *
      ∑ q ∈ S, (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2 * ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖)
      (Set.Icc θ (2 * θ)) := by
    have hc : Continuous (fun x => (16384 * C0) *
        ∑ q ∈ S, (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2 * ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖) :=
      continuous_const.mul (continuous_finsetSum S (fun q _ => hterm_c q))
    exact hc.continuousOn.integrableOn_Icc
  have hsum_int : (∫ x in Set.Icc θ (2 * θ),
      ∑ q ∈ S, (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2 * ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖) =
      ∑ q ∈ S, (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2 *
        ∫ x in Set.Icc θ (2 * θ), ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖ := by
    rw [MeasureTheory.integral_finsetSum S (fun q _ => (hterm_c q).continuousOn.integrableOn_Icc)]
    refine Finset.sum_congr rfl (fun q _ => integral_const_mul _ _)
  -- Bound `∑ q ∈ S, (svV 1 q * N / q^2)^2 ≤ 1024 * exp 15 * N^2 * θ^3`
  have hS_pow4 : (∑ q ∈ S, (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2) ≤
      1024 * Real.exp 15 * (N : ℝ) ^ 2 * θ ^ 3 := by
    let X : ℕ := ⌊4 / θ⌋₊
    have hSsub : S ⊆ Finset.Icc 1 X := by
      intro q hq
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have h2 := (Finset.mem_filter.mp hq).2.2
      exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩
    have hq_term : ∀ q ∈ S, (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2 ≤
        (256 * (N : ℝ) ^ 2 * θ ^ 4) * ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 := by
      intro q hq
      have hqb := (Finset.mem_filter.mp hq).2
      have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) hqb.1
      have hq4 : (1 / (256 * θ ^ 4) : ℝ) ≤ (q : ℝ) ^ 4 := by
        have h1 : (1 / (4 * θ) : ℝ) ≤ (q : ℝ) := by
          have : (1 / 4 : ℝ) / θ = 1 / (4 * θ) := by ring
          linarith [hqb.1]
        have hp := pow_le_pow_left₀ (by positivity) h1 4
        have : (1 / (4 * θ) : ℝ) ^ 4 = 1 / (256 * θ ^ 4) := by ring
        linarith
      have hinv4 : 1 / (q : ℝ) ^ 4 ≤ 256 * θ ^ 4 := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ (show 0 < 256 * θ ^ 4 by positivity)).mp hq4
        linarith
      have hsv : svV 1 q ^ 2 ≤ ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 := by
        unfold svV
        split_ifs
        · ring_nf; exact le_rfl
        · rw [zero_pow (by norm_num)]; positivity
      calc (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2
          = (N : ℝ) ^ 2 * (1 / (q : ℝ) ^ 4) * svV 1 q ^ 2 := by ring
        _ ≤ (N : ℝ) ^ 2 * (256 * θ ^ 4) * ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hinv4 (by positivity)) hsv (sq_nonneg _) (by positivity)
        _ = (256 * (N : ℝ) ^ 2 * θ ^ 4) * ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 := by ring
    have hXle : (X : ℝ) ≤ 4 / θ := Nat.floor_le (by positivity)
    calc (∑ q ∈ S, (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2)
        ≤ ∑ q ∈ S, (256 * (N : ℝ) ^ 2 * θ ^ 4) * ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 :=
          Finset.sum_le_sum hq_term
      _ = (256 * (N : ℝ) ^ 2 * θ ^ 4) * ∑ q ∈ S, ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (256 * (N : ℝ) ^ 2 * θ ^ 4) * ∑ q ∈ Finset.Icc 1 X, ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => by positivity)) (by positivity)
      _ ≤ (256 * (N : ℝ) ^ 2 * θ ^ 4) * (Real.exp 15 * (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_pow4_ratio_le X) (by positivity)
      _ ≤ (256 * (N : ℝ) ^ 2 * θ ^ 4) * (Real.exp 15 * (4 / θ)) := by gcongr
      _ = 1024 * Real.exp 15 * (N : ℝ) ^ 2 * θ ^ 3 := by field_simp [hθ.ne']; ring
  calc (∫ x in Set.Icc θ (2 * θ), ‖T1 x‖ ^ 2)
      ≤ ∫ x in Set.Icc θ (2 * θ), (16384 * C0) *
          ∑ q ∈ S, (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2 * ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖ :=
        MeasureTheory.setIntegral_mono_on (hT1c.norm.pow 2).continuousOn.integrableOn_Icc hRHS_int
          measurableSet_Icc hpt
    _ = (16384 * C0) * ∑ q ∈ S, (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2 *
          ∫ x in Set.Icc θ (2 * θ), ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖ := by
        rw [integral_const_mul, hsum_int]
    _ ≤ (16384 * C0) * ∑ q ∈ S, (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2 * (C0 * Real.pi / (N : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun q _ =>
          mul_le_mul_of_nonneg_left (hq_int q) (sq_nonneg _))) (by positivity)
    _ = (16384 * C0) * (C0 * Real.pi / (N : ℝ)) * ∑ q ∈ S, (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) ^ 2 := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (16384 * C0) * (C0 * Real.pi / (N : ℝ)) * (1024 * Real.exp 15 * (N : ℝ) ^ 2 * θ ^ 3) :=
        mul_le_mul_of_nonneg_left hS_pow4 (by positivity)
    _ ≤ 20000000 * Real.pi * C0 ^ 2 * Real.exp 15 * (N : ℝ) * θ ^ 3 := by
        have heq : (16384 * C0) * (C0 * Real.pi / (N : ℝ)) * (1024 * Real.exp 15 * (N : ℝ) ^ 2 * θ ^ 3) =
            16777216 * (Real.pi * C0 ^ 2 * Real.exp 15 * (N : ℝ) * θ ^ 3) := by
          field_simp [hN0.ne']; ring
        rw [heq]
        have hnn : 0 ≤ Real.pi * C0 ^ 2 * Real.exp 15 * (N : ℝ) * θ ^ 3 := by positivity
        linarith

end
end Conjectures.TriangleLogSaving.F05cV2
