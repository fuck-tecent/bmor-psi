import Conjectures.BrownianBuriedPoints.Excursions.GridLoop
import Conjectures.BrownianBuriedPoints.Excursions.BrownianBase

namespace Conjectures.BrownianBuriedPoints.ExcursionsPosLoop

open MeasureTheory ProbabilityTheory Set Topology
open Conjectures.BrownianBuriedPoints.ExcursionsGridLoop
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open scoped ENNReal NNReal

noncomputable section

/-! ### Piecewise-linear target corridor loop on `[0, 1]` -/

def ramp (a b u : ℝ) : ℝ :=
  min 1 (max 0 ((u - a) / (b - a)))

lemma continuous_ramp (a b : ℝ) : Continuous (ramp a b) := by
  unfold ramp
  fun_prop

lemma ramp_of_le {a b u : ℝ} (hab : a < b) (hu : u ≤ a) : ramp a b u = 0 := by
  unfold ramp
  have h1 : (u - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [max_eq_left h1, min_eq_right (by norm_num)]

lemma ramp_of_ge {a b u : ℝ} (hab : a < b) (hu : b ≤ u) : ramp a b u = 1 := by
  unfold ramp
  have h1 : 1 ≤ (u - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
  rw [max_eq_right (by linarith), min_eq_left h1]

lemma ramp_of_mem {a b u : ℝ} (hab : a < b) (hu1 : a ≤ u) (hu2 : u ≤ b) :
    ramp a b u = (u - a) / (b - a) := by
  unfold ramp
  have h0 : 0 ≤ (u - a) / (b - a) := div_nonneg (by linarith) (by linarith)
  have h1 : (u - a) / (b - a) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  rw [max_eq_right h0, min_eq_right h1]

private lemma abs_min_sub_min_le (c x y : ℝ) : |min c x - min c y| ≤ |x - y| := by
  rw [abs_le]
  rcases le_total c x with hcx | hxc <;> rcases le_total c y with hcy | hyc
  · rw [min_eq_left hcx, min_eq_left hcy, sub_self]
    exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  · rw [min_eq_left hcx, min_eq_right hyc]
    have h := le_abs_self (x - y)
    have h' := neg_le_abs (x - y)
    constructor <;> linarith
  · rw [min_eq_right hxc, min_eq_left hcy]
    have h := le_abs_self (x - y)
    have h' := neg_le_abs (x - y)
    constructor <;> linarith
  · rw [min_eq_right hxc, min_eq_right hyc]
    exact abs_le.mp le_rfl

private lemma abs_max_sub_max_le (c x y : ℝ) : |max c x - max c y| ≤ |x - y| := by
  rw [abs_le]
  rcases le_total c x with hcx | hxc <;> rcases le_total c y with hcy | hyc
  · rw [max_eq_right hcx, max_eq_right hcy]
    exact abs_le.mp le_rfl
  · rw [max_eq_right hcx, max_eq_left hyc]
    have h := le_abs_self (x - y)
    have h' := neg_le_abs (x - y)
    constructor <;> linarith
  · rw [max_eq_left hxc, max_eq_right hcy]
    have h := le_abs_self (x - y)
    have h' := neg_le_abs (x - y)
    constructor <;> linarith
  · rw [max_eq_left hxc, max_eq_left hyc, sub_self]
    exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩

lemma ramp_lipschitz {a b : ℝ} (hab : a < b) (u v : ℝ) :
    |ramp a b u - ramp a b v| ≤ |u - v| / (b - a) := by
  unfold ramp
  calc |min 1 (max 0 ((u - a) / (b - a))) - min 1 (max 0 ((v - a) / (b - a)))|
      ≤ |max 0 ((u - a) / (b - a)) - max 0 ((v - a) / (b - a))| := abs_min_sub_min_le 1 _ _
    _ ≤ |(u - a) / (b - a) - (v - a) / (b - a)| := abs_max_sub_max_le 0 _ _
    _ = |u - v| / (b - a) := by
        rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (sub_pos.mpr hab)]

def targetLoop (u : ℝ) : ℂ :=
  (-8 : ℂ) * (ramp 0 (1 / 6) u : ℂ) +
  ((-8 : ℂ) * Complex.I) * (ramp (1 / 6) (2 / 6) u : ℂ) +
  (16 : ℂ) * (ramp (2 / 6) (3 / 6) u : ℂ) +
  ((16 : ℂ) * Complex.I) * (ramp (3 / 6) (4 / 6) u : ℂ) +
  (-13 : ℂ) * (ramp (4 / 6) (5 / 6) u : ℂ) +
  ((-11 : ℂ) * Complex.I) * (ramp (5 / 6) 1 u : ℂ)

lemma continuous_targetLoop : Continuous targetLoop := by
  unfold targetLoop ramp
  fun_prop

lemma targetLoop_re (u : ℝ) :
    (targetLoop u).re =
      -8 * ramp 0 (1 / 6) u + 16 * ramp (2 / 6) (3 / 6) u - 13 * ramp (4 / 6) (5 / 6) u := by
  simp [targetLoop]
  ring

lemma targetLoop_im (u : ℝ) :
    (targetLoop u).im =
      -8 * ramp (1 / 6) (2 / 6) u + 16 * ramp (3 / 6) (4 / 6) u - 11 * ramp (5 / 6) 1 u := by
  simp [targetLoop]
  ring

lemma targetLoop_zero : targetLoop 0 = 0 := by
  apply Complex.ext
  · rw [targetLoop_re, ramp_of_le (by norm_num) le_rfl, ramp_of_le (by norm_num) (by norm_num),
      ramp_of_le (by norm_num) (by norm_num)]
    simp
  · rw [targetLoop_im, ramp_of_le (by norm_num) (by norm_num),
      ramp_of_le (by norm_num) (by norm_num), ramp_of_le (by norm_num) (by norm_num)]
    simp

lemma complex_norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]
  nlinarith only [hsq, norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]

lemma targetLoop_re_lipschitz (u v : ℝ) :
    |(targetLoop u - targetLoop v).re| ≤ 222 * |u - v| := by
  rw [Complex.sub_re, targetLoop_re, targetLoop_re]
  have h1 := ramp_lipschitz (a := 0) (b := 1 / 6) (by norm_num) u v
  have h2 := ramp_lipschitz (a := 2 / 6) (b := 3 / 6) (by norm_num) u v
  have h3 := ramp_lipschitz (a := 4 / 6) (b := 5 / 6) (by norm_num) u v
  have hsplit : (-8 * ramp 0 (1 / 6) u + 16 * ramp (2 / 6) (3 / 6) u - 13 * ramp (4 / 6) (5 / 6) u) -
      (-8 * ramp 0 (1 / 6) v + 16 * ramp (2 / 6) (3 / 6) v - 13 * ramp (4 / 6) (5 / 6) v) =
      (-8 * (ramp 0 (1 / 6) u - ramp 0 (1 / 6) v) +
        16 * (ramp (2 / 6) (3 / 6) u - ramp (2 / 6) (3 / 6) v)) +
        (-13 * (ramp (4 / 6) (5 / 6) u - ramp (4 / 6) (5 / 6) v)) := by ring
  rw [hsplit]
  calc |(-8 * (ramp 0 (1 / 6) u - ramp 0 (1 / 6) v) +
          16 * (ramp (2 / 6) (3 / 6) u - ramp (2 / 6) (3 / 6) v)) +
          (-13 * (ramp (4 / 6) (5 / 6) u - ramp (4 / 6) (5 / 6) v))|
      ≤ |(-8 * (ramp 0 (1 / 6) u - ramp 0 (1 / 6) v) +
          16 * (ramp (2 / 6) (3 / 6) u - ramp (2 / 6) (3 / 6) v))| +
          |-13 * (ramp (4 / 6) (5 / 6) u - ramp (4 / 6) (5 / 6) v)| := abs_add_le _ _
    _ ≤ (|-8 * (ramp 0 (1 / 6) u - ramp 0 (1 / 6) v)| +
          |16 * (ramp (2 / 6) (3 / 6) u - ramp (2 / 6) (3 / 6) v)|) +
          |-13 * (ramp (4 / 6) (5 / 6) u - ramp (4 / 6) (5 / 6) v)| := by
        exact add_le_add_left (abs_add_le _ _) _
    _ = 8 * |ramp 0 (1 / 6) u - ramp 0 (1 / 6) v| +
          16 * |ramp (2 / 6) (3 / 6) u - ramp (2 / 6) (3 / 6) v| +
          13 * |ramp (4 / 6) (5 / 6) u - ramp (4 / 6) (5 / 6) v| := by
        simp only [abs_mul, abs_neg]; norm_num
    _ ≤ 8 * (|u - v| / (1 / 6 - 0)) + 16 * (|u - v| / (3 / 6 - 2 / 6)) +
          13 * (|u - v| / (5 / 6 - 4 / 6)) := by linarith
    _ = 222 * |u - v| := by ring

lemma targetLoop_im_lipschitz (u v : ℝ) :
    |(targetLoop u - targetLoop v).im| ≤ 210 * |u - v| := by
  rw [Complex.sub_im, targetLoop_im, targetLoop_im]
  have h1 := ramp_lipschitz (a := 1 / 6) (b := 2 / 6) (by norm_num) u v
  have h2 := ramp_lipschitz (a := 3 / 6) (b := 4 / 6) (by norm_num) u v
  have h3 := ramp_lipschitz (a := 5 / 6) (b := 1) (by norm_num) u v
  have hsplit : (-8 * ramp (1 / 6) (2 / 6) u + 16 * ramp (3 / 6) (4 / 6) u - 11 * ramp (5 / 6) 1 u) -
      (-8 * ramp (1 / 6) (2 / 6) v + 16 * ramp (3 / 6) (4 / 6) v - 11 * ramp (5 / 6) 1 v) =
      (-8 * (ramp (1 / 6) (2 / 6) u - ramp (1 / 6) (2 / 6) v) +
        16 * (ramp (3 / 6) (4 / 6) u - ramp (3 / 6) (4 / 6) v)) +
        (-11 * (ramp (5 / 6) 1 u - ramp (5 / 6) 1 v)) := by ring
  rw [hsplit]
  calc |(-8 * (ramp (1 / 6) (2 / 6) u - ramp (1 / 6) (2 / 6) v) +
          16 * (ramp (3 / 6) (4 / 6) u - ramp (3 / 6) (4 / 6) v)) +
          (-11 * (ramp (5 / 6) 1 u - ramp (5 / 6) 1 v))|
      ≤ |(-8 * (ramp (1 / 6) (2 / 6) u - ramp (1 / 6) (2 / 6) v) +
          16 * (ramp (3 / 6) (4 / 6) u - ramp (3 / 6) (4 / 6) v))| +
          |-11 * (ramp (5 / 6) 1 u - ramp (5 / 6) 1 v)| := abs_add_le _ _
    _ ≤ (|-8 * (ramp (1 / 6) (2 / 6) u - ramp (1 / 6) (2 / 6) v)| +
          |16 * (ramp (3 / 6) (4 / 6) u - ramp (3 / 6) (4 / 6) v)|) +
          |-11 * (ramp (5 / 6) 1 u - ramp (5 / 6) 1 v)| := by
        exact add_le_add_left (abs_add_le _ _) _
    _ = 8 * |ramp (1 / 6) (2 / 6) u - ramp (1 / 6) (2 / 6) v| +
          16 * |ramp (3 / 6) (4 / 6) u - ramp (3 / 6) (4 / 6) v| +
          11 * |ramp (5 / 6) 1 u - ramp (5 / 6) 1 v| := by
        simp only [abs_mul, abs_neg]; norm_num
    _ ≤ 8 * (|u - v| / (2 / 6 - 1 / 6)) + 16 * (|u - v| / (4 / 6 - 3 / 6)) +
          11 * (|u - v| / (1 - 5 / 6)) := by linarith
    _ = 210 * |u - v| := by ring

lemma targetLoop_lipschitz (u v : ℝ) :
    ‖targetLoop u - targetLoop v‖ ≤ 432 * |u - v| := by
  calc ‖targetLoop u - targetLoop v‖
      ≤ |(targetLoop u - targetLoop v).re| + |(targetLoop u - targetLoop v).im| :=
        complex_norm_le_abs_re_add_abs_im _
    _ ≤ 222 * |u - v| + 210 * |u - v| := by
        exact add_le_add (targetLoop_re_lipschitz u v) (targetLoop_im_lipschitz u v)
    _ = 432 * |u - v| := by ring

lemma isCorridorCurve_of_close_targetLoop {γ : ℝ → ℂ}
    (hclose : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖γ u - targetLoop u‖ < 1 / 2) :
    IsCorridorCurve γ 1 := by
  have hre : ∀ u ∈ Set.Icc (0 : ℝ) 1, |(γ u).re - (targetLoop u).re| < 1 / 2 := fun u hu => by
    have := (Complex.abs_re_le_norm (γ u - targetLoop u)).trans_lt (hclose u hu)
    simpa [Complex.sub_re] using this
  have him : ∀ u ∈ Set.Icc (0 : ℝ) 1, |(γ u).im - (targetLoop u).im| < 1 / 2 := fun u hu => by
    have := (Complex.abs_im_le_norm (γ u - targetLoop u)).trans_lt (hclose u hu)
    simpa [Complex.sub_im] using this
  refine ⟨1 / 24, 1 / 6, 1 / 2, 2 / 3, 5 / 6, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := abs_lt.mp (hre (1 / 24) (by constructor <;> norm_num))
    rw [targetLoop_re, ramp_of_mem (by norm_num) (by norm_num) (by norm_num),
      ramp_of_le (by norm_num) (by norm_num), ramp_of_le (by norm_num) (by norm_num)] at h
    linarith
  · have h := abs_lt.mp (hre (1 / 6) (by constructor <;> norm_num))
    rw [targetLoop_re, ramp_of_ge (by norm_num) (by norm_num),
      ramp_of_le (by norm_num) (by norm_num), ramp_of_le (by norm_num) (by norm_num)] at h
    linarith
  · intro t ⟨ht1, ht2⟩
    have hr := abs_lt.mp (hre t ⟨by linarith, by linarith⟩)
    have hi := abs_lt.mp (him t ⟨by linarith, by linarith⟩)
    rw [targetLoop_re, ramp_of_mem (by norm_num) (by linarith) ht2,
      ramp_of_le (by norm_num) (by linarith), ramp_of_le (by norm_num) (by linarith)] at hr
    rw [targetLoop_im, ramp_of_le (by norm_num) ht2,
      ramp_of_le (by norm_num) (by linarith), ramp_of_le (by norm_num) (by linarith)] at hi
    ring_nf at hr hi
    refine ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · intro t ⟨ht1, ht2⟩
    have hr := abs_lt.mp (hre t ⟨by linarith, by linarith⟩)
    have hi := abs_lt.mp (him t ⟨by linarith, by linarith⟩)
    by_cases hmid : t ≤ 2 / 6
    · rw [targetLoop_re, ramp_of_ge (by norm_num) ht1,
        ramp_of_le (by norm_num) hmid, ramp_of_le (by norm_num) (by linarith)] at hr
      rw [targetLoop_im, ramp_of_mem (by norm_num) ht1 hmid,
        ramp_of_le (by norm_num) (by linarith), ramp_of_le (by norm_num) (by linarith)] at hi
      ring_nf at hr hi
      refine ⟨Or.inl (by linarith), lt_max_of_lt_left (lt_abs.mpr (Or.inr (by linarith))),
        max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
    · have hmid' : 2 / 6 ≤ t := le_of_not_ge hmid
      rw [targetLoop_re, ramp_of_ge (by norm_num) ht1,
        ramp_of_mem (by norm_num) hmid' (by linarith), ramp_of_le (by norm_num) (by linarith)] at hr
      rw [targetLoop_im, ramp_of_ge (by norm_num) hmid',
        ramp_of_le (by norm_num) (by linarith), ramp_of_le (by norm_num) (by linarith)] at hi
      ring_nf at hr hi
      refine ⟨Or.inr (by linarith), lt_max_of_lt_right (lt_abs.mpr (Or.inr (by linarith))),
        max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
  · have h := abs_lt.mp (hre (1 / 2) (by constructor <;> norm_num))
    rw [targetLoop_re, ramp_of_ge (by norm_num) (by norm_num),
      ramp_of_ge (by norm_num) (by norm_num), ramp_of_le (by norm_num) (by norm_num)] at h
    linarith
  · have h := abs_lt.mp (him (1 / 2) (by constructor <;> norm_num))
    rw [targetLoop_im, ramp_of_ge (by norm_num) (by norm_num),
      ramp_of_le (by norm_num) (by norm_num), ramp_of_le (by norm_num) (by norm_num)] at h
    linarith
  · intro t ⟨ht1, ht2⟩
    have hr := abs_lt.mp (hre t ⟨by linarith, by linarith⟩)
    have hi := abs_lt.mp (him t ⟨by linarith, by linarith⟩)
    rw [targetLoop_re, ramp_of_ge (by norm_num) (by linarith),
      ramp_of_ge (by norm_num) (by linarith), ramp_of_le (by norm_num) (by linarith)] at hr
    rw [targetLoop_im, ramp_of_ge (by norm_num) (by linarith),
      ramp_of_mem (by norm_num) (by linarith) (by linarith), ramp_of_le (by norm_num) (by linarith)] at hi
    ring_nf at hr hi
    refine ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · have h := abs_lt.mp (him (2 / 3) (by constructor <;> norm_num))
    rw [targetLoop_im, ramp_of_ge (by norm_num) (by norm_num),
      ramp_of_ge (by norm_num) (by norm_num), ramp_of_le (by norm_num) (by norm_num)] at h
    linarith
  · intro t ⟨ht1, ht2⟩
    have hr := abs_lt.mp (hre t ⟨by linarith, by linarith⟩)
    have hi := abs_lt.mp (him t ⟨by linarith, by linarith⟩)
    rw [targetLoop_re, ramp_of_ge (by norm_num) (by linarith),
      ramp_of_ge (by norm_num) (by linarith), ramp_of_mem (by norm_num) (by linarith) ht2] at hr
    rw [targetLoop_im, ramp_of_ge (by norm_num) (by linarith),
      ramp_of_ge (by norm_num) (by linarith), ramp_of_le (by norm_num) ht2] at hi
    ring_nf at hr hi
    refine ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · have h := abs_lt.mp (hre (5 / 6) (by constructor <;> norm_num))
    rw [targetLoop_re, ramp_of_ge (by norm_num) (by norm_num),
      ramp_of_ge (by norm_num) (by norm_num), ramp_of_ge (by norm_num) (by norm_num)] at h
    linarith
  · have h := abs_lt.mp (hre (5 / 6) (by constructor <;> norm_num))
    rw [targetLoop_re, ramp_of_ge (by norm_num) (by norm_num),
      ramp_of_ge (by norm_num) (by norm_num), ramp_of_ge (by norm_num) (by norm_num)] at h
    linarith
  · intro t ⟨ht1, ht2⟩
    have hr := abs_lt.mp (hre t ⟨by linarith, by linarith⟩)
    have hi := abs_lt.mp (him t ⟨by linarith, by linarith⟩)
    rw [targetLoop_re, ramp_of_ge (by norm_num) (by linarith),
      ramp_of_ge (by norm_num) (by linarith), ramp_of_ge (by norm_num) ht1] at hr
    rw [targetLoop_im, ramp_of_ge (by norm_num) (by linarith),
      ramp_of_ge (by norm_num) (by linarith), ramp_of_mem (by norm_num) ht1 ht2] at hi
    ring_nf at hr hi
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have h := abs_lt.mp (him 1 (by constructor <;> norm_num))
    rw [targetLoop_im, ramp_of_ge (by norm_num) (by norm_num),
      ramp_of_ge (by norm_num) (by norm_num), ramp_of_ge (by norm_num) (by norm_num)] at h
    linarith

/-! ### Rational corridor predicate and separation consequences -/

def HasRationalCorridor (f : Ω) (u₀ v₀ : ℝ) (x₀ : ℂ) (δ : ℝ) : Prop :=
  ∃ (t₀ ρ : ℚ), (0 : ℝ) < (ρ : ℝ) ∧ 15 * (ρ : ℝ) < δ ∧
    u₀ ≤ (t₀ : ℝ) ∧ (t₀ : ℝ) + (ρ : ℝ) ^ 2 ≤ v₀ ∧
    ∀ r : ℚ, (0 : ℝ) ≤ (r : ℝ) → (r : ℝ) ≤ 1 →
      ‖(X f ((t₀ : ℝ) + (r : ℝ) * (ρ : ℝ) ^ 2) - x₀) / (ρ : ℂ) - targetLoop (r : ℝ)‖ ≤ 3 / 8

lemma le_on_Icc_of_rat {g : ℝ → ℝ} (hg : Continuous g) {a b c : ℝ} (hab : a < b)
    (hrat : ∀ r : ℚ, a ≤ (r : ℝ) → (r : ℝ) ≤ b → g (r : ℝ) ≤ c) :
    ∀ u ∈ Set.Icc a b, g u ≤ c := by
  intro u ⟨hua, hub⟩
  have hcl : u ∈ closure {x : ℝ | ∃ r : ℚ, (r : ℝ) = x ∧ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ b} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hlt : u < b
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right u hε) hlt)
      refine ⟨(r : ℝ), ⟨r, rfl, hua.trans hr1.le, (hr2.trans_le (min_le_right _ _)).le⟩, ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith [lt_of_lt_of_le hr2 (min_le_left _ _)]
    · have hub' : u = b := le_antisymm hub (le_of_not_gt hlt)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt (sub_lt_self b hε) hab)
      refine ⟨(r : ℝ), ⟨r, rfl, (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hr1)), hr2.le⟩, ?_⟩
      rw [hub', Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [lt_of_le_of_lt (le_max_left _ _) hr1]
  have hmem : g u ∈ closure (Set.Iic c) := by
    have hsub : g '' {x : ℝ | ∃ r : ℚ, (r : ℝ) = x ∧ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ b} ⊆ Set.Iic c := by
      rintro _ ⟨_, ⟨r, rfl, h1, h2⟩, rfl⟩
      exact hrat r h1 h2
    exact closure_mono hsub (image_closure_subset_closure_image hg ⟨u, hcl, rfl⟩)
  rwa [isClosed_Iic.closure_eq] at hmem

lemma corridor_hit_of_hasRationalCorridor {f : Ω} {u₀ v₀ : ℝ} {x₀ : ℂ} {δ : ℝ}
    (hcorr : HasRationalCorridor f u₀ v₀ x₀ δ)
    {Γ : Set ℂ} (hΓ_conn : IsConnected Γ) (hxΓ : x₀ ∈ Γ)
    {y : ℂ} (hyΓ : y ∈ Γ) (hy_far : δ ≤ dist y x₀) :
    ∃ z ∈ Γ, z ≠ x₀ ∧ z ∈ X f '' Set.Icc u₀ v₀ := by
  rcases hcorr with ⟨t₀, ρ, hρ_pos, h15ρ, hu0, hv0, hrat⟩
  let γ : ℝ → ℂ := fun u => (X f ((t₀ : ℝ) + u * (ρ : ℝ) ^ 2) - x₀) / (ρ : ℂ)
  have hγ_cont : Continuous γ := by
    have h1 : Continuous (fun u : ℝ => X f ((t₀ : ℝ) + u * (ρ : ℝ) ^ 2)) :=
      (continuous_X f).comp (by fun_prop)
    exact (h1.sub continuous_const).div_const _
  have hclose : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖γ u - targetLoop u‖ < 1 / 2 := by
    have hle := le_on_Icc_of_rat
      (g := fun u => ‖γ u - targetLoop u‖)
      (continuous_norm.comp (hγ_cont.sub continuous_targetLoop))
      (by norm_num : (0 : ℝ) < 1)
      (fun r hr0 hr1 => hrat r hr0 hr1)
    intro u hu
    exact (hle u hu).trans_lt (by norm_num)
  have hC : IsCorridorCurve γ 1 := isCorridorCurve_of_close_targetLoop hclose
  let φ : ℂ → ℂ := fun z => (z - x₀) / (ρ : ℂ)
  have hφ_cont : Continuous φ := (continuous_id.sub continuous_const).div_const _
  have hΓ'_conn : IsConnected (φ '' Γ) := hΓ_conn.image φ hφ_cont.continuousOn
  have h0_mem : (0 : ℂ) ∈ φ '' Γ := ⟨x₀, hxΓ, by simp [φ]⟩
  have hy'_mem : φ y ∈ φ '' Γ := ⟨y, hyΓ, rfl⟩
  have hy'_far : (15 : ℝ) ≤ ‖φ y‖ := by
    dsimp only [φ]
    rw [norm_div, show (ρ : ℂ) = ((ρ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos, ← dist_eq_norm,
      le_div_iff₀ hρ_pos]
    linarith
  obtain ⟨z', ⟨z, hzΓ, rfl⟩, hz'_ne0, ⟨u, hu, hγu⟩⟩ :=
    corridor_curve_separates hγ_cont hC hΓ'_conn h0_mem hy'_mem hy'_far
  have hρc_ne : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ_pos.ne'
  have hz_eq : z = X f ((t₀ : ℝ) + u * (ρ : ℝ) ^ 2) := by
    have hmul : (X f ((t₀ : ℝ) + u * (ρ : ℝ) ^ 2) - x₀) = z - x₀ := by
      have h1 := congrArg (fun w : ℂ => w * (ρ : ℂ)) hγu
      simpa [γ, φ, div_mul_cancel₀ _ hρc_ne] using h1
    linear_combination -hmul
  have hz_ne : z ≠ x₀ := by
    intro hzx
    apply hz'_ne0
    simp [φ, hzx]
  refine ⟨z, hzΓ, hz_ne, (t₀ : ℝ) + u * (ρ : ℝ) ^ 2, ⟨?_, ?_⟩, hz_eq.symm⟩
  · have : 0 ≤ u * (ρ : ℝ) ^ 2 := mul_nonneg hu.1 (sq_nonneg _)
    linarith
  · have : u * (ρ : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 2 := by nlinarith only [hu.2, sq_nonneg (ρ : ℝ)]
    linarith

lemma corridor_hit_rev_of_hasRationalCorridor {f : Ω} {a b u₀ v₀ : ℝ}
    (ha0 : 0 ≤ a) (hu0_nonneg : 0 ≤ u₀) (hv0_le : v₀ ≤ b - a) (hba : a ≤ b)
    {x : ℂ} {δ : ℝ}
    (hcorr : HasRationalCorridor (revFull2 b.toNNReal f) u₀ v₀ (X f b - x) δ)
    {Γ : Set ℂ} (hΓ_conn : IsConnected Γ) (hxΓ : x ∈ Γ)
    {y : ℂ} (hyΓ : y ∈ Γ) (hy_far : δ ≤ dist y x) :
    ∃ z ∈ Γ, z ≠ x ∧ z ∈ X f '' Set.Icc a b := by
  have hb0 : 0 ≤ b := ha0.trans hba
  let ψ : ℂ → ℂ := fun z => X f b - z
  have hψ_cont : Continuous ψ := continuous_const.sub continuous_id
  have hΓ'_conn : IsConnected (ψ '' Γ) := hΓ_conn.image ψ hψ_cont.continuousOn
  have hdist : dist (ψ y) (X f b - x) = dist y x := by
    simp only [ψ, dist_eq_norm]
    rw [show (X f b - y) - (X f b - x) = -(y - x) by ring, norm_neg]
  obtain ⟨w, ⟨z, hzΓ, rfl⟩, hw_ne, ⟨s, ⟨hs1, hs2⟩, hs_eq⟩⟩ :=
    corridor_hit_of_hasRationalCorridor hcorr hΓ'_conn ⟨x, hxΓ, rfl⟩ ⟨y, hyΓ, rfl⟩
      (by rwa [hdist])
  have hs_nonneg : 0 ≤ s := hu0_nonneg.trans hs1
  have hs_le_b : s ≤ (b.toNNReal : ℝ) := by
    rw [Real.coe_toNNReal b hb0]
    linarith
  rw [X_revFull2_of_le b.toNNReal f hs_nonneg hs_le_b, Real.coe_toNNReal b hb0] at hs_eq
  have hz_eq : z = X f (b - s) := by
    dsimp only [ψ] at hs_eq
    linear_combination hs_eq
  have hz_ne : z ≠ x := by
    intro hzx
    apply hw_ne
    simp [ψ, hzx]
  refine ⟨z, hzΓ, hz_ne, b - s, ⟨by linarith, by linarith⟩, hz_eq.symm⟩

/-! ### Positive probability of `GoodLoop` -/

def GoodLoop : Set Ω :=
  {g : Ω | ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖X g u - targetLoop u‖ ≤ 1 / 4}

lemma measurableSet_GoodLoop : MeasurableSet GoodLoop := by
  have heq : GoodLoop = ⋂ r : ℚ, ⋂ (_ : (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1),
      {g : Ω | ‖X g (r : ℝ) - targetLoop (r : ℝ)‖ ≤ 1 / 4} := by
    ext g
    simp only [GoodLoop, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hg r ⟨h0, h1⟩; exact hg (r : ℝ) ⟨h0, h1⟩
    · intro hg u hu
      exact le_on_Icc_of_rat
        (continuous_norm.comp ((continuous_X g).sub continuous_targetLoop))
        (by norm_num : (0 : ℝ) < 1)
        (fun r h0 h1 => hg r ⟨h0, h1⟩) u hu
  rw [heq]
  refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => ?_
  have hm : Measurable (fun g : Ω => ‖X g (r : ℝ) - targetLoop (r : ℝ)‖) :=
    ((measurable_X_eval (r : ℝ)).sub measurable_const).norm
  exact measurableSet_le hm measurable_const

private def StepEnd (M : ℕ) (v : ℂ) : Set Ω :=
  {g : Ω | |(X g (1 / (M : ℝ))).re - v.re| ≤ 1 / (32 * (M : ℝ)) ∧
    |(X g (1 / (M : ℝ))).im - v.im| ≤ 1 / (32 * (M : ℝ))}

private def StepOsc (M : ℕ) : Set Ω :=
  {g : Ω | ∀ u ∈ Set.Icc (0 : ℝ) (1 / (M : ℝ)), ‖X g u‖ ≤ 1 / 8}

private lemma measurableSet_StepEnd (M : ℕ) (v : ℂ) : MeasurableSet (StepEnd M v) := by
  have hm1 : Measurable (fun g : Ω => |(X g (1 / (M : ℝ))).re - v.re|) :=
    continuous_abs.measurable.comp (((Complex.continuous_re.measurable.comp (measurable_X_eval _)).sub measurable_const))
  have hm2 : Measurable (fun g : Ω => |(X g (1 / (M : ℝ))).im - v.im|) :=
    continuous_abs.measurable.comp (((Complex.continuous_im.measurable.comp (measurable_X_eval _)).sub measurable_const))
  exact (measurableSet_le hm1 measurable_const).inter (measurableSet_le hm2 measurable_const)

private lemma measurableSet_StepOsc {M : ℕ} (hM : 0 < M) : MeasurableSet (StepOsc M) := by
  have hpos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  have heq : StepOsc M = ⋂ r : ℚ, ⋂ (_ : (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 / (M : ℝ)),
      {g : Ω | ‖X g (r : ℝ)‖ ≤ 1 / 8} := by
    ext g
    simp only [StepOsc, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hg r ⟨h0, h1⟩; exact hg (r : ℝ) ⟨h0, h1⟩
    · intro hg u hu
      exact le_on_Icc_of_rat
        (continuous_norm.comp (continuous_X g)) hpos (fun r h0 h1 => hg r ⟨h0, h1⟩) u hu
  rw [heq]
  refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (measurable_X_eval (r : ℝ)).norm measurable_const

private lemma gaussianReal_Icc_lower {M : ℕ} (hM : 250 ≤ M) {a : ℝ} (ha : |a| ≤ 222 / (M : ℝ)) :
    let h : ℝ≥0 := (M : ℝ≥0)⁻¹
    let ε : ℝ := 1 / (32 * (M : ℝ))
    let c₁ : ℝ := (16 * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-100)
    ENNReal.ofReal (c₁ / Real.sqrt (M : ℝ)) ≤
      gaussianReal 0 h (Set.Icc (a - ε) (a + ε)) := by
  intro h ε c₁
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hh_ne : h ≠ 0 := by
    dsimp only [h]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hh_coe : (h : ℝ) = (M : ℝ)⁻¹ := by simp [h]
  rw [gaussianReal_apply 0 hh_ne]
  have hpdf_lb : ∀ x ∈ Set.Icc (a - ε) (a + ε),
      ENNReal.ofReal (Real.sqrt (M : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-100)) ≤
        gaussianPDF 0 h x := by
    intro x ⟨hx1, hx2⟩
    unfold gaussianPDF
    apply ENNReal.ofReal_le_ofReal
    rw [gaussianPDFReal_def, hh_coe]
    have hsqrt : (Real.sqrt (2 * Real.pi * (M : ℝ)⁻¹))⁻¹ =
        Real.sqrt (M : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, mul_inv, inv_inv, mul_comm]
    rw [hsqrt]
    have hmul_pos : 0 ≤ Real.sqrt (M : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hmul_pos
    have hx_abs : |x| ≤ 223 / (M : ℝ) := by
      have ha' := abs_le.mp ha
      rw [abs_le]
      dsimp only [ε] at hx1 hx2
      have h32 : 1 / (32 * (M : ℝ)) ≤ 1 / (M : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hMpos]; linarith
      have h223 : 222 / (M : ℝ) + 1 / (M : ℝ) = 223 / (M : ℝ) := by ring
      constructor <;> linarith
    have hx_sq : x ^ 2 ≤ (223 / (M : ℝ)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    have hM250 : (250 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hbound : x ^ 2 / (2 * (M : ℝ)⁻¹) ≤ 100 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (223 / (M : ℝ)) ^ 2 = 49729 / ((M : ℝ) ^ 2) := by ring
      have h2 : 49729 / ((M : ℝ) ^ 2) ≤ 200 / (M : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hMpos]
        nlinarith only [hM250, hMpos]
      have h3 : 100 * (2 * (M : ℝ)⁻¹) = 200 / (M : ℝ) := by field_simp; ring
      linarith
    have hneg : -((x - 0) ^ 2) / (2 * (M : ℝ)⁻¹) = -(x ^ 2 / (2 * (M : ℝ)⁻¹)) := by ring
    linarith
  calc ENNReal.ofReal (c₁ / Real.sqrt (M : ℝ))
      = ENNReal.ofReal (Real.sqrt (M : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-100)) *
          ENNReal.ofReal ((a + ε) - (a - ε)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp only [c₁, ε]
        have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) :=
          Real.mul_self_sqrt hMpos.le
        have hsqrt_ne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
        have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp
        rw [Real.sq_sqrt hMpos.le]
        ring
    _ = ENNReal.ofReal (Real.sqrt (M : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-100)) *
          volume (Set.Icc (a - ε) (a + ε)) := by rw [Real.volume_Icc]
    _ = ∫⁻ _ in Set.Icc (a - ε) (a + ε),
          ENNReal.ofReal (Real.sqrt (M : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-100)) ∂volume := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ x in Set.Icc (a - ε) (a + ε), gaussianPDF 0 h x ∂volume :=
        setLIntegral_mono' measurableSet_Icc hpdf_lb

private lemma prob_StepEnd_lower {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {M : ℕ} (hM : 250 ≤ M) {v : ℂ} (hvre : |v.re| ≤ 222 / (M : ℝ)) (hvim : |v.im| ≤ 222 / (M : ℝ)) :
    let c₁ : ℝ := (16 * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-100)
    ENNReal.ofReal (c₁ ^ 2 / (M : ℝ)) ≤ (P.prod P) (StepEnd M v) := by
  intro c₁
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  set h : ℝ≥0 := (M : ℝ≥0)⁻¹
  set ε : ℝ := 1 / (32 * (M : ℝ))
  have hh_eq : (1 / (M : ℝ)).toNNReal = h := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity)]
    simp [h]
  have hprod : StepEnd M v =
      ((fun x : F => x h) ⁻¹' Set.Icc (v.re - ε) (v.re + ε)) ×ˢ
      ((fun x : F => x h) ⁻¹' Set.Icc (v.im - ε) (v.im + ε)) := by
    ext ⟨f1, f2⟩
    simp only [StepEnd, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_preimage, Set.mem_Icc, X,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add, hh_eq, abs_le]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [hprod, Measure.prod_prod]
  have hlaw : ∀ s : Set ℝ, MeasurableSet s →
      P ((fun x : F => x h) ⁻¹' s) = gaussianReal 0 h s := fun s hs => by
    rw [← Measure.map_apply (ContinuousMap.measurable_eval h) hs, (hB.hasLaw_eval h).map_eq]
  rw [hlaw _ measurableSet_Icc, hlaw _ measurableSet_Icc]
  have h1 := gaussianReal_Icc_lower hM hvre
  have h2 := gaussianReal_Icc_lower hM hvim
  have hc1_nonneg : 0 ≤ c₁ / Real.sqrt (M : ℝ) := by positivity
  calc ENNReal.ofReal (c₁ ^ 2 / (M : ℝ))
      = ENNReal.ofReal (c₁ / Real.sqrt (M : ℝ)) * ENNReal.ofReal (c₁ / Real.sqrt (M : ℝ)) := by
        rw [← ENNReal.ofReal_mul hc1_nonneg]
        congr 1
        rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt hMpos.le]
    _ ≤ gaussianReal 0 h (Set.Icc (v.re - ε) (v.re + ε)) *
          gaussianReal 0 h (Set.Icc (v.im - ε) (v.im + ε)) := mul_le_mul' h1 h2

private lemma prob_StepOsc_compl_upper {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) {M : ℕ} (hM : 1 ≤ M) :
    let K₄ : ℝ≥0∞ := ∫⁻ ω, (dyadicSum ω) ^ 4 ∂P
    (P.prod P) (StepOsc M)ᶜ ≤
      2 * (16 : ℝ≥0∞) ^ 4 * K₄ / ((M : ℝ≥0∞) ^ 2) := by
  intro K₄
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  set h : ℝ≥0 := (M : ℝ≥0)⁻¹
  have hh_ne : h ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hmp : MeasurePreserving (scaleMap2 h) (P.prod P) (P.prod P) :=
    measurePreserving_scaleMap2 hB hh_ne
  set S : Set Ω := {g : Ω | (16 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.sqrt (M : ℝ)) ≤ dyadicSum g.1 ∨
    (16 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.sqrt (M : ℝ)) ≤ dyadicSum g.2}
  have hS_meas : MeasurableSet S := by
    have hm1 : Measurable (fun g : Ω => dyadicSum g.1) := measurable_dyadicSum.comp measurable_fst
    have hm2 : Measurable (fun g : Ω => dyadicSum g.2) := measurable_dyadicSum.comp measurable_snd
    exact (measurableSet_le measurable_const hm1).union (measurableSet_le measurable_const hm2)
  have hae_sub : ∀ᵐ f ∂(P.prod P), f ∈ (StepOsc M)ᶜ → scaleMap2 h f ∈ S := by
    have h0 := hB.eval_zero_ae_eq_zero
    have hf1 : ∀ᵐ f ∂(P.prod P), f.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae h0
    have hf2 : ∀ᵐ f ∂(P.prod P), f.2 0 = 0 := Measure.quasiMeasurePreserving_snd.ae h0
    filter_upwards [hf1, hf2] with f hf1 hf2 hnot
    simp only [StepOsc, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hnot
    rcases hnot with ⟨u, ⟨hu0, huM⟩, hnorm⟩
    set s : ℝ := (M : ℝ) * u
    have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg hMpos.le hu0, ?_⟩
      dsimp only [s]
      calc (M : ℝ) * u ≤ (M : ℝ) * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left huM hMpos.le
        _ = 1 := by field_simp
    have hsc : X (scaleMap2 h f) s = ((Real.sqrt (M : ℝ) : ℝ) : ℂ) * X f u := by
      rw [X_scaleMap2 h f hs.1]
      have h1 : (h : ℝ) * s = u := by
        dsimp only [h, s]; push_cast; field_simp
      have h2 : (Real.sqrt (h : ℝ))⁻¹ = Real.sqrt (M : ℝ) := by
        dsimp only [h]; push_cast; rw [Real.sqrt_inv, inv_inv]
      rw [h1, ← Complex.ofReal_inv, h2]
    have hnorm_sc : Real.sqrt (M : ℝ) / 8 < ‖X (scaleMap2 h f) s‖ := by
      rw [hsc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hMpos)]
      nlinarith only [hnorm, Real.sqrt_pos.mpr hMpos]
    have hre_im := complex_norm_le_abs_re_add_abs_im (X (scaleMap2 h f) s)
    have hre_eq : (X (scaleMap2 h f) s).re = (scaleMap2 h f).1 s.toNNReal := by simp [X]
    have him_eq : (X (scaleMap2 h f) s).im = (scaleMap2 h f).2 s.toNNReal := by simp [X]
    have h01 : (scaleMap2 h f).1 0 = 0 := by simp [scaleMap2, scaleMap, hf1]
    have h02 : (scaleMap2 h f).2 0 = 0 := by simp [scaleMap2, scaleMap, hf2]
    have hor : Real.sqrt (M : ℝ) / 16 ≤ |(scaleMap2 h f).1 s.toNNReal| ∨
        Real.sqrt (M : ℝ) / 16 ≤ |(scaleMap2 h f).2 s.toNNReal| := by
      rw [hre_eq, him_eq] at hre_im
      by_contra hboth; push Not at hboth; linarith
    have hcoe : (16 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.sqrt (M : ℝ)) =
        ENNReal.ofReal (Real.sqrt (M : ℝ) / 16) := by
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    dsimp only [S]
    rw [Set.mem_ofPred_eq, hcoe]
    rcases hor with h1 | h2
    · left
      calc ENNReal.ofReal (Real.sqrt (M : ℝ) / 16)
          ≤ ENNReal.ofReal |(scaleMap2 h f).1 s.toNNReal| := ENNReal.ofReal_le_ofReal h1
        _ = ‖(scaleMap2 h f).1 s.toNNReal‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
        _ ≤ dyadicSum (scaleMap2 h f).1 := enorm_le_dyadicSum _ h01 s hs
    · right
      calc ENNReal.ofReal (Real.sqrt (M : ℝ) / 16)
          ≤ ENNReal.ofReal |(scaleMap2 h f).2 s.toNNReal| := ENNReal.ofReal_le_ofReal h2
        _ = ‖(scaleMap2 h f).2 s.toNNReal‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
        _ ≤ dyadicSum (scaleMap2 h f).2 := enorm_le_dyadicSum _ h02 s hs
  have hle_S : (P.prod P) (StepOsc M)ᶜ ≤ (P.prod P) S := by
    have h1 : (P.prod P) (StepOsc M)ᶜ ≤ (P.prod P) (scaleMap2 h ⁻¹' S) := by
      refine measure_mono_ae ?_
      filter_upwards [hae_sub] with f hf hmem
      exact hf hmem
    rwa [hmp.measure_preimage hS_meas.nullMeasurableSet] at h1
  set t : ℝ≥0∞ := (16 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.sqrt (M : ℝ))
  have ht4 : t ^ 4 = ((M : ℝ≥0∞) ^ 2) / (16 : ℝ≥0∞) ^ 4 := by
    dsimp only [t]
    rw [mul_pow, ← ENNReal.inv_pow, ENNReal.div_eq_inv_mul]
    congr 1
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    have h4 : (Real.sqrt (M : ℝ)) ^ 4 = ((M : ℝ) ^ 2) := by
      calc (Real.sqrt (M : ℝ)) ^ 4 = ((Real.sqrt (M : ℝ)) ^ 2) ^ 2 := by ring
        _ = (M : ℝ) ^ 2 := by rw [Real.sq_sqrt hMpos.le]
    rw [h4, ENNReal.ofReal_pow hMpos.le, ENNReal.ofReal_natCast]
  have h1d : P {ω : F | t ≤ dyadicSum ω} ≤ (16 : ℝ≥0∞) ^ 4 * K₄ / ((M : ℝ≥0∞) ^ 2) := by
    have hsub : {ω : F | t ≤ dyadicSum ω} ⊆ {ω : F | t ^ 4 ≤ (dyadicSum ω) ^ 4} :=
      fun ω (hω : t ≤ dyadicSum ω) => show t ^ 4 ≤ (dyadicSum ω) ^ 4 from pow_le_pow_left' hω 4
    have hmark := mul_meas_ge_le_lintegral₀ (μ := P) (measurable_dyadicSum.pow_const 4).aemeasurable (t ^ 4)
    have ht4_ne0 : t ^ 4 ≠ 0 := by
      rw [ht4]
      exact ENNReal.div_ne_zero.mpr ⟨pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)), by norm_num⟩
    have ht4_ne_top : t ^ 4 ≠ ⊤ := by
      rw [ht4]
      exact ENNReal.div_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top M)) (by norm_num)
    have hdiv : P {ω : F | t ^ 4 ≤ (dyadicSum ω) ^ 4} ≤ K₄ / (t ^ 4) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl ht4_ne0) (Or.inl ht4_ne_top), mul_comm]
      exact hmark
    refine (measure_mono hsub).trans (hdiv.trans ?_)
    rw [ht4, ENNReal.div_eq_inv_mul, ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    ring_nf
    exact le_rfl
  have hS_union : (P.prod P) S ≤ P {ω : F | t ≤ dyadicSum ω} + P {ω : F | t ≤ dyadicSum ω} := by
    have hS_eq : S = ({ω : F | t ≤ dyadicSum ω} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {ω : F | t ≤ dyadicSum ω}) := by
      ext ⟨f1, f2⟩; simp [S, t]
    rw [hS_eq]
    calc (P.prod P) (({ω : F | t ≤ dyadicSum ω} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {ω : F | t ≤ dyadicSum ω}))
        ≤ (P.prod P) ({ω : F | t ≤ dyadicSum ω} ×ˢ Set.univ) +
            (P.prod P) (Set.univ ×ˢ {ω : F | t ≤ dyadicSum ω}) := measure_union_le _ _
      _ = P {ω : F | t ≤ dyadicSum ω} + P {ω : F | t ≤ dyadicSum ω} := by
          rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
  calc (P.prod P) (StepOsc M)ᶜ
      ≤ (P.prod P) S := hle_S
    _ ≤ P {ω : F | t ≤ dyadicSum ω} + P {ω : F | t ≤ dyadicSum ω} := hS_union
    _ ≤ (16 : ℝ≥0∞) ^ 4 * K₄ / ((M : ℝ≥0∞) ^ 2) + (16 : ℝ≥0∞) ^ 4 * K₄ / ((M : ℝ≥0∞) ^ 2) := by
        exact add_le_add h1d h1d
    _ = 2 * (16 : ℝ≥0∞) ^ 4 * K₄ / ((M : ℝ≥0∞) ^ 2) := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        ring

private lemma measure_iInter_steps {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (h : ℝ≥0)
    (E : ℕ → Set Ω) (hEm : ∀ i, MeasurableSet (E i))
    (hEstop : ∀ i, stopMap2 h ⁻¹' E i = E i) :
    ∀ k : ℕ, (P.prod P) (⋂ i ∈ Finset.range k, shiftMap2 ((i : ℝ≥0) * h) ⁻¹' E i) =
      ∏ i ∈ Finset.range k, (P.prod P) (E i) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (⋂ i ∈ Finset.range (k + 1), shiftMap2 ((i : ℝ≥0) * h) ⁻¹' E i) =
        (⋂ i ∈ Finset.range k, shiftMap2 ((i : ℝ≥0) * h) ⁻¹' E i) ∩
          shiftMap2 ((k : ℝ≥0) * h) ⁻¹' E k := by
      ext g
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hg; exact ⟨fun i hi => hg i (Nat.lt_succ_of_lt hi), hg k (Nat.lt_succ_self k)⟩
      · rintro ⟨hg1, hg2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hg1 i hlt
        · exact hg2
    set A := ⋂ i ∈ Finset.range k, shiftMap2 ((i : ℝ≥0) * h) ⁻¹' E i
    have hAm : MeasurableSet A :=
      MeasurableSet.biInter (Set.to_countable _) fun i _ =>
        (hEm i).preimage (measurable_shiftMap2 _)
    have hAstop : stopMap2 ((k : ℝ≥0) * h) ⁻¹' A = A := by
      ext g
      simp only [A, Set.mem_preimage, Set.mem_iInter, Finset.mem_range]
      refine forall_congr' fun i => imp_congr_right fun hi => ?_
      have hcomm : stopMap2 h (shiftMap2 ((i : ℝ≥0) * h) (stopMap2 ((k : ℝ≥0) * h) g)) =
          stopMap2 h (shiftMap2 ((i : ℝ≥0) * h) g) := by
        have h1d : ∀ x : F, stopMap h (shiftMap ((i : ℝ≥0) * h) (stopMap ((k : ℝ≥0) * h) x)) =
            stopMap h (shiftMap ((i : ℝ≥0) * h) x) := fun x => by
          ext t
          simp only [stopMap, shiftMap, ContinuousMap.coe_mk]
          have hle1 : (i : ℝ≥0) * h + min t h ≤ (k : ℝ≥0) * h := by
            have hik : ((i + 1 : ℕ) : ℝ≥0) ≤ (k : ℝ≥0) := by exact_mod_cast hi
            calc (i : ℝ≥0) * h + min t h ≤ (i : ℝ≥0) * h + h := add_le_add_right (min_le_right t h) _
              _ = ((i + 1 : ℕ) : ℝ≥0) * h := by push_cast; ring
              _ ≤ (k : ℝ≥0) * h := mul_le_mul_left hik h
          have hle2 : (i : ℝ≥0) * h ≤ (k : ℝ≥0) * h :=
            mul_le_mul_left (by exact_mod_cast hi.le) h
          rw [min_eq_left hle1, min_eq_left hle2]
        exact Prod.ext (h1d g.1) (h1d g.2)
      have hmem : ∀ z : Ω, z ∈ E i ↔ stopMap2 h z ∈ E i := fun z => by
        rw [← Set.mem_preimage (f := stopMap2 h), hEstop i]
      rw [hmem (shiftMap2 ((i : ℝ≥0) * h) (stopMap2 ((k : ℝ≥0) * h) g)),
        hmem (shiftMap2 ((i : ℝ≥0) * h) g), hcomm]
    rw [hsplit, ← hAstop, measure_stop_inter_shift hB ((k : ℝ≥0) * h) hAm (hEm k),
      hAstop, ih, Finset.prod_range_succ]

lemma pos_prob_goodLoop {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    0 < (P.prod P) GoodLoop := by
  set K₄ : ℝ≥0∞ := ∫⁻ ω, (dyadicSum ω) ^ 4 ∂P
  have hK₄_lt : K₄ < ⊤ := lintegral_dyadicSum_pow4_lt_top hB
  set c₁ : ℝ := (16 * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-100)
  have hc₁_pos : 0 < c₁ := by positivity
  set C_osc : ℝ := (2 * (16 : ℝ≥0∞) ^ 4 * K₄).toReal
  have hC_osc_nonneg : 0 ≤ C_osc := ENNReal.toReal_nonneg
  have hC_osc_ne_top : 2 * (16 : ℝ≥0∞) ^ 4 * K₄ ≠ ⊤ :=
    (ENNReal.mul_lt_top (by norm_num) hK₄_lt).ne
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * C_osc / (c₁ ^ 2))
  set M : ℕ := max 10000 M₀
  have hM_ge : 10000 ≤ M := le_max_left 10000 M₀
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set h : ℝ≥0 := (M : ℝ≥0)⁻¹
  let v : ℕ → ℂ := fun j =>
    targetLoop (((j + 1 : ℕ) : ℝ) / (M : ℝ)) - targetLoop ((j : ℝ) / (M : ℝ))
  let E : ℕ → Set Ω := fun j => StepEnd M (v j) ∩ StepOsc M
  have hEm : ∀ j, MeasurableSet (E j) := fun j =>
    (measurableSet_StepEnd M (v j)).inter (measurableSet_StepOsc (by omega))
  have hEstop : ∀ j, stopMap2 h ⁻¹' E j = E j := fun j => by
    ext g
    have hh_coe : (h : ℝ) = 1 / (M : ℝ) := by simp [h, one_div]
    simp only [E, StepEnd, StepOsc, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [X_stopMap2_of_le h g (by rw [hh_coe])]
    refine and_congr_right fun _ => forall_congr' fun u => imp_congr_right fun hu => ?_
    rw [X_stopMap2_of_le h g (by rw [hh_coe]; exact hu.2)]
  have hEj_pos : ∀ j : ℕ, 0 < (P.prod P) (E j) := fun j => by
    have hdist : |(((j + 1 : ℕ) : ℝ) / (M : ℝ)) - ((j : ℝ) / (M : ℝ))| = 1 / (M : ℝ) := by
      push_cast; rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
    have hvre : |(v j).re| ≤ 222 / (M : ℝ) := by
      have := targetLoop_re_lipschitz (((j + 1 : ℕ) : ℝ) / (M : ℝ)) ((j : ℝ) / (M : ℝ))
      rw [hdist, mul_one_div] at this
      exact this
    have hvim : |(v j).im| ≤ 222 / (M : ℝ) := by
      have := targetLoop_im_lipschitz (((j + 1 : ℕ) : ℝ) / (M : ℝ)) ((j : ℝ) / (M : ℝ))
      rw [hdist] at this
      have h1 : (210 : ℝ) * (1 / (M : ℝ)) ≤ 222 / (M : ℝ) := by
        rw [mul_one_div]; gcongr; norm_num
      exact this.trans h1
    have hlb := prob_StepEnd_lower hB (le_trans (by norm_num) hM_ge) hvre hvim
    have hub := prob_StepOsc_compl_upper hB (le_trans (by norm_num) hM_ge)
    have hlt_real : C_osc / ((M : ℝ) ^ 2) < c₁ ^ 2 / (M : ℝ) := by
      have hM_gt : 2 * C_osc / (c₁ ^ 2) < (M : ℝ) :=
        hM₀.trans_le (by exact_mod_cast le_max_right 10000 M₀)
      rw [div_lt_iff₀ (sq_pos_of_pos hc₁_pos)] at hM_gt
      rw [div_lt_div_iff₀ (sq_pos_of_pos hM_pos) hM_pos]
      nlinarith only [hM_gt, hC_osc_nonneg, hM_pos, sq_pos_of_pos hc₁_pos]
    have hub_ofReal : (P.prod P) (StepOsc M)ᶜ ≤ ENNReal.ofReal (C_osc / ((M : ℝ) ^ 2)) := by
      refine hub.trans_eq ?_
      rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hM_pos), ENNReal.ofReal_toReal hC_osc_ne_top,
        ENNReal.ofReal_pow hM_pos.le, ENNReal.ofReal_natCast]
    have hlt_enn : (P.prod P) (StepOsc M)ᶜ < (P.prod P) (StepEnd M (v j)) :=
      hub_ofReal.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_real |>.trans_le hlb)
    have hsub : (P.prod P) (StepEnd M (v j)) ≤ (P.prod P) (E j) + (P.prod P) (StepOsc M)ᶜ := by
      have hcov : StepEnd M (v j) ⊆ E j ∪ (StepOsc M)ᶜ := fun g hg => by
        by_cases ho : g ∈ StepOsc M
        · exact Or.inl ⟨hg, ho⟩
        · exact Or.inr ho
      exact (measure_mono hcov).trans (measure_union_le _ _)
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0, zero_add] at hsub
    exact not_le_of_gt hlt_enn hsub
  set Big : Set Ω := ⋂ j ∈ Finset.range M, shiftMap2 ((j : ℝ≥0) * h) ⁻¹' E j
  have hBig_pos : 0 < (P.prod P) Big := by
    rw [measure_iInter_steps hB h E hEm hEstop M, pos_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => (hEj_pos j).ne'
  have hae_sub : ∀ᵐ g ∂(P.prod P), g ∈ Big → g ∈ GoodLoop := by
    have h0 := hB.eval_zero_ae_eq_zero
    have hf1 : ∀ᵐ g ∂(P.prod P), g.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae h0
    have hf2 : ∀ᵐ g ∂(P.prod P), g.2 0 = 0 := Measure.quasiMeasurePreserving_snd.ae h0
    filter_upwards [hf1, hf2] with g hg1 hg2 hBig
    have hX0 : X g 0 = 0 := by simp [X, hg1, hg2]
    have hgrid : ∀ k ≤ M,
        |(X g ((k : ℝ) / (M : ℝ)) - targetLoop ((k : ℝ) / (M : ℝ))).re| ≤ (k : ℝ) / (32 * (M : ℝ)) ∧
        |(X g ((k : ℝ) / (M : ℝ)) - targetLoop ((k : ℝ) / (M : ℝ))).im| ≤ (k : ℝ) / (32 * (M : ℝ)) := by
      intro k hk
      induction k with
      | zero =>
        simp [hX0, targetLoop_zero]
      | succ k ih =>
        have hklt : k < M := Nat.lt_of_succ_le hk
        obtain ⟨ih1, ih2⟩ := ih hklt.le
        have hmem := (Set.mem_iInter.mp (Set.mem_iInter.mp hBig k) (Finset.mem_range.mpr hklt)).1
        have hstep : X (shiftMap2 ((k : ℝ≥0) * h) g) (1 / (M : ℝ)) =
            X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - X g ((k : ℝ) / (M : ℝ)) := by
          rw [X_shiftMap2 ((k : ℝ≥0) * h) g (by positivity)]
          have h1 : (((k : ℝ≥0) * h : ℝ≥0) : ℝ) = (k : ℝ) / (M : ℝ) := by
            simp [h, div_eq_mul_inv]
          have h2 : (k : ℝ) / (M : ℝ) + 1 / (M : ℝ) = ((k + 1 : ℕ) : ℝ) / (M : ℝ) := by
            push_cast; ring
          rw [h1, h2]
        rw [StepEnd, Set.mem_ofPred_eq, hstep] at hmem
        have hsplit : X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - targetLoop (((k + 1 : ℕ) : ℝ) / (M : ℝ)) =
            (X g ((k : ℝ) / (M : ℝ)) - targetLoop ((k : ℝ) / (M : ℝ))) +
            ((X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - X g ((k : ℝ) / (M : ℝ))) - v k) := by
          dsimp only [v]; ring
        constructor
        · rw [hsplit, Complex.add_re]
          calc |(X g ((k : ℝ) / (M : ℝ)) - targetLoop ((k : ℝ) / (M : ℝ))).re +
                ((X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - X g ((k : ℝ) / (M : ℝ))) - v k).re|
              ≤ |(X g ((k : ℝ) / (M : ℝ)) - targetLoop ((k : ℝ) / (M : ℝ))).re| +
                  |((X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - X g ((k : ℝ) / (M : ℝ))) - v k).re| :=
                abs_add_le _ _
            _ ≤ (k : ℝ) / (32 * (M : ℝ)) + 1 / (32 * (M : ℝ)) := by
                have hre1 : |((X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - X g ((k : ℝ) / (M : ℝ))) - v k).re| ≤
                    1 / (32 * (M : ℝ)) := by
                  rw [Complex.sub_re]; exact hmem.1
                linarith only [ih1, hre1]
            _ = ((k + 1 : ℕ) : ℝ) / (32 * (M : ℝ)) := by push_cast; ring
        · rw [hsplit, Complex.add_im]
          calc |(X g ((k : ℝ) / (M : ℝ)) - targetLoop ((k : ℝ) / (M : ℝ))).im +
                ((X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - X g ((k : ℝ) / (M : ℝ))) - v k).im|
              ≤ |(X g ((k : ℝ) / (M : ℝ)) - targetLoop ((k : ℝ) / (M : ℝ))).im| +
                  |((X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - X g ((k : ℝ) / (M : ℝ))) - v k).im| :=
                abs_add_le _ _
            _ ≤ (k : ℝ) / (32 * (M : ℝ)) + 1 / (32 * (M : ℝ)) := by
                have him1 : |((X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - X g ((k : ℝ) / (M : ℝ))) - v k).im| ≤
                    1 / (32 * (M : ℝ)) := by
                  rw [Complex.sub_im]; exact hmem.2
                linarith only [ih2, him1]
            _ = ((k + 1 : ℕ) : ℝ) / (32 * (M : ℝ)) := by push_cast; ring
    intro u ⟨hu0, hu1⟩
    set j : ℕ := min (M - 1) (Nat.floor (u * (M : ℝ)))
    have hj_lt : j < M := by omega
    have hj_le : (j : ℝ) / (M : ℝ) ≤ u := by
      rw [div_le_iff₀ hM_pos]
      have hfl : (Nat.floor (u * (M : ℝ)) : ℝ) ≤ u * (M : ℝ) :=
        Nat.floor_le (mul_nonneg hu0 hM_pos.le)
      have hj1 : (j : ℝ) ≤ (Nat.floor (u * (M : ℝ)) : ℝ) := by exact_mod_cast min_le_right _ _
      linarith
    have hu_le : u ≤ (j : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by
      by_cases hfl : Nat.floor (u * (M : ℝ)) ≤ M - 1
      · have hj_eq : j = Nat.floor (u * (M : ℝ)) := min_eq_right hfl
        rw [hj_eq]
        have hlt := Nat.lt_floor_add_one (u * (M : ℝ))
        have hdiv : u ≤ ((Nat.floor (u * (M : ℝ)) : ℝ) + 1) / (M : ℝ) :=
          (le_div_iff₀ hM_pos).mpr hlt.le
        linarith [show ((Nat.floor (u * (M : ℝ)) : ℝ) + 1) / (M : ℝ) =
          (Nat.floor (u * (M : ℝ)) : ℝ) / (M : ℝ) + 1 / (M : ℝ) by ring]
      · have hj_eq : j = M - 1 := min_eq_left (by omega)
        rw [hj_eq]
        have h1 : ((M - 1 : ℕ) : ℝ) / (M : ℝ) + 1 / (M : ℝ) = 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
          field_simp; ring
        linarith
    have hosc := (Set.mem_iInter.mp (Set.mem_iInter.mp hBig j) (Finset.mem_range.mpr hj_lt)).2
    have hosc_u : ‖X g u - X g ((j : ℝ) / (M : ℝ))‖ ≤ 1 / 8 := by
      have hmem := hosc (u - (j : ℝ) / (M : ℝ)) ⟨by linarith, by linarith⟩
      rw [X_shiftMap2 ((j : ℝ≥0) * h) g (by linarith)] at hmem
      have h1 : (((j : ℝ≥0) * h : ℝ≥0) : ℝ) = (j : ℝ) / (M : ℝ) := by
        simp [h, div_eq_mul_inv]
      rw [h1, show (j : ℝ) / (M : ℝ) + (u - (j : ℝ) / (M : ℝ)) = u by ring] at hmem
      exact hmem
    have hgrid_j := hgrid j hj_lt.le
    have hgrid_norm : ‖X g ((j : ℝ) / (M : ℝ)) - targetLoop ((j : ℝ) / (M : ℝ))‖ ≤ 1 / 16 := by
      have hjM : (j : ℝ) / (32 * (M : ℝ)) ≤ 1 / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj_lt.le
        linarith
      calc ‖X g ((j : ℝ) / (M : ℝ)) - targetLoop ((j : ℝ) / (M : ℝ))‖
          ≤ |(X g ((j : ℝ) / (M : ℝ)) - targetLoop ((j : ℝ) / (M : ℝ))).re| +
            |(X g ((j : ℝ) / (M : ℝ)) - targetLoop ((j : ℝ) / (M : ℝ))).im| :=
            complex_norm_le_abs_re_add_abs_im _
        _ ≤ 1 / 32 + 1 / 32 := by linarith [hgrid_j.1, hgrid_j.2]
        _ = 1 / 16 := by norm_num
    have htarg : ‖targetLoop ((j : ℝ) / (M : ℝ)) - targetLoop u‖ ≤ 1 / 16 := by
      have hlip := targetLoop_lipschitz ((j : ℝ) / (M : ℝ)) u
      have habs : |(j : ℝ) / (M : ℝ) - u| ≤ 1 / (M : ℝ) := by
        rw [abs_le]; constructor <;> linarith
      have hM10k : (10000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
      have h432 : 432 * (1 / (M : ℝ)) ≤ 1 / 16 := by
        rw [mul_one_div, div_le_div_iff₀ hM_pos (by norm_num)]
        linarith
      linarith
    have htri : X g u - targetLoop u =
        (X g u - X g ((j : ℝ) / (M : ℝ))) +
        ((X g ((j : ℝ) / (M : ℝ)) - targetLoop ((j : ℝ) / (M : ℝ))) +
          (targetLoop ((j : ℝ) / (M : ℝ)) - targetLoop u)) := by ring
    rw [htri]
    calc ‖(X g u - X g ((j : ℝ) / (M : ℝ))) +
          ((X g ((j : ℝ) / (M : ℝ)) - targetLoop ((j : ℝ) / (M : ℝ))) +
            (targetLoop ((j : ℝ) / (M : ℝ)) - targetLoop u))‖
        ≤ ‖X g u - X g ((j : ℝ) / (M : ℝ))‖ +
            ‖(X g ((j : ℝ) / (M : ℝ)) - targetLoop ((j : ℝ) / (M : ℝ))) +
              (targetLoop ((j : ℝ) / (M : ℝ)) - targetLoop u)‖ := norm_add_le _ _
      _ ≤ ‖X g u - X g ((j : ℝ) / (M : ℝ))‖ +
            (‖X g ((j : ℝ) / (M : ℝ)) - targetLoop ((j : ℝ) / (M : ℝ))‖ +
              ‖targetLoop ((j : ℝ) / (M : ℝ)) - targetLoop u‖) := by
          exact add_le_add_right (norm_add_le _ _) _
      _ ≤ 1 / 8 + (1 / 16 + 1 / 16) := by linarith
      _ = 1 / 4 := by norm_num
  exact hBig_pos.trans_le (measure_mono_ae hae_sub)

end

end Conjectures.BrownianBuriedPoints.ExcursionsPosLoop
