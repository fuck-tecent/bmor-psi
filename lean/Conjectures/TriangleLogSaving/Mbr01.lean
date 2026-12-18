import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

namespace Conjectures.TriangleLogSaving.Mbr01Proof

open MeasureTheory Set Finset

noncomputable section

def Efn (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

def Mfn (y : ℝ) : ℝ := y * Real.log (y / (2 * Real.pi * Real.exp 1)) / (2 * Real.pi)

def Mderiv (y : ℝ) : ℝ := Real.log (y / (2 * Real.pi)) / (2 * Real.pi)

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma hasDerivAt_Mfn {y : ℝ} (hy : 0 < y) : HasDerivAt Mfn (Mderiv y) y := by
  have hden_pos : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t / (2 * Real.pi * Real.exp 1))
      (1 / (2 * Real.pi * Real.exp 1)) y :=
    (hasDerivAt_id y).div_const _
  have h2 : HasDerivAt (fun t : ℝ => Real.log (t / (2 * Real.pi * Real.exp 1)))
      ((1 / (2 * Real.pi * Real.exp 1)) / (y / (2 * Real.pi * Real.exp 1))) y :=
    h1.log (div_pos hy hden_pos).ne'
  have h2' : HasDerivAt (fun t : ℝ => Real.log (t / (2 * Real.pi * Real.exp 1))) (1 / y) y := by
    convert h2 using 1
    field_simp [hy.ne', hden_pos.ne']
  have h3 := (hasDerivAt_id y).mul h2'
  have h4 := h3.div_const (2 * Real.pi)
  refine h4.congr_deriv ?_
  dsimp only [Mderiv, id_eq]
  have hlog : Real.log (y / (2 * Real.pi * Real.exp 1)) = Real.log (y / (2 * Real.pi)) - 1 := by
    rw [show y / (2 * Real.pi * Real.exp 1) = (y / (2 * Real.pi)) / Real.exp 1 by ring,
        Real.log_div (div_pos hy two_pi_pos).ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [hlog]
  field_simp [hy.ne', two_pi_pos.ne']
  ring

private lemma continuousOn_Mfn {a b : ℝ} (ha : 0 < a) : ContinuousOn Mfn (Set.Icc a b) := by
  intro y hy
  exact (hasDerivAt_Mfn (lt_of_lt_of_le ha hy.1)).continuousAt.continuousWithinAt

private lemma strictMonoOn_Mfn {a b : ℝ} (ha : 2 * Real.pi < a) :
    StrictMonoOn Mfn (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) (continuousOn_Mfn (lt_trans two_pi_pos ha))
  intro y hy
  rw [interior_Icc] at hy
  have hy_gt : 2 * Real.pi < y := lt_trans ha hy.1
  rw [(hasDerivAt_Mfn (lt_trans two_pi_pos hy_gt)).deriv]
  dsimp only [Mderiv]
  have h1 : 1 < y / (2 * Real.pi) := (one_lt_div two_pi_pos).mpr hy_gt
  exact div_pos (Real.log_pos h1) two_pi_pos

-- Wrap angle to [-π, π)
def wrap (θ : ℝ) : ℝ := θ - 2 * Real.pi * ↑⌊(θ + Real.pi) / (2 * Real.pi)⌋

private lemma wrap_mem_Ico (θ : ℝ) : -Real.pi ≤ wrap θ ∧ wrap θ < Real.pi := by
  unfold wrap
  have h1 := Int.floor_le ((θ + Real.pi) / (2 * Real.pi))
  have h2 := Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi))
  have hmul1 := (le_div_iff₀ two_pi_pos).mp h1
  have hmul2 := (div_lt_iff₀ two_pi_pos).mp h2
  constructor <;> linarith

private lemma wrap_add_two_pi (θ : ℝ) : wrap (θ + 2 * Real.pi) = wrap θ := by
  unfold wrap
  have hdiv : (θ + 2 * Real.pi + Real.pi) / (2 * Real.pi) =
      (θ + Real.pi) / (2 * Real.pi) + 1 := by
    field_simp [two_pi_pos.ne']
    ring
  rw [hdiv, Int.floor_add_one]
  push_cast
  ring

private lemma wrap_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    wrap (θ + (k : ℝ) * (2 * Real.pi)) = wrap θ := by
  unfold wrap
  have hdiv : (θ + (k : ℝ) * (2 * Real.pi) + Real.pi) / (2 * Real.pi) =
      (θ + Real.pi) / (2 * Real.pi) + (k : ℝ) := by
    field_simp [two_pi_pos.ne']
    ring
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring

private lemma wrap_eq_self {θ : ℝ} (h1 : -Real.pi ≤ θ) (h2 : θ < Real.pi) : wrap θ = θ := by
  unfold wrap
  have hfl : ⌊(θ + Real.pi) / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [Int.cast_zero]; exact div_nonneg (by linarith) two_pi_pos.le
    · rw [Int.cast_zero, zero_add, div_lt_one two_pi_pos]; linarith
  rw [hfl]
  simp

private lemma cos_wrap (θ : ℝ) : Real.cos (wrap θ) = Real.cos θ := by
  unfold wrap
  rw [sub_eq_add_neg, show -(2 * Real.pi * ↑⌊(θ + Real.pi) / (2 * Real.pi)⌋) =
      ((-⌊(θ + Real.pi) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  exact Real.cos_add_int_mul_two_pi θ _

private lemma abs_wrap_le_sub (θ : ℝ) (k : ℤ) : |wrap θ| ≤ |θ - 2 * Real.pi * (k : ℝ)| := by
  set m : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  have hm := wrap_mem_Ico θ
  change -Real.pi ≤ θ - 2 * Real.pi * (m : ℝ) ∧ θ - 2 * Real.pi * (m : ℝ) < Real.pi at hm
  by_cases hkm : k = m
  · subst hkm; rfl
  · have hdist : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by
      have : (1 : ℤ) ≤ |m - k| := by
        cases le_or_gt 0 (m - k) with
        | inl h => rw [abs_of_nonneg h]; omega
        | inr h => rw [abs_of_neg h]; omega
      exact_mod_cast this
    have h1 : |θ - 2 * Real.pi * (m : ℝ)| ≤ Real.pi := abs_le.mpr ⟨hm.1, hm.2.le⟩
    have h2 : 2 * Real.pi ≤ |2 * Real.pi * ((m : ℝ) - (k : ℝ))| := by
      rw [abs_mul, abs_of_pos two_pi_pos]
      nlinarith [Real.pi_pos]
    have htri : |2 * Real.pi * ((m : ℝ) - (k : ℝ))| ≤
        |θ - 2 * Real.pi * (k : ℝ)| + |θ - 2 * Real.pi * (m : ℝ)| := by
      have heq : 2 * Real.pi * ((m : ℝ) - (k : ℝ)) =
          (θ - 2 * Real.pi * (k : ℝ)) - (θ - 2 * Real.pi * (m : ℝ)) := by ring
      rw [heq]
      exact abs_sub _ _
    change |θ - 2 * Real.pi * (m : ℝ)| ≤ _
    linarith

private lemma abs_wrap_lipschitz (θ1 θ2 : ℝ) : abs (|wrap θ1| - |wrap θ2|) ≤ |θ1 - θ2| := by
  have hle : ∀ a b : ℝ, |wrap a| - |wrap b| ≤ |a - b| := fun a b => by
    set k : ℤ := ⌊(b + Real.pi) / (2 * Real.pi)⌋
    have h1 := abs_wrap_le_sub a k
    have h2 : |a - 2 * Real.pi * (k : ℝ)| ≤ |a - b| + |b - 2 * Real.pi * (k : ℝ)| := by
      have heq : a - 2 * Real.pi * (k : ℝ) = (a - b) + (b - 2 * Real.pi * (k : ℝ)) := by ring
      rw [heq]
      exact abs_add_le _ _
    change |wrap a| ≤ _ at h1
    change _ ≤ |a - b| + |wrap b| at h2
    linarith
  rw [abs_le]
  exact ⟨by linarith [hle θ2 θ1, abs_sub_comm θ1 θ2], hle θ1 θ2⟩

def optCos (r θ : ℝ) : ℝ := Real.cos (max 0 (|wrap θ| - r))

private lemma optCos_periodic (r : ℝ) : Function.Periodic (optCos r) (2 * Real.pi) := by
  intro θ
  dsimp only [optCos]
  rw [wrap_add_two_pi]

private lemma optCos_add_int_two_pi (r θ : ℝ) (k : ℤ) :
    optCos r (θ + (k : ℝ) * (2 * Real.pi)) = optCos r θ := by
  dsimp only [optCos]
  rw [wrap_add_int_mul_two_pi]

private lemma optCos_lipschitz (r θ1 θ2 : ℝ) :
    |optCos r θ1 - optCos r θ2| ≤ |θ1 - θ2| := by
  dsimp only [optCos]
  have hcos : |Real.cos (max 0 (|wrap θ1| - r)) - Real.cos (max 0 (|wrap θ2| - r))| ≤
      |max 0 (|wrap θ1| - r) - max 0 (|wrap θ2| - r)| := Real.abs_cos_sub_cos_le _ _
  have hmax : |max (0 : ℝ) (|wrap θ1| - r) - max 0 (|wrap θ2| - r)| ≤
      |(|wrap θ1| - r) - (|wrap θ2| - r)| := by
    rw [abs_le]
    constructor
    · rcases le_total 0 (|wrap θ2| - r) with h2 | h2
      · rw [max_eq_right h2]
        have := le_max_right (0 : ℝ) (|wrap θ1| - r)
        linarith [neg_le_abs ((|wrap θ1| - r) - (|wrap θ2| - r))]
      · rw [max_eq_left h2]
        have := le_max_left (0 : ℝ) (|wrap θ1| - r)
        linarith [abs_nonneg ((|wrap θ1| - r) - (|wrap θ2| - r))]
    · rcases le_total 0 (|wrap θ1| - r) with h1 | h1
      · rw [max_eq_right h1]
        have := le_max_right (0 : ℝ) (|wrap θ2| - r)
        linarith [le_abs_self ((|wrap θ1| - r) - (|wrap θ2| - r))]
      · rw [max_eq_left h1]
        have := le_max_left (0 : ℝ) (|wrap θ2| - r)
        linarith [abs_nonneg ((|wrap θ1| - r) - (|wrap θ2| - r))]
  have hsub : (|wrap θ1| - r) - (|wrap θ2| - r) = |wrap θ1| - |wrap θ2| := by ring
  rw [hsub] at hmax
  exact hcos.trans (hmax.trans (abs_wrap_lipschitz θ1 θ2))

private lemma optCos_continuous (r : ℝ) : Continuous (optCos r) := by
  rw [Metric.continuous_iff]
  intro θ ε hε
  exact ⟨ε, hε, fun θ' h => lt_of_le_of_lt (by simpa [Real.dist_eq] using optCos_lipschitz r θ' θ) h⟩

private lemma cos_add_le_optCos {r θ v : ℝ} (hv : |v| ≤ r) :
    Real.cos (θ + v) ≤ optCos r θ := by
  rw [← cos_wrap (θ + v), ← Real.cos_abs (wrap (θ + v))]
  dsimp only [optCos]
  have h1 : |wrap θ| - |v| ≤ |wrap (θ + v)| := by
    have hlip := abs_wrap_lipschitz θ (θ + v)
    have heq : θ - (θ + v) = -v := by ring
    rw [heq, abs_neg] at hlip
    linarith [(abs_le.mp hlip).2]
  have h2 : max 0 (|wrap θ| - r) ≤ |wrap (θ + v)| :=
    max_le (abs_nonneg _) (by linarith)
  have h3 : |wrap (θ + v)| ≤ Real.pi := by
    have hm := wrap_mem_Ico (θ + v)
    exact abs_le.mpr ⟨hm.1, hm.2.le⟩
  have h0 : 0 ≤ max 0 (|wrap θ| - r) := le_max_left _ _
  exact Real.strictAntiOn_cos.antitoneOn ⟨h0, h2.trans h3⟩ ⟨abs_nonneg _, h3⟩ h2

private lemma exists_cos_add_eq_optCos {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
    ∃ v : ℝ, |v| ≤ r ∧ Real.cos (θ + v) = optCos r θ := by
  by_cases h1 : |wrap θ| ≤ r
  · refine ⟨-wrap θ, by rwa [abs_neg], ?_⟩
    have heq : θ + -wrap θ = (⌊(θ + Real.pi) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
      unfold wrap; ring
    rw [heq, show ((⌊(θ + Real.pi) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) =
        0 + ((⌊(θ + Real.pi) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi, Real.cos_zero]
    dsimp only [optCos]
    rw [max_eq_left (by linarith), Real.cos_zero]
  · push Not at h1
    by_cases hpos : 0 ≤ wrap θ
    · refine ⟨-r, by rw [abs_neg, abs_of_nonneg hr0], ?_⟩
      rw [← cos_wrap (θ + -r)]
      have hwrap_sub : wrap (θ + -r) = wrap θ - r := by
        have hm := wrap_mem_Ico θ
        have hgt : r < wrap θ := by rwa [abs_of_nonneg hpos] at h1
        have heq : θ + -r = (wrap θ - r) +
            ((⌊(θ + Real.pi) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
          unfold wrap; ring
        rw [heq, wrap_add_int_mul_two_pi, wrap_eq_self (by linarith) (by linarith)]
      have hgt : r < wrap θ := by rwa [abs_of_nonneg hpos] at h1
      rw [hwrap_sub]
      dsimp only [optCos]
      rw [abs_of_nonneg hpos, max_eq_right (by linarith)]
    · push Not at hpos
      refine ⟨r, by rw [abs_of_nonneg hr0], ?_⟩
      rw [← cos_wrap (θ + r)]
      have hlt : wrap θ < -r := by
        have := abs_of_neg hpos
        linarith
      have hwrap_add : wrap (θ + r) = wrap θ + r := by
        have hm := wrap_mem_Ico θ
        have heq : θ + r = (wrap θ + r) +
            ((⌊(θ + Real.pi) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
          unfold wrap; ring
        rw [heq, wrap_add_int_mul_two_pi, wrap_eq_self (by linarith) (by linarith)]
      rw [hwrap_add]
      dsimp only [optCos]
      rw [abs_of_neg hpos, max_eq_right (by linarith),
          show -wrap θ - r = -(wrap θ + r) by ring, Real.cos_neg]

private lemma integral_optCos {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    (∫ θ in (-Real.pi)..Real.pi, optCos r θ) = 2 * r + 2 * Real.sin r := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (optCos r) volume a b :=
    fun a b => (optCos_continuous r).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-Real.pi) (-r)) (hint (-r) Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-r) r) (hint r Real.pi)]
  have h1 : (∫ θ in (-Real.pi)..(-r), optCos r θ) = Real.sin r := by
    have hcongr : (∫ θ in (-Real.pi)..(-r), optCos r θ) =
        ∫ θ in (-Real.pi)..(-r), Real.cos (θ + r) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with θ hθ
      rw [Set.uIoc_of_le (by linarith)] at hθ
      dsimp only [optCos]
      have hlt : θ < Real.pi := by linarith [hθ.2, Real.pi_pos]
      rw [wrap_eq_self hθ.1.le hlt, abs_of_nonpos (by linarith [hθ.2]),
          max_eq_right (by linarith [hθ.2]),
          show -θ - r = -(θ + r) by ring, Real.cos_neg]
    rw [hcongr]
    have hd : ∀ θ ∈ Set.uIcc (-Real.pi) (-r),
        HasDerivAt (fun s : ℝ => Real.sin (s + r)) (Real.cos (θ + r)) θ := fun θ _ => by
      have hc := (Real.hasDerivAt_sin (θ + r)).comp θ ((hasDerivAt_id θ).add_const r)
      simpa only [mul_one, Function.comp_def, id_eq] using hc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)]
    rw [neg_add_cancel, Real.sin_zero,
        show -Real.pi + r = -(Real.pi - r) by ring, Real.sin_neg, Real.sin_pi_sub]
    ring
  have h2 : (∫ θ in (-r)..r, optCos r θ) = 2 * r := by
    have hcongr : (∫ θ in (-r)..r, optCos r θ) = ∫ _θ in (-r)..r, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with θ hθ
      rw [Set.uIoc_of_le (by linarith)] at hθ
      dsimp only [optCos]
      by_cases hlt : θ < Real.pi
      · have habs : |θ| ≤ r := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
        rw [wrap_eq_self (by linarith [hθ.1]) hlt, max_eq_left (by linarith), Real.cos_zero]
      · have hpi : θ = Real.pi := by linarith [hθ.2]
        subst hpi
        have hrp : r = Real.pi := by linarith [hθ.2]
        subst hrp
        have hw : |wrap Real.pi| = Real.pi := by
          have : wrap Real.pi = -Real.pi := by
            conv_lhs => rw [show Real.pi = -Real.pi + 2 * Real.pi by ring]
            rw [wrap_add_two_pi, wrap_eq_self le_rfl (by linarith [Real.pi_pos])]
          rw [this, abs_neg, abs_of_pos Real.pi_pos]
        rw [hw, sub_self, max_self, Real.cos_zero]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h3 : (∫ θ in r..Real.pi, optCos r θ) = Real.sin r := by
    have hcongr : (∫ θ in r..Real.pi, optCos r θ) = ∫ θ in r..Real.pi, Real.cos (θ - r) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with θ hθ
      rw [Set.uIoc_of_le hrpi] at hθ
      dsimp only [optCos]
      by_cases hlt : θ < Real.pi
      · rw [wrap_eq_self (by linarith [hθ.1]) hlt, abs_of_nonneg (by linarith [hθ.1]),
            max_eq_right (by linarith [hθ.1])]
      · have hpi : θ = Real.pi := by linarith [hθ.2]
        subst hpi
        have hw : |wrap Real.pi| = Real.pi := by
          have : wrap Real.pi = -Real.pi := by
            conv_lhs => rw [show Real.pi = -Real.pi + 2 * Real.pi by ring]
            rw [wrap_add_two_pi, wrap_eq_self le_rfl (by linarith [Real.pi_pos])]
          rw [this, abs_neg, abs_of_pos Real.pi_pos]
        rw [hw, max_eq_right (by linarith)]
    rw [hcongr]
    have hd : ∀ θ ∈ Set.uIcc r Real.pi,
        HasDerivAt (fun s : ℝ => Real.sin (s - r)) (Real.cos (θ - r)) θ := fun θ _ => by
      have hc := (Real.hasDerivAt_sin (θ - r)).comp θ ((hasDerivAt_id θ).sub_const r)
      simpa only [mul_one, Function.comp_def, id_eq] using hc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
    rw [sub_self, Real.sin_zero, Real.sin_pi_sub, sub_zero]
  rw [h1, h2, h3]
  ring

private lemma optCos_abs_le_one (r θ : ℝ) : |optCos r θ| ≤ 1 := Real.abs_cos_le_one _

private lemma periodic_integral_approx {r a b : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (hab : a ≤ b) :
    |(∫ u in a..b, optCos r u) - (b - a) * ((r + Real.sin r) / Real.pi)| ≤ 4 * Real.pi := by
  let avg : ℝ := (r + Real.sin r) / Real.pi
  have havg_le : |avg| ≤ 1 := by
    have h1 : |∫ θ in (-Real.pi)..Real.pi, optCos r θ| ≤ 2 * Real.pi := by
      calc
        |∫ θ in (-Real.pi)..Real.pi, optCos r θ|
          ≤ ∫ θ in (-Real.pi)..Real.pi, |optCos r θ| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
        _ ≤ ∫ _θ in (-Real.pi)..Real.pi, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
              ((optCos_continuous r).abs.intervalIntegrable _ _) intervalIntegrable_const
              (fun θ _ => optCos_abs_le_one r θ)
        _ = 2 * Real.pi := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [integral_optCos hr0 hrpi] at h1
    have havg_eq : avg = (2 * r + 2 * Real.sin r) / (2 * Real.pi) := by
      dsimp only [avg]; ring
    rw [havg_eq, abs_div, abs_of_pos two_pi_pos, div_le_one two_pi_pos]
    exact h1
  set m : ℕ := ⌊(b - a) / (2 * Real.pi)⌋₊
  have hm_le : (m : ℝ) * (2 * Real.pi) ≤ b - a := by
    have := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) two_pi_pos.le)
    exact (le_div_iff₀ two_pi_pos).mp this
  have hm_lt : b - a < ((m : ℝ) + 1) * (2 * Real.pi) := by
    have := Nat.lt_floor_add_one ((b - a) / (2 * Real.pi))
    exact (div_lt_iff₀ two_pi_pos).mp this
  have hint_full : (∫ u in a..(a + (m : ℝ) * (2 * Real.pi)), optCos r u) =
      (m : ℝ) * (2 * Real.pi) * avg := by
    induction m with
    | zero => simp
    | succ k ih =>
      have hstep : a + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (a + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [hstep, ← intervalIntegral.integral_add_adjacent_intervals
          ((optCos_continuous r).intervalIntegrable _ _)
          ((optCos_continuous r).intervalIntegrable _ _), ih]
      have hper := (optCos_periodic r).intervalIntegral_add_eq (a + (k : ℝ) * (2 * Real.pi)) (-Real.pi)
      have heq1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      rw [heq1, integral_optCos hr0 hrpi] at hper
      rw [hper]
      dsimp only [avg]
      push_cast
      field_simp [Real.pi_pos.ne']
  set c : ℝ := a + (m : ℝ) * (2 * Real.pi)
  have hcb : c ≤ b := by dsimp only [c]; linarith
  have hrem_lt : b - c ≤ 2 * Real.pi := by dsimp only [c]; linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((optCos_continuous r).intervalIntegrable a c)
      ((optCos_continuous r).intervalIntegrable c b), hint_full]
  have hdiff_eq : ((m : ℝ) * (2 * Real.pi) * avg + ∫ u in c..b, optCos r u) - (b - a) * avg =
      (∫ u in c..b, optCos r u) - (b - c) * avg := by
    dsimp only [c]; ring
  rw [hdiff_eq]
  have h1 : |∫ u in c..b, optCos r u| ≤ b - c := by
    calc
      |∫ u in c..b, optCos r u|
        ≤ ∫ u in c..b, |optCos r u| := intervalIntegral.abs_integral_le_integral_abs hcb
      _ ≤ ∫ _u in c..b, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hcb
            ((optCos_continuous r).abs.intervalIntegrable _ _) intervalIntegrable_const
            (fun u _ => optCos_abs_le_one r u)
      _ = b - c := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have h2 : |(b - c) * avg| ≤ b - c := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hcb)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hcb) havg_le
  exact (abs_sub _ _).trans (by linarith)

private lemma riemann_block_approx {r α : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    {K : ℕ} (hK : 1 ≤ K) {ψ : ℕ → ℝ} {s0 s_hi ηs : ℝ}
    (hs0 : 0 < s0) (_hηs : 0 ≤ ηs)
    (hstep : ∀ k < K, 0 ≤ ψ (k + 1) - ψ k ∧ ψ (k + 1) - ψ k ≤ s_hi ∧
      |(ψ (k + 1) - ψ k) - s0| ≤ ηs * s0) :
    |(∑ k ∈ Finset.range K, optCos r (ψ k - α)) -
      (K : ℝ) * ((r + Real.sin r) / Real.pi)| ≤
      (K : ℝ) * (s_hi * (1 + ηs) + 2 * ηs) + 4 * Real.pi / s0 := by
  let avg : ℝ := (r + Real.sin r) / Real.pi
  have havg_le : |avg| ≤ 1 := by
    have h1 : |∫ θ in (-Real.pi)..Real.pi, optCos r θ| ≤ 2 * Real.pi := by
      calc
        |∫ θ in (-Real.pi)..Real.pi, optCos r θ|
          ≤ ∫ θ in (-Real.pi)..Real.pi, |optCos r θ| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
        _ ≤ ∫ _θ in (-Real.pi)..Real.pi, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
              ((optCos_continuous r).abs.intervalIntegrable _ _) intervalIntegrable_const
              (fun θ _ => optCos_abs_le_one r θ)
        _ = 2 * Real.pi := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [integral_optCos hr0 hrpi] at h1
    have havg_eq : avg = (2 * r + 2 * Real.sin r) / (2 * Real.pi) := by
      dsimp only [avg]; ring
    rw [havg_eq, abs_div, abs_of_pos two_pi_pos, div_le_one two_pi_pos]
    exact h1
  have htele_int : (∑ k ∈ Finset.range K, ∫ u in (ψ k)..(ψ (k + 1)), optCos r (u - α)) =
      ∫ u in (ψ 0)..(ψ K), optCos r (u - α) := by
    have haux : ∀ m : ℕ, (∑ k ∈ Finset.range m, ∫ u in (ψ k)..(ψ (k + 1)), optCos r (u - α)) =
        ∫ u in (ψ 0)..(ψ m), optCos r (u - α) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals
          (((optCos_continuous r).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
          (((optCos_continuous r).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
    exact haux K
  have hriem : |(∑ k ∈ Finset.range K, (ψ (k + 1) - ψ k) * optCos r (ψ k - α)) -
      ∫ u in (ψ 0)..(ψ K), optCos r (u - α)| ≤
      s_hi * (ψ K - ψ 0) := by
    rw [← htele_int, ← Finset.sum_sub_distrib]
    have htele_len : (∑ k ∈ Finset.range K, (ψ (k + 1) - ψ k)) = ψ K - ψ 0 :=
      Finset.sum_range_sub ψ K
    rw [← htele_len, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hst := hstep k (Finset.mem_range.mp hk)
    have hconst : (ψ (k + 1) - ψ k) * optCos r (ψ k - α) =
        ∫ _u in (ψ k)..(ψ (k + 1)), optCos r (ψ k - α) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hint2 : IntervalIntegrable (fun u => optCos r (u - α)) volume (ψ k) (ψ (k + 1)) :=
      ((optCos_continuous r).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hint2]
    calc
      |∫ u in (ψ k)..(ψ (k + 1)), (optCos r (ψ k - α) - optCos r (u - α))|
        ≤ ∫ u in (ψ k)..(ψ (k + 1)), |optCos r (ψ k - α) - optCos r (u - α)| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith [hst.1])
      _ ≤ ∫ _u in (ψ k)..(ψ (k + 1)), s_hi := by
          refine intervalIntegral.integral_mono_on (by linarith [hst.1])
            ((continuous_const.sub ((optCos_continuous r).comp (continuous_id.sub continuous_const))).abs.intervalIntegrable _ _)
            intervalIntegrable_const fun u hu => ?_
          have hlip := optCos_lipschitz r (ψ k - α) (u - α)
          have heq : (ψ k - α) - (u - α) = ψ k - u := by ring
          rw [heq, abs_sub_comm (ψ k) u, abs_of_nonneg (sub_nonneg.mpr hu.1)] at hlip
          exact hlip.trans (by linarith [hu.2, hst.2.1])
      _ = s_hi * (ψ (k + 1) - ψ k) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hwt : |s0 * (∑ k ∈ Finset.range K, optCos r (ψ k - α)) -
      (∑ k ∈ Finset.range K, (ψ (k + 1) - ψ k) * optCos r (ψ k - α))| ≤
      (K : ℝ) * (ηs * s0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ k ∈ Finset.range K, |s0 * optCos r (ψ k - α) - (ψ (k + 1) - ψ k) * optCos r (ψ k - α)|
        ≤ ∑ _k ∈ Finset.range K, (ηs * s0) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hst := hstep k (Finset.mem_range.mp hk)
          rw [← sub_mul, abs_mul, abs_sub_comm]
          exact (mul_le_of_le_one_right (abs_nonneg _) (optCos_abs_le_one r _)).trans hst.2.2
      _ = (K : ℝ) * (ηs * s0) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  have hlen : |(ψ K - ψ 0) - (K : ℝ) * s0| ≤ (K : ℝ) * (ηs * s0) := by
    rw [← Finset.sum_range_sub ψ K,
        show (K : ℝ) * s0 = ∑ _k ∈ Finset.range K, s0 by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range],
        ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ k ∈ Finset.range K, |(ψ (k + 1) - ψ k) - s0|
        ≤ ∑ _k ∈ Finset.range K, (ηs * s0) :=
          Finset.sum_le_sum fun k hk => (hstep k (Finset.mem_range.mp hk)).2.2
      _ = (K : ℝ) * (ηs * s0) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  have hlen_nn : 0 ≤ ψ K - ψ 0 := by
    rw [← Finset.sum_range_sub ψ K]
    exact Finset.sum_nonneg fun k hk => (hstep k (Finset.mem_range.mp hk)).1
  have hper : |(∫ u in (ψ 0)..(ψ K), optCos r (u - α)) - (ψ K - ψ 0) * avg| ≤ 4 * Real.pi := by
    have hshift : (∫ u in (ψ 0)..(ψ K), optCos r (u - α)) =
        ∫ u in (ψ 0 - α)..(ψ K - α), optCos r u :=
      intervalIntegral.integral_comp_sub_right (optCos r) α
    rw [hshift]
    have hpa := periodic_integral_approx hr0 hrpi (by linarith : ψ 0 - α ≤ ψ K - α)
    have hsub : (ψ K - α) - (ψ 0 - α) = ψ K - ψ 0 := by ring
    rwa [hsub] at hpa
  have hlen_avg : |(ψ K - ψ 0) * avg - (K : ℝ) * s0 * avg| ≤ (K : ℝ) * (ηs * s0) := by
    rw [← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) havg_le).trans hlen
  have hriem2 : s_hi * (ψ K - ψ 0) ≤ (K : ℝ) * s_hi * (1 + ηs) * s0 := by
    have hle : ψ K - ψ 0 ≤ (K : ℝ) * (1 + ηs) * s0 := by
      linarith [(abs_le.mp hlen).2, show (K : ℝ) * s0 + (K : ℝ) * (ηs * s0) = (K : ℝ) * (1 + ηs) * s0 by ring]
    have hshi_nn : 0 ≤ s_hi := by
      have := hstep 0 (by omega)
      linarith [this.1, this.2.1]
    have h := mul_le_mul_of_nonneg_left hle hshi_nn
    linarith [show s_hi * ((K : ℝ) * (1 + ηs) * s0) = (K : ℝ) * s_hi * (1 + ηs) * s0 by ring]
  have hcomb : |s0 * ((∑ k ∈ Finset.range K, optCos r (ψ k - α)) - (K : ℝ) * avg)| ≤
      s0 * ((K : ℝ) * (s_hi * (1 + ηs) + 2 * ηs) + 4 * Real.pi / s0) := by
    have hrew : s0 * ((∑ k ∈ Finset.range K, optCos r (ψ k - α)) - (K : ℝ) * avg) =
        (s0 * (∑ k ∈ Finset.range K, optCos r (ψ k - α)) -
          ∑ k ∈ Finset.range K, (ψ (k + 1) - ψ k) * optCos r (ψ k - α)) +
        ((∑ k ∈ Finset.range K, (ψ (k + 1) - ψ k) * optCos r (ψ k - α)) -
          ∫ u in (ψ 0)..(ψ K), optCos r (u - α)) +
        ((∫ u in (ψ 0)..(ψ K), optCos r (u - α)) - (ψ K - ψ 0) * avg) +
        ((ψ K - ψ 0) * avg - (K : ℝ) * s0 * avg) := by ring
    rw [hrew]
    set d1 := s0 * (∑ k ∈ Finset.range K, optCos r (ψ k - α)) -
      ∑ k ∈ Finset.range K, (ψ (k + 1) - ψ k) * optCos r (ψ k - α)
    set d2 := (∑ k ∈ Finset.range K, (ψ (k + 1) - ψ k) * optCos r (ψ k - α)) -
      ∫ u in (ψ 0)..(ψ K), optCos r (u - α)
    set d3 := (∫ u in (ψ 0)..(ψ K), optCos r (u - α)) - (ψ K - ψ 0) * avg
    set d4 := (ψ K - ψ 0) * avg - (K : ℝ) * s0 * avg
    have htri : |d1 + d2 + d3 + d4| ≤ |d1| + |d2| + |d3| + |d4| :=
      (abs_add_le (d1 + d2 + d3) d4).trans
        (add_le_add ((abs_add_le (d1 + d2) d3).trans (add_le_add (abs_add_le d1 d2) le_rfl)) le_rfl)
    have hrhs : s0 * ((K : ℝ) * (s_hi * (1 + ηs) + 2 * ηs) + 4 * Real.pi / s0) =
        (K : ℝ) * (ηs * s0) + (K : ℝ) * s_hi * (1 + ηs) * s0 + 4 * Real.pi + (K : ℝ) * (ηs * s0) := by
      field_simp [hs0.ne']
      ring
    linarith
  rw [abs_mul, abs_of_pos hs0] at hcomb
  exact le_of_mul_le_mul_left hcomb hs0

private lemma exp_two_gt_two_pi : 2 * Real.pi < Real.exp 2 := by
  have hpi := Real.pi_lt_d4
  have he1 := Real.exp_one_gt_d9
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

private lemma log_two_pi_le_two : Real.log (2 * Real.pi) ≤ 2 := by
  have h := Real.log_le_log two_pi_pos exp_two_gt_two_pi.le
  rwa [Real.log_exp] at h

private lemma log_pi_ge_one : 1 ≤ Real.log Real.pi := by
  have h1 : Real.exp 1 < Real.pi := by linarith [Real.exp_one_lt_d9, Real.pi_gt_three]
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) h1.le

private lemma mbr01_step_psi {T n : ℕ} {ystar : ℕ → ℝ}
    (hT_pos : (0 : ℝ) < (T : ℝ)) (hT_gt_2pi : 2 * Real.pi < (T : ℝ))
    (hL100 : 100 ≤ Real.log (T : ℝ)) (hL_pos : 0 < Real.log (T : ℝ))
    (hlog_y_bounds : ∀ y : ℝ, (T : ℝ) ≤ y → y ≤ 2 * (T : ℝ) →
      Real.log (T : ℝ) - 2 ≤ Real.log (y / (2 * Real.pi)) ∧
      Real.log (y / (2 * Real.pi)) ≤ Real.log (T : ℝ) - 1)
    (hystar_mem : ∀ j < n, ystar j ∈ Set.Icc (T : ℝ) (2 * (T : ℝ)))
    (hystar_eq : ∀ j < n, Mfn (ystar j) = Mfn (T : ℝ) + (j : ℝ) + 1 / 2)
    (j : ℕ) (hj1 : j + 1 < n) :
    let ψ : ℕ → ℝ := fun k => 2 * ystar k * Real.log (T : ℝ) - 4 * Real.pi * (k : ℝ)
    ∃ ξ ∈ Set.Icc (T : ℝ) (2 * (T : ℝ)),
      ystar j ≤ ξ ∧ ξ ≤ ystar (j + 1) ∧
      ystar (j + 1) - ystar j = 2 * Real.pi / Real.log (ξ / (2 * Real.pi)) ∧
      ψ (j + 1) - ψ j = 4 * Real.pi * (Real.log (T : ℝ) / Real.log (ξ / (2 * Real.pi)) - 1) ∧
      4 * Real.pi / Real.log (T : ℝ) ≤ ψ (j + 1) - ψ j ∧
      ψ (j + 1) - ψ j ≤ 16 * Real.pi / Real.log (T : ℝ) := by
  intro ψ
  have hj : j < n := by omega
  have hm1 := hystar_mem j hj
  have hm2 := hystar_mem (j + 1) hj1
  have he1 := hystar_eq j hj
  have he2 := hystar_eq (j + 1) hj1
  have hMlt : Mfn (ystar j) < Mfn (ystar (j + 1)) := by push_cast at he2; linarith
  have hylt : ystar j < ystar (j + 1) := by
    by_contra hge
    push Not at hge
    have := (strictMonoOn_Mfn hT_gt_2pi).monotoneOn hm2 hm1 hge
    linarith
  have hMVT := exists_hasDerivAt_eq_slope Mfn Mderiv hylt
    ((continuousOn_Mfn hT_pos).mono (Set.Icc_subset_Icc hm1.1 hm2.2))
    (fun y hy => hasDerivAt_Mfn (lt_of_lt_of_le hT_pos (hm1.1.trans hy.1.le)))
  rcases hMVT with ⟨ξ, hξ, hslope⟩
  have hξ_mem : ξ ∈ Set.Icc (T : ℝ) (2 * (T : ℝ)) := ⟨hm1.1.trans hξ.1.le, hξ.2.le.trans hm2.2⟩
  have hMdiff1 : Mfn (ystar (j + 1)) - Mfn (ystar j) = 1 := by push_cast at he2; linarith
  rw [hMdiff1] at hslope
  have hlogξ := hlog_y_bounds ξ hξ_mem.1 hξ_mem.2
  have hlogξ_pos : 0 < Real.log (ξ / (2 * Real.pi)) := by linarith
  have hydiff : ystar (j + 1) - ystar j = 2 * Real.pi / Real.log (ξ / (2 * Real.pi)) := by
    have h1 : Mderiv ξ * (ystar (j + 1) - ystar j) = 1 :=
      (eq_div_iff (sub_ne_zero.mpr hylt.ne')).mp hslope
    dsimp only [Mderiv] at h1
    have h2 : Real.log (ξ / (2 * Real.pi)) * (ystar (j + 1) - ystar j) = 2 * Real.pi := by
      have := congrArg (· * (2 * Real.pi)) h1
      field_simp [two_pi_pos.ne'] at this
      linarith
    rw [eq_div_iff hlogξ_pos.ne']
    linarith
  have hψdiff : ψ (j + 1) - ψ j =
      4 * Real.pi * (Real.log (T : ℝ) / Real.log (ξ / (2 * Real.pi)) - 1) := by
    dsimp only [ψ]
    push_cast
    have h1 : 2 * ystar (j + 1) * Real.log (T : ℝ) - 4 * Real.pi * ((j : ℝ) + 1) -
        (2 * ystar j * Real.log (T : ℝ) - 4 * Real.pi * (j : ℝ)) =
        2 * (ystar (j + 1) - ystar j) * Real.log (T : ℝ) - 4 * Real.pi := by ring
    rw [h1, hydiff]
    ring
  have hfrac_lo : 1 / Real.log (T : ℝ) ≤ Real.log (T : ℝ) / Real.log (ξ / (2 * Real.pi)) - 1 := by
    have hnum : Real.log (T : ℝ) - Real.log (ξ / (2 * Real.pi)) ≥ 1 := by linarith [hlogξ.2]
    have hrew : Real.log (T : ℝ) / Real.log (ξ / (2 * Real.pi)) - 1 =
        (Real.log (T : ℝ) - Real.log (ξ / (2 * Real.pi))) / Real.log (ξ / (2 * Real.pi)) := by
      field_simp [hlogξ_pos.ne']
    rw [hrew, div_le_div_iff₀ hL_pos hlogξ_pos]
    nlinarith [hlogξ.2]
  have hfrac_hi : Real.log (T : ℝ) / Real.log (ξ / (2 * Real.pi)) - 1 ≤ 4 / Real.log (T : ℝ) := by
    have hrew : Real.log (T : ℝ) / Real.log (ξ / (2 * Real.pi)) - 1 =
        (Real.log (T : ℝ) - Real.log (ξ / (2 * Real.pi))) / Real.log (ξ / (2 * Real.pi)) := by
      field_simp [hlogξ_pos.ne']
    rw [hrew, div_le_div_iff₀ hlogξ_pos hL_pos]
    nlinarith [hlogξ.1]
  refine ⟨ξ, hξ_mem, hξ.1.le, hξ.2.le, hydiff, hψdiff, ?_, ?_⟩
  · rw [hψdiff]
    have h1 := mul_le_mul_of_nonneg_left hfrac_lo (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
    linarith [show 4 * Real.pi * (1 / Real.log (T : ℝ)) = 4 * Real.pi / Real.log (T : ℝ) by ring]
  · rw [hψdiff]
    have h1 := mul_le_mul_of_nonneg_left hfrac_hi (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
    linarith [show 4 * Real.pi * (4 / Real.log (T : ℝ)) = 16 * Real.pi / Real.log (T : ℝ) by ring]

private lemma mbr01_block {T n K B : ℕ} {ystar : ℕ → ℝ} {r α : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) (hK_pos : 1 ≤ K) (hB_def : B = (n - 1) / K)
    (hT_pos : (0 : ℝ) < (T : ℝ)) (hT_gt_2pi : 2 * Real.pi < (T : ℝ))
    (hL100 : 100 ≤ Real.log (T : ℝ)) (hL_pos : 0 < Real.log (T : ℝ))
    (hlog_y_bounds : ∀ y : ℝ, (T : ℝ) ≤ y → y ≤ 2 * (T : ℝ) →
      Real.log (T : ℝ) - 2 ≤ Real.log (y / (2 * Real.pi)) ∧
      Real.log (y / (2 * Real.pi)) ≤ Real.log (T : ℝ) - 1)
    (hystar_mem : ∀ j < n, ystar j ∈ Set.Icc (T : ℝ) (2 * (T : ℝ)))
    (hystar_eq : ∀ j < n, Mfn (ystar j) = Mfn (T : ℝ) + (j : ℝ) + 1 / 2)
    (b : ℕ) (hb : b < B) :
    let ψ : ℕ → ℝ := fun k => 2 * ystar k * Real.log (T : ℝ) - 4 * Real.pi * (k : ℝ)
    let avg : ℝ := (r + Real.sin r) / Real.pi
    let s_hi : ℝ := 16 * Real.pi / Real.log (T : ℝ)
    let ηs : ℝ := 32 * Real.pi * ((K : ℝ) + 1) / ((T : ℝ) * Real.log (T : ℝ))
    |(∑ k ∈ Finset.range K, optCos r (ψ (b * K + k) - α)) - (K : ℝ) * avg| ≤
      (K : ℝ) * (s_hi * (1 + ηs) + 2 * ηs) + Real.log (T : ℝ) := by
  intro ψ avg s_hi ηs
  have hηs_nn : 0 ≤ ηs := by dsimp only [ηs]; positivity
  have hstep_ψ := fun j hj1 => mbr01_step_psi hT_pos hT_gt_2pi hL100 hL_pos hlog_y_bounds hystar_mem hystar_eq j hj1
  have hbK_end : b * K + K < n := by
    have h1 : (b + 1) * K ≤ n - 1 := by
      have := Nat.div_mul_le_self (n - 1) K
      have : b + 1 ≤ B := hb
      rw [hB_def] at this
      nlinarith
    have hpos_bk : 1 ≤ (b + 1) * K := by nlinarith
    have heq : b * K + K = (b + 1) * K := by ring
    omega
  have hbK1 : b * K + 1 < n := by omega
  obtain ⟨ξ0, hξ0_mem, hξ0_lo, hξ0_hi, _, hψ0_eq, hψ0_lo, _⟩ := hstep_ψ (b * K) hbK1
  set s0 : ℝ := ψ (b * K + 1) - ψ (b * K)
  have hs0_lo : 4 * Real.pi / Real.log (T : ℝ) ≤ s0 := hψ0_lo
  have hs0_pos : 0 < s0 := lt_of_lt_of_le (by positivity) hs0_lo
  have hmono_y : ∀ a1 a2, a1 ≤ a2 → a2 < n → ystar a1 ≤ ystar a2 := by
    intro a1 a2 h12 ha2
    by_contra hlt
    push Not at hlt
    have hM := strictMonoOn_Mfn hT_gt_2pi (hystar_mem a2 ha2) (hystar_mem a1 (by omega)) hlt
    rw [hystar_eq a1 (by omega), hystar_eq a2 ha2] at hM
    have : (a1 : ℝ) ≤ (a2 : ℝ) := by exact_mod_cast h12
    linarith
  have hstep_b : ∀ k < K,
      0 ≤ ψ (b * K + (k + 1)) - ψ (b * K + k) ∧
      ψ (b * K + (k + 1)) - ψ (b * K + k) ≤ s_hi ∧
      |(ψ (b * K + (k + 1)) - ψ (b * K + k)) - s0| ≤ ηs * s0 := by
    intro k hk
    have hjk1 : b * K + k + 1 < n := by omega
    obtain ⟨ξk, hξk_mem, hξk_lo, hξk_hi, _, hψk_eq, hψk_lo, hψk_hi⟩ := hstep_ψ (b * K + k) hjk1
    have hidx : b * K + (k + 1) = b * K + k + 1 := by omega
    rw [hidx]
    refine ⟨le_trans (by positivity) hψk_lo, hψk_hi, ?_⟩
    have hystar_step : ∀ m < K, ystar (b * K + m + 1) - ystar (b * K + m) ≤
        4 * Real.pi / Real.log (T : ℝ) := by
      intro m hm
      obtain ⟨ξm, hξm_mem, _, _, hyd, _, _, _⟩ := hstep_ψ (b * K + m) (by omega)
      rw [hyd]
      have hl := (hlog_y_bounds ξm hξm_mem.1 hξm_mem.2).1
      rw [div_le_div_iff₀ (by linarith) hL_pos]
      nlinarith [Real.pi_pos]
    have hystar_diff : ∀ m ≤ K, ystar (b * K + m) - ystar (b * K) ≤
        (m : ℝ) * (4 * Real.pi / Real.log (T : ℝ)) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m' ih =>
        have h1 := ih (by omega)
        have h2 := hystar_step m' (by omega)
        push_cast
        have heq : b * K + (m' + 1) = b * K + m' + 1 := by omega
        rw [heq]
        linarith
    have hξ_dist : |ξk - ξ0| ≤ ((K : ℝ) + 1) * (4 * Real.pi / Real.log (T : ℝ)) := by
      have hlo0 : ystar (b * K) ≤ ξ0 := hξ0_lo
      have hhi0 : ξ0 ≤ ystar (b * K + K) := hξ0_hi.trans (hmono_y _ _ (by omega) hbK_end)
      have hlok : ystar (b * K) ≤ ξk := (hmono_y _ _ (by omega) (by omega)).trans hξk_lo
      have hhik : ξk ≤ ystar (b * K + K) := hξk_hi.trans (hmono_y _ _ (by omega) hbK_end)
      have hd := hystar_diff K le_rfl
      rw [abs_le]
      constructor <;> linarith [show (0 : ℝ) ≤ 4 * Real.pi / Real.log (T : ℝ) by positivity]
    have hlog_diff : |Real.log (ξk / (2 * Real.pi)) - Real.log (ξ0 / (2 * Real.pi))| ≤
        |ξk - ξ0| / (T : ℝ) := by
      have h1 : Real.log (ξk / (2 * Real.pi)) - Real.log (ξ0 / (2 * Real.pi)) =
          Real.log ξk - Real.log ξ0 := by
        rw [Real.log_div (by linarith [hξk_mem.1]) two_pi_pos.ne',
            Real.log_div (by linarith [hξ0_mem.1]) two_pi_pos.ne']
        ring
      rw [h1]
      by_cases hle : ξ0 ≤ ξk
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith [hξ0_mem.1]) hle)),
            abs_of_nonneg (sub_nonneg.mpr hle)]
        rw [← Real.log_div (by linarith [hξk_mem.1]) (by linarith [hξ0_mem.1])]
        have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith [hξk_mem.1] : 0 < ξk) (by linarith [hξ0_mem.1] : 0 < ξ0))
        have h3 : ξk / ξ0 - 1 = (ξk - ξ0) / ξ0 := by field_simp [show ξ0 ≠ 0 by linarith [hξ0_mem.1]]
        rw [h3] at h2
        exact h2.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hT_pos hξ0_mem.1)
      · push Not at hle
        rw [abs_sub_comm (Real.log ξk), abs_sub_comm ξk,
            abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith [hξk_mem.1]) hle.le)),
            abs_of_nonneg (sub_nonneg.mpr hle.le)]
        rw [← Real.log_div (by linarith [hξ0_mem.1]) (by linarith [hξk_mem.1])]
        have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith [hξ0_mem.1] : 0 < ξ0) (by linarith [hξk_mem.1] : 0 < ξk))
        have h3 : ξ0 / ξk - 1 = (ξ0 - ξk) / ξk := by field_simp [show ξk ≠ 0 by linarith [hξk_mem.1]]
        rw [h3] at h2
        exact h2.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hle.le) hT_pos hξk_mem.1)
    have hl0 := (hlog_y_bounds ξ0 hξ0_mem.1 hξ0_mem.2).1
    have hlk := (hlog_y_bounds ξk hξk_mem.1 hξk_mem.2).1
    have hl0_pos : 0 < Real.log (ξ0 / (2 * Real.pi)) := by linarith
    have hlk_pos : 0 < Real.log (ξk / (2 * Real.pi)) := by linarith
    have hψ_sub : |(ψ (b * K + k + 1) - ψ (b * K + k)) - s0| =
        4 * Real.pi * Real.log (T : ℝ) *
          |Real.log (ξk / (2 * Real.pi)) - Real.log (ξ0 / (2 * Real.pi))| /
          (Real.log (ξk / (2 * Real.pi)) * Real.log (ξ0 / (2 * Real.pi))) := by
      rw [hψ0_eq]
      change |(fun k => 2 * ystar k * Real.log (T : ℝ) - 4 * Real.pi * (k : ℝ)) (b * K + k + 1) -
          (fun k => 2 * ystar k * Real.log (T : ℝ) - 4 * Real.pi * (k : ℝ)) (b * K + k) -
          4 * Real.pi * (Real.log (T : ℝ) / Real.log (ξ0 / (2 * Real.pi)) - 1)| = _
      rw [hψk_eq]
      have hrew : 4 * Real.pi * (Real.log (T : ℝ) / Real.log (ξk / (2 * Real.pi)) - 1) -
          4 * Real.pi * (Real.log (T : ℝ) / Real.log (ξ0 / (2 * Real.pi)) - 1) =
          -(4 * Real.pi * Real.log (T : ℝ) *
            (Real.log (ξk / (2 * Real.pi)) - Real.log (ξ0 / (2 * Real.pi))) /
            (Real.log (ξk / (2 * Real.pi)) * Real.log (ξ0 / (2 * Real.pi)))) := by
        set ak := Real.log (ξk / (2 * Real.pi))
        set a0 := Real.log (ξ0 / (2 * Real.pi))
        field_simp [hlk_pos.ne', hl0_pos.ne']
        ring
      rw [hrew, abs_neg, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi * Real.log (T : ℝ)),
          abs_of_pos (mul_pos hlk_pos hl0_pos)]
    rw [hψ_sub]
    have hprod_ge : (Real.log (T : ℝ)) ^ 2 / 4 ≤
        Real.log (ξk / (2 * Real.pi)) * Real.log (ξ0 / (2 * Real.pi)) := by
      have h1 : Real.log (T : ℝ) / 2 ≤ Real.log (ξk / (2 * Real.pi)) := by linarith
      have h2 : Real.log (T : ℝ) / 2 ≤ Real.log (ξ0 / (2 * Real.pi)) := by linarith
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith [show (Real.log (T : ℝ) / 2) * (Real.log (T : ℝ) / 2) = (Real.log (T : ℝ)) ^ 2 / 4 by ring]
    have hbound1 : 4 * Real.pi * Real.log (T : ℝ) *
        |Real.log (ξk / (2 * Real.pi)) - Real.log (ξ0 / (2 * Real.pi))| /
        (Real.log (ξk / (2 * Real.pi)) * Real.log (ξ0 / (2 * Real.pi))) ≤
        16 * Real.pi * (|ξk - ξ0| / (T : ℝ)) / Real.log (T : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hlk_pos hl0_pos) hL_pos]
      have h1 := mul_le_mul_of_nonneg_left hlog_diff (by positivity : 0 ≤ 4 * Real.pi * Real.log (T : ℝ))
      have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
      have h3 := mul_le_mul_of_nonneg_left hprod_ge (by positivity : 0 ≤ 16 * Real.pi * (|ξk - ξ0| / (T : ℝ)))
      linarith [show 4 * Real.pi * Real.log (T : ℝ) * (|ξk - ξ0| / (T : ℝ)) * Real.log (T : ℝ) =
        16 * Real.pi * (|ξk - ξ0| / (T : ℝ)) * ((Real.log (T : ℝ)) ^ 2 / 4) by ring]
    have hbound2 : 16 * Real.pi * (|ξk - ξ0| / (T : ℝ)) / Real.log (T : ℝ) ≤
        64 * Real.pi ^ 2 * ((K : ℝ) + 1) / ((T : ℝ) * (Real.log (T : ℝ)) ^ 2) := by
      have h1 := div_le_div_of_nonneg_right hξ_dist hT_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 * Real.pi)
      have h3 := div_le_div_of_nonneg_right h2 hL_pos.le
      refine h3.trans_eq ?_
      field_simp [hT_pos.ne', hL_pos.ne']
      ring
    have hbound3 : 64 * Real.pi ^ 2 * ((K : ℝ) + 1) / ((T : ℝ) * (Real.log (T : ℝ)) ^ 2) ≤
        ηs * s0 := by
      have h1 := mul_le_mul_of_nonneg_left hs0_lo hηs_nn
      refine le_trans ?_ h1
      dsimp only [ηs]
      have heq : 32 * Real.pi * ((K : ℝ) + 1) / ((T : ℝ) * Real.log (T : ℝ)) *
          (4 * Real.pi / Real.log (T : ℝ)) =
          128 * Real.pi ^ 2 * ((K : ℝ) + 1) / ((T : ℝ) * (Real.log (T : ℝ)) ^ 2) := by
        field_simp [hT_pos.ne', hL_pos.ne']
        ring
      rw [heq]
      have hpos64 : 0 ≤ 64 * Real.pi ^ 2 * ((K : ℝ) + 1) / ((T : ℝ) * (Real.log (T : ℝ)) ^ 2) := by positivity
      have hdbl : 128 * Real.pi ^ 2 * ((K : ℝ) + 1) / ((T : ℝ) * (Real.log (T : ℝ)) ^ 2) =
          2 * (64 * Real.pi ^ 2 * ((K : ℝ) + 1) / ((T : ℝ) * (Real.log (T : ℝ)) ^ 2)) := by ring
      linarith
    exact hbound1.trans (hbound2.trans hbound3)
  have hrb := riemann_block_approx (α := α) (ψ := fun k => ψ (b * K + k)) hr0 hrpi hK_pos hs0_pos hηs_nn hstep_b
  have h4pi : 4 * Real.pi / s0 ≤ Real.log (T : ℝ) := by
    rw [div_le_iff₀ hs0_pos]
    have := mul_le_mul_of_nonneg_right hs0_lo hL_pos.le
    field_simp [hL_pos.ne'] at this
    linarith
  exact hrb.trans (by linarith)

private lemma mbr01_global_err {ε L_req : ℝ} {T n K B : ℕ}
    (hε : 0 < ε) (_hL_req_ε : 10000 / ε ≤ L_req) (hT_exp : Real.exp L_req ≤ (T : ℝ))
    (hT_ge100 : (100 : ℝ) ≤ (T : ℝ)) (hT_pos : (0 : ℝ) < (T : ℝ))
    (hL100 : 100 ≤ Real.log (T : ℝ)) (hL_pos : 0 < Real.log (T : ℝ))
    (hL_ε : 10000 / ε ≤ Real.log (T : ℝ)) (hsqrtT_ge : 10000 / ε ≤ Real.sqrt (T : ℝ))
    (hn_ge : (T : ℝ) * Real.log (T : ℝ) / (8 * Real.pi) ≤ (n : ℝ)) (hn_pos : 0 < n)
    (hK_pos : 1 ≤ K) (hK_le : (K : ℝ) ≤ Real.sqrt (T : ℝ) + 1) (hK_ge : Real.sqrt (T : ℝ) ≤ (K : ℝ))
    (hBK_le : B * K ≤ n) (htail_le : n - B * K ≤ K) :
    let s_hi : ℝ := 16 * Real.pi / Real.log (T : ℝ)
    let ηs : ℝ := 32 * Real.pi * ((K : ℝ) + 1) / ((T : ℝ) * Real.log (T : ℝ))
    (B : ℝ) * ((K : ℝ) * (s_hi * (1 + ηs) + 2 * ηs) + Real.log (T : ℝ)) +
      2 * ((n - B * K : ℕ) : ℝ) ≤ (ε / 4) * (n : ℝ) := by
  intro s_hi ηs
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hBK_r : (B : ℝ) * (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hBK_le
  have hηs_le1 : ηs ≤ 1 := by
    dsimp only [ηs]
    rw [div_le_one (by positivity)]
    have hsq : Real.sqrt (T : ℝ) ≤ (T : ℝ) / 10 := by
      have h1 : (10 : ℝ) ≤ Real.sqrt (T : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
        exact Real.sqrt_le_sqrt (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (T : ℝ))
      rw [Real.mul_self_sqrt hT_pos.le] at h2
      linarith
    have hK_bd : (K : ℝ) + 1 ≤ (T : ℝ) / 10 + 2 := by linarith
    have h1 : 32 * Real.pi * ((K : ℝ) + 1) ≤ 128 * ((T : ℝ) / 10 + 2) := by
      have hpi : 32 * Real.pi ≤ 128 := by linarith [Real.pi_lt_four]
      exact mul_le_mul hpi hK_bd (by positivity) (by norm_num)
    have h2 : 128 * ((T : ℝ) / 10 + 2) ≤ (T : ℝ) * 100 := by linarith
    have h3 : (T : ℝ) * 100 ≤ (T : ℝ) * Real.log (T : ℝ) :=
      mul_le_mul_of_nonneg_left hL100 hT_pos.le
    linarith
  have hs_hi_le : s_hi * (1 + ηs) ≤ ε / 16 := by
    have h1 : s_hi * (1 + ηs) ≤ 2 * s_hi := by
      have : 0 ≤ s_hi := by dsimp only [s_hi]; positivity
      nlinarith
    have h2 : 2 * s_hi ≤ ε / 16 := by
      dsimp only [s_hi]
      have hmul := mul_le_mul_of_nonneg_left hL_ε hε.le
      have heq : ε * (10000 / ε) = 10000 := by field_simp [hε.ne']
      rw [show 2 * (16 * Real.pi / Real.log (T : ℝ)) = 32 * Real.pi / Real.log (T : ℝ) by ring,
          div_le_iff₀ hL_pos]
      have hpi : 32 * Real.pi ≤ 128 := by linarith [Real.pi_lt_four]
      linarith
    exact h1.trans h2
  have h2ηs_le : 2 * ηs ≤ ε / 16 := by
    dsimp only [ηs]
    have hK2 : (K : ℝ) + 1 ≤ 2 * Real.sqrt (T : ℝ) := by
      have h1 : (2 : ℝ) ≤ Real.sqrt (T : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have h1 : 2 * (32 * Real.pi * ((K : ℝ) + 1) / ((T : ℝ) * Real.log (T : ℝ))) ≤
        128 * Real.pi / Real.sqrt (T : ℝ) := by
      rw [show 2 * (32 * Real.pi * ((K : ℝ) + 1) / ((T : ℝ) * Real.log (T : ℝ))) =
          (64 * Real.pi * ((K : ℝ) + 1)) / ((T : ℝ) * Real.log (T : ℝ)) by ring,
          div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hT_pos)]
      have hsq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
      have h2 : 64 * Real.pi * ((K : ℝ) + 1) * Real.sqrt (T : ℝ) ≤ 128 * Real.pi * (T : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hK2 (Real.sqrt_nonneg (T : ℝ))
        have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 64 * Real.pi)
        have hcalc : 64 * Real.pi * (2 * Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) = 128 * Real.pi * (T : ℝ) := by
          calc
            64 * Real.pi * (2 * Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ))
              = 128 * Real.pi * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by ring
            _ = 128 * Real.pi * (T : ℝ) := by rw [hsq]
        linarith
      have h3 : 128 * Real.pi * (T : ℝ) ≤ 128 * Real.pi * ((T : ℝ) * Real.log (T : ℝ)) := by
        have htl : (T : ℝ) ≤ (T : ℝ) * Real.log (T : ℝ) :=
          le_mul_of_one_le_right hT_pos.le (by linarith)
        exact mul_le_mul_of_nonneg_left htl (by positivity)
      linarith
    have h2 : 128 * Real.pi / Real.sqrt (T : ℝ) ≤ ε / 16 := by
      have hmul := mul_le_mul_of_nonneg_left hsqrtT_ge hε.le
      have heq : ε * (10000 / ε) = 10000 := by field_simp [hε.ne']
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hT_pos)]
      have hpi : 128 * Real.pi ≤ 512 := by linarith [Real.pi_lt_four]
      linarith
    exact h1.trans h2
  have hB_log_le : (B : ℝ) * Real.log (T : ℝ) ≤ (ε / 16) * (n : ℝ) := by
    have hB_le : (B : ℝ) ≤ (n : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ))]; exact hBK_r
    set s : ℝ := Real.sqrt (Real.sqrt (T : ℝ))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hT_pos)
    have hs2 : s ^ 2 = Real.sqrt (T : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hs4 : s ^ 4 = (T : ℝ) := by
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2, Real.sq_sqrt hT_pos.le]
    have hlog_le_4s : Real.log (T : ℝ) ≤ 4 * s := by
      rw [← hs4, Real.log_pow]
      have := Real.log_le_sub_one_of_pos hs_pos
      push_cast; linarith
    have hs_ge : 64 / ε ≤ s := by
      have h1 : Real.exp (L_req / 4) ≤ s := by
        have h4 : (Real.exp (L_req / 4)) ^ 4 = Real.exp L_req := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hs_pos.le ?_
        rw [h4, hs4]; exact hT_exp
      have h2 : L_req / 4 ≤ Real.exp (L_req / 4) := by linarith [Real.add_one_le_exp (L_req / 4)]
      have h3 : (64 : ℝ) / ε ≤ 2500 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
      have h4 : (10000 / ε) / 4 = 2500 / ε := by ring
      linarith [_hL_req_ε]
    have hlog_div_K : Real.log (T : ℝ) / (K : ℝ) ≤ ε / 16 := by
      have h1 : Real.log (T : ℝ) / (K : ℝ) ≤ (4 * s) / (s ^ 2) := by
        rw [hs2]
        exact div_le_div₀ (by positivity) hlog_le_4s (Real.sqrt_pos.mpr hT_pos) hK_ge
      have h2 : (4 * s) / (s ^ 2) = 4 / s := by field_simp [hs_pos.ne']
      rw [h2] at h1
      have h3 : 4 / s ≤ ε / 16 := by
        rw [div_le_iff₀ hs_pos]
        have hmul := mul_le_mul_of_nonneg_left hs_ge hε.le
        have heq : ε * (64 / ε) = 64 := by field_simp [hε.ne']
        linarith
      exact h1.trans h3
    have hmul := mul_le_mul_of_nonneg_right hB_le hL_pos.le
    have hrew : (n : ℝ) / (K : ℝ) * Real.log (T : ℝ) = (Real.log (T : ℝ) / (K : ℝ)) * (n : ℝ) := by ring
    rw [hrew] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right hlog_div_K hn_pos_r.le)
  have htail_err : 2 * ((n - B * K : ℕ) : ℝ) ≤ (ε / 16) * (n : ℝ) := by
    have h1 : ((n - B * K : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast htail_le
    have hK2 : (K : ℝ) ≤ 2 * Real.sqrt (T : ℝ) := by
      have h2 : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have h2 : 4 * Real.sqrt (T : ℝ) ≤ (ε / 16) * (n : ℝ) := by
      have hsq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
      have hmul := mul_le_mul_of_nonneg_left hsqrtT_ge hε.le
      have heq : ε * (10000 / ε) = 10000 := by field_simp [hε.ne']
      have hn_lo : 3 * (T : ℝ) ≤ (n : ℝ) := by
        have : 3 ≤ Real.log (T : ℝ) / (8 * Real.pi) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [Real.pi_lt_four]
        have h3 := mul_le_mul_of_nonneg_left this hT_pos.le
        linarith [show (T : ℝ) * (Real.log (T : ℝ) / (8 * Real.pi)) =
          (T : ℝ) * Real.log (T : ℝ) / (8 * Real.pi) by ring]
      have h10000 : 10000 ≤ ε * Real.sqrt (T : ℝ) := by linarith
      have hm := mul_le_mul_of_nonneg_right h10000 (Real.sqrt_nonneg (T : ℝ))
      rw [mul_assoc, hsq] at hm
      have hm2 : 3 * (ε * (T : ℝ)) ≤ ε * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hn_lo hε.le
        linarith
      linarith
    linarith
  have hblk_tot : (B : ℝ) * ((K : ℝ) * (s_hi * (1 + ηs) + 2 * ηs) + Real.log (T : ℝ)) ≤
      (3 * ε / 16) * (n : ℝ) := by
    have h1 : (B : ℝ) * (K : ℝ) * (s_hi * (1 + ηs) + 2 * ηs) ≤ (n : ℝ) * (ε / 8) := by
      have hs : s_hi * (1 + ηs) + 2 * ηs ≤ ε / 8 := by linarith
      have hnn : 0 ≤ s_hi * (1 + ηs) + 2 * ηs := by
        have : 0 ≤ s_hi := by dsimp only [s_hi]; positivity
        positivity
      exact (mul_le_mul_of_nonneg_right hBK_r hnn).trans
        (mul_le_mul_of_nonneg_left hs hn_pos_r.le)
    linarith
  linarith

private lemma mbr01_global {ε L_req : ℝ} {T n : ℕ} {ystar : ℕ → ℝ}
    (hε : 0 < ε) (_hL_req_ε : 10000 / ε ≤ L_req) (hT_exp : Real.exp L_req ≤ (T : ℝ))
    (hT_ge100 : (100 : ℝ) ≤ (T : ℝ)) (hT_pos : (0 : ℝ) < (T : ℝ)) (hT_gt_2pi : 2 * Real.pi < (T : ℝ))
    (hL100 : 100 ≤ Real.log (T : ℝ)) (hL_pos : 0 < Real.log (T : ℝ))
    (hL_ε : 10000 / ε ≤ Real.log (T : ℝ)) (hsqrtT_ge : 10000 / ε ≤ Real.sqrt (T : ℝ))
    (hlog_y_bounds : ∀ y : ℝ, (T : ℝ) ≤ y → y ≤ 2 * (T : ℝ) →
      Real.log (T : ℝ) - 2 ≤ Real.log (y / (2 * Real.pi)) ∧
      Real.log (y / (2 * Real.pi)) ≤ Real.log (T : ℝ) - 1)
    (hn_ge : (T : ℝ) * Real.log (T : ℝ) / (8 * Real.pi) ≤ (n : ℝ)) (hn_pos : 0 < n)
    (hystar_mem : ∀ j < n, ystar j ∈ Set.Icc (T : ℝ) (2 * (T : ℝ)))
    (hystar_eq : ∀ j < n, Mfn (ystar j) = Mfn (T : ℝ) + (j : ℝ) + 1 / 2)
    (r α : ℝ) (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    let ψ : ℕ → ℝ := fun k => 2 * ystar k * Real.log (T : ℝ) - 4 * Real.pi * (k : ℝ)
    |(∑ j : Fin n, optCos r (ψ j.val - α)) / (n : ℝ) - (r + Real.sin r) / Real.pi| ≤ ε / 4 := by
  intro ψ
  let avg : ℝ := (r + Real.sin r) / Real.pi
  have havg_le : |avg| ≤ 1 := by
    have h1 : |∫ θ in (-Real.pi)..Real.pi, optCos r θ| ≤ 2 * Real.pi := by
      calc
        |∫ θ in (-Real.pi)..Real.pi, optCos r θ|
          ≤ ∫ θ in (-Real.pi)..Real.pi, |optCos r θ| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
        _ ≤ ∫ _θ in (-Real.pi)..Real.pi, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
              ((optCos_continuous r).abs.intervalIntegrable _ _) intervalIntegrable_const
              (fun θ _ => optCos_abs_le_one r θ)
        _ = 2 * Real.pi := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [integral_optCos hr0 hrpi] at h1
    have havg_eq : avg = (2 * r + 2 * Real.sin r) / (2 * Real.pi) := by
      dsimp only [avg]; ring
    rw [havg_eq, abs_div, abs_of_pos two_pi_pos, div_le_one two_pi_pos]
    exact h1
  let K : ℕ := Nat.sqrt T + 1
  have hK_pos : 1 ≤ K := by omega
  have hK_le : (K : ℝ) ≤ Real.sqrt (T : ℝ) + 1 := by
    have h1 : (Nat.sqrt T : ℝ) ≤ Real.sqrt (T : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt T))]
      exact Real.sqrt_le_sqrt (by rw [sq]; exact_mod_cast Nat.sqrt_le T)
    dsimp only [K]; push_cast; linarith
  have hK_ge : Real.sqrt (T : ℝ) ≤ (K : ℝ) := by
    have h1 : (T : ℝ) < ((Nat.sqrt T + 1 : ℕ) : ℝ) ^ 2 := by
      have := Nat.lt_succ_sqrt T
      exact_mod_cast (show T < (Nat.sqrt T + 1) ^ 2 by nlinarith)
    have h2 := Real.sqrt_le_sqrt h1.le
    rw [Real.sqrt_sq (Nat.cast_nonneg _)] at h2
    exact h2
  let B : ℕ := (n - 1) / K
  let s_hi : ℝ := 16 * Real.pi / Real.log (T : ℝ)
  let ηs : ℝ := 32 * Real.pi * ((K : ℝ) + 1) / ((T : ℝ) * Real.log (T : ℝ))
  have hblk : ∀ b < B,
      |(∑ k ∈ Finset.range K, optCos r (ψ (b * K + k) - α)) - (K : ℝ) * avg| ≤
        (K : ℝ) * (s_hi * (1 + ηs) + 2 * ηs) + Real.log (T : ℝ) :=
    fun b hb => mbr01_block hr0 hrpi hK_pos rfl hT_pos hT_gt_2pi hL100 hL_pos
      hlog_y_bounds hystar_mem hystar_eq b hb
  have hBK_le : B * K ≤ n := by
    have h1 : B * K ≤ n - 1 := Nat.div_mul_le_self (n - 1) K
    omega
  have htail_le : n - B * K ≤ K := by
    have h1 : n - 1 < B * K + K := by
      dsimp only [B]
      have := Nat.lt_div_mul_add (a := n - 1) (b := K) (by omega)
      linarith
    omega
  have hsum_split : (∑ j : Fin n, optCos r (ψ j.val - α)) =
      (∑ b ∈ Finset.range B, ∑ k ∈ Finset.range K, optCos r (ψ (b * K + k) - α)) +
      ∑ j ∈ Finset.Ico (B * K) n, optCos r (ψ j - α) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => optCos r (ψ j - α))]
    have h1 : (∑ j ∈ Finset.range n, optCos r (ψ j - α)) =
        (∑ j ∈ Finset.range (B * K), optCos r (ψ j - α)) +
        ∑ j ∈ Finset.Ico (B * K) n, optCos r (ψ j - α) := by
      rw [← Finset.sum_range_add_sum_Ico _ hBK_le]
    rw [h1]
    congr 1
    clear h1
    induction B with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, show (m + 1) * K = m * K + K by ring,
          Finset.sum_range_add]
  have hfull_err : |(∑ j : Fin n, optCos r (ψ j.val - α)) - (n : ℝ) * avg| ≤
      (B : ℝ) * ((K : ℝ) * (s_hi * (1 + ηs) + 2 * ηs) + Real.log (T : ℝ)) +
      2 * ((n - B * K : ℕ) : ℝ) := by
    rw [hsum_split]
    have hn_split : (n : ℝ) * avg =
        (∑ _b ∈ Finset.range B, (K : ℝ) * avg) + ((n - B * K : ℕ) : ℝ) * avg := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range,
          show ((n - B * K : ℕ) : ℝ) = (n : ℝ) - (B : ℝ) * (K : ℝ) by
            rw [Nat.cast_sub hBK_le, Nat.cast_mul]]
      ring
    rw [hn_split]
    have hrew : ((∑ b ∈ Finset.range B, ∑ k ∈ Finset.range K, optCos r (ψ (b * K + k) - α)) +
          ∑ j ∈ Finset.Ico (B * K) n, optCos r (ψ j - α)) -
        ((∑ _b ∈ Finset.range B, (K : ℝ) * avg) + ((n - B * K : ℕ) : ℝ) * avg) =
        (∑ b ∈ Finset.range B, ((∑ k ∈ Finset.range K, optCos r (ψ (b * K + k) - α)) - (K : ℝ) * avg)) +
        ((∑ j ∈ Finset.Ico (B * K) n, optCos r (ψ j - α)) - ((n - B * K : ℕ) : ℝ) * avg) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hrew]
    have h1 : |∑ b ∈ Finset.range B, ((∑ k ∈ Finset.range K, optCos r (ψ (b * K + k) - α)) - (K : ℝ) * avg)| ≤
        (B : ℝ) * ((K : ℝ) * (s_hi * (1 + ηs) + 2 * ηs) + Real.log (T : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ b ∈ Finset.range B, |(∑ k ∈ Finset.range K, optCos r (ψ (b * K + k) - α)) - (K : ℝ) * avg|
          ≤ ∑ _b ∈ Finset.range B, ((K : ℝ) * (s_hi * (1 + ηs) + 2 * ηs) + Real.log (T : ℝ)) :=
            Finset.sum_le_sum fun b hb => hblk b (Finset.mem_range.mp hb)
        _ = (B : ℝ) * ((K : ℝ) * (s_hi * (1 + ηs) + 2 * ηs) + Real.log (T : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    have h2 : |(∑ j ∈ Finset.Ico (B * K) n, optCos r (ψ j - α)) - ((n - B * K : ℕ) : ℝ) * avg| ≤
        2 * ((n - B * K : ℕ) : ℝ) := by
      have ha1 : |∑ j ∈ Finset.Ico (B * K) n, optCos r (ψ j - α)| ≤ ((n - B * K : ℕ) : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ j ∈ Finset.Ico (B * K) n, |optCos r (ψ j - α)|
            ≤ ∑ _j ∈ Finset.Ico (B * K) n, (1 : ℝ) := Finset.sum_le_sum fun j _ => optCos_abs_le_one r _
          _ = ((n - B * K : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
      have ha2 : |((n - B * K : ℕ) : ℝ) * avg| ≤ ((n - B * K : ℕ) : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) havg_le
      exact (abs_sub _ _).trans (by linarith)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hdiv_rew : (∑ j : Fin n, optCos r (ψ j.val - α)) / (n : ℝ) - avg =
      ((∑ j : Fin n, optCos r (ψ j.val - α)) - (n : ℝ) * avg) / (n : ℝ) := by
    field_simp [hn_pos_r.ne']
  rw [hdiv_rew, abs_div, abs_of_pos hn_pos_r, div_le_iff₀ hn_pos_r]
  exact hfull_err.trans (mbr01_global_err hε _hL_req_ε hT_exp hT_ge100 hT_pos hL100 hL_pos hL_ε
    hsqrtT_ge hn_ge hn_pos hK_pos hK_le hK_ge hBK_le htail_le)

private lemma mbr01_upper {δ ε : ℝ} {T n : ℕ} {ystar : ℕ → ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hε : 0 < ε)
    (hT_pos : (0 : ℝ) < (T : ℝ)) (hL100 : 100 ≤ Real.log (T : ℝ)) (hL_pos : 0 < Real.log (T : ℝ))
    (hL_δ : 8 / (1 - 4 * δ) ≤ Real.log (T : ℝ)) (hL_ε : 10000 / ε ≤ Real.log (T : ℝ))
    (hlog_y_bounds : ∀ y : ℝ, (T : ℝ) ≤ y → y ≤ 2 * (T : ℝ) →
      Real.log (T : ℝ) - 2 ≤ Real.log (y / (2 * Real.pi)) ∧
      Real.log (y / (2 * Real.pi)) ≤ Real.log (T : ℝ) - 1)
    (hystar_mem : ∀ j < n, ystar j ∈ Set.Icc (T : ℝ) (2 * (T : ℝ)))
    (hystar_eq : ∀ j < n, Mfn (ystar j) = Mfn (T : ℝ) + (j : ℝ) + 1 / 2)
    (hglobal : ∀ (r α : ℝ), 0 ≤ r → r ≤ Real.pi →
      |(∑ j : Fin n, optCos r (2 * ystar j.val * Real.log (T : ℝ) - 4 * Real.pi * (j.val : ℝ) - α)) /
        (n : ℝ) - (r + Real.sin r) / Real.pi| ≤ ε / 4)
    (x : Fin n → ℝ)
    (hok : ∀ j : Fin n, (T : ℝ) ≤ x j ∧ x j ≤ 2 * (T : ℝ) ∧
      |Mfn (x j) - Mfn (T : ℝ) - (j.val : ℝ) - 1 / 2| ≤ δ) :
    ‖∑ j : Fin n, Efn (2 * x j * Real.log (T : ℝ))‖ / (n : ℝ) ≤
      (4 * Real.pi * δ + Real.sin (4 * Real.pi * δ)) / Real.pi + ε := by
  let a : ℝ := (4 * Real.pi * δ + Real.sin (4 * Real.pi * δ)) / Real.pi
  let r0 : ℝ := 4 * Real.pi * δ
  have hr0_pos : 0 < r0 := by dsimp only [r0]; positivity
  have hr0_lt : r0 < Real.pi := by dsimp only [r0]; nlinarith [Real.pi_pos]
  let ψ : ℕ → ℝ := fun j => 2 * ystar j * Real.log (T : ℝ) - 4 * Real.pi * (j : ℝ)
  set S : ℂ := ∑ j : Fin n, Efn (2 * x j * Real.log (T : ℝ))
  by_cases hS0 : S = 0
  · rw [hS0, norm_zero, zero_div]
    have ha_nn : 0 ≤ a := by
      dsimp only [a]
      have hsin : 0 ≤ Real.sin (4 * Real.pi * δ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hr0_pos.le hr0_lt.le
      positivity
    linarith
  · let α : ℝ := Complex.arg S
    have hnorm_eq : ‖S‖ = ∑ j : Fin n, Real.cos (2 * x j * Real.log (T : ℝ) - α) := by
      have hpolar : S = (‖S‖ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by
        have h := Complex.norm_mul_exp_arg_mul_I S
        rw [mul_comm Complex.I (α : ℂ)]
        exact h.symm
      have hmul : Complex.exp (-(Complex.I * (α : ℂ))) * S = (‖S‖ : ℂ) := by
        conv_lhs => rw [hpolar]
        rw [← mul_assoc, mul_comm (Complex.exp _) (‖S‖ : ℂ), mul_assoc,
            ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      have hre : (Complex.exp (-(Complex.I * (α : ℂ))) * S).re = ‖S‖ := by
        rw [hmul, Complex.ofReal_re]
      rw [← hre]
      dsimp only [S]
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [Efn]
      rw [← Complex.exp_add, show -(Complex.I * (α : ℂ)) + Complex.I * ((2 * x j * Real.log (T : ℝ) : ℝ) : ℂ) =
          ((2 * x j * Real.log (T : ℝ) - α : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re]
    let r_hi : ℝ := r0 * (Real.log (T : ℝ) / (Real.log (T : ℝ) - 2))
    have hL2_pos : 0 < Real.log (T : ℝ) - 2 := by linarith
    have hr_hi_nn : 0 ≤ r_hi := by dsimp only [r_hi]; positivity
    have hr_hi_le_pi : r_hi ≤ Real.pi := by
      dsimp only [r_hi, r0]
      have h1 : 4 * δ * Real.log (T : ℝ) ≤ Real.log (T : ℝ) - 2 := by
        have hmul := mul_le_mul_of_nonneg_left hL_δ (show 0 ≤ 1 - 4 * δ by linarith)
        have heq : (1 - 4 * δ) * (8 / (1 - 4 * δ)) = 8 := by
          field_simp [show (1 - 4 * δ : ℝ) ≠ 0 by linarith]
        linarith
      rw [show 4 * Real.pi * δ * (Real.log (T : ℝ) / (Real.log (T : ℝ) - 2)) =
          Real.pi * (4 * δ * Real.log (T : ℝ) / (Real.log (T : ℝ) - 2)) by ring]
      have h2 : 4 * δ * Real.log (T : ℝ) / (Real.log (T : ℝ) - 2) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact h1
      nlinarith [Real.pi_pos]
    have hterm_le : ∀ j : Fin n,
        Real.cos (2 * x j * Real.log (T : ℝ) - α) ≤ optCos r_hi (ψ j.val - α) := by
      intro j
      have hxj := hok j
      have hys := hystar_mem j.val j.isLt
      have hMdiff_j : |Mfn (x j) - Mfn (ystar j.val)| ≤ δ := by
        rw [hystar_eq j.val j.isLt]
        have hrew : Mfn (x j) - (Mfn (T : ℝ) + (j.val : ℝ) + 1 / 2) =
            Mfn (x j) - Mfn (T : ℝ) - (j.val : ℝ) - 1 / 2 := by ring
        rw [hrew]; exact hxj.2.2
      have hv_le : |2 * (x j - ystar j.val) * Real.log (T : ℝ)| ≤ r_hi := by
        by_cases heq : x j = ystar j.val
        · rw [heq, sub_self, mul_zero, zero_mul, abs_zero]; exact hr_hi_nn
        · have hMVT : ∃ ξ ∈ Set.Icc (T : ℝ) (2 * (T : ℝ)),
              Mfn (x j) - Mfn (ystar j.val) = Mderiv ξ * (x j - ystar j.val) := by
            rcases lt_or_gt_of_ne heq with hlt | hgt
            · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Mfn Mderiv hlt
                ((continuousOn_Mfn hT_pos).mono (Set.Icc_subset_Icc hxj.1 hys.2))
                (fun y hy => hasDerivAt_Mfn (lt_of_lt_of_le hT_pos (hxj.1.trans hy.1.le)))
              refine ⟨ξ, ⟨hxj.1.trans hξ.1.le, hξ.2.le.trans hys.2⟩, ?_⟩
              have h1 := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope
              linarith
            · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Mfn Mderiv hgt
                ((continuousOn_Mfn hT_pos).mono (Set.Icc_subset_Icc hys.1 hxj.2.1))
                (fun y hy => hasDerivAt_Mfn (lt_of_lt_of_le hT_pos (hys.1.trans hy.1.le)))
              refine ⟨ξ, ⟨hys.1.trans hξ.1.le, hξ.2.le.trans hxj.2.1⟩, ?_⟩
              have h1 := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope
              linarith
          rcases hMVT with ⟨ξ, hξ, hMeq⟩
          have hlb := (hlog_y_bounds ξ hξ.1 hξ.2).1
          have hMd_lo : (Real.log (T : ℝ) - 2) / (2 * Real.pi) ≤ Mderiv ξ :=
            div_le_div_of_nonneg_right hlb two_pi_pos.le
          have hMd_pos : 0 < Mderiv ξ := lt_of_lt_of_le (div_pos hL2_pos two_pi_pos) hMd_lo
          have hdx_le : |x j - ystar j.val| ≤ δ * (2 * Real.pi) / (Real.log (T : ℝ) - 2) := by
            have h1 : Mderiv ξ * |x j - ystar j.val| ≤ δ := by
              rw [← abs_of_pos hMd_pos, ← abs_mul, ← hMeq]; exact hMdiff_j
            have h2 : (Real.log (T : ℝ) - 2) / (2 * Real.pi) * |x j - ystar j.val| ≤ δ :=
              (mul_le_mul_of_nonneg_right hMd_lo (abs_nonneg _)).trans h1
            rw [le_div_iff₀ (by linarith)]
            have := mul_le_mul_of_nonneg_right h2 two_pi_pos.le
            field_simp [two_pi_pos.ne'] at this
            linarith
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hL_pos]
          have h3 := mul_le_mul_of_nonneg_left hdx_le (by norm_num : (0 : ℝ) ≤ 2)
          have h4 := mul_le_mul_of_nonneg_right h3 hL_pos.le
          refine h4.trans_eq ?_
          dsimp only [r_hi, r0]; ring
      have hangle : 2 * x j * Real.log (T : ℝ) - α =
          (2 * ystar j.val * Real.log (T : ℝ) - α) + 2 * (x j - ystar j.val) * Real.log (T : ℝ) := by
        ring
      rw [hangle]
      have hle := cos_add_le_optCos (θ := 2 * ystar j.val * Real.log (T : ℝ) - α) hv_le
      have hper : optCos r_hi (2 * ystar j.val * Real.log (T : ℝ) - α) = optCos r_hi (ψ j.val - α) := by
        have heq : 2 * ystar j.val * Real.log (T : ℝ) - α =
            (ψ j.val - α) + ((2 * (j.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
          dsimp only [ψ]; push_cast; ring
        rw [heq, optCos_add_int_two_pi]
      rwa [hper] at hle
    have hsum_le : ‖S‖ / (n : ℝ) ≤ (∑ j : Fin n, optCos r_hi (ψ j.val - α)) / (n : ℝ) := by
      rw [hnorm_eq]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hterm_le j)
        (Nat.cast_nonneg n)
    have hgl := (abs_le.mp (hglobal r_hi α hr_hi_nn hr_hi_le_pi)).2
    have hdiff_a : (r_hi + Real.sin r_hi) / Real.pi - a ≤ ε / 2 := by
      have h1 : (r_hi + Real.sin r_hi) / Real.pi - a =
          ((r_hi - r0) + (Real.sin r_hi - Real.sin r0)) / Real.pi := by
        dsimp only [a, r0]; ring
      rw [h1]
      have hsin_lip : Real.sin r_hi - Real.sin r0 ≤ r_hi - r0 := by
        have h := Real.abs_sin_sub_sin_le r_hi r0
        have hr_le : r0 ≤ r_hi := by
          dsimp only [r_hi]
          have : 1 ≤ Real.log (T : ℝ) / (Real.log (T : ℝ) - 2) := by
            rw [one_le_div (by linarith)]; linarith
          nlinarith
        rw [abs_of_nonneg (sub_nonneg.mpr hr_le)] at h
        exact (abs_le.mp h).2
      have hr_diff : r_hi - r0 ≤ 4 * Real.pi / Real.log (T : ℝ) := by
        dsimp only [r_hi, r0]
        have hrew : 4 * Real.pi * δ * (Real.log (T : ℝ) / (Real.log (T : ℝ) - 2)) - 4 * Real.pi * δ =
            8 * Real.pi * δ / (Real.log (T : ℝ) - 2) := by
          field_simp [show Real.log (T : ℝ) - 2 ≠ 0 by linarith]; ring
        rw [hrew, div_le_div_iff₀ (by linarith) hL_pos]
        nlinarith [Real.pi_pos]
      have h2 : ((r_hi - r0) + (Real.sin r_hi - Real.sin r0)) / Real.pi ≤ 8 / Real.log (T : ℝ) := by
        have hnum : (r_hi - r0) + (Real.sin r_hi - Real.sin r0) ≤ 8 * Real.pi / Real.log (T : ℝ) := by
          linarith [show 4 * Real.pi / Real.log (T : ℝ) + 4 * Real.pi / Real.log (T : ℝ) =
            8 * Real.pi / Real.log (T : ℝ) by ring]
        have h3 := div_le_div_of_nonneg_right hnum Real.pi_pos.le
        refine h3.trans_eq ?_
        field_simp [Real.pi_pos.ne', hL_pos.ne']
      have h3 : 8 / Real.log (T : ℝ) ≤ ε / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hL_ε hε.le
        have heq : ε * (10000 / ε) = 10000 := by field_simp [hε.ne']
        rw [div_le_iff₀ hL_pos]
        linarith
      exact h2.trans h3
    linarith

private lemma mbr01_lower_pt {δ ε : ℝ} {T n : ℕ} {ystar : ℕ → ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hε : 0 < ε)
    (hT_ge100 : (100 : ℝ) ≤ (T : ℝ)) (hT_pos : (0 : ℝ) < (T : ℝ))
    (hL100 : 100 ≤ Real.log (T : ℝ)) (hL_pos : 0 < Real.log (T : ℝ))
    (hL_ε : 10000 / ε ≤ Real.log (T : ℝ))
    (hlog_y_bounds : ∀ y : ℝ, (T : ℝ) ≤ y → y ≤ 2 * (T : ℝ) →
      Real.log (T : ℝ) - 2 ≤ Real.log (y / (2 * Real.pi)) ∧
      Real.log (y / (2 * Real.pi)) ≤ Real.log (T : ℝ) - 1)
    (hn_le : (n : ℝ) ≤ Mfn (2 * (T : ℝ)) - Mfn (T : ℝ))
    (hystar_mem : ∀ j < n, ystar j ∈ Set.Icc (T : ℝ) (2 * (T : ℝ)))
    (hystar_eq : ∀ j < n, Mfn (ystar j) = Mfn (T : ℝ) + (j : ℝ) + 1 / 2)
    (j : Fin n) :
    let r0 : ℝ := 4 * Real.pi * δ
    let ψ : ℕ → ℝ := fun k => 2 * ystar k * Real.log (T : ℝ) - 4 * Real.pi * (k : ℝ)
    ∃ xj ∈ Set.Icc (T : ℝ) (2 * (T : ℝ)),
      |Mfn xj - Mfn (T : ℝ) - (j.val : ℝ) - 1 / 2| ≤ δ ∧
      optCos r0 (ψ j.val) - ε / 4 ≤ Real.cos (2 * xj * Real.log (T : ℝ)) := by
  intro r0 ψ
  have hr0_pos : 0 < r0 := by dsimp only [r0]; positivity
  have hr0_lt : r0 < Real.pi := by dsimp only [r0]; nlinarith [Real.pi_pos]
  obtain ⟨vj, hvj_abs, hvj_cos⟩ := exists_cos_add_eq_optCos hr0_pos.le (ψ j.val)
  have hys := hystar_mem j.val j.isLt
  have hlb_y := hlog_y_bounds (ystar j.val) hys.1 hys.2
  have hlog_y_pos : 0 < Real.log (ystar j.val / (2 * Real.pi)) := by linarith
  let uj : ℝ := vj * (Real.log (ystar j.val / (2 * Real.pi)) / (4 * Real.pi * Real.log (T : ℝ)))
  have huj_abs : |uj| ≤ δ := by
    dsimp only [uj]
    rw [abs_mul, abs_of_pos (show 0 < Real.log (ystar j.val / (2 * Real.pi)) / (4 * Real.pi * Real.log (T : ℝ)) by positivity)]
    have hrat : Real.log (ystar j.val / (2 * Real.pi)) / (4 * Real.pi * Real.log (T : ℝ)) ≤
        1 / (4 * Real.pi) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos, hlb_y.2]
    have h1 := mul_le_mul hvj_abs hrat (by positivity) hr0_pos.le
    refine h1.trans_eq ?_
    dsimp only [r0]; field_simp [Real.pi_pos.ne']
  have htarget_mem : Mfn (ystar j.val) + uj ∈ Set.Icc (Mfn (T : ℝ)) (Mfn (2 * (T : ℝ))) := by
    rw [hystar_eq j.val j.isLt]
    have hj_le : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    have hu_b := abs_le.mp huj_abs
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) j.val], by linarith⟩
  obtain ⟨xj, hxj_mem, hMxj⟩ := intermediate_value_Icc
    (by linarith : (T : ℝ) ≤ 2 * (T : ℝ)) (continuousOn_Mfn hT_pos) htarget_mem
  refine ⟨xj, hxj_mem, ?_, ?_⟩
  · have hrew : Mfn xj - Mfn (T : ℝ) - (j.val : ℝ) - 1 / 2 = uj := by
      rw [hMxj, hystar_eq j.val j.isLt]; ring
    rw [hrew]; exact huj_abs
  · have hphase_err : |2 * (xj - ystar j.val) * Real.log (T : ℝ) - vj| ≤ ε / 4 := by
      by_cases hxe : xj = ystar j.val
      · have hu0 : uj = 0 := by rw [hxe] at hMxj; linarith
        have hv0 : vj = 0 := by
          dsimp only [uj] at hu0
          exact (mul_eq_zero.mp hu0).resolve_right (by positivity)
        rw [hxe, hv0, sub_self, mul_zero, zero_mul, sub_zero, abs_zero]
        positivity
      · have hMVT : ∃ ξ ∈ Set.Icc (T : ℝ) (2 * (T : ℝ)),
            |ξ - ystar j.val| ≤ |xj - ystar j.val| ∧
            Mfn xj - Mfn (ystar j.val) = Mderiv ξ * (xj - ystar j.val) := by
          rcases lt_or_gt_of_ne hxe with hlt | hgt
          · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Mfn Mderiv hlt
              ((continuousOn_Mfn hT_pos).mono (Set.Icc_subset_Icc hxj_mem.1 hys.2))
              (fun y hy => hasDerivAt_Mfn (lt_of_lt_of_le hT_pos (hxj_mem.1.trans hy.1.le)))
            refine ⟨ξ, ⟨hxj_mem.1.trans hξ.1.le, hξ.2.le.trans hys.2⟩, ?_, ?_⟩
            · rw [abs_of_nonpos (by linarith [hξ.2]), abs_of_nonpos (by linarith)]; linarith [hξ.1]
            · have h1 := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope; linarith
          · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Mfn Mderiv hgt
              ((continuousOn_Mfn hT_pos).mono (Set.Icc_subset_Icc hys.1 hxj_mem.2))
              (fun y hy => hasDerivAt_Mfn (lt_of_lt_of_le hT_pos (hys.1.trans hy.1.le)))
            refine ⟨ξ, ⟨hys.1.trans hξ.1.le, hξ.2.le.trans hxj_mem.2⟩, ?_, ?_⟩
            · rw [abs_of_nonneg (by linarith [hξ.1]), abs_of_nonneg (by linarith)]; linarith [hξ.2]
            · have h1 := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope; linarith
        rcases hMVT with ⟨ξ, hξ, hξ_close, hMeq⟩
        have hlb_ξ := (hlog_y_bounds ξ hξ.1 hξ.2).1
        have hlog_ξ_pos : 0 < Real.log (ξ / (2 * Real.pi)) := by linarith
        have hMd_pos : 0 < Mderiv ξ := div_pos hlog_ξ_pos two_pi_pos
        have hMeq' : Mderiv ξ * (xj - ystar j.val) = uj := by rw [← hMeq, hMxj]; ring
        have hdx_le : |xj - ystar j.val| ≤ 2 * Real.pi / Real.log (T : ℝ) := by
          have h1 : Mderiv ξ * |xj - ystar j.val| ≤ δ := by
            rw [← abs_of_pos hMd_pos, ← abs_mul, hMeq']; exact huj_abs
          have h2 : (Real.log (T : ℝ) / 2) / (2 * Real.pi) ≤ Mderiv ξ := by
            dsimp only [Mderiv]
            exact div_le_div_of_nonneg_right (by linarith) two_pi_pos.le
          have h3 := (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans h1
          rw [le_div_iff₀ hL_pos]
          have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
          have h5 : (Real.log (T : ℝ) / 2) / (2 * Real.pi) * |xj - ystar j.val| * (4 * Real.pi) =
              |xj - ystar j.val| * Real.log (T : ℝ) := by
            field_simp [Real.pi_pos.ne']; ring
          nlinarith [Real.pi_pos]
        have hratio_eq : 2 * (xj - ystar j.val) * Real.log (T : ℝ) - vj =
            vj * ((Real.log (ystar j.val / (2 * Real.pi)) - Real.log (ξ / (2 * Real.pi))) /
              Real.log (ξ / (2 * Real.pi))) := by
          have hdx_eq : xj - ystar j.val = uj / Mderiv ξ := by
            rw [eq_div_iff hMd_pos.ne']; linarith
          rw [hdx_eq]
          dsimp only [uj, Mderiv]
          set ly := Real.log (ystar j.val / (2 * Real.pi))
          set lx := Real.log (ξ / (2 * Real.pi))
          field_simp [hlog_ξ_pos.ne', two_pi_pos.ne', hL_pos.ne']
          ring
        rw [hratio_eq, abs_mul, abs_div, abs_of_pos hlog_ξ_pos]
        have hlog_sub : |Real.log (ystar j.val / (2 * Real.pi)) - Real.log (ξ / (2 * Real.pi))| ≤
            |ξ - ystar j.val| / (T : ℝ) := by
          have h1 : Real.log (ystar j.val / (2 * Real.pi)) - Real.log (ξ / (2 * Real.pi)) =
              Real.log (ystar j.val) - Real.log ξ := by
            rw [Real.log_div (by linarith [hys.1]) two_pi_pos.ne',
                Real.log_div (by linarith [hξ.1]) two_pi_pos.ne']
            ring
          rw [h1]
          by_cases hle : ξ ≤ ystar j.val
          · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith [hξ.1]) hle)),
                abs_sub_comm ξ, abs_of_nonneg (sub_nonneg.mpr hle)]
            rw [← Real.log_div (by linarith [hys.1]) (by linarith [hξ.1])]
            have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith [hys.1] : 0 < ystar j.val) (by linarith [hξ.1] : 0 < ξ))
            have h3 : ystar j.val / ξ - 1 = (ystar j.val - ξ) / ξ := by field_simp [show ξ ≠ 0 by linarith [hξ.1]]
            rw [h3] at h2
            exact h2.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hT_pos hξ.1)
          · push Not at hle
            rw [abs_sub_comm (Real.log (ystar j.val)),
                abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith [hys.1]) hle.le)),
                abs_of_nonneg (sub_nonneg.mpr hle.le)]
            rw [← Real.log_div (by linarith [hξ.1]) (by linarith [hys.1])]
            have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith [hξ.1] : 0 < ξ) (by linarith [hys.1] : 0 < ystar j.val))
            have h3 : ξ / ystar j.val - 1 = (ξ - ystar j.val) / ystar j.val := by
              field_simp [show ystar j.val ≠ 0 by linarith [hys.1]]
            rw [h3] at h2
            exact h2.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hle.le) hT_pos hys.1)
        have h1 : |vj| * (|Real.log (ystar j.val / (2 * Real.pi)) - Real.log (ξ / (2 * Real.pi))| /
            Real.log (ξ / (2 * Real.pi))) ≤ Real.pi * ((2 * Real.pi / Real.log (T : ℝ) / (T : ℝ)) /
            (Real.log (T : ℝ) / 2)) := by
          have ha1 : |vj| ≤ Real.pi := hvj_abs.trans hr0_lt.le
          have ha2 : |Real.log (ystar j.val / (2 * Real.pi)) - Real.log (ξ / (2 * Real.pi))| ≤
              2 * Real.pi / Real.log (T : ℝ) / (T : ℝ) :=
            hlog_sub.trans (div_le_div_of_nonneg_right (hξ_close.trans hdx_le) hT_pos.le)
          have ha3 : Real.log (T : ℝ) / 2 ≤ Real.log (ξ / (2 * Real.pi)) := by linarith
          have ha4 := div_le_div₀ (by positivity) ha2 (by positivity) ha3
          exact mul_le_mul ha1 ha4 (by positivity) Real.pi_pos.le
        have h2 : Real.pi * ((2 * Real.pi / Real.log (T : ℝ) / (T : ℝ)) / (Real.log (T : ℝ) / 2)) ≤
            ε / 4 := by
          have hrew : Real.pi * ((2 * Real.pi / Real.log (T : ℝ) / (T : ℝ)) / (Real.log (T : ℝ) / 2)) =
              4 * Real.pi ^ 2 / ((T : ℝ) * (Real.log (T : ℝ)) ^ 2) := by
            field_simp [hL_pos.ne', hT_pos.ne']; ring
          rw [hrew, div_le_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hL_ε hε.le
          have heq : ε * (10000 / ε) = 10000 := by field_simp [hε.ne']
          have h10000 : 10000 ≤ ε * Real.log (T : ℝ) := by linarith
          have hpi4 : 4 * Real.pi ^ 2 ≤ 64 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
          have hprod : 10000 * ((T : ℝ) * Real.log (T : ℝ)) ≤
              (ε * Real.log (T : ℝ)) * ((T : ℝ) * Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_right h10000 (by positivity)
          have hbig : 256 ≤ 10000 * ((T : ℝ) * Real.log (T : ℝ)) := by nlinarith [hT_ge100, hL100]
          linarith [show ε / 4 * ((T : ℝ) * (Real.log (T : ℝ)) ^ 2) =
            ((ε * Real.log (T : ℝ)) * ((T : ℝ) * Real.log (T : ℝ))) / 4 by ring]
        exact h1.trans h2
    have hcos_eq : Real.cos (2 * xj * Real.log (T : ℝ)) =
        Real.cos (ψ j.val + 2 * (xj - ystar j.val) * Real.log (T : ℝ)) := by
      have heq : 2 * xj * Real.log (T : ℝ) =
          (ψ j.val + 2 * (xj - ystar j.val) * Real.log (T : ℝ)) +
          ((2 * (j.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [ψ]; push_cast; ring
      rw [heq, Real.cos_add_int_mul_two_pi]
    rw [hcos_eq, ← hvj_cos]
    have hlip := Real.abs_cos_sub_cos_le (ψ j.val + 2 * (xj - ystar j.val) * Real.log (T : ℝ))
      (ψ j.val + vj)
    have hsub : (ψ j.val + 2 * (xj - ystar j.val) * Real.log (T : ℝ)) - (ψ j.val + vj) =
        2 * (xj - ystar j.val) * Real.log (T : ℝ) - vj := by ring
    rw [hsub] at hlip
    linarith [(abs_le.mp (hlip.trans hphase_err)).1]

private lemma mbr01_lower {δ ε : ℝ} {T n : ℕ} {ystar : ℕ → ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hε : 0 < ε)
    (hT_ge100 : (100 : ℝ) ≤ (T : ℝ)) (hT_pos : (0 : ℝ) < (T : ℝ))
    (hL100 : 100 ≤ Real.log (T : ℝ)) (hL_pos : 0 < Real.log (T : ℝ))
    (hL_ε : 10000 / ε ≤ Real.log (T : ℝ))
    (hlog_y_bounds : ∀ y : ℝ, (T : ℝ) ≤ y → y ≤ 2 * (T : ℝ) →
      Real.log (T : ℝ) - 2 ≤ Real.log (y / (2 * Real.pi)) ∧
      Real.log (y / (2 * Real.pi)) ≤ Real.log (T : ℝ) - 1)
    (hn_le : (n : ℝ) ≤ Mfn (2 * (T : ℝ)) - Mfn (T : ℝ)) (hn_pos : 0 < n)
    (hystar_mem : ∀ j < n, ystar j ∈ Set.Icc (T : ℝ) (2 * (T : ℝ)))
    (hystar_eq : ∀ j < n, Mfn (ystar j) = Mfn (T : ℝ) + (j : ℝ) + 1 / 2)
    (hglobal : ∀ (r α : ℝ), 0 ≤ r → r ≤ Real.pi →
      |(∑ j : Fin n, optCos r (2 * ystar j.val * Real.log (T : ℝ) - 4 * Real.pi * (j.val : ℝ) - α)) /
        (n : ℝ) - (r + Real.sin r) / Real.pi| ≤ ε / 4) :
    ∃ x : Fin n → ℝ,
      (∀ j : Fin n, (T : ℝ) ≤ x j ∧ x j ≤ 2 * (T : ℝ) ∧
        |Mfn (x j) - Mfn (T : ℝ) - (j.val : ℝ) - 1 / 2| ≤ δ) ∧
      (4 * Real.pi * δ + Real.sin (4 * Real.pi * δ)) / Real.pi - ε ≤
        ‖∑ j : Fin n, Efn (2 * x j * Real.log (T : ℝ))‖ / (n : ℝ) := by
  let a : ℝ := (4 * Real.pi * δ + Real.sin (4 * Real.pi * δ)) / Real.pi
  let r0 : ℝ := 4 * Real.pi * δ
  have hr0_pos : 0 < r0 := by dsimp only [r0]; positivity
  have hr0_lt : r0 < Real.pi := by dsimp only [r0]; nlinarith [Real.pi_pos]
  let ψ : ℕ → ℝ := fun j => 2 * ystar j * Real.log (T : ℝ) - 4 * Real.pi * (j : ℝ)
  have hex_x : ∀ j : Fin n, ∃ xj ∈ Set.Icc (T : ℝ) (2 * (T : ℝ)),
      |Mfn xj - Mfn (T : ℝ) - (j.val : ℝ) - 1 / 2| ≤ δ ∧
      optCos r0 (ψ j.val) - ε / 4 ≤ Real.cos (2 * xj * Real.log (T : ℝ)) :=
    fun j => mbr01_lower_pt hδ0 hδ4 hε hT_ge100 hT_pos hL100 hL_pos hL_ε hlog_y_bounds
      hn_le hystar_mem hystar_eq j
  let x : Fin n → ℝ := fun j => (hex_x j).choose
  refine ⟨x, fun j => ⟨(hex_x j).choose_spec.1.1, (hex_x j).choose_spec.1.2,
    (hex_x j).choose_spec.2.1⟩, ?_⟩
  have hre_le : (∑ j : Fin n, Real.cos (2 * x j * Real.log (T : ℝ))) ≤
      ‖∑ j : Fin n, Efn (2 * x j * Real.log (T : ℝ))‖ := by
    have hre : (∑ j : Fin n, Efn (2 * x j * Real.log (T : ℝ))).re =
        ∑ j : Fin n, Real.cos (2 * x j * Real.log (T : ℝ)) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [Efn]
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    rw [← hre]
    exact Complex.re_le_norm _
  have hsum_ge : (∑ j : Fin n, optCos r0 (ψ j.val)) - (n : ℝ) * (ε / 4) ≤
      ∑ j : Fin n, Real.cos (2 * x j * Real.log (T : ℝ)) := by
    have h1 : (∑ j : Fin n, (optCos r0 (ψ j.val) - ε / 4)) ≤
        ∑ j : Fin n, Real.cos (2 * x j * Real.log (T : ℝ)) :=
      Finset.sum_le_sum fun j _ => (hex_x j).choose_spec.2.2
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h1
    exact h1
  have hgl := (abs_le.mp (hglobal r0 0 hr0_pos.le hr0_lt.le)).1
  simp only [sub_zero] at hgl
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hdiv_ge : (∑ j : Fin n, optCos r0 (ψ j.val)) / (n : ℝ) - ε / 4 ≤
      ‖∑ j : Fin n, Efn (2 * x j * Real.log (T : ℝ))‖ / (n : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (hsum_ge.trans hre_le) hn_pos_r.le
    rw [sub_div, mul_div_cancel_left₀ _ hn_pos_r.ne'] at h1
    exact h1
  have ha_eq : (r0 + Real.sin r0) / Real.pi = a := rfl
  rw [ha_eq] at hgl
  linarith

private lemma mbr01_main :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    let a := (4 * Real.pi * δ + Real.sin (4 * Real.pi * δ)) / Real.pi
    ∀ ε : ℝ, 0 < ε → ∃ t : ℕ, ∀ T : ℕ, t ≤ T →
    let n := ⌊Mfn (2 * T) - Mfn T⌋₊
    let ok := fun y : Fin n → ℝ => ∀ j, (T : ℝ) ≤ y j ∧ y j ≤ 2 * T ∧
      |Mfn (y j) - Mfn T - (j.val : ℝ) - 1 / 2| ≤ δ
    let V := fun y : Fin n → ℝ => ‖∑ j, Efn (2 * y j * Real.log T)‖ / (n : ℝ)
    0 < n ∧ (∀ x, ok x → V x ≤ a + ε) ∧ ∃ x, ok x ∧ a - ε ≤ V x := by
  intro δ hδ0 hδ4 a ε hε
  let L_req : ℝ := max 100 (max (8 / (1 - 4 * δ)) (max (10000 / ε) (64 * Real.pi / ε)))
  let t : ℕ := max (⌈Real.exp L_req⌉₊ + 1) (⌈(10000 / ε) ^ 2⌉₊ + 100)
  refine ⟨t, fun T hT => ?_⟩
  intro n ok V
  have hT_ge100 : (100 : ℝ) ≤ (T : ℝ) := by
    have : 100 ≤ T := le_trans (le_trans (Nat.le_add_left _ _) (le_max_right _ _)) hT
    exact_mod_cast this
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hT_gt_2pi : 2 * Real.pi < (T : ℝ) := by linarith [Real.pi_lt_four]
  have hT_exp : Real.exp L_req ≤ (T : ℝ) := by
    have h2 : ⌈Real.exp L_req⌉₊ ≤ T :=
      le_trans (le_trans (Nat.le_succ _) (le_max_left _ _)) hT
    exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
  have hL_ge : L_req ≤ Real.log (T : ℝ) := by
    rw [← Real.log_exp L_req]
    exact Real.log_le_log (Real.exp_pos _) hT_exp
  have hL100 : 100 ≤ Real.log (T : ℝ) := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < Real.log (T : ℝ) := by linarith
  have hL_δ : 8 / (1 - 4 * δ) ≤ Real.log (T : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_req_ε : 10000 / ε ≤ L_req :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hL_ε : 10000 / ε ≤ Real.log (T : ℝ) := hL_req_ε.trans hL_ge
  have hsqrtT_ge : 10000 / ε ≤ Real.sqrt (T : ℝ) := by
    have h1 : (10000 / ε) ^ 2 ≤ (T : ℝ) := by
      have h2 : ⌈(10000 / ε) ^ 2⌉₊ ≤ T :=
        le_trans (le_trans (Nat.le_add_right _ _) (le_max_right _ _)) hT
      exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 10000 / ε)]
    exact Real.sqrt_le_sqrt h1
  have hlog_y_bounds : ∀ y : ℝ, (T : ℝ) ≤ y → y ≤ 2 * (T : ℝ) →
      Real.log (T : ℝ) - 2 ≤ Real.log (y / (2 * Real.pi)) ∧
      Real.log (y / (2 * Real.pi)) ≤ Real.log (T : ℝ) - 1 := by
    intro y hy1 hy2
    have hy_pos : 0 < y := by linarith
    rw [Real.log_div hy_pos.ne' two_pi_pos.ne']
    constructor
    · have : Real.log (T : ℝ) ≤ Real.log y := Real.log_le_log hT_pos hy1
      linarith [log_two_pi_le_two]
    · have h2 : Real.log y ≤ Real.log (2 * (T : ℝ)) := Real.log_le_log hy_pos hy2
      rw [Real.log_mul (by norm_num) hT_pos.ne'] at h2
      rw [Real.log_mul (by norm_num) Real.pi_pos.ne']
      linarith [log_pi_ge_one]
  have hMdiff : (T : ℝ) * (Real.log (T : ℝ) / (4 * Real.pi)) ≤ Mfn (2 * (T : ℝ)) - Mfn (T : ℝ) := by
    have hMVT := exists_hasDerivAt_eq_slope Mfn Mderiv (by linarith : (T : ℝ) < 2 * (T : ℝ))
      (continuousOn_Mfn hT_pos) (fun y hy => hasDerivAt_Mfn (by linarith [hy.1]))
    rcases hMVT with ⟨ξ, hξ, hslope⟩
    have h2T : 2 * (T : ℝ) - (T : ℝ) = (T : ℝ) := by ring
    rw [h2T, eq_div_iff hT_pos.ne'] at hslope
    have hb := (hlog_y_bounds ξ hξ.1.le hξ.2.le).1
    have hMξ : Real.log (T : ℝ) / (4 * Real.pi) ≤ Mderiv ξ := by
      dsimp only [Mderiv]
      rw [div_le_div_iff₀ (by positivity) two_pi_pos]
      nlinarith [Real.pi_pos]
    nlinarith
  have hn_ge : (T : ℝ) * Real.log (T : ℝ) / (8 * Real.pi) ≤ (n : ℝ) := by
    have h1 : Mfn (2 * (T : ℝ)) - Mfn (T : ℝ) - 1 ≤ (n : ℝ) := by
      have := Nat.lt_floor_add_one (Mfn (2 * (T : ℝ)) - Mfn (T : ℝ))
      change Mfn (2 * (T : ℝ)) - Mfn (T : ℝ) < (n : ℝ) + 1 at this
      linarith
    have h2 : (1 : ℝ) ≤ (T : ℝ) * Real.log (T : ℝ) / (8 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_lt_four]
    have h3 : (T : ℝ) * (Real.log (T : ℝ) / (4 * Real.pi)) - 1 ≥
        (T : ℝ) * Real.log (T : ℝ) / (8 * Real.pi) := by
      have : (T : ℝ) * (Real.log (T : ℝ) / (4 * Real.pi)) =
          2 * ((T : ℝ) * Real.log (T : ℝ) / (8 * Real.pi)) := by ring
      linarith
    linarith
  have hn_pos : 0 < n := by
    have hpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge
    exact_mod_cast hpos
  have hn_le : (n : ℝ) ≤ Mfn (2 * (T : ℝ)) - Mfn (T : ℝ) :=
    Nat.floor_le (by linarith [show (0 : ℝ) < (T : ℝ) * (Real.log (T : ℝ) / (4 * Real.pi)) by positivity])
  have hex_y : ∀ j : ℕ, j < n → ∃ y ∈ Set.Icc (T : ℝ) (2 * (T : ℝ)),
      Mfn y = Mfn (T : ℝ) + (j : ℝ) + 1 / 2 := by
    intro j hj
    have hj_le : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
    have hmem : Mfn (T : ℝ) + (j : ℝ) + 1 / 2 ∈ Set.Icc (Mfn (T : ℝ)) (Mfn (2 * (T : ℝ))) :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) j], by linarith⟩
    exact intermediate_value_Icc (by linarith : (T : ℝ) ≤ 2 * (T : ℝ)) (continuousOn_Mfn hT_pos) hmem
  let ystar : ℕ → ℝ := fun j => if h : j < n then (hex_y j h).choose else (T : ℝ)
  have hystar_mem : ∀ j < n, ystar j ∈ Set.Icc (T : ℝ) (2 * (T : ℝ)) := fun j hj => by
    dsimp only [ystar]; rw [dite_eq_left hj]; exact (hex_y j hj).choose_spec.1
  have hystar_eq : ∀ j < n, Mfn (ystar j) = Mfn (T : ℝ) + (j : ℝ) + 1 / 2 := fun j hj => by
    dsimp only [ystar]; rw [dite_eq_left hj]; exact (hex_y j hj).choose_spec.2
  have hglobal : ∀ (r α : ℝ), 0 ≤ r → r ≤ Real.pi →
      |(∑ j : Fin n, optCos r (2 * ystar j.val * Real.log (T : ℝ) - 4 * Real.pi * (j.val : ℝ) - α)) /
        (n : ℝ) - (r + Real.sin r) / Real.pi| ≤ ε / 4 :=
    fun r α hr0 hrpi => mbr01_global hε hL_req_ε hT_exp hT_ge100 hT_pos hT_gt_2pi hL100 hL_pos
      hL_ε hsqrtT_ge hlog_y_bounds hn_ge hn_pos hystar_mem hystar_eq r α hr0 hrpi
  refine ⟨hn_pos, ?_, ?_⟩
  · intro x hok
    exact mbr01_upper hδ0 hδ4 hε hT_pos hL100 hL_pos hL_δ hL_ε hlog_y_bounds
      hystar_mem hystar_eq hglobal x hok
  · exact mbr01_lower hδ0 hδ4 hε hT_ge100 hT_pos hL100 hL_pos hL_ε hlog_y_bounds
      hn_le hn_pos hystar_mem hystar_eq hglobal

end

end Conjectures.TriangleLogSaving.Mbr01Proof

theorem Conjectures.TriangleLogSaving.Mbr01 : (open scoped Classical in
let E := fun x : ℝ => Complex.exp (Complex.I * (x:ℂ))
let M := fun y : ℝ => y * Real.log (y/(2*Real.pi*Real.exp 1))/(2*Real.pi)
∀ δ : ℝ, 0 < δ → δ < 1/4 →
let a := (4*Real.pi*δ + Real.sin (4*Real.pi*δ))/Real.pi
∀ ε : ℝ, 0 < ε → ∃ t : ℕ, ∀ T : ℕ, t ≤ T →
let n := ⌊M (2*T) - M T⌋₊
let ok := fun y : Fin n → ℝ => ∀ j, (T:ℝ) ≤ y j ∧ y j ≤ 2*T ∧
 |M (y j) - M T - (j.val:ℝ) - 1/2| ≤ δ
let V := fun y : Fin n → ℝ => ‖∑ j, E (2*y j*Real.log T)‖/(n:ℝ)
0 < n ∧ (∀ x, ok x → V x ≤ a+ε) ∧ ∃ x, ok x ∧ a-ε ≤ V x) :=
  Conjectures.TriangleLogSaving.Mbr01Proof.mbr01_main

