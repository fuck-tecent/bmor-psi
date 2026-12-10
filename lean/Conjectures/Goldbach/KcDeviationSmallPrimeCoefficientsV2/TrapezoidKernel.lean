import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

/-!
# Discrete Trapezoid Window and Damped Fourier Kernel

Provides the discrete convolution trapezoid `trapWeight a1 b1 L`, its total variation
bound `≤ 2`, discrete Abel summation, the damped Fourier kernel `trapKernel H a1 b1 L`,
its exact geometric-series factorization, its `L^1` norm bound `≤ 20 + 8 * log(H / L)`,
and exact convolution and finite Parseval correlation identities on `AddCircle 1`.
-/

namespace KcDeviation

open Real Complex MeasureTheory Set Finset Filter ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle AddCircle

/-- Discrete trapezoid weight on `(a1, b1]` with ramp width `L`:
`trapWeight a1 b1 L p = (1 / L) * #{r ∈ [0, L) : a1 + L ≤ p + r ≤ b1}`. -/
noncomputable def trapWeight (a1 b1 L p : ℕ) : ℝ :=
  (((Finset.range L).filter (fun r => a1 + L ≤ p + r ∧ p + r ≤ b1)).card : ℝ) / (L : ℝ)

lemma trapWeight_nonneg (a1 b1 L p : ℕ) : 0 ≤ trapWeight a1 b1 L p := by
  unfold trapWeight; positivity

lemma trapWeight_le_one (a1 b1 L p : ℕ) : trapWeight a1 b1 L p ≤ 1 := by
  unfold trapWeight
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · rw [div_le_one (by exact_mod_cast hL)]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range L)

lemma trapWeight_eq_zero_of_le {a1 b1 L p : ℕ} (hp : p ≤ a1) :
    trapWeight a1 b1 L p = 0 := by
  unfold trapWeight
  have h : ((Finset.range L).filter (fun r => a1 + L ≤ p + r ∧ p + r ≤ b1)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro r hr
    rw [Finset.mem_range] at hr
    omega
  simp [h]

lemma trapWeight_eq_zero_of_gt {a1 b1 L p : ℕ} (hp : b1 < p) :
    trapWeight a1 b1 L p = 0 := by
  unfold trapWeight
  have h : ((Finset.range L).filter (fun r => a1 + L ≤ p + r ∧ p + r ≤ b1)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro r _
    omega
  simp [h]

lemma trapWeight_eq_one_of_mem {a1 b1 L p : ℕ} (hL : 1 ≤ L)
    (hlo : a1 + L ≤ p) (hhi : p + L ≤ b1 + 1) :
    trapWeight a1 b1 L p = 1 := by
  unfold trapWeight
  have h : ((Finset.range L).filter (fun r => a1 + L ≤ p + r ∧ p + r ≤ b1)) = Finset.range L := by
    rw [Finset.filter_eq_self]
    intro r hr
    rw [Finset.mem_range] at hr
    omega
  rw [h, Finset.card_range]
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  exact div_self hL0

/-- Step difference identity for the discrete trapezoid numerator. -/
private lemma trapCount_step (a1 b1 L p : ℕ) :
    (((Finset.range L).filter (fun r => a1 + L ≤ (p + 1) + r ∧ (p + 1) + r ≤ b1)).card : ℝ) -
    (((Finset.range L).filter (fun r => a1 + L ≤ p + r ∧ p + r ≤ b1)).card : ℝ) =
    (if a1 + L ≤ p + L ∧ p + L ≤ b1 then (1 : ℝ) else 0) -
    (if a1 + L ≤ p ∧ p ≤ b1 then (1 : ℝ) else 0) := by
  let P : ℕ → ℝ := fun m => if a1 + L ≤ m ∧ m ≤ b1 then 1 else 0
  have hsum (k : ℕ) :
      (((Finset.range L).filter (fun r => a1 + L ≤ k + r ∧ k + r ≤ b1)).card : ℝ) =
      ∑ r ∈ Finset.range L, P (k + r) := by
    simp only [P, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  rw [hsum (p + 1), hsum p]
  have hshift : ∑ r ∈ Finset.range L, P (p + 1 + r) =
      ∑ r ∈ Finset.range L, P (p + (r + 1)) := by
    refine Finset.sum_congr rfl fun r _ => by congr 1; omega
  rw [hshift]
  have htele : ∑ r ∈ Finset.range L, (P (p + (r + 1)) - P (p + r)) = P (p + L) - P p := by
    simpa [Nat.add_zero] using Finset.sum_range_sub (fun r => P (p + r)) L
  rw [← Finset.sum_sub_distrib, htele]

/-- Total variation of `trapWeight a1 b1 L` over any finite set is at most `2`. -/
lemma trapWeight_tv_le (a1 b1 L : ℕ) (hL : 1 ≤ L) (S : Finset ℕ) :
    ∑ p ∈ S, |trapWeight a1 b1 L (p + 1) - trapWeight a1 b1 L p| ≤ 2 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hstep (p : ℕ) :
      |trapWeight a1 b1 L (p + 1) - trapWeight a1 b1 L p| ≤
      ((if a1 ≤ p ∧ p < a1 + L then (1 : ℝ) else 0) +
       (if b1 < p + L ∧ p ≤ b1 then (1 : ℝ) else 0)) / (L : ℝ) := by
    unfold trapWeight
    rw [← sub_div, abs_div, abs_of_pos hL0, trapCount_step]
    refine div_le_div_of_nonneg_right ?_ hL0.le
    by_cases h1 : a1 + L ≤ p + L ∧ p + L ≤ b1 <;>
    by_cases h2 : a1 + L ≤ p ∧ p ≤ b1
    · simp only [h1, h2, ↓reduceIte, sub_self, abs_zero]
      split_ifs <;> norm_num
    · simp only [h1, h2, ↓reduceIte, sub_zero, abs_one]
      have hpa : a1 ≤ p ∧ p < a1 + L := by omega
      simp only [hpa, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [h1, h2, ↓reduceIte, zero_sub, abs_neg, abs_one]
      have hpb : b1 < p + L ∧ p ≤ b1 := by omega
      simp only [hpb, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [h1, h2, ↓reduceIte, sub_self, abs_zero]
      split_ifs <;> norm_num
  calc ∑ p ∈ S, |trapWeight a1 b1 L (p + 1) - trapWeight a1 b1 L p|
      ≤ ∑ p ∈ S, (((if a1 ≤ p ∧ p < a1 + L then (1 : ℝ) else 0) +
          (if b1 < p + L ∧ p ≤ b1 then (1 : ℝ) else 0)) / (L : ℝ)) :=
        Finset.sum_le_sum fun p _ => hstep p
    _ = ((∑ p ∈ S, if a1 ≤ p ∧ p < a1 + L then (1 : ℝ) else 0) +
         (∑ p ∈ S, if b1 < p + L ∧ p ≤ b1 then (1 : ℝ) else 0)) / (L : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ ((L : ℝ) + (L : ℝ)) / (L : ℝ) := by
        refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) hL0.le
        · have hsub : S.filter (fun p => a1 ≤ p ∧ p < a1 + L) ⊆ Finset.Ico a1 (a1 + L) := by
            intro p hp
            rw [Finset.mem_filter] at hp
            exact Finset.mem_Ico.mpr hp.2
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hc := Finset.card_le_card hsub
          rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hc
          exact_mod_cast hc
        · have hsub : S.filter (fun p => b1 < p + L ∧ p ≤ b1) ⊆ Finset.Icc (b1 + 1 - L) b1 := by
            intro p hp
            rw [Finset.mem_filter] at hp
            exact Finset.mem_Icc.mpr ⟨by omega, hp.2.2⟩
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hc := Finset.card_le_card hsub
          have hcard : (Finset.Icc (b1 + 1 - L) b1).card ≤ L := by
            rw [Nat.card_Icc]; omega
          exact_mod_cast hc.trans hcard
    _ = 2 := by field_simp [hL0.ne']; ring

/-- Total variation of `p ↦ trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d)` is at most `4`. -/
lemma trapWeight_mul_shift_tv_le (a1 b1 L d : ℕ) (hL : 1 ≤ L) (S : Finset ℕ) :
    ∑ p ∈ S, |trapWeight a1 b1 L (p + 1) * trapWeight a1 b1 L (p + 1 + d) -
      trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d)| ≤ 4 := by
  have hpt (p : ℕ) :
      |trapWeight a1 b1 L (p + 1) * trapWeight a1 b1 L (p + 1 + d) -
        trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d)| ≤
      |trapWeight a1 b1 L (p + 1) - trapWeight a1 b1 L p| +
      |trapWeight a1 b1 L ((p + d) + 1) - trapWeight a1 b1 L (p + d)| := by
    have hsplit : trapWeight a1 b1 L (p + 1) * trapWeight a1 b1 L (p + 1 + d) -
        trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) =
        (trapWeight a1 b1 L (p + 1) - trapWeight a1 b1 L p) * trapWeight a1 b1 L (p + 1 + d) +
        trapWeight a1 b1 L p * (trapWeight a1 b1 L ((p + d) + 1) - trapWeight a1 b1 L (p + d)) := by
      have : p + 1 + d = (p + d) + 1 := by omega
      rw [this]; ring
    rw [hsplit]
    calc |(trapWeight a1 b1 L (p + 1) - trapWeight a1 b1 L p) * trapWeight a1 b1 L (p + 1 + d) +
          trapWeight a1 b1 L p * (trapWeight a1 b1 L ((p + d) + 1) - trapWeight a1 b1 L (p + d))|
        ≤ |(trapWeight a1 b1 L (p + 1) - trapWeight a1 b1 L p) * trapWeight a1 b1 L (p + 1 + d)| +
          |trapWeight a1 b1 L p * (trapWeight a1 b1 L ((p + d) + 1) - trapWeight a1 b1 L (p + d))| :=
          abs_add_le _ _
      _ = |trapWeight a1 b1 L (p + 1) - trapWeight a1 b1 L p| * |trapWeight a1 b1 L (p + 1 + d)| +
          |trapWeight a1 b1 L p| * |trapWeight a1 b1 L ((p + d) + 1) - trapWeight a1 b1 L (p + d)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |trapWeight a1 b1 L (p + 1) - trapWeight a1 b1 L p| * 1 +
          1 * |trapWeight a1 b1 L ((p + d) + 1) - trapWeight a1 b1 L (p + d)| := by
          gcongr
          · rw [abs_of_nonneg (trapWeight_nonneg _ _ _ _)]; exact trapWeight_le_one _ _ _ _
          · rw [abs_of_nonneg (trapWeight_nonneg _ _ _ _)]; exact trapWeight_le_one _ _ _ _
      _ = _ := by ring
  have h1 := trapWeight_tv_le a1 b1 L hL S
  have h2 : ∑ p ∈ S, |trapWeight a1 b1 L ((p + d) + 1) - trapWeight a1 b1 L (p + d)| ≤ 2 := by
    have hinj : Set.InjOn (fun p : ℕ => p + d) (S : Set ℕ) := fun x _ y _ h => by
      dsimp only at h; omega
    rw [← Finset.sum_image (f := fun m => |trapWeight a1 b1 L (m + 1) - trapWeight a1 b1 L m|) hinj]
    exact trapWeight_tv_le a1 b1 L hL (S.image (· + d))
  calc ∑ p ∈ S, |trapWeight a1 b1 L (p + 1) * trapWeight a1 b1 L (p + 1 + d) -
          trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d)|
      ≤ ∑ p ∈ S, (|trapWeight a1 b1 L (p + 1) - trapWeight a1 b1 L p| +
          |trapWeight a1 b1 L ((p + d) + 1) - trapWeight a1 b1 L (p + d)|) :=
        Finset.sum_le_sum fun p _ => hpt p
    _ = (∑ p ∈ S, |trapWeight a1 b1 L (p + 1) - trapWeight a1 b1 L p|) +
        (∑ p ∈ S, |trapWeight a1 b1 L ((p + d) + 1) - trapWeight a1 b1 L (p + d)|) :=
        Finset.sum_add_distrib
    _ ≤ 2 + 2 := add_le_add h1 h2
    _ = 4 := by norm_num

/-- Lower bound `‖1 - r * e(θ)‖ ≥ 4 * √r * |θ|` for `r ≥ 0` and `|θ| ≤ 1 / 2`. -/
lemma norm_one_sub_mul_exp_ge {r θ : ℝ} (hr : 0 ≤ r) (hθ : |θ| ≤ 1 / 2) :
    4 * Real.sqrt r * |θ| ≤ ‖(1 : ℂ) - (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ := by
  have hnorm_sq : ‖(1 : ℂ) - (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * (Real.sin (Real.pi * θ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) =
        (Real.cos (2 * Real.pi * θ) : ℂ) + (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I := by
      have harg : (2 * Real.pi * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp]
    have hre : ((1 : ℂ) - (r : ℂ) * ((Real.cos (2 * Real.pi * θ) : ℂ) +
        (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I)).re = 1 - r * Real.cos (2 * Real.pi * θ) := by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
      ring
    have him : ((1 : ℂ) - (r : ℂ) * ((Real.cos (2 * Real.pi * θ) : ℂ) +
        (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I)).im = -(r * Real.sin (2 * Real.pi * θ)) := by
      simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.mul_re]
      ring
    rw [hre, him]
    have hcos : Real.cos (2 * Real.pi * θ) = 1 - 2 * (Real.sin (Real.pi * θ)) ^ 2 := by
      rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.cos_two_mul']
      have := Real.sin_sq_add_cos_sq (Real.pi * θ)
      linarith
    have hsc : (Real.cos (2 * Real.pi * θ)) ^ 2 + (Real.sin (2 * Real.pi * θ)) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    nlinarith [hcos, hsc]
  have hsin : 2 * |θ| ≤ |Real.sin (Real.pi * θ)| := by
    have h1 : |Real.pi * θ| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    have h2 := Real.mul_abs_le_abs_sin h1
    rw [abs_mul, abs_of_pos Real.pi_pos] at h2
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsimp : 2 / Real.pi * (Real.pi * |θ|) = 2 * |θ| := by field_simp [hpi]
    linarith
  have hsin_sq : 4 * θ ^ 2 ≤ (Real.sin (Real.pi * θ)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hsin 2
    rw [mul_pow, sq_abs, sq_abs] at hsq
    nlinarith
  have hlhs_sq : (4 * Real.sqrt r * |θ|) ^ 2 ≤
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ ^ 2 := by
    rw [hnorm_sq]
    have h1 : (4 * Real.sqrt r * |θ|) ^ 2 = 16 * r * θ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hr, sq_abs]; ring
    rw [h1]
    nlinarith [sq_nonneg (1 - r), mul_le_mul_of_nonneg_left hsin_sq hr]
  nlinarith [norm_nonneg ((1 : ℂ) - (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))),
    show 0 ≤ 4 * Real.sqrt r * |θ| by positivity]

/-- Geometric series norm bound for any `z : ℂ` with `z ≠ 1`. -/
lemma norm_geom_sum_Icc_le {a b : ℕ} (hab : a ≤ b) {z : ℂ} (hz : z ≠ 1) :
    ‖∑ m ∈ Finset.Icc a b, z ^ m‖ ≤ (‖z‖ ^ a + ‖z‖ ^ (b + 1)) / ‖(1 : ℂ) - z‖ := by
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have htele : ((1 : ℂ) - z) * ∑ m ∈ Finset.Icc a b, z ^ m = z ^ a - z ^ (b + 1) := by
    rw [Finset.mul_sum]
    have hbij : ∑ m ∈ Finset.Icc a b, ((1 : ℂ) - z) * z ^ m =
        ∑ k ∈ Finset.range (b + 1 - a), (z ^ (a + k) - z ^ (a + (k + 1))) := by
      refine Finset.sum_nbij' (fun m => m - a) (fun k => a + k) ?_ ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro m hm; rw [Finset.mem_Icc] at hm; omega
      · intro k _; omega
      · intro m hm
        rw [Finset.mem_Icc] at hm
        have h1 : a + (m - a) = m := by omega
        have h2 : a + (m - a + 1) = m + 1 := by omega
        rw [h1, h2, pow_succ]; ring
    rw [hbij]
    have hsum := Finset.sum_range_sub (fun k : ℕ => z ^ (a + k)) (b + 1 - a)
    have hneg : ∑ k ∈ Finset.range (b + 1 - a), (z ^ (a + k) - z ^ (a + (k + 1))) =
        -(∑ k ∈ Finset.range (b + 1 - a), (z ^ (a + (k + 1)) - z ^ (a + k))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hneg, hsum, Nat.add_zero, show a + (b + 1 - a) = b + 1 by omega]; ring
  rw [le_div_iff₀ (norm_pos_iff.mpr h1z), mul_comm, ← norm_mul, htele]
  calc ‖z ^ a - z ^ (b + 1)‖ ≤ ‖z ^ a‖ + ‖z ^ (b + 1)‖ := norm_sub_le _ _
    _ = ‖z‖ ^ a + ‖z‖ ^ (b + 1) := by simp [norm_pow]

/-- Discrete Abel summation bound for `∑ p ∈ Ioc a1 b1, g p * e(p * α)`. -/
lemma abel_sum_exp_bound {a1 b1 : ℕ} (g : ℕ → ℝ) (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1)
    {α : ℝ} (hα : Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) ≠ 1) :
    ‖∑ p ∈ Finset.Ioc a1 b1, (g p : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (α : ℂ))‖ ≤
      (2 + 2 * ∑ p ∈ Finset.Ioc a1 b1, |g (p + 1) - g p|) /
        ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))‖ := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]; rw [Complex.norm_exp]; simp [Complex.mul_re]
  have h1z_pos : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hα.symm)
  by_cases hle : b1 ≤ a1
  · have hemp : Finset.Ioc a1 b1 = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  · push Not at hle
    have hpow (p : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (α : ℂ)) = z ^ p := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    simp_rw [hpow]
    let E : ℕ → ℂ := fun k => ∑ m ∈ Finset.Ioc a1 k, z ^ m
    have hE_bd (k : ℕ) : ‖E k‖ ≤ 2 / ‖(1 : ℂ) - z‖ := by
      dsimp only [E]
      by_cases hk : k ≤ a1
      · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
      · push Not at hk
        have hIoc : Finset.Ioc a1 k = Finset.Icc (a1 + 1) k := by
          ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
        rw [hIoc]
        have h := norm_geom_sum_Icc_le (a := a1 + 1) (b := k) (by omega) hα
        rwa [hz_norm, one_pow, one_pow, one_add_one_eq_two] at h
    have hE_step (p : ℕ) (hp : a1 < p) : z ^ p = E p - E (p - 1) := by
      dsimp only [E]
      have hsplit : Finset.Ioc a1 p = insert p (Finset.Ioc a1 (p - 1)) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : p ∉ Finset.Ioc a1 (p - 1) := by
        simp only [Finset.mem_Ioc, not_and]; omega
      rw [hsplit, Finset.sum_insert hnot]; ring
    have hparts : ∑ p ∈ Finset.Ioc a1 b1, (g p : ℂ) * z ^ p =
        (g b1 : ℂ) * E b1 +
        ∑ p ∈ Finset.Ioc a1 (b1 - 1), ((g p - g (p + 1) : ℝ) : ℂ) * E p := by
      have hlen : ∀ n : ℕ, ∑ p ∈ Finset.Ioc a1 (a1 + n + 1), (g p : ℂ) * z ^ p =
          (g (a1 + n + 1) : ℂ) * E (a1 + n + 1) +
          ∑ p ∈ Finset.Ioc a1 (a1 + n), ((g p - g (p + 1) : ℝ) : ℂ) * E p := by
        intro n
        induction n with
        | zero =>
          have h1 : Finset.Ioc a1 (a1 + 0 + 1) = {a1 + 1} := by
            ext m; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
          have h2 : Finset.Ioc a1 (a1 + 0) = ∅ := Finset.Ioc_eq_empty (by omega)
          rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, add_zero]
          dsimp only [E]
          rw [h1, Finset.sum_singleton]
        | succ k ih =>
          have h1 : Finset.Ioc a1 (a1 + (k + 1) + 1) =
              insert (a1 + k + 2) (Finset.Ioc a1 (a1 + k + 1)) := by
            ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have h2 : Finset.Ioc a1 (a1 + (k + 1)) =
              insert (a1 + k + 1) (Finset.Ioc a1 (a1 + k)) := by
            ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp only [Finset.mem_Ioc, not_and]; omega), ih,
            h2, Finset.sum_insert (by simp only [Finset.mem_Ioc, not_and]; omega)]
          have hz_eq := hE_step (a1 + k + 2) (by omega)
          have hsub : a1 + k + 2 - 1 = a1 + k + 1 := by omega
          rw [hsub] at hz_eq
          rw [hz_eq]
          push_cast
          have : a1 + (k + 1) + 1 = a1 + k + 2 := by omega
          rw [this]; ring
      have hb : b1 = a1 + (b1 - a1 - 1) + 1 := by omega
      have hb' : b1 - 1 = a1 + (b1 - a1 - 1) := by omega
      have h := hlen (b1 - a1 - 1)
      rwa [← hb, ← hb'] at h
    rw [hparts]
    have hsub_set : Finset.Ioc a1 (b1 - 1) ⊆ Finset.Ioc a1 b1 :=
      Finset.Ioc_subset_Ioc_right (Nat.sub_le b1 1)
    calc ‖(g b1 : ℂ) * E b1 + ∑ p ∈ Finset.Ioc a1 (b1 - 1), ((g p - g (p + 1) : ℝ) : ℂ) * E p‖
        ≤ ‖(g b1 : ℂ) * E b1‖ + ‖∑ p ∈ Finset.Ioc a1 (b1 - 1), ((g p - g (p + 1) : ℝ) : ℂ) * E p‖ :=
          norm_add_le _ _
      _ ≤ ‖(g b1 : ℂ)‖ * ‖E b1‖ +
          ∑ p ∈ Finset.Ioc a1 (b1 - 1), ‖((g p - g (p + 1) : ℝ) : ℂ) * E p‖ := by
          rw [norm_mul]; exact add_le_add_right (norm_sum_le _ _) _
      _ ≤ 1 * (2 / ‖(1 : ℂ) - z‖) +
          ∑ p ∈ Finset.Ioc a1 (b1 - 1), |g (p + 1) - g p| * (2 / ‖(1 : ℂ) - z‖) := by
          apply add_le_add
          · apply mul_le_mul _ (hE_bd b1) (norm_nonneg _) zero_le_one
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg0 b1)]
            exact hg1 b1
          · refine Finset.sum_le_sum fun p _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
            exact mul_le_mul_of_nonneg_left (hE_bd p) (abs_nonneg _)
      _ = (2 + 2 * ∑ p ∈ Finset.Ioc a1 (b1 - 1), |g (p + 1) - g p|) / ‖(1 : ℂ) - z‖ := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (2 + 2 * ∑ p ∈ Finset.Ioc a1 b1, |g (p + 1) - g p|) / ‖(1 : ℂ) - z‖ := by
          have hle_sum : ∑ p ∈ Finset.Ioc a1 (b1 - 1), |g (p + 1) - g p| ≤
              ∑ p ∈ Finset.Ioc a1 b1, |g (p + 1) - g p| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_set (fun _ _ _ => abs_nonneg _)
          exact div_le_div_of_nonneg_right (by linarith) h1z_pos.le

/-- Damped Fourier kernel associated with `trapWeight a1 b1 L`:
`trapKernel H a1 b1 L θ = ∑ p ∈ Ioc a1 b1, trapWeight(p) * exp(p / H) * fourier p θ`. -/
noncomputable def trapKernel (H : ℝ) (a1 b1 L : ℕ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  ∑ p ∈ Finset.Ioc a1 b1,
    ((trapWeight a1 b1 L p * Real.exp ((p : ℝ) / H) : ℝ) : ℂ) * fourier (p : ℤ) θ

lemma continuous_trapKernel (H : ℝ) (a1 b1 L : ℕ) : Continuous (trapKernel H a1 b1 L) := by
  unfold trapKernel
  have hgen : ∀ (s : Finset ℕ), Continuous (fun θ : AddCircle (1 : ℝ) =>
      ∑ p ∈ s, ((trapWeight a1 b1 L p * Real.exp ((p : ℝ) / H) : ℝ) : ℂ) * fourier (p : ℤ) θ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (fourier (a : ℤ)).continuous).add ih
  exact hgen _

/-- Exact product factorization of `trapKernel H a1 b1 L` into two geometric series. -/
lemma trapKernel_eq_mul {H : ℝ} (hH : 0 < H) {a1 b1 L : ℕ} (hL : 1 ≤ L) (θ : ℝ) :
    trapKernel H a1 b1 L (θ : AddCircle (1 : ℝ)) =
      ((L : ℂ)⁻¹) *
      (∑ m ∈ Finset.Icc (a1 + L) b1,
        (Complex.exp ((1 / H : ℝ) + 2 * Real.pi * Complex.I * (θ : ℂ))) ^ m) *
      (∑ r ∈ Finset.range L,
        (Complex.exp (-(1 / H : ℝ) - 2 * Real.pi * Complex.I * (θ : ℂ))) ^ r) := by
  set z1 : ℂ := Complex.exp ((1 / H : ℝ) + 2 * Real.pi * Complex.I * (θ : ℂ))
  set z2 : ℂ := Complex.exp (-(1 / H : ℝ) - 2 * Real.pi * Complex.I * (θ : ℂ))
  have hterm (m r : ℕ) (hrm : r ≤ m) :
      z1 ^ m * z2 ^ r =
      ((Real.exp (((m - r : ℕ) : ℝ) / H) : ℝ) : ℂ) * fourier ((m - r : ℕ) : ℤ) (θ : AddCircle (1 : ℝ)) := by
    dsimp only [z1, z2]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, fourier_coe_apply,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [Nat.cast_sub hrm, Int.cast_sub, Int.cast_natCast, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one, div_one]
    push_cast
    ring
  -- Expand LHS by expanding trapWeight as sum over r ∈ range L
  have hlhs : trapKernel H a1 b1 L (θ : AddCircle (1 : ℝ)) =
      ((L : ℂ)⁻¹) * ∑ p ∈ Finset.Ioc a1 b1, ∑ r ∈ Finset.range L,
        if a1 + L ≤ p + r ∧ p + r ≤ b1 then
          ((Real.exp ((p : ℝ) / H) : ℝ) : ℂ) * fourier (p : ℤ) (θ : AddCircle (1 : ℝ))
        else 0 := by
    unfold trapKernel trapWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  rw [hlhs, mul_assoc]
  congr 1
  -- Expand RHS product as double sum over (m, r) and match via m = p + r
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.Icc (a1 + L) b1) (t := Finset.range L),
    Finset.sum_comm (s := Finset.Ioc a1 b1) (t := Finset.range L)]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  -- Bijection p ↦ p + r from {p ∈ Ioc a1 b1 : a1 + L ≤ p + r ≤ b1} to Icc (a1 + L) b1
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun p => p + r) (fun m => m - r) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_Icc.mpr hp.2
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · intro p _; omega
  · intro m hm
    rw [Finset.mem_Icc] at hm; omega
  · intro p hp
    rw [Finset.mem_filter] at hp
    have h := hterm (p + r) r (by omega)
    have hsub : p + r - r = p := by omega
    rw [hsub] at h
    exact h.symm

/-- Trivial pointwise bound on `‖trapKernel H a1 b1 L (θ : AddCircle 1)‖`. -/
lemma norm_trapKernel_triv_le {H : ℝ} (hH : 1 ≤ H) {a1 b1 L : ℕ}
    (hL : 1 ≤ L) (hbH : (b1 : ℝ) ≤ H) (θ : ℝ) :
    ‖trapKernel H a1 b1 L (θ : AddCircle (1 : ℝ))‖ ≤ 3 * ((b1 - a1 - L + 1 : ℕ) : ℝ) := by
  have hH0 : 0 < H := by linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [trapKernel_eq_mul hH0 hL θ, norm_mul, norm_mul]
  set z1 : ℂ := Complex.exp ((1 / H : ℝ) + 2 * Real.pi * Complex.I * (θ : ℂ))
  set z2 : ℂ := Complex.exp (-(1 / H : ℝ) - 2 * Real.pi * Complex.I * (θ : ℂ))
  have hz1_norm : ‖z1‖ = Real.exp (1 / H) := by
    dsimp only [z1]; rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hz2_norm : ‖z2‖ = Real.exp (-(1 / H)) := by
    dsimp only [z2]; rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hexp1_le3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hS1_triv : ‖∑ m ∈ Finset.Icc (a1 + L) b1, z1 ^ m‖ ≤ 3 * ((b1 - a1 - L + 1 : ℕ) : ℝ) := by
    calc ‖∑ m ∈ Finset.Icc (a1 + L) b1, z1 ^ m‖
        ≤ ∑ m ∈ Finset.Icc (a1 + L) b1, ‖z1 ^ m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc (a1 + L) b1, (3 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [norm_pow, hz1_norm, ← Real.exp_nat_mul]
          have hm_le : (m : ℝ) ≤ H := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hm).2) hbH
          have harg : (m : ℝ) * (1 / H) ≤ 1 := by
            rw [mul_one_div]; exact (div_le_one hH0).mpr hm_le
          exact (Real.exp_le_exp.mpr harg).trans hexp1_le3
      _ ≤ 3 * ((b1 - a1 - L + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hle : b1 + 1 - (a1 + L) ≤ b1 - a1 - L + 1 := by omega
          have hleR : ((b1 + 1 - (a1 + L) : ℕ) : ℝ) ≤ ((b1 - a1 - L + 1 : ℕ) : ℝ) := by
            exact_mod_cast hle
          linarith
  have hS2_triv : ‖∑ r ∈ Finset.range L, z2 ^ r‖ ≤ (L : ℝ) := by
    calc ‖∑ r ∈ Finset.range L, z2 ^ r‖
        ≤ ∑ r ∈ Finset.range L, ‖z2 ^ r‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.range L, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_pow, hz2_norm, ← Real.exp_nat_mul]
          have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          have h1H : (0 : ℝ) < 1 / H := by positivity
          exact Real.exp_le_one_iff.mpr (by nlinarith)
      _ = (L : ℝ) := by simp
  have hinvL : ‖((L : ℂ)⁻¹)‖ = (L : ℝ)⁻¹ := by simp
  rw [hinvL]
  calc (L : ℝ)⁻¹ * ‖∑ m ∈ Finset.Icc (a1 + L) b1, z1 ^ m‖ * ‖∑ r ∈ Finset.range L, z2 ^ r‖
      ≤ (L : ℝ)⁻¹ * (3 * ((b1 - a1 - L + 1 : ℕ) : ℝ)) * (L : ℝ) := by gcongr
    _ = 3 * ((b1 - a1 - L + 1 : ℕ) : ℝ) := by field_simp [hL0.ne']

/-- Oscillatory pointwise bound on `‖trapKernel H a1 b1 L (θ : AddCircle 1)‖` for `0 < |θ| ≤ 1 / 2`. -/
lemma norm_trapKernel_osc_le {H : ℝ} (hH : 1 ≤ H) {a1 b1 L : ℕ}
    (hL : 1 ≤ L) (hLb : a1 + L ≤ b1) (hbH : (b1 : ℝ) ≤ H) {θ : ℝ}
    (hθ0 : θ ≠ 0) (hθ : |θ| ≤ 1 / 2) :
    ‖trapKernel H a1 b1 L (θ : AddCircle (1 : ℝ))‖ ≤
      min (4 / |θ|) (4 / ((L : ℝ) * θ ^ 2)) := by
  have hH0 : 0 < H := by linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have habs_pos : 0 < |θ| := abs_pos.mpr hθ0
  rw [trapKernel_eq_mul hH0 hL θ, norm_mul, norm_mul]
  set z1 : ℂ := Complex.exp ((1 / H : ℝ) + 2 * Real.pi * Complex.I * (θ : ℂ))
  set z2 : ℂ := Complex.exp (-(1 / H : ℝ) - 2 * Real.pi * Complex.I * (θ : ℂ))
  have hz1_norm : ‖z1‖ = Real.exp (1 / H) := by
    dsimp only [z1]; rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hz2_norm : ‖z2‖ = Real.exp (-(1 / H)) := by
    dsimp only [z2]; rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hexp1_le3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hexp_inv_ge : (1 / 3 : ℝ) ≤ Real.exp (-(1 / H)) := by
    have h1 : -(1 : ℝ) ≤ -(1 / H) := by
      have : 1 / H ≤ 1 := (div_le_one hH0).mpr hH
      linarith
    have h2 : Real.exp (-1) ≤ Real.exp (-(1 / H)) := Real.exp_le_exp.mpr h1
    have h3 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) hexp1_le3
    linarith
  have hS2_triv : ‖∑ r ∈ Finset.range L, z2 ^ r‖ ≤ (L : ℝ) := by
    calc ‖∑ r ∈ Finset.range L, z2 ^ r‖
        ≤ ∑ r ∈ Finset.range L, ‖z2 ^ r‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.range L, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_pow, hz2_norm, ← Real.exp_nat_mul]
          have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          have h1H : (0 : ℝ) < 1 / H := by positivity
          exact Real.exp_le_one_iff.mpr (by nlinarith)
      _ = (L : ℝ) := by simp
  have hinvL : ‖((L : ℂ)⁻¹)‖ = (L : ℝ)⁻¹ := by simp
  rw [hinvL]
  have hz1_eq : z1 = (Real.exp (1 / H) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) := by
    dsimp only [z1]; rw [Complex.exp_add, Complex.ofReal_exp]
  have hz2_eq : z2 = (Real.exp (-(1 / H)) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((-θ : ℝ) : ℂ)) := by
    dsimp only [z2]
    rw [show -(1 / H : ℝ) - 2 * Real.pi * Complex.I * (θ : ℂ) =
      ((-(1 / H) : ℝ) : ℂ) + 2 * Real.pi * Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, Complex.ofReal_exp]
  have h1z1_ge : 4 * |θ| ≤ ‖(1 : ℂ) - z1‖ := by
    rw [hz1_eq]
    have h := norm_one_sub_mul_exp_ge (Real.exp_pos (1 / H)).le hθ
    have hsq : 1 ≤ Real.sqrt (Real.exp (1 / H)) := by
      have : 1 ≤ Real.exp (1 / H) := Real.one_le_exp (by positivity)
      simpa using Real.sqrt_le_sqrt this
    nlinarith
  have h1z2_ge : 2 * |θ| ≤ ‖(1 : ℂ) - z2‖ := by
    rw [hz2_eq]
    have hθ' : |-θ| ≤ 1 / 2 := by simpa using hθ
    have h := norm_one_sub_mul_exp_ge (Real.exp_pos (-(1 / H))).le hθ'
    rw [abs_neg] at h
    have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (Real.exp (-(1 / H))) := by
      have h1 : (1 / 2 : ℝ) ^ 2 ≤ Real.exp (-(1 / H)) := by linarith
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (Real.exp (-(1 / H))) := Real.sqrt_le_sqrt h1
    nlinarith
  have hz1_ne : z1 ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at h1z1_ge; linarith
  have hz2_ne : z2 ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at h1z2_ge; linarith
  have hS1_osc : ‖∑ m ∈ Finset.Icc (a1 + L) b1, z1 ^ m‖ ≤ 4 / |θ| := by
    have h := norm_geom_sum_Icc_le hLb hz1_ne
    rw [hz1_norm] at h
    have ha_le : Real.exp (1 / H) ^ (a1 + L) ≤ 3 := by
      rw [← Real.exp_nat_mul]
      have hle : ((a1 + L : ℕ) : ℝ) ≤ H := le_trans (by exact_mod_cast hLb) hbH
      exact (Real.exp_le_exp.mpr (by rw [mul_one_div]; exact (div_le_one hH0).mpr hle)).trans hexp1_le3
    have hb_le : Real.exp (1 / H) ^ (b1 + 1) ≤ 9 := by
      rw [← Real.exp_nat_mul]
      have hle : ((b1 + 1 : ℕ) : ℝ) * (1 / H) ≤ 2 := by
        push_cast
        have : (b1 : ℝ) / H ≤ 1 := (div_le_one hH0).mpr hbH
        have : 1 / H ≤ 1 := (div_le_one hH0).mpr hH
        linarith [show ((b1 : ℝ) + 1) * (1 / H) = (b1 : ℝ) / H + 1 / H by ring]
      have hexp2 : Real.exp 2 ≤ 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      exact (Real.exp_le_exp.mpr hle).trans hexp2
    calc ‖∑ m ∈ Finset.Icc (a1 + L) b1, z1 ^ m‖
        ≤ (Real.exp (1 / H) ^ (a1 + L) + Real.exp (1 / H) ^ (b1 + 1)) / ‖(1 : ℂ) - z1‖ := h
      _ ≤ (3 + 9) / (4 * |θ|) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) h1z1_ge
      _ ≤ 4 / |θ| := by
          rw [show (3 + 9 : ℝ) / (4 * |θ|) = 3 / |θ| by ring]
          exact div_le_div_of_nonneg_right (by norm_num) habs_pos.le
  have hS2_osc : ‖∑ r ∈ Finset.range L, z2 ^ r‖ ≤ 1 / |θ| := by
    have hIcc : Finset.range L = Finset.Icc 0 (L - 1) := by
      ext r; simp only [Finset.mem_range, Finset.mem_Icc]; omega
    rw [hIcc]
    have h := norm_geom_sum_Icc_le (a := 0) (b := L - 1) (Nat.zero_le _) hz2_ne
    rw [hz2_norm, pow_zero] at h
    have hpow_le : Real.exp (-(1 / H)) ^ (L - 1 + 1) ≤ 1 := by
      rw [← Real.exp_nat_mul]
      have hLnn : (0 : ℝ) ≤ ((L - 1 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1H : (0 : ℝ) < 1 / H := by positivity
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc ‖∑ r ∈ Finset.Icc 0 (L - 1), z2 ^ r‖
        ≤ (1 + Real.exp (-(1 / H)) ^ (L - 1 + 1)) / ‖(1 : ℂ) - z2‖ := h
      _ ≤ (1 + 1) / (2 * |θ|) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) h1z2_ge
      _ = 1 / |θ| := by ring
  refine le_min ?_ ?_
  · calc (L : ℝ)⁻¹ * ‖∑ m ∈ Finset.Icc (a1 + L) b1, z1 ^ m‖ * ‖∑ r ∈ Finset.range L, z2 ^ r‖
        ≤ (L : ℝ)⁻¹ * (4 / |θ|) * (L : ℝ) := by gcongr
      _ = 4 / |θ| := by field_simp [hL0.ne']
  · calc (L : ℝ)⁻¹ * ‖∑ m ∈ Finset.Icc (a1 + L) b1, z1 ^ m‖ * ‖∑ r ∈ Finset.range L, z2 ^ r‖
        ≤ (L : ℝ)⁻¹ * (4 / |θ|) * (1 / |θ|) := by gcongr
      _ = 4 / ((L : ℝ) * θ ^ 2) := by
          rw [← sq_abs θ]; field_simp [hL0.ne', habs_pos.ne']

/-- Sharp `L^1` norm bound on `trapKernel H a1 b1 L`:
`∫ θ, ‖trapKernel H a1 b1 L θ‖ ≤ 20 + 8 * log (H / L)`. -/
theorem trapKernel_L1_le {H : ℝ} (hH : 1 ≤ H) {a1 b1 L : ℕ}
    (hL : 2 ≤ L) (h2L : a1 + 2 * L ≤ b1) (hbH : (b1 : ℝ) ≤ H) :
    ∫ θ : AddCircle (1 : ℝ), ‖trapKernel H a1 b1 L θ‖ ∂haarAddCircle ≤
      20 + 8 * Real.log (H / (L : ℝ)) := by
  have hH0 : 0 < H := by linarith
  have hL1 : 1 ≤ L := by omega
  have hLb : a1 + L ≤ b1 := by omega
  set M : ℕ := b1 - a1 - L + 1
  have hLM : L ≤ M := by dsimp only [M]; omega
  have hM_le_H : (M : ℝ) ≤ H := by
    have h1 : M ≤ b1 := by dsimp only [M]; omega
    exact le_trans (by exact_mod_cast h1) hbH
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hd1_le_d2 : (1 : ℝ) / (M : ℝ) ≤ 1 / (L : ℝ) :=
    one_div_le_one_div_of_le hL0 (by exact_mod_cast hLM)
  have hd2_le_half : (1 : ℝ) / (L : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hL)
  set f : ℝ → ℝ := fun t => ‖trapKernel H a1 b1 L (t : AddCircle (1 : ℝ))‖
  have hf_cont : Continuous f :=
    ((continuous_trapKernel H a1 b1 L).comp QuotientAddGroup.continuous_mk).norm
  have hf_even (t : ℝ) : f (-t) = f t := by
    dsimp only [f]
    have hconj : trapKernel H a1 b1 L ((-t : ℝ) : AddCircle (1 : ℝ)) =
        starRingEnd ℂ (trapKernel H a1 b1 L (t : AddCircle (1 : ℝ))) := by
      unfold trapKernel
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, Complex.conj_ofReal, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_div₀, map_ofNat, map_natCast, map_intCast, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_neg]
      ring
    rw [hconj, RCLike.norm_conj]
  haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  have hcircle : ∫ θ : AddCircle (1 : ℝ), ‖trapKernel H a1 b1 L θ‖ ∂haarAddCircle =
      2 * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), f t := by
    rw [← hvol, ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (-1 / 2 : ℝ)),
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    change ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f t = 2 * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), f t
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-1 / 2) 0)
      (hf_cont.intervalIntegrable (μ := volume) 0 (1 / 2))
    have hneg : ∫ t in (-1 / 2 : ℝ)..(0 : ℝ), f t = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), f t := by
      have h1 := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      simp only [neg_zero, show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by ring] at h1
      simp_rw [hf_even] at h1
      exact h1.symm
    linarith
  rw [hcircle]
  -- Split [0, 1/2] = [0, 1/M] ∪ [1/M, 1/L] ∪ [1/L, 1/2]
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) 0 (1 / (M : ℝ)))
    (hf_cont.intervalIntegrable (μ := volume) (1 / (M : ℝ)) (1 / (L : ℝ)))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) 0 (1 / (L : ℝ)))
    (hf_cont.intervalIntegrable (μ := volume) (1 / (L : ℝ)) (1 / 2))
  -- Region 1: [0, 1/M]
  have hI1 : ∫ t in (0 : ℝ)..(1 / (M : ℝ)), f t ≤ 3 := by
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
      (hf_cont.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (c := 3 * (M : ℝ)) (μ := volume))
      (fun t _ => norm_trapKernel_triv_le hH hL1 hbH t)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have h3 : (1 / (M : ℝ)) * (3 * (M : ℝ)) = 3 := by field_simp [hM0.ne']
    linarith
  -- Region 2: [1/M, 1/L]
  have hI2 : ∫ t in (1 / (M : ℝ))..(1 / (L : ℝ)), f t ≤ 4 * Real.log (H / (L : ℝ)) := by
    have hinv_cont : ContinuousOn (fun t : ℝ => 4 / t) (Set.uIcc (1 / (M : ℝ)) (1 / (L : ℝ))) := by
      refine continuousOn_const.div continuousOn_id fun t ht => ?_
      rw [Set.uIcc_of_le hd1_le_d2] at ht
      linarith [ht.1, show (0 : ℝ) < 1 / (M : ℝ) by positivity]
    have hmono := intervalIntegral.integral_mono_on hd1_le_d2
      (hf_cont.intervalIntegrable (μ := volume) _ _) (hinv_cont.intervalIntegrable (μ := volume))
      (fun t ht => by
        have ht0 : t ≠ 0 := by linarith [ht.1, show (0 : ℝ) < 1 / (M : ℝ) by positivity]
        have htabs : |t| = t := abs_of_pos (by linarith [ht.1, show (0 : ℝ) < 1 / (M : ℝ) by positivity])
        have hthalf : |t| ≤ 1 / 2 := by rw [htabs]; linarith [ht.2, hd2_le_half]
        have hosc := (norm_trapKernel_osc_le hH hL1 hLb hbH ht0 hthalf).trans (min_le_left _ _)
        rwa [htabs] at hosc)
    have hint_inv : ∫ t in (1 / (M : ℝ))..(1 / (L : ℝ)), (4 / t) = 4 * Real.log ((M : ℝ) / (L : ℝ)) := by
      have hrew : (fun t : ℝ => (4 : ℝ) / t) = (fun t : ℝ => 4 * t⁻¹) := by ext t; ring
      rw [hrew, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by positivity) (by positivity)]
      congr 1
      rw [show (1 / (L : ℝ)) / (1 / (M : ℝ)) = (M : ℝ) / (L : ℝ) by field_simp [hL0.ne', hM0.ne']]
    rw [hint_inv] at hmono
    have hlog_le : Real.log ((M : ℝ) / (L : ℝ)) ≤ Real.log (H / (L : ℝ)) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hM_le_H hL0.le)
    linarith
  -- Region 3: [1/L, 1/2]
  have hI3 : ∫ t in (1 / (L : ℝ))..(1 / 2 : ℝ), f t ≤ 4 := by
    have hsq_cont : ContinuousOn (fun t : ℝ => (4 / (L : ℝ)) * (t ^ 2)⁻¹)
        (Set.uIcc (1 / (L : ℝ)) (1 / 2 : ℝ)) := by
      refine continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun t ht => ?_)
      rw [Set.uIcc_of_le hd2_le_half] at ht
      have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      exact (pow_pos htpos 2).ne'
    have hmono := intervalIntegral.integral_mono_on hd2_le_half
      (hf_cont.intervalIntegrable (μ := volume) _ _) (hsq_cont.intervalIntegrable (μ := volume))
      (fun t ht => by
        have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
        have htabs : |t| = t := abs_of_pos htpos
        have hosc := (norm_trapKernel_osc_le hH hL1 hLb hbH htpos.ne' (by rw [htabs]; exact ht.2)).trans
          (min_le_right _ _)
        have hrew : 4 / ((L : ℝ) * t ^ 2) = (4 / (L : ℝ)) * (t ^ 2)⁻¹ := by ring
        linarith)
    have hint_sq : ∫ t in (1 / (L : ℝ))..(1 / 2 : ℝ), ((4 / (L : ℝ)) * (t ^ 2)⁻¹) ≤ 4 := by
      rw [intervalIntegral.integral_const_mul]
      have hderiv : ∀ t ∈ Set.uIcc (1 / (L : ℝ)) (1 / 2 : ℝ),
          HasDerivAt (fun x : ℝ => -(x⁻¹)) ((t ^ 2)⁻¹) t := fun t ht => by
        rw [Set.uIcc_of_le hd2_le_half] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le (by positivity) ht.1).ne'
        have hd : HasDerivAt (fun x : ℝ => -(x⁻¹)) (-(-(t ^ 2)⁻¹)) t :=
          HasDerivAt.neg (hasDerivAt_inv ht0)
        rwa [neg_neg] at hd
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (by
          refine (continuousOn_pow 2).inv₀ (fun t ht => ?_) |>.intervalIntegrable (μ := volume)
          rw [Set.uIcc_of_le hd2_le_half] at ht
          exact (pow_pos (lt_of_lt_of_le (by positivity) ht.1) 2).ne')
      rw [hftc]
      have hval : -(((1 / 2 : ℝ))⁻¹) - -(((1 / (L : ℝ)))⁻¹) = (L : ℝ) - 2 := by
        field_simp [hL0.ne']; ring
      rw [hval]
      have hcalc : (4 / (L : ℝ)) * ((L : ℝ) - 2) = 4 - 8 / (L : ℝ) := by
        field_simp [hL0.ne']; ring
      rw [hcalc]
      linarith [show (0 : ℝ) ≤ 8 / (L : ℝ) by positivity]
    linarith
  linarith

/-- Helper: Bochner integral of a finite sum of integrable functions. -/
private lemma integral_finset_sum_aux {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have ht_int : Integrable (fun x => ∑ i ∈ t, f i x) μ := by
      have hgen : ∀ (u : Finset ι), (∀ i ∈ u, Integrable (f i) μ) →
          Integrable (fun x => ∑ i ∈ u, f i x) μ := by
        intro u
        induction u using Finset.induction_on with
        | empty => intro _; simpa using integrable_zero α E μ
        | @insert c v hc ihv =>
          intro hfu
          simp_rw [Finset.sum_insert hc]
          exact (hfu c (Finset.mem_insert_self c v)).add
            (ihv fun i hi => hfu i (Finset.mem_insert_of_mem hi))
      exact hgen t (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [MeasureTheory.integral_add ha_int ht_int, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Convolution of a `positiveFrequencySeries f` with `trapKernel H a1 b1 L` extracts the
exact weighted finite trigonometric polynomial on `Ioc a1 b1`. -/
theorem conv_positiveFrequencySeries_trapKernel {f : ℕ → ℂ} (hf : Summable (fun n => ‖f n‖))
    (H : ℝ) (a1 b1 L : ℕ) (x : AddCircle (1 : ℝ)) :
    ∫ θ : AddCircle (1 : ℝ),
      positiveFrequencySeries f (x - θ) * trapKernel H a1 b1 L θ ∂haarAddCircle =
    ∑ p ∈ Finset.Ioc a1 b1,
      f p * ((trapWeight a1 b1 L p * Real.exp ((p : ℝ) / H) : ℝ) : ℂ) * fourier (p : ℤ) x := by
  have hf_cont : Continuous (positiveFrequencySeries f) := series_continuous hf
  have hsingle (p : ℕ) :
      ∫ θ : AddCircle (1 : ℝ),
        positiveFrequencySeries f (x - θ) * fourier (p : ℤ) θ ∂haarAddCircle =
      f p * fourier (p : ℤ) x := by
    have hshift :
        ∫ θ : AddCircle (1 : ℝ),
          positiveFrequencySeries f (x - θ) * fourier (p : ℤ) θ ∂haarAddCircle =
        fourier (p : ℤ) x *
        ∫ u : AddCircle (1 : ℝ),
          fourier (-(p : ℤ)) u * positiveFrequencySeries f u ∂haarAddCircle := by
      have h1 : ∫ θ : AddCircle (1 : ℝ),
          positiveFrequencySeries f (x - θ) * fourier (p : ℤ) θ ∂haarAddCircle =
          ∫ u : AddCircle (1 : ℝ),
          positiveFrequencySeries f u * fourier (p : ℤ) (x - u) ∂haarAddCircle := by
        have hsub := MeasureTheory.integral_sub_left_eq_self (μ := haarAddCircle)
          (fun u : AddCircle (1 : ℝ) => positiveFrequencySeries f (x - u) * fourier (p : ℤ) u) x
        have hrew : (fun u : AddCircle (1 : ℝ) =>
            positiveFrequencySeries f (x - (x - u)) * fourier (p : ℤ) (x - u)) =
            (fun u : AddCircle (1 : ℝ) =>
            positiveFrequencySeries f u * fourier (p : ℤ) (x - u)) := by
          ext u; rw [sub_sub_cancel]
        rw [hrew] at hsub
        exact hsub.symm
      rw [h1, ← MeasureTheory.integral_const_mul]
      congr 1; ext u
      have hf_sub : fourier (p : ℤ) (x - u) = fourier (p : ℤ) x * fourier (-(p : ℤ)) u := by
        obtain ⟨xR, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨uR, rfl⟩ := QuotientAddGroup.mk_surjective u
        rw [← AddCircle.coe_sub, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hf_sub]; ring
    have hcoeff : ∫ u : AddCircle (1 : ℝ),
        fourier (-(p : ℤ)) u * positiveFrequencySeries f u ∂haarAddCircle = f p := by
      have hc := series_coefficient_nat hf p
      simpa [fourierCoeff_eq_intervalIntegral, fourierCoeff, smul_eq_mul] using hc
    rw [hshift, hcoeff]; ring
  unfold trapKernel
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum_aux]
  · refine Finset.sum_congr rfl fun p _ => ?_
    have hpull :
        ∫ θ : AddCircle (1 : ℝ),
          positiveFrequencySeries f (x - θ) *
            (((trapWeight a1 b1 L p * Real.exp ((p : ℝ) / H) : ℝ) : ℂ) * fourier (p : ℤ) θ) ∂haarAddCircle =
        ((trapWeight a1 b1 L p * Real.exp ((p : ℝ) / H) : ℝ) : ℂ) *
        ∫ θ : AddCircle (1 : ℝ),
          positiveFrequencySeries f (x - θ) * fourier (p : ℤ) θ ∂haarAddCircle := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1; ext θ; ring
    rw [hpull, hsingle p]; ring
  · intro p _
    exact ((hf_cont.comp (continuous_const.sub continuous_id)).mul
      (continuous_const.mul (fourier (p : ℤ)).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

/-- Convolution of the damped Mangoldt series with `trapKernel H a1 b1 L` equals the
undamped trapezoid-windowed Mangoldt polynomial. -/
theorem conv_mangoldt_trapKernel {H : ℝ} (hH : 1 ≤ H) (a1 b1 L : ℕ) (x : AddCircle (1 : ℝ)) :
    ∫ θ : AddCircle (1 : ℝ),
      positiveFrequencySeries (mangoldtWeight H) (x - θ) * trapKernel H a1 b1 L θ ∂haarAddCircle =
    ∑ p ∈ Finset.Ioc a1 b1,
      ((ArithmeticFunction.vonMangoldt p * trapWeight a1 b1 L p : ℝ) : ℂ) * fourier (p : ℤ) x := by
  rw [conv_positiveFrequencySeries_trapKernel (mangoldtWeight_summable hH) H a1 b1 L x]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold mangoldtWeight
  rw [show ((((ArithmeticFunction.vonMangoldt p * Real.exp (-(p : ℝ) / H) : ℝ) : ℂ) *
      ((trapWeight a1 b1 L p * Real.exp ((p : ℝ) / H) : ℝ) : ℂ))) =
      ((ArithmeticFunction.vonMangoldt p * trapWeight a1 b1 L p *
        (Real.exp (-(p : ℝ) / H) * Real.exp ((p : ℝ) / H)) : ℝ) : ℂ) by push_cast; ring]
  rw [← Real.exp_add, show -(p : ℝ) / H + (p : ℝ) / H = 0 by ring, Real.exp_zero, mul_one]

/-- Exact Fourier coefficient of `‖∑ p ∈ Ioc a1 b1, a p * e(p x)‖^2` at frequency `d`. -/
theorem trig_poly_sq_fourier_coeff (a : ℕ → ℝ) (a1 b1 d : ℕ) :
    ∫ x : AddCircle (1 : ℝ),
      ((‖∑ p ∈ Finset.Ioc a1 b1, (a p : ℂ) * fourier (p : ℤ) x‖ ^ 2 : ℝ) : ℂ) *
        fourier (-(d : ℤ)) x ∂haarAddCircle =
    ((∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then a p * a (p + d) else 0 : ℝ) : ℂ) := by
  have hexpand (x : AddCircle (1 : ℝ)) :
      ((‖∑ p ∈ Finset.Ioc a1 b1, (a p : ℂ) * fourier (p : ℤ) x‖ ^ 2 : ℝ) : ℂ) *
        fourier (-(d : ℤ)) x =
      ∑ p ∈ Finset.Ioc a1 b1, ∑ q ∈ Finset.Ioc a1 b1,
        ((a p * a q : ℝ) : ℂ) * fourier ((q : ℤ) - (p : ℤ) - (d : ℤ)) x := by
    have hnorm : ((‖∑ p ∈ Finset.Ioc a1 b1, (a p : ℂ) * fourier (p : ℤ) x‖ ^ 2 : ℝ) : ℂ) =
        (∑ q ∈ Finset.Ioc a1 b1, (a q : ℂ) * fourier (q : ℤ) x) *
        starRingEnd ℂ (∑ p ∈ Finset.Ioc a1 b1, (a p : ℂ) * fourier (p : ℤ) x) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hnorm, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    have hconj_f : starRingEnd ℂ (fourier (p : ℤ) x) = fourier (-(p : ℤ)) x := by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_div₀, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [hconj_f]
    have hmul_f : fourier (q : ℤ) x * fourier (-(p : ℤ)) x * fourier (-(d : ℤ)) x =
        fourier ((q : ℤ) - (p : ℤ) - (d : ℤ)) x := by
      rw [← fourier_add, ← fourier_add]
      rfl
    calc ((a q : ℂ) * fourier (q : ℤ) x) * ((a p : ℂ) * fourier (-(p : ℤ)) x) * fourier (-(d : ℤ)) x
        = ((a p * a q : ℝ) : ℂ) * (fourier (q : ℤ) x * fourier (-(p : ℤ)) x * fourier (-(d : ℤ)) x) := by
          push_cast; ring
      _ = ((a p * a q : ℝ) : ℂ) * fourier ((q : ℤ) - (p : ℤ) - (d : ℤ)) x := by rw [hmul_f]
  simp_rw [hexpand]
  rw [integral_finset_sum_aux]
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_finset_sum_aux]
    · have horth (q : ℕ) :
          ∫ x : AddCircle (1 : ℝ),
            ((a p * a q : ℝ) : ℂ) * fourier ((q : ℤ) - (p : ℤ) - (d : ℤ)) x ∂haarAddCircle =
          if q = p + d then ((a p * a q : ℝ) : ℂ) else 0 := by
        rw [MeasureTheory.integral_const_mul]
        by_cases hq : q = p + d
        · have hz : (q : ℤ) - (p : ℤ) - (d : ℤ) = 0 := by omega
          simp [hq, hz]
        · have hnz : (q : ℤ) - (p : ℤ) - (d : ℤ) ≠ 0 := by omega
          rw [if_neg hq]
          have h0 : ∫ x : AddCircle (1 : ℝ), fourier ((q : ℤ) - (p : ℤ) - (d : ℤ)) x ∂haarAddCircle = 0 := by
            have hfc := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) (n := (q : ℤ) - (p : ℤ) - (d : ℤ))) 0
            rw [Pi.single_eq_of_ne (Ne.symm hnz)] at hfc
            simpa [fourierCoeff, fourier_zero] using hfc
          rw [h0, mul_zero]
      simp_rw [horth, Finset.sum_ite_eq']
      rw [Finset.mem_Ioc] at hp
      by_cases hpd : p + d ≤ b1
      · have hmem : p + d ∈ Finset.Ioc a1 b1 := Finset.mem_Ioc.mpr ⟨by omega, hpd⟩
        simp [hpd, hmem]
      · have hnmem : p + d ∉ Finset.Ioc a1 b1 := by simp [Finset.mem_Ioc, hpd]
        simp [hpd, hnmem]
    · intro q _
      exact (continuous_const.mul (fourier ((q : ℤ) - (p : ℤ) - (d : ℤ))).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · intro p _
    have hcont : Continuous (fun x : AddCircle (1 : ℝ) =>
        ∑ q ∈ Finset.Ioc a1 b1, ((a p * a q : ℝ) : ℂ) * fourier ((q : ℤ) - (p : ℤ) - (d : ℤ)) x) := by
      have hgen : ∀ (s : Finset ℕ), Continuous (fun x : AddCircle (1 : ℝ) =>
          ∑ q ∈ s, ((a p * a q : ℝ) : ℂ) * fourier ((q : ℤ) - (p : ℤ) - (d : ℤ)) x) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert c t hc ih =>
          simp_rw [Finset.sum_insert hc]
          exact (continuous_const.mul (fourier ((c : ℤ) - (p : ℤ) - (d : ℤ))).continuous).add ih
      exact hgen _
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end KcDeviation
