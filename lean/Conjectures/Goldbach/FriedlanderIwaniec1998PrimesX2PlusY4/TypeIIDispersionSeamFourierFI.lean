import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSeamCoreFI

/-!
# Friedlander–Iwaniec 1998 Type II Dispersion: Gaussian–Mellin & Whitney Separation

Provides the analytic separation primitives used to decouple `d ∈ [D, 2 D)` from the swapped
modulus `r = |Δ'|_odd / (p^2 * d)` in `TypeIIDispersionSeamFI.lean`:

1. **Gaussian–Mellin identity & truncation** (`gaussian_fourier_id`, `gaussian_fourier_trunc_err`):
   `exp(-u^2) = (1 / (2 √π)) ∫_{-∞}^{∞} exp(-ξ^2 / 4) exp(i ξ u) dξ` via Mathlib's
   `integral_cexp_neg_mul_sq_add_real_mul_I`, with truncation error `≤ 4 exp(-T^2 / 4)` for `T ≥ 1`.
2. **Binomial rank-1 separation of `(1 + y - x)^{i ξ}`** (`one_add_sub_cpow_approx`,
   `one_add_sub_cpow_l1_le`): for `|x|, |y| ≤ 1/9` and any `N : ℕ`, expands
   `exp(i ξ log(1 + (y - x)))` into a finite rank-1 sum of `((9 x)^{n - k}) * ((9 y)^k)`
   (each of norm `≤ 1`) with L¹ coefficient sum `≤ 2 * 2^{|ξ|}` and uniform error
   `≤ 2 * 2^{|ξ|} * (1 / 2)^N`.
3. **1D Dyadic Whitney decomposition** (`whitney_nat_diff_ge_nine_iff_existsUnique`,
   `whitney_slope_decomp`): exact unique partition of `{(p₁, p₂) ∈ ([1, M] × [-M, M])^2 : z2Det p₁ p₂ > 0}`
   into disjoint dyadic block pairs `(k, m₁, δ)` (`k < J`, `9 ≤ δ ≤ 17`) on which
   `z2Det p₁ p₂ = ((2 M + 1) * c) * p₁.1 * p₂.1 * (1 + (y - x))` with `x, y ∈ [0, 1/9]`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators
open Complex Real MeasureTheory

/-! ### Section 1: Gaussian–Mellin Identity & Truncated Integral Error -/

/-- Gaussian Fourier identity:
`exp(-u^2) = (1 / (2 √π)) * ∫ ξ : ℝ, exp(-ξ^2 / 4) * exp(i ξ u)`. -/
theorem gaussian_fourier_id (u : ℝ) :
    ((Real.exp (-(u ^ 2)) : ℝ) : ℂ) =
      ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
        ∫ ξ : ℝ, Complex.exp (-((ξ : ℂ) ^ 2) / 4) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) := by
  have hb : (0 : ℝ) < ((1 / 4 : ℂ)).re := by norm_num
  have hG := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb (-2 * u)
  -- Simplify RHS: `(π / (1/4))^(1/2) = 2 √π`
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hrhs : ((Real.pi : ℂ) / (1 / 4 : ℂ)) ^ (1 / 2 : ℂ) = ((2 * Real.sqrt Real.pi : ℝ) : ℂ) := by
    have h1 : (Real.pi : ℂ) / (1 / 4 : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h1, show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
    push_cast
    have h2 : (4 * Real.pi : ℝ) ^ ((1 : ℝ) / 2) = 2 * Real.sqrt Real.pi := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    simpa using congr_arg Complex.ofReal h2
  -- Rewrite integrand: `cexp(-(1/4) * (ξ - 2 u I)^2) = cexp(u^2) * cexp(-ξ^2/4) * cexp(I ξ u)`
  have hfun : (fun ξ : ℝ => Complex.exp (-(1 / 4 : ℂ) * ((ξ : ℂ) + ((-2 * u : ℝ) : ℂ) * Complex.I) ^ 2)) =
      (fun ξ : ℝ => Complex.exp ((u : ℂ) ^ 2) *
        (Complex.exp (-((ξ : ℂ) ^ 2) / 4) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)))) := by
    ext ξ
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(u : ℂ) ^ 2 * hI2
  rw [hfun, integral_const_mul, hrhs] at hG
  have hmul := congr_arg (fun z : ℂ => ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Complex.exp (-((u : ℂ) ^ 2)) * z) hG
  have hcancel1 : Complex.exp (-((u : ℂ) ^ 2)) * Complex.exp ((u : ℂ) ^ 2) = 1 := by
    rw [← Complex.exp_add]; simp
  have h2sq_ne : (2 * Real.sqrt Real.pi : ℂ) ≠ 0 := by
    have : 0 < 2 * Real.sqrt Real.pi := by positivity
    exact_mod_cast this.ne'
  have hL : ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Complex.exp (-((u : ℂ) ^ 2)) *
      (Complex.exp ((u : ℂ) ^ 2) *
        ∫ ξ : ℝ, Complex.exp (-((ξ : ℂ) ^ 2) / 4) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))) =
      ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
        ∫ ξ : ℝ, Complex.exp (-((ξ : ℂ) ^ 2) / 4) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) := by
    calc _ = ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
              (Complex.exp (-((u : ℂ) ^ 2)) * Complex.exp ((u : ℂ) ^ 2)) *
              ∫ ξ : ℝ, Complex.exp (-((ξ : ℂ) ^ 2) / 4) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) := by ring
      _ = _ := by rw [hcancel1, mul_one]
  have hR : ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Complex.exp (-((u : ℂ) ^ 2)) *
      ((2 * Real.sqrt Real.pi : ℝ) : ℂ) = ((Real.exp (-(u ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast
    field_simp [h2sq_ne]
  rw [hL, hR] at hmul
  exact hmul.symm

/-- Tail bound for the Gaussian integral: for `T ≥ 1`,
`∫ ξ in (Set.Icc (-T) T)ᶜ, exp(-ξ^2 / 4) ≤ 8 * exp(-T^2 / 4)`. -/
theorem gaussian_tail_compl_Icc_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ ξ in (Set.Icc (-T) T)ᶜ, Real.exp (-(ξ ^ 2) / 4) ≤ 8 * Real.exp (-(T ^ 2) / 4) := by
  have hint_all : Integrable (fun ξ : ℝ => Real.exp (-(ξ ^ 2) / 4)) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, neg_mul] using
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have hsplit : (Set.Icc (-T) T)ᶜ = Set.Iio (-T) ∪ Set.Ioi T := by
    ext ξ; simp [Set.mem_Icc, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h
    · by_cases h1 : ξ < -T
      · exact Or.inl h1
      · exact Or.inr (by linarith [h (by linarith)])
    · rcases h with h1 | h2 <;> intro hle <;> linarith
  have hdisj : Disjoint (Set.Iio (-T)) (Set.Ioi T) := Set.disjoint_left.mpr (fun ξ h1 h2 => by
    simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith)
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn]
  -- Bound `∫_{T}^{∞} exp(-ξ^2 / 4)` using `ξ^2 / 4 ≥ -T^2 / 4 + (T / 2) * ξ` for `ξ ≥ T`
  have hright : ∫ ξ in Set.Ioi T, Real.exp (-(ξ ^ 2) / 4) ≤ 4 * Real.exp (-(T ^ 2) / 4) := by
    have hdom_int : IntegrableOn (fun ξ : ℝ => Real.exp (T ^ 2 / 4) * Real.exp (-(T / 2) * ξ)) (Set.Ioi T) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(T / 2) < 0) T).const_mul _
    have hle : ∫ ξ in Set.Ioi T, Real.exp (-(ξ ^ 2) / 4) ≤
        ∫ ξ in Set.Ioi T, Real.exp (T ^ 2 / 4) * Real.exp (-(T / 2) * ξ) := by
      refine setIntegral_mono_on hint_all.integrableOn hdom_int measurableSet_Ioi (fun ξ _ => ?_)
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (ξ - T)]
    have heval : ∫ ξ in Set.Ioi T, Real.exp (T ^ 2 / 4) * Real.exp (-(T / 2) * ξ) =
        Real.exp (-(T ^ 2) / 4) * (2 / T) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(T / 2) < 0) T]
      have hexp : Real.exp (T ^ 2 / 4) * Real.exp (-(T / 2) * T) = Real.exp (-(T ^ 2) / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      have hTne : T ≠ 0 := by linarith
      calc Real.exp (T ^ 2 / 4) * (-Real.exp (-(T / 2) * T) / -(T / 2))
          = (Real.exp (T ^ 2 / 4) * Real.exp (-(T / 2) * T)) * (2 / T) := by field_simp [hTne]
        _ = Real.exp (-(T ^ 2) / 4) * (2 / T) := by rw [hexp]
    have h2T : 2 / T ≤ 4 := by
      rw [div_le_iff₀ (by linarith : 0 < T)]; linarith
    calc ∫ ξ in Set.Ioi T, Real.exp (-(ξ ^ 2) / 4)
        ≤ Real.exp (-(T ^ 2) / 4) * (2 / T) := hle.trans_eq heval
      _ ≤ Real.exp (-(T ^ 2) / 4) * 4 := mul_le_mul_of_nonneg_left h2T (Real.exp_nonneg _)
      _ = 4 * Real.exp (-(T ^ 2) / 4) := by ring
  have hleft : ∫ ξ in Set.Iio (-T), Real.exp (-(ξ ^ 2) / 4) =
      ∫ ξ in Set.Ioi T, Real.exp (-(ξ ^ 2) / 4) := by
    have h1 := integral_comp_neg_Ioi (c := T) (f := fun ξ : ℝ => Real.exp (-(ξ ^ 2) / 4))
    simp only [neg_sq] at h1
    rw [← integral_Iic_eq_integral_Iio]
    exact h1.symm
  linarith

/-- Truncated Gaussian–Mellin error bound: for any `u : ℝ` and `T ≥ 1`,
`‖exp(-u^2) - (1 / (2 √π)) * ∫ ξ in Set.Icc (-T) T, exp(-ξ^2 / 4) * exp(i ξ u)‖ ≤ 4 * exp(-T^2 / 4)`. -/
theorem gaussian_fourier_trunc_err (u : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    ‖((Real.exp (-(u ^ 2)) : ℝ) : ℂ) -
      ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
        ∫ ξ in Set.Icc (-T) T, Complex.exp (-((ξ : ℂ) ^ 2) / 4) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))‖ ≤
      4 * Real.exp (-(T ^ 2) / 4) := by
  let f : ℝ → ℂ := fun ξ => Complex.exp (-((ξ : ℂ) ^ 2) / 4) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))
  have hnorm_f : ∀ ξ : ℝ, ‖f ξ‖ = Real.exp (-(ξ ^ 2) / 4) := fun ξ => by
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-((ξ : ℂ) ^ 2) / 4).re = -(ξ ^ 2) / 4 := by
      have : -((ξ : ℂ) ^ 2) / 4 = ((-(ξ ^ 2) / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    have hre2 : (Complex.I * (ξ : ℂ) * (u : ℂ)).re = 0 := by
      rw [show Complex.I * (ξ : ℂ) * (u : ℂ) = ((ξ * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp
    rw [hre1, hre2, Real.exp_zero, mul_one]
  have hint_real : Integrable (fun ξ : ℝ => Real.exp (-(ξ ^ 2) / 4)) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, neg_mul] using
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have hcont_f : Continuous f := by
    dsimp only [f]; fun_prop
  have hint_f : Integrable f :=
    hint_real.mono' hcont_f.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => (hnorm_f ξ).le)
  have hsplit := integral_add_compl measurableSet_Icc hint_f (s := Set.Icc (-T) T)
  rw [gaussian_fourier_id u, ← hsplit, mul_add, add_sub_cancel_left]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.sqrt Real.pi))]
  have hpi1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]
  have hc_le : 1 / (2 * Real.sqrt Real.pi) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hint_le : ‖∫ ξ in (Set.Icc (-T) T)ᶜ, f ξ‖ ≤ ∫ ξ in (Set.Icc (-T) T)ᶜ, Real.exp (-(ξ ^ 2) / 4) := by
    calc ‖∫ ξ in (Set.Icc (-T) T)ᶜ, f ξ‖
        ≤ ∫ ξ in (Set.Icc (-T) T)ᶜ, ‖f ξ‖ := norm_integral_le_integral_norm _
      _ = ∫ ξ in (Set.Icc (-T) T)ᶜ, Real.exp (-(ξ ^ 2) / 4) := by simp_rw [hnorm_f]
  calc (1 / (2 * Real.sqrt Real.pi)) * ‖∫ ξ in (Set.Icc (-T) T)ᶜ, f ξ‖
      ≤ (1 / 2) * (8 * Real.exp (-(T ^ 2) / 4)) :=
        mul_le_mul hc_le (hint_le.trans (gaussian_tail_compl_Icc_le hT)) (norm_nonneg _) (by norm_num)
    _ = 4 * Real.exp (-(T ^ 2) / 4) := by ring

/-! ### Section 2: Binomial Rank-1 Separation of `(1 + (y - x))^{i ξ}` -/

/-- Upper bound `‖Ring.choose (I * ξ) n‖ ≤ (∏ k ∈ range n, (|ξ| + k)) / n!`. -/
lemma norm_ringChoose_I_mul_le (ξ : ℝ) (n : ℕ) :
    ‖Ring.choose (Complex.I * (ξ : ℂ)) n‖ ≤
      (∏ k ∈ Finset.range n, (|ξ| + (k : ℝ))) / (Nat.factorial n : ℝ) := by
  have hdesc : ∀ (a : ℂ) (m : ℕ), (descPochhammer ℤ m).smeval a = ∏ j ∈ Finset.range m, (a - (j : ℂ)) := by
    intro a m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, Finset.prod_range_succ, ih]
      simp [pow_one, pow_zero, nsmul_eq_mul]
  have hfac_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch : Ring.choose (Complex.I * (ξ : ℂ)) n =
      (∏ k ∈ Finset.range n, (Complex.I * (ξ : ℂ) - (k : ℂ))) / (Nat.factorial n : ℂ) := by
    rw [eq_div_iff hfac_ne, mul_comm, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose, hdesc]
  rw [hch, norm_div, Complex.norm_natCast, norm_prod]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) (fun k _ => ?_)
  calc ‖Complex.I * (ξ : ℂ) - (k : ℂ)‖
      ≤ ‖Complex.I * (ξ : ℂ)‖ + ‖(k : ℂ)‖ := norm_sub_le _ _
    _ = |ξ| + (k : ℝ) := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]

/-- Exact formula for `Ring.choose ((R : ℂ) + n - 1) n` on real `R ≥ 0`. -/
lemma ringChoose_add_sub_one_eq (R : ℝ) (n : ℕ) :
    Ring.choose ((R : ℂ) + (n : ℂ) - 1) n =
      (((∏ k ∈ Finset.range n, (R + (k : ℝ))) / (Nat.factorial n : ℝ) : ℝ) : ℂ) := by
  have hfac_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast
  rw [eq_div_iff hfac_ne, mul_comm, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  have hdesc : ∀ (a : ℂ) (m : ℕ), (descPochhammer ℤ m).smeval a = ∏ j ∈ Finset.range m, (a - (j : ℂ)) := by
    intro a m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, Finset.prod_range_succ, ih]
      simp [pow_one, pow_zero, nsmul_eq_mul]
  rw [hdesc, ← Finset.prod_range_reflect (fun k : ℕ => (R : ℂ) + (k : ℂ)) n]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hj_lt : j < n := Finset.mem_range.mp hj
  have hcast : ((n - 1 - j : ℕ) : ℂ) = (n : ℂ) - 1 - (j : ℂ) := by
    have : (n - 1 - j : ℕ) + 1 + j = n := by omega
    have hC : ((n - 1 - j : ℕ) : ℂ) + 1 + (j : ℂ) = (n : ℂ) := by exact_mod_cast this
    linear_combination hC
  rw [hcast]; ring

/-- For every `ξ : ℝ` and `n : ℕ`,
`(∏ k ∈ range n, (|ξ| + k)) / n! * (1 / 2)^n ≤ 2^{|ξ|}`. -/
lemma prod_abs_add_div_fac_mul_half_pow_le (ξ : ℝ) (n : ℕ) :
    ((∏ k ∈ Finset.range n, (|ξ| + (k : ℝ))) / (Nat.factorial n : ℝ)) * (1 / 2 : ℝ) ^ n ≤
      (2 : ℝ) ^ |ξ| := by
  have hfps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero ((|ξ| : ℝ) : ℂ)
  have hmem : (1 / 2 : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right]
    have hlt : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
    exact (ENNReal.ofReal_lt_one.mpr hlt).trans_eq' (by rw [ofReal_norm])
  have hsum := hfps.hasSum hmem
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hsum
  have hterm : ∀ m : ℕ,
      Ring.choose (((|ξ| : ℝ) : ℂ) + (m : ℂ) - 1) m * (1 / 2 : ℂ) ^ m =
        ((((∏ k ∈ Finset.range m, (|ξ| + (k : ℝ))) / (Nat.factorial m : ℝ)) * (1 / 2 : ℝ) ^ m : ℝ) : ℂ) := by
    intro m; rw [ringChoose_add_sub_one_eq]; push_cast; ring
  have hrhs : (1 : ℂ) / (1 - (1 / 2 : ℂ)) ^ ((|ξ| : ℝ) : ℂ) = (((2 : ℝ) ^ |ξ| : ℝ) : ℂ) := by
    have hsub : (1 : ℂ) - (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [← Complex.ofReal_one, ← Complex.ofReal_div]
    congr 1
    rw [one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num), inv_inv]
  have hsum' : HasSum (fun m : ℕ => ((((∏ k ∈ Finset.range m, (|ξ| + (k : ℝ))) / (Nat.factorial m : ℝ)) * (1 / 2 : ℝ) ^ m : ℝ) : ℂ))
      (((2 : ℝ) ^ |ξ| : ℝ) : ℂ) := by
    rw [← hrhs]
    exact hsum.congr_fun (fun m => (hterm m).symm)
  have hsumR : HasSum (fun m : ℕ => ((∏ k ∈ Finset.range m, (|ξ| + (k : ℝ))) / (Nat.factorial m : ℝ)) * (1 / 2 : ℝ) ^ m)
      ((2 : ℝ) ^ |ξ|) := by
    exact Complex.hasSum_ofReal.mp hsum'
  have hnn : ∀ m : ℕ, 0 ≤ ((∏ k ∈ Finset.range m, (|ξ| + (k : ℝ))) / (Nat.factorial m : ℝ)) * (1 / 2 : ℝ) ^ m := by
    intro m; refine mul_nonneg (div_nonneg (Finset.prod_nonneg fun k _ => by positivity) (Nat.cast_nonneg _)) (by positivity)
  rw [← hsumR.tsum_eq]
  exact hsumR.summable.le_tsum n (fun m _ => hnn m)

/-- Rank-1 binomial expansion of `cexp (I * ξ * log (1 + (y - x)))` for `|x|, |y| ≤ 1/9`
with `((9 x)^{n - k}) * ((9 y)^k)` factors (each of norm `≤ 1`) and uniform error `≤ 2 * 2^{|ξ|} * (1/2)^N`. -/
theorem one_add_sub_cpow_approx {ξ x y : ℝ} (hx : |x| ≤ 1 / 9) (hy : |y| ≤ 1 / 9) (N : ℕ) :
    ‖Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (1 + (y - x)) : ℂ)) -
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
        (Ring.choose (Complex.I * (ξ : ℂ)) n * (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * ((1 / 9 : ℝ) : ℂ) ^ n) *
          (((9 * x : ℝ) : ℂ) ^ (n - k)) * (((9 * y : ℝ) : ℂ) ^ k)‖ ≤
      2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N := by
  have ht_abs : |y - x| ≤ 2 / 9 := by
    calc |y - x| ≤ |y| + |x| := abs_sub y x
      _ ≤ 1 / 9 + 1 / 9 := add_le_add hy hx
      _ = 2 / 9 := by norm_num
  have h1t_pos : (0 : ℝ) < 1 + (y - x) := by linarith [(abs_le.mp ht_abs).1]
  -- Identify `exp(I ξ log(1 + (y - x))) = (1 + (y - x))^(I ξ)`
  have hcpow_eq : Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (1 + (y - x)) : ℂ)) =
      (1 + ((y - x : ℝ) : ℂ)) ^ (Complex.I * (ξ : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by
      have : (1 + ((y - x : ℝ) : ℂ)) = ((1 + (y - x) : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast h1t_pos.ne')]
    have hlog : Complex.log (1 + ((y - x : ℝ) : ℂ)) = (Real.log (1 + (y - x)) : ℂ) := by
      have : (1 + ((y - x : ℝ) : ℂ)) = ((1 + (y - x) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_log h1t_pos.le]
    rw [hlog, mul_comm]
  -- Binomial series for `(1 + t)^(I ξ)` at `t = y - x` (`|t| ≤ 2/9 < 1`)
  have hfps := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := Complex.I * (ξ : ℂ))
  have hmem : ((y - x : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right]
    have hlt : ‖((y - x : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    exact (ENNReal.ofReal_lt_one.mpr hlt).trans_eq' (by rw [ofReal_norm])
  have hsum := hfps.hasSum (by simpa using hmem)
  simp only [zero_add, binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hsum
  have hsum' : HasSum (fun n => Ring.choose (Complex.I * (ξ : ℂ)) n * ((y - x : ℝ) : ℂ) ^ n)
      ((1 + ((y - x : ℝ) : ℂ)) ^ (Complex.I * (ξ : ℂ))) := by
    simpa [Complex.ofReal_sub] using hsum
  -- Rewrite the `Finset.range N` finite sum using the binomial theorem on `(y - x)^n`
  have hpart_eq :
      (∑ n ∈ Finset.range N, Ring.choose (Complex.I * (ξ : ℂ)) n * ((y - x : ℝ) : ℂ) ^ n) =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
        (Ring.choose (Complex.I * (ξ : ℂ)) n * (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * ((1 / 9 : ℝ) : ℂ) ^ n) *
          (((9 * x : ℝ) : ℂ) ^ (n - k)) * (((9 * y : ℝ) : ℂ) ^ k) := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have hbin : ((y - x : ℝ) : ℂ) ^ n =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * ((y : ℂ) ^ k) * ((-x : ℂ) ^ (n - k)) := by
      have : ((y - x : ℝ) : ℂ) = (y : ℂ) + (-(x : ℂ)) := by push_cast; ring
      rw [this, add_pow]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h9 : (((1 / 9 : ℝ) : ℂ) ^ n) * (((9 * x : ℝ) : ℂ) ^ (n - k)) * (((9 * y : ℝ) : ℂ) ^ k) =
        ((x : ℂ) ^ (n - k)) * ((y : ℂ) ^ k) := by
      have hpow : (((1 / 9 : ℝ) : ℂ) ^ n) = (((1 / 9 : ℝ) : ℂ) ^ (n - k)) * (((1 / 9 : ℝ) : ℂ) ^ k) := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
      rw [hpow]
      have h1 : (((1 / 9 : ℝ) : ℂ) ^ (n - k)) * (((9 * x : ℝ) : ℂ) ^ (n - k)) = (x : ℂ) ^ (n - k) := by
        rw [← mul_pow]; congr 1; push_cast; ring
      have h2 : (((1 / 9 : ℝ) : ℂ) ^ k) * (((9 * y : ℝ) : ℂ) ^ k) = (y : ℂ) ^ k := by
        rw [← mul_pow]; congr 1; push_cast; ring
      calc (((1 / 9 : ℝ) : ℂ) ^ (n - k) * ((1 / 9 : ℝ) : ℂ) ^ k) * ((9 * x : ℝ) : ℂ) ^ (n - k) *
              ((9 * y : ℝ) : ℂ) ^ k
          = (((1 / 9 : ℝ) : ℂ) ^ (n - k) * ((9 * x : ℝ) : ℂ) ^ (n - k)) *
              (((1 / 9 : ℝ) : ℂ) ^ k * ((9 * y : ℝ) : ℂ) ^ k) := by ring
        _ = (x : ℂ) ^ (n - k) * (y : ℂ) ^ k := by rw [h1, h2]
    have hneg : (-(x : ℂ)) ^ (n - k) = (-1 : ℂ) ^ (n - k) * (x : ℂ) ^ (n - k) := by
      rw [← mul_pow]; ring_nf
    rw [show ((-x : ℂ) ^ (n - k)) = (-(x : ℂ)) ^ (n - k) by push_cast; rfl, hneg]
    calc Ring.choose (Complex.I * (ξ : ℂ)) n * ((Nat.choose n k : ℂ) * (y : ℂ) ^ k * ((-1 : ℂ) ^ (n - k) * (x : ℂ) ^ (n - k)))
        = Ring.choose (Complex.I * (ξ : ℂ)) n * (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) *
            ((x : ℂ) ^ (n - k) * (y : ℂ) ^ k) := by ring
      _ = Ring.choose (Complex.I * (ξ : ℂ)) n * (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) *
            ((((1 / 9 : ℝ) : ℂ) ^ n) * (((9 * x : ℝ) : ℂ) ^ (n - k)) * (((9 * y : ℝ) : ℂ) ^ k)) := by rw [h9]
      _ = _ := by ring
  rw [hcpow_eq, ← hpart_eq]
  -- Tail of the convergent series `∑_{n ≥ N} c_n t^n`
  have htail_sum : HasSum (fun m : ℕ => Ring.choose (Complex.I * (ξ : ℂ)) (m + N) * ((y - x : ℝ) : ℂ) ^ (m + N))
      ((1 + ((y - x : ℝ) : ℂ)) ^ (Complex.I * (ξ : ℂ)) -
        ∑ n ∈ Finset.range N, Ring.choose (Complex.I * (ξ : ℂ)) n * ((y - x : ℝ) : ℂ) ^ n) :=
    (hasSum_nat_add_iff' N).mpr hsum'
  have hterm_le : ∀ m : ℕ,
      ‖Ring.choose (Complex.I * (ξ : ℂ)) (m + N) * ((y - x : ℝ) : ℂ) ^ (m + N)‖ ≤
        (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ (m + N) := by
    intro m
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hpow_le : |y - x| ^ (m + N) ≤ (1 / 4 : ℝ) ^ (m + N) :=
      pow_le_pow_left₀ (abs_nonneg _) (ht_abs.trans (by norm_num)) _
    have h4 : (1 / 4 : ℝ) ^ (m + N) = (1 / 2 : ℝ) ^ (m + N) * (1 / 2 : ℝ) ^ (m + N) := by
      rw [← mul_pow]; norm_num
    calc ‖Ring.choose (Complex.I * (ξ : ℂ)) (m + N)‖ * |y - x| ^ (m + N)
        ≤ ((∏ k ∈ Finset.range (m + N), (|ξ| + (k : ℝ))) / (Nat.factorial (m + N) : ℝ)) * (1 / 4 : ℝ) ^ (m + N) :=
          mul_le_mul (norm_ringChoose_I_mul_le ξ (m + N)) hpow_le (pow_nonneg (abs_nonneg _) _) (by positivity)
      _ = (((∏ k ∈ Finset.range (m + N), (|ξ| + (k : ℝ))) / (Nat.factorial (m + N) : ℝ)) * (1 / 2 : ℝ) ^ (m + N)) *
            (1 / 2 : ℝ) ^ (m + N) := by rw [h4]; ring
      _ ≤ (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ (m + N) :=
          mul_le_mul_of_nonneg_right (prod_abs_add_div_fac_mul_half_pow_le ξ (m + N)) (by positivity)
  have hgeom : HasSum (fun m : ℕ => (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ (m + N))
      (2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N) := by
    have h0 : HasSum (fun m : ℕ => (1 / 2 : ℝ) ^ m) 2 := by
      have := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      norm_num at this; exact this
    have h1 := h0.mul_left ((2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N)
    convert h1 using 1
    · ext m; rw [pow_add]; ring
    · ring
  have hsb : Summable (fun m : ℕ => ‖Ring.choose (Complex.I * (ξ : ℂ)) (m + N) * ((y - x : ℝ) : ℂ) ^ (m + N)‖) :=
    hgeom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  rw [← htail_sum.tsum_eq, ← hgeom.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsb).trans (hsb.tsum_le_tsum hterm_le hgeom.summable)

/-- L¹ coefficient bound for the rank-1 binomial expansion:
`∑_{n < N} ∑_{k ≤ n} ‖c_{n, k}(ξ)‖ ≤ 2 * 2^{|ξ|}`. -/
theorem one_add_sub_cpow_l1_le (ξ : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
      ‖Ring.choose (Complex.I * (ξ : ℂ)) n * (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * ((1 / 9 : ℝ) : ℂ) ^ n‖) ≤
      2 * (2 : ℝ) ^ |ξ| := by
  have hper_n : ∀ n ∈ Finset.range N,
      (∑ k ∈ Finset.range (n + 1),
        ‖Ring.choose (Complex.I * (ξ : ℂ)) n * (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * ((1 / 9 : ℝ) : ℂ) ^ n‖) ≤
        (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ n := by
    intro n _
    have h1 : ∀ k ∈ Finset.range (n + 1),
        ‖Ring.choose (Complex.I * (ξ : ℂ)) n * (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * ((1 / 9 : ℝ) : ℂ) ^ n‖ =
          ‖Ring.choose (Complex.I * (ξ : ℂ)) n‖ * (1 / 9 : ℝ) ^ n * (Nat.choose n k : ℝ) := by
      intro k _
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
        norm_neg, norm_one, one_pow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9)]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have hsum_ch : (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)) = (2 : ℝ) ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [hsum_ch]
    have hpow : (1 / 9 : ℝ) ^ n * (2 : ℝ) ^ n ≤ (1 / 4 : ℝ) ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h4 : (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    calc ‖Ring.choose (Complex.I * (ξ : ℂ)) n‖ * (1 / 9 : ℝ) ^ n * (2 : ℝ) ^ n
        = ‖Ring.choose (Complex.I * (ξ : ℂ)) n‖ * ((1 / 9 : ℝ) ^ n * (2 : ℝ) ^ n) := by ring
      _ ≤ ((∏ k ∈ Finset.range n, (|ξ| + (k : ℝ))) / (Nat.factorial n : ℝ)) * (1 / 4 : ℝ) ^ n :=
          mul_le_mul (norm_ringChoose_I_mul_le ξ n) hpow (by positivity) (by positivity)
      _ = (((∏ k ∈ Finset.range n, (|ξ| + (k : ℝ))) / (Nat.factorial n : ℝ)) * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n := by
          rw [h4]; ring
      _ ≤ (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (prod_abs_add_div_fac_mul_half_pow_le ξ n) (by positivity)
  calc (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), _)
      ≤ ∑ n ∈ Finset.range N, (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ n := Finset.sum_le_sum hper_n
    _ = (2 : ℝ) ^ |ξ| * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ |ξ| * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
        have hrew : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
        linarith
    _ = 2 * (2 : ℝ) ^ |ξ| := by ring

/-! ### Section 3: 1D Dyadic Whitney Decomposition for `z2Det > 0` -/

/-- Monotonicity of `b / 2 ^ k - a / 2 ^ k` in `k` and factor-of-2 step bound. -/
lemma nat_div_pow_two_sub_antitone {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    b / 2 ^ (k + 1) - a / 2 ^ (k + 1) ≤ b / 2 ^ k - a / 2 ^ k ∧
    b / 2 ^ k - a / 2 ^ k ≤ 2 * (b / 2 ^ (k + 1) - a / 2 ^ (k + 1)) + 1 := by
  have h1 : b / 2 ^ (k + 1) = (b / 2 ^ k) / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have h2 : a / 2 ^ (k + 1) = (a / 2 ^ k) / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have hle : a / 2 ^ k ≤ b / 2 ^ k := Nat.div_le_div_right hab
  rw [h1, h2]
  constructor <;> omega

/-- Exact 1D dyadic Whitney decomposition on `[0, 2^J)`:
for `a, b < 2 ^ J`, `9 ≤ b - a` iff there is a unique `k < J` such that
`9 ≤ b / 2 ^ k - a / 2 ^ k` and `b / 2 ^ (k + 1) - a / 2 ^ (k + 1) ≤ 8`;
moreover, for that `k`, `b / 2 ^ k - a / 2 ^ k ≤ 17`. -/
theorem whitney_nat_diff_ge_nine_iff_existsUnique {J a b : ℕ} (ha : a < 2 ^ J) (hb : b < 2 ^ J) :
    (a ≤ b ∧ 9 ≤ b - a) ↔
      ∃! k : ℕ, k < J ∧ 9 ≤ b / 2 ^ k - a / 2 ^ k ∧ b / 2 ^ (k + 1) - a / 2 ^ (k + 1) ≤ 8 := by
  constructor
  · rintro ⟨hab, h9⟩
    have hanti : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → b / 2 ^ k₂ - a / 2 ^ k₂ ≤ b / 2 ^ k₁ - a / 2 ^ k₁ := by
      intro k₁ k₂ hle
      induction hle with
      | refl => exact le_rfl
      | @step m _ ih => exact (nat_div_pow_two_sub_antitone hab m).1.trans ih
    -- Existence: find largest `k ≤ J` with `9 ≤ b / 2^k - a / 2^k`
    have hJ0 : b / 2 ^ J - a / 2 ^ J = 0 := by
      rw [Nat.div_eq_of_lt hb, Nat.div_eq_of_lt ha]
    have hex : ∃ k < J, 9 ≤ b / 2 ^ k - a / 2 ^ k ∧ b / 2 ^ (k + 1) - a / 2 ^ (k + 1) ≤ 8 := by
      have hS_ne : ((Finset.range (J + 1)).filter (fun k => 9 ≤ b / 2 ^ k - a / 2 ^ k)).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos J), by simpa using h9⟩⟩
      set k := ((Finset.range (J + 1)).filter (fun k => 9 ≤ b / 2 ^ k - a / 2 ^ k)).max' hS_ne
      have hk_mem := Finset.max'_mem _ hS_ne
      rcases Finset.mem_filter.mp hk_mem with ⟨hk_r, hk_9⟩
      have hk_leJ : k ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_r)
      have hk_ltJ : k < J := by
        rcases eq_or_lt_of_le hk_leJ with hk_eq | hlt
        · have hk_9' : 9 ≤ b / 2 ^ k - a / 2 ^ k := hk_9
          rw [hk_eq] at hk_9'; omega
        · exact hlt
      have hk1_le8 : b / 2 ^ (k + 1) - a / 2 ^ (k + 1) ≤ 8 := by
        by_contra hgt
        have hmem1 : k + 1 ∈ (Finset.range (J + 1)).filter (fun k => 9 ≤ b / 2 ^ k - a / 2 ^ k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        have hle1 := Finset.le_max' _ (k + 1) hmem1
        omega
      exact ⟨k, hk_ltJ, hk_9, hk1_le8⟩
    rcases hex with ⟨k, hkJ, hk9, hk1⟩
    refine ⟨k, ⟨hkJ, hk9, hk1⟩, ?_⟩
    intro k' ⟨_, hk'9, hk'1⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hanti (k' + 1) k (by omega); omega
    · have := hanti (k + 1) k' (by omega); omega
  · rintro ⟨k, ⟨_, hk9, _⟩, _⟩
    have hlt : a / 2 ^ k < b / 2 ^ k := by omega
    have hab : a ≤ b := by
      by_contra hgt
      have := Nat.div_le_div_right (c := 2 ^ k) (by omega : b ≤ a)
      omega
    have hanti : b / 2 ^ k - a / 2 ^ k ≤ b - a := by
      have : ∀ m : ℕ, b / 2 ^ m - a / 2 ^ m ≤ b - a := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => exact (nat_div_pow_two_sub_antitone hab m).1.trans ih
      exact this k
    exact ⟨hab, hk9.trans hanti⟩

/-- Exact Whitney slope decomposition of `z2Det p₁ p₂` on `[1, M] × [-M, M]`:
when `9 * (2 * M + 1) * M ^ 2 < 2 ^ J`:
1. `0 < z2Det p₁ p₂ ↔ (slopeBin M J p₁ ≤ slopeBin M J p₂ ∧ 9 ≤ slopeBin M J p₂ - slopeBin M J p₁)`.
2. For the unique Whitney scale `k < J` with `m₁ = slopeBin M J p₁ / 2^k` and
   `δ = slopeBin M J p₂ / 2^k - m₁` (`9 ≤ δ ≤ 17`), letting
   `f p = ((p.2 : ℝ) / (p.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)`,
   `h = (2 ^ k : ℝ) / (2 ^ J : ℝ)`, `c = (δ : ℝ) * h`,
   `x = (f p₁ - (m₁ : ℝ) * h) / c`, `y = (f p₂ - ((m₁ + δ : ℕ) : ℝ) * h) / c`,
   we have `0 ≤ x ≤ 1/9`, `0 ≤ y ≤ 1/9`, and
   `(z2Det p₁ p₂ : ℝ) = (2 * (M : ℝ) + 1) * (p₁.1 : ℝ) * (p₂.1 : ℝ) * c * (1 + (y - x))`. -/
theorem whitney_slope_decomp {M J : ℕ} (hM : 1 ≤ M) (hJ : 9 * (2 * M + 1) * M ^ 2 < 2 ^ J)
    {p₁ p₂ : ℤ × ℤ} (hp₁u : 1 ≤ p₁.1) (hp₁uM : p₁.1 ≤ (M : ℤ)) (hp₁v : |p₁.2| ≤ (M : ℤ))
    (hp₂u : 1 ≤ p₂.1) (hp₂uM : p₂.1 ≤ (M : ℤ)) (hp₂v : |p₂.2| ≤ (M : ℤ)) :
    let a := slopeBin M J p₁
    let b := slopeBin M J p₂
    let f : ℤ × ℤ → ℝ := fun p => ((p.2 : ℝ) / (p.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)
    (a < 2 ^ J ∧ b < 2 ^ J) ∧
    (0 < z2Det p₁ p₂ ↔ a ≤ b ∧ 9 ≤ b - a) ∧
    (∀ k δ : ℕ, k < J → 9 ≤ δ → δ ≤ 17 →
      b / 2 ^ k = a / 2 ^ k + δ →
      let m₁ := a / 2 ^ k
      let h : ℝ := (2 ^ k : ℝ) / (2 ^ J : ℝ)
      let c : ℝ := (δ : ℝ) * h
      let x : ℝ := (f p₁ - (m₁ : ℝ) * h) / c
      let y : ℝ := (f p₂ - ((m₁ + δ : ℕ) : ℝ) * h) / c
      (0 ≤ x ∧ x ≤ 1 / 9) ∧ (0 ≤ y ∧ y ≤ 1 / 9) ∧
      (z2Det p₁ p₂ : ℝ) = (2 * (M : ℝ) + 1) * (p₁.1 : ℝ) * (p₂.1 : ℝ) * c * (1 + (y - x))) := by
  dsimp only
  have hJ1 : (2 * M + 1) * M ^ 2 < 2 ^ J := by nlinarith
  have hbase := slopeBin_lt_iff_z2Det_pos hM hJ1 hp₁u hp₁uM hp₁v hp₂u hp₂uM hp₂v
  refine ⟨hbase.1, ?_, ?_⟩
  · constructor
    · intro hdet
      have hlt : slopeBin M J p₁ < slopeBin M J p₂ := hbase.2.mp hdet
      refine ⟨hlt.le, ?_⟩
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hden_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by linarith
      have h2J_pos : (0 : ℝ) < (2 ^ J : ℝ) := by positivity
      have hpu1_pos : (0 : ℝ) < (p₁.1 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < p₁.1)
      have hpu2_pos : (0 : ℝ) < (p₂.1 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < p₂.1)
      have hdiff : (((p₂.2 : ℝ) / (p₂.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)) -
          (((p₁.2 : ℝ) / (p₁.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)) =
          (z2Det p₁ p₂ : ℝ) / ((2 * (M : ℝ) + 1) * (p₁.1 : ℝ) * (p₂.1 : ℝ)) := by
        unfold z2Det; push_cast; field_simp; ring
      have hdet1 : (1 : ℝ) ≤ (z2Det p₁ p₂ : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ z2Det p₁ p₂)
      have hprod_lt : 9 * ((2 * (M : ℝ) + 1) * (p₁.1 : ℝ) * (p₂.1 : ℝ)) < (2 ^ J : ℝ) := by
        have hJR : (9 * (2 * (M : ℝ) + 1) * (M : ℝ) ^ 2) < (2 ^ J : ℝ) := by exact_mod_cast hJ
        have hp1M : (p₁.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp₁uM
        have hp2M : (p₂.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp₂uM
        have h12 : (p₁.1 : ℝ) * (p₂.1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hgap : (9 : ℝ) < (2 ^ J : ℝ) * (((p₂.2 : ℝ) / (p₂.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)) -
          (2 ^ J : ℝ) * (((p₁.2 : ℝ) / (p₁.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)) := by
        rw [← mul_sub, hdiff]
        have hdenom_pos : (0 : ℝ) < (2 * (M : ℝ) + 1) * (p₁.1 : ℝ) * (p₂.1 : ℝ) := by positivity
        rw [mul_div_assoc', lt_div_iff₀ hdenom_pos]
        nlinarith
      have hf1_nn : 0 ≤ ((p₁.2 : ℝ) / (p₁.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1) := by
        have hpuR : (1 : ℝ) ≤ (p₁.1 : ℝ) := by exact_mod_cast hp₁u
        have hpvR : |(p₁.2 : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hp₁v
        have hda : |(p₁.2 : ℝ) / (p₁.1 : ℝ)| ≤ (M : ℝ) := by
          rw [abs_div, abs_of_pos hpu1_pos]; exact (div_le_self (abs_nonneg _) hpuR).trans hpvR
        exact div_nonneg (by linarith [(abs_le.mp hda).1]) hden_pos.le
      have hfl1 : (slopeBin M J p₁ : ℝ) ≤
          (2 ^ J : ℝ) * (((p₁.2 : ℝ) / (p₁.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)) :=
        Nat.floor_le (mul_nonneg h2J_pos.le hf1_nn)
      have hfl2 : (2 ^ J : ℝ) * (((p₂.2 : ℝ) / (p₂.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)) <
          (slopeBin M J p₂ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hnatR : (slopeBin M J p₁ : ℝ) + 8 < (slopeBin M J p₂ : ℝ) := by linarith
      have hnat : slopeBin M J p₁ + 8 < slopeBin M J p₂ := by exact_mod_cast hnatR
      omega
    · rintro ⟨hle, h9⟩
      exact hbase.2.mpr (by omega)
  · intro k δ hkJ hδ9 _ hdiv_eq
    set f : ℤ × ℤ → ℝ := fun p => ((p.2 : ℝ) / (p.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)
    set m₁ := slopeBin M J p₁ / 2 ^ k
    set h : ℝ := (2 ^ k : ℝ) / (2 ^ J : ℝ)
    set c : ℝ := (δ : ℝ) * h
    have hh_pos : 0 < h := by positivity
    have hδ_ge : (9 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ9
    have hc_pos : 0 < c := by positivity
    have hbin_box : ∀ (p : ℤ × ℤ), 1 ≤ p.1 → |p.2| ≤ (M : ℤ) →
        ((slopeBin M J p / 2 ^ k : ℕ) : ℝ) * h ≤ f p ∧
        f p < (((slopeBin M J p / 2 ^ k + 1 : ℕ) : ℝ)) * h := by
      intro p hpu hpv
      have hpuR : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hpu
      have hpvR : |(p.2 : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hpv
      have hden_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        linarith
      have hda : |(p.2 : ℝ) / (p.1 : ℝ)| ≤ (M : ℝ) := by
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (p.1 : ℝ))]
        exact (div_le_self (abs_nonneg _) hpuR).trans hpvR
      have hf_nn : 0 ≤ f p := div_nonneg (by linarith [(abs_le.mp hda).1]) hden_pos.le
      have hfl_le : (slopeBin M J p : ℝ) ≤ (2 ^ J : ℝ) * f p :=
        Nat.floor_le (mul_nonneg (by positivity) hf_nn)
      have hlt_fl : (2 ^ J : ℝ) * f p < (slopeBin M J p : ℝ) + 1 := Nat.lt_floor_add_one _
      have hq_le : (slopeBin M J p / 2 ^ k) * 2 ^ k ≤ slopeBin M J p := Nat.div_mul_le_self _ _
      have hq_lt : slopeBin M J p + 1 ≤ (slopeBin M J p / 2 ^ k + 1) * 2 ^ k := by
        have := Nat.lt_div_mul_add (a := slopeBin M J p) (b := 2 ^ k) (by positivity)
        linarith
      have hq_leR : ((slopeBin M J p / 2 ^ k : ℕ) : ℝ) * (2 ^ k : ℝ) ≤ (slopeBin M J p : ℝ) := by
        exact_mod_cast hq_le
      have hq_ltR : (slopeBin M J p : ℝ) + 1 ≤ ((slopeBin M J p / 2 ^ k + 1 : ℕ) : ℝ) * (2 ^ k : ℝ) := by
        exact_mod_cast hq_lt
      constructor
      · dsimp only [h]; rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ J : ℝ))]
        linarith
      · dsimp only [h]; rw [mul_div_assoc', lt_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ J : ℝ))]
        linarith
    have hb1 := hbin_box p₁ hp₁u hp₁v
    have hb2 := hbin_box p₂ hp₂u hp₂v
    rw [hdiv_eq] at hb2
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · exact div_nonneg (by linarith [hb1.1]) hc_pos.le
      · rw [div_le_iff₀ hc_pos]
        have h1 : f p₁ - (m₁ : ℝ) * h ≤ h := by
          have : (((m₁ + 1 : ℕ) : ℝ)) * h = (m₁ : ℝ) * h + h := by push_cast; ring
          linarith [hb1.2]
        have h2 : h ≤ (1 / 9 : ℝ) * c := by dsimp only [c]; nlinarith
        linarith
    · constructor
      · exact div_nonneg (by linarith [hb2.1]) hc_pos.le
      · rw [div_le_iff₀ hc_pos]
        have h1 : f p₂ - ((m₁ + δ : ℕ) : ℝ) * h ≤ h := by
          have : (((m₁ + δ + 1 : ℕ) : ℝ)) * h = ((m₁ + δ : ℕ) : ℝ) * h + h := by push_cast; ring
          linarith [hb2.2]
        have h2 : h ≤ (1 / 9 : ℝ) * c := by dsimp only [c]; nlinarith
        linarith
    · have hpu1_ne : (p₁.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : p₁.1 ≠ 0)
      have hpu2_ne : (p₂.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : p₂.1 ≠ 0)
      have hden_ne : (2 * (M : ℝ) + 1) ≠ 0 := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        linarith
      have hdiff : f p₂ - f p₁ = (z2Det p₁ p₂ : ℝ) / ((2 * (M : ℝ) + 1) * (p₁.1 : ℝ) * (p₂.1 : ℝ)) := by
        dsimp only [f]; unfold z2Det; push_cast; field_simp; ring
      have h1yx : c * (1 + ((f p₂ - ((m₁ + δ : ℕ) : ℝ) * h) / c - (f p₁ - (m₁ : ℝ) * h) / c)) = f p₂ - f p₁ := by
        field_simp [hc_pos.ne']
        push_cast; dsimp only [c]; ring
      rw [mul_assoc, h1yx, hdiff]
      field_simp [hden_ne, hpu1_ne, hpu2_ne]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
