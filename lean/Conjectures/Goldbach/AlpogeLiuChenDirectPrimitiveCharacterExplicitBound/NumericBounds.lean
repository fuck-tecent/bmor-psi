import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AlcDirectNumeric

open Complex Real

noncomputable def Bval : ℝ := Real.sqrt 35 / 2

noncomputable def s0val : ℝ := 1 / 2 + Bval

lemma Bval_pos : 0 < Bval := by
  unfold Bval
  positivity

lemma Bval_sq : Bval ^ 2 = 35 / 4 := by
  unfold Bval
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 35)]
  norm_num

lemma Bval_gt : (295 / 100 : ℝ) < Bval := by
  unfold Bval
  have h : (59 / 10 : ℝ) < Real.sqrt 35 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

lemma Bval_lt : Bval < (296 / 100 : ℝ) := by
  unfold Bval
  have h : Real.sqrt 35 < (592 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

lemma five_halves_lt_Bval : (5 / 2 : ℝ) < Bval := by
  linarith [Bval_gt]

lemma s0val_gt : (3458 / 1000 : ℝ) < s0val := by
  unfold s0val Bval
  have h : (5916 / 1000 : ℝ) < Real.sqrt 35 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

lemma s0val_lt : s0val < (3459 / 1000 : ℝ) := by
  unfold s0val Bval
  have h : Real.sqrt 35 < (5918 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

lemma three_div_ten_Bval_le : 3 / (10 * Bval) ≤ (1014186 / 10000000 : ℝ) := by
  have hB : 0 < Bval := Bval_pos
  rw [div_le_iff₀ (by positivity)]
  have hsq : ((3 : ℝ)) ^ 2 ≤ ((1014186 / 10000000 : ℝ) * (10 * Bval)) ^ 2 := by
    rw [mul_pow, mul_pow, Bval_sq]
    norm_num
  nlinarith [sq_nonneg (3 - (1014186 / 10000000 : ℝ) * (10 * Bval))]

lemma three_div_five_Bval_le : 3 / (5 * Bval) ≤ (20284 / 100000 : ℝ) := by
  have := three_div_ten_Bval_le
  have h : 3 / (5 * Bval) = 2 * (3 / (10 * Bval)) := by ring
  linarith

lemma three_div_five_Bval_ge : (2027 / 10000 : ℝ) ≤ 3 / (5 * Bval) := by
  have hB : 0 < Bval := Bval_pos
  rw [le_div_iff₀ (by positivity)]
  nlinarith [Bval_lt]

lemma am_gm_kernel_bound (γ : ℝ) :
    ‖((((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * I + 2) * (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * I + 3))‖⁻¹ ≤
      (Bval ^ 2 + γ ^ 2)⁻¹ := by
  have hden_pos : 0 < Bval ^ 2 + γ ^ 2 := by rw [Bval_sq]; positivity
  rw [norm_mul]
  have h1 : ‖((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * I + 2‖ ^ 2 = (5 / 2 : ℝ) ^ 2 + γ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  have h2 : ‖((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * I + 3‖ ^ 2 = (7 / 2 : ℝ) ^ 2 + γ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  have hsq : (Bval ^ 2 + γ ^ 2) ^ 2 ≤
      (‖((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * I + 2‖ * ‖((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * I + 3‖) ^ 2 := by
    rw [mul_pow, h1, h2, Bval_sq]
    nlinarith [sq_nonneg γ]
  have hle : Bval ^ 2 + γ ^ 2 ≤
      ‖((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * I + 2‖ * ‖((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * I + 3‖ :=
    (pow_le_pow_iff_left₀ hden_pos.le (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
  exact inv_anti₀ hden_pos hle

lemma inv_quarter_add_sq_le (γ : ℝ) :
    ((1 / 2 : ℝ) ^ 2 + γ ^ 2)⁻¹ ≤ 36 * (Bval ^ 2 + γ ^ 2)⁻¹ := by
  have h1 : 0 < (1 / 2 : ℝ) ^ 2 + γ ^ 2 := by positivity
  have h2 : 0 < Bval ^ 2 + γ ^ 2 := by rw [Bval_sq]; positivity
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h1 h2, Bval_sq]
  nlinarith [sq_nonneg γ]

private lemma log_le_div_e {u : ℝ} (hu : 0 < u) : Real.log u ≤ u / Real.exp 1 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (div_pos hu he)
  rw [Real.log_div hu.ne' he.ne', Real.log_exp] at h
  linarith

private lemma log_le_rpow_four_tenths {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ x ^ (4 / 10 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h1 := log_le_div_e (Real.rpow_pos_of_pos hx0 (4 / 10 : ℝ))
  rw [Real.log_rpow hx0] at h1
  have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hdiv : x ^ (4 / 10 : ℝ) / Real.exp 1 ≤ (10 / 27 : ℝ) * x ^ (4 / 10 : ℝ) := by
    rw [show (10 / 27 : ℝ) * x ^ (4 / 10 : ℝ) = x ^ (4 / 10 : ℝ) / (27 / 10 : ℝ) by ring]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _) (by norm_num) he.le
  linarith [Real.rpow_nonneg hx0.le (4 / 10 : ℝ)]

private lemma tail_inv_cube_sum :
    ∑' n : ℕ, (1 / ((n + 4 : ℕ) : ℝ) ^ (3 : ℕ)) ≤ (1 / 18 : ℝ) := by
  have htele : ∀ n : ℕ, (1 / ((n + 4 : ℕ) : ℝ) ^ (3 : ℕ)) ≤
      (1 / (2 * ((n + 3 : ℕ) : ℝ) ^ 2) - 1 / (2 * ((n + 4 : ℕ) : ℝ) ^ 2)) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hn4 : (0 : ℝ) < (n : ℝ) + 4 := by positivity
    push_cast
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) + 3), sq_nonneg ((n : ℝ) + 4)]
  have hs_rhs : HasSum (fun n : ℕ =>
      (1 / (2 * ((n + 3 : ℕ) : ℝ) ^ 2) - 1 / (2 * ((n + 4 : ℕ) : ℝ) ^ 2))) (1 / 18 : ℝ) := by
    have ht : Filter.Tendsto (fun N : ℕ =>
        ∑ n ∈ Finset.range N, (1 / (2 * ((n + 3 : ℕ) : ℝ) ^ 2) - 1 / (2 * ((n + 4 : ℕ) : ℝ) ^ 2)))
        Filter.atTop (nhds (1 / 18 : ℝ)) := by
      have heq : ∀ N : ℕ,
          ∑ n ∈ Finset.range N,
            (1 / (2 * ((n + 3 : ℕ) : ℝ) ^ 2) - 1 / (2 * ((n + 4 : ℕ) : ℝ) ^ 2)) =
          (1 / 18 : ℝ) - 1 / (2 * ((N + 3 : ℕ) : ℝ) ^ 2) := by
        intro N
        induction N with
        | zero => norm_num
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      simp_rw [heq]
      have h0 : Filter.Tendsto (fun N : ℕ => 1 / (2 * ((N + 3 : ℕ) : ℝ) ^ 2))
          Filter.atTop (nhds (0 : ℝ)) := by
        have h1 : Filter.Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
        refine squeeze_zero (fun N => by positivity) (fun N => ?_) h1
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      simpa using tendsto_const_nhds.sub h0
    exact (hasSum_iff_tendsto_nat_of_nonneg (fun n => by
      have hlt : 2 * ((n + 3 : ℕ) : ℝ) ^ 2 ≤ 2 * ((n + 4 : ℕ) : ℝ) ^ 2 := by
        gcongr
        omega
      have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 * ((n + 3 : ℕ) : ℝ) ^ 2) hlt
      linarith) _).mpr ht
  have hs_lhs : Summable (fun n : ℕ => 1 / ((n + 4 : ℕ) : ℝ) ^ (3 : ℕ)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) htele hs_rhs.summable
  exact (hs_lhs.tsum_le_tsum htele hs_rhs.summable).trans_eq hs_rhs.tsum_eq

theorem vonMangoldt_rpow_s0val_le :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s0val) ∧
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s0val ≤ (15 / 100 : ℝ) := by
  have hs0 : (34 / 10 : ℝ) ≤ s0val := by linarith [s0val_gt]
  have hterm_le : ∀ n : ℕ, 4 ≤ n →
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s0val ≤ 1 / (n : ℝ) ^ (3 : ℕ) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hlam : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 10 : ℝ) := log_le_rpow_four_tenths hn1
    have hpow : (n : ℝ) ^ (34 / 10 : ℝ) ≤ (n : ℝ) ^ s0val :=
      Real.rpow_le_rpow_of_exponent_le hn1 hs0
    calc
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s0val
          ≤ (n : ℝ) ^ (4 / 10 : ℝ) / (n : ℝ) ^ (34 / 10 : ℝ) :=
        div_le_div₀ (by positivity) (hlam.trans hlog) (Real.rpow_pos_of_pos hn0 _) hpow
      _ = 1 / (n : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, show (34 / 10 : ℝ) = (4 / 10 : ℝ) + ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_add hn0]
        field_simp [ (Real.rpow_pos_of_pos hn0 _).ne' ]
  have htail_sum : Summable (fun n : ℕ => 1 / ((n + 4 : ℕ) : ℝ) ^ (3 : ℕ)) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)).comp_injective
      (fun a b (hab : a + 4 = b + 4) => by omega)
    simpa [Function.comp_def, one_div] using h
  have hshift_sum : Summable (fun n : ℕ =>
      ArithmeticFunction.vonMangoldt (n + 4) / ((n + 4 : ℕ) : ℝ) ^ s0val) :=
    Summable.of_nonneg_of_le (fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      (fun n => hterm_le (n + 4) (by omega)) htail_sum
  have hfull_sum : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s0val) :=
    (summable_nat_add_iff 4).mp hshift_sum
  refine ⟨hfull_sum, ?_⟩
  rw [← hfull_sum.sum_add_tsum_nat_add 4]
  have htail_le : ∑' n : ℕ, ArithmeticFunction.vonMangoldt (n + 4) / ((n + 4 : ℕ) : ℝ) ^ s0val ≤
      (1 / 18 : ℝ) :=
    (hshift_sum.tsum_le_tsum (fun n => hterm_le (n + 4) (by omega)) htail_sum).trans tail_inv_cube_sum
  have hhead : ∑ n ∈ Finset.range 4, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s0val =
      Real.log 2 / (2 : ℝ) ^ s0val + Real.log 3 / (3 : ℝ) ^ s0val := by
    simp [Finset.sum_range_succ, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
  have h2pow : (105 / 10 : ℝ) ≤ (2 : ℝ) ^ s0val := by
    have h1 : (2 : ℝ) ^ (34 / 10 : ℝ) ≤ (2 : ℝ) ^ s0val :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hs0
    have h2 : (105 / 10 : ℝ) ^ (5 : ℕ) ≤ ((2 : ℝ) ^ (34 / 10 : ℝ)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (34 / 10 : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (105 / 10 : ℝ) ≤ (2 : ℝ) ^ (34 / 10 : ℝ) :=
      (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 105 / 10)
        (Real.rpow_nonneg (by norm_num) _) (by norm_num : 5 ≠ 0)).mp h2
    linarith
  have h3pow : (41 : ℝ) ≤ (3 : ℝ) ^ s0val := by
    have h1 : (3 : ℝ) ^ (34 / 10 : ℝ) ≤ (3 : ℝ) ^ s0val :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hs0
    have h2 : (41 : ℝ) ^ (5 : ℕ) ≤ ((3 : ℝ) ^ (34 / 10 : ℝ)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (34 / 10 : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (41 : ℝ) ≤ (3 : ℝ) ^ (34 / 10 : ℝ) :=
      (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 41)
        (Real.rpow_nonneg (by norm_num) _) (by norm_num : 5 ≠ 0)).mp h2
    linarith
  have hlog2 : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog3 : Real.log 3 < (112 / 100 : ℝ) := by
    have h3 : (3 : ℝ) < (2 : ℝ) ^ (16 / 10 : ℝ) := by
      have : (3 : ℝ) ^ (5 : ℕ) < ((2 : ℝ) ^ (16 / 10 : ℝ)) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (16 / 10 : ℝ)), ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (pow_lt_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 3)
        (Real.rpow_nonneg (by norm_num) _) (by norm_num : 5 ≠ 0)).mp this
    have h4 := Real.log_lt_log (by norm_num) h3
    rw [Real.log_rpow (by norm_num)] at h4
    linarith [Real.log_two_lt_d9]
  have ht2 : Real.log 2 / (2 : ℝ) ^ s0val ≤ (7 / 105 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have ht3 : Real.log 3 / (3 : ℝ) ^ s0val ≤ (112 / 4100 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  rw [hhead]
  linarith

theorem nonprincipal_const_slack :
    (15 / 100 : ℝ) - Real.log Real.pi / 2 + Real.log ((s0val + 1) / 2) / 2 ≤ -(1 / 50 : ℝ) := by
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have h1 : (s0val + 1) / 2 ≤ (223 / 100 : ℝ) := by linarith [s0val_lt]
  have hquot : (s0val + 1) / 2 / Real.pi ≤ (223 / 314 : ℝ) := by
    rw [show (223 / 314 : ℝ) = (223 / 100) / (314 / 100) by norm_num]
    exact div_le_div₀ (by norm_num) h1 (by norm_num) hpi.le
  have hlog : Real.log ((s0val + 1) / 2) - Real.log Real.pi ≤ Real.log (223 / 314 : ℝ) := by
    have hnum_pos : 0 < (s0val + 1) / 2 := by linarith [s0val_gt]
    rw [← Real.log_div hnum_pos.ne' Real.pi_ne_zero]
    exact Real.log_le_log (div_pos hnum_pos Real.pi_pos) hquot
  have hlog_num : Real.log (223 / 314 : ℝ) ≤ -(34 / 100 : ℝ) := by
    have hinv : (314 / 223 : ℝ) = (223 / 314 : ℝ)⁻¹ := by norm_num
    have hexp : Real.exp (34 / 100 : ℝ) ≤ (314 / 223 : ℝ) := by
      have hle := Real.exp_bound (x := (34 / 100 : ℝ)) (n := 4)
        (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
      rw [abs_le] at hle
      have hsum : ∑ m ∈ Finset.range 4, (34 / 100 : ℝ) ^ m / (m.factorial : ℝ) =
          1 + 34 / 100 + (34 / 100) ^ 2 / 2 + (34 / 100) ^ 3 / 6 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      have hrem := hle.2
      rw [hsum, abs_of_nonneg (by norm_num)] at hrem
      linarith
    have h2 : (34 / 100 : ℝ) ≤ Real.log (314 / 223 : ℝ) := by
      rw [← Real.log_exp (34 / 100 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) hexp
    rw [hinv, Real.log_inv] at h2
    linarith
  linarith

theorem principal_zero_row_coeff :
    (3 / (5 * Bval)) *
      (1 / s0val + 1 / (s0val - 1) - Real.log Real.pi / 2 + Real.log (s0val / 2) / 2) ≤
      (808 / 10000 : ℝ) := by
  have hs0 : (3458 / 1000 : ℝ) < s0val := s0val_gt
  have hs0u : s0val < (3459 / 1000 : ℝ) := s0val_lt
  have hinv1 : 1 / s0val ≤ (1000 / 3458 : ℝ) := by
    rw [show (1000 / 3458 : ℝ) = 1 / (3458 / 1000) by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) hs0.le
  have hinv2 : 1 / (s0val - 1) ≤ (1000 / 2458 : ℝ) := by
    rw [show (1000 / 2458 : ℝ) = 1 / (2458 / 1000) by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hquot : (s0val / 2) / Real.pi ≤ (173 / 314 : ℝ) := by
    have hnum : s0val / 2 ≤ (173 / 100 : ℝ) := by linarith
    rw [show (173 / 314 : ℝ) = (173 / 100) / (314 / 100) by norm_num]
    exact div_le_div₀ (by norm_num) hnum (by norm_num) hpi.le
  have hlog : Real.log (s0val / 2) - Real.log Real.pi ≤ Real.log (173 / 314 : ℝ) := by
    have hnum_pos : 0 < s0val / 2 := by linarith
    rw [← Real.log_div hnum_pos.ne' Real.pi_ne_zero]
    exact Real.log_le_log (div_pos hnum_pos Real.pi_pos) hquot
  have hlog_num : Real.log (173 / 314 : ℝ) ≤ -(596 / 1000 : ℝ) := by
    have hexp : Real.exp (596 / 1000 : ℝ) ≤ (314 / 173 : ℝ) := by
      have hle := Real.exp_bound (x := (596 / 1000 : ℝ)) (n := 5)
        (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
      rw [abs_le] at hle
      have hsum : ∑ m ∈ Finset.range 5, (596 / 1000 : ℝ) ^ m / (m.factorial : ℝ) =
          1 + 596 / 1000 + (596 / 1000) ^ 2 / 2 + (596 / 1000) ^ 3 / 6 + (596 / 1000) ^ 4 / 24 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      have hrem := hle.2
      rw [hsum, abs_of_nonneg (by norm_num)] at hrem
      linarith
    have h2 : (596 / 1000 : ℝ) ≤ Real.log (314 / 173 : ℝ) := by
      rw [← Real.log_exp (596 / 1000 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) hexp
    have hinv : (314 / 173 : ℝ) = (173 / 314 : ℝ)⁻¹ := by norm_num
    rw [hinv, Real.log_inv] at h2
    linarith
  have hinside :
      1 / s0val + 1 / (s0val - 1) - Real.log Real.pi / 2 + Real.log (s0val / 2) / 2 ≤
      (1000 / 3458 + 1000 / 2458 - 596 / 2000 : ℝ) := by
    linarith
  have hc : 3 / (5 * Bval) ≤ (20284 / 100000 : ℝ) := three_div_five_Bval_le
  have hBpos : 0 < 3 / (5 * Bval) := div_pos (by norm_num) (mul_pos (by norm_num) Bval_pos)
  have h1 : (3 / (5 * Bval)) *
      (1 / s0val + 1 / (s0val - 1) - Real.log Real.pi / 2 + Real.log (s0val / 2) / 2) ≤
      (20284 / 100000 : ℝ) * (1000 / 3458 + 1000 / 2458 - 596 / 2000 : ℝ) := by
    by_cases hnn : 0 ≤ 1 / s0val + 1 / (s0val - 1) - Real.log Real.pi / 2 + Real.log (s0val / 2) / 2
    · exact mul_le_mul hc hinside hnn (by norm_num)
    · have hlt : 1 / s0val + 1 / (s0val - 1) - Real.log Real.pi / 2 + Real.log (s0val / 2) / 2 < 0 :=
        lt_of_not_ge hnn
      have hneg : (3 / (5 * Bval)) *
          (1 / s0val + 1 / (s0val - 1) - Real.log Real.pi / 2 + Real.log (s0val / 2) / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hBpos.le hlt.le
      linarith
  linarith

theorem deletion_budget_le_small_sqrt {N : ℕ} {Y : ℝ}
    (hN : 4 * 10 ^ 18 ≤ N) (hY : 2 ≤ Y) (hYN : Y ≤ (N : ℝ) ^ (45 / 100 : ℝ)) :
    let L := Real.log (N : ℝ)
    let P : ℝ := 4 / 45
    (3 * Real.log 4) / (5 * (N : ℝ) ^ 2) * (Y ^ 3 + Y ^ 5) +
      P * Real.log 4 * ((N : ℝ) ^ (1 / 3 : ℝ) + (L / Real.log 2) * (N : ℝ) ^ (1 / 4 : ℝ)) +
      P * L ^ 2 / Real.log 2 ≤ (8 / 10000 : ℝ) * Real.sqrt (N : ℝ) := by
  dsimp only
  have hNr : (4 * 10 ^ 18 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hsqrt_eq : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog4 : Real.log 4 < (14 / 10 : ℝ) := by
    have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    linarith
  have hN_pow_sixth : (1000 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
    have h1 : (1000 : ℝ) ^ (6 : ℕ) ≤ ((N : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 6 : ℝ)), ← Real.rpow_mul hNpos.le]
      norm_num
      linarith
    exact (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 1000)
      (Real.rpow_nonneg hNpos.le _) (by norm_num : 6 ≠ 0)).mp h1
  have hN_pow_quarter : (40000 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (40000 : ℝ) ^ (4 : ℕ) ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hNpos.le]
      norm_num
      linarith
    exact (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 40000)
      (Real.rpow_nonneg hNpos.le _) (by norm_num : 4 ≠ 0)).mp h1
  have hN_pow_3_16 : (3000 : ℝ) ≤ (N : ℝ) ^ (3 / 16 : ℝ) := by
    have h1 : (3000 : ℝ) ^ (16 : ℕ) ≤ ((N : ℝ) ^ (3 / 16 : ℝ)) ^ (16 : ℕ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (3 / 16 : ℝ)), ← Real.rpow_mul hNpos.le]
      rw [show (3 / 16 : ℝ) * ((16 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : (4 * 10 ^ 18 : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hNr 3
      linarith
    exact (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 3000)
      (Real.rpow_nonneg hNpos.le _) (by norm_num : 16 ≠ 0)).mp h1
  have hL_le16 : Real.log (N : ℝ) ≤ 6 * (N : ℝ) ^ (1 / 16 : ℝ) := by
    have h1 := log_le_div_e (Real.rpow_pos_of_pos hNpos (1 / 16 : ℝ))
    rw [Real.log_rpow hNpos] at h1
    have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hdiv : (N : ℝ) ^ (1 / 16 : ℝ) / Real.exp 1 ≤ (10 / 27 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) := by
      rw [show (10 / 27 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) = (N : ℝ) ^ (1 / 16 : ℝ) / (27 / 10 : ℝ) by ring]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hNpos.le _) (by norm_num) he.le
    linarith [Real.rpow_nonneg hNpos.le (1 / 16 : ℝ)]
  have hL_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have h1 : (3 * Real.log 4) / (5 * (N : ℝ) ^ 2) * (Y ^ 3 + Y ^ 5) ≤
      (1 / 10000 : ℝ) * Real.sqrt (N : ℝ) := by
    have hY3 : Y ^ 3 ≤ Y ^ 5 := by
      have : (1 : ℝ) ≤ Y ^ 2 := by nlinarith
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Y) 3]
    have hY5 : Y ^ 5 ≤ (N : ℝ) ^ (9 / 4 : ℝ) := by
      have hpow := pow_le_pow_left₀ (by linarith) hYN 5
      rw [← Real.rpow_natCast ((N : ℝ) ^ (45 / 100 : ℝ)), ← Real.rpow_mul hNpos.le] at hpow
      rwa [show (45 / 100 : ℝ) * ((5 : ℕ) : ℝ) = (9 / 4 : ℝ) by norm_num] at hpow
    have hdiv : (N : ℝ) ^ (9 / 4 : ℝ) / (N : ℝ) ^ 2 = (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hNpos]
      norm_num
    have hq : 40000 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [hsqrt_eq, show (1 / 2 : ℝ) = (1 / 4 : ℝ) + (1 / 4 : ℝ) by norm_num, Real.rpow_add hNpos]
      exact mul_le_mul_of_nonneg_right hN_pow_quarter (Real.rpow_nonneg hNpos.le _)
    have hcomb : (3 * Real.log 4) / (5 * (N : ℝ) ^ 2) * (Y ^ 3 + Y ^ 5) ≤
        (42 / 25 : ℝ) * ((N : ℝ) ^ (9 / 4 : ℝ) / (N : ℝ) ^ 2) := by
      have hrew : (3 * Real.log 4) / (5 * (N : ℝ) ^ 2) * (Y ^ 3 + Y ^ 5) =
          (3 * Real.log 4 / 5) * ((Y ^ 3 + Y ^ 5) / (N : ℝ) ^ 2) := by ring
      rw [hrew]
      have ha : 3 * Real.log 4 / 5 ≤ (21 / 25 : ℝ) := by linarith
      have hb : (Y ^ 3 + Y ^ 5) / (N : ℝ) ^ 2 ≤ 2 * ((N : ℝ) ^ (9 / 4 : ℝ) / (N : ℝ) ^ 2) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hmul := mul_le_mul ha hb (by positivity) (by norm_num)
      linarith
    rw [hdiv] at hcomb
    linarith
  have h2 : (4 / 45 : ℝ) * Real.log 4 * (N : ℝ) ^ (1 / 3 : ℝ) ≤
      (2 / 10000 : ℝ) * Real.sqrt (N : ℝ) := by
    have hq : 1000 * (N : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [hsqrt_eq, show (1 / 2 : ℝ) = (1 / 6 : ℝ) + (1 / 3 : ℝ) by norm_num, Real.rpow_add hNpos]
      exact mul_le_mul_of_nonneg_right hN_pow_sixth (Real.rpow_nonneg hNpos.le _)
    have h3 : (4 / 45 : ℝ) * Real.log 4 * (N : ℝ) ^ (1 / 3 : ℝ) ≤
        (56 / 450 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
      nlinarith [Real.rpow_nonneg hNpos.le (1 / 3 : ℝ)]
    linarith [Real.rpow_nonneg hNpos.le (1 / 3 : ℝ)]
  have h3 : (4 / 45 : ℝ) * Real.log 4 * ((Real.log (N : ℝ) / Real.log 2) * (N : ℝ) ^ (1 / 4 : ℝ)) ≤
      (4 / 10000 : ℝ) * Real.sqrt (N : ℝ) := by
    have hLdiv : Real.log (N : ℝ) / Real.log 2 ≤ 9 * (N : ℝ) ^ (1 / 16 : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.rpow_nonneg hNpos.le (1 / 16 : ℝ)]
    have hprod : (Real.log (N : ℝ) / Real.log 2) * (N : ℝ) ^ (1 / 4 : ℝ) ≤
        9 * (N : ℝ) ^ (5 / 16 : ℝ) := by
      calc
        (Real.log (N : ℝ) / Real.log 2) * (N : ℝ) ^ (1 / 4 : ℝ)
            ≤ (9 * (N : ℝ) ^ (1 / 16 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hLdiv (Real.rpow_nonneg hNpos.le _)
        _ = 9 * (N : ℝ) ^ (5 / 16 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]; norm_num
    have hq : 3000 * (N : ℝ) ^ (5 / 16 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [hsqrt_eq, show (1 / 2 : ℝ) = (3 / 16 : ℝ) + (5 / 16 : ℝ) by norm_num, Real.rpow_add hNpos]
      exact mul_le_mul_of_nonneg_right hN_pow_3_16 (Real.rpow_nonneg hNpos.le _)
    have hstep : (4 / 45 : ℝ) * Real.log 4 * ((Real.log (N : ℝ) / Real.log 2) * (N : ℝ) ^ (1 / 4 : ℝ)) ≤
        (56 / 450 : ℝ) * (9 * (N : ℝ) ^ (5 / 16 : ℝ)) := by
      exact mul_le_mul (by linarith) hprod (by positivity) (by norm_num)
    linarith [Real.rpow_nonneg hNpos.le (5 / 16 : ℝ)]
  have h4 : (4 / 45 : ℝ) * Real.log (N : ℝ) ^ 2 / Real.log 2 ≤
      (1 / 10000 : ℝ) * Real.sqrt (N : ℝ) := by
    have hsq : Real.log (N : ℝ) ^ 2 ≤ 36 * (N : ℝ) ^ (1 / 8 : ℝ) := by
      calc
        Real.log (N : ℝ) ^ 2 ≤ (6 * (N : ℝ) ^ (1 / 16 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hL_nonneg hL_le16 2
        _ = 36 * ((N : ℝ) ^ (1 / 16 : ℝ)) ^ (2 : ℕ) := by ring
        _ = 36 * (N : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 16 : ℝ)), ← Real.rpow_mul hNpos.le]; norm_num
    have hN_pow_3_8 : (1000000 : ℝ) ≤ (N : ℝ) ^ (3 / 8 : ℝ) := by
      have h1 : (1000000 : ℝ) ^ (8 : ℕ) ≤ ((N : ℝ) ^ (3 / 8 : ℝ)) ^ (8 : ℕ) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (3 / 8 : ℝ)), ← Real.rpow_mul hNpos.le]
        rw [show (3 / 8 : ℝ) * ((8 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have : (4 * 10 ^ 18 : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) hNr 3
        linarith
      exact (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 1000000)
        (Real.rpow_nonneg hNpos.le _) (by norm_num : 8 ≠ 0)).mp h1
    have hq : 1000000 * (N : ℝ) ^ (1 / 8 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [hsqrt_eq, show (1 / 2 : ℝ) = (3 / 8 : ℝ) + (1 / 8 : ℝ) by norm_num, Real.rpow_add hNpos]
      exact mul_le_mul_of_nonneg_right hN_pow_3_8 (Real.rpow_nonneg hNpos.le _)
    have hdiv : (4 / 45 : ℝ) * Real.log (N : ℝ) ^ 2 / Real.log 2 ≤
        (16 / 3 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 : (4 / 45 : ℝ) * Real.log (N : ℝ) ^ 2 / Real.log 2 ≤
          (4 / 45 : ℝ) * (36 * (N : ℝ) ^ (1 / 8 : ℝ)) / (69 / 100) :=
        div_le_div₀ (by positivity) (by nlinarith) (by norm_num) hlog2_gt.le
      have h2 : (4 / 45 : ℝ) * (36 * (N : ℝ) ^ (1 / 8 : ℝ)) / (69 / 100) =
          (320 / 69 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by ring
      rw [h2] at h1
      linarith [Real.rpow_nonneg hNpos.le (1 / 8 : ℝ)]
    linarith [Real.rpow_nonneg hNpos.le (1 / 8 : ℝ)]
  linarith [h1, h2, h3, h4]

end AlcDirectNumeric
