import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5HeckeL2
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5AnalyticTools
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5SWDefs

/-!
# Foundations for the Zero-Free Region and Strip Log-Derivative Bounds (`Cyc5ZeroFree1`)

Provides:
* Section 1: Euler-product lower bounds on `Re s > 1`, logarithmic-derivative bounds on `Re s > 1`,
  a self-bounding `M`-choice helper, and reduction of the principal Hecke L-function modulo `q`
  to `q = 1`.
* Section 2: Pole-safe Landau / 3-4-1 zero-free region wrappers operating directly on the
  holomorphic completion `F₀ = hecke_LFunction_mul_sub_one q` (avoiding the removable singularity
  at `s = 1`).
* Section 3: Exact characterization of when `(χ², sqM, sqK1, sqK2) = (1, 0, 0, 0)`, Schwarz
  reflection and two-factor log-derivative sign for real quadratic unit-trivial characters, and
  the uniform logarithmic bound on `Metric.ball 1 (1 / (32 * log (q + 2)))`.
-/

namespace Cyc5Mitsui

open Complex Real Finset MeasureTheory

/-! ### Section 1: Euler-Product Bounds on `Re s > 1` and Principal Reduction to `q = 1` -/

/-- Self-bounding helper: if `0 ≤ A`, `1 ≤ M`, and `(16 * A)^2 ≤ M`, then `A * (log M)^2 ≤ M`. -/
lemma zf_self_bound_log_sq {A M : ℝ} (hA : 0 ≤ A) (hM1 : 1 ≤ M) (hAM : (16 * A) ^ 2 ≤ M) :
    A * (Real.log M) ^ 2 ≤ M := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hlog : Real.log M ≤ 4 * M ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (M ^ (1 / 4 : ℝ)) ≤ M ^ (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hM0 _)
    rw [Real.log_rpow hM0] at h1
    linarith
  have hlog_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlog_sq : (Real.log M) ^ 2 ≤ 16 * M ^ (1 / 2 : ℝ) := by
    calc (Real.log M) ^ 2 ≤ (4 * M ^ (1 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlog_nn hlog 2
      _ = 16 * (M ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = 16 * (M ^ (1 / 4 : ℝ) * M ^ (1 / 4 : ℝ)) := by rw [sq]
      _ = 16 * M ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hM0]; norm_num
  have hA_le : 16 * A ≤ M ^ (1 / 2 : ℝ) := by
    have hsq : ((16 * A) ^ 2) ^ (1 / 2 : ℝ) ≤ M ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hAM (by norm_num)
    have h1 : ((16 * A) ^ 2) ^ (1 / 2 : ℝ) = 16 * A := by
      rw [← Real.rpow_natCast (16 * A) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [h1] at hsq
  calc A * (Real.log M) ^ 2 ≤ A * (16 * M ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_sq hA
    _ = (16 * A) * M ^ (1 / 2 : ℝ) := by ring
    _ ≤ M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hM0.le _)
    _ = M := by
        rw [← Real.rpow_add hM0]; norm_num

/-- For `Re s > 1`, `deriv (hecke_LFunction q χ m k1 k2) s = deriv (hecke_LSeries q χ m k1 k2) s`. -/
lemma zf_deriv_LFunction_eq_LSeries (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    deriv (hecke_LFunction q χ m k1 k2) s = deriv (hecke_LSeries q χ m k1 k2) s := by
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : hecke_LFunction q χ m k1 k2 =ᶠ[nhds s] hecke_LSeries q χ m k1 k2 :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | 1 < z.re}, hopen.mem_nhds hs, fun _ hz => hecke_LFunction_eq_LSeries q χ m k1 k2 hz⟩
  exact hev.deriv_eq

/-- For `q = 1, χ = 1, m = k1 = k2 = 0` and real `σ > 1`, `(hecke_logSum 1 1 0 0 0 σ).re ≥ 0`
and dominates `‖hecke_logSum q χ m k1 k2 s‖` when `s.re = σ`. -/
lemma zf_norm_logSum_le_principal (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    ‖hecke_logSum q χ m k1 k2 s‖ ≤ (hecke_logSum 1 1 0 0 0 (s.re : ℂ)).re := by
  have hs_re : 1 < ((s.re : ℂ)).re := by simpa using hs
  have h1 := hecke_logSum_summable q χ m k1 k2 hs
  have h2 := hecke_logSum_summable 1 1 0 0 0 hs_re
  have hre2 : (hecke_logSum 1 1 0 0 0 (s.re : ℂ)).re =
      ∑' n : ℕ, (hecke_logCoeff 1 1 0 0 0 n * (n : ℂ) ^ (-(s.re : ℂ))).re := by
    unfold hecke_logSum
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.hasSum h2.hasSum).tsum_eq.symm
  rw [hre2]
  unfold hecke_logSum
  refine (norm_tsum_le_tsum_norm h1.norm).trans ?_
  have hre_sum : Summable (fun n : ℕ => (hecke_logCoeff 1 1 0 0 0 n * (n : ℂ) ^ (-(s.re : ℂ))).re) := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.summable h2
  refine Summable.tsum_le_tsum (fun n => ?_) h1.norm hre_sum
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hecke_logCoeff_zero]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [norm_mul, hecke_norm_natCast_cpow n hn s]
    have hcp : (n : ℂ) ^ (-(s.re : ℂ)) = (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
    have hcoeff1 : hecke_logCoeff 1 1 0 0 0 n =
        (((∑ x ∈ hecke_normSlice n, cLambda x / Real.log (cyc5Norm x : ℝ) : ℝ) : ℂ)) := by
      unfold hecke_logCoeff
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxp := (mem_hecke_normSlice.mp hx).1
      have hcop1 : IsCoprime x ((1 : ℕ) : Cyc5) := ⟨0, 1, by simp⟩
      rw [hecke_grossen_principal_zero 1 hxp.1, hecke_charEval_principal,
        ite_eq_left hcop1, mul_one]
    rw [hcp, hcoeff1, ← Complex.ofReal_mul, Complex.ofReal_re]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
    unfold hecke_logCoeff
    calc ‖∑ x ∈ hecke_normSlice n, ((cLambda x / Real.log (cyc5Norm x : ℝ) : ℝ) : ℂ) *
            hecke_grossen q χ m k1 k2 x‖
        ≤ ∑ x ∈ hecke_normSlice n, ‖((cLambda x / Real.log (cyc5Norm x : ℝ) : ℝ) : ℂ) *
            hecke_grossen q χ m k1 k2 x‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ hecke_normSlice n, cLambda x / Real.log (cyc5Norm x : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hecke_cLambda_div_log_le_one x).1]
          calc (cLambda x / Real.log (cyc5Norm x : ℝ)) * ‖hecke_grossen q χ m k1 k2 x‖
              ≤ (cLambda x / Real.log (cyc5Norm x : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left (hecke_grossen_norm_le_one q χ m k1 k2 x)
                  (hecke_cLambda_div_log_le_one x).1
            _ = cLambda x / Real.log (cyc5Norm x : ℝ) := mul_one _

/-- Uniform lower bound `c_lo * (s.re - 1) ≤ ‖hecke_LFunction q χ m k1 k2 s‖` on `1 < s.re ≤ 2`. -/
theorem zf_LFunction_lower_gt_one :
    ∃ c_lo : ℝ, 0 < c_lo ∧
      ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (s : ℂ),
        1 < s.re → s.re ≤ 2 → c_lo * (s.re - 1) ≤ ‖hecke_LFunction q χ m k1 k2 s‖ := by
  obtain ⟨C_reg, hC_reg, hreg⟩ := hecke_LFunction_reg_bound
  let C0 : ℝ := cyc5Rho + 3 * C_reg
  have hC0 : 0 < C0 := by dsimp [C0]; linarith [cyc5Rho_pos]
  refine ⟨1 / C0, by positivity, fun q _ χ m k1 k2 s hs1 hs2 => ?_⟩
  have hs_re : 1 < ((s.re : ℂ)).re := by simpa using hs1
  -- Step 1: ‖hecke_LFunction 1 1 0 0 0 (s.re : ℂ)‖ ≤ C0 / (s.re - 1)
  have hupper : ‖hecke_LFunction 1 1 0 0 0 (s.re : ℂ)‖ ≤ C0 / (s.re - 1) := by
    have hne1 : (s.re : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hsplit : hecke_LFunction 1 1 0 0 0 (s.re : ℂ) =
        hecke_mainCoeff 1 1 0 0 0 / ((s.re : ℂ) - 1) + hecke_LFunction_reg 1 (s.re : ℂ) := by
      linear_combination hecke_LFunction_sub_pole_eq_reg 1 hne1
    rw [hsplit]
    have hmc : ‖hecke_mainCoeff 1 1 0 0 0 / ((s.re : ℂ) - 1)‖ = cyc5Rho / (s.re - 1) := by
      rw [hecke_mainCoeff_principal]
      have htot1 : cTotientNat 1 = 1 := by
        have hpos := hecke_cTotientNat_pos (q := 1) le_rfl
        have hle := hecke_cTotientNat_le 1
        omega
      rw [htot1, Nat.cast_one, one_pow, div_one, one_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg cyc5Rho_pos.le (by linarith))]
    have hrb := hreg 1 (s.re : ℂ) (by simp; linarith)
    have hnorm_s : ‖(s.re : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hs2
    have hrb' : ‖hecke_LFunction_reg 1 (s.re : ℂ)‖ ≤ 3 * C_reg := by
      simp only [Nat.cast_one, one_pow, mul_one] at hrb
      nlinarith
    have h3le : 3 * C_reg ≤ 3 * C_reg / (s.re - 1) := by
      rw [le_div_iff₀ (by linarith : 0 < s.re - 1)]
      nlinarith
    calc ‖hecke_mainCoeff 1 1 0 0 0 / ((s.re : ℂ) - 1) + hecke_LFunction_reg 1 (s.re : ℂ)‖
        ≤ ‖hecke_mainCoeff 1 1 0 0 0 / ((s.re : ℂ) - 1)‖ + ‖hecke_LFunction_reg 1 (s.re : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ cyc5Rho / (s.re - 1) + 3 * C_reg / (s.re - 1) := by linarith
      _ = C0 / (s.re - 1) := by dsimp [C0]; ring
  -- Step 2: ‖L(s)‖ = exp(Re logSum(s)) ≥ exp(-Re logSum_1(s.re)) = ‖L_1(s.re)‖⁻¹ ≥ (s.re - 1) / C0
  rw [hecke_LFunction_eq_LSeries q χ m k1 k2 hs1, hecke_LSeries_eq_exp_logSum q χ m k1 k2 hs1,
    Complex.norm_exp]
  rw [hecke_LFunction_eq_LSeries 1 1 0 0 0 hs_re, hecke_LSeries_eq_exp_logSum 1 1 0 0 0 hs_re,
    Complex.norm_exp] at hupper
  have hlog_le : -(hecke_logSum 1 1 0 0 0 (s.re : ℂ)).re ≤ (hecke_logSum q χ m k1 k2 s).re := by
    have h1 := zf_norm_logSum_le_principal q χ m k1 k2 hs1
    have h2 : -(‖hecke_logSum q χ m k1 k2 s‖) ≤ (hecke_logSum q χ m k1 k2 s).re :=
      (abs_le.mp (Complex.abs_re_le_norm _)).1
    linarith
  have hexp_ge : (Real.exp (hecke_logSum 1 1 0 0 0 (s.re : ℂ)).re)⁻¹ ≤
      Real.exp (hecke_logSum q χ m k1 k2 s).re := by
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr hlog_le
  have hinv : (s.re - 1) / C0 ≤ (Real.exp (hecke_logSum 1 1 0 0 0 (s.re : ℂ)).re)⁻¹ := by
    have h1 := (inv_le_inv₀ (by positivity : 0 < C0 / (s.re - 1)) (Real.exp_pos _)).mpr hupper
    rwa [inv_div] at h1
  calc (1 / C0) * (s.re - 1) = (s.re - 1) / C0 := by ring
    _ ≤ (Real.exp (hecke_logSum 1 1 0 0 0 (s.re : ℂ)).re)⁻¹ := hinv
    _ ≤ Real.exp (hecke_logSum q χ m k1 k2 s).re := hexp_ge

/-- Uniform upper bound `‖-(deriv L / L)(s)‖ ≤ C_vm / (s.re - 1)` for `1 < s.re ≤ 2`. -/
theorem zf_logderiv_bound_gt_one :
    ∃ C_vm : ℝ, 0 < C_vm ∧
      ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (s : ℂ),
        1 < s.re → s.re ≤ 2 →
        ‖-(deriv (hecke_LFunction q χ m k1 k2) s / hecke_LFunction q χ m k1 k2 s)‖ ≤
          C_vm / (s.re - 1) := by
  obtain ⟨C_reg, hC_reg, hreg⟩ := hecke_LFunction_reg_bound
  have hCs := hecke_Csum_pos
  have hrho := cyc5Rho_pos
  -- Bound ‖deriv (hecke_LFunction_reg 1) (σ : ℂ)‖ on 1 < σ ≤ 2
  have hreg_deriv : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      ‖deriv (hecke_LFunction_reg 1) (σ : ℂ)‖ ≤ 1034 * hecke_Csum := by
    intro σ hσ1 hσ2
    have hdI := hecke_LIntegral_hasDerivAt 1 1 0 0 0 (s₀ := (σ : ℂ)) (by simp; linarith)
    have hder : HasDerivAt (hecke_LFunction_reg 1)
        (0 + (1 * hecke_LIntegral 1 1 0 0 0 (σ : ℂ) +
          (σ : ℂ) * deriv (hecke_LIntegral 1 1 0 0 0) (σ : ℂ))) (σ : ℂ) := by
      unfold hecke_LFunction_reg
      exact (hasDerivAt_const (σ : ℂ) (hecke_mainCoeff 1 1 0 0 0)).add
        ((hasDerivAt_id' (σ : ℂ)).fun_mul hdI.differentiableAt.hasDerivAt)
    rw [hder.deriv, zero_add, one_mul]
    have hI := hecke_LIntegral_bound 1 1 0 0 0 (σ₀ := 7 / 8) (s := (σ : ℂ)) (by norm_num) (by rw [Complex.ofReal_re]; linarith)
    have hdIb := hecke_deriv_LIntegral_bound 1 1 0 0 0 (σ₀ := 7 / 8) (s := (σ : ℂ)) (by norm_num) (by rw [Complex.ofReal_re]; linarith)
    simp only [Int.cast_zero, abs_zero, add_zero, mul_one, Nat.cast_one, one_pow] at hI hdIb
    have hI' : ‖hecke_LIntegral 1 1 0 0 0 (σ : ℂ)‖ ≤ 10 * hecke_Csum := by
      have h18 : (1 : ℝ) / (7 / 8 - 3 / 4) + 1 / (7 / 8) ≤ 10 := by norm_num
      exact hI.trans (by nlinarith)
    have hdI' : ‖deriv (hecke_LIntegral 1 1 0 0 0) (σ : ℂ)‖ ≤ 512 * hecke_Csum := by
      have h4 : (4 : ℝ) / (7 / 8 - 3 / 4) ^ 2 * (1 + 1) = 512 := by norm_num
      rw [mul_assoc] at hdIb; rw [h4] at hdIb; exact hdIb.trans_eq (mul_comm _ _)
    have hnorm_σ : ‖(σ : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hσ2
    calc ‖hecke_LIntegral 1 1 0 0 0 (σ : ℂ) + (σ : ℂ) * deriv (hecke_LIntegral 1 1 0 0 0) (σ : ℂ)‖
        ≤ ‖hecke_LIntegral 1 1 0 0 0 (σ : ℂ)‖ + ‖(σ : ℂ)‖ * ‖deriv (hecke_LIntegral 1 1 0 0 0) (σ : ℂ)‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ 10 * hecke_Csum + 2 * (512 * hecke_Csum) := by
          have := mul_le_mul hnorm_σ hdI' (norm_nonneg _) (by norm_num)
          linarith
      _ = 1034 * hecke_Csum := by ring
  -- Lower bound ‖hecke_LFunction 1 1 0 0 0 (σ : ℂ)‖ ≥ c_z / (σ - 1) on 1 < σ ≤ 2
  let c_z : ℝ := min (cyc5Rho / 2) (cyc5Rho / (6 * C_reg))
  have hc_z : 0 < c_z := by dsimp [c_z]; positivity
  have hL1_lo : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → c_z / (σ - 1) ≤ ‖hecke_LFunction 1 1 0 0 0 (σ : ℂ)‖ := by
    intro σ hσ1 hσ2
    have hs_re : 1 < ((σ : ℂ)).re := by simpa using hσ1
    have hge1 : 1 ≤ ‖hecke_LFunction 1 1 0 0 0 (σ : ℂ)‖ := by
      rw [hecke_LFunction_eq_LSeries 1 1 0 0 0 hs_re, hecke_LSeries_eq_exp_logSum 1 1 0 0 0 hs_re,
        Complex.norm_exp]
      have hnn : 0 ≤ (hecke_logSum 1 1 0 0 0 (σ : ℂ)).re := by
        have h0 := zf_norm_logSum_le_principal 1 1 0 0 0 hs_re
        rw [Complex.ofReal_re] at h0
        exact (norm_nonneg _).trans h0
      simpa using Real.exp_le_exp.mpr hnn
    by_cases hsmall : σ - 1 ≤ cyc5Rho / (6 * C_reg)
    · have hne1 : (σ : ℂ) ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hsplit : hecke_LFunction 1 1 0 0 0 (σ : ℂ) =
          hecke_mainCoeff 1 1 0 0 0 / ((σ : ℂ) - 1) + hecke_LFunction_reg 1 (σ : ℂ) := by
        linear_combination hecke_LFunction_sub_pole_eq_reg 1 hne1
      have hmc : ‖hecke_mainCoeff 1 1 0 0 0 / ((σ : ℂ) - 1)‖ = cyc5Rho / (σ - 1) := by
        rw [hecke_mainCoeff_principal]
        have htot1 : cTotientNat 1 = 1 := by
          have := hecke_cTotientNat_pos (q := 1) le_rfl
          have := hecke_cTotientNat_le 1; omega
        rw [htot1, Nat.cast_one, one_pow, div_one, one_mul, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hrho.le (by linarith))]
      have hrb := hreg 1 (σ : ℂ) (by simp; linarith)
      have hnorm_σ : ‖(σ : ℂ)‖ ≤ 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hσ2
      have hrb' : ‖hecke_LFunction_reg 1 (σ : ℂ)‖ ≤ 3 * C_reg := by
        simp only [Nat.cast_one, one_pow, mul_one] at hrb; nlinarith
      have h3le : 3 * C_reg ≤ (cyc5Rho / 2) / (σ - 1) := by
        rw [le_div_iff₀ (by linarith : 0 < σ - 1)]
        have : 6 * C_reg * (σ - 1) ≤ cyc5Rho := by
          have := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 6 * C_reg)
          rwa [mul_div_cancel₀ _ (by positivity : 6 * C_reg ≠ 0)] at this
        linarith
      have hrev : ‖hecke_mainCoeff 1 1 0 0 0 / ((σ : ℂ) - 1)‖ - ‖hecke_LFunction_reg 1 (σ : ℂ)‖ ≤
          ‖hecke_LFunction 1 1 0 0 0 (σ : ℂ)‖ := by
        rw [hsplit]
        have := norm_sub_norm_le (hecke_mainCoeff 1 1 0 0 0 / ((σ : ℂ) - 1)) (-hecke_LFunction_reg 1 (σ : ℂ))
        simpa [sub_neg_eq_add] using this
      calc c_z / (σ - 1) ≤ (cyc5Rho / 2) / (σ - 1) :=
            div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)
        _ = cyc5Rho / (σ - 1) - (cyc5Rho / 2) / (σ - 1) := by ring
        _ ≤ ‖hecke_LFunction 1 1 0 0 0 (σ : ℂ)‖ := by linarith
    · push Not at hsmall
      have hcz_le : c_z / (σ - 1) ≤ 1 := by
        rw [div_le_one (by linarith : 0 < σ - 1)]
        exact (min_le_right _ _).trans hsmall.le
      exact hcz_le.trans hge1
  let C_vm : ℝ := (cyc5Rho + 1034 * hecke_Csum) / c_z
  refine ⟨C_vm, by dsimp [C_vm]; positivity, fun q _ χ m k1 k2 s hs1 hs2 => ?_⟩
  have hs_re : 1 < ((s.re : ℂ)).re := by simpa using hs1
  rw [zf_deriv_LFunction_eq_LSeries q χ m k1 k2 hs1, hecke_LFunction_eq_LSeries q χ m k1 k2 hs1,
    hecke_neg_logDeriv_eq_vonMangoldt q χ m k1 k2 hs1]
  -- Compare ‖hecke_vonMangoldtSeries q χ m k1 k2 s‖ ≤ (hecke_vonMangoldtSeries 1 1 0 0 0 s.re).re
  have hvm_le : ‖hecke_vonMangoldtSeries q χ m k1 k2 s‖ ≤
      (hecke_vonMangoldtSeries 1 1 0 0 0 (s.re : ℂ)).re := by
    have hsum1 := hecke_vonMangoldtSeries_summable q χ m k1 k2 hs1
    have hsum0 := hecke_vonMangoldtSeries_summable 1 1 0 0 0 hs_re
    have hre0 : (hecke_vonMangoldtSeries 1 1 0 0 0 (s.re : ℂ)).re =
        ∑' n : ℕ, (hecke_vonMangoldtCoeff 1 1 0 0 0 n * (n : ℂ) ^ (-(s.re : ℂ))).re := by
      unfold hecke_vonMangoldtSeries
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.hasSum hsum0.hasSum).tsum_eq.symm
    rw [hre0]
    unfold hecke_vonMangoldtSeries
    refine (norm_tsum_le_tsum_norm hsum1.norm).trans ?_
    have hsre0 : Summable (fun n : ℕ => (hecke_vonMangoldtCoeff 1 1 0 0 0 n * (n : ℂ) ^ (-(s.re : ℂ))).re) := by
      simpa only [Complex.reCLM_apply] using Complex.reCLM.summable hsum0
    refine Summable.tsum_le_tsum (fun n => ?_) hsum1.norm hsre0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hecke_vonMangoldtCoeff_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [norm_mul, hecke_norm_natCast_cpow n hn s]
      have hcp : (n : ℂ) ^ (-(s.re : ℂ)) = (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
      have hcoeff0 : hecke_vonMangoldtCoeff 1 1 0 0 0 n =
          (((∑ x ∈ hecke_normSlice n, cLambda x : ℝ) : ℂ)) := by
        unfold hecke_vonMangoldtCoeff
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxp := (mem_hecke_normSlice.mp hx).1
        have hcop1 : IsCoprime x ((1 : ℕ) : Cyc5) := ⟨0, 1, by simp⟩
        rw [hecke_grossen_principal_zero 1 hxp.1, hecke_charEval_principal,
          ite_eq_left hcop1, mul_one]
      rw [hcp, hcoeff0, ← Complex.ofReal_mul, Complex.ofReal_re]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
      unfold hecke_vonMangoldtCoeff
      calc ‖∑ x ∈ hecke_normSlice n, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x‖
          ≤ ∑ x ∈ hecke_normSlice n, ‖(cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x‖ :=
            norm_sum_le _ _
        _ ≤ ∑ x ∈ hecke_normSlice n, cLambda x := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cLambda_nonneg x)]
            calc cLambda x * ‖hecke_grossen q χ m k1 k2 x‖ ≤ cLambda x * 1 :=
                  mul_le_mul_of_nonneg_left (hecke_grossen_norm_le_one q χ m k1 k2 x) (cLambda_nonneg x)
              _ = cLambda x := mul_one _
  refine hvm_le.trans ((Complex.re_le_norm _).trans ?_)
  rw [← hecke_neg_logDeriv_eq_vonMangoldt 1 1 0 0 0 hs_re,
    ← zf_deriv_LFunction_eq_LSeries 1 1 0 0 0 hs_re, ← hecke_LFunction_eq_LSeries 1 1 0 0 0 hs_re,
    norm_neg, norm_div]
  -- Bound ‖deriv (hecke_LFunction 1 1 0 0 0) (s.re : ℂ)‖ ≤ (cyc5Rho + 1034 * hecke_Csum) / (s.re - 1)^2
  have hne1 : (s.re : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hd_eq : deriv (hecke_LFunction 1 1 0 0 0) (s.re : ℂ) =
      -(hecke_mainCoeff 1 1 0 0 0 / ((s.re : ℂ) - 1) ^ 2) + deriv (hecke_LFunction_reg 1) (s.re : ℂ) := by
    have hev : hecke_LFunction 1 1 0 0 0 =ᶠ[nhds (s.re : ℂ)]
        fun z => hecke_mainCoeff 1 1 0 0 0 / (z - 1) + hecke_LFunction_reg 1 z := by
      have hopen : IsOpen {z : ℂ | z ≠ 1} := isOpen_ne
      filter_upwards [hopen.mem_nhds hne1] with z hz
      linear_combination hecke_LFunction_sub_pole_eq_reg 1 hz
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun z : ℂ => hecke_mainCoeff 1 1 0 0 0 / (z - 1))
        (-(hecke_mainCoeff 1 1 0 0 0 / ((s.re : ℂ) - 1) ^ 2)) (s.re : ℂ) := by
      have hsub : HasDerivAt (fun z : ℂ => z - 1) 1 (s.re : ℂ) := (hasDerivAt_id' (s.re : ℂ)).sub_const 1
      have hdiv := (hasDerivAt_const (s.re : ℂ) (hecke_mainCoeff 1 1 0 0 0)).fun_div hsub (sub_ne_zero.mpr hne1)
      refine hdiv.congr_deriv ?_; ring
    have h2 : DifferentiableAt ℂ (hecke_LFunction_reg 1) (s.re : ℂ) :=
      (hecke_LFunction_reg_differentiableOn 1).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; linarith))
    exact (h1.add h2.hasDerivAt).deriv
  have hd_le : ‖deriv (hecke_LFunction 1 1 0 0 0) (s.re : ℂ)‖ ≤
      (cyc5Rho + 1034 * hecke_Csum) / (s.re - 1) ^ 2 := by
    rw [hd_eq]
    have hmc : ‖-(hecke_mainCoeff 1 1 0 0 0 / ((s.re : ℂ) - 1) ^ 2)‖ = cyc5Rho / (s.re - 1) ^ 2 := by
      rw [norm_neg, hecke_mainCoeff_principal]
      have htot1 : cTotientNat 1 = 1 := by
        have := hecke_cTotientNat_pos (q := 1) le_rfl
        have := hecke_cTotientNat_le 1; omega
      rw [htot1, Nat.cast_one, one_pow, div_one, one_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hrho.le (sq_nonneg _))]
    have hregd := hreg_deriv s.re hs1 hs2
    have hsq1 : (s.re - 1) ^ 2 ≤ 1 := by nlinarith
    have hle2 : 1034 * hecke_Csum ≤ 1034 * hecke_Csum / (s.re - 1) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < s.re - 1))]
      nlinarith
    calc ‖-(hecke_mainCoeff 1 1 0 0 0 / ((s.re : ℂ) - 1) ^ 2) + deriv (hecke_LFunction_reg 1) (s.re : ℂ)‖
        ≤ ‖-(hecke_mainCoeff 1 1 0 0 0 / ((s.re : ℂ) - 1) ^ 2)‖ + ‖deriv (hecke_LFunction_reg 1) (s.re : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ cyc5Rho / (s.re - 1) ^ 2 + 1034 * hecke_Csum / (s.re - 1) ^ 2 := by linarith
      _ = (cyc5Rho + 1034 * hecke_Csum) / (s.re - 1) ^ 2 := by ring
  have hlo := hL1_lo s.re hs1 hs2
  have hpos_den : 0 < c_z / (s.re - 1) := div_pos hc_z (by linarith)
  calc ‖deriv (hecke_LFunction 1 1 0 0 0) (s.re : ℂ)‖ / ‖hecke_LFunction 1 1 0 0 0 (s.re : ℂ)‖
      ≤ ((cyc5Rho + 1034 * hecke_Csum) / (s.re - 1) ^ 2) / (c_z / (s.re - 1)) :=
        div_le_div₀ (by positivity) hd_le hpos_den hlo
    _ = C_vm / (s.re - 1) := by
        dsimp [C_vm]; field_simp [hc_z.ne', (by linarith : s.re - 1 ≠ 0)]

open scoped Classical in
/-- Exact factorization of `hecke_LFunction_mul_sub_one q` in terms of `q = 1` on `Re s > 3/4`. -/
theorem zf_principal_factor_eq (q : ℕ) [NeZero q] {s : ℂ} (hs : 3 / 4 < s.re) :
    hecke_LFunction_mul_sub_one q s =
      hecke_LFunction_mul_sub_one 1 s *
        ∏ p ∈ cPrimeDivisors (q : Cyc5), (1 - (cyc5Norm p : ℂ) ^ (-s)) := by
  let U : Set ℂ := {z : ℂ | 3 / 4 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_prec : IsPreconnected U := (convex_halfSpace_re_gt (3 / 4 : ℝ)).isPreconnected
  have hq_ne : (q : Cyc5) ≠ 0 := by
    intro h0
    have := congrArg Cyc5.c0 h0
    simp only [Cyc5.natCast_c0, Cyc5.zero_c0] at this
    exact NeZero.ne q (by exact_mod_cast this)
  let f : ℂ → ℂ := hecke_LFunction_mul_sub_one q
  let g : ℂ → ℂ := fun z => hecke_LFunction_mul_sub_one 1 z *
    ∏ p ∈ cPrimeDivisors (q : Cyc5), (1 - (cyc5Norm p : ℂ) ^ (-z))
  have hf_an : AnalyticOnNhd ℂ f U :=
    (hecke_LFunction_mul_sub_one_differentiableOn q).analyticOnNhd hU_open
  have hprod_diff : DifferentiableOn ℂ
      (fun z : ℂ => ∏ p ∈ cPrimeDivisors (q : Cyc5), (1 - (cyc5Norm p : ℂ) ^ (-z))) U := by
    intro z _
    have hd : DifferentiableAt ℂ
        (fun w : ℂ => ∏ p ∈ cPrimeDivisors (q : Cyc5), (1 - (cyc5Norm p : ℂ) ^ (-w))) z := by
      have hfac : ∀ p ∈ cPrimeDivisors (q : Cyc5),
          DifferentiableAt ℂ (fun w : ℂ => 1 - (cyc5Norm p : ℂ) ^ (-w)) z := by
        intro p hp
        have hdiv := (mem_cPrimeDivisors hq_ne).mp hp
        have hp0 : (cyc5Norm p : ℂ) ≠ 0 := by exact_mod_cast (cyc5Norm_pos hdiv.1.1).ne'
        have hcp : HasDerivAt (fun w : ℂ => (cyc5Norm p : ℂ) ^ (-w))
            ((cyc5Norm p : ℂ) ^ (-z) * Complex.log (cyc5Norm p : ℂ) * (-1)) z :=
          (hasDerivAt_neg z).const_cpow (Or.inl hp0)
        exact ((hasDerivAt_const z (1 : ℂ)).sub hcp).differentiableAt
      revert hfac
      induction cPrimeDivisors (q : Cyc5) using Finset.induction_on with
      | empty => intro _; simpa using differentiableAt_const (1 : ℂ)
      | @insert a S ha ih =>
        intro hfac
        simp_rw [Finset.prod_insert ha]
        exact (hfac a (Finset.mem_insert_self a S)).mul
          (ih fun p hp => hfac p (Finset.mem_insert_of_mem hp))
    exact hd.differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ g U :=
    ((hecke_LFunction_mul_sub_one_differentiableOn 1).mul hprod_diff).analyticOnNhd hU_open
  have hev : f =ᶠ[nhds (2 : ℂ)] g := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := by intro h; rw [h, Complex.one_re] at hz; linarith
    dsimp only [f, g]
    rw [← hecke_mul_sub_one_LFunction_eq q hz1, ← hecke_mul_sub_one_LFunction_eq 1 hz1,
      hecke_LFunction_eq_LSeries q 1 0 0 0 hz, hecke_LFunction_eq_LSeries 1 1 0 0 0 hz]
    have hcop_neg : IsCoprime negZeta ((1 : ℕ) : Cyc5) := ⟨0, 1, by simp⟩
    have hcop_phi : IsCoprime Cyc5.phiUnit ((1 : ℕ) : Cyc5) := ⟨0, 1, by simp⟩
    have hlift := hecke_LSeries_lift_eq 1 q (1 : hecke_Char 1)
      (by rw [hecke_charEval_principal, ite_eq_left hcop_neg])
      (by rw [hecke_charEval_principal, ite_eq_left hcop_phi])
      hz
    have h1q : 1 * q = q := one_mul q
    have hfilt : (cPrimeDivisors (q : Cyc5)).filter (fun p => ¬ p ∣ ((1 : ℕ) : Cyc5)) =
        cPrimeDivisors (q : Cyc5) := by
      ext p
      simp only [Finset.mem_filter, Nat.cast_one, and_iff_left_iff_imp]
      intro hp h1
      exact ((mem_cPrimeDivisors hq_ne).mp hp).2.1.not_isUnit (isUnit_of_dvd_one h1)
    rw [hfilt, hecke_liftChar_one] at hlift
    have hhlift : hecke_LSeries q 1 0 0 0 z =
        hecke_LSeries 1 1 0 0 0 z *
          ∏ p ∈ cPrimeDivisors (q : Cyc5), (1 - (cyc5Norm p : ℂ) ^ (-z)) := by
      have hcast : hecke_LSeries (1 * q) (1 : hecke_Char (1 * q)) 0 0 0 z =
          hecke_LSeries q (1 : hecke_Char q) 0 0 0 z := by
        unfold hecke_LSeries
        refine tsum_congr fun n => ?_
        apply congrArg (· * (n : ℂ) ^ (-z))
        unfold hecke_coeff
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxp := (mem_hecke_normSlice.mp hx).1
        rw [hecke_grossen_principal_zero (1 * q) hxp.1, hecke_grossen_principal_zero q hxp.1,
          hecke_charEval_principal, hecke_charEval_principal]
        by_cases hcop : IsCoprime x (q : Cyc5)
        · have hcop' : IsCoprime x ((1 * q : ℕ) : Cyc5) := by simpa only [one_mul] using hcop
          rw [ite_eq_left hcop', ite_eq_left hcop]
        · have hcop' : ¬ IsCoprime x ((1 * q : ℕ) : Cyc5) := by simpa only [one_mul] using hcop
          rw [ite_eq_right hcop', ite_eq_right hcop]
      rw [← hcast, hlift]
      congr 1
      refine Finset.prod_congr rfl fun p _ => ?_
      have hcop_p : IsCoprime p ((1 : ℕ) : Cyc5) := ⟨0, 1, by simp⟩
      rw [hecke_charEval_principal, ite_eq_left hcop_p, one_mul]
    rw [hhlift]; ring
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hU_prec (by dsimp [U]; norm_num) hev hs

/-- On `Re s ≥ 7/8`, the finite Euler product over `cPrimeDivisors (q : Cyc5)` is nonzero and its
logarithmic derivative has norm `≤ 8 * Real.log (q : ℝ)`. -/
lemma zf_euler_factor_prod_nonvanishing_and_logderiv (q : ℕ) [NeZero q] {s : ℂ} (hs : 7 / 8 ≤ s.re) :
    let P : ℂ → ℂ := fun z => ∏ p ∈ cPrimeDivisors (q : Cyc5), (1 - (cyc5Norm p : ℂ) ^ (-z))
    P s ≠ 0 ∧ ‖deriv P s / P s‖ ≤ 8 * Real.log (q : ℝ) := by
  intro P
  have hq_ne : (q : Cyc5) ≠ 0 := by
    intro h0
    have := congrArg Cyc5.c0 h0
    simp only [Cyc5.natCast_c0, Cyc5.zero_c0] at this
    exact NeZero.ne q (by exact_mod_cast this)
  have h5_half : (5 : ℝ) ^ (-(7 / 8 : ℝ)) ≤ 1 / 2 := by
    have hpow : (2 : ℝ) ^ (8 : ℕ) ≤ (5 : ℝ) ^ (7 : ℕ) := by norm_num
    have h2 : (2 : ℝ) ≤ (5 : ℝ) ^ (7 / 8 : ℝ) := by
      have h1 : ((2 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) ≤ ((5 : ℝ) ^ (7 : ℕ)) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      rw [← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (5 : ℝ) 7, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1; exact h1
    rw [Real.rpow_neg (by norm_num), one_div]
    exact inv_anti₀ (by norm_num) h2
  have hfac_norm : ∀ p ∈ cPrimeDivisors (q : Cyc5),
      ‖(cyc5Norm p : ℂ) ^ (-s)‖ ≤ 1 / 2 ∧ 1 / 2 ≤ ‖1 - (cyc5Norm p : ℂ) ^ (-s)‖ ∧
        1 - (cyc5Norm p : ℂ) ^ (-s) ≠ 0 := by
    intro p hp
    have hdiv := (mem_cPrimeDivisors hq_ne).mp hp
    have h5 := five_le_cyc5Norm_of_prime hdiv.2.1
    have hnorm : ‖(cyc5Norm p : ℂ) ^ (-s)‖ = (cyc5Norm p : ℝ) ^ (-s.re) :=
      hecke_norm_natCast_cpow (cyc5Norm p) (by omega) s
    have hle1 : (cyc5Norm p : ℝ) ^ (-s.re) ≤ (5 : ℝ) ^ (-(7 / 8 : ℝ)) := by
      calc (cyc5Norm p : ℝ) ^ (-s.re) ≤ (cyc5Norm p : ℝ) ^ (-(7 / 8 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ cyc5Norm p)) (by linarith)
        _ ≤ (5 : ℝ) ^ (-(7 / 8 : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (by positivity)
              (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast h5) (by norm_num))
    have hhalf : ‖(cyc5Norm p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by rw [hnorm]; exact hle1.trans h5_half
    have hge : 1 / 2 ≤ ‖1 - (cyc5Norm p : ℂ) ^ (-s)‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((cyc5Norm p : ℂ) ^ (-s))
      rw [norm_one] at this; linarith
    refine ⟨hhalf, hge, fun h0 => by rw [h0, norm_zero] at hge; linarith⟩
  have hP_ne : P s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hfac_norm p hp).2.2
  -- Derivative of finite product: deriv P s / P s = ∑ p, deriv f_p s / f_p s
  have hlogderiv_eq : ∀ S : Finset Cyc5, S ⊆ cPrimeDivisors (q : Cyc5) →
      let Qs : ℂ → ℂ := fun z => ∏ p ∈ S, (1 - (cyc5Norm p : ℂ) ^ (-z))
      DifferentiableAt ℂ Qs s ∧ Qs s ≠ 0 ∧
      deriv Qs s / Qs s =
        ∑ p ∈ S, ((Real.log (cyc5Norm p : ℝ) : ℂ) * (cyc5Norm p : ℂ) ^ (-s)) /
          (1 - (cyc5Norm p : ℂ) ^ (-s)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨differentiableAt_const (1 : ℂ), one_ne_zero, ?_⟩
      simp
    | @insert a S ha ih =>
      intro hsub
      have ha_mem : a ∈ cPrimeDivisors (q : Cyc5) := hsub (Finset.mem_insert_self a S)
      have hS_sub : S ⊆ cPrimeDivisors (q : Cyc5) := fun p hp => hsub (Finset.mem_insert_of_mem hp)
      obtain ⟨hQd, hQne, hQeq⟩ := ih hS_sub
      have ha_div := (mem_cPrimeDivisors hq_ne).mp ha_mem
      have ha_pos : (0 : ℝ) < (cyc5Norm a : ℝ) := by exact_mod_cast cyc5Norm_pos ha_div.1.1
      have ha_ne0 : (cyc5Norm a : ℂ) ≠ 0 := by exact_mod_cast (cyc5Norm_pos ha_div.1.1).ne'
      have hfa_deriv : HasDerivAt (fun z : ℂ => 1 - (cyc5Norm a : ℂ) ^ (-z))
          ((Real.log (cyc5Norm a : ℝ) : ℂ) * (cyc5Norm a : ℂ) ^ (-s)) s := by
        have hcp : HasDerivAt (fun z : ℂ => (cyc5Norm a : ℂ) ^ (-z))
            ((cyc5Norm a : ℂ) ^ (-s) * Complex.log (cyc5Norm a : ℂ) * (-1)) s :=
          (hasDerivAt_neg s).const_cpow (Or.inl ha_ne0)
        have h1 := (hasDerivAt_const s (1 : ℂ)).sub hcp
        have hlog : Complex.log (cyc5Norm a : ℂ) = (Real.log (cyc5Norm a : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log ha_pos.le]
        rw [hlog] at h1
        refine h1.congr_deriv ?_; ring
      have hfa_ne : 1 - (cyc5Norm a : ℂ) ^ (-s) ≠ 0 := (hfac_norm a ha_mem).2.2
      have hfun_eq : (fun z : ℂ => ∏ p ∈ insert a S, (1 - (cyc5Norm p : ℂ) ^ (-z))) =
          (fun z : ℂ => (1 - (cyc5Norm a : ℂ) ^ (-z)) * ∏ p ∈ S, (1 - (cyc5Norm p : ℂ) ^ (-z))) := by
        ext z; exact Finset.prod_insert ha
      rw [hfun_eq]
      refine ⟨hfa_deriv.differentiableAt.mul hQd, mul_ne_zero hfa_ne hQne, ?_⟩
      have hprod_d := (hfa_deriv.fun_mul hQd.hasDerivAt).deriv
      rw [hprod_d, Finset.sum_insert ha, ← hQeq]
      field_simp [hfa_ne, hQne]
  refine ⟨hP_ne, ?_⟩
  rw [(hlogderiv_eq (cPrimeDivisors (q : Cyc5)) le_rfl).2.2]
  -- Bound ∑ p ∈ cPrimeDivisors (q : Cyc5), Real.log (cyc5Norm p) ≤ 4 * Real.log q
  have hprod_dvd : (∏ p ∈ cPrimeDivisors (q : Cyc5), p) ∣ (q : Cyc5) := by
    refine Finset.prod_dvd_of_coprime ?_ (fun p hp => ((mem_cPrimeDivisors hq_ne).mp hp).2.2)
    intro p1 hp1 p2 hp2 hne
    have h1 := (mem_cPrimeDivisors hq_ne).mp hp1
    have h2 := (mem_cPrimeDivisors hq_ne).mp hp2
    refine h1.2.1.irreducible.coprime_iff_not_dvd.mpr fun hdvd => hne ?_
    obtain ⟨u, hu⟩ := hdvd
    dsimp only at hu
    have hu_unit : IsUnit u := (h2.2.1.irreducible.isUnit_or_isUnit hu).resolve_left h1.2.1.not_isUnit
    have hass : Associated p1 p2 := ⟨hu_unit.unit, by rw [hu, IsUnit.unit_spec]⟩
    have heq := toPrimary_eq_of_associated hass
    rwa [toPrimary_eq_self h1.1, toPrimary_eq_self h2.1] at heq
  have hprod_norm_le : (∏ p ∈ cPrimeDivisors (q : Cyc5), (cyc5Norm p : ℝ)) ≤ (q : ℝ) ^ 4 := by
    obtain ⟨c, hc⟩ := hprod_dvd
    have hc_ne : c ≠ 0 := right_ne_zero_of_mul (hc ▸ hq_ne)
    have hle : cyc5Norm (∏ p ∈ cPrimeDivisors (q : Cyc5), p) ≤ cyc5Norm (q : Cyc5) := by
      conv_rhs => rw [hc, cyc5Norm_mul]
      exact Nat.le_mul_of_pos_right _ (cyc5Norm_pos hc_ne)
    rw [cyc5Norm_natCast] at hle
    have hnorm_prod : ∀ S : Finset Cyc5, cyc5Norm (∏ p ∈ S, p) = ∏ p ∈ S, cyc5Norm p := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [cyc5Norm_one]
      | @insert a T ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, cyc5Norm_mul, ih]
    rw [hnorm_prod] at hle
    exact_mod_cast hle
  have hsum_log_le : ∑ p ∈ cPrimeDivisors (q : Cyc5), Real.log (cyc5Norm p : ℝ) ≤ 4 * Real.log (q : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hprod_pos : 0 < ∏ p ∈ cPrimeDivisors (q : Cyc5), (cyc5Norm p : ℝ) :=
      Finset.prod_pos fun p hp => by
        exact_mod_cast cyc5Norm_pos ((mem_cPrimeDivisors hq_ne).mp hp).1.1
    rw [← Real.log_prod (fun p hp => by exact_mod_cast (cyc5Norm_pos ((mem_cPrimeDivisors hq_ne).mp hp).1.1).ne')]
    calc Real.log (∏ p ∈ cPrimeDivisors (q : Cyc5), (cyc5Norm p : ℝ))
        ≤ Real.log ((q : ℝ) ^ 4) := Real.log_le_log hprod_pos hprod_norm_le
      _ = 4 * Real.log (q : ℝ) := by rw [Real.log_pow]; norm_num
  calc ‖∑ p ∈ cPrimeDivisors (q : Cyc5),
          ((Real.log (cyc5Norm p : ℝ) : ℂ) * (cyc5Norm p : ℂ) ^ (-s)) /
            (1 - (cyc5Norm p : ℂ) ^ (-s))‖
      ≤ ∑ p ∈ cPrimeDivisors (q : Cyc5),
          ‖((Real.log (cyc5Norm p : ℝ) : ℂ) * (cyc5Norm p : ℂ) ^ (-s)) /
            (1 - (cyc5Norm p : ℂ) ^ (-s))‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ cPrimeDivisors (q : Cyc5), 2 * Real.log (cyc5Norm p : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hdiv := (mem_cPrimeDivisors hq_ne).mp hp
        have h5 := five_le_cyc5Norm_of_prime hdiv.2.1
        have hlog_nn : 0 ≤ Real.log (cyc5Norm p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ cyc5Norm p))
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
        have hf := hfac_norm p hp
        calc Real.log (cyc5Norm p : ℝ) * ‖(cyc5Norm p : ℂ) ^ (-s)‖ / ‖1 - (cyc5Norm p : ℂ) ^ (-s)‖
            ≤ (Real.log (cyc5Norm p : ℝ) * (1 / 2)) / (1 / 2) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hf.1 hlog_nn)
                (by norm_num) hf.2.1
          _ = Real.log (cyc5Norm p : ℝ) := by ring
          _ ≤ 2 * Real.log (cyc5Norm p : ℝ) := by linarith
    _ = 2 * ∑ p ∈ cPrimeDivisors (q : Cyc5), Real.log (cyc5Norm p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (4 * Real.log (q : ℝ)) := by linarith
    _ = 8 * Real.log (q : ℝ) := by ring

/-! ### Section 2: Pole-Safe Landau / 3-4-1 Zero-Free Wrappers -/

/-- Pole-safe Landau lower bound on `Re(L'/L)` when `F` is holomorphic on `ball s₀ R` and
agrees with `(z - 1) * L z` near `s₀ ≠ 1`. -/
lemma zf_landau_re_logderiv_pole_ge {F L : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 ≤ M) (hs1 : s₀ ≠ 1)
    (hF : DiffContOnCl ℂ F (Metric.ball s₀ R))
    (hFL : F =ᶠ[nhds s₀] (fun z => (z - 1) * L z))
    (hL_diff : DifferentiableAt ℂ L s₀) (hLs0 : L s₀ ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall s₀ R, ‖F z‖ ≤ M * ‖F s₀‖)
    (hzeros : ∀ w ∈ Metric.closedBall s₀ (R / 2), F w = 0 → w.re ≤ s₀.re) :
    -(1 / (s₀ - 1)).re - 4 * Real.log M / R ≤ (deriv L s₀ / L s₀).re := by
  have hFs0_eq : F s₀ = (s₀ - 1) * L s₀ := hFL.eq_of_nhds
  have hFs0 : F s₀ ≠ 0 := by rw [hFs0_eq]; exact mul_ne_zero (sub_ne_zero.mpr hs1) hLs0
  have h0 := at_landau_re_logderiv_ge hR hM hF hFs0 hbound hzeros
  have hder : HasDerivAt (fun z => (z - 1) * L z) (1 * L s₀ + (s₀ - 1) * deriv L s₀) s₀ :=
    ((hasDerivAt_id s₀).sub_const 1).mul hL_diff.hasDerivAt
  have hlog : deriv F s₀ / F s₀ = 1 / (s₀ - 1) + deriv L s₀ / L s₀ := by
    rw [hFL.deriv_eq, hder.deriv, hFs0_eq]
    have hne1 : s₀ - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp
  rw [hlog, Complex.add_re] at h0
  linarith

/-- Pole-safe 1-zero Landau lower bound on `Re(L'/L)` for `F` agreeing with `(z - 1) * L z` near `s₀`. -/
lemma zf_landau_re_logderiv_pole_ge_one_zero {F L : ℂ → ℂ} {s₀ ρ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 ≤ M) (hs1 : s₀ ≠ 1)
    (hF : DiffContOnCl ℂ F (Metric.ball s₀ R))
    (hFL : F =ᶠ[nhds s₀] (fun z => (z - 1) * L z))
    (hL_diff : DifferentiableAt ℂ L s₀) (hLs0 : L s₀ ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall s₀ R, ‖F z‖ ≤ M * ‖F s₀‖)
    (hzeros : ∀ w ∈ Metric.closedBall s₀ (R / 2), F w = 0 → w.re ≤ s₀.re)
    (hρ : ρ ∈ Metric.closedBall s₀ (R / 2)) (hFρ : F ρ = 0) :
    (1 / (s₀ - ρ)).re - (1 / (s₀ - 1)).re - (4 * Real.log M + 1) / R ≤
      (deriv L s₀ / L s₀).re := by
  have hFs0_eq : F s₀ = (s₀ - 1) * L s₀ := hFL.eq_of_nhds
  have hFs0 : F s₀ ≠ 0 := by rw [hFs0_eq]; exact mul_ne_zero (sub_ne_zero.mpr hs1) hLs0
  have h1 := at_landau_re_logderiv_ge_one_zero hR hM hF hFs0 hbound hzeros hρ hFρ
  have hder : HasDerivAt (fun z => (z - 1) * L z) (1 * L s₀ + (s₀ - 1) * deriv L s₀) s₀ :=
    ((hasDerivAt_id s₀).sub_const 1).mul hL_diff.hasDerivAt
  have hlog : deriv F s₀ / F s₀ = 1 / (s₀ - 1) + deriv L s₀ / L s₀ := by
    rw [hFL.deriv_eq, hder.deriv, hFs0_eq]
    have hne1 : s₀ - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp
  rw [hlog, Complex.add_re] at h1
  linarith

/-- Pole-safe 3-4-1 zero-free theorem when `L₁, L₂` have no pole and `F₀` completes `(z - 1) * L₀ z`. -/
theorem zf_zero_free_341_no_pole {F₀ L₀ L₁ L₂ : ℂ → ℂ} {R M t β : ℝ} {s₀ : ℂ}
    (hR : 0 < R) (hM : Real.exp 1 ≤ M)
    (hβ_lo : 1 - R / (600 * Real.log M) ≤ β) (hβ_hi : β ≤ 1)
    (hs₀ : s₀ = ((1 + R / (120 * Real.log M) : ℝ) : ℂ))
    (hF0 : DiffContOnCl ℂ F₀ (Metric.ball s₀ R))
    (hFL0 : F₀ =ᶠ[nhds s₀] (fun z => (z - 1) * L₀ z))
    (hL0_at : DifferentiableAt ℂ L₀ s₀) (hL0_ne : L₀ s₀ ≠ 0)
    (hF0_b : ∀ z ∈ Metric.closedBall s₀ R, ‖F₀ z‖ ≤ M * ‖F₀ s₀‖)
    (hF0_z : ∀ w ∈ Metric.closedBall s₀ (R / 2), F₀ w = 0 → w.re ≤ 1)
    (hL1 : DiffContOnCl ℂ L₁ (Metric.ball (s₀ + (t : ℂ) * Complex.I) R))
    (hL1_ne : L₁ (s₀ + (t : ℂ) * Complex.I) ≠ 0)
    (hL1_b : ∀ z ∈ Metric.closedBall (s₀ + (t : ℂ) * Complex.I) R,
      ‖L₁ z‖ ≤ M * ‖L₁ (s₀ + (t : ℂ) * Complex.I)‖)
    (hL1_z : ∀ w ∈ Metric.closedBall (s₀ + (t : ℂ) * Complex.I) (R / 2), L₁ w = 0 → w.re ≤ 1)
    (hL2 : DiffContOnCl ℂ L₂ (Metric.ball (s₀ + (2 * t : ℂ) * Complex.I) R))
    (hL2_ne : L₂ (s₀ + (2 * t : ℂ) * Complex.I) ≠ 0)
    (hL2_b : ∀ z ∈ Metric.closedBall (s₀ + (2 * t : ℂ) * Complex.I) R,
      ‖L₂ z‖ ≤ M * ‖L₂ (s₀ + (2 * t : ℂ) * Complex.I)‖)
    (hL2_z : ∀ w ∈ Metric.closedBall (s₀ + (2 * t : ℂ) * Complex.I) (R / 2), L₂ w = 0 → w.re ≤ 1)
    (h341 : 0 ≤ 3 * (-(deriv L₀ s₀ / L₀ s₀).re) +
        4 * (-(deriv L₁ (s₀ + (t : ℂ) * Complex.I) / L₁ (s₀ + (t : ℂ) * Complex.I)).re) +
        (-(deriv L₂ (s₀ + (2 * t : ℂ) * Complex.I) / L₂ (s₀ + (2 * t : ℂ) * Complex.I)).re)) :
    L₁ ((β : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  have hlog1 : 1 ≤ Real.log M := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) hM
  have hM1 : 1 ≤ M := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hM
  set δ : ℝ := R / (120 * Real.log M)
  have hδ : 0 < δ := by positivity
  have hs0_re : s₀.re = 1 + δ := by rw [hs₀, Complex.ofReal_re]
  have hs0_im : s₀.im = 0 := by rw [hs₀, Complex.ofReal_im]
  have hs0_ne1 : s₀ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs0_re] at this; linarith
  have h0 := zf_landau_re_logderiv_pole_ge hR hM1 hs0_ne1 hF0 hFL0 hL0_at hL0_ne hF0_b
    (fun w hw h => (hF0_z w hw h).trans (by linarith))
  have h1re_pole : (1 / (s₀ - 1)).re = 1 / δ := by
    have hsub : s₀ - 1 = (δ : ℂ) := by rw [hs₀]; simp [δ]
    rw [hsub, show (1 : ℂ) / (δ : ℂ) = ((1 / δ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [h1re_pole] at h0
  set s₁ : ℂ := s₀ + (t : ℂ) * Complex.I
  set ρ : ℂ := (β : ℂ) + (t : ℂ) * Complex.I
  have hs1_re : s₁.re = 1 + δ := by simp [s₁, hs0_re]
  have hρ_sub : s₁ - ρ = ((1 + δ - β : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [s₁, ρ, hs0_re, hs0_im]
  have hgap_lo : δ ≤ 1 + δ - β := by linarith
  have hgap_hi : 1 + δ - β ≤ (6 / 5 : ℝ) * δ := by
    have : R / (600 * Real.log M) = δ / 5 := by dsimp [δ]; ring
    linarith
  have hρ_mem : ρ ∈ Metric.closedBall s₁ (R / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, hρ_sub,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hδ_le : δ ≤ R / 120 := by
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have h1 := at_landau_re_logderiv_ge_one_zero hR hM1 hL1 hL1_ne hL1_b
    (fun w hw h => (hL1_z w hw h).trans (by linarith [hs1_re])) hρ_mem hzero
  have h1re_zero : (1 / (s₁ - ρ)).re = 1 / (1 + δ - β) := by
    rw [hρ_sub, show (1 : ℂ) / ((1 + δ - β : ℝ) : ℂ) = ((1 / (1 + δ - β) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [h1re_zero] at h1
  set s₂ : ℂ := s₀ + (2 * t : ℂ) * Complex.I
  have hs2_re : s₂.re = 1 + δ := by simp [s₂, hs0_re]
  have h2 := at_landau_re_logderiv_ge hR hM1 hL2 hL2_ne hL2_b
    (fun w hw h => (hL2_z w hw h).trans (by linarith [hs2_re]))
  have h4div : (10 / 3 : ℝ) / δ ≤ 4 / (1 + δ - β) := by
    calc (10 / 3 : ℝ) / δ = 4 / ((6 / 5 : ℝ) * δ) := by field_simp; ring
      _ ≤ 4 / (1 + δ - β) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hgap_hi
  have hcomb : 0 ≤ 3 / δ - 4 / (1 + δ - β) + (32 * Real.log M + 4) / R := by
    have heq1 : 3 * (1 / δ) = 3 / δ := by ring
    have heq2 : 4 * (1 / (1 + δ - β)) = 4 / (1 + δ - β) := by ring
    have heq3 : 3 * (4 * Real.log M / R) + 4 * ((4 * Real.log M + 1) / R) + 4 * Real.log M / R =
        (32 * Real.log M + 4) / R := by ring
    linarith
  have hδinv : (1 / 3 : ℝ) / δ = 40 * Real.log M / R := by dsimp [δ]; field_simp; ring
  have h36 : (32 * Real.log M + 4) / R ≤ 36 * Real.log M / R :=
    div_le_div_of_nonneg_right (by linarith) hR.le
  have hpos_contra : 4 * Real.log M / R ≤ 0 := by
    have hdiff1 : 3 / δ - (10 / 3 : ℝ) / δ = -((1 / 3 : ℝ) / δ) := by ring
    have hdiff2 : 40 * Real.log M / R - 36 * Real.log M / R = 4 * Real.log M / R := by ring
    linarith
  have hpos : 0 < 4 * Real.log M / R := by positivity
  linarith

/-- Pole-safe 3-4-1 zero-free theorem when `L₂` also has a simple pole at `1` (completed by `F₂`),
for `|t| ≥ R / (300 * log M)`. -/
theorem zf_zero_free_341_real_quad_nonreal {F₀ L₀ L₁ F₂ L₂ : ℂ → ℂ} {R M t β : ℝ} {s₀ : ℂ}
    (hR : 0 < R) (hM : Real.exp 1 ≤ M)
    (ht : R / (300 * Real.log M) ≤ |t|)
    (hβ_lo : 1 - R / (1500 * Real.log M) ≤ β) (hβ_hi : β ≤ 1)
    (hs₀ : s₀ = ((1 + R / (300 * Real.log M) : ℝ) : ℂ))
    (hF0 : DiffContOnCl ℂ F₀ (Metric.ball s₀ R))
    (hFL0 : F₀ =ᶠ[nhds s₀] (fun z => (z - 1) * L₀ z))
    (hL0_at : DifferentiableAt ℂ L₀ s₀) (hL0_ne : L₀ s₀ ≠ 0)
    (hF0_b : ∀ z ∈ Metric.closedBall s₀ R, ‖F₀ z‖ ≤ M * ‖F₀ s₀‖)
    (hF0_z : ∀ w ∈ Metric.closedBall s₀ (R / 2), F₀ w = 0 → w.re ≤ 1)
    (hL1 : DiffContOnCl ℂ L₁ (Metric.ball (s₀ + (t : ℂ) * Complex.I) R))
    (hL1_ne : L₁ (s₀ + (t : ℂ) * Complex.I) ≠ 0)
    (hL1_b : ∀ z ∈ Metric.closedBall (s₀ + (t : ℂ) * Complex.I) R,
      ‖L₁ z‖ ≤ M * ‖L₁ (s₀ + (t : ℂ) * Complex.I)‖)
    (hL1_z : ∀ w ∈ Metric.closedBall (s₀ + (t : ℂ) * Complex.I) (R / 2), L₁ w = 0 → w.re ≤ 1)
    (hF2 : DiffContOnCl ℂ F₂ (Metric.ball (s₀ + (2 * t : ℂ) * Complex.I) R))
    (hFL2 : F₂ =ᶠ[nhds (s₀ + (2 * t : ℂ) * Complex.I)] (fun z => (z - 1) * L₂ z))
    (hL2_at : DifferentiableAt ℂ L₂ (s₀ + (2 * t : ℂ) * Complex.I))
    (hL2_ne : L₂ (s₀ + (2 * t : ℂ) * Complex.I) ≠ 0)
    (hF2_b : ∀ z ∈ Metric.closedBall (s₀ + (2 * t : ℂ) * Complex.I) R,
      ‖F₂ z‖ ≤ M * ‖F₂ (s₀ + (2 * t : ℂ) * Complex.I)‖)
    (hF2_z : ∀ w ∈ Metric.closedBall (s₀ + (2 * t : ℂ) * Complex.I) (R / 2), F₂ w = 0 → w.re ≤ 1)
    (h341 : 0 ≤ 3 * (-(deriv L₀ s₀ / L₀ s₀).re) +
        4 * (-(deriv L₁ (s₀ + (t : ℂ) * Complex.I) / L₁ (s₀ + (t : ℂ) * Complex.I)).re) +
        (-(deriv L₂ (s₀ + (2 * t : ℂ) * Complex.I) / L₂ (s₀ + (2 * t : ℂ) * Complex.I)).re)) :
    L₁ ((β : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  have hlog1 : 1 ≤ Real.log M := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) hM
  have hM1 : 1 ≤ M := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hM
  set δ : ℝ := R / (300 * Real.log M)
  have hδ : 0 < δ := by positivity
  have hs0_re : s₀.re = 1 + δ := by rw [hs₀, Complex.ofReal_re]
  have hs0_im : s₀.im = 0 := by rw [hs₀, Complex.ofReal_im]
  have hs0_ne1 : s₀ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs0_re] at this; linarith
  have h0 := zf_landau_re_logderiv_pole_ge hR hM1 hs0_ne1 hF0 hFL0 hL0_at hL0_ne hF0_b
    (fun w hw h => (hF0_z w hw h).trans (by linarith))
  have h1re_pole : (1 / (s₀ - 1)).re = 1 / δ := by
    have hsub : s₀ - 1 = (δ : ℂ) := by rw [hs₀]; simp [δ]
    rw [hsub, show (1 : ℂ) / (δ : ℂ) = ((1 / δ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [h1re_pole] at h0
  set s₁ : ℂ := s₀ + (t : ℂ) * Complex.I
  set ρ : ℂ := (β : ℂ) + (t : ℂ) * Complex.I
  have hs1_re : s₁.re = 1 + δ := by simp [s₁, hs0_re]
  have hρ_sub : s₁ - ρ = ((1 + δ - β : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [s₁, ρ, hs0_re, hs0_im]
  have hgap_lo : δ ≤ 1 + δ - β := by linarith
  have hgap_hi : 1 + δ - β ≤ (6 / 5 : ℝ) * δ := by
    have : R / (1500 * Real.log M) = δ / 5 := by dsimp [δ]; ring
    linarith
  have hρ_mem : ρ ∈ Metric.closedBall s₁ (R / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, hρ_sub,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hδ_le : δ ≤ R / 300 := by
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have h1 := at_landau_re_logderiv_ge_one_zero hR hM1 hL1 hL1_ne hL1_b
    (fun w hw h => (hL1_z w hw h).trans (by linarith [hs1_re])) hρ_mem hzero
  have h1re_zero : (1 / (s₁ - ρ)).re = 1 / (1 + δ - β) := by
    rw [hρ_sub, show (1 : ℂ) / ((1 + δ - β : ℝ) : ℂ) = ((1 / (1 + δ - β) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [h1re_zero] at h1
  set s₂ : ℂ := s₀ + (2 * t : ℂ) * Complex.I
  have hs2_re : s₂.re = 1 + δ := by simp [s₂, hs0_re]
  have hs2_ne1 : s₂ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs2_re] at this; linarith
  have h2 := zf_landau_re_logderiv_pole_ge hR hM1 hs2_ne1 hF2 hFL2 hL2_at hL2_ne hF2_b
    (fun w hw h => (hF2_z w hw h).trans (by linarith [hs2_re]))
  have h2re_pole : (1 / (s₂ - 1)).re ≤ (1 / 5 : ℝ) / δ := by
    have hsub : s₂ - 1 = (δ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [s₂, hs0_re, hs0_im]
    rw [hsub, one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add]
    have ht2 : δ ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ hδ.le ht 2
    have hden : 5 * δ ^ 2 ≤ δ * δ + 2 * t * (2 * t) := by nlinarith
    calc δ / (δ * δ + 2 * t * (2 * t)) ≤ δ / (5 * δ ^ 2) :=
          div_le_div_of_nonneg_left hδ.le (by positivity) hden
      _ = (1 / 5 : ℝ) / δ := by field_simp
  have h4div : (10 / 3 : ℝ) / δ ≤ 4 / (1 + δ - β) := by
    calc (10 / 3 : ℝ) / δ = 4 / ((6 / 5 : ℝ) * δ) := by field_simp; ring
      _ ≤ 4 / (1 + δ - β) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hgap_hi
  have hcomb : 0 ≤ (3 + 1 / 5 : ℝ) / δ - 4 / (1 + δ - β) + (32 * Real.log M + 4) / R := by
    have heq0 : 3 * (1 / δ) + (1 / 5 : ℝ) / δ = (3 + 1 / 5 : ℝ) / δ := by ring
    have heq1 : 4 * (1 / (1 + δ - β)) = 4 / (1 + δ - β) := by ring
    have heq2 : 3 * (4 * Real.log M / R) + 4 * ((4 * Real.log M + 1) / R) + 4 * Real.log M / R =
        (32 * Real.log M + 4) / R := by ring
    linarith
  have hδinv : (2 / 15 : ℝ) / δ = 40 * Real.log M / R := by dsimp [δ]; field_simp; ring
  have h36 : (32 * Real.log M + 4) / R ≤ 36 * Real.log M / R :=
    div_le_div_of_nonneg_right (by linarith) hR.le
  have hpos_contra : 4 * Real.log M / R ≤ 0 := by
    have hdiff : (3 + 1 / 5 : ℝ) / δ - (10 / 3 : ℝ) / δ = -((2 / 15 : ℝ) / δ) := by ring
    have hdiff2 : 40 * Real.log M / R - 36 * Real.log M / R = 4 * Real.log M / R := by ring
    linarith
  have hpos : 0 < 4 * Real.log M / R := by positivity
  linarith

/-- Pole-safe 3-4-1 zero-free theorem for the principal Dedekind zeta function `F = (z - 1) * L`
itself when `|t| ≥ 10 * δ = R / (30 * log M)`. -/
theorem zf_zero_free_principal_nonreal {F L : ℂ → ℂ} {R M t β : ℝ} {s₀ : ℂ}
    (hR : 0 < R) (hM : Real.exp 1 ≤ M)
    (ht : 10 * (R / (300 * Real.log M)) ≤ |t|)
    (hβ_lo : 1 - R / (1500 * Real.log M) ≤ β) (hβ_hi : β ≤ 1)
    (hs₀ : s₀ = ((1 + R / (300 * Real.log M) : ℝ) : ℂ))
    (hF0 : DiffContOnCl ℂ F (Metric.ball s₀ R))
    (hFL0 : F =ᶠ[nhds s₀] (fun z => (z - 1) * L z))
    (hL0_at : DifferentiableAt ℂ L s₀) (hL0_ne : L s₀ ≠ 0)
    (hF0_b : ∀ z ∈ Metric.closedBall s₀ R, ‖F z‖ ≤ M * ‖F s₀‖)
    (hF0_z : ∀ w ∈ Metric.closedBall s₀ (R / 2), F w = 0 → w.re ≤ 1)
    (hF1 : DiffContOnCl ℂ F (Metric.ball (s₀ + (t : ℂ) * Complex.I) R))
    (hFL1 : F =ᶠ[nhds (s₀ + (t : ℂ) * Complex.I)] (fun z => (z - 1) * L z))
    (hL1_at : DifferentiableAt ℂ L (s₀ + (t : ℂ) * Complex.I))
    (hL1_ne : L (s₀ + (t : ℂ) * Complex.I) ≠ 0)
    (hF1_b : ∀ z ∈ Metric.closedBall (s₀ + (t : ℂ) * Complex.I) R,
      ‖F z‖ ≤ M * ‖F (s₀ + (t : ℂ) * Complex.I)‖)
    (hF1_z : ∀ w ∈ Metric.closedBall (s₀ + (t : ℂ) * Complex.I) (R / 2), F w = 0 → w.re ≤ 1)
    (hF2 : DiffContOnCl ℂ F (Metric.ball (s₀ + (2 * t : ℂ) * Complex.I) R))
    (hFL2 : F =ᶠ[nhds (s₀ + (2 * t : ℂ) * Complex.I)] (fun z => (z - 1) * L z))
    (hL2_at : DifferentiableAt ℂ L (s₀ + (2 * t : ℂ) * Complex.I))
    (hL2_ne : L (s₀ + (2 * t : ℂ) * Complex.I) ≠ 0)
    (hF2_b : ∀ z ∈ Metric.closedBall (s₀ + (2 * t : ℂ) * Complex.I) R,
      ‖F z‖ ≤ M * ‖F (s₀ + (2 * t : ℂ) * Complex.I)‖)
    (hF2_z : ∀ w ∈ Metric.closedBall (s₀ + (2 * t : ℂ) * Complex.I) (R / 2), F w = 0 → w.re ≤ 1)
    (h341 : 0 ≤ 3 * (-(deriv L s₀ / L s₀).re) +
        4 * (-(deriv L (s₀ + (t : ℂ) * Complex.I) / L (s₀ + (t : ℂ) * Complex.I)).re) +
        (-(deriv L (s₀ + (2 * t : ℂ) * Complex.I) / L (s₀ + (2 * t : ℂ) * Complex.I)).re)) :
    F ((β : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  have hlog1 : 1 ≤ Real.log M := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) hM
  have hM1 : 1 ≤ M := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hM
  set δ : ℝ := R / (300 * Real.log M)
  have hδ : 0 < δ := by positivity
  have hs0_re : s₀.re = 1 + δ := by rw [hs₀, Complex.ofReal_re]
  have hs0_im : s₀.im = 0 := by rw [hs₀, Complex.ofReal_im]
  have hs0_ne1 : s₀ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs0_re] at this; linarith
  have h0 := zf_landau_re_logderiv_pole_ge hR hM1 hs0_ne1 hF0 hFL0 hL0_at hL0_ne hF0_b
    (fun w hw h => (hF0_z w hw h).trans (by linarith))
  have h1re_pole0 : (1 / (s₀ - 1)).re = 1 / δ := by
    have hsub : s₀ - 1 = (δ : ℂ) := by rw [hs₀]; simp [δ]
    rw [hsub, show (1 : ℂ) / (δ : ℂ) = ((1 / δ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [h1re_pole0] at h0
  set s₁ : ℂ := s₀ + (t : ℂ) * Complex.I
  set ρ : ℂ := (β : ℂ) + (t : ℂ) * Complex.I
  have hs1_re : s₁.re = 1 + δ := by simp [s₁, hs0_re]
  have hs1_ne1 : s₁ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs1_re] at this; linarith
  have hρ_sub : s₁ - ρ = ((1 + δ - β : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [s₁, ρ, hs0_re, hs0_im]
  have hgap_lo : δ ≤ 1 + δ - β := by linarith
  have hgap_hi : 1 + δ - β ≤ (6 / 5 : ℝ) * δ := by
    have : R / (1500 * Real.log M) = δ / 5 := by dsimp [δ]; ring
    linarith
  have hρ_mem : ρ ∈ Metric.closedBall s₁ (R / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, hρ_sub,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hδ_le : δ ≤ R / 300 := by
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have h1 := zf_landau_re_logderiv_pole_ge_one_zero hR hM1 hs1_ne1 hF1 hFL1 hL1_at hL1_ne hF1_b
    (fun w hw h => (hF1_z w hw h).trans (by linarith [hs1_re])) hρ_mem hzero
  have h1re_zero : (1 / (s₁ - ρ)).re = 1 / (1 + δ - β) := by
    rw [hρ_sub, show (1 : ℂ) / ((1 + δ - β : ℝ) : ℂ) = ((1 / (1 + δ - β) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [h1re_zero] at h1
  have ht2 : (10 * δ) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]; exact pow_le_pow_left₀ (by positivity) ht 2
  have h1re_pole1 : (1 / (s₁ - 1)).re ≤ (1 / 100 : ℝ) / δ := by
    have hsub : s₁ - 1 = (δ : ℂ) + (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [s₁, hs0_re, hs0_im]
    rw [hsub, one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add]
    have hden : 100 * δ ^ 2 ≤ δ * δ + t * t := by nlinarith
    calc δ / (δ * δ + t * t) ≤ δ / (100 * δ ^ 2) :=
          div_le_div_of_nonneg_left hδ.le (by positivity) hden
      _ = (1 / 100 : ℝ) / δ := by field_simp
  set s₂ : ℂ := s₀ + (2 * t : ℂ) * Complex.I
  have hs2_re : s₂.re = 1 + δ := by simp [s₂, hs0_re]
  have hs2_ne1 : s₂ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs2_re] at this; linarith
  have h2 := zf_landau_re_logderiv_pole_ge hR hM1 hs2_ne1 hF2 hFL2 hL2_at hL2_ne hF2_b
    (fun w hw h => (hF2_z w hw h).trans (by linarith [hs2_re]))
  have h2re_pole : (1 / (s₂ - 1)).re ≤ (1 / 100 : ℝ) / δ := by
    have hsub : s₂ - 1 = (δ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [s₂, hs0_re, hs0_im]
    rw [hsub, one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add]
    have hden : 100 * δ ^ 2 ≤ δ * δ + 2 * t * (2 * t) := by nlinarith
    calc δ / (δ * δ + 2 * t * (2 * t)) ≤ δ / (100 * δ ^ 2) :=
          div_le_div_of_nonneg_left hδ.le (by positivity) hden
      _ = (1 / 100 : ℝ) / δ := by field_simp
  have h4div : (10 / 3 : ℝ) / δ ≤ 4 / (1 + δ - β) := by
    calc (10 / 3 : ℝ) / δ = 4 / ((6 / 5 : ℝ) * δ) := by field_simp; ring
      _ ≤ 4 / (1 + δ - β) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hgap_hi
  have hcomb : 0 ≤ (3 + 5 / 100 : ℝ) / δ - 4 / (1 + δ - β) + (32 * Real.log M + 4) / R := by
    have heq0 : 3 * (1 / δ) + 4 * ((1 / 100 : ℝ) / δ) + (1 / 100 : ℝ) / δ = (3 + 5 / 100 : ℝ) / δ := by ring
    have heq1 : 4 * (1 / (1 + δ - β)) = 4 / (1 + δ - β) := by ring
    have heq2 : 3 * (4 * Real.log M / R) + 4 * ((4 * Real.log M + 1) / R) + 4 * Real.log M / R =
        (32 * Real.log M + 4) / R := by ring
    linarith
  have hδinv : (17 / 60 : ℝ) / δ = 85 * Real.log M / R := by dsimp [δ]; field_simp; ring
  have h36 : (32 * Real.log M + 4) / R ≤ 36 * Real.log M / R :=
    div_le_div_of_nonneg_right (by linarith) hR.le
  have hpos_contra : 49 * Real.log M / R ≤ 0 := by
    have hdiff : (3 + 5 / 100 : ℝ) / δ - (10 / 3 : ℝ) / δ = -((17 / 60 : ℝ) / δ) := by ring
    have hdiff2 : 85 * Real.log M / R - 36 * Real.log M / R = 49 * Real.log M / R := by ring
    linarith
  have hpos : 0 < 49 * Real.log M / R := by positivity
  linarith

/-- Pole-safe real-quadratic small-`|t|` non-real zero exclusion using `F₀` directly. -/
theorem zf_zero_free_real_quad_small_t {F₀ L₀ L₁ : ℂ → ℂ} {R M t β : ℝ} {s₀ : ℂ}
    (hR : 0 < R) (hM : Real.exp 1 ≤ M)
    (ht0 : t ≠ 0) (ht_hi : |t| ≤ R / (200 * Real.log M))
    (hβ_lo : 1 - R / (200 * Real.log M) ≤ β) (hβ_hi : β ≤ 1)
    (hs₀ : s₀ = ((1 + R / (40 * Real.log M) : ℝ) : ℂ))
    (hF0 : DiffContOnCl ℂ F₀ (Metric.ball s₀ R))
    (hFL0 : F₀ =ᶠ[nhds s₀] (fun z => (z - 1) * L₀ z))
    (hL0_at : DifferentiableAt ℂ L₀ s₀) (hL0_ne : L₀ s₀ ≠ 0)
    (hF0_b : ∀ z ∈ Metric.closedBall s₀ R, ‖F₀ z‖ ≤ M * ‖F₀ s₀‖)
    (hF0_z : ∀ w ∈ Metric.closedBall s₀ (R / 2), F₀ w = 0 → w.re ≤ 1)
    (hL1 : DiffContOnCl ℂ L₁ (Metric.ball s₀ R))
    (hL1_ne : L₁ s₀ ≠ 0)
    (hL1_b : ∀ z ∈ Metric.closedBall s₀ R, ‖L₁ z‖ ≤ M * ‖L₁ s₀‖)
    (hL1_z : ∀ w ∈ Metric.closedBall s₀ (R / 2), L₁ w = 0 → w.re ≤ 1)
    (hL1_conj : ∀ z : ℂ, 3 / 4 < z.re → L₁ (starRingEnd ℂ z) = starRingEnd ℂ (L₁ z))
    (hβ_gt : 3 / 4 < β)
    (hnonneg : (deriv L₀ s₀ / L₀ s₀ + deriv L₁ s₀ / L₁ s₀).re ≤ 0) :
    L₁ ((β : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  have hlog1 : 1 ≤ Real.log M := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) hM
  have hM1 : 1 ≤ M := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hM
  set δ : ℝ := R / (40 * Real.log M)
  have hδ : 0 < δ := by positivity
  have hs0_re : s₀.re = 1 + δ := by rw [hs₀, Complex.ofReal_re]
  have hs0_im : s₀.im = 0 := by rw [hs₀, Complex.ofReal_im]
  have hs0_ne1 : s₀ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs0_re] at this; linarith
  let F : ℂ → ℂ := fun z => F₀ z * L₁ z
  have hF_dc : DiffContOnCl ℂ F (Metric.ball s₀ R) :=
    ⟨hF0.differentiableOn.mul hL1.differentiableOn, hF0.continuousOn.mul hL1.continuousOn⟩
  have hF0_eq : F₀ s₀ = (s₀ - 1) * L₀ s₀ := hFL0.eq_of_nhds
  have hF0s0 : F₀ s₀ ≠ 0 := by rw [hF0_eq]; exact mul_ne_zero (sub_ne_zero.mpr hs0_ne1) hL0_ne
  have hFs0 : F s₀ ≠ 0 := mul_ne_zero hF0s0 hL1_ne
  have hF_b : ∀ z ∈ Metric.closedBall s₀ R, ‖F z‖ ≤ M ^ 2 * ‖F s₀‖ := by
    intro z hz
    dsimp [F]
    calc ‖F₀ z * L₁ z‖ = ‖F₀ z‖ * ‖L₁ z‖ := norm_mul _ _
      _ ≤ (M * ‖F₀ s₀‖) * (M * ‖L₁ s₀‖) :=
          mul_le_mul (hF0_b z hz) (hL1_b z hz) (norm_nonneg _) (by positivity)
      _ = M ^ 2 * (‖F₀ s₀‖ * ‖L₁ s₀‖) := by ring
      _ = M ^ 2 * ‖F₀ s₀ * L₁ s₀‖ := by rw [← norm_mul]
  have hF_z : ∀ w ∈ Metric.closedBall s₀ (R / 2), F w = 0 → w.re ≤ s₀.re := by
    intro w hw hFw
    rcases mul_eq_zero.mp hFw with h0 | h1
    · exact (hF0_z w hw h0).trans (by linarith [hs0_re])
    · exact (hL1_z w hw h1).trans (by linarith [hs0_re])
  set ρ₁ : ℂ := (β : ℂ) + (t : ℂ) * Complex.I
  set ρ₂ : ℂ := starRingEnd ℂ ρ₁
  have hρ₁_re : ρ₁.re = β := by simp [ρ₁]
  have hρ₁_im : ρ₁.im = t := by simp [ρ₁]
  have hρ₂_re : ρ₂.re = β := by simp [ρ₂, ρ₁]
  have hρ₂_im : ρ₂.im = -t := by simp [ρ₂, ρ₁]
  have hρ_ne : ρ₁ ≠ ρ₂ := by
    intro h; have := congrArg Complex.im h; rw [hρ₁_im, hρ₂_im] at this; exact ht0 (by linarith)
  have hFρ₁ : F ρ₁ = 0 := by simp [F, hzero]
  have hFρ₂ : F ρ₂ = 0 := by
    have hL1ρ₂ : L₁ ρ₂ = 0 := by
      dsimp [ρ₂]; rw [hL1_conj ρ₁ (by rw [hρ₁_re]; exact hβ_gt), hzero, map_zero]
    simp [F, hL1ρ₂]
  have hgap : 0 < 1 + δ - β := by linarith
  have hgap_hi : 1 + δ - β ≤ (6 / 5 : ℝ) * δ := by
    have : R / (200 * Real.log M) = δ / 5 := by dsimp [δ]; ring
    linarith
  have ht_le : |t| ≤ δ / 5 := by
    have : R / (200 * Real.log M) = δ / 5 := by dsimp [δ]; ring
    linarith
  have hδ_le : δ ≤ R / 40 := by
    dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hdist_le : ∀ ρ : ℂ, ρ.re = β → |ρ.im| = |t| → ρ ∈ Metric.closedBall s₀ (R / 2) := by
    intro ρ hre him
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub_re : (ρ - s₀).re = β - (1 + δ) := by simp [hre, hs0_re]
    have hsub_im : (ρ - s₀).im = ρ.im := by simp [hs0_im]
    have hnsq : ‖ρ - s₀‖ ^ 2 = (1 + δ - β) ^ 2 + |t| ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hsub_re, hsub_im]
      have : ρ.im * ρ.im = |t| ^ 2 := by rw [← sq, ← sq_abs, him]
      nlinarith
    have hle_sq : ‖ρ - s₀‖ ^ 2 ≤ (R / 2) ^ 2 := by
      rw [hnsq]
      have h1 : (1 + δ - β) ^ 2 ≤ ((6 / 5 : ℝ) * δ) ^ 2 := pow_le_pow_left₀ hgap.le hgap_hi 2
      have h2 : |t| ^ 2 ≤ (δ / 5) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht_le 2
      nlinarith
    nlinarith [norm_nonneg (ρ - s₀)]
  have hρ₁_mem : ρ₁ ∈ Metric.closedBall s₀ (R / 2) := hdist_le ρ₁ hρ₁_re (by rw [hρ₁_im])
  have hρ₂_mem : ρ₂ ∈ Metric.closedBall s₀ (R / 2) := hdist_le ρ₂ hρ₂_re (by rw [hρ₂_im, abs_neg])
  have htwo := at_landau_re_logderiv_ge_two_zeros hR (one_le_pow₀ hM1) hF_dc hFs0 hF_b hF_z
    hρ₁_mem hFρ₁ hρ₂_mem hFρ₂ hρ_ne
  -- Evaluate deriv F s₀ / F s₀ = 1/(s₀ - 1) + deriv L₀ s₀ / L₀ s₀ + deriv L₁ s₀ / L₁ s₀
  have hL1_at : DifferentiableAt ℂ L₁ s₀ :=
    hL1.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  have hF0_at : HasDerivAt F₀ (1 * L₀ s₀ + (s₀ - 1) * deriv L₀ s₀) s₀ := by
    have h1 : HasDerivAt (fun z => (z - 1) * L₀ z) (1 * L₀ s₀ + (s₀ - 1) * deriv L₀ s₀) s₀ :=
      ((hasDerivAt_id s₀).sub_const 1).mul hL0_at.hasDerivAt
    exact h1.congr_of_eventuallyEq hFL0
  have hF_logderiv : deriv F s₀ / F s₀ =
      1 / (s₀ - 1) + (deriv L₀ s₀ / L₀ s₀ + deriv L₁ s₀ / L₁ s₀) := by
    have hdF : HasDerivAt F ((1 * L₀ s₀ + (s₀ - 1) * deriv L₀ s₀) * L₁ s₀ + F₀ s₀ * deriv L₁ s₀) s₀ :=
      hF0_at.mul hL1_at.hasDerivAt
    rw [hdF.deriv]
    dsimp only [F]
    rw [hF0_eq]
    have hne1 : s₀ - 1 ≠ 0 := sub_ne_zero.mpr hs0_ne1
    field_simp [hne1, hL0_ne, hL1_ne]; ring
  have hpole_re : (1 / (s₀ - 1)).re = 1 / δ := by
    have hsub : s₀ - 1 = (δ : ℂ) := by rw [hs₀]; simp [δ]
    rw [hsub, show (1 : ℂ) / (δ : ℂ) = ((1 / δ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hre_le : (deriv F s₀ / F s₀).re ≤ 1 / δ := by
    rw [hF_logderiv, Complex.add_re, hpole_re]; linarith
  -- Lower bound Re(1/(s₀ - ρ₁)) and Re(1/(s₀ - ρ₂))
  have hre_inv : ∀ ρ : ℂ, ρ.re = β → |ρ.im| = |t| → (4 / 5 : ℝ) / δ ≤ (1 / (s₀ - ρ)).re := by
    intro ρ hre him
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    have hsub_re : (s₀ - ρ).re = 1 + δ - β := by simp [hs0_re, hre]
    have hsub_im : (s₀ - ρ).im = -ρ.im := by simp [hs0_im]
    rw [hsub_re, hsub_im]
    have him2 : (-ρ.im) * (-ρ.im) = |t| ^ 2 := by rw [neg_mul_neg, ← sq, ← sq_abs, him]
    rw [him2]
    have hden_le : (1 + δ - β) * (1 + δ - β) + |t| ^ 2 ≤ (5 / 4 : ℝ) * (1 + δ - β) * δ := by
      have h1 : |t| ^ 2 ≤ (δ / 5) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht_le 2
      have hgap_lo : δ ≤ 1 + δ - β := by linarith only [hβ_hi]
      have h2 : (1 + δ - β) * (1 + δ - β) + (δ / 5) ^ 2 ≤ (5 / 4 : ℝ) * (1 + δ - β) * δ := by
        nlinarith only [hδ, hgap_lo, hgap_hi]
      linarith only [h1, h2]
    calc (4 / 5 : ℝ) / δ = (1 + δ - β) / ((5 / 4 : ℝ) * (1 + δ - β) * δ) := by
          field_simp [hδ.ne', hgap.ne']
      _ ≤ (1 + δ - β) / ((1 + δ - β) * (1 + δ - β) + |t| ^ 2) :=
          div_le_div_of_nonneg_left hgap.le (by positivity) hden_le
  have h1 := hre_inv ρ₁ hρ₁_re (by rw [hρ₁_im])
  have h2 := hre_inv ρ₂ hρ₂_re (by rw [hρ₂_im, abs_neg])
  have hlog_sq : Real.log (M ^ 2) = 2 * Real.log M := by rw [Real.log_pow]; norm_num
  rw [hlog_sq] at htwo
  have hbound_err : (4 * (2 * Real.log M) + 2) / R ≤ 10 * Real.log M / R :=
    div_le_div_of_nonneg_right (by linarith) hR.le
  have hδ_val : (3 / 5 : ℝ) / δ = 24 * Real.log M / R := by dsimp [δ]; field_simp; ring
  have hcontra : 14 * Real.log M / R ≤ 0 := by
    have hdiff : (4 / 5 : ℝ) / δ + (4 / 5 : ℝ) / δ - 1 / δ = (3 / 5 : ℝ) / δ := by ring
    have hdiff2 : 24 * Real.log M / R - 10 * Real.log M / R = 14 * Real.log M / R := by ring
    linarith
  have hpos : 0 < 14 * Real.log M / R := by positivity
  linarith

/-! ### Section 3: Non-Principal Case Classification, Conjugation, and Ball-Near-1 Log Bound -/

/-- Exact characterization of when the squared tuple `(χ², sqM, sqK1, sqK2)` equals `(1, 0, 0, 0)`. -/
lemma zf_sq_eq_principal_iff {q : ℕ} [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    (hne : ¬(χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0)) :
    (χ ^ 2 = 1 ∧ hecke_sqM χ m k2 = 0 ∧ hecke_sqK1 χ k1 k2 = 0 ∧ hecke_sqK2 k2 = 0) ↔
      (χ ≠ 1 ∧ χ ^ 2 = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 ∧
        (∀ u : Cyc5, IsUnit u → hecke_charEval χ u = 1)) := by
  constructor
  · rintro ⟨hsq, hM, hK1, hK2⟩
    have hk2 : k2 = 0 := by
      unfold hecke_sqK2 hecke_mulK2 at hK2; omega
    subst hk2
    have ha1_0 : hecke_a1 χ k1 0 = 0 := by
      have ha := hecke_a1_sq_param χ k1 0
      rw [hsq, hK1, show hecke_sqK2 0 = 0 from rfl, hecke_a1_principal_zero] at ha
      omega
    have hk1 : k1 = 0 := by
      unfold hecke_a1 at ha1_0
      have hc0 := hecke_c_nonneg χ 0
      have hc9 := hecke_c_le_nine χ 0
      omega
    subst hk1
    have hc0 : hecke_c χ 0 = 0 := by simpa [hecke_a1] using ha1_0
    have hts0 : hecke_torsionShift χ = 0 := by
      have hdvd := hecke_ten_dvd_torsion_balance χ 0
      rw [hc0] at hdvd
      simp only [mul_zero, add_zero, zero_sub, dvd_neg] at hdvd
      have h0 := hecke_torsionShift_nonneg χ
      have h9 := hecke_torsionShift_lt_ten χ
      rcases hdvd with ⟨d, hd⟩
      omega
    have hneg : hecke_charEval χ negZeta = 1 := by
      rw [hecke_charEval_negZeta_eq_exp, hts0]; simp
    have htau_0 : hecke_tau χ m 0 = 0 := by
      have ht := hecke_tau_sq_param χ m 0
      rw [hsq, hM, show hecke_sqK2 0 = 0 from rfl, hecke_tau_principal_zero] at ht
      linarith
    have hm_alpha : (m : ℝ) + hecke_alpha χ 0 = 0 := by
      unfold hecke_tau at htau_0
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hlog : Real.log phi ≠ 0 := (Real.log_pos phi_gt_one).ne'
      have h1 := mul_eq_zero.mp ((div_eq_zero_iff.mp htau_0).resolve_right hlog)
      exact h1.resolve_right hpi
    have hm0 : m = 0 := by
      have ha0 := hecke_alpha_nonneg χ 0
      have ha1 := hecke_alpha_lt_one χ 0
      have hlo : (-1 : ℝ) < (m : ℝ) := by linarith
      have hhi : (m : ℝ) ≤ 0 := by linarith
      have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
      have hhi' : m ≤ 0 := by exact_mod_cast hhi
      omega
    subst hm0
    have halpha0 : hecke_alpha χ 0 = 0 := by simpa using hm_alpha
    have hphi : hecke_charEval χ Cyc5.phiUnit = 1 := by
      have h1 := hecke_charEval_phiUnit_mul_sign_eq_exp χ 0
      rw [phiZpow_one, zpow_zero, mul_one, halpha0] at h1
      simpa using h1
    have hunit : ∀ u : Cyc5, IsUnit u → hecke_charEval χ u = 1 := by
      intro u hu
      obtain ⟨r, k, rfl⟩ := unit_classification hu
      rw [hecke_charEval_mul, hecke_charEval_pow, hneg, one_pow, one_mul]
      have hphiZ : ∀ n : ℤ, hecke_charEval χ (phiZpow n) = 1 := by
        intro n
        cases n with
        | ofNat n =>
          have hpow : phiZpow (Int.ofNat n) = Cyc5.phiUnit ^ n := rfl
          rw [hpow, hecke_charEval_pow, hphi, one_pow]
        | negSucc n =>
          have h1 : hecke_charEval χ (phiZpow (-1)) = 1 := by
            have hmul : Cyc5.phiUnit * phiZpow (-1) = 1 := by
              rw [← phiZpow_one, ← phiZpow_add]; simp [phiZpow_zero]
            have h2 := congrArg (hecke_charEval χ) hmul
            rw [hecke_charEval_mul, hphi, one_mul, hecke_charEval_one] at h2
            exact h2
          have hpow : phiZpow (Int.negSucc n) = (phiZpow (-1)) ^ (n + 1) := by
            rw [phiZpow_neg_one]; rfl
          rw [hpow, hecke_charEval_pow, h1, one_pow]
      exact hphiZ k
    have hχ_ne : χ ≠ 1 := fun h1 => hne ⟨h1, rfl, rfl, rfl⟩
    exact ⟨hχ_ne, hsq, rfl, rfl, rfl, hunit⟩
  · rintro ⟨_, hsq, rfl, rfl, rfl, hunit⟩
    have hneg := hunit negZeta isUnit_negZeta
    have hphi := hunit Cyc5.phiUnit isUnit_phiUnit
    have hts : hecke_torsionShift χ = 0 := by
      have huniq := (Classical.choose_spec
        (hecke_exists_unique_fin10_of_pow_ten (hecke_charEval_negZeta_pow_ten χ))).2
      have h0 : hecke_charEval χ negZeta =
          Complex.exp (↑(-(2 * Real.pi * ((⟨0, by decide⟩ : Fin 10).val : ℝ) / 10)) * Complex.I) := by
        rw [hneg]; simp
      have heq := huniq ⟨0, by decide⟩ h0
      unfold hecke_torsionShift; rw [← heq]; rfl
    have hc0 : hecke_c χ 0 = 0 := by simp [hecke_c, hts]
    have ha1_0 : hecke_a1 χ 0 0 = 0 := by simp [hecke_a1, hc0]
    have hK1 : hecke_sqK1 χ 0 0 = 0 := by
      have ha := hecke_a1_sq_param χ 0 0
      rw [hsq, show hecke_sqK2 0 = 0 from rfl, ha1_0, mul_zero] at ha
      unfold hecke_a1 at ha
      rw [hecke_c_principal_zero, add_zero] at ha
      omega
    have halp0 : hecke_alpha χ 0 = 0 := by
      unfold hecke_alpha; rw [phiZpow_one, hphi, zpow_zero, mul_one]; exact hecke_phaseOfUnit_one
    have htau0 : hecke_tau χ 0 0 = 0 := by simp [hecke_tau, halp0]
    have hM : hecke_sqM χ 0 0 = 0 := by
      have ht := hecke_tau_sq_param χ 0 0
      rw [hsq, show hecke_sqK2 0 = 0 from rfl, htau0, mul_zero] at ht
      unfold hecke_tau at ht
      rw [hecke_alpha_principal_zero, add_zero] at ht
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hlog : Real.log phi ≠ 0 := (Real.log_pos phi_gt_one).ne'
      have h1 := mul_eq_zero.mp ((div_eq_zero_iff.mp ht).resolve_right hlog)
      exact_mod_cast h1.resolve_right hpi
    exact ⟨hsq, hM, hK1, rfl⟩

/-- Schwarz reflection `L(conj z) = conj(L(z))` on `Re z > 3/4` for real quadratic unit-trivial `χ`. -/
lemma zf_LFunction_conj_symm {q : ℕ} [NeZero q] (χ : hecke_Char q)
    (hsq : χ ^ 2 = 1) (hneg : hecke_charEval χ negZeta = 1)
    (hphi : hecke_charEval χ Cyc5.phiUnit = 1) {z : ℂ} (hz : 3 / 4 < z.re) :
    hecke_LFunction q χ 0 0 0 (starRingEnd ℂ z) =
      starRingEnd ℂ (hecke_LFunction q χ 0 0 0 z) := by
  unfold hecke_LFunction
  have hmc_conj : starRingEnd ℂ (hecke_mainCoeff q χ 0 0 0) = hecke_mainCoeff q χ 0 0 0 := by
    by_cases hχ : χ = 1
    · subst hχ; rw [hecke_mainCoeff_principal, Complex.conj_ofReal]
    · rw [hecke_mainCoeff_eq_zero (fun h => hχ h.1), map_zero]
  have hint_conj : hecke_LIntegral q χ 0 0 0 (starRingEnd ℂ z) =
      starRingEnd ℂ (hecke_LIntegral q χ 0 0 0 z) := by
    unfold hecke_LIntegral
    have hint := hecke_LIntegral_integrableOn q χ 0 0 0 hz
    have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
    rw [← hcomm]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    rw [map_mul]
    have hrem_conj : starRingEnd ℂ (hecke_remainder q χ 0 0 0 t) = hecke_remainder q χ 0 0 0 t := by
      have him0 : (hecke_remainder q χ 0 0 0 t).im = 0 := by
        unfold hecke_remainder hecke_ballSum
        rw [Complex.sub_im, Complex.im_sum]
        have hs1 : ∑ x ∈ cPrimaryBall ⌊t⌋₊, (hecke_grossen q χ 0 0 0 x).im = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [hecke_grossen_unit_trivial χ hneg hphi (mem_cPrimaryBall.mp hx).1.1]
          exact hecke_charEval_im_eq_zero_of_sq_eq_one hsq x
        have hs2 : (hecke_mainCoeff q χ 0 0 0 * (t : ℂ)).im = 0 := by
          by_cases hχ : χ = 1
          · subst hχ; rw [hecke_mainCoeff_principal, ← Complex.ofReal_mul, Complex.ofReal_im]
          · rw [hecke_mainCoeff_eq_zero (fun h => hχ h.1), zero_mul, Complex.zero_im]
        rw [hs1, hs2, sub_self]
      apply Complex.ext
      · simp
      · rw [Complex.conj_im, him0, neg_zero]
    have hcp_conj : starRingEnd ℂ ((t : ℂ) ^ (-(z + 1))) = (t : ℂ) ^ (-(starRingEnd ℂ z + 1)) := by
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      rw [Complex.cpow_def_of_ne_zero htc, Complex.cpow_def_of_ne_zero htc, ← Complex.exp_conj,
        map_mul, ← Complex.ofReal_log ht0.le, Complex.conj_ofReal, map_neg, map_add, map_one]
    rw [hrem_conj, hcp_conj]
  rw [map_add, map_mul, map_mul, map_div₀, map_sub, map_one, hmc_conj, hint_conj]

/-- For real quadratic unit-trivial `χ` and real `σ > 1`, `Re((L₀'/L₀ + L₁'/L₁)(σ)) ≤ 0`. -/
lemma zf_twoFactor_logderiv_re_nonpos {q : ℕ} [NeZero q] (χ : hecke_Char q)
    (hsq : χ ^ 2 = 1) (hneg : hecke_charEval χ negZeta = 1)
    (hphi : hecke_charEval χ Cyc5.phiUnit = 1) {σ : ℝ} (hσ : 1 < σ) :
    (deriv (hecke_LFunction q 1 0 0 0) (σ : ℂ) / hecke_LFunction q 1 0 0 0 (σ : ℂ) +
      deriv (hecke_LFunction q χ 0 0 0) (σ : ℂ) / hecke_LFunction q χ 0 0 0 (σ : ℂ)).re ≤ 0 := by
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  have h1 : -(deriv (hecke_LFunction q 1 0 0 0) (σ : ℂ) / hecke_LFunction q 1 0 0 0 (σ : ℂ)) =
      hecke_vonMangoldtSeries q 1 0 0 0 (σ : ℂ) := by
    rw [zf_deriv_LFunction_eq_LSeries q 1 0 0 0 hs, hecke_LFunction_eq_LSeries q 1 0 0 0 hs,
      hecke_neg_logDeriv_eq_vonMangoldt q 1 0 0 0 hs]
  have h2 : -(deriv (hecke_LFunction q χ 0 0 0) (σ : ℂ) / hecke_LFunction q χ 0 0 0 (σ : ℂ)) =
      hecke_vonMangoldtSeries q χ 0 0 0 (σ : ℂ) := by
    rw [zf_deriv_LFunction_eq_LSeries q χ 0 0 0 hs, hecke_LFunction_eq_LSeries q χ 0 0 0 hs,
      hecke_neg_logDeriv_eq_vonMangoldt q χ 0 0 0 hs]
  suffices hnn : 0 ≤ (hecke_vonMangoldtSeries q 1 0 0 0 (σ : ℂ) +
      hecke_vonMangoldtSeries q χ 0 0 0 (σ : ℂ)).re by
    rw [← h1, ← h2, ← neg_add, Complex.neg_re] at hnn; linarith
  have hs0 := hecke_vonMangoldtSeries_summable q 1 0 0 0 hs
  have hs1 := hecke_vonMangoldtSeries_summable q χ 0 0 0 hs
  have hre0 : (hecke_vonMangoldtSeries q 1 0 0 0 (σ : ℂ)).re =
      ∑' n : ℕ, (hecke_vonMangoldtCoeff q 1 0 0 0 n * (n : ℂ) ^ (-(σ : ℂ))).re := by
    unfold hecke_vonMangoldtSeries
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.hasSum hs0.hasSum).tsum_eq.symm
  have hre1 : (hecke_vonMangoldtSeries q χ 0 0 0 (σ : ℂ)).re =
      ∑' n : ℕ, (hecke_vonMangoldtCoeff q χ 0 0 0 n * (n : ℂ) ^ (-(σ : ℂ))).re := by
    unfold hecke_vonMangoldtSeries
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.hasSum hs1.hasSum).tsum_eq.symm
  have hsre0 : Summable (fun n : ℕ => (hecke_vonMangoldtCoeff q 1 0 0 0 n * (n : ℂ) ^ (-(σ : ℂ))).re) := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.summable hs0
  have hsre1 : Summable (fun n : ℕ => (hecke_vonMangoldtCoeff q χ 0 0 0 n * (n : ℂ) ^ (-(σ : ℂ))).re) := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.summable hs1
  rw [Complex.add_re, hre0, hre1, ← hsre0.tsum_add hsre1]
  refine tsum_nonneg fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hecke_vonMangoldtCoeff_zero]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcp : (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
    rw [hcp, ← Complex.add_re, ← add_mul, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.ofReal_re]
    refine mul_nonneg ?_ (Real.rpow_nonneg hn_pos.le _)
    unfold hecke_vonMangoldtCoeff
    rw [← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_nonneg fun x hx => ?_
    have hxp := (mem_hecke_normSlice.mp hx).1
    rw [← mul_add, Complex.re_ofReal_mul]
    refine mul_nonneg (cLambda_nonneg x) ?_
    rw [hecke_grossen_principal_zero q hxp.1, hecke_grossen_unit_trivial χ hneg hphi hxp.1,
      Complex.add_re]
    by_cases hcop : IsCoprime x (q : Cyc5)
    · rw [hecke_charEval_principal, ite_eq_left hcop, Complex.one_re]
      have hre := hecke_charEval_re_mem_of_sq_eq_one hsq x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hre
      rcases hre with h | h | h <;> rw [h] <;> norm_num
    · rw [(hecke_charEval_eq_zero_iff 1 x).mpr hcop, (hecke_charEval_eq_zero_iff χ x).mpr hcop]
      simp

/-- Uniform logarithmic upper bound `‖hecke_LFunction q χ 0 0 0 z‖ ≤ C_bl * log (q + 2)` on the
small disc `Metric.ball 1 (1 / (32 * log (q + 2)))` for every non-principal `χ ≠ 1`. -/
theorem zf_LFunction_ball_one_log_bound :
    ∃ C_bl : ℝ, 0 < C_bl ∧
      ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q), χ ≠ 1 →
        ∀ z ∈ Metric.ball (1 : ℂ) (1 / (32 * Real.log ((q : ℝ) + 2))),
          ‖hecke_LFunction q χ 0 0 0 z‖ ≤ C_bl * Real.log ((q : ℝ) + 2) := by
  obtain ⟨C_ball, hC_ball, hball⟩ := card_cPrimaryBall_le
  have hCs := hecke_Csum_pos
  let C_bl : ℝ := 2 * (Real.exp (1 / 2) * 16 * C_ball + 6 * hecke_Csum)
  refine ⟨C_bl, by dsimp [C_bl]; positivity, fun q _ χ hχ z hz => ?_⟩
  have hne : ¬(χ = 1 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) := fun h => hχ h.1
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq1
  have hlog3 : (1 : ℝ) ≤ Real.log ((q : ℝ) + 2) := by
    have he3 : Real.exp 1 ≤ (q : ℝ) + 2 := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((q : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) he3
  let r : ℝ := 1 / (32 * Real.log ((q : ℝ) + 2))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_le : r ≤ 1 / 32 := by
    dsimp [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hdist : ‖z - 1‖ < r := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hz
  have hz_re_lo : 1 - r ≤ z.re := by
    have hre : |z.re - 1| ≤ ‖z - 1‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - 1)
    linarith [(abs_le.mp (hre.trans hdist.le)).1]
  have hz_re_31 : 31 / 32 ≤ z.re := by linarith
  have hz_norm : ‖z‖ ≤ 2 := by
    have := norm_sub_norm_le z 1
    rw [norm_one] at this; linarith
  rw [hecke_LFunction_eq_mul_LIntegral hne, norm_mul]
  -- Split hecke_LIntegral at X0 = q ^ 16
  unfold hecke_LIntegral
  let X0 : ℝ := (q : ℝ) ^ (16 : ℕ)
  have hX0_ge1 : (1 : ℝ) ≤ X0 := one_le_pow₀ hq1
  have hX0_pos : (0 : ℝ) < X0 := lt_of_lt_of_le zero_lt_one hX0_ge1
  have hint_full := hecke_LIntegral_integrableOn q χ 0 0 0 (s := z) (by linarith)
  have hdisj : Disjoint (Set.Ioc (1 : ℝ) X0) (Set.Ioi X0) := Set.Ioc_disjoint_Ioi le_rfl
  have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 X0 ∪ Set.Ioi X0 := (Set.Ioc_union_Ioi_eq_Ioi hX0_ge1).symm
  have hint_1 : IntegrableOn (fun t : ℝ => hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(z + 1)))
      (Set.Ioc 1 X0) := hint_full.mono_set (fun _ ht => ht.1)
  have hint_2 : IntegrableOn (fun t : ℝ => hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(z + 1)))
      (Set.Ioi X0) := hint_full.mono_set (fun _ ht => lt_of_le_of_lt hX0_ge1 ht)
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_1 hint_2]
  -- First piece: ∫_{Ioc 1 X0} ≤ exp(1/2) * 16 * C_ball * log (q + 2)
  have hX0_r : X0 ^ r ≤ Real.exp (1 / 2) := by
    rw [Real.rpow_def_of_pos hX0_pos]
    refine Real.exp_le_exp.mpr ?_
    dsimp only [X0, r]
    rw [Real.log_pow]
    have hlog_le : Real.log (q : ℝ) ≤ Real.log ((q : ℝ) + 2) :=
      Real.log_le_log hq0 (by linarith)
    have hpos_l : 0 < 32 * Real.log ((q : ℝ) + 2) := by positivity
    rw [mul_one_div, div_le_iff₀ hpos_l]
    norm_num; linarith
  have hpiece1 : ‖∫ t in Set.Ioc (1 : ℝ) X0, hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(z + 1))‖ ≤
      Real.exp (1 / 2) * 16 * C_ball * Real.log ((q : ℝ) + 2) := by
    have hdom1 : IntegrableOn (fun t : ℝ => (Real.exp (1 / 2) * C_ball) * t⁻¹) (Set.Ioc 1 X0) := by
      have hcont : ContinuousOn (fun t : ℝ => (Real.exp (1 / 2) * C_ball) * t⁻¹) (Set.Icc 1 X0) :=
        continuousOn_const.mul (continuousOn_inv₀.mono fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne')
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hle1 : ‖∫ t in Set.Ioc (1 : ℝ) X0, hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(z + 1))‖ ≤
        ∫ t in Set.Ioc (1 : ℝ) X0, (Real.exp (1 / 2) * C_ball) * t⁻¹ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.setIntegral_mono_on hint_1.norm hdom1 measurableSet_Ioc fun t ht => ?_
      have ht1 : (1 : ℝ) ≤ t := le_of_lt ht.1
      have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht.1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (-(z + 1)).re = -(z.re + 1) := by simp
      rw [hre]
      have hrem_eq : hecke_remainder q χ 0 0 0 t = hecke_ballSum q χ 0 0 0 t := by
        unfold hecke_remainder; rw [hecke_mainCoeff_eq_zero hne, zero_mul, sub_zero]
      rw [hrem_eq]
      have hS_le : ‖hecke_ballSum q χ 0 0 0 t‖ ≤ C_ball * t := by
        calc ‖∑ x ∈ cPrimaryBall ⌊t⌋₊, hecke_grossen q χ 0 0 0 x‖
            ≤ ∑ x ∈ cPrimaryBall ⌊t⌋₊, ‖hecke_grossen q χ 0 0 0 x‖ := norm_sum_le _ _
          _ ≤ ∑ _x ∈ cPrimaryBall ⌊t⌋₊, (1 : ℝ) :=
              Finset.sum_le_sum fun x _ => hecke_grossen_norm_le_one q χ 0 0 0 x
          _ = ((cPrimaryBall ⌊t⌋₊).card : ℝ) := by simp
          _ ≤ C_ball * (⌊t⌋₊ : ℝ) := hball ⌊t⌋₊
          _ ≤ C_ball * t := mul_le_mul_of_nonneg_left (Nat.floor_le ht0.le) hC_ball.le
      have hpow_le : t ^ (-(z.re + 1)) ≤ Real.exp (1 / 2) * t ^ (-2 : ℝ) := by
        have h1 : t ^ (-(z.re + 1)) ≤ t ^ (r + (-2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
        rw [Real.rpow_add ht0] at h1
        have htr : t ^ r ≤ X0 ^ r := Real.rpow_le_rpow ht0.le ht.2 hr_pos.le
        exact h1.trans (mul_le_mul_of_nonneg_right (htr.trans hX0_r) (Real.rpow_nonneg ht0.le _))
      have ht2 : t * t ^ (-2 : ℝ) = t⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
        field_simp [ht0.ne']
      calc ‖hecke_ballSum q χ 0 0 0 t‖ * t ^ (-(z.re + 1))
          ≤ (C_ball * t) * (Real.exp (1 / 2) * t ^ (-2 : ℝ)) :=
            mul_le_mul hS_le hpow_le (Real.rpow_nonneg ht0.le _) (by positivity)
        _ = (Real.exp (1 / 2) * C_ball) * (t * t ^ (-2 : ℝ)) := by ring
        _ = (Real.exp (1 / 2) * C_ball) * t⁻¹ := by rw [ht2]
    refine hle1.trans ?_
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hX0_ge1,
      integral_inv_of_pos zero_lt_one hX0_pos, div_one]
    dsimp only [X0]; rw [Real.log_pow]
    have hlog_le : Real.log (q : ℝ) ≤ Real.log ((q : ℝ) + 2) := Real.log_le_log hq0 (by linarith)
    have : 0 ≤ Real.exp (1 / 2) * 16 * C_ball := by positivity
    nlinarith
  -- Second piece: ∫_{Ioi X0} ≤ 6 * hecke_Csum
  have hpiece2 : ‖∫ t in Set.Ioi X0, hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(z + 1))‖ ≤
      6 * hecke_Csum := by
    have h1_int : IntegrableOn (fun t : ℝ => t ^ (-(39 / 32 : ℝ))) (Set.Ioi X0) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hX0_pos
    have h2_int : IntegrableOn (fun t : ℝ => t ^ (-(63 / 32 : ℝ))) (Set.Ioi X0) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hX0_pos
    have hdom2 : IntegrableOn (fun t : ℝ =>
        hecke_Csum * ((q : ℝ) * t ^ (-(39 / 32 : ℝ)) + (q : ℝ) ^ 4 * t ^ (-(63 / 32 : ℝ)))) (Set.Ioi X0) :=
      ((h1_int.const_mul (q : ℝ)).add (h2_int.const_mul ((q : ℝ) ^ 4))).const_mul hecke_Csum
    have hle2 : ‖∫ t in Set.Ioi X0, hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(z + 1))‖ ≤
        ∫ t in Set.Ioi X0,
          hecke_Csum * ((q : ℝ) * t ^ (-(39 / 32 : ℝ)) + (q : ℝ) ^ 4 * t ^ (-(63 / 32 : ℝ))) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.setIntegral_mono_on hint_2.norm hdom2 measurableSet_Ioi fun t ht => ?_
      have ht1 : (1 : ℝ) ≤ t := le_trans hX0_ge1 (le_of_lt ht)
      have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (-(z + 1)).re = -(z.re + 1) := by simp
      rw [hre]
      have hrem := hecke_ballSum_approx_spec q χ 0 0 0 ht1
      simp only [Int.cast_zero, abs_zero, add_zero, mul_one] at hrem
      have hrp : t ^ (-(z.re + 1)) ≤ t ^ (-(63 / 32 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      have hp : t ^ (3 / 4 : ℝ) * t ^ (-(63 / 32 : ℝ)) = t ^ (-(39 / 32 : ℝ)) := by
        rw [← Real.rpow_add ht0]; congr 1; norm_num
      calc ‖hecke_remainder q χ 0 0 0 t‖ * t ^ (-(z.re + 1))
          ≤ hecke_Csum * ((q : ℝ) * t ^ (3 / 4 : ℝ) + (q : ℝ) ^ 4) * t ^ (-(63 / 32 : ℝ)) :=
            mul_le_mul hrem hrp (Real.rpow_nonneg ht0.le _) (by positivity)
        _ = hecke_Csum * ((q : ℝ) * (t ^ (3 / 4 : ℝ) * t ^ (-(63 / 32 : ℝ))) +
              (q : ℝ) ^ 4 * t ^ (-(63 / 32 : ℝ))) := by ring
        _ = _ := by rw [hp]
    refine hle2.trans ?_
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add (h1_int.const_mul (q : ℝ)) (h2_int.const_mul ((q : ℝ) ^ 4)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : -(39 / 32 : ℝ) < -1) hX0_pos,
      integral_Ioi_rpow_of_lt (by norm_num : -(63 / 32 : ℝ) < -1) hX0_pos]
    have hX1 : X0 ^ (-(39 / 32 : ℝ) + 1) = (q : ℝ) ^ (-(7 / 2 : ℝ)) := by
      dsimp only [X0]
      rw [← Real.rpow_natCast (q : ℝ) 16, ← Real.rpow_mul hq0.le]
      congr 1; norm_num
    have hX2 : X0 ^ (-(63 / 32 : ℝ) + 1) = (q : ℝ) ^ (-(31 / 2 : ℝ)) := by
      dsimp only [X0]
      rw [← Real.rpow_natCast (q : ℝ) 16, ← Real.rpow_mul hq0.le]
      congr 1; norm_num
    rw [hX1, hX2]
    have hterm1 : (q : ℝ) * (-(q : ℝ) ^ (-(7 / 2 : ℝ)) / (-(39 / 32 : ℝ) + 1)) ≤ 32 / 7 := by
      have hqpow : (q : ℝ) * (q : ℝ) ^ (-(7 / 2 : ℝ)) = (q : ℝ) ^ (-(5 / 2 : ℝ)) := by
        calc (q : ℝ) * (q : ℝ) ^ (-(7 / 2 : ℝ))
            = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-(7 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = (q : ℝ) ^ ((1 : ℝ) + -(7 / 2 : ℝ)) := (Real.rpow_add hq0 _ _).symm
          _ = (q : ℝ) ^ (-(5 / 2 : ℝ)) := by norm_num
      have h1 : (q : ℝ) * (-(q : ℝ) ^ (-(7 / 2 : ℝ)) / (-(39 / 32 : ℝ) + 1)) =
          (32 / 7 : ℝ) * (q : ℝ) ^ (-(5 / 2 : ℝ)) := by
        calc (q : ℝ) * (-(q : ℝ) ^ (-(7 / 2 : ℝ)) / (-(39 / 32 : ℝ) + 1))
            = (32 / 7 : ℝ) * ((q : ℝ) * (q : ℝ) ^ (-(7 / 2 : ℝ))) := by ring
          _ = _ := by rw [hqpow]
      rw [h1]
      have hle : (q : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : -(5 / 2 : ℝ) ≤ 0)
      linarith
    have hterm2 : (q : ℝ) ^ 4 * (-(q : ℝ) ^ (-(31 / 2 : ℝ)) / (-(63 / 32 : ℝ) + 1)) ≤ 32 / 31 := by
      have hqpow : (q : ℝ) ^ 4 * (q : ℝ) ^ (-(31 / 2 : ℝ)) = (q : ℝ) ^ (-(23 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (q : ℝ) 4, ← Real.rpow_add hq0]; congr 1; norm_num
      have h2 : (q : ℝ) ^ 4 * (-(q : ℝ) ^ (-(31 / 2 : ℝ)) / (-(63 / 32 : ℝ) + 1)) =
          (32 / 31 : ℝ) * (q : ℝ) ^ (-(23 / 2 : ℝ)) := by
        calc (q : ℝ) ^ 4 * (-(q : ℝ) ^ (-(31 / 2 : ℝ)) / (-(63 / 32 : ℝ) + 1))
            = (32 / 31 : ℝ) * ((q : ℝ) ^ 4 * (q : ℝ) ^ (-(31 / 2 : ℝ))) := by ring
          _ = _ := by rw [hqpow]
      rw [h2]
      have hle : (q : ℝ) ^ (-(23 / 2 : ℝ)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : -(23 / 2 : ℝ) ≤ 0)
      linarith
    calc hecke_Csum * ((q : ℝ) * (-(q : ℝ) ^ (-(7 / 2 : ℝ)) / (-(39 / 32 : ℝ) + 1)) +
            (q : ℝ) ^ 4 * (-(q : ℝ) ^ (-(31 / 2 : ℝ)) / (-(63 / 32 : ℝ) + 1)))
        ≤ hecke_Csum * (32 / 7 + 32 / 31) := mul_le_mul_of_nonneg_left (by linarith) hCs.le
      _ ≤ 6 * hecke_Csum := by linarith
  have hsum_le : ‖(∫ t in Set.Ioc (1 : ℝ) X0, hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(z + 1))) +
        ∫ t in Set.Ioi X0, hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(z + 1))‖ ≤
      (Real.exp (1 / 2) * 16 * C_ball + 6 * hecke_Csum) * Real.log ((q : ℝ) + 2) := by
    calc ‖(∫ t in Set.Ioc (1 : ℝ) X0, hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(z + 1))) +
            ∫ t in Set.Ioi X0, hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(z + 1))‖
        ≤ ‖∫ t in Set.Ioc (1 : ℝ) X0, hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(z + 1))‖ +
            ‖∫ t in Set.Ioi X0, hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(z + 1))‖ := norm_add_le _ _
      _ ≤ Real.exp (1 / 2) * 16 * C_ball * Real.log ((q : ℝ) + 2) + 6 * hecke_Csum := by linarith
      _ ≤ (Real.exp (1 / 2) * 16 * C_ball + 6 * hecke_Csum) * Real.log ((q : ℝ) + 2) := by
          nlinarith [hlog3, hCs]
  calc ‖z‖ * ‖(∫ t in Set.Ioc (1 : ℝ) X0, hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(z + 1))) +
          ∫ t in Set.Ioi X0, hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(z + 1))‖
      ≤ 2 * ((Real.exp (1 / 2) * 16 * C_ball + 6 * hecke_Csum) * Real.log ((q : ℝ) + 2)) :=
        mul_le_mul hz_norm hsum_le (norm_nonneg _) (by norm_num)
    _ = C_bl * Real.log ((q : ℝ) + 2) := by dsimp [C_bl]; ring

end Cyc5Mitsui
