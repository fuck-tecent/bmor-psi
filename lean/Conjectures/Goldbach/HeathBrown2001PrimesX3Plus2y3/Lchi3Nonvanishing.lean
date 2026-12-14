import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.Lchi3ComplexAnalytic
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.EulerProductLchi3

/-!
# Non-Vanishing of L(1 + i*t, chi_3) on the Line Re(s) = 1

Proves Lchi3Complex (1 + t * I) != 0 for every real t using the classical
3-4-1 trigonometric inequality applied to the Dedekind-type product
F(s) = Z6Complex(s) * Lchi3Complex(s)^2:

1. One-prime 3-4-1 inequality: for 0 <= r < 1 and theta : R,
     (1 - r)^3 * ‖1 - r * exp(-i*theta)‖^4 * ‖1 - r * exp(-2*i*theta)‖ <= 1,
   derived directly from Mathlib Complex.hasSum_taylorSeries_neg_log.
2. Complex Z6Complex(s) = sum_{n >= 1} bNat(n) / n^s for Re(s) > 1, and its
   exact Dirichlet factorization
     Z6Complex(s) = (1 - 2^(-s)) * (1 - 3^(-s)) * riemannZeta(s) * LchiMinus3(s),
   yielding local boundedness of Z6Complex(sigma + i*t) on sigma in (1, 2] for t != 0
   and O((sigma - 1)^(-1)) on the real axis.
3. Complex Euler product sifting for Z6Complex and Lchi3Complex on Re(s) > 1,
   establishing 1 <= ‖F(sigma)‖^3 * ‖F(sigma + i*t)‖^4 * ‖F(sigma + 2*i*t)‖.
4. Main non-vanishing theorem: Lchi3Complex (1 + t * I) != 0 for all t : R.
-/

namespace HeathBrown2001

open Filter Topology Finset

/-! ### 1. One-Prime 3-4-1 Inequality -/

/-- For ‖z‖ < 1, the real part of -log(1 - z) is -log ‖1 - z‖, which equals
    sum_{n >= 0} Re(z^n / n). -/
lemma hasSum_re_div_nat_neg_log_norm {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (z ^ n / (n : ℂ)).re) (-Real.log ‖(1 : ℂ) - z‖) := by
  have h1 := Complex.hasSum_taylorSeries_neg_log hz
  have hre : HasSum (fun n : ℕ => (z ^ n / (n : ℂ)).re) (-Complex.log (1 - z)).re :=
    Complex.reCLM.hasSum h1
  have hlog : (-Complex.log (1 - z)).re = -Real.log ‖(1 : ℂ) - z‖ := by
    simp [Complex.log_re]
  rwa [hlog] at hre

/-- Elementary 3-4-1 trigonometric non-negativity: 3 + 4 cos(u) + cos(2u) >= 0. -/
lemma three_four_one_cos_nonneg (u : ℝ) :
    0 ≤ 3 + 4 * Real.cos u + Real.cos (2 * u) := by
  rw [Real.cos_two_mul]
  nlinarith [sq_nonneg (Real.cos u + 1)]

/-- One-prime 3-4-1 inequality in multiplicative form:
    for 0 <= r < 1 and theta : R,
      (1 - r)^3 * ‖1 - r * exp(-i*theta)‖^4 * ‖1 - r * exp(-2*i*theta)‖ <= 1. -/
theorem three_four_one_one_sub_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (1 - r) ^ 3 * ‖(1 : ℂ) - (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)‖ ^ 4 *
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (-(2 * (θ : ℂ)) * Complex.I)‖ ≤ 1 := by
  set z₀ : ℂ := (r : ℂ)
  set z₁ : ℂ := (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)
  set z₂ : ℂ := (r : ℂ) * Complex.exp (-(2 * (θ : ℂ)) * Complex.I)
  have hz₀ : ‖z₀‖ < 1 := by
    simpa [z₀, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have hz₁ : ‖z₁‖ < 1 := by
    have hexp : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
      have hcast : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hcast, Complex.norm_exp_ofReal_mul_I]
    rw [show ‖z₁‖ = ‖(r : ℂ)‖ * ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ from norm_mul _ _,
      hexp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have hz₂ : ‖z₂‖ < 1 := by
    have hexp : ‖Complex.exp (-(2 * (θ : ℂ)) * Complex.I)‖ = 1 := by
      have hcast : -(2 * (θ : ℂ)) * Complex.I = ((-(2 * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hcast, Complex.norm_exp_ofReal_mul_I]
    rw [show ‖z₂‖ = ‖(r : ℂ)‖ * ‖Complex.exp (-(2 * (θ : ℂ)) * Complex.I)‖ from norm_mul _ _,
      hexp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have hs₀ := (hasSum_re_div_nat_neg_log_norm hz₀).mul_left (3 : ℝ)
  have hs₁ := (hasSum_re_div_nat_neg_log_norm hz₁).mul_left (4 : ℝ)
  have hs₂ := hasSum_re_div_nat_neg_log_norm hz₂
  have hs : HasSum
      (fun n : ℕ => 3 * (z₀ ^ n / (n : ℂ)).re + 4 * (z₁ ^ n / (n : ℂ)).re + (z₂ ^ n / (n : ℂ)).re)
      (3 * (-Real.log ‖(1 : ℂ) - z₀‖) + 4 * (-Real.log ‖(1 : ℂ) - z₁‖) +
        (-Real.log ‖(1 : ℂ) - z₂‖)) :=
    (hs₀.add hs₁).add hs₂
  have hterm_nn : ∀ n : ℕ,
      0 ≤ 3 * (z₀ ^ n / (n : ℂ)).re + 4 * (z₁ ^ n / (n : ℂ)).re + (z₂ ^ n / (n : ℂ)).re := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
      set k : ℕ := m + 1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have h0 : (z₀ ^ k / (k : ℂ)).re = r ^ k / (k : ℝ) := by
        have hcast : z₀ ^ k / (k : ℂ) = ((r ^ k / (k : ℝ) : ℝ) : ℂ) := by
          dsimp [z₀]; push_cast; rfl
        rw [hcast, Complex.ofReal_re]
      have h1 : (z₁ ^ k / (k : ℂ)).re = r ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ) := by
        have hpow : z₁ ^ k = ((r ^ k : ℝ) : ℂ) * Complex.exp ((-(k * θ : ℝ) : ℂ) * Complex.I) := by
          dsimp [z₁]
          rw [mul_pow, ← Complex.exp_nat_mul]
          congr 1
          · push_cast; rfl
          · congr 1; push_cast; ring
        have hdiv : z₁ ^ k / (k : ℂ) =
            ((r ^ k / (k : ℝ) : ℝ) : ℂ) * Complex.exp ((-(k * θ : ℝ) : ℂ) * Complex.I) := by
          rw [hpow, div_eq_mul_inv, mul_comm _ ((k : ℂ)⁻¹), ← mul_assoc]
          congr 1
          push_cast
          ring
        rw [hdiv, Complex.re_ofReal_mul, ← Complex.ofReal_neg,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      have h2 : (z₂ ^ k / (k : ℂ)).re = r ^ k / (k : ℝ) * Real.cos (2 * ((k : ℝ) * θ)) := by
        have hpow : z₂ ^ k =
            ((r ^ k : ℝ) : ℂ) * Complex.exp ((-(2 * (k * θ) : ℝ) : ℂ) * Complex.I) := by
          dsimp [z₂]
          rw [mul_pow, ← Complex.exp_nat_mul]
          congr 1
          · push_cast; rfl
          · congr 1; push_cast; ring
        have hdiv : z₂ ^ k / (k : ℂ) =
            ((r ^ k / (k : ℝ) : ℝ) : ℂ) * Complex.exp ((-(2 * (k * θ) : ℝ) : ℂ) * Complex.I) := by
          rw [hpow, div_eq_mul_inv, mul_comm _ ((k : ℂ)⁻¹), ← mul_assoc]
          congr 1
          push_cast
          ring
        rw [hdiv, Complex.re_ofReal_mul, ← Complex.ofReal_neg,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      rw [h0, h1, h2]
      have hfac : 3 * (r ^ k / (k : ℝ)) + 4 * (r ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ)) +
          r ^ k / (k : ℝ) * Real.cos (2 * ((k : ℝ) * θ)) =
          (r ^ k / (k : ℝ)) * (3 + 4 * Real.cos ((k : ℝ) * θ) + Real.cos (2 * ((k : ℝ) * θ))) := by
        ring
      rw [hfac]
      exact mul_nonneg (by positivity) (three_four_one_cos_nonneg _)
  have hsum_nn : 0 ≤ 3 * (-Real.log ‖(1 : ℂ) - z₀‖) + 4 * (-Real.log ‖(1 : ℂ) - z₁‖) +
      (-Real.log ‖(1 : ℂ) - z₂‖) := by
    rw [← hs.tsum_eq]
    exact tsum_nonneg hterm_nn
  have h0_pos : 0 < 1 - r := by linarith
  have h0_norm : ‖(1 : ℂ) - z₀‖ = 1 - r := by
    have hcast : (1 : ℂ) - z₀ = ((1 - r : ℝ) : ℂ) := by dsimp [z₀]; push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0_pos]
  have h1_pos : 0 < ‖(1 : ℂ) - z₁‖ := by
    have hne : (1 : ℂ) - z₁ ≠ 0 := by
      intro h
      have heq : z₁ = 1 := sub_eq_zero.mp h |>.symm
      rw [heq, norm_one] at hz₁
      linarith
    exact norm_pos_iff.mpr hne
  have h2_pos : 0 < ‖(1 : ℂ) - z₂‖ := by
    have hne : (1 : ℂ) - z₂ ≠ 0 := by
      intro h
      have heq : z₂ = 1 := sub_eq_zero.mp h |>.symm
      rw [heq, norm_one] at hz₂
      linarith
    exact norm_pos_iff.mpr hne
  rw [h0_norm] at hsum_nn
  have hlog_le : Real.log ((1 - r) ^ 3 * ‖(1 : ℂ) - z₁‖ ^ 4 * ‖(1 : ℂ) - z₂‖) ≤ 0 := by
    rw [Real.log_mul (by positivity) h2_pos.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (by positivity), Real.exp_zero] at hexp
  exact hexp

/-- Prime-power specialization of the 3-4-1 inequality:
    for prime p, f >= 1, g : N, sigma > 1, and t : R,
      ‖(1 - p^(-f * sigma))^g‖^3 * ‖(1 - p^(-f * (sigma + i*t)))^g‖^4 *
        ‖(1 - p^(-f * (sigma + 2*i*t)))^g‖ <= 1. -/
lemma three_four_one_prime_factor_le {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (g : ℕ)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖((1 : ℂ) - (p : ℂ) ^ (-((f : ℂ) * (σ : ℂ)))) ^ g‖ ^ 3 *
      ‖((1 : ℂ) - (p : ℂ) ^ (-((f : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)))) ^ g‖ ^ 4 *
      ‖((1 : ℂ) - (p : ℂ) ^ (-((f : ℂ) * ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)))) ^ g‖ ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  set r : ℝ := (p : ℝ) ^ (-((f : ℝ) * σ))
  set θ : ℝ := (f : ℝ) * t * Real.log (p : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have hneg : -((f : ℝ) * σ) < 0 := by
      have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (show 0 < f by omega)
      nlinarith
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 hneg
  have hbase := three_four_one_one_sub_le hr0 hr1 θ
  have hpC : (p : ℂ) = ((p : ℝ) : ℂ) := by simp
  have hp0 : (p : ℂ) ^ (-((f : ℂ) * (σ : ℂ))) = (r : ℂ) := by
    have hcast : -((f : ℂ) * (σ : ℂ)) = ((-((f : ℝ) * σ) : ℝ) : ℂ) := by push_cast; ring
    rw [hpC, hcast, ← Complex.ofReal_cpow hp_pos.le]
  have hp1 : (p : ℂ) ^ (-((f : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) =
      (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
    have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [Complex.cpow_def_of_ne_zero hpne]
    have hlogp : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) := by
      rw [hpC, Complex.ofReal_log hp_pos.le]
    rw [hlogp]
    have hr_exp : (r : ℂ) = Complex.exp (((-((f : ℝ) * σ) * Real.log (p : ℝ) : ℝ) : ℂ)) := by
      dsimp [r]
      rw [Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [hr_exp, ← Complex.exp_add]
    congr 1
    dsimp [θ]
    push_cast
    ring
  have hp2 : (p : ℂ) ^ (-((f : ℂ) * ((σ : ℂ) + 2 * (t : ℂ) * Complex.I))) =
      (r : ℂ) * Complex.exp (-(2 * (θ : ℂ)) * Complex.I) := by
    have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [Complex.cpow_def_of_ne_zero hpne]
    have hlogp : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) := by
      rw [hpC, Complex.ofReal_log hp_pos.le]
    rw [hlogp]
    have hr_exp : (r : ℂ) = Complex.exp (((-((f : ℝ) * σ) * Real.log (p : ℝ) : ℝ) : ℂ)) := by
      dsimp [r]
      rw [Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [hr_exp, ← Complex.exp_add]
    congr 1
    dsimp [θ]
    push_cast
    ring
  rw [Complex.norm_pow, Complex.norm_pow, Complex.norm_pow, hp0, hp1, hp2]
  have h0_norm : ‖(1 : ℂ) - (r : ℂ)‖ = 1 - r := by
    have hcast : (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [h0_norm]
  have hrew : ((1 - r) ^ g) ^ 3 * (‖(1 : ℂ) - (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)‖ ^ g) ^ 4 *
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (-(2 * (θ : ℂ)) * Complex.I)‖ ^ g =
      ((1 - r) ^ 3 * ‖(1 : ℂ) - (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)‖ ^ 4 *
        ‖(1 : ℂ) - (r : ℂ) * Complex.exp (-(2 * (θ : ℂ)) * Complex.I)‖) ^ g := by
    rw [← pow_mul, ← pow_mul, mul_comm g 3, mul_comm g 4, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  rw [hrew]
  exact pow_le_one₀ (by positivity) hbase

/-! ### 2. Complex Z6Complex and Factorization Z6 = (1 - 2^(-s))(1 - 3^(-s)) * zeta * L(chi_{-3}) -/

/-- Quadratic character mod 6: chiMinus3(n) = 1 if n = 1 mod 6, -1 if n = 5 mod 6, else 0. -/
def chiMinus3 (n : ℕ) : ℝ :=
  if n % 6 = 1 then 1 else if n % 6 = 5 then -1 else 0

lemma chiMinus3_zero : chiMinus3 0 = 0 := by unfold chiMinus3; simp
lemma chiMinus3_one : chiMinus3 1 = 1 := by unfold chiMinus3; simp

lemma chiMinus3_mul (m n : ℕ) : chiMinus3 (m * n) = chiMinus3 m * chiMinus3 n := by
  unfold chiMinus3
  have hm : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  have hn : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  have hmod : (m * n) % 6 = ((m % 6) * (n % 6)) % 6 := Nat.mul_mod m n 6
  rw [hmod]
  rcases hm with hm | hm | hm | hm | hm | hm <;>
    rcases hn with hn | hn | hn | hn | hn | hn <;>
    simp [hm, hn]

/-- Indicator of numbers coprime to 6. -/
def coprimeSixInd (n : ℕ) : ℝ :=
  if n % 2 = 0 ∨ n % 3 = 0 then 0 else 1

lemma coprimeSixInd_zero : coprimeSixInd 0 = 0 := by unfold coprimeSixInd; simp
lemma coprimeSixInd_one : coprimeSixInd 1 = 1 := by unfold coprimeSixInd; simp

lemma coprimeSixInd_mul (m n : ℕ) : coprimeSixInd (m * n) = coprimeSixInd m * coprimeSixInd n := by
  unfold coprimeSixInd
  have h2 : (m * n) % 2 = 0 ↔ m % 2 = 0 ∨ n % 2 = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
    exact Nat.Prime.dvd_mul Nat.prime_two
  have h3 : (m * n) % 3 = 0 ↔ m % 3 = 0 ∨ n % 3 = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
    exact Nat.Prime.dvd_mul Nat.prime_three
  by_cases hm2 : m % 2 = 0 <;> by_cases hm3 : m % 3 = 0 <;>
    by_cases hn2 : n % 2 = 0 <;> by_cases hn3 : n % 3 = 0 <;>
    simp [h2, h3, hm2, hm3, hn2, hn3]

/-- Exact Dirichlet convolution identity: (bNat n : R) = (coprimeSixInd * chiMinus3)(n) for all n. -/
theorem bNat_eq_dirConv_coprimeSixInd_chiMinus3 (n : ℕ) :
    (bNat n : ℝ) = dirConv coprimeSixInd chiMinus3 n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [bNat_zero, dirConv]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [bNat_one, dirConv_one, coprimeSixInd_one, chiMinus3_one]
    have hge2 : 2 ≤ n := by omega
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    set k := n.factorization p
    have hk_pos : 1 ≤ k := by
      have hdvd : p ∣ n := Nat.minFac_dvd n
      have hne0 : n.factorization p ≠ 0 := by
        intro h0
        have := (Nat.Prime.dvd_iff_one_le_factorization hp hn0).mp hdvd
        omega
      omega
    set m := n / p ^ k
    have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    have hn_eq : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
    have hcop : Nat.Coprime (p ^ k) m := by
      refine Nat.Coprime.pow_left k ?_
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hdvd
      have hdvd2 : p ^ (k + 1) ∣ n := by
        rw [hn_eq, pow_succ]
        exact mul_dvd_mul_left (p ^ k) hdvd
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp hn0).mp hdvd2
      omega
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · rw [hm0, mul_zero] at hn_eq; exact absurd hn_eq hn0
      · exact hmpos
    have hpk_eq : (bNat (p ^ k) : ℝ) = dirConv coprimeSixInd chiMinus3 (p ^ k) := by
      rw [dirConv_prime_pow _ _ hp k]
      by_cases hp2 : p = 2
      · rw [hp2]
        have hev : (2 ^ k) % 2 = 0 := by
          rw [← Nat.dvd_iff_mod_eq_zero]
          exact dvd_pow_self 2 (by omega)
        rw [bNat_of_even hev, Nat.cast_zero]
        symm
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hj0 : j = 0
        · subst hj0
          have h2k : (2 ^ k) % 6 ≠ 1 ∧ (2 ^ k) % 6 ≠ 5 := by
            have h2dvd : (2 ^ k) % 2 = 0 := hev
            omega
          simp [chiMinus3, h2k.1, h2k.2]
        · have h2j : (2 ^ j) % 2 = 0 := by
            rw [← Nat.dvd_iff_mod_eq_zero]
            exact dvd_pow_self 2 hj0
          simp [coprimeSixInd, h2j]
      · by_cases hp3 : p = 3
        · rw [hp3]
          rw [bNat_three_pow hk_pos, Nat.cast_zero]
          symm
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          by_cases hj0 : j = 0
          · subst hj0
            have h3k : (3 ^ k) % 3 = 0 := by
              rw [← Nat.dvd_iff_mod_eq_zero]
              exact dvd_pow_self 3 (by omega)
            have h6 : (3 ^ k) % 6 ≠ 1 ∧ (3 ^ k) % 6 ≠ 5 := by omega
            simp [chiMinus3, h6.1, h6.2]
          · have h3j : (3 ^ j) % 3 = 0 := by
              rw [← Nat.dvd_iff_mod_eq_zero]
              exact dvd_pow_self 3 hj0
            simp [coprimeSixInd, h3j]
        · have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
          have hp_mod3 : p % 3 = 1 ∨ p % 3 = 2 := by
            have hne0 : p % 3 ≠ 0 := by
              intro h0
              have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3dvd
              exact hp3 this.symm
            omega
          have hcop6_pow : ∀ j : ℕ, coprimeSixInd (p ^ j) = 1 := by
            intro j
            induction j with
            | zero => simp [coprimeSixInd_one]
            | succ j ihj =>
              rw [pow_succ, coprimeSixInd_mul, ihj, one_mul]
              unfold coprimeSixInd
              have : p % 2 ≠ 0 ∧ p % 3 ≠ 0 := by omega
              simp [this.1, this.2]
          rcases hp_mod3 with hmod1 | hmod2
          · have hp6 : p % 6 = 1 := by omega
            have hchi_pow : ∀ j : ℕ, chiMinus3 (p ^ j) = 1 := by
              intro j
              induction j with
              | zero => simp [chiMinus3_one]
              | succ j ihj =>
                rw [pow_succ, chiMinus3_mul, ihj, one_mul]
                unfold chiMinus3
                simp [hp6]
            have hb := (aReal_and_bNat_of_mod_three_eq_one hp hmod1).1 k
            rw [hb]
            simp only [hcop6_pow, hchi_pow, mul_one, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
          · have hp6 : p % 6 = 5 := by omega
            have hchi_pow : ∀ j : ℕ, chiMinus3 (p ^ j) = (-1 : ℝ) ^ j := by
              intro j
              induction j with
              | zero => simp [chiMinus3_one]
              | succ j ihj =>
                rw [pow_succ, chiMinus3_mul, ihj, pow_succ]
                unfold chiMinus3
                simp [hp6]
            have hsum_alt : ∀ r : ℕ, ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - j) =
                if r % 2 = 0 then 1 else 0 := by
              intro r
              induction r with
              | zero => simp
              | succ r ihr =>
                have hshift : ∑ j ∈ Finset.range (r + 2), (-1 : ℝ) ^ (r + 1 - j) =
                    (-1 : ℝ) ^ (r + 1) + ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - j) := by
                  rw [Finset.sum_range_succ']
                  simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
                  ring
                rw [hshift, ihr]
                rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
                · have h1 : (t + t) % 2 = 0 := by omega
                  have h2 : (t + t + 1) % 2 ≠ 0 := by omega
                  have hpow : (-1 : ℝ) ^ (t + t + 1) = -1 := by
                    rw [show t + t + 1 = 2 * t + 1 by omega, pow_add, pow_mul]
                    norm_num
                  simp [h1, h2, hpow]
                · have h1 : (2 * t + 1) % 2 ≠ 0 := by omega
                  have h2 : (2 * t + 1 + 1) % 2 = 0 := by omega
                  have hpow : (-1 : ℝ) ^ (2 * t + 1 + 1) = 1 := by
                    rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]
                    norm_num
                  simp [h2, hpow]
            simp only [hcop6_pow, hchi_pow, one_mul, hsum_alt]
            have hb := aReal_and_bNat_of_mod_three_eq_two hp hmod2 hp2 k
            by_cases hk_even : k % 2 = 0
            · rw [(hb.2 hk_even).2]; simp [hk_even]
            · have hk_odd : k % 2 = 1 := by omega
              rw [(hb.1 hk_odd).2]; simp [hk_even]
    by_cases hm1 : m = 1
    · have hn_pk : n = p ^ k := by rw [hn_eq, hm1, mul_one]
      rw [hn_pk]
      exact hpk_eq
    · have hm_lt : m < n := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith
      have hm_eq := ih m hm_lt (by omega)
      rw [hn_eq, bNat_mul_of_coprime hcop, Nat.cast_mul, hpk_eq, hm_eq]
      symm
      exact dirConv_mul_of_coprime
        (fun a b _ => coprimeSixInd_mul a b)
        (fun a b _ => chiMinus3_mul a b) hcop

/-- Complex Z6 Dirichlet series for Re(s) > 1. -/
noncomputable def Z6Complex (s : ℂ) : ℂ :=
  ∑' n : ℕ, (bNat (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s

/-- Complex L(s, chi_{-3}) via Abel summation, convergent for Re(s) > 0. -/
noncomputable def partialSumChiMinus3 (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, chiMinus3 n

lemma abs_partialSumChiMinus3_le_one (N : ℕ) : |partialSumChiMinus3 N| ≤ 1 := by
  have hmod6 : ∀ q r : ℕ, r < 6 →
      partialSumChiMinus3 (6 * q + r) =
        if r = 0 then 0 else if r < 5 then 1 else 0 := by
    intro q
    induction q with
    | zero =>
      intro r hr
      interval_cases r <;> unfold partialSumChiMinus3 chiMinus3 <;>
        norm_num [Finset.sum_Icc_succ_top]
    | succ q ih =>
      intro r hr
      have hstep : ∀ M : ℕ, partialSumChiMinus3 (M + 1) =
          partialSumChiMinus3 M + chiMinus3 (M + 1) := by
        intro M
        unfold partialSumChiMinus3
        have h : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [h, Finset.sum_insert (by simp)]
        ring
      have hblock : ∀ M : ℕ, M % 6 = 0 →
          partialSumChiMinus3 (M + 6) = partialSumChiMinus3 M := by
        intro M hM
        rw [show M + 6 = M + 5 + 1 by omega, hstep,
            show M + 5 = M + 4 + 1 by omega, hstep,
            show M + 4 = M + 3 + 1 by omega, hstep,
            show M + 3 = M + 2 + 1 by omega, hstep,
            show M + 2 = M + 1 + 1 by omega, hstep, hstep]
        have hc1 : chiMinus3 (M + 1) = 1 := by
          unfold chiMinus3; rw [ite_eq_left (by omega)]
        have hc2 : chiMinus3 (M + 2) = 0 := by
          unfold chiMinus3; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have hc3 : chiMinus3 (M + 3) = 0 := by
          unfold chiMinus3; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have hc4 : chiMinus3 (M + 4) = 0 := by
          unfold chiMinus3; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have hc5 : chiMinus3 (M + 5) = -1 := by
          unfold chiMinus3; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        have hc6 : chiMinus3 (M + 6) = 0 := by
          unfold chiMinus3; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [hc1, hc2, hc3, hc4, hc5, hc6]
        ring
      have h0 : partialSumChiMinus3 (6 * (q + 1)) = 0 := by
        rw [show 6 * (q + 1) = 6 * q + 6 by omega, hblock (6 * q) (by omega)]
        simpa using ih 0 (by omega)
      interval_cases r
      · simpa using h0
      · rw [hstep, h0]; unfold chiMinus3
        have : (6 * (q + 1) + 1) % 6 = 1 := by omega
        simp [this]
      · rw [show 6 * (q + 1) + 2 = (6 * (q + 1) + 1) + 1 by omega, hstep, hstep, h0]
        unfold chiMinus3
        have h1 : (6 * (q + 1) + 1) % 6 = 1 := by omega
        have h2 : (6 * (q + 1) + 2) % 6 = 2 := by omega
        simp [h1, h2]
      · rw [show 6 * (q + 1) + 3 = (6 * (q + 1) + 2) + 1 by omega, hstep,
            show 6 * (q + 1) + 2 = (6 * (q + 1) + 1) + 1 by omega, hstep, hstep, h0]
        unfold chiMinus3
        have h1 : (6 * (q + 1) + 1) % 6 = 1 := by omega
        have h2 : (6 * (q + 1) + 2) % 6 = 2 := by omega
        have h3 : (6 * (q + 1) + 3) % 6 = 3 := by omega
        simp [h1, h2, h3]
      · rw [show 6 * (q + 1) + 4 = (6 * (q + 1) + 3) + 1 by omega, hstep,
            show 6 * (q + 1) + 3 = (6 * (q + 1) + 2) + 1 by omega, hstep,
            show 6 * (q + 1) + 2 = (6 * (q + 1) + 1) + 1 by omega, hstep, hstep, h0]
        unfold chiMinus3
        have h1 : (6 * (q + 1) + 1) % 6 = 1 := by omega
        have h2 : (6 * (q + 1) + 2) % 6 = 2 := by omega
        have h3 : (6 * (q + 1) + 3) % 6 = 3 := by omega
        have h4 : (6 * (q + 1) + 4) % 6 = 4 := by omega
        simp [h1, h2, h3, h4]
      · rw [show 6 * (q + 1) + 5 = (6 * (q + 1) + 4) + 1 by omega, hstep,
            show 6 * (q + 1) + 4 = (6 * (q + 1) + 3) + 1 by omega, hstep,
            show 6 * (q + 1) + 3 = (6 * (q + 1) + 2) + 1 by omega, hstep,
            show 6 * (q + 1) + 2 = (6 * (q + 1) + 1) + 1 by omega, hstep, hstep, h0]
        unfold chiMinus3
        have h1 : (6 * (q + 1) + 1) % 6 = 1 := by omega
        have h2 : (6 * (q + 1) + 2) % 6 = 2 := by omega
        have h3 : (6 * (q + 1) + 3) % 6 = 3 := by omega
        have h4 : (6 * (q + 1) + 4) % 6 = 4 := by omega
        have h5 : (6 * (q + 1) + 5) % 6 = 5 := by omega
        simp [h1, h2, h3, h4, h5]
  have hdiv : N = 6 * (N / 6) + N % 6 := (Nat.div_add_mod N 6).symm
  rw [hdiv, hmod6 (N / 6) (N % 6) (Nat.mod_lt N (by omega))]
  split_ifs <;> norm_num

/-- Complex L(s, chi_{-3}) defined by Abel summation for Re(s) > 0. -/
noncomputable def LchiMinus3 (s : ℂ) : ℂ :=
  ∑' n : ℕ, (partialSumChiMinus3 (n + 1) : ℂ) *
    (((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s))

/-- Norm bound for LchiMinus3 on Re(s) >= 1: ‖LchiMinus3 s‖ <= (sum 1/(n+1)^2) * ‖s‖. -/
theorem norm_LchiMinus3_le {s : ℂ} (hs : 1 ≤ s.re) :
    ‖LchiMinus3 s‖ ≤ (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (2 : ℝ)) * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  have hsum_base : Summable (fun n : ℕ => ‖s‖ * (1 / ((n : ℝ) + 1) ^ (2 : ℝ))) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have h2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ)) :=
      (summable_nat_add_iff 1).mpr h1
    simpa [Nat.cast_add, Nat.cast_one] using h2.mul_left ‖s‖
  have hterm : ∀ n : ℕ,
      ‖(partialSumChiMinus3 (n + 1) : ℂ) * (((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s))‖ ≤
        ‖s‖ * (1 / ((n : ℝ) + 1) ^ (2 : ℝ)) := by
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_partialSumChiMinus3_le_one (n + 1)
    have h2 := norm_cpow_neg_sub_succ_le n hs0
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : ((n : ℝ) + 1) ^ (-(s.re + 1)) ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℝ) := by
      rw [one_div, ← Real.rpow_neg hpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
    calc |partialSumChiMinus3 (n + 1)| * ‖((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s)‖
        ≤ 1 * (‖s‖ * ((n : ℝ) + 1) ^ (-(s.re + 1))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      _ = ‖s‖ * ((n : ℝ) + 1) ^ (-(s.re + 1)) := one_mul _
      _ ≤ ‖s‖ * (1 / ((n : ℝ) + 1) ^ (2 : ℝ)) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
  have hsum : Summable (fun n : ℕ => (partialSumChiMinus3 (n + 1) : ℂ) *
      (((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s))) :=
    Summable.of_norm_bounded hsum_base hterm
  calc ‖LchiMinus3 s‖
      ≤ ∑' n : ℕ, ‖(partialSumChiMinus3 (n + 1) : ℂ) *
          (((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s))‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, ‖s‖ * (1 / ((n : ℝ) + 1) ^ (2 : ℝ)) :=
        Summable.tsum_le_tsum hterm hsum.norm hsum_base
    _ = ‖s‖ * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (2 : ℝ) := tsum_mul_left
    _ = (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (2 : ℝ)) * ‖s‖ := by ring

/-- Agreement of LchiMinus3 with its Dirichlet series for Re(s) > 1. -/
theorem LchiMinus3_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    LchiMinus3 s = ∑' n : ℕ, (chiMinus3 (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s := by
  have hdir_sum : Summable (fun n : ℕ => (chiMinus3 (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) :=
      Real.summable_one_div_nat_rpow.mpr hs
    have h2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s.re) := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
    refine Summable.of_norm_bounded h2 (fun n => ?_)
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, hcast,
      norm_ofReal_cpow_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have habs : |chiMinus3 (n + 1)| ≤ 1 := by
      unfold chiMinus3; split_ifs <;> norm_num
    exact div_le_div_of_nonneg_right habs (by positivity)
  have habel_sum : Summable (fun n : ℕ => (partialSumChiMinus3 (n + 1) : ℂ) *
      (((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s))) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have h2 : Summable (fun n : ℕ => ‖s‖ * (1 / ((n : ℝ) + 1) ^ (2 : ℝ))) := by
      simpa [Nat.cast_add, Nat.cast_one] using ((summable_nat_add_iff 1).mpr h1).mul_left ‖s‖
    refine Summable.of_norm_bounded h2 (fun n => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : ((n : ℝ) + 1) ^ (-(s.re + 1)) ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℝ) := by
      rw [one_div, ← Real.rpow_neg hpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
    calc |partialSumChiMinus3 (n + 1)| * ‖((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s)‖
        ≤ 1 * (‖s‖ * ((n : ℝ) + 1) ^ (-(s.re + 1))) :=
          mul_le_mul (abs_partialSumChiMinus3_le_one (n + 1))
            (norm_cpow_neg_sub_succ_le n (by linarith)) (norm_nonneg _) (by norm_num)
      _ = ‖s‖ * ((n : ℝ) + 1) ^ (-(s.re + 1)) := one_mul _
      _ ≤ ‖s‖ * (1 / ((n : ℝ) + 1) ^ (2 : ℝ)) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
  have hfin : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, (chiMinus3 (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s =
        (∑ n ∈ Finset.range M, (partialSumChiMinus3 (n + 1) : ℂ) *
          (((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s))) +
        (partialSumChiMinus3 M : ℂ) * ((M : ℂ) + 1) ^ (-s) := by
    intro M
    induction M with
    | zero => simp [partialSumChiMinus3]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hstep : (partialSumChiMinus3 (M + 1) : ℂ) =
          (partialSumChiMinus3 M : ℂ) + (chiMinus3 (M + 1) : ℂ) := by
        have h : partialSumChiMinus3 (M + 1) = partialSumChiMinus3 M + chiMinus3 (M + 1) := by
          unfold partialSumChiMinus3
          have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          ring
        exact_mod_cast h
      have hdiv : (chiMinus3 (M + 1) : ℂ) / ((M : ℂ) + 1) ^ s =
          (chiMinus3 (M + 1) : ℂ) * ((M : ℂ) + 1) ^ (-s) := by
        rw [div_eq_mul_inv, ← Complex.cpow_neg]
      have hcast2 : (((M + 1 : ℕ) : ℂ) + 1) = ((M : ℂ) + 2) := by push_cast; ring
      rw [hdiv, hcast2, hstep]
      ring
  have hrem : Tendsto (fun M : ℕ => (partialSumChiMinus3 M : ℂ) * ((M : ℂ) + 1) ^ (-s))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun M : ℕ => ((M : ℝ) + 1) ^ (-s.re)) atTop (nhds 0) := by
      have hpow : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have hadd : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
      exact hpow.comp hadd
    refine squeeze_zero (fun M => norm_nonneg _) (fun M => ?_) hupper
    have hcast : ((M : ℂ) + 1) = (((M : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcast,
      norm_ofReal_cpow_of_pos (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
    have hre : (-s).re = -s.re := by simp
    rw [hre]
    calc |partialSumChiMinus3 M| * ((M : ℝ) + 1) ^ (-s.re)
        ≤ 1 * ((M : ℝ) + 1) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (abs_partialSumChiMinus3_le_one M) (by positivity)
      _ = ((M : ℝ) + 1) ^ (-s.re) := one_mul _
  have h1 := hdir_sum.hasSum.tendsto_sum_nat
  have h2 := (habel_sum.hasSum.tendsto_sum_nat).add hrem
  rw [add_zero] at h2
  have h2' : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, (chiMinus3 (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s)
      atTop (nhds (LchiMinus3 s)) :=
    h2.congr (fun M => (hfin M).symm)
  exact (tendsto_nhds_unique h1 h2').symm

/-- Dirichlet series of coprimeSixInd equals (1 - 2^(-s)) * (1 - 3^(-s)) * riemannZeta s for Re(s) > 1. -/
theorem tsum_coprimeSixInd_eq {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, (coprimeSixInd (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s) =
      (1 - (2 : ℂ) ^ (-s)) * (1 - (3 : ℂ) ^ (-s)) * riemannZeta s := by
  have hz_sum : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ s) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) :=
      Real.summable_one_div_nat_rpow.mpr hs
    have h2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s.re) := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
    refine Summable.of_norm_bounded h2 (fun n => ?_)
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_div, norm_one, hcast, norm_ofReal_cpow_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  -- Inclusion-exclusion on multiples of 2, 3, and 6:
  -- coprimeSixInd n = 1 - 1_{2|n} - 1_{3|n} + 1_{6|n}
  have hterm : ∀ n : ℕ, (coprimeSixInd (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s =
      (1 : ℂ) / ((n : ℂ) + 1) ^ s -
      (if (n + 1) % 2 = 0 then (1 : ℂ) / ((n : ℂ) + 1) ^ s else 0) -
      (if (n + 1) % 3 = 0 then (1 : ℂ) / ((n : ℂ) + 1) ^ s else 0) +
      (if (n + 1) % 6 = 0 then (1 : ℂ) / ((n : ℂ) + 1) ^ s else 0) := by
    intro n
    unfold coprimeSixInd
    by_cases h2 : (n + 1) % 2 = 0 <;> by_cases h3 : (n + 1) % 3 = 0
    · have h6 : (n + 1) % 6 = 0 := by omega
      simp [h2, h3, h6]
    · have h6 : (n + 1) % 6 ≠ 0 := by omega
      simp [h2, h3, h6]
    · have h6 : (n + 1) % 6 ≠ 0 := by omega
      simp [h2, h3, h6]
    · have h6 : (n + 1) % 6 ≠ 0 := by omega
      simp [h2, h3, h6]
  have hsum_d : ∀ d : ℕ, 1 ≤ d →
      Summable (fun n : ℕ => if (n + 1) % d = 0 then (1 : ℂ) / ((n : ℂ) + 1) ^ s else 0) ∧
      (∑' n : ℕ, if (n + 1) % d = 0 then (1 : ℂ) / ((n : ℂ) + 1) ^ s else 0) =
        (d : ℂ) ^ (-s) * ∑' k : ℕ, (1 : ℂ) / ((k : ℂ) + 1) ^ s := by
    intro d hd
    have hsum : Summable (fun n : ℕ => if (n + 1) % d = 0 then (1 : ℂ) / ((n : ℂ) + 1) ^ s else 0) :=
      Summable.of_norm_bounded hz_sum.norm (fun n => by split_ifs <;> simp)
    refine ⟨hsum, ?_⟩
    -- Reindex via k -> d * (k + 1) - 1
    have hbij : (∑' n : ℕ, if (n + 1) % d = 0 then (1 : ℂ) / ((n : ℂ) + 1) ^ s else 0) =
        ∑' k : ℕ, (1 : ℂ) / (((d : ℂ) * ((k : ℂ) + 1)) ^ s) := by
      set g : ℕ → ℕ := fun k => d * (k + 1) - 1
      have hginj : Function.Injective g := by
        intro a b hab
        dsimp [g] at hab
        have ha : 1 ≤ d * (a + 1) := Nat.mul_pos (by omega) (Nat.succ_pos a)
        have hb : 1 ≤ d * (b + 1) := Nat.mul_pos (by omega) (Nat.succ_pos b)
        have h1 : d * (a + 1) = d * (b + 1) := by omega
        exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (by omega) h1)
      have hsupp : ∀ n : ℕ,
          (if (n + 1) % d = 0 then (1 : ℂ) / ((n : ℂ) + 1) ^ s else 0) ≠ 0 →
            n ∈ Set.range g := by
        intro n hn
        have hmod : (n + 1) % d = 0 := by
          by_contra h
          exact hn (by simp [h])
        have hdvd : d ∣ n + 1 := Nat.dvd_of_mod_eq_zero hmod
        obtain ⟨q, hq⟩ := hdvd
        have hqpos : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · simp at hq
          · exact hpos
        refine ⟨q - 1, ?_⟩
        dsimp [g]
        rw [Nat.sub_add_cancel hqpos, ← hq]
        omega
      rw [← hginj.tsum_eq (fun n hn => hsupp n hn)]
      refine tsum_congr (fun k => ?_)
      dsimp [g]
      have hpos : 1 ≤ d * (k + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k)
      have hadd : d * (k + 1) - 1 + 1 = d * (k + 1) := Nat.sub_add_cancel hpos
      have hmod : (d * (k + 1) - 1 + 1) % d = 0 := by rw [hadd]; exact Nat.mul_mod_right d (k + 1)
      rw [ite_eq_left hmod]
      have hcast : ((d * (k + 1) - 1 : ℕ) : ℂ) + 1 = (d : ℂ) * ((k : ℂ) + 1) := by
        have h1 : ((d * (k + 1) - 1 + 1 : ℕ) : ℂ) = ((d * (k + 1) : ℕ) : ℂ) := by rw [hadd]
        push_cast at h1 ⊢
        exact h1
      rw [hcast]
    rw [hbij, ← tsum_mul_left]
    refine tsum_congr (fun k => ?_)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmul : ((d : ℂ) * ((k : ℂ) + 1)) ^ s = (d : ℂ) ^ s * ((k : ℂ) + 1) ^ s := by
      have hc1 : (d : ℂ) = ((d : ℝ) : ℂ) := by simp
      have hc2 : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc1, hc2, Complex.mul_cpow_ofReal_nonneg hd_pos.le hk_pos.le]
    rw [hmul, Complex.cpow_neg]
    ring
  have ⟨hs2, heq2⟩ := hsum_d 2 (by norm_num)
  have ⟨hs3, heq3⟩ := hsum_d 3 (by norm_num)
  have ⟨hs6, heq6⟩ := hsum_d 6 (by norm_num)
  simp_rw [hterm]
  rw [Summable.tsum_add ((hz_sum.sub hs2).sub hs3) hs6,
      Summable.tsum_sub (hz_sum.sub hs2) hs3,
      Summable.tsum_sub hz_sum hs2,
      heq2, heq3, heq6, ← zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have h6pow : ((6 : ℕ) : ℂ) ^ (-s) = ((2 : ℕ) : ℂ) ^ (-s) * ((3 : ℕ) : ℂ) ^ (-s) := by
    have h6 : ((6 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) * ((3 : ℝ) : ℂ) := by norm_num
    rw [h6, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by norm_num)]
    norm_num
  rw [h6pow]
  norm_num
  ring

/-- Exact factorization Z6Complex s = (1 - 2^(-s)) * (1 - 3^(-s)) * riemannZeta s * LchiMinus3 s
    for Re(s) > 1. -/
theorem Z6Complex_eq_factorization {s : ℂ} (hs : 1 < s.re) :
    Z6Complex s = (1 - (2 : ℂ) ^ (-s)) * (1 - (3 : ℂ) ^ (-s)) * riemannZeta s * LchiMinus3 s := by
  rw [← tsum_coprimeSixInd_eq hs, LchiMinus3_eq_tsum hs]
  -- Absolute convergence of both factors
  have hf_sum : Summable (fun n : ℕ => (coprimeSixInd (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) :=
      Real.summable_one_div_nat_rpow.mpr hs
    have h2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s.re) := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
    refine Summable.of_norm_bounded h2 (fun n => ?_)
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, hcast,
      norm_ofReal_cpow_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have habs : |coprimeSixInd (n + 1)| ≤ 1 := by unfold coprimeSixInd; split_ifs <;> norm_num
    exact div_le_div_of_nonneg_right habs (by positivity)
  have hg_sum : Summable (fun n : ℕ => (chiMinus3 (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) :=
      Real.summable_one_div_nat_rpow.mpr hs
    have h2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s.re) := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
    refine Summable.of_norm_bounded h2 (fun n => ?_)
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, hcast,
      norm_ofReal_cpow_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have habs : |chiMinus3 (n + 1)| ≤ 1 := by unfold chiMinus3; split_ifs <;> norm_num
    exact div_le_div_of_nonneg_right habs (by positivity)
  -- Use Dirichlet product via tsum_mul_tsum_of_summable_norm and fiber grouping by (a+1)*(b+1)
  rw [tsum_mul_tsum_of_summable_norm hf_sum.norm hg_sum.norm]
  set F : ℕ × ℕ → ℂ := fun p =>
    ((coprimeSixInd (p.1 + 1) : ℂ) / ((p.1 : ℂ) + 1) ^ s) *
    ((chiMinus3 (p.2 + 1) : ℂ) / ((p.2 : ℂ) + 1) ^ s)
  have hF_sum : Summable F :=
    Summable.of_norm (by
      simpa [F, norm_mul] using hf_sum.norm.mul_of_nonneg hg_sum.norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  -- Group by product map pi(a, b) = (a + 1) * (b + 1) - 1
  set π : ℕ × ℕ → ℕ := fun p => (p.1 + 1) * (p.2 + 1) - 1
  change Z6Complex s = ∑' p : ℕ × ℕ, F p
  rw [← (hF_sum.hasSum.tsum_fiberwise π).tsum_eq]
  unfold Z6Complex
  refine tsum_congr (fun n => ?_)
  have hfib_eq : ∑' p : π ⁻¹' {n}, F p =
      ∑ d ∈ (n + 1).divisors,
        ((coprimeSixInd d : ℂ) * (chiMinus3 ((n + 1) / d) : ℂ)) / ((n : ℂ) + 1) ^ s := by
    have hfin_set : (π ⁻¹' {n}).Finite := by
      refine Set.Finite.subset (Set.Finite.prod (Set.finite_Iio (n + 1)) (Set.finite_Iio (n + 1))) ?_
      rintro ⟨a, b⟩ hab
      have heq : (a + 1) * (b + 1) = n + 1 := by
        have h1 : (a + 1) * (b + 1) - 1 = n := hab
        have hpos : 1 ≤ (a + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
        omega
      refine ⟨?_, ?_⟩
      · change a < n + 1; nlinarith
      · change b < n + 1; nlinarith
    classical
    rw [tsum_eq_sum (s := hfin_set.toFinset.subtype (fun p => p ∈ π ⁻¹' {n})) (by
      intro x hx
      exfalso
      exact hx (Finset.mem_subtype.mpr (hfin_set.mem_toFinset.mpr x.2)))]
    refine Finset.sum_bij (fun x _ => x.1.1 + 1) ?_ ?_ ?_ ?_
    · intro x _
      have heq : (x.1.1 + 1) * (x.1.2 + 1) = n + 1 := by
        have h1 : (x.1.1 + 1) * (x.1.2 + 1) - 1 = n := x.2
        have hpos : 1 ≤ (x.1.1 + 1) * (x.1.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega
      exact Nat.mem_divisors.mpr ⟨⟨x.1.2 + 1, heq.symm⟩, Nat.succ_ne_zero n⟩
    · intro x _ y _ hxy
      have hx : (x.1.1 + 1) * (x.1.2 + 1) = n + 1 := by
        have h1 : (x.1.1 + 1) * (x.1.2 + 1) - 1 = n := x.2
        have hpos : 1 ≤ (x.1.1 + 1) * (x.1.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega
      have hy : (y.1.1 + 1) * (y.1.2 + 1) = n + 1 := by
        have h1 : (y.1.1 + 1) * (y.1.2 + 1) - 1 = n := y.2
        have hpos : 1 ≤ (y.1.1 + 1) * (y.1.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega
      have h1 : x.1.1 = y.1.1 := by omega
      have h2 : x.1.2 = y.1.2 := by
        have hm : (x.1.1 + 1) * (x.1.2 + 1) = (x.1.1 + 1) * (y.1.2 + 1) := by rw [hx, ← hy, h1]
        have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) hm
        omega
      ext <;> assumption
    · intro d hd
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos n)
      have hq_pos : 1 ≤ (n + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) hd_pos
      have hmul : (d - 1 + 1) * ((n + 1) / d - 1 + 1) = n + 1 := by
        rw [Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hq_pos, Nat.mul_div_cancel' hdvd]
      have hmem : (d - 1, (n + 1) / d - 1) ∈ π ⁻¹' {n} := by
        change (d - 1 + 1) * ((n + 1) / d - 1 + 1) - 1 = n
        rw [hmul]; omega
      refine ⟨⟨(d - 1, (n + 1) / d - 1), hmem⟩,
        Finset.mem_subtype.mpr (hfin_set.mem_toFinset.mpr hmem), ?_⟩
      exact Nat.sub_add_cancel hd_pos
    · intro x _
      have heq : (x.1.1 + 1) * (x.1.2 + 1) = n + 1 := by
        have h1 : (x.1.1 + 1) * (x.1.2 + 1) - 1 = n := x.2
        have hpos : 1 ≤ (x.1.1 + 1) * (x.1.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega
      have hq : (n + 1) / (x.1.1 + 1) = x.1.2 + 1 := by
        rw [← heq, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
      rw [hq]
      dsimp [F]
      have hmul_pow : ((x.1.1 : ℂ) + 1) ^ s * ((x.1.2 : ℂ) + 1) ^ s = ((n : ℂ) + 1) ^ s := by
        have hc1 : ((x.1.1 : ℂ) + 1) = (((x.1.1 : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        have hc2 : ((x.1.2 : ℂ) + 1) = (((x.1.2 : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hc1, hc2, ← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
        congr 1
        have hcast : (((x.1.1 + 1) * (x.1.2 + 1) : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by rw [heq]
        push_cast at hcast ⊢
        exact hcast
      rw [div_mul_div_comm, hmul_pow]
  rw [hfib_eq, ← Finset.sum_div]
  congr 1
  have hb := bNat_eq_dirConv_coprimeSixInd_chiMinus3 (n + 1)
  unfold dirConv at hb
  have hbC : (bNat (n + 1) : ℂ) =
      ((∑ d ∈ (n + 1).divisors, coprimeSixInd d * chiMinus3 ((n + 1) / d) : ℝ) : ℂ) := by
    exact_mod_cast hb
  rw [hbC, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun d _ => by push_cast; rfl)

/-- For t != 0, Z6Complex (sigma + i*t) is uniformly bounded for sigma in (1, 2]. -/
theorem exists_bound_Z6Complex_vertical {t : ℝ} (ht : t ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      ‖Z6Complex ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B := by
  -- riemannZeta is continuous on the compact segment [1, 2] -> sigma + i*t since 1 + i*t != 1
  have hcont_zeta : ContinuousOn (fun σ : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))
      (Set.Icc 1 2) := by
    intro σ hσ
    have hne1 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      exact ht him
    have hd : DifferentiableAt ℂ riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) :=
      differentiableAt_riemannZeta hne1
    have hmap : Continuous (fun u : ℝ => (u : ℂ) + (t : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.add continuous_const
    exact (ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ => (u : ℂ) + (t : ℂ) * Complex.I)
      hd.continuousAt hmap.continuousAt).continuousWithinAt
  have hbdd : BddAbove ((fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖) '' Set.Icc 1 2) :=
    (isCompact_Icc.image_of_continuousOn hcont_zeta.norm).bddAbove
  obtain ⟨Mζ, hMζ⟩ := hbdd
  set C_L : ℝ := (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (2 : ℝ)) * (2 + |t|)
  refine ⟨4 * max Mζ 0 * max C_L 0, by positivity, fun σ hσ1 hσ2 => ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = σ := by dsimp [s]; simp
  have hs1 : 1 < s.re := by rw [hs_re]; exact hσ1
  rw [Z6Complex_eq_factorization hs1, norm_mul, norm_mul, norm_mul]
  have h2 : ‖1 - (2 : ℂ) ^ (-s)‖ ≤ 2 := by
    have hp : ‖(2 : ℂ) ^ (-s)‖ ≤ 1 := by
      have hcast : (2 : ℂ) = ((2 : ℝ) : ℂ) := rfl
      rw [hcast, norm_ofReal_cpow_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hre : (-s).re = -σ := by simp [hs_re]
      rw [hre]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    calc ‖1 - (2 : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have h3 : ‖1 - (3 : ℂ) ^ (-s)‖ ≤ 2 := by
    have hp : ‖(3 : ℂ) ^ (-s)‖ ≤ 1 := by
      have hcast : (3 : ℂ) = ((3 : ℝ) : ℂ) := rfl
      rw [hcast, norm_ofReal_cpow_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hre : (-s).re = -σ := by simp [hs_re]
      rw [hre]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    calc ‖1 - (3 : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(3 : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hζ : ‖riemannZeta s‖ ≤ max Mζ 0 :=
    le_trans (hMζ ⟨σ, ⟨hσ1.le, hσ2⟩, rfl⟩) (le_max_left _ _)
  have hL : ‖LchiMinus3 s‖ ≤ max C_L 0 := by
    have hnorm_s : ‖s‖ ≤ 2 + |t| := by
      calc ‖s‖ ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |σ| + |t| := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 + |t| := by rw [abs_of_pos (by linarith)]; linarith
    have hL0 := norm_LchiMinus3_le (by linarith : 1 ≤ s.re)
    have hsum_nn : 0 ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (2 : ℝ) := tsum_nonneg (fun _ => by positivity)
    have hL1 : ‖LchiMinus3 s‖ ≤ C_L :=
      le_trans hL0 (mul_le_mul_of_nonneg_left hnorm_s hsum_nn)
    exact le_trans hL1 (le_max_left _ _)
  calc ‖1 - (2 : ℂ) ^ (-s)‖ * ‖1 - (3 : ℂ) ^ (-s)‖ * ‖riemannZeta s‖ * ‖LchiMinus3 s‖
      ≤ 2 * 2 * max Mζ 0 * max C_L 0 := by
        have h12 : ‖1 - (2 : ℂ) ^ (-s)‖ * ‖1 - (3 : ℂ) ^ (-s)‖ ≤ 2 * 2 :=
          mul_le_mul h2 h3 (norm_nonneg _) (by norm_num)
        have h123 : ‖1 - (2 : ℂ) ^ (-s)‖ * ‖1 - (3 : ℂ) ^ (-s)‖ * ‖riemannZeta s‖ ≤
            2 * 2 * max Mζ 0 :=
          mul_le_mul h12 hζ (norm_nonneg _) (by norm_num)
        exact mul_le_mul h123 hL (norm_nonneg _) (by positivity)
    _ = 4 * max Mζ 0 * max C_L 0 := by ring

/-- Real-axis pole bound for Z6Complex: ‖Z6Complex sigma‖ <= 400 / (sigma - 1) for 1 < sigma <= 2. -/
theorem norm_Z6Complex_real_le {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    ‖Z6Complex (σ : ℂ)‖ ≤ 400 / (σ - 1) := by
  have hreal : Z6Complex (σ : ℂ) = (Z6Real σ : ℂ) := by
    unfold Z6Complex Z6Real
    rw [Complex.ofReal_tsum]
    refine tsum_congr (fun n => ?_)
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    push_cast
    rfl
  have hZ_nn : 0 ≤ Z6Real σ := by
    unfold Z6Real
    exact tsum_nonneg (fun _ => by positivity)
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hZ_nn]
  exact Z6Real_le hσ1 hσ2

/-! ### 3. Complex Euler Product Sifting and 3-4-1 Lower Bound for F(s) = Z6(s) * L(s, chi_3)^2 -/

/-- Inverse Euler factor of L(s, chi_3) at prime p and complex s. -/
noncomputable def Lchi3InvEulerFactorC (p : ℕ) (s : ℂ) : ℂ :=
  if p % 3 = 1 then
    if aReal p = 2 then (1 - (p : ℂ) ^ (-s)) ^ 2
    else 1 + (p : ℂ) ^ (-s) + (p : ℂ) ^ (-(2 * s))
  else if p % 3 = 2 ∧ p ≠ 2 then
    1 - (p : ℂ) ^ (-(2 * s))
  else 1

/-- Inverse Euler factor of Z6(s) at prime p and complex s. -/
noncomputable def Z6InvEulerFactorC (p : ℕ) (s : ℂ) : ℂ :=
  if p % 3 = 1 then (1 - (p : ℂ) ^ (-s)) ^ 2
  else if p % 3 = 2 ∧ p ≠ 2 then 1 - (p : ℂ) ^ (-(2 * s))
  else 1

/-- Product of inverse Euler factors Z6 * Lchi3^2 satisfies the 3-4-1 bound <= 1 at every prime p. -/
lemma three_four_one_Z6_Lchi3_prime_le {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖Z6InvEulerFactorC p (σ : ℂ) * (Lchi3InvEulerFactorC p (σ : ℂ)) ^ 2‖ ^ 3 *
      ‖Z6InvEulerFactorC p ((σ : ℂ) + (t : ℂ) * Complex.I) *
        (Lchi3InvEulerFactorC p ((σ : ℂ) + (t : ℂ) * Complex.I)) ^ 2‖ ^ 4 *
      ‖Z6InvEulerFactorC p ((σ : ℂ) + 2 * (t : ℂ) * Complex.I) *
        (Lchi3InvEulerFactorC p ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)) ^ 2‖ ≤ 1 := by
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpow_mul : ∀ (k : ℕ) (z : ℂ), (p : ℂ) ^ (-((k : ℂ) * z)) = ((p : ℂ) ^ (-z)) ^ k := by
    intro k z
    rw [← Complex.cpow_nat_mul]
    congr 1; ring
  unfold Z6InvEulerFactorC Lchi3InvEulerFactorC
  by_cases h1 : p % 3 = 1
  · simp only [h1, ↓reduceIte]
    by_cases ha : aReal p = 2
    · simp only [ha, ↓reduceIte]
      have hrew : ∀ z : ℂ, (1 - (p : ℂ) ^ (-z)) ^ 2 * ((1 - (p : ℂ) ^ (-z)) ^ 2) ^ 2 =
          (1 - (p : ℂ) ^ (-((1 : ℕ) * z))) ^ 6 := by
        intro z; simp only [Nat.cast_one, one_mul]; ring
      simp_rw [hrew]
      exact three_four_one_prime_factor_le hp le_rfl 6 hσ t
    · simp only [ha, ↓reduceIte]
      have hrew : ∀ z : ℂ, (1 - (p : ℂ) ^ (-z)) ^ 2 *
          (1 + (p : ℂ) ^ (-z) + (p : ℂ) ^ (-(2 * z))) ^ 2 =
          (1 - (p : ℂ) ^ (-((3 : ℕ) * z))) ^ 2 := by
        intro z
        have h2 : (p : ℂ) ^ (-(2 * z)) = ((p : ℂ) ^ (-z)) ^ 2 := by
          simpa using hpow_mul 2 z
        have h3 : (p : ℂ) ^ (-((3 : ℕ) * z)) = ((p : ℂ) ^ (-z)) ^ 3 := hpow_mul 3 z
        rw [h2, h3]
        ring
      simp_rw [hrew]
      exact three_four_one_prime_factor_le hp (by norm_num) 2 hσ t
  · simp only [h1, ↓reduceIte]
    by_cases h2 : p % 3 = 2 ∧ p ≠ 2
    · simp only [ite_eq_left h2]
      have hrew : ∀ z : ℂ, (1 - (p : ℂ) ^ (-(2 * z))) * (1 - (p : ℂ) ^ (-(2 * z))) ^ 2 =
          (1 - (p : ℂ) ^ (-((2 : ℕ) * z))) ^ 3 := by
        intro z; push_cast; ring
      simp_rw [hrew]
      exact three_four_one_prime_factor_le hp (by norm_num) 3 hσ t
    · simp [h2]

/-- Complex sifting of a multiplicative Dirichlet series sum_{n >= 1} f(n) / n^s by a single prime p. -/
private lemma sift_prime_complex {f : ℕ → ℂ} {E : ℕ → ℂ → ℂ} {p : ℕ} (hp : p.Prime)
    {s : ℂ}
    (hsum : Summable (fun n : ℕ => ‖f n / (n : ℂ) ^ s‖))
    (hf0 : f 0 = 0)
    (hcop : ∀ a b : ℕ, Nat.Coprime a b → f (a * b) = f a * f b)
    (hlocal : E p s * (∑' k : ℕ, f (p ^ k) / ((p ^ k : ℕ) : ℂ) ^ s) = 1)
    (hlocal_sum : Summable (fun k : ℕ => ‖f (p ^ k) / ((p ^ k : ℕ) : ℂ) ^ s‖))
    (S : Finset ℕ) (hS_prime : ∀ q ∈ S, q.Prime) (hpS : p ∉ S) :
    E p s * (∑' n : ℕ, if ∀ q ∈ S, ¬ q ∣ n then f n / (n : ℂ) ^ s else 0) =
      ∑' n : ℕ, if ∀ q ∈ insert p S, ¬ q ∣ n then f n / (n : ℂ) ^ s else 0 := by
  set g : ℕ → ℂ := fun n => if ∀ q ∈ insert p S, ¬ q ∣ n then f n / (n : ℂ) ^ s else 0
  set h : ℕ → ℂ := fun k => f (p ^ k) / ((p ^ k : ℕ) : ℂ) ^ s
  have hg_sum : Summable (fun n : ℕ => ‖g n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by
        dsimp [g]
        split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _) hsum
  have hprod : (∑' k : ℕ, h k) * (∑' m : ℕ, g m) =
      ∑' n : ℕ, if ∀ q ∈ S, ¬ q ∣ n then f n / (n : ℂ) ^ s else 0 := by
    rw [tsum_mul_tsum_of_summable_norm hlocal_sum hg_sum]
    set F : ℕ × ℕ → ℂ := fun x => h x.1 * g x.2
    have hF_sum : Summable F :=
      Summable.of_norm ((hlocal_sum.mul_of_nonneg hg_sum
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
        (fun x => (norm_mul (h x.1) (g x.2)).symm))
    rw [← (hF_sum.hasSum.tsum_fiberwise (fun x : ℕ × ℕ => p ^ x.1 * x.2)).tsum_eq]
    refine tsum_congr (fun n => ?_)
    by_cases hn0 : n = 0
    · subst hn0
      have hzero : ∀ x : (fun x : ℕ × ℕ => p ^ x.1 * x.2) ⁻¹' {0}, F x = 0 := by
        rintro ⟨⟨k, m⟩, hkm⟩
        have hm0 : m = 0 := by
          have h1 : p ^ k * m = 0 := hkm
          exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero k hp.ne_zero)
        dsimp [F, g]
        rw [hm0, hf0, zero_div, ite_self, mul_zero]
      rw [tsum_congr hzero, tsum_zero]
      simp [hf0]
    · set k₀ := n.factorization p
      set m₀ := n / p ^ k₀
      have hpk_dvd : p ^ k₀ ∣ n := Nat.ordProj_dvd n p
      have hn_eq : p ^ k₀ * m₀ = n := Nat.mul_div_cancel' hpk_dvd
      have hm₀_ndvd : ¬ p ∣ m₀ := by
        intro hdvd
        have hdvd2 : p ^ (k₀ + 1) ∣ n := by
          rw [← hn_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ k₀) hdvd
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp hn0).mp hdvd2
        omega
      have hcop_pm : Nat.Coprime (p ^ k₀) m₀ :=
        Nat.Coprime.pow_left k₀ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm₀_ndvd)
      have hmem₀ : (k₀, m₀) ∈ (fun x : ℕ × ℕ => p ^ x.1 * x.2) ⁻¹' {n} := hn_eq
      rw [tsum_eq_single (⟨(k₀, m₀), hmem₀⟩ : (fun x : ℕ × ℕ => p ^ x.1 * x.2) ⁻¹' {n})]
      · dsimp [F, h, g]
        by_cases hS : ∀ q ∈ S, ¬ q ∣ n
        · have hS' : ∀ q ∈ insert p S, ¬ q ∣ m₀ := by
            intro q hq hdvd
            rcases Finset.mem_insert.mp hq with rfl | hqS
            · exact hm₀_ndvd hdvd
            · exact hS q hqS (dvd_trans hdvd (by rw [← hn_eq]; exact dvd_mul_left _ _))
          rw [ite_eq_left hS, ite_eq_left hS']
          have hmul_pow : ((p ^ k₀ : ℕ) : ℂ) ^ s * (m₀ : ℂ) ^ s = (n : ℂ) ^ s := by
            have hc1 : ((p ^ k₀ : ℕ) : ℂ) = (((p ^ k₀ : ℕ) : ℝ) : ℂ) := by rfl
            have hc2 : (m₀ : ℂ) = ((m₀ : ℝ) : ℂ) := by rfl
            rw [hc1, hc2, ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
            congr 1
            exact_mod_cast hn_eq
          rw [div_mul_div_comm, hmul_pow, ← hcop _ _ hcop_pm, hn_eq]
        · have hS' : ¬ ∀ q ∈ insert p S, ¬ q ∣ m₀ := by
            intro hall
            apply hS
            intro q hq hdvd
            have hq_prime : q.Prime := hS_prime q hq
            have hqp : q ≠ p := fun heq => hpS (heq ▸ hq)
            rw [← hn_eq] at hdvd
            rcases hq_prime.dvd_mul.mp hdvd with hqpk | hqm
            · have hqp_dvd : q ∣ p := hq_prime.dvd_of_dvd_pow hqpk
              exact hqp ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hqp_dvd)
            · exact hall q (Finset.mem_insert_of_mem hq) hqm
          rw [ite_eq_right (fun hc => (hS hc).elim), ite_eq_right (fun hc => (hS' hc).elim), mul_zero]
      · rintro ⟨⟨k, m⟩, hkm⟩ hne
        dsimp [F, g]
        by_cases hm_ndvd : ¬ p ∣ m
        · exfalso
          have h1 : p ^ k * m = n := hkm
          have hk_eq : k = k₀ := by
            have hfac := congrArg (fun x => x.factorization p) h1
            have hm_ne : m ≠ 0 := by
              intro hm0; rw [hm0, mul_zero] at h1; exact hn0 h1.symm
            rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm_ne,
              Finsupp.add_apply, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd hm_ndvd, add_zero] at hfac
            exact hfac
          have hm_eq : m = m₀ := by
            subst hk_eq
            exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (h1.trans hn_eq.symm)
          apply hne
          ext <;> assumption
        · push Not at hm_ndvd
          have hnot : ¬ ∀ q ∈ insert p S, ¬ q ∣ m := fun hc => hc p (Finset.mem_insert_self _ _) hm_ndvd
          rw [ite_eq_right (fun hc => (hnot hc).elim), mul_zero]
  rw [← hprod, ← mul_assoc, hlocal, one_mul]

/-- Inductively sifting a multiplicative complex Dirichlet series over any finite set of primes S. -/
private lemma sift_finset_complex {f : ℕ → ℂ} {E : ℕ → ℂ → ℂ} {s : ℂ}
    (hsum : Summable (fun n : ℕ => ‖f n / (n : ℂ) ^ s‖))
    (hf0 : f 0 = 0)
    (hcop : ∀ a b : ℕ, Nat.Coprime a b → f (a * b) = f a * f b)
    (hlocal : ∀ p : ℕ, p.Prime →
      E p s * (∑' k : ℕ, f (p ^ k) / ((p ^ k : ℕ) : ℂ) ^ s) = 1 ∧
      Summable (fun k : ℕ => ‖f (p ^ k) / ((p ^ k : ℕ) : ℂ) ^ s‖))
    (S : Finset ℕ) (hS_prime : ∀ q ∈ S, q.Prime) :
    (∏ p ∈ S, E p s) * (∑' n : ℕ, f n / (n : ℂ) ^ s) =
      ∑' n : ℕ, if ∀ q ∈ S, ¬ q ∣ n then f n / (n : ℂ) ^ s else 0 := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hS_prime p (Finset.mem_insert_self _ _)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS_prime q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS, mul_assoc, ih hS']
    exact sift_prime_complex hp hsum hf0 hcop (hlocal p hp).1 (hlocal p hp).2 S hS' hpS

/-- Helper: for ‖z‖ < 1, sum_{k >= 0} (k + 1) * z^k = (1 - z)^(-2). -/
private lemma tsum_add_one_mul_pow_eq {z : ℂ} (hz_norm : ‖z‖ < 1) :
    (∑' k : ℕ, ((k : ℂ) + 1) * z ^ k) = (1 - z)⁻¹ * (1 - z)⁻¹ := by
  have hgeom : (∑' k : ℕ, z ^ k) = (1 - z)⁻¹ := tsum_geometric_of_norm_lt_one hz_norm
  have hgeom_sum : Summable (fun k : ℕ => ‖z ^ k‖) := by
    simpa [Complex.norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz_norm
  rw [← hgeom, tsum_mul_tsum_of_summable_norm hgeom_sum hgeom_sum]
  set F : ℕ × ℕ → ℂ := fun x => z ^ x.1 * z ^ x.2
  have hF_sum : Summable F := by
    refine Summable.of_norm ?_
    have hprod_sum : Summable (fun x : ℕ × ℕ => ‖z ^ x.1‖ * ‖z ^ x.2‖) :=
      hgeom_sum.mul_of_nonneg hgeom_sum (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    exact hprod_sum.congr (fun x => (norm_mul _ _).symm)
  change (∑' k : ℕ, ((k : ℂ) + 1) * z ^ k) = ∑' x : ℕ × ℕ, F x
  rw [← (hF_sum.hasSum.tsum_fiberwise (fun x : ℕ × ℕ => x.1 + x.2)).tsum_eq]
  refine tsum_congr (fun k => ?_)
  have hfin : ((fun x : ℕ × ℕ => x.1 + x.2) ⁻¹' {k}).Finite := by
    refine Set.Finite.subset (Set.Finite.prod (Set.finite_Iio (k + 1)) (Set.finite_Iio (k + 1))) ?_
    rintro ⟨a, b⟩ hab; change a + b = k at hab
    exact ⟨by change a < k + 1; omega, by change b < k + 1; omega⟩
  classical
  rw [tsum_eq_sum (s := hfin.toFinset.subtype _) (by
    intro x hx; exfalso; exact hx (Finset.mem_subtype.mpr (hfin.mem_toFinset.mpr x.2)))]
  have hbij : ∑ x ∈ hfin.toFinset.subtype (fun x => x ∈ (fun y : ℕ × ℕ => y.1 + y.2) ⁻¹' {k}), F x =
      ∑ _i ∈ Finset.range (k + 1), z ^ k := by
    refine Finset.sum_bij (fun x _ => x.1.1) ?_ ?_ ?_ ?_
    · intro x _; have h1 : x.1.1 + x.1.2 = k := x.2; exact Finset.mem_range.mpr (by omega)
    · intro x _ y _ hxy
      have hx : x.1.1 + x.1.2 = k := x.2
      have hy : y.1.1 + y.1.2 = k := y.2
      ext <;> omega
    · intro i hi
      have hmem : (i, k - i) ∈ (fun y : ℕ × ℕ => y.1 + y.2) ⁻¹' {k} := by
        change i + (k - i) = k; have := Finset.mem_range.mp hi; omega
      exact ⟨⟨(i, k - i), hmem⟩, Finset.mem_subtype.mpr (hfin.mem_toFinset.mpr hmem), rfl⟩
    · intro x _
      have hx : x.1.1 + x.1.2 = k := x.2
      dsimp [F]; rw [← pow_add, hx]
  rw [hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; rfl

/-- Helper: for 0 <= r < 1, fun k => (k + 1) * r^k is summable. -/
private lemma summable_add_one_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * r ^ k) := by
  have h1 := summable_geometric_of_lt_one hr0 hr1
  have h2 : Summable (fun k : ℕ => (k : ℝ) ^ 1 * r ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  have h3 : Summable (fun k : ℕ => (k : ℝ) * r ^ k) := by simpa [pow_one] using h2
  simpa [add_mul, one_mul] using h3.add h1

/-- Local Euler factor identity for aReal on Re(s) > 1. -/
private lemma local_euler_Lchi3Complex {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    Lchi3InvEulerFactorC p s * (∑' k : ℕ, (aReal (p ^ k) : ℂ) / ((p ^ k : ℕ) : ℂ) ^ s) = 1 ∧
    Summable (fun k : ℕ => ‖(aReal (p ^ k) : ℂ) / ((p ^ k : ℕ) : ℂ) ^ s‖) := by
  set z : ℂ := (p : ℂ) ^ (-s)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpC : (p : ℂ) = ((p : ℝ) : ℂ) := by simp
  have hz_norm : ‖z‖ < 1 := by
    dsimp [z]
    rw [hpC, norm_ofReal_cpow_of_pos hp_pos]
    have hre : (-s).re = -s.re := by simp
    rw [hre]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
  have hpow_z : ∀ k : ℕ, (1 : ℂ) / ((p ^ k : ℕ) : ℂ) ^ s = z ^ k := by
    intro k
    dsimp [z]
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
    have hpkC : ((p ^ k : ℕ) : ℂ) = (((p : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [one_div, ← Complex.cpow_neg, ← Complex.cpow_nat_mul, hpkC, hpC,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpk_pos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp_pos.ne'),
      ← Complex.ofReal_log hpk_pos.le, ← Complex.ofReal_log hp_pos.le,
      Real.log_pow]
    congr 1; push_cast; ring
  have hterm_z : ∀ k : ℕ, (aReal (p ^ k) : ℂ) / ((p ^ k : ℕ) : ℂ) ^ s = (aReal (p ^ k) : ℂ) * z ^ k := by
    intro k
    rw [div_eq_mul_one_div, hpow_z k]
  have hsum_norm : Summable (fun k : ℕ => ‖(aReal (p ^ k) : ℂ) / ((p ^ k : ℕ) : ℂ) ^ s‖) := by
    have hgeom := summable_add_one_mul_pow (norm_nonneg z) hz_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom
    rw [hterm_z k]
    simp only [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hle : |aReal (p ^ k)| ≤ (k : ℝ) + 1 := by
      have hb := abs_aReal_le_bNat (p ^ k)
      have hb_le : (bNat (p ^ k) : ℝ) ≤ (k : ℝ) + 1 := by
        by_cases hp2 : p = 2
        · subst hp2
          cases k with
          | zero => simp [bNat_one]
          | succ m =>
            have hev : (2 ^ (m + 1)) % 2 = 0 := by
              rw [← Nat.dvd_iff_mod_eq_zero]; exact dvd_pow_self 2 (by omega)
            rw [bNat_of_even hev]; positivity
        · by_cases hp3 : p = 3
          · subst hp3
            cases k with
            | zero => simp [bNat_one]
            | succ m => rw [bNat_three_pow (by omega)]; positivity
          · have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
              have hne0 : p % 3 ≠ 0 := by
                intro h0
                exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
                  (Nat.dvd_of_mod_eq_zero h0)).symm
              omega
            rcases hmod with h1 | h2
            · rw [(aReal_and_bNat_of_mod_three_eq_one hp h1).1 k]; push_cast; rfl
            · have h := aReal_and_bNat_of_mod_three_eq_two hp h2 hp2 k
              rcases Nat.mod_two_eq_zero_or_one k with hk | hk
              · rw [(h.2 hk).2]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
              · rw [(h.1 hk).2]; positivity
      linarith
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  refine ⟨?_, hsum_norm⟩
  simp_rw [hterm_z]
  unfold Lchi3InvEulerFactorC
  by_cases h1 : p % 3 = 1
  · simp only [h1, ↓reduceIte]
    rcases (aReal_and_bNat_of_mod_three_eq_one hp h1).2 with hsplit | hinert
    · have ha : aReal p = 2 := by
        have h := hsplit 1
        norm_num at h
        exact h
      simp only [ha, ↓reduceIte]
      have hcast_a : (fun k : ℕ => (aReal (p ^ k) : ℂ) * z ^ k) =
          (fun k : ℕ => ((k : ℂ) + 1) * z ^ k) := by
        ext k; rw [hsplit k]; push_cast; rfl
      rw [hcast_a, tsum_add_one_mul_pow_eq hz_norm]
      have hne : (1 : ℂ) - z ≠ 0 := by
        intro h; have : z = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at hz_norm; linarith
      change (1 - z) ^ 2 * ((1 - z)⁻¹ * (1 - z)⁻¹) = 1
      field_simp [hne]
    · have ha : aReal p ≠ 2 := by
        have h := hinert 1; norm_num at h; linarith
      simp only [ha, ↓reduceIte]
      have hz3 : ‖z ^ 3‖ < 1 := by
        simp only [Complex.norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz_norm (by norm_num)
      have hgeom3 : (∑' m : ℕ, (z ^ 3) ^ m) = (1 - z ^ 3)⁻¹ := tsum_geometric_of_norm_lt_one hz3
      have hsum3 : Summable (fun m : ℕ => (1 - z) * (z ^ 3) ^ m) :=
        (summable_geometric_of_norm_lt_one hz3).mul_left (1 - z)
      have htsum_eq : (∑' k : ℕ, (aReal (p ^ k) : ℂ) * z ^ k) = (1 - z) * (1 - z ^ 3)⁻¹ := by
        rw [← hgeom3, ← tsum_mul_left]
        have hS_norm : Summable (fun k : ℕ => ‖(aReal (p ^ k) : ℂ) * z ^ k‖) := by
          convert hsum_norm using 1; ext k; rw [hterm_z k]
        have hS_conv := (Summable.of_norm hS_norm).hasSum.tendsto_sum_nat
        have h3_conv := hsum3.hasSum.tendsto_sum_nat
        have hmul3_atTop : Tendsto (fun M : ℕ => 3 * M) atTop atTop :=
          Filter.tendsto_atTop_mono (fun M => show id M ≤ 3 * M by dsimp; omega) tendsto_id
        have hsub : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (3 * M), (aReal (p ^ k) : ℂ) * z ^ k)
            atTop (nhds (∑' k : ℕ, (aReal (p ^ k) : ℂ) * z ^ k)) :=
          hS_conv.comp hmul3_atTop
        have hfin : ∀ M : ℕ, ∑ k ∈ Finset.range (3 * M), (aReal (p ^ k) : ℂ) * z ^ k =
            ∑ m ∈ Finset.range M, (1 - z) * (z ^ 3) ^ m := by
          intro M
          induction M with
          | zero => simp
          | succ M ih =>
            rw [show 3 * (M + 1) = 3 * M + 3 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
              Finset.sum_range_succ]
            have h0 : aReal (p ^ (3 * M)) = 1 := by rw [hinert (3 * M)]; simp
            have h1' : aReal (p ^ (3 * M + 1)) = -1 := by
              rw [hinert (3 * M + 1)]
              have hm : (3 * M + 1) % 3 = 1 := by omega
              simp [hm]
            have h2' : aReal (p ^ (3 * M + 2)) = 0 := by
              rw [hinert (3 * M + 2)]
              have hm : (3 * M + 2) % 3 = 2 := by omega
              simp [hm]
            rw [h0, h1', h2']
            push_cast
            rw [pow_add, pow_one, pow_mul]
            ring
        exact (tendsto_nhds_unique h3_conv (hsub.congr hfin)).symm
      rw [htsum_eq]
      have hpow2 : (p : ℂ) ^ (-(2 * s)) = z ^ 2 := by
        dsimp [z]
        rw [show -(2 * s) = ((2 : ℕ) : ℂ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]
      rw [hpow2]
      have hne : (1 : ℂ) - z ^ 3 ≠ 0 := by
        intro h; have : z ^ 3 = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at hz3; linarith
      have hfac : (1 + z + z ^ 2) * (1 - z) = 1 - z ^ 3 := by ring
      rw [← mul_assoc, hfac, mul_inv_cancel₀ hne]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : p % 3 = 2 ∧ p ≠ 2
    · rw [ite_eq_left h2]
      have hz2 : ‖z ^ 2‖ < 1 := by
        simp only [Complex.norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz_norm (by norm_num)
      have hgeom2 : (∑' m : ℕ, (z ^ 2) ^ m) = (1 - z ^ 2)⁻¹ := tsum_geometric_of_norm_lt_one hz2
      have htsum_eq : (∑' k : ℕ, (aReal (p ^ k) : ℂ) * z ^ k) = (1 - z ^ 2)⁻¹ := by
        rw [← hgeom2]
        have hS_norm : Summable (fun k : ℕ => ‖(aReal (p ^ k) : ℂ) * z ^ k‖) := by
          convert hsum_norm using 1; ext k; rw [hterm_z k]
        have hS_conv := (Summable.of_norm hS_norm).hasSum.tendsto_sum_nat
        have h2_conv := (summable_geometric_of_norm_lt_one hz2).hasSum.tendsto_sum_nat
        have hmul2_atTop : Tendsto (fun M : ℕ => 2 * M) atTop atTop :=
          Filter.tendsto_atTop_mono (fun M => show id M ≤ 2 * M by dsimp; omega) tendsto_id
        have hsub : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (2 * M), (aReal (p ^ k) : ℂ) * z ^ k)
            atTop (nhds (∑' k : ℕ, (aReal (p ^ k) : ℂ) * z ^ k)) :=
          hS_conv.comp hmul2_atTop
        have hfin : ∀ M : ℕ, ∑ k ∈ Finset.range (2 * M), (aReal (p ^ k) : ℂ) * z ^ k =
            ∑ m ∈ Finset.range M, (z ^ 2) ^ m := by
          intro M
          induction M with
          | zero => simp
          | succ M ih =>
            rw [show 2 * (M + 1) = 2 * M + 2 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
            have ha := aReal_and_bNat_of_mod_three_eq_two hp h2.1 h2.2
            have h0 : aReal (p ^ (2 * M)) = 1 := ((ha (2 * M)).2 (by omega)).1
            have h1' : aReal (p ^ (2 * M + 1)) = 0 := ((ha (2 * M + 1)).1 (by omega)).1
            rw [h0, h1']
            push_cast
            rw [pow_mul]
            ring
        exact (tendsto_nhds_unique h2_conv (hsub.congr hfin)).symm
      rw [htsum_eq]
      have hpow2 : (p : ℂ) ^ (-(2 * s)) = z ^ 2 := by
        dsimp [z]
        rw [show -(2 * s) = ((2 : ℕ) : ℂ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]
      rw [hpow2]
      have hne : (1 : ℂ) - z ^ 2 ≠ 0 := by
        intro h; have : z ^ 2 = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at hz2; linarith
      exact mul_inv_cancel₀ hne
    · simp only [h2, ↓reduceIte, one_mul]
      have hp23 : p = 2 ∨ p = 3 := by
        by_contra hne
        push Not at hne
        have hne0 : p % 3 ≠ 0 := by
          intro h0
          exact hne.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
            (Nat.dvd_of_mod_eq_zero h0)).symm
        have : p % 3 = 1 ∨ p % 3 = 2 := by omega
        rcases this with hc | hc
        · exact h1 hc
        · exact h2 ⟨hc, hne.1⟩
      rw [tsum_eq_single 0]
      · simp [aReal_one]
      · intro k hk
        rcases hp23 with rfl | rfl
        · have hev : (2 ^ k) % 2 = 0 := by
            rw [← Nat.dvd_iff_mod_eq_zero]; exact dvd_pow_self 2 hk
          simp [aReal_of_even hev]
        · simp [aReal_three_pow (Nat.pos_of_ne_zero hk)]

/-- Local Euler factor identity for bNat on Re(s) > 1. -/
private lemma local_euler_Z6Complex {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    Z6InvEulerFactorC p s * (∑' k : ℕ, (bNat (p ^ k) : ℂ) / ((p ^ k : ℕ) : ℂ) ^ s) = 1 ∧
    Summable (fun k : ℕ => ‖(bNat (p ^ k) : ℂ) / ((p ^ k : ℕ) : ℂ) ^ s‖) := by
  set z : ℂ := (p : ℂ) ^ (-s)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpC : (p : ℂ) = ((p : ℝ) : ℂ) := by simp
  have hz_norm : ‖z‖ < 1 := by
    dsimp [z]
    rw [hpC, norm_ofReal_cpow_of_pos hp_pos]
    have hre : (-s).re = -s.re := by simp
    rw [hre]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
  have hpow_z : ∀ k : ℕ, (1 : ℂ) / ((p ^ k : ℕ) : ℂ) ^ s = z ^ k := by
    intro k
    dsimp [z]
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
    have hpkC : ((p ^ k : ℕ) : ℂ) = (((p : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [one_div, ← Complex.cpow_neg, ← Complex.cpow_nat_mul, hpkC, hpC,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpk_pos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp_pos.ne'),
      ← Complex.ofReal_log hpk_pos.le, ← Complex.ofReal_log hp_pos.le,
      Real.log_pow]
    congr 1; push_cast; ring
  have hterm_z : ∀ k : ℕ, (bNat (p ^ k) : ℂ) / ((p ^ k : ℕ) : ℂ) ^ s = (bNat (p ^ k) : ℂ) * z ^ k := by
    intro k
    rw [div_eq_mul_one_div, hpow_z k]
  have hsum_norm : Summable (fun k : ℕ => ‖(bNat (p ^ k) : ℂ) / ((p ^ k : ℕ) : ℂ) ^ s‖) := by
    have hgeom := summable_add_one_mul_pow (norm_nonneg z) hz_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom
    rw [hterm_z k]
    simp only [norm_mul, Complex.norm_pow, Complex.norm_natCast]
    have hb_le : (bNat (p ^ k) : ℝ) ≤ (k : ℝ) + 1 := by
      by_cases hp2 : p = 2
      · subst hp2
        cases k with
        | zero => simp [bNat_one]
        | succ m =>
          have hev : (2 ^ (m + 1)) % 2 = 0 := by
            rw [← Nat.dvd_iff_mod_eq_zero]; exact dvd_pow_self 2 (by omega)
          rw [bNat_of_even hev]; positivity
      · by_cases hp3 : p = 3
        · subst hp3
          cases k with
          | zero => simp [bNat_one]
          | succ m => rw [bNat_three_pow (by omega)]; positivity
        · have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
            have hne0 : p % 3 ≠ 0 := by
              intro h0
              exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
                (Nat.dvd_of_mod_eq_zero h0)).symm
            omega
          rcases hmod with h1 | h2
          · rw [(aReal_and_bNat_of_mod_three_eq_one hp h1).1 k]; push_cast; rfl
          · have h := aReal_and_bNat_of_mod_three_eq_two hp h2 hp2 k
            rcases Nat.mod_two_eq_zero_or_one k with hk | hk
            · rw [(h.2 hk).2]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
            · rw [(h.1 hk).2]; positivity
    exact mul_le_mul_of_nonneg_right hb_le (by positivity)
  refine ⟨?_, hsum_norm⟩
  simp_rw [hterm_z]
  unfold Z6InvEulerFactorC
  by_cases h1 : p % 3 = 1
  · simp only [h1, ↓reduceIte]
    have hb := (aReal_and_bNat_of_mod_three_eq_one hp h1).1
    have hcast_b : (fun k : ℕ => (bNat (p ^ k) : ℂ) * z ^ k) =
        (fun k : ℕ => ((k : ℂ) + 1) * z ^ k) := by
      ext k; rw [hb k]; push_cast; rfl
    rw [hcast_b, tsum_add_one_mul_pow_eq hz_norm]
    have hne : (1 : ℂ) - z ≠ 0 := by
      intro h; have : z = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at hz_norm; linarith
    change (1 - z) ^ 2 * ((1 - z)⁻¹ * (1 - z)⁻¹) = 1
    field_simp [hne]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : p % 3 = 2 ∧ p ≠ 2
    · rw [ite_eq_left h2]
      have hz2 : ‖z ^ 2‖ < 1 := by
        simp only [Complex.norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz_norm (by norm_num)
      have hgeom2 : (∑' m : ℕ, (z ^ 2) ^ m) = (1 - z ^ 2)⁻¹ := tsum_geometric_of_norm_lt_one hz2
      have htsum_eq : (∑' k : ℕ, (bNat (p ^ k) : ℂ) * z ^ k) = (1 - z ^ 2)⁻¹ := by
        rw [← hgeom2]
        have hS_norm : Summable (fun k : ℕ => ‖(bNat (p ^ k) : ℂ) * z ^ k‖) := by
          convert hsum_norm using 1; ext k; rw [hterm_z k]
        have hS_conv := (Summable.of_norm hS_norm).hasSum.tendsto_sum_nat
        have h2_conv := (summable_geometric_of_norm_lt_one hz2).hasSum.tendsto_sum_nat
        have hmul2_atTop : Tendsto (fun M : ℕ => 2 * M) atTop atTop :=
          Filter.tendsto_atTop_mono (fun M => show id M ≤ 2 * M by dsimp; omega) tendsto_id
        have hsub : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (2 * M), (bNat (p ^ k) : ℂ) * z ^ k)
            atTop (nhds (∑' k : ℕ, (bNat (p ^ k) : ℂ) * z ^ k)) :=
          hS_conv.comp hmul2_atTop
        have hfin : ∀ M : ℕ, ∑ k ∈ Finset.range (2 * M), (bNat (p ^ k) : ℂ) * z ^ k =
            ∑ m ∈ Finset.range M, (z ^ 2) ^ m := by
          intro M
          induction M with
          | zero => simp
          | succ M ih =>
            rw [show 2 * (M + 1) = 2 * M + 2 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
            have ha := aReal_and_bNat_of_mod_three_eq_two hp h2.1 h2.2
            have h0 : bNat (p ^ (2 * M)) = 1 := ((ha (2 * M)).2 (by omega)).2
            have h1' : bNat (p ^ (2 * M + 1)) = 0 := ((ha (2 * M + 1)).1 (by omega)).2
            rw [h0, h1']
            push_cast
            rw [pow_mul]
            ring
        exact (tendsto_nhds_unique h2_conv (hsub.congr hfin)).symm
      rw [htsum_eq]
      have hpow2 : (p : ℂ) ^ (-(2 * s)) = z ^ 2 := by
        dsimp [z]
        rw [show -(2 * s) = ((2 : ℕ) : ℂ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]
      rw [hpow2]
      have hne : (1 : ℂ) - z ^ 2 ≠ 0 := by
        intro h; have : z ^ 2 = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at hz2; linarith
      exact mul_inv_cancel₀ hne
    · simp only [h2, ↓reduceIte, one_mul]
      have hp23 : p = 2 ∨ p = 3 := by
        by_contra hne
        push Not at hne
        have hne0 : p % 3 ≠ 0 := by
          intro h0
          exact hne.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
            (Nat.dvd_of_mod_eq_zero h0)).symm
        have : p % 3 = 1 ∨ p % 3 = 2 := by omega
        rcases this with hc | hc
        · exact h1 hc
        · exact h2 ⟨hc, hne.1⟩
      rw [tsum_eq_single 0]
      · simp [bNat_one]
      · intro k hk
        rcases hp23 with rfl | rfl
        · have hev : (2 ^ k) % 2 = 0 := by
            rw [← Nat.dvd_iff_mod_eq_zero]; exact dvd_pow_self 2 hk
          simp [bNat_of_even hev]
        · simp [bNat_three_pow (Nat.pos_of_ne_zero hk)]

/-- Complex sifted tail converges to 1 as Y -> infinity for any absolutely convergent Dirichlet series
    with f(0) = 0 and f(1) = 1. -/
private lemma tendsto_sifted_complex_one {f : ℕ → ℂ} {s : ℂ}
    (hsum : Summable (fun n : ℕ => ‖f n / (n : ℂ) ^ s‖))
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    Tendsto (fun Y : ℕ => ∑' n : ℕ, if ∀ q ∈ primeSet Y, ¬ q ∣ n then f n / (n : ℂ) ^ s else 0)
      atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail := tendsto_tsum_compl_atTop_zero (fun n : ℕ => ‖f n / (n : ℂ) ^ s‖)
  -- Use summable tail: sum_{n >= Y + 1} ‖f n / n^s‖ -> 0
  have hsum_tail : Tendsto (fun Y : ℕ => ∑' k : ℕ, ‖f (k + (Y + 1)) / ((k + (Y + 1) : ℕ) : ℂ) ^ s‖)
      atTop (nhds 0) := by
    have h1 := hsum.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun Y : ℕ => (∑' n : ℕ, ‖f n / (n : ℂ) ^ s‖) -
        ∑ n ∈ Finset.range (Y + 1), ‖f n / (n : ℂ) ^ s‖) atTop (nhds 0) := by
      have hsub := (tendsto_const_nhds (x := ∑' n : ℕ, ‖f n / (n : ℂ) ^ s‖)).sub
        (h1.comp (tendsto_add_atTop_nat 1))
      simpa [sub_self] using hsub
    refine h2.congr (fun Y => ?_)
    have hsplit := Summable.sum_add_tsum_nat_add (Y + 1) hsum
    linarith
  rw [Metric.tendsto_atTop] at hsum_tail
  obtain ⟨Y₀, hY₀⟩ := hsum_tail ε hε
  refine ⟨max Y₀ 1, fun Y hY => ?_⟩
  have hY1 : 1 ≤ Y := le_trans (le_max_right _ _) hY
  have hY0 : Y₀ ≤ Y := le_trans (le_max_left _ _) hY
  rw [dist_eq_norm]
  set g : ℕ → ℂ := fun n => if ∀ q ∈ primeSet Y, ¬ q ∣ n then f n / (n : ℂ) ^ s else 0
  have hg_sum : Summable g :=
    Summable.of_norm_bounded hsum (fun n => by
      dsimp [g]; split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _)
  have hsplit := Summable.sum_add_tsum_nat_add (Y + 1) hg_sum
  have hhead : ∑ n ∈ Finset.range (Y + 1), g n = 1 := by
    rw [Finset.sum_eq_single 1]
    · dsimp [g]
      have h1not : ∀ q ∈ primeSet Y, ¬ q ∣ 1 := by
        intro q hq hq1
        have hqp : q.Prime := (Finset.mem_filter.mp hq).2
        exact hqp.not_dvd_one hq1
      rw [ite_eq_left h1not, hf1]; simp
    · intro n hn hn1
      by_cases hn0 : n = 0
      · subst hn0; simp [g, hf0]
      · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
        have hp_le : p ≤ Y := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
        have hpmem : p ∈ primeSet Y :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hp_le⟩, hp⟩
        have hnot : ¬ ∀ q ∈ primeSet Y, ¬ q ∣ n := fun hc => hc p hpmem hpn
        simp [g, hnot]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  change ‖(∑' n : ℕ, g n) - 1‖ < ε
  rw [← hsplit, hhead, add_sub_cancel_left]
  have hg_shift : Summable (fun k : ℕ => g (k + (Y + 1))) :=
    (summable_nat_add_iff (Y + 1)).mpr hg_sum
  have hnorm_shift : Summable (fun k : ℕ => ‖f (k + (Y + 1)) / ((k + (Y + 1) : ℕ) : ℂ) ^ s‖) :=
    (summable_nat_add_iff (Y + 1)).mpr hsum
  have hle : ‖∑' k : ℕ, g (k + (Y + 1))‖ ≤
      ∑' k : ℕ, ‖f (k + (Y + 1)) / ((k + (Y + 1) : ℕ) : ℂ) ^ s‖ := by
    calc ‖∑' k : ℕ, g (k + (Y + 1))‖
        ≤ ∑' k : ℕ, ‖g (k + (Y + 1))‖ := norm_tsum_le_tsum_norm hg_shift.norm
      _ ≤ ∑' k : ℕ, ‖f (k + (Y + 1)) / ((k + (Y + 1) : ℕ) : ℂ) ^ s‖ :=
          Summable.tsum_le_tsum (fun k => by
            dsimp [g]; split_ifs
            · exact le_rfl
            · rw [norm_zero]; exact norm_nonneg _) hg_shift.norm hnorm_shift
  have hlt := hY₀ Y hY0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))] at hlt
  linarith

/-- Global 3-4-1 lower bound for F(s) = Z6Complex(s) * Lchi3Complex(s)^2:
    for sigma > 1 and t : R,
      1 <= ‖F(sigma)‖^3 * ‖F(sigma + i*t)‖^4 * ‖F(sigma + 2*i*t)‖. -/
theorem one_le_three_four_one_Z6_Lchi3 {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖Z6Complex (σ : ℂ) * (Lchi3Complex (σ : ℂ)) ^ 2‖ ^ 3 *
      ‖Z6Complex ((σ : ℂ) + (t : ℂ) * Complex.I) *
        (Lchi3Complex ((σ : ℂ) + (t : ℂ) * Complex.I)) ^ 2‖ ^ 4 *
      ‖Z6Complex ((σ : ℂ) + 2 * (t : ℂ) * Complex.I) *
        (Lchi3Complex ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)) ^ 2‖ := by
  have hprod_tendsto : ∀ s : ℂ, 1 < s.re →
      Tendsto (fun Y : ℕ =>
        (∏ p ∈ primeSet Y, Z6InvEulerFactorC p s * (Lchi3InvEulerFactorC p s) ^ 2) *
          (Z6Complex s * (Lchi3Complex s) ^ 2))
        atTop (nhds 1) := by
    intro s hs
    have hb_sum : Summable (fun n : ℕ => ‖(bNat n : ℂ) / (n : ℂ) ^ s‖) := by
      have hR : Summable (fun n : ℕ => (bNat (n + 1) : ℝ) / ((n : ℝ) + 1) ^ s.re) :=
        summable_Z6Real hs
      have hR0 : Summable (fun n : ℕ => (bNat n : ℝ) / (n : ℝ) ^ s.re) :=
        (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hR)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hR0
      cases n with
      | zero => simp [bNat_zero]
      | succ m =>
        have hpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        rw [norm_div, Complex.norm_natCast,
          show ((m + 1 : ℕ) : ℂ) = (((m + 1 : ℕ) : ℝ) : ℂ) by rfl,
          norm_ofReal_cpow_of_pos hpos]
    have ha_sum : Summable (fun n : ℕ => ‖(aReal n : ℂ) / (n : ℂ) ^ s‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hb_sum
      rw [norm_div, norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (abs_aReal_le_bNat n) (norm_nonneg _)
    have hZ6_shift : Z6Complex s = ∑' n : ℕ, (bNat n : ℂ) / (n : ℂ) ^ s := by
      unfold Z6Complex
      rw [Summable.tsum_eq_zero_add (Summable.of_norm hb_sum)]
      simp [bNat_zero]
    have hL_shift : Lchi3Complex s = ∑' n : ℕ, (aReal n : ℂ) / (n : ℂ) ^ s := by
      rw [Lchi3Complex_eq_tsum hs, Summable.tsum_eq_zero_add (Summable.of_norm ha_sum)]
      simp [aReal_zero]
    have hZ6_t : Tendsto (fun Y : ℕ => (∏ p ∈ primeSet Y, Z6InvEulerFactorC p s) * Z6Complex s)
        atTop (nhds 1) := by
      have h1 := tendsto_sifted_complex_one hb_sum (by simp [bNat_zero]) (by simp [bNat_one])
      refine h1.congr (fun Y => ?_)
      rw [hZ6_shift]
      exact (sift_finset_complex hb_sum (by simp [bNat_zero])
        (fun a b hc => by exact_mod_cast bNat_mul_of_coprime hc)
        (fun p hp => local_euler_Z6Complex hp hs)
        (primeSet Y) (fun q hq => (Finset.mem_filter.mp hq).2)).symm
    have hL_t : Tendsto (fun Y : ℕ => (∏ p ∈ primeSet Y, Lchi3InvEulerFactorC p s) * Lchi3Complex s)
        atTop (nhds 1) := by
      have h1 := tendsto_sifted_complex_one ha_sum (by simp [aReal_zero]) (by simp [aReal_one])
      refine h1.congr (fun Y => ?_)
      rw [hL_shift]
      exact (sift_finset_complex ha_sum (by simp [aReal_zero])
        (fun a b hc => by exact_mod_cast aReal_mul_of_coprime hc)
        (fun p hp => local_euler_Lchi3Complex hp hs)
        (primeSet Y) (fun q hq => (Finset.mem_filter.mp hq).2)).symm
    have hmul := hZ6_t.mul (hL_t.pow 2)
    simp only [one_pow, mul_one] at hmul
    refine hmul.congr (fun Y => ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_pow]
    ring
  set s₀ : ℂ := (σ : ℂ)
  set s₁ : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  set s₂ : ℂ := (σ : ℂ) + 2 * (t : ℂ) * Complex.I
  set F₀ : ℂ := Z6Complex s₀ * (Lchi3Complex s₀) ^ 2
  set F₁ : ℂ := Z6Complex s₁ * (Lchi3Complex s₁) ^ 2
  set F₂ : ℂ := Z6Complex s₂ * (Lchi3Complex s₂) ^ 2
  have ht0 := (hprod_tendsto s₀ (by simp [s₀, hσ])).norm.pow 3
  have ht1 := (hprod_tendsto s₁ (by simp [s₁, hσ])).norm.pow 4
  have ht2 := (hprod_tendsto s₂ (by simp [s₂, hσ])).norm
  have ht := (ht0.mul ht1).mul ht2
  simp only [norm_one, one_pow, mul_one] at ht
  -- Every term at Y is <= ‖F₀‖^3 * ‖F₁‖^4 * ‖F₂‖ because the Euler-factor product is <= 1
  have hle : ∀ Y : ℕ,
      ‖(∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₀ * (Lchi3InvEulerFactorC p s₀) ^ 2) * F₀‖ ^ 3 *
      ‖(∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₁ * (Lchi3InvEulerFactorC p s₁) ^ 2) * F₁‖ ^ 4 *
      ‖(∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₂ * (Lchi3InvEulerFactorC p s₂) ^ 2) * F₂‖ ≤
      ‖F₀‖ ^ 3 * ‖F₁‖ ^ 4 * ‖F₂‖ := by
    intro Y
    have hn0 : ‖(∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₀ * (Lchi3InvEulerFactorC p s₀) ^ 2) * F₀‖ ^ 3 =
        ‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₀ * (Lchi3InvEulerFactorC p s₀) ^ 2‖ ^ 3 * ‖F₀‖ ^ 3 := by
      rw [norm_mul, mul_pow]
    have hn1 : ‖(∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₁ * (Lchi3InvEulerFactorC p s₁) ^ 2) * F₁‖ ^ 4 =
        ‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₁ * (Lchi3InvEulerFactorC p s₁) ^ 2‖ ^ 4 * ‖F₁‖ ^ 4 := by
      rw [norm_mul, mul_pow]
    have hn2 : ‖(∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₂ * (Lchi3InvEulerFactorC p s₂) ^ 2) * F₂‖ =
        ‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₂ * (Lchi3InvEulerFactorC p s₂) ^ 2‖ * ‖F₂‖ :=
      norm_mul _ _
    rw [hn0, hn1, hn2]
    have hE_le : ‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₀ * (Lchi3InvEulerFactorC p s₀) ^ 2‖ ^ 3 *
        ‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₁ * (Lchi3InvEulerFactorC p s₁) ^ 2‖ ^ 4 *
        ‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₂ * (Lchi3InvEulerFactorC p s₂) ^ 2‖ ≤ 1 := by
      rw [norm_prod, norm_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      have hprod_le_one : ∀ (S : Finset ℕ) (g : ℕ → ℝ),
          (∀ p ∈ S, 0 ≤ g p) → (∀ p ∈ S, g p ≤ 1) → ∏ p ∈ S, g p ≤ 1 := by
        intro S g hnn hle1
        classical
        induction S using Finset.induction with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.prod_insert has]
          have ha0 := hnn a (Finset.mem_insert_self _ _)
          have ha1 := hle1 a (Finset.mem_insert_self _ _)
          have hs0 : 0 ≤ ∏ p ∈ s, g p :=
            Finset.prod_nonneg (fun p hp => hnn p (Finset.mem_insert_of_mem hp))
          have hs1 : ∏ p ∈ s, g p ≤ 1 :=
            ih (fun p hp => hnn p (Finset.mem_insert_of_mem hp))
               (fun p hp => hle1 p (Finset.mem_insert_of_mem hp))
          nlinarith
      exact hprod_le_one (primeSet Y) _ (fun p _ => by positivity)
        (fun p hp => three_four_one_Z6_Lchi3_prime_le (Finset.mem_filter.mp hp).2 hσ t)
    have hrew : (‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₀ * (Lchi3InvEulerFactorC p s₀) ^ 2‖ ^ 3 * ‖F₀‖ ^ 3) *
        (‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₁ * (Lchi3InvEulerFactorC p s₁) ^ 2‖ ^ 4 * ‖F₁‖ ^ 4) *
        (‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₂ * (Lchi3InvEulerFactorC p s₂) ^ 2‖ * ‖F₂‖) =
        (‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₀ * (Lchi3InvEulerFactorC p s₀) ^ 2‖ ^ 3 *
         ‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₁ * (Lchi3InvEulerFactorC p s₁) ^ 2‖ ^ 4 *
         ‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₂ * (Lchi3InvEulerFactorC p s₂) ^ 2‖) *
        (‖F₀‖ ^ 3 * ‖F₁‖ ^ 4 * ‖F₂‖) := by ring
    calc (‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₀ * (Lchi3InvEulerFactorC p s₀) ^ 2‖ ^ 3 * ‖F₀‖ ^ 3) *
        (‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₁ * (Lchi3InvEulerFactorC p s₁) ^ 2‖ ^ 4 * ‖F₁‖ ^ 4) *
        (‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₂ * (Lchi3InvEulerFactorC p s₂) ^ 2‖ * ‖F₂‖)
        = (‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₀ * (Lchi3InvEulerFactorC p s₀) ^ 2‖ ^ 3 *
         ‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₁ * (Lchi3InvEulerFactorC p s₁) ^ 2‖ ^ 4 *
         ‖∏ p ∈ primeSet Y, Z6InvEulerFactorC p s₂ * (Lchi3InvEulerFactorC p s₂) ^ 2‖) *
        (‖F₀‖ ^ 3 * ‖F₁‖ ^ 4 * ‖F₂‖) := hrew
      _ ≤ 1 * (‖F₀‖ ^ 3 * ‖F₁‖ ^ 4 * ‖F₂‖) := mul_le_mul_of_nonneg_right hE_le (by positivity)
      _ = ‖F₀‖ ^ 3 * ‖F₁‖ ^ 4 * ‖F₂‖ := one_mul _
  exact le_of_tendsto ht (Eventually.of_forall hle)

/-! ### 4. Main Non-Vanishing Theorem on Re(s) = 1 -/

/-- Main Theorem: L(1 + i*t, chi_3) != 0 for every real t. -/
theorem Lchi3Complex_ne_zero_of_re_eq_one (t : ℝ) :
    Lchi3Complex (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  by_cases ht : t = 0
  · subst ht
    have h1 : (1 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = ((1 : ℝ) : ℂ) := by simp
    rw [h1, Lchi3Complex_ofReal le_rfl]
    exact Complex.ofReal_ne_zero.mpr Lchi3Real_one_pos.ne'
  · intro hzero
    -- Collect vertical bounds for sigma in (1, 2]
    obtain ⟨M_L, hML_pos, hLip⟩ := exists_lipschitz_Lchi3Complex_vertical t
    obtain ⟨B₁, hB₁_nn, hZ₁⟩ := exists_bound_Z6Complex_vertical ht
    obtain ⟨B₂, hB₂_nn, hZ₂⟩ := exists_bound_Z6Complex_vertical (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) ht)
    set C₀ : ℝ := 50000 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ ((5 : ℝ) / 4)
    have hC₀_nn : 0 ≤ C₀ := by
      dsimp [C₀]; exact mul_nonneg (by norm_num) (tsum_nonneg (fun _ => by positivity))
    -- Bound on ‖F(sigma)‖, ‖F(sigma + it)‖, ‖F(sigma + 2it)‖ for sigma in (1, 2]
    set K₀ : ℝ := 400 * (C₀ * 2) ^ 2
    set K₁ : ℝ := B₁ * M_L ^ 2
    set K₂ : ℝ := B₂ * (C₀ * (2 + 2 * |t|)) ^ 2
    have hK₀_nn : 0 ≤ K₀ := by positivity
    have hK₁_nn : 0 ≤ K₁ := by positivity
    have hK₂_nn : 0 ≤ K₂ := by positivity
    have hmain : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
        1 ≤ K₀ ^ 3 * K₁ ^ 4 * K₂ * (σ - 1) ^ 5 := by
      intro σ hσ1 hσ2
      have hσ_pos : 0 < σ - 1 := by linarith
      have h341 := one_le_three_four_one_Z6_Lchi3 hσ1 t
      -- ‖F₀‖ <= K₀ / (σ - 1)
      have hF₀ : ‖Z6Complex (σ : ℂ) * (Lchi3Complex (σ : ℂ)) ^ 2‖ ≤ K₀ / (σ - 1) := by
        simp only [norm_mul, Complex.norm_pow]
        have hZ := norm_Z6Complex_real_le hσ1 hσ2
        have hL : ‖Lchi3Complex (σ : ℂ)‖ ≤ C₀ * 2 := by
          have h1 := norm_Lchi3Complex_le (s := (σ : ℂ)) (by simp; linarith)
          have hn : ‖(σ : ℂ)‖ ≤ 2 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hσ2
          exact le_trans h1 (mul_le_mul_of_nonneg_left hn hC₀_nn)
        have hL2 : ‖Lchi3Complex (σ : ℂ)‖ ^ 2 ≤ (C₀ * 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hL 2
        calc ‖Z6Complex (σ : ℂ)‖ * ‖Lchi3Complex (σ : ℂ)‖ ^ 2
            ≤ (400 / (σ - 1)) * (C₀ * 2) ^ 2 := mul_le_mul hZ hL2 (by positivity) (by positivity)
          _ = K₀ / (σ - 1) := by dsimp [K₀]; ring
      -- ‖F₁‖ <= K₁ * (σ - 1)^2
      have hF₁ : ‖Z6Complex ((σ : ℂ) + (t : ℂ) * Complex.I) *
          (Lchi3Complex ((σ : ℂ) + (t : ℂ) * Complex.I)) ^ 2‖ ≤ K₁ * (σ - 1) ^ 2 := by
        simp only [norm_mul, Complex.norm_pow]
        have hZ := hZ₁ σ hσ1 hσ2
        have hL : ‖Lchi3Complex ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M_L * (σ - 1) := by
          have h1 := hLip σ hσ1.le hσ2
          rw [hzero, sub_zero] at h1
          exact h1
        have hL2 : ‖Lchi3Complex ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ (M_L * (σ - 1)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hL 2
        calc ‖Z6Complex ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
              ‖Lchi3Complex ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
            ≤ B₁ * (M_L * (σ - 1)) ^ 2 := mul_le_mul hZ hL2 (by positivity) hB₁_nn
          _ = K₁ * (σ - 1) ^ 2 := by dsimp [K₁]; ring
      -- ‖F₂‖ <= K₂
      have hF₂ : ‖Z6Complex ((σ : ℂ) + 2 * (t : ℂ) * Complex.I) *
          (Lchi3Complex ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)) ^ 2‖ ≤ K₂ := by
        simp only [norm_mul, Complex.norm_pow]
        have hcast2 : (σ : ℂ) + 2 * (t : ℂ) * Complex.I = (σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have hZ : ‖Z6Complex ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖ ≤ B₂ := by
          rw [hcast2]; exact hZ₂ σ hσ1 hσ2
        have hL : ‖Lchi3Complex ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖ ≤ C₀ * (2 + 2 * |t|) := by
          have h1 := norm_Lchi3Complex_le (s := (σ : ℂ) + 2 * (t : ℂ) * Complex.I) (by simp; linarith)
          have hn : ‖(σ : ℂ) + 2 * (t : ℂ) * Complex.I‖ ≤ 2 + 2 * |t| := by
            calc ‖(σ : ℂ) + 2 * (t : ℂ) * Complex.I‖
                ≤ ‖(σ : ℂ)‖ + ‖2 * (t : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = |σ| + 2 * |t| := by
                  simp [Complex.norm_real, Real.norm_eq_abs]
              _ ≤ 2 + 2 * |t| := by rw [abs_of_pos (by linarith)]; linarith
          exact le_trans h1 (mul_le_mul_of_nonneg_left hn hC₀_nn)
        have hL2 : ‖Lchi3Complex ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖ ^ 2 ≤
            (C₀ * (2 + 2 * |t|)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hL 2
        exact mul_le_mul hZ hL2 (by positivity) hB₂_nn
      have hF₀3 := pow_le_pow_left₀ (norm_nonneg _) hF₀ 3
      have hF₁4 := pow_le_pow_left₀ (norm_nonneg _) hF₁ 4
      have hprod_le :
          ‖Z6Complex (σ : ℂ) * (Lchi3Complex (σ : ℂ)) ^ 2‖ ^ 3 *
          ‖Z6Complex ((σ : ℂ) + (t : ℂ) * Complex.I) *
            (Lchi3Complex ((σ : ℂ) + (t : ℂ) * Complex.I)) ^ 2‖ ^ 4 *
          ‖Z6Complex ((σ : ℂ) + 2 * (t : ℂ) * Complex.I) *
            (Lchi3Complex ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)) ^ 2‖ ≤
          (K₀ / (σ - 1)) ^ 3 * (K₁ * (σ - 1) ^ 2) ^ 4 * K₂ := by
        have h12 := mul_le_mul hF₀3 hF₁4 (by positivity) (by positivity)
        exact mul_le_mul h12 hF₂ (norm_nonneg _) (by positivity)
      have hrew : (K₀ / (σ - 1)) ^ 3 * (K₁ * (σ - 1) ^ 2) ^ 4 * K₂ =
          K₀ ^ 3 * K₁ ^ 4 * K₂ * (σ - 1) ^ 5 := by
        field_simp [hσ_pos.ne']
      linarith
    -- Choose σ = 1 + min 1 (1 / (2 * (K₀^3 * K₁^4 * K₂ + 1))) to contradict 1 <= ...
    set D : ℝ := K₀ ^ 3 * K₁ ^ 4 * K₂ + 1
    have hD_pos : 0 < D := by dsimp [D]; positivity
    set δ : ℝ := min 1 (1 / (2 * D))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_leD : δ ≤ 1 / (2 * D) := min_le_right _ _
    have hcontra := hmain (1 + δ) (by linarith) (by linarith)
    have hsub : (1 + δ) - 1 = δ := by ring
    rw [hsub] at hcontra
    have hδ5 : δ ^ 5 ≤ δ := by
      have h1 : δ ^ 5 ≤ δ ^ 1 := pow_le_pow_of_le_one hδ_pos.le hδ_le1 (by norm_num)
      simpa using h1
    have hle_half : K₀ ^ 3 * K₁ ^ 4 * K₂ * δ ^ 5 ≤ 1 / 2 := by
      calc K₀ ^ 3 * K₁ ^ 4 * K₂ * δ ^ 5
          ≤ D * δ := by
            have h1 : K₀ ^ 3 * K₁ ^ 4 * K₂ ≤ D := by dsimp [D]; linarith
            exact mul_le_mul h1 hδ5 (by positivity) hD_pos.le
        _ ≤ D * (1 / (2 * D)) := mul_le_mul_of_nonneg_left hδ_leD hD_pos.le
        _ = 1 / 2 := by field_simp [hD_pos.ne']
    linarith

end HeathBrown2001
