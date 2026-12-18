import Mathlib

noncomputable section

open Real Complex MeasureTheory Filter
open scoped Topology

namespace Conjectures.PaperProblems.PrimitiveLLineSimpleGain.Kernel

/-- Cutoff parameter strictly below 1, leaving a power saving in the pair-correlation error. -/
def beta : ℝ := 999 / 1000

/-- Degree-5 polynomial in the Fourier transform Q(s) of the Gaussian-Hermite test function. -/
def Q (s : ℝ) : ℝ :=
  (1603419 / 1600000 : ℝ) - (3181 / 25000 : ℝ) * s - (37323 / 50000 : ℝ) * s ^ 2 +
    (19841 / 50000 : ℝ) * s ^ 3 - (1599 / 25000 : ℝ) * s ^ 4 + (163 / 50000 : ℝ) * s ^ 5

/-- Degree-5 polynomial in the physical-space Gaussian-Hermite test function P(u). -/
def P (u : ℝ) : ℝ :=
  (127879 / 160000 : ℝ) + (238061 / 800000 : ℝ) * u + (31083 / 200000 : ℝ) * u ^ 2 -
    (1483 / 100000 : ℝ) * u ^ 3 + (939 / 100000 : ℝ) * u ^ 4 - (163 / 50000 : ℝ) * u ^ 5

/-- Positive cofactor S(u) with P(u) = (5 - u) * S(u). -/
def S (u : ℝ) : ℝ :=
  (127879 / 800000 : ℝ) + (18297 / 200000 : ℝ) * u + (2469 / 50000 : ℝ) * u ^ 2 +
    (691 / 100000 : ℝ) * u ^ 3 + (163 / 50000 : ℝ) * u ^ 4

/-- Unscaled Gaussian-Hermite test function. -/
def rBase (x : ℝ) : ℝ := P (5 * x ^ 2) * Real.exp (-5 * x ^ 2)

/-- Rescaled Gaussian-Hermite test function with sign change at plus or minus beta. -/
def r (α : ℝ) : ℝ := rBase (α / beta)

/-- Explicit Fourier transform of r: rHat(u) = int r(alpha) * exp(2 * pi * i * u * alpha) d alpha. -/
def rHat (u : ℝ) : ℝ :=
  beta * Real.sqrt (Real.pi / 5) * Q (Real.pi ^ 2 * (beta * u) ^ 2 / 5) *
    Real.exp (-Real.pi ^ 2 * (beta * u) ^ 2 / 5)

lemma beta_pos : (0 : ℝ) < beta := by norm_num [beta]

lemma beta_lt_one : beta < (1 : ℝ) := by norm_num [beta]

lemma P_eq_sub_mul_S (u : ℝ) : P u = (5 - u) * S u := by
  unfold P S
  ring

lemma S_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ S u := by
  unfold S
  positivity

lemma Q_sos (s : ℝ) :
    Q s = (163 / 50000 : ℝ) * s * (s ^ 2 - (211 / 20 : ℝ) * s + (187 / 10 : ℝ)) ^ 2 +
      (2413 / 500000 : ℝ) * (s ^ 2 - (1759003 / 193040 : ℝ) * s + (72 / 5 : ℝ)) ^ 2 +
      (1107173031 / 7721600000000 : ℝ) * (s - (961648064 / 369057677 : ℝ)) ^ 2 +
      (6554153733639 / 14762307080000000 : ℝ) := by
  unfold Q
  ring

lemma Q_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ Q s := by
  rw [Q_sos]
  positivity

lemma r_even (α : ℝ) : r (-α) = r α := by
  simp only [r, rBase, neg_div, neg_sq]

lemma r_continuous : Continuous r := by
  unfold r rBase P
  fun_prop

lemma r_nonneg_of_abs_le {α : ℝ} (h : |α| ≤ beta) : 0 ≤ r α := by
  have hsq : (α / beta) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (pow_pos beta_pos 2), ← sq_abs α]
    exact pow_le_pow_left₀ (abs_nonneg α) h 2
  have hu : 5 * (α / beta) ^ 2 ≤ 5 := by linarith
  have hu0 : 0 ≤ 5 * (α / beta) ^ 2 := by positivity
  rw [r, rBase, P_eq_sub_mul_S]
  exact mul_nonneg (mul_nonneg (by linarith) (S_nonneg hu0)) (Real.exp_pos _).le

lemma r_nonpos_of_abs_ge {α : ℝ} (h : beta ≤ |α|) : r α ≤ 0 := by
  have hsq : 1 ≤ (α / beta) ^ 2 := by
    rw [div_pow, one_le_div (pow_pos beta_pos 2), ← sq_abs α]
    exact pow_le_pow_left₀ beta_pos.le h 2
  have hu : 5 ≤ 5 * (α / beta) ^ 2 := by linarith
  have hu0 : 0 ≤ 5 * (α / beta) ^ 2 := by positivity
  rw [r, rBase, P_eq_sub_mul_S]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (S_nonneg hu0))
    (Real.exp_pos _).le

lemma rHat_nonneg (u : ℝ) : 0 ≤ rHat u := by
  unfold rHat
  have hq : 0 ≤ Q (Real.pi ^ 2 * (beta * u) ^ 2 / 5) := Q_nonneg (by positivity)
  have hb : 0 ≤ beta := beta_pos.le
  positivity

lemma rHat_zero : rHat 0 = beta * Real.sqrt (Real.pi / 5) * (1603419 / 1600000 : ℝ) := by
  simp [rHat, Q]

lemma rHat_zero_pos : 0 < rHat 0 := by
  rw [rHat_zero]
  have hb : 0 < beta := beta_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-! ### Gaussian moments and Fourier transform of r -/

private lemma integrable_pow_mul_exp_neg_sq (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-x ^ 2)) := by
  let C : ℝ := 1 + (2 : ℝ) ^ n * (Nat.factorial n : ℝ)
  have hbase : Integrable (fun x : ℝ => C * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
  refine hbase.mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hpow : |x| ^ n ≤ 1 + (x ^ 2) ^ n := by
    by_cases hx : |x| ≤ 1
    · have h1 : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      linarith [pow_nonneg (sq_nonneg x) n]
    · have hx' : 1 < |x| := lt_of_not_ge hx
      have h2 : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
      have h3 : |x| ^ n ≤ (x ^ 2) ^ n := pow_le_pow_left₀ (abs_nonneg x) h2 n
      linarith
  have hexp_pow : (x ^ 2 / 2) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp (x ^ 2 / 2) :=
    Real.pow_div_factorial_le_exp (x ^ 2 / 2) (by positivity) n
  have hfact : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hxn : (x ^ 2) ^ n ≤ ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) * Real.exp (x ^ 2 / 2) := by
    have hmul := mul_le_mul_of_nonneg_right hexp_pow hfact.le
    rw [div_mul_cancel₀ _ hfact.ne', div_pow] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
    rw [mul_div_cancel₀ _ (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0))] at hmul2
    linarith
  have h1le : (1 : ℝ) ≤ Real.exp (x ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hcomb : |x| ^ n ≤ C * Real.exp (x ^ 2 / 2) := by
    dsimp [C]
    linarith
  have hprod : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2) = Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    |x| ^ n * Real.exp (-x ^ 2)
      ≤ (C * Real.exp (x ^ 2 / 2)) * Real.exp (-x ^ 2) :=
        mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le
    _ = C * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by rw [mul_assoc, hprod]

private lemma integrable_cpow_mul_cexp_gauss (n : ℕ) (ξ : ℝ) :
    Integrable (fun x : ℝ => (x : ℂ) ^ n * Complex.exp (-(x : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (x : ℂ))) := by
  refine (integrable_pow_mul_exp_neg_sq n).norm.mono' (by fun_prop) ?_
  filter_upwards with x
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp]
  have hre : (-(x : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (x : ℂ)).re = -x ^ 2 := by
    simp [sq]
  rw [hre, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]

private lemma tendsto_pow_mul_cexp_gauss_zero (n : ℕ) (ξ : ℝ) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ n * Complex.exp (-(x : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (x : ℂ)))
      atTop (nhds 0) ∧
    Tendsto (fun x : ℝ => (x : ℂ) ^ n * Complex.exp (-(x : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (x : ℂ)))
      atBot (nhds 0) := by
  have hnorm : ∀ x : ℝ,
      ‖(x : ℂ) ^ n * Complex.exp (-(x : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (x : ℂ))‖ =
        |x| ^ n * Real.exp (-x ^ 2) := by
    intro x
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-(x : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (x : ℂ)).re = -x ^ 2 := by simp [sq]
    rw [hre]
  have htop_real : Tendsto (fun x : ℝ => |x| ^ n * Real.exp (-x ^ 2)) atTop (nhds 0) := by
    have h1 : Tendsto (fun y : ℝ => y ^ n * Real.exp (-y)) atTop (nhds 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
    have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have h2 : Tendsto (fun x : ℝ => (x ^ 2) ^ n * Real.exp (-x ^ 2)) atTop (nhds 0) :=
      h1.comp hsq
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hxle : |x| ≤ x ^ 2 := by rw [abs_of_nonneg (by linarith)]; nlinarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxle n) (Real.exp_pos _).le
  have hbot_real : Tendsto (fun x : ℝ => |x| ^ n * Real.exp (-x ^ 2)) atBot (nhds 0) := by
    have hneg : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
    have hc := htop_real.comp hneg
    simpa [Function.comp_def, abs_neg, neg_sq] using hc
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [hnorm] using htop_real),
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [hnorm] using hbot_real)⟩

private def gaussMoment (n : ℕ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, (x : ℂ) ^ n * Complex.exp (-(x : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (x : ℂ))

private lemma gaussMoment_zero (ξ : ℝ) :
    gaussMoment 0 ξ = (Real.sqrt Real.pi : ℂ) * Complex.exp (-((ξ : ℂ) ^ 2 / 4)) := by
  unfold gaussMoment
  have hfg := fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (ξ : ℂ)
  simp only [div_one, mul_one] at hfg
  have hsqrt : ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt Real.pi : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [hsqrt] at hfg
  convert hfg using 1
  · apply integral_congr_ae
    filter_upwards with x
    rw [pow_zero, one_mul, ← Complex.exp_add]
    congr 1
    ring
  · congr 1
    ring

private lemma hasDerivAt_ofReal_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ n) ((n : ℂ) * (x : ℂ) ^ (n - 1)) x := by
  simpa using (hasDerivAt_pow n (x : ℂ)).comp_ofReal

private lemma gaussMoment_one (ξ : ℝ) :
    gaussMoment 1 ξ = (Complex.I * (ξ : ℂ) / 2) * gaussMoment 0 ξ := by
  let e : ℝ → ℂ := fun x => Complex.exp (-(x : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (x : ℂ))
  let f' : ℝ → ℂ := fun x => (-2 * (x : ℂ) + Complex.I * (ξ : ℂ)) * e x
  have hderiv : ∀ x : ℝ, HasDerivAt e (f' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hsq : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
      simpa using hasDerivAt_ofReal_pow 2 x
    have hlin : HasDerivAt (fun y : ℝ => Complex.I * (ξ : ℂ) * (y : ℂ)) (Complex.I * (ξ : ℂ)) x := by
      simpa [mul_one] using h1.const_mul (Complex.I * (ξ : ℂ))
    have h2 : HasDerivAt (fun y : ℝ => -(y : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (y : ℂ))
        (-2 * (x : ℂ) + Complex.I * (ξ : ℂ)) x := by
      convert hsq.neg.add hlin using 1
      ring
    exact (h2.cexp).congr_deriv (by dsimp [f', e]; ring)
  have h1int := (integrable_cpow_mul_cexp_gauss 1 ξ).const_mul (-2 : ℂ)
  have h0int := (integrable_cpow_mul_cexp_gauss 0 ξ).const_mul (Complex.I * (ξ : ℂ))
  have hfeq : f' = fun x : ℝ => (-2 : ℂ) * ((x : ℂ) ^ 1 * e x) + (Complex.I * (ξ : ℂ)) * ((x : ℂ) ^ 0 * e x) := by
    ext x; dsimp [f']; ring
  have hint : Integrable f' := by
    rw [hfeq]; exact h1int.add h0int
  have ht := tendsto_pow_mul_cexp_gauss_zero 0 ξ
  have hzero : ∫ x : ℝ, f' x = 0 := by
    have := integral_of_hasDerivAt_of_tendsto hderiv hint (by simpa [e] using ht.2) (by simpa [e] using ht.1)
    simpa using this
  have hsplit : ∫ x : ℝ, f' x = (-2 : ℂ) * gaussMoment 1 ξ + (Complex.I * (ξ : ℂ)) * gaussMoment 0 ξ := by
    rw [hfeq]
    change ∫ x : ℝ, ((-2 : ℂ) * ((x : ℂ) ^ 1 * e x) + (Complex.I * (ξ : ℂ)) * ((x : ℂ) ^ 0 * e x)) = _
    rw [integral_add h1int h0int, integral_const_mul, integral_const_mul]
    rfl
  rw [hsplit] at hzero
  linear_combination -hzero / 2

private lemma gaussMoment_succ (n : ℕ) (ξ : ℝ) :
    gaussMoment (n + 2) ξ =
      (Complex.I * (ξ : ℂ) / 2) * gaussMoment (n + 1) ξ + (((n + 1 : ℕ) : ℂ) / 2) * gaussMoment n ξ := by
  let m := n + 1
  let e : ℝ → ℂ := fun x => Complex.exp (-(x : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (x : ℂ))
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ m * e x
  let f' : ℝ → ℂ := fun x =>
    ((m : ℂ) * (x : ℂ) ^ n - 2 * (x : ℂ) ^ (n + 2) + Complex.I * (ξ : ℂ) * (x : ℂ) ^ (n + 1)) * e x
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hpow : HasDerivAt (fun y : ℝ => (y : ℂ) ^ m) ((m : ℂ) * (x : ℂ) ^ n) x := by
      simpa [m] using hasDerivAt_ofReal_pow m x
    have hsq : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
      simpa using hasDerivAt_ofReal_pow 2 x
    have hlin : HasDerivAt (fun y : ℝ => Complex.I * (ξ : ℂ) * (y : ℂ)) (Complex.I * (ξ : ℂ)) x := by
      simpa [mul_one] using h1.const_mul (Complex.I * (ξ : ℂ))
    have harg : HasDerivAt (fun y : ℝ => -(y : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (y : ℂ))
        (-2 * (x : ℂ) + Complex.I * (ξ : ℂ)) x := by
      convert hsq.neg.add hlin using 1
      ring
    have he : HasDerivAt e (e x * (-2 * (x : ℂ) + Complex.I * (ξ : ℂ))) x := harg.cexp
    refine (hpow.mul he).congr_deriv ?_
    dsimp [f', e, m]
    ring
  have in0 := (integrable_cpow_mul_cexp_gauss n ξ).const_mul (m : ℂ)
  have in2 := (integrable_cpow_mul_cexp_gauss (n + 2) ξ).const_mul (-2 : ℂ)
  have in1 := (integrable_cpow_mul_cexp_gauss (n + 1) ξ).const_mul (Complex.I * (ξ : ℂ))
  have in02 : Integrable (fun x : ℝ => (m : ℂ) * ((x : ℂ) ^ n * e x) + (-2 : ℂ) * ((x : ℂ) ^ (n + 2) * e x)) :=
    in0.add in2
  have hfeq : f' = fun x : ℝ =>
      ((m : ℂ) * ((x : ℂ) ^ n * e x) + (-2 : ℂ) * ((x : ℂ) ^ (n + 2) * e x)) +
      (Complex.I * (ξ : ℂ)) * ((x : ℂ) ^ (n + 1) * e x) := by
    ext x; dsimp [f']; ring
  have hint : Integrable f' := by
    rw [hfeq]; exact in02.add in1
  have ht := tendsto_pow_mul_cexp_gauss_zero m ξ
  have hzero : ∫ x : ℝ, f' x = 0 := by
    have := integral_of_hasDerivAt_of_tendsto hderiv hint ht.2 ht.1
    simpa using this
  have hsplit : ∫ x : ℝ, f' x =
      (m : ℂ) * gaussMoment n ξ + (-2 : ℂ) * gaussMoment (n + 2) ξ +
      (Complex.I * (ξ : ℂ)) * gaussMoment (n + 1) ξ := by
    rw [hfeq]
    change ∫ x : ℝ, (((m : ℂ) * ((x : ℂ) ^ n * e x) + (-2 : ℂ) * ((x : ℂ) ^ (n + 2) * e x)) +
      (Complex.I * (ξ : ℂ)) * ((x : ℂ) ^ (n + 1) * e x)) = _
    rw [integral_add in02 in1, integral_add in0 in2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    rfl
  rw [hsplit] at hzero
  linear_combination -hzero / 2

private lemma gaussMoment_even_polys (ξ : ℝ) :
    let s : ℂ := ((ξ : ℂ) ^ 2 / 4)
    let g := gaussMoment 0 ξ
    gaussMoment 2 ξ = ((1 / 2 : ℂ) - s) * g ∧
    gaussMoment 4 ξ = ((3 / 4 : ℂ) - 3 * s + s ^ 2) * g ∧
    gaussMoment 6 ξ = ((15 / 8 : ℂ) - (45 / 4 : ℂ) * s + (15 / 2 : ℂ) * s ^ 2 - s ^ 3) * g ∧
    gaussMoment 8 ξ = ((105 / 16 : ℂ) - (105 / 2 : ℂ) * s + (105 / 2 : ℂ) * s ^ 2 -
      14 * s ^ 3 + s ^ 4) * g ∧
    gaussMoment 10 ξ = ((945 / 32 : ℂ) - (4725 / 16 : ℂ) * s + (1575 / 4 : ℂ) * s ^ 2 -
      (315 / 2 : ℂ) * s ^ 3 + (45 / 2 : ℂ) * s ^ 4 - s ^ 5) * g := by
  dsimp only
  have h1 := gaussMoment_one ξ
  have h2 := gaussMoment_succ 0 ξ
  have h3 := gaussMoment_succ 1 ξ
  have h4 := gaussMoment_succ 2 ξ
  have h5 := gaussMoment_succ 3 ξ
  have h6 := gaussMoment_succ 4 ξ
  have h7 := gaussMoment_succ 5 ξ
  have h8 := gaussMoment_succ 6 ξ
  have h9 := gaussMoment_succ 7 ξ
  have h10 := gaussMoment_succ 8 ξ
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hm2 : gaussMoment 2 ξ = ((1 / 2 : ℂ) - (ξ : ℂ) ^ 2 / 4) * gaussMoment 0 ξ := by
    rw [h2, h1]; push_cast; linear_combination ((ξ : ℂ) ^ 2 / 4 * gaussMoment 0 ξ) * hI2
  have hm3 : gaussMoment 3 ξ = (Complex.I * (ξ : ℂ) / 2) * ((3 / 2 : ℂ) - (ξ : ℂ) ^ 2 / 4) * gaussMoment 0 ξ := by
    rw [h3, hm2, h1]; push_cast; ring
  have hm4 : gaussMoment 4 ξ = ((3 / 4 : ℂ) - 3 * ((ξ : ℂ) ^ 2 / 4) + ((ξ : ℂ) ^ 2 / 4) ^ 2) * gaussMoment 0 ξ := by
    rw [h4, hm3, hm2]; push_cast
    linear_combination (((3 / 2 : ℂ) * ((ξ : ℂ) ^ 2 / 4) - ((ξ : ℂ) ^ 2 / 4) ^ 2) * gaussMoment 0 ξ) * hI2
  have hm5 : gaussMoment 5 ξ = (Complex.I * (ξ : ℂ) / 2) *
      ((15 / 4 : ℂ) - 5 * ((ξ : ℂ) ^ 2 / 4) + ((ξ : ℂ) ^ 2 / 4) ^ 2) * gaussMoment 0 ξ := by
    rw [h5, hm4, hm3]; push_cast; ring
  have hm6 : gaussMoment 6 ξ = ((15 / 8 : ℂ) - (45 / 4 : ℂ) * ((ξ : ℂ) ^ 2 / 4) +
      (15 / 2 : ℂ) * ((ξ : ℂ) ^ 2 / 4) ^ 2 - ((ξ : ℂ) ^ 2 / 4) ^ 3) * gaussMoment 0 ξ := by
    rw [h6, hm5, hm4]; push_cast
    linear_combination (((15 / 4 : ℂ) * ((ξ : ℂ) ^ 2 / 4) - 5 * ((ξ : ℂ) ^ 2 / 4) ^ 2 +
      ((ξ : ℂ) ^ 2 / 4) ^ 3) * gaussMoment 0 ξ) * hI2
  have hm7 : gaussMoment 7 ξ = (Complex.I * (ξ : ℂ) / 2) *
      ((105 / 8 : ℂ) - (105 / 4 : ℂ) * ((ξ : ℂ) ^ 2 / 4) + (21 / 2 : ℂ) * ((ξ : ℂ) ^ 2 / 4) ^ 2 -
        ((ξ : ℂ) ^ 2 / 4) ^ 3) * gaussMoment 0 ξ := by
    rw [h7, hm6, hm5]; push_cast; ring
  have hm8 : gaussMoment 8 ξ = ((105 / 16 : ℂ) - (105 / 2 : ℂ) * ((ξ : ℂ) ^ 2 / 4) +
      (105 / 2 : ℂ) * ((ξ : ℂ) ^ 2 / 4) ^ 2 - 14 * ((ξ : ℂ) ^ 2 / 4) ^ 3 +
      ((ξ : ℂ) ^ 2 / 4) ^ 4) * gaussMoment 0 ξ := by
    rw [h8, hm7, hm6]; push_cast
    linear_combination (((105 / 8 : ℂ) * ((ξ : ℂ) ^ 2 / 4) - (105 / 4 : ℂ) * ((ξ : ℂ) ^ 2 / 4) ^ 2 +
      (21 / 2 : ℂ) * ((ξ : ℂ) ^ 2 / 4) ^ 3 - ((ξ : ℂ) ^ 2 / 4) ^ 4) * gaussMoment 0 ξ) * hI2
  have hm9 : gaussMoment 9 ξ = (Complex.I * (ξ : ℂ) / 2) *
      ((945 / 16 : ℂ) - (315 / 2 : ℂ) * ((ξ : ℂ) ^ 2 / 4) + (189 / 2 : ℂ) * ((ξ : ℂ) ^ 2 / 4) ^ 2 -
        18 * ((ξ : ℂ) ^ 2 / 4) ^ 3 + ((ξ : ℂ) ^ 2 / 4) ^ 4) * gaussMoment 0 ξ := by
    rw [h9, hm8, hm7]; push_cast; ring
  have hm10 : gaussMoment 10 ξ = ((945 / 32 : ℂ) - (4725 / 16 : ℂ) * ((ξ : ℂ) ^ 2 / 4) +
      (1575 / 4 : ℂ) * ((ξ : ℂ) ^ 2 / 4) ^ 2 - (315 / 2 : ℂ) * ((ξ : ℂ) ^ 2 / 4) ^ 3 +
      (45 / 2 : ℂ) * ((ξ : ℂ) ^ 2 / 4) ^ 4 - ((ξ : ℂ) ^ 2 / 4) ^ 5) * gaussMoment 0 ξ := by
    rw [h10, hm9, hm8]; push_cast
    linear_combination (((945 / 16 : ℂ) * ((ξ : ℂ) ^ 2 / 4) - (315 / 2 : ℂ) * ((ξ : ℂ) ^ 2 / 4) ^ 2 +
      (189 / 2 : ℂ) * ((ξ : ℂ) ^ 2 / 4) ^ 3 - 18 * ((ξ : ℂ) ^ 2 / 4) ^ 4 +
      ((ξ : ℂ) ^ 2 / 4) ^ 5) * gaussMoment 0 ξ) * hI2
  exact ⟨hm2, hm4, hm6, hm8, hm10⟩

lemma integrable_r : Integrable r := by
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  let c : ℝ := Real.sqrt 5 / beta
  have hc : c ≠ 0 := (div_pos h5 beta_pos).ne'
  have hbase : Integrable (fun x : ℝ => P (x ^ 2) * Real.exp (-x ^ 2)) := by
    have hrew : (fun x : ℝ => P (x ^ 2) * Real.exp (-x ^ 2)) =
        fun x : ℝ =>
          (127879 / 160000 : ℝ) * (x ^ 0 * Real.exp (-x ^ 2)) +
          (238061 / 800000 : ℝ) * (x ^ 2 * Real.exp (-x ^ 2)) +
          (31083 / 200000 : ℝ) * (x ^ 4 * Real.exp (-x ^ 2)) +
          (-1483 / 100000 : ℝ) * (x ^ 6 * Real.exp (-x ^ 2)) +
          (939 / 100000 : ℝ) * (x ^ 8 * Real.exp (-x ^ 2)) +
          (-163 / 50000 : ℝ) * (x ^ 10 * Real.exp (-x ^ 2)) := by
      ext x; unfold P; ring
    rw [hrew]
    exact (((((integrable_pow_mul_exp_neg_sq 0).const_mul _).add
      ((integrable_pow_mul_exp_neg_sq 2).const_mul _)).add
      ((integrable_pow_mul_exp_neg_sq 4).const_mul _)).add
      ((integrable_pow_mul_exp_neg_sq 6).const_mul _)).add
      ((integrable_pow_mul_exp_neg_sq 8).const_mul _) |>.add
      ((integrable_pow_mul_exp_neg_sq 10).const_mul _)
  have hcomp := hbase.comp_mul_left' hc
  convert hcomp using 1
  ext α
  have hsq : (c * α) ^ 2 = 5 * (α / beta) ^ 2 := by
    dsimp [c]
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    ring
  simp only [r, rBase, hsq]
  congr 2
  ring

/-- Exact Fourier transform of r at frequency u. -/
theorem integral_r_mul_cexp (u : ℝ) :
    (∫ α : ℝ, (r α : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * u : ℂ) * (α : ℂ))) =
      (rHat u : ℂ) := by
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  let c : ℝ := Real.sqrt 5 / beta
  have hc_pos : 0 < c := div_pos h5 beta_pos
  let ξ : ℝ := 2 * Real.pi * u / c
  have hch :
      (∫ α : ℝ, (r α : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * u : ℂ) * (α : ℂ))) =
      (c⁻¹ : ℝ) • ∫ x : ℝ, (P (x ^ 2) : ℂ) *
        Complex.exp (-(x : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (x : ℂ)) := by
    have hcomp := Measure.integral_comp_mul_left
      (g := fun x : ℝ => (P (x ^ 2) : ℂ) *
        Complex.exp (-(x : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (x : ℂ))) c
    rw [abs_of_pos (inv_pos.mpr hc_pos)] at hcomp
    rw [← hcomp]
    apply integral_congr_ae
    filter_upwards with α
    have hsq : (c * α) ^ 2 = 5 * (α / beta) ^ 2 := by
      dsimp [c]
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      ring
    have h2 : (ξ : ℂ) * (c : ℂ) = (2 * Real.pi * u : ℂ) := by
      dsimp [ξ]
      have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      push_cast
      field_simp [hcne]
    simp only [r, rBase, Complex.ofReal_mul, Complex.ofReal_exp, ← hsq]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    have hneg : ((-5 * (α / beta) ^ 2 : ℝ) : ℂ) = -((c * α : ℂ) ^ 2) := by
      have : -5 * (α / beta) ^ 2 = -(c * α) ^ 2 := by linarith
      exact_mod_cast this
    rw [← Complex.ofReal_mul, hneg]
    linear_combination -(Complex.I * (α : ℂ)) * h2
  rw [hch]
  have hpoly :
      (∫ x : ℝ, (P (x ^ 2) : ℂ) * Complex.exp (-(x : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (x : ℂ))) =
        (127879 / 160000 : ℂ) * gaussMoment 0 ξ +
        (238061 / 800000 : ℂ) * gaussMoment 2 ξ +
        (31083 / 200000 : ℂ) * gaussMoment 4 ξ +
        (-1483 / 100000 : ℂ) * gaussMoment 6 ξ +
        (939 / 100000 : ℂ) * gaussMoment 8 ξ +
        (-163 / 50000 : ℂ) * gaussMoment 10 ξ := by
    let e : ℝ → ℂ := fun x => Complex.exp (-(x : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * (x : ℂ))
    have heq : (fun x : ℝ => (P (x ^ 2) : ℂ) * e x) =
        fun x : ℝ =>
          (127879 / 160000 : ℂ) * ((x : ℂ) ^ 0 * e x) +
          (238061 / 800000 : ℂ) * ((x : ℂ) ^ 2 * e x) +
          (31083 / 200000 : ℂ) * ((x : ℂ) ^ 4 * e x) +
          (-1483 / 100000 : ℂ) * ((x : ℂ) ^ 6 * e x) +
          (939 / 100000 : ℂ) * ((x : ℂ) ^ 8 * e x) +
          (-163 / 50000 : ℂ) * ((x : ℂ) ^ 10 * e x) := by
      ext x; unfold P; push_cast; ring
    have i0 : Integrable (fun x : ℝ => (127879 / 160000 : ℂ) * ((x : ℂ) ^ 0 * e x)) :=
      (integrable_cpow_mul_cexp_gauss 0 ξ).const_mul _
    have i2 : Integrable (fun x : ℝ => (238061 / 800000 : ℂ) * ((x : ℂ) ^ 2 * e x)) :=
      (integrable_cpow_mul_cexp_gauss 2 ξ).const_mul _
    have i4 : Integrable (fun x : ℝ => (31083 / 200000 : ℂ) * ((x : ℂ) ^ 4 * e x)) :=
      (integrable_cpow_mul_cexp_gauss 4 ξ).const_mul _
    have i6 : Integrable (fun x : ℝ => (-1483 / 100000 : ℂ) * ((x : ℂ) ^ 6 * e x)) :=
      (integrable_cpow_mul_cexp_gauss 6 ξ).const_mul _
    have i8 : Integrable (fun x : ℝ => (939 / 100000 : ℂ) * ((x : ℂ) ^ 8 * e x)) :=
      (integrable_cpow_mul_cexp_gauss 8 ξ).const_mul _
    have i10 : Integrable (fun x : ℝ => (-163 / 50000 : ℂ) * ((x : ℂ) ^ 10 * e x)) :=
      (integrable_cpow_mul_cexp_gauss 10 ξ).const_mul _
    have i02 : Integrable (fun x : ℝ => (127879 / 160000 : ℂ) * ((x : ℂ) ^ 0 * e x) +
        (238061 / 800000 : ℂ) * ((x : ℂ) ^ 2 * e x)) := i0.add i2
    have i04 : Integrable (fun x : ℝ => (127879 / 160000 : ℂ) * ((x : ℂ) ^ 0 * e x) +
        (238061 / 800000 : ℂ) * ((x : ℂ) ^ 2 * e x) +
        (31083 / 200000 : ℂ) * ((x : ℂ) ^ 4 * e x)) := i02.add i4
    have i06 : Integrable (fun x : ℝ => (127879 / 160000 : ℂ) * ((x : ℂ) ^ 0 * e x) +
        (238061 / 800000 : ℂ) * ((x : ℂ) ^ 2 * e x) +
        (31083 / 200000 : ℂ) * ((x : ℂ) ^ 4 * e x) +
        (-1483 / 100000 : ℂ) * ((x : ℂ) ^ 6 * e x)) := i04.add i6
    have i08 : Integrable (fun x : ℝ => (127879 / 160000 : ℂ) * ((x : ℂ) ^ 0 * e x) +
        (238061 / 800000 : ℂ) * ((x : ℂ) ^ 2 * e x) +
        (31083 / 200000 : ℂ) * ((x : ℂ) ^ 4 * e x) +
        (-1483 / 100000 : ℂ) * ((x : ℂ) ^ 6 * e x) +
        (939 / 100000 : ℂ) * ((x : ℂ) ^ 8 * e x)) := i06.add i8
    change ∫ x : ℝ, (P (x ^ 2) : ℂ) * e x = _
    rw [heq]
    rw [integral_add i08 i10, integral_add i06 i8, integral_add i04 i6,
      integral_add i02 i4, integral_add i0 i2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul]
    rfl
  rw [hpoly]
  obtain ⟨hm2, hm4, hm6, hm8, hm10⟩ := gaussMoment_even_polys ξ
  rw [hm2, hm4, hm6, hm8, hm10, gaussMoment_zero]
  set sR : ℝ := Real.pi ^ 2 * (beta * u) ^ 2 / 5 with hsR_def
  have hs_eq : (ξ ^ 2 / 4 : ℝ) = sR := by
    dsimp [ξ, c, sR]
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    field_simp [beta_pos.ne']
    ring
  have hs_eqC : ((ξ : ℂ) ^ 2 / 4) = (sR : ℂ) := by exact_mod_cast hs_eq
  have hc_inv : (c⁻¹ : ℂ) * (Real.sqrt Real.pi : ℂ) = (beta : ℂ) * (Real.sqrt (Real.pi / 5) : ℂ) := by
    have hreal : c⁻¹ * Real.sqrt Real.pi = beta * Real.sqrt (Real.pi / 5) := by
      dsimp [c]
      rw [inv_div, Real.sqrt_div Real.pi_pos.le]
      ring
    exact_mod_cast hreal
  have hexp_eq : Complex.exp (-((sR : ℂ))) = (Real.exp (-Real.pi ^ 2 * (beta * u) ^ 2 / 5) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    congr 2
    rw [hsR_def]
    ring
  rw [Complex.real_smul, Complex.ofReal_inv, hs_eqC, hexp_eq]
  unfold rHat
  rw [← hsR_def]
  unfold Q
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination
    (((1603419 / 1600000 : ℂ) - (3181 / 25000 : ℂ) * (sR : ℂ) - (37323 / 50000 : ℂ) * (sR : ℂ) ^ 2 +
      (19841 / 50000 : ℂ) * (sR : ℂ) ^ 3 - (1599 / 25000 : ℂ) * (sR : ℂ) ^ 4 +
      (163 / 50000 : ℂ) * (sR : ℂ) ^ 5) *
      (Real.exp (-Real.pi ^ 2 * (beta * u) ^ 2 / 5) : ℂ)) * hc_inv

/-! ### Exact first moment on [0, beta] and strict beat over Montgomery-Taylor -/

private def G (u : ℝ) : ℝ :=
  (115283 / 100000 : ℝ) + (282869 / 800000 : ℝ) * u + (5601 / 200000 : ℝ) * u ^ 2 -
    (4247 / 100000 : ℝ) * u ^ 3 - (691 / 100000 : ℝ) * u ^ 4 - (163 / 50000 : ℝ) * u ^ 5

lemma two_mul_integral_alpha_mul_r :
    2 * (∫ α in (0 : ℝ)..beta, α * r α) =
      (beta ^ 2 / 5) * ((115283 / 100000 : ℝ) + (12955291 / 800000 : ℝ) * Real.exp (-5)) := by
  let F : ℝ → ℝ := fun α => -(beta ^ 2 / 10) * G (5 * (α / beta) ^ 2) * Real.exp (-5 * (α / beta) ^ 2)
  have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) beta, HasDerivAt F (α * r α) α := by
    intro α _
    let u : ℝ → ℝ := fun x => 5 * (x / beta) ^ 2
    have hu : HasDerivAt u (10 * α / beta ^ 2) α := by
      have h1 : HasDerivAt (fun x : ℝ => x / beta) (1 / beta) α := (hasDerivAt_id α).div_const beta
      have h2 := (h1.pow 2).const_mul (5 : ℝ)
      refine h2.congr_deriv ?_
      have hb : beta ≠ 0 := beta_pos.ne'
      change 5 * ((2 : ℝ) * (α / beta) ^ 1 * (1 / beta)) = 10 * α / beta ^ 2
      rw [pow_one]
      field_simp [hb]
      ring
    have hG : HasDerivAt G
        ((282869 / 800000 : ℝ) + (5601 / 100000 : ℝ) * (u α) - (12741 / 100000 : ℝ) * (u α) ^ 2 -
          (691 / 25000 : ℝ) * (u α) ^ 3 - (163 / 10000 : ℝ) * (u α) ^ 4) (u α) := by
      unfold G
      have hi := hasDerivAt_id (u α)
      have hsum := (((((hasDerivAt_const (u α) (115283 / 100000 : ℝ)).add
        (hi.const_mul (282869 / 800000 : ℝ))).add
        ((hi.pow 2).const_mul (5601 / 200000 : ℝ))).sub
        ((hi.pow 3).const_mul (4247 / 100000 : ℝ))).sub
        ((hi.pow 4).const_mul (691 / 100000 : ℝ))).sub
        ((hi.pow 5).const_mul (163 / 50000 : ℝ))
      exact hsum.congr_deriv (by simp only [id_eq]; ring)
    have hGu := hG.comp α hu
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-5 * (x / beta) ^ 2))
        (Real.exp (-5 * (α / beta) ^ 2) * (-(10 * α / beta ^ 2))) α := by
      have hneg : HasDerivAt (fun x : ℝ => -5 * (x / beta) ^ 2) (-(10 * α / beta ^ 2)) α := by
        convert hu.neg using 1
        ext x; dsimp [u]; ring
      exact hneg.exp
    have hF : HasDerivAt F (α * r α) α := ((hGu.const_mul (-(beta ^ 2 / 10))).mul hexp).congr_deriv (by
      have hrel :
          ((282869 / 800000 : ℝ) + (5601 / 100000 : ℝ) * (u α) - (12741 / 100000 : ℝ) * (u α) ^ 2 -
            (691 / 25000 : ℝ) * (u α) ^ 3 - (163 / 10000 : ℝ) * (u α) ^ 4) - G (u α) = -P (u α) := by
        unfold G P; ring
      have hbne : beta ≠ 0 := beta_pos.ne'
      have hfact : -(beta ^ 2 / 10) * (10 * α / beta ^ 2) = -α := by
        field_simp [hbne]
      have htarget : α * r α = α * (P (u α) * Real.exp (-5 * (α / beta) ^ 2)) := rfl
      rw [htarget]
      change -(beta ^ 2 / 10) *
          (((282869 / 800000 : ℝ) + (5601 / 100000 : ℝ) * u α - (12741 / 100000 : ℝ) * u α ^ 2 -
            (691 / 25000 : ℝ) * u α ^ 3 - (163 / 10000 : ℝ) * u α ^ 4) * (10 * α / beta ^ 2)) *
          Real.exp (-5 * (α / beta) ^ 2) +
        -(beta ^ 2 / 10) * G (u α) * (Real.exp (-5 * (α / beta) ^ 2) * -(10 * α / beta ^ 2)) = _
      calc
        _ = (-(beta ^ 2 / 10) * (10 * α / beta ^ 2)) *
            ((((282869 / 800000 : ℝ) + (5601 / 100000 : ℝ) * u α -
              (12741 / 100000 : ℝ) * u α ^ 2 - (691 / 25000 : ℝ) * u α ^ 3 -
              (163 / 10000 : ℝ) * u α ^ 4) - G (u α)) * Real.exp (-5 * (α / beta) ^ 2)) := by ring
        _ = (-α) * ((-P (u α)) * Real.exp (-5 * (α / beta) ^ 2)) := by rw [hfact, hrel]
        _ = α * (P (u α) * Real.exp (-5 * (α / beta) ^ 2)) := by ring)
    exact hF
  have hint : IntervalIntegrable (fun α => α * r α) volume 0 beta :=
    (continuous_id.mul r_continuous).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [div_self beta_pos.ne', one_pow, mul_one, zero_div, zero_pow (by norm_num), mul_zero,
    mul_zero, Real.exp_zero, mul_one, mul_one]
  unfold G
  ring

/-- Taylor lower bound for cos and upper bound for sin on [0, infinity). -/
private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht => by
    have := Real.sin_le ht
    linarith
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := by
    intro t ht
    let f : ℝ → ℝ := fun y => Real.cos y - (1 - y ^ 2 / 2)
    have hm : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_cos.sub (by fun_prop)).continuousOn
      · exact (Real.differentiable_cos.sub (by fun_prop)).differentiableOn
      · intro y hy
        have hy0 : 0 ≤ y := le_of_lt (by simpa using hy)
        have hd : HasDerivAt f (y - Real.sin y) y := by
          have := (Real.hasDerivAt_cos y).sub ((hasDerivAt_const y (1 : ℝ)).sub
            (((hasDerivAt_id y).pow 2).div_const 2))
          exact this.congr_deriv (by simp only [id_eq]; ring)
        rw [hd.deriv]
        exact h1 y hy0
    have h0t := hm Set.self_mem_Ici ht ht
    simp only [f, Real.cos_zero] at h0t
    linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := by
    intro t ht
    let f : ℝ → ℝ := fun y => Real.sin y - (y - y ^ 3 / 6)
    have hm : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_sin.sub (by fun_prop)).continuousOn
      · exact (Real.differentiable_sin.sub (by fun_prop)).differentiableOn
      · intro y hy
        have hy0 : 0 ≤ y := le_of_lt (by simpa using hy)
        have hd : HasDerivAt f (Real.cos y - (1 - y ^ 2 / 2)) y := by
          have := (Real.hasDerivAt_sin y).sub ((hasDerivAt_id y).sub
            (((hasDerivAt_id y).pow 3).div_const 6))
          exact this.congr_deriv (by simp only [id_eq]; ring)
        rw [hd.deriv]
        exact h2 y hy0
    have h0t := hm Set.self_mem_Ici ht ht
    simp only [f, Real.sin_zero] at h0t
    linarith
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := by
    intro t ht
    let f : ℝ → ℝ := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y
    have hm : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((by fun_prop : Continuous fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24).sub
          Real.continuous_cos).continuousOn
      · exact ((by fun_prop : Differentiable ℝ fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24).sub
          Real.differentiable_cos).differentiableOn
      · intro y hy
        have hy0 : 0 ≤ y := le_of_lt (by simpa using hy)
        have hd : HasDerivAt f (Real.sin y - (y - y ^ 3 / 6)) y := by
          have := (((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).pow 2).div_const 2)).add
            (((hasDerivAt_id y).pow 4).div_const 24)).sub (Real.hasDerivAt_cos y)
          exact this.congr_deriv (by simp only [id_eq]; ring)
        rw [hd.deriv]
        exact h3 y hy0
    have h0t := hm Set.self_mem_Ici ht ht
    simp only [f, Real.cos_zero] at h0t
    linarith
  let f : ℝ → ℝ := fun y => (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((by fun_prop : Continuous fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120).sub
        Real.continuous_sin).continuousOn
    · exact ((by fun_prop : Differentiable ℝ fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120).sub
        Real.differentiable_sin).differentiableOn
    · intro y hy
      have hy0 : 0 ≤ y := le_of_lt (by simpa using hy)
      have hd : HasDerivAt f ((1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y) y := by
        have := (((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 3).div_const 6)).add
          (((hasDerivAt_id y).pow 5).div_const 120)).sub (Real.hasDerivAt_sin y)
        exact this.congr_deriv (by simp only [id_eq]; ring)
      rw [hd.deriv]
      exact h4 y hy0
  have h0x := hm Set.self_mem_Ici hx hx
  simp only [f, Real.sin_zero] at h0x
  linarith

private lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun y => Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_cos.sub (by fun_prop)).continuousOn
    · exact (Real.differentiable_cos.sub (by fun_prop)).differentiableOn
    · intro y hy
      have hy0 : 0 ≤ y := le_of_lt (by simpa using hy)
      have hd : HasDerivAt f ((y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y) y := by
        have := (Real.hasDerivAt_cos y).sub
          ((((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).pow 2).div_const 2)).add
            (((hasDerivAt_id y).pow 4).div_const 24)).sub
            (((hasDerivAt_id y).pow 6).div_const 720))
        exact this.congr_deriv (by simp only [id_eq]; ring)
      rw [hd.deriv]
      linarith [sin_le_taylor5 hy0]
  have h0x := hm Set.self_mem_Ici hx hx
  simp only [f, Real.cos_zero] at h0x
  linarith

/-- Strict numerical improvement over the Montgomery-Taylor constant C⁻¹. -/
theorem kernel_ratio_lt_MT :
    let a := Real.tan (1 / Real.sqrt 2)
    let C := Real.sqrt 2 * a / (1 + a / Real.sqrt 2)
    (r 0 + 2 * ∫ α in (0 : ℝ)..beta, α * r α) / rHat 0 < (1326 / 1000 : ℝ) ∧
    (1326 / 1000 : ℝ) < C⁻¹ := by
  dsimp only
  have hsqrt2_lo : (1.41421 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt2_hi : Real.sqrt 2 < (1.41422 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · have hexp5 : Real.exp (-5) < (675 / 100000 : ℝ) := by
      have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he5 : (148.3 : ℝ) < Real.exp 5 := by
        have hpow : (2.718 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow ⊢
        linarith
      rw [Real.exp_neg]
      rw [inv_lt_comm₀ (Real.exp_pos 5) (by norm_num)]
      linarith
    have hsqrt_pi5 : (7926 / 10000 : ℝ) < Real.sqrt (Real.pi / 5) := by
      rw [Real.lt_sqrt (by norm_num)]
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      linarith
    have hr0 : r 0 = 127879 / 160000 := by
      simp [r, rBase, P]
    rw [hr0, two_mul_integral_alpha_mul_r, rHat_zero, div_lt_iff₀ (by
      have hb : 0 < beta := beta_pos
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity)]
    unfold beta
    nlinarith
  · set x : ℝ := 1 / Real.sqrt 2 with hx_def
    have hx_pos : 0 < x := by positivity
    have hx_hi : x < (70711 / 100000 : ℝ) := by
      rw [hx_def, div_lt_iff₀ hsqrt2_pos]
      nlinarith
    have hx_lo : (70710 / 100000 : ℝ) < x := by
      rw [hx_def, lt_div_iff₀ hsqrt2_pos]
      nlinarith
    have hsin : Real.sin x < (6497 / 10000 : ℝ) := by
      have ht := sin_le_taylor5 hx_pos.le
      have hx3 : (70710 / 100000 : ℝ) ^ 3 < x ^ 3 := pow_lt_pow_left₀ hx_lo (by norm_num) (by norm_num)
      have hx5 : x ^ 5 < (70711 / 100000 : ℝ) ^ 5 := pow_lt_pow_left₀ hx_hi hx_pos.le (by norm_num)
      linarith
    have hcos : (7602 / 10000 : ℝ) < Real.cos x := by
      have ht := cos_ge_taylor6 hx_pos.le
      have hx2 : x ^ 2 < (70711 / 100000 : ℝ) ^ 2 := pow_lt_pow_left₀ hx_hi hx_pos.le (by norm_num)
      have hx4 : (70710 / 100000 : ℝ) ^ 4 < x ^ 4 := pow_lt_pow_left₀ hx_lo (by norm_num) (by norm_num)
      have hx6 : x ^ 6 < (70711 / 100000 : ℝ) ^ 6 := pow_lt_pow_left₀ hx_hi hx_pos.le (by norm_num)
      linarith
    have hcos_pos : 0 < Real.cos x := by linarith
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [Real.pi_gt_three])
    have htan_pos : 0 < Real.tan x := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
    have htan_hi : Real.tan x < (855 / 1000 : ℝ) := by
      rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hcos_pos]
      nlinarith
    have hCinv : (Real.sqrt 2 * Real.tan x / (1 + Real.tan x / Real.sqrt 2))⁻¹ =
        (1 + Real.tan x / Real.sqrt 2) / (Real.sqrt 2 * Real.tan x) := inv_div _ _
    rw [hCinv, lt_div_iff₀ (mul_pos hsqrt2_pos htan_pos)]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hdiv : Real.tan x / Real.sqrt 2 = Real.tan x * Real.sqrt 2 / 2 := by
      rw [div_eq_div_iff hsqrt2_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      nlinarith [hsq2]
    rw [hdiv]
    nlinarith

end Conjectures.PaperProblems.PrimitiveLLineSimpleGain.Kernel
