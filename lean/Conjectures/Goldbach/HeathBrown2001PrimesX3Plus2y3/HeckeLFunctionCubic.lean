import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.WeberIdealCount

/-!
# Hecke Grossencharacters and Hecke L-Functions for `K = Q(2^(1/3))`

This module constructs the Hecke Grossencharacters `ν_{(j, k)}` (Heath-Brown 2001, Section 9)
and their L-functions `L(s, ν_{(j, k)})` on `K = Q(2^(1/3))`:
1. **Hecke Grossencharacters (`grossenchar`)**:
   - Unimodular (`norm_grossenchar`), completely multiplicative (`grossenchar_mul`),
     unit-invariant (`grossenchar_neg`, `grossenchar_mul_fundUnit`, `grossenchar_of_associated`),
     conjugation and additivity in `(j, k)`.
2. **Ideal Norm Counts and Hecke L-Series (`idealNormCount`, `idealCoeff`, `heckeL`)**:
   - Exact link to `idealCount` from `WeberIdealCount.lean`,
   - Absolute convergence on `{Re(s) > 1}` (`summable_heckeL`),
   - Holomorphicity on `{Re(s) > 1}` (`differentiableOn_heckeL`),
   - Analytic continuation of `ζ_K(s) - γ_0 / (s - 1)` to `{Re(s) > 2/3}` via `weber_ideal_count`,
   - De la Vallee Poussin 3-4-1 trigonometric inequality (`three_four_one_trig`).
-/

namespace HeathBrown2001

noncomputable section

/-! ### 1. Hecke Grossencharacters `ν_{(j, k)}` on `K = Q(2^(1/3))` -/

/-- Argument of `sigma1 CubicInt.fundUnit` in `(-π, π]`. -/
def phi0 : ℝ := Complex.arg (sigma1 CubicInt.fundUnit)

lemma sigma1NormSq_fundUnit_eq : sigma1NormSq CubicInt.fundUnit = eps0⁻¹ := by
  have h1 := sigma1NormSq_fundUnitZPow 1
  have hfu : fundUnitZPow 1 = CubicInt.fundUnit := by unfold fundUnitZPow; simp
  rw [hfu, zpow_neg_one] at h1
  exact h1

/-- Fundamental unit `sigma1` has nonzero norm. -/
lemma sigma1_fundUnit_ne_zero : sigma1 CubicInt.fundUnit ≠ 0 := by
  intro h
  have hnsq := sigma1NormSq_fundUnit_eq
  unfold sigma1NormSq at hnsq
  rw [h, map_zero] at hnsq
  have hpos : 0 < eps0⁻¹ := inv_pos.mpr eps0_pos
  linarith

/-- Polar form of `sigma1 CubicInt.fundUnit / ‖sigma1 CubicInt.fundUnit‖`. -/
lemma sigma1_fundUnit_div_norm :
    sigma1 CubicInt.fundUnit / (‖sigma1 CubicInt.fundUnit‖ : ℂ) =
      Complex.exp ((phi0 : ℂ) * Complex.I) := by
  have hne : (‖sigma1 CubicInt.fundUnit‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr sigma1_fundUnit_ne_zero)
  rw [div_eq_iff hne]
  have hpol := Complex.norm_mul_exp_arg_mul_I (sigma1 CubicInt.fundUnit)
  dsimp only [phi0]
  rw [mul_comm]
  exact hpol.symm

/-- Nonzero elements of `CubicInt` have nonzero `sigma1`. -/
lemma sigma1_ne_zero_of_ne_zero {z : CubicInt} (hz : z ≠ 0) : sigma1 z ≠ 0 := by
  intro h
  have hpos := sigma1NormSq_pos_of_ne_zero hz
  unfold sigma1NormSq at hpos
  rw [h, map_zero] at hpos
  linarith

/-- Nonzero elements of `CubicInt` have nonzero `sigmaReal`. -/
lemma sigma0_ne_zero_of_ne_zero {z : CubicInt} (hz : z ≠ 0) : sigmaReal z ≠ 0 :=
  mt (sigma0_eq_zero_iff z).mp hz

/-- **Hecke Grossencharacter `ν_{(j, k)}`** on `Z[2^(1/3)]` (Heath-Brown 2001, Section 9):
    for `z ≠ 0`,
      `ν_{(j, k)}(z) = (sgn(σ0 z) * σ1(z) / |σ1(z)|)^k *
        exp(I * (2π j - k φ0) / (3 log ε0) * log(σ0(z)^2 / |σ1(z)|^2))`. -/
def grossenchar (j k : ℤ) (z : CubicInt) : ℂ :=
  if z = 0 then 0
  else
    (((if 0 < sigmaReal z then (1 : ℂ) else -1) * (sigma1 z / (‖sigma1 z‖ : ℂ))) ^ k) *
      Complex.exp (Complex.I *
        (((2 * Real.pi * (j : ℝ) - (k : ℝ) * phi0) / (3 * Real.log eps0) : ℝ) : ℂ) *
        ((Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z) : ℝ) : ℂ))

@[simp] lemma grossenchar_zero (j k : ℤ) : grossenchar j k 0 = 0 := by
  unfold grossenchar; simp

lemma grossenchar_one (j k : ℤ) : grossenchar j k 1 = 1 := by
  unfold grossenchar
  have h1 : (1 : CubicInt) ≠ 0 := one_ne_zero
  simp only [h1, ↓reduceIte, map_one]
  have hpos : (0 : ℝ) < 1 := one_pos
  simp only [hpos, ↓reduceIte, norm_one, Complex.ofReal_one, div_one, one_mul, one_zpow]
  have hnsq : sigma1NormSq 1 = 1 := by unfold sigma1NormSq; simp
  rw [hnsq, one_pow, div_one, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

lemma grossenchar_trivial (z : CubicInt) :
    grossenchar 0 0 z = if z = 0 then 0 else 1 := by
  unfold grossenchar
  by_cases hz : z = 0
  · simp [hz]
  · simp [hz]

/-- Every Hecke Grossencharacter is unimodular on nonzero elements. -/
lemma norm_grossenchar (j k : ℤ) {z : CubicInt} (hz : z ≠ 0) :
    ‖grossenchar j k z‖ = 1 := by
  unfold grossenchar
  simp only [hz, ↓reduceIte, norm_mul, norm_zpow]
  have hsgn : ‖(if 0 < sigmaReal z then (1 : ℂ) else -1)‖ = 1 := by
    split_ifs <;> simp
  have hunit : ‖sigma1 z / (‖sigma1 z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr (sigma1_ne_zero_of_ne_zero hz))]
  have hexp : ‖Complex.exp (Complex.I *
      (((2 * Real.pi * (j : ℝ) - (k : ℝ) * phi0) / (3 * Real.log eps0) : ℝ) : ℂ) *
      ((Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z) : ℝ) : ℂ))‖ = 1 := by
    have harg : Complex.I *
        (((2 * Real.pi * (j : ℝ) - (k : ℝ) * phi0) / (3 * Real.log eps0) : ℝ) : ℂ) *
        ((Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z) : ℝ) : ℂ) =
        ((((2 * Real.pi * (j : ℝ) - (k : ℝ) * phi0) / (3 * Real.log eps0) *
          Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hsgn, hunit, one_mul, one_zpow, hexp, mul_one]

/-- Every Hecke Grossencharacter is completely multiplicative. -/
theorem grossenchar_mul (j k : ℤ) (x y : CubicInt) :
    grossenchar j k (x * y) = grossenchar j k x * grossenchar j k y := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  unfold grossenchar
  simp only [hx, hy, hxy, ↓reduceIte]
  have hsgn_mul : (if 0 < sigmaReal (x * y) then (1 : ℂ) else -1) =
      (if 0 < sigmaReal x then (1 : ℂ) else -1) * (if 0 < sigmaReal y then (1 : ℂ) else -1) := by
    rw [map_mul]
    have hxne : sigmaReal x ≠ 0 := sigma0_ne_zero_of_ne_zero hx
    have hyne : sigmaReal y ≠ 0 := sigma0_ne_zero_of_ne_zero hy
    by_cases hxp : 0 < sigmaReal x <;> by_cases hyp : 0 < sigmaReal y
    · have hpos : 0 < sigmaReal x * sigmaReal y := mul_pos hxp hyp
      simp only [hxp, hyp, hpos, ↓reduceIte, mul_one]
    · have hyn : sigmaReal y < 0 := lt_of_le_of_ne (not_lt.mp hyp) hyne
      have hneg : ¬ 0 < sigmaReal x * sigmaReal y := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hxp.le hyn.le)
      simp only [hxp, hyp, hneg, ↓reduceIte, one_mul]
    · have hxn : sigmaReal x < 0 := lt_of_le_of_ne (not_lt.mp hxp) hxne
      have hneg : ¬ 0 < sigmaReal x * sigmaReal y := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hxn.le hyp.le)
      simp only [hxp, hyp, hneg, ↓reduceIte, mul_one]
    · have hxn : sigmaReal x < 0 := lt_of_le_of_ne (not_lt.mp hxp) hxne
      have hyn : sigmaReal y < 0 := lt_of_le_of_ne (not_lt.mp hyp) hyne
      have hpos : 0 < sigmaReal x * sigmaReal y := mul_pos_of_neg_of_neg hxn hyn
      simp only [hxp, hyp, hpos, ↓reduceIte, neg_mul_neg, mul_one]
  have hunit_mul : sigma1 (x * y) / (‖sigma1 (x * y)‖ : ℂ) =
      (sigma1 x / (‖sigma1 x‖ : ℂ)) * (sigma1 y / (‖sigma1 y‖ : ℂ)) := by
    rw [map_mul, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]
  have hlog_mul : Real.log ((sigmaReal (x * y)) ^ 2 / sigma1NormSq (x * y)) =
      Real.log ((sigmaReal x) ^ 2 / sigma1NormSq x) + Real.log ((sigmaReal y) ^ 2 / sigma1NormSq y) := by
    rw [map_mul, mul_pow, sigma1NormSq_mul, mul_div_mul_comm]
    have hpx : 0 < (sigmaReal x) ^ 2 / sigma1NormSq x :=
      div_pos (sq_pos_of_ne_zero (sigma0_ne_zero_of_ne_zero hx)) (sigma1NormSq_pos_of_ne_zero hx)
    have hpy : 0 < (sigmaReal y) ^ 2 / sigma1NormSq y :=
      div_pos (sq_pos_of_ne_zero (sigma0_ne_zero_of_ne_zero hy)) (sigma1NormSq_pos_of_ne_zero hy)
    exact Real.log_mul hpx.ne' hpy.ne'
  rw [hsgn_mul, hunit_mul, hlog_mul]
  have hbase :
      ((if 0 < sigmaReal x then (1 : ℂ) else -1) * (if 0 < sigmaReal y then (1 : ℂ) else -1) *
        (sigma1 x / (‖sigma1 x‖ : ℂ) * (sigma1 y / (‖sigma1 y‖ : ℂ)))) ^ k =
      ((if 0 < sigmaReal x then (1 : ℂ) else -1) * (sigma1 x / (‖sigma1 x‖ : ℂ))) ^ k *
      ((if 0 < sigmaReal y then (1 : ℂ) else -1) * (sigma1 y / (‖sigma1 y‖ : ℂ))) ^ k := by
    rw [← mul_zpow]
    congr 1; ring
  rw [hbase, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- Invariance of `grossenchar` under negation (`-1` unit). -/
lemma grossenchar_neg (j k : ℤ) (z : CubicInt) :
    grossenchar j k (-z) = grossenchar j k z := by
  by_cases hz : z = 0
  · subst hz; simp
  have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
  unfold grossenchar
  simp only [hz, hnz, ↓reduceIte, map_neg, norm_neg]
  have hsgn : (if 0 < -sigmaReal z then (1 : ℂ) else -1) = -(if 0 < sigmaReal z then (1 : ℂ) else -1) := by
    have hne : sigmaReal z ≠ 0 := sigma0_ne_zero_of_ne_zero hz
    by_cases h : 0 < sigmaReal z
    · have h2 : ¬ 0 < -sigmaReal z := by linarith
      simp only [h, h2, ↓reduceIte]
    · have h2 : 0 < -sigmaReal z := by
        have := lt_of_le_of_ne (not_lt.mp h) hne; linarith
      simp only [h, h2, ↓reduceIte, neg_neg]
  have hnsq : sigma1NormSq (-z) = sigma1NormSq z := by
    unfold sigma1NormSq; rw [map_neg, Complex.normSq_neg]
  rw [hsgn, neg_div, neg_mul_neg, neg_sq, hnsq]

/-- Value of `grossenchar` on the fundamental unit `CubicInt.fundUnit` is `1`. -/
lemma grossenchar_fundUnit (j k : ℤ) :
    grossenchar j k CubicInt.fundUnit = 1 := by
  have hne : CubicInt.fundUnit ≠ 0 := by
    intro h
    have := CubicInt.fundUnit_mul_inv
    rw [h, zero_mul] at this
    exact zero_ne_one this
  unfold grossenchar
  simp only [hne, ↓reduceIte]
  have hsig0 : sigmaReal CubicInt.fundUnit = eps0 := rfl
  have hpos : 0 < sigmaReal CubicInt.fundUnit := by rw [hsig0]; exact eps0_pos
  simp only [hpos, ↓reduceIte, one_mul]
  rw [sigma1_fundUnit_div_norm, ← Complex.exp_int_mul, ← Complex.exp_add]
  have hratio : (sigmaReal CubicInt.fundUnit) ^ 2 / sigma1NormSq CubicInt.fundUnit = eps0 ^ 3 := by
    rw [hsig0, sigma1NormSq_fundUnit_eq, div_inv_eq_mul]; ring
  rw [hratio, Real.log_pow]
  have hlog_ne : (Real.log eps0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr log_eps0_pos.ne'
  have hexp_arg :
      (k : ℂ) * ((phi0 : ℂ) * Complex.I) +
        Complex.I * (((2 * Real.pi * (j : ℝ) - (k : ℝ) * phi0) / (3 * Real.log eps0) : ℝ) : ℂ) *
          (((3 : ℕ) * Real.log eps0 : ℝ) : ℂ) =
      (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    generalize (Real.pi : ℂ) = piC
    field_simp [hlog_ne]
    ring
  rw [hexp_arg, Complex.exp_int_mul_two_pi_mul_I]

/-- Invariance of `grossenchar` under multiplication by `fundUnit`. -/
lemma grossenchar_mul_fundUnit (j k : ℤ) (z : CubicInt) :
    grossenchar j k (CubicInt.fundUnit * z) = grossenchar j k z := by
  rw [grossenchar_mul, grossenchar_fundUnit, one_mul]

/-- Value of `grossenchar` on any integer power `fundUnitZPow n` is `1`. -/
lemma grossenchar_fundUnitZPow (j k : ℤ) (n : ℤ) :
    grossenchar j k (fundUnitZPow n) = 1 := by
  have hinv : grossenchar j k CubicInt.fundUnitInv = 1 := by
    have h1 := grossenchar_mul j k CubicInt.fundUnit CubicInt.fundUnitInv
    rw [CubicInt.fundUnit_mul_inv, grossenchar_one, grossenchar_fundUnit, one_mul] at h1
    exact h1.symm
  cases n with
  | ofNat m =>
    induction m with
    | zero => exact grossenchar_one j k
    | succ m ih =>
      have hsucc : fundUnitZPow (Int.ofNat (m + 1)) = CubicInt.fundUnit * fundUnitZPow (Int.ofNat m) := by
        unfold fundUnitZPow; simp [pow_succ']
      rw [hsucc, grossenchar_mul, grossenchar_fundUnit, one_mul, ih]
  | negSucc m =>
    induction m with
    | zero => exact hinv
    | succ m ih =>
      have hsucc : fundUnitZPow (Int.negSucc (m + 1)) =
          CubicInt.fundUnitInv * fundUnitZPow (Int.negSucc m) := by
        unfold fundUnitZPow; simp [pow_succ']
      rw [hsucc, grossenchar_mul, hinv, one_mul, ih]

/-- **Full Unit Invariance**: `grossenchar j k` is constant on associate classes (ideals). -/
theorem grossenchar_of_associated (j k : ℤ) {x y : CubicInt} (h : Associated x y) :
    grossenchar j k x = grossenchar j k y := by
  rcases h with ⟨u, rfl⟩
  have hu : IsUnit (u : CubicInt) := u.isUnit
  obtain ⟨n, hn | hn⟩ := (isUnit_iff_eq_pm_fundUnitZPow (u : CubicInt)).mp hu
  · rw [grossenchar_mul, hn, grossenchar_fundUnitZPow, mul_one]
  · rw [grossenchar_mul, hn, grossenchar_neg, grossenchar_fundUnitZPow, mul_one]

/-- Additivity of `grossenchar` in the frequency pair `(j, k)` for `z ≠ 0`. -/
lemma grossenchar_add_freq (j1 k1 j2 k2 : ℤ) {z : CubicInt} (hz : z ≠ 0) :
    grossenchar (j1 + j2) (k1 + k2) z = grossenchar j1 k1 z * grossenchar j2 k2 z := by
  unfold grossenchar
  simp only [hz, ↓reduceIte]
  have hne : (if 0 < sigmaReal z then (1 : ℂ) else -1) * (sigma1 z / (‖sigma1 z‖ : ℂ)) ≠ 0 := by
    apply mul_ne_zero
    · split_ifs <;> norm_num
    · exact div_ne_zero (sigma1_ne_zero_of_ne_zero hz)
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sigma1_ne_zero_of_ne_zero hz)))
  rw [zpow_add₀ hne]
  have hsum_r :
      (2 * Real.pi * ((j1 + j2 : ℤ) : ℝ) - ((k1 + k2 : ℤ) : ℝ) * phi0) / (3 * Real.log eps0) =
      (2 * Real.pi * (j1 : ℝ) - (k1 : ℝ) * phi0) / (3 * Real.log eps0) +
      (2 * Real.pi * (j2 : ℝ) - (k2 : ℝ) * phi0) / (3 * Real.log eps0) := by
    push_cast; generalize Real.pi = p; generalize phi0 = ph; generalize Real.log eps0 = le; ring
  rw [hsum_r, Complex.ofReal_add]
  have hexp :
      Complex.exp (Complex.I *
        ((((2 * Real.pi * (j1 : ℝ) - (k1 : ℝ) * phi0) / (3 * Real.log eps0) : ℝ) : ℂ) +
         (((2 * Real.pi * (j2 : ℝ) - (k2 : ℝ) * phi0) / (3 * Real.log eps0) : ℝ) : ℂ)) *
        ((Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z) : ℝ) : ℂ)) =
      Complex.exp (Complex.I *
        (((2 * Real.pi * (j1 : ℝ) - (k1 : ℝ) * phi0) / (3 * Real.log eps0) : ℝ) : ℂ) *
        ((Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z) : ℝ) : ℂ)) *
      Complex.exp (Complex.I *
        (((2 * Real.pi * (j2 : ℝ) - (k2 : ℝ) * phi0) / (3 * Real.log eps0) : ℝ) : ℂ) *
        ((Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; ring
  rw [hexp]; ring

/-- Complex conjugation inverts `(j, k)`. -/
lemma grossenchar_conj (j k : ℤ) (z : CubicInt) :
    starRingEnd ℂ (grossenchar j k z) = grossenchar (-j) (-k) z := by
  by_cases hz : z = 0
  · subst hz; simp
  have hne : grossenchar j k z ≠ 0 := by
    intro h0
    have h1 := norm_grossenchar j k hz
    rw [h0, norm_zero] at h1
    norm_num at h1
  have h1 : grossenchar j k z * starRingEnd ℂ (grossenchar j k z) = 1 := by
    have := Complex.mul_conj' (grossenchar j k z)
    rw [norm_grossenchar j k hz, Complex.ofReal_one, one_pow] at this
    exact this
  have h2 : grossenchar j k z * grossenchar (-j) (-k) z = 1 := by
    rw [← grossenchar_add_freq j k (-j) (-k) hz, add_neg_cancel, add_neg_cancel,
        grossenchar_trivial]
    simp [hz]
  exact mul_left_cancel₀ hne (h1.trans h2.symm)


/-! ### 2. Ideal Norm Counts and Hecke L-Series on `{Re(s) > 1}` -/

/-- Canonical generators in `fundDomainFinset n` of exact norm `n`. -/
def idealNormFinset (n : ℕ) : Finset CubicInt :=
  (fundDomainFinset (n : ℝ)).filter fun z => z.norm.natAbs = n

/-- Number of nonzero ideals of `Z[2^(1/3)]` of exact norm `n`. -/
def idealNormCount (n : ℕ) : ℕ := (idealNormFinset n).card

/-- `n`-th Dirichlet coefficient of the Hecke L-series `L(s, ν_{(j, k)})`. -/
def idealCoeff (j k : ℤ) (n : ℕ) : ℂ :=
  ∑ z ∈ idealNormFinset n, grossenchar j k z

lemma idealNormFinset_zero : idealNormFinset 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  unfold idealNormFinset at hz
  have hz' := Finset.mem_filter.mp hz
  have hdom := (mem_fundDomainFinset.mp hz'.1).1
  have hpos := norm_pos_of_inFundDomain hdom
  have h0 : z.norm = 0 := Int.natAbs_eq_zero.mp hz'.2
  linarith

@[simp] lemma idealNormCount_zero : idealNormCount 0 = 0 := by
  unfold idealNormCount; rw [idealNormFinset_zero, Finset.card_empty]

@[simp] lemma idealCoeff_zero (j k : ℤ) : idealCoeff j k 0 = 0 := by
  unfold idealCoeff; rw [idealNormFinset_zero, Finset.sum_empty]

lemma idealCoeff_trivial (n : ℕ) : idealCoeff 0 0 n = (idealNormCount n : ℂ) := by
  unfold idealCoeff idealNormCount
  have h1 : ∀ z ∈ idealNormFinset n, grossenchar 0 0 z = 1 := by
    intro z hz
    have hdom := (mem_fundDomainFinset.mp (Finset.mem_filter.mp hz).1).1
    have hne := ne_zero_of_inFundDomain hdom
    rw [grossenchar_trivial]; simp [hne]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma norm_idealCoeff_le (j k : ℤ) (n : ℕ) : ‖idealCoeff j k n‖ ≤ (idealNormCount n : ℝ) := by
  unfold idealCoeff idealNormCount
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ z ∈ idealNormFinset n, ‖grossenchar j k z‖ = 1 := by
    intro z hz
    have hdom := (mem_fundDomainFinset.mp (Finset.mem_filter.mp hz).1).1
    exact norm_grossenchar j k (ne_zero_of_inFundDomain hdom)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact partition: `∑_{n=1}^N idealNormCount n = idealCount N`. -/
theorem sum_idealNormCount_eq_idealCount (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, idealNormCount n = idealCount (N : ℝ) := by
  unfold idealNormCount idealCount
  have hbi : (Finset.Icc 1 N).biUnion idealNormFinset = fundDomainFinset (N : ℝ) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_Icc, idealNormFinset, Finset.mem_filter,
      mem_fundDomainFinset]
    constructor
    · rintro ⟨n, ⟨_, hnN⟩, ⟨hdom, _⟩, hnorm⟩
      refine ⟨hdom, ?_⟩
      have hpos : 0 < z.norm := norm_pos_of_inFundDomain hdom
      have heq : (z.norm : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : z.norm = (n : ℤ))
      rw [heq]; exact_mod_cast hnN
    · rintro ⟨hdom, hle⟩
      have hpos : 0 < z.norm := norm_pos_of_inFundDomain hdom
      have hleZ : z.norm ≤ (N : ℤ) := by exact_mod_cast hle
      have hna_pos : 1 ≤ z.norm.natAbs := by omega
      have hna_le : z.norm.natAbs ≤ N := by omega
      have hna_eq : (z.norm.natAbs : ℤ) = z.norm := Int.natAbs_of_nonneg hpos.le
      have hle_na : (z.norm : ℝ) ≤ (z.norm.natAbs : ℝ) := by
        rw [← Int.cast_natCast, hna_eq]
      exact ⟨z.norm.natAbs, ⟨hna_pos, hna_le⟩, ⟨hdom, hle_na⟩, rfl⟩
  rw [← hbi, Finset.card_biUnion]
  intro m _ n _ hmn
  simp only [Function.onFun, Finset.disjoint_left, idealNormFinset, Finset.mem_filter]
  intro z hz1 hz2
  exact hmn (hz1.2.symm.trans hz2.2)

lemma sum_range_idealNormCount_eq (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), idealNormCount n = idealCount (N : ℝ) := by
  cases N with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, idealNormCount_zero, Nat.cast_zero]
    unfold idealCount
    have hemp : fundDomainFinset 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have h := mem_fundDomainFinset.mp hz
      have hpos : 0 < z.norm := norm_pos_of_inFundDomain h.1
      have hleZ : z.norm ≤ 0 := by exact_mod_cast h.2
      omega
    rw [hemp, Finset.card_empty]
  | succ m =>
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _), idealNormCount_zero, zero_add]
    have hIco : Finset.Ico 1 (m + 1 + 1) = Finset.Icc 1 (m + 1) := rfl
    rw [hIco, sum_idealNormCount_eq_idealCount]

/-- Linear upper bound on `idealCount N` from Weber's ideal counting theorem. -/
lemma idealCount_linear_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, (idealCount (N : ℝ) : ℝ) ≤ M * (N : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := weber_ideal_count
  refine ⟨gamma0 + C, by linarith [gamma0_pos], ?_⟩
  intro N
  cases N with
  | zero =>
    have h0 := sum_range_idealNormCount_eq 0
    simp only [Nat.zero_add, Finset.sum_range_one, idealNormCount_zero, Nat.cast_zero] at h0
    simp only [Nat.cast_zero, mul_zero]
    rw [← h0]; simp
  | succ m =>
    have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have h := hC ((m + 1 : ℕ) : ℝ) hge1
    have hup : (idealCount ((m + 1 : ℕ) : ℝ) : ℝ) ≤
        gamma0 * ((m + 1 : ℕ) : ℝ) + C * ((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
      linarith [(abs_le.mp h).2]
    have hrpow : ((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ ((m + 1 : ℕ) : ℝ) := by
      calc ((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
          ≤ ((m + 1 : ℕ) : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
        _ = ((m + 1 : ℕ) : ℝ) := Real.rpow_one _
    nlinarith

/-- Mean value bound: for `n >= 1` and `s : ℂ` with `0 < s.re`,
    `‖(n : ℂ)^(-s) - ((n+1 : ℕ) : ℂ)^(-s)‖ ≤ ‖s‖ * (n : ℝ)^(-s.re - 1)`. -/
lemma norm_nat_cpow_sub_succ_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set f : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hf_deriv : ∀ t ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt f ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have ht_pos : 0 < t := by
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at ht
      linarith [ht.1]
    have hslit : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ht_pos)
    have h2 := ((hasDerivAt_id (t : ℂ)).cpow_const (c := -s) hslit).comp_ofReal
    simpa [f] using h2
  have hf_cont : ContinuousOn (fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1))
      (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    apply ContinuousOn.mul continuousOn_const
    intro t ht
    have ht_pos : 0 < t := by
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at ht
      linarith [ht.1]
    have hslit : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ht_pos)
    exact (((hasDerivAt_id (t : ℂ)).cpow_const (c := -s - 1) hslit).comp_ofReal).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv
    (hf_cont.intervalIntegrable)
  have hsub : (n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s) =
      -(∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (-s) * (t : ℂ) ^ (-s - 1)) := by
    dsimp only [f] at hftc
    rw [hftc]
    simp only [Complex.ofReal_natCast]
    ring
  rw [hsub, norm_neg]
  have hle_ab : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hbound : ∀ t ∈ Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hn_pos ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    have hpow : t ^ (-s.re - 1) ≤ (n : ℝ) ^ (-s.re - 1) := by
      have hexp : -s.re - 1 ≤ 0 := by linarith
      exact Real.rpow_le_rpow_of_nonpos hn_pos ht.1.le hexp
    exact mul_le_mul_of_nonneg_left hpow (norm_nonneg s)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖s‖ * (n : ℝ) ^ (-s.re - 1))
    (fun t ht => hbound t (by rwa [Set.uIoc_of_le hle_ab] at ht))
  have hlen : |((n + 1 : ℕ) : ℝ) - (n : ℝ)| = 1 := by
    push_cast; norm_num
  rw [hlen, mul_one] at hint
  exact hint

/-- Real specialization: for `n >= 1` and `σ > 0`,
    `0 ≤ (n : ℝ)^(-σ) - ((n+1 : ℕ) : ℝ)^(-σ) ≤ σ * (n : ℝ)^(-σ - 1)`. -/
lemma rpow_sub_succ_le {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ σ * (n : ℝ) ^ (-σ - 1) := by
  have h := norm_nat_cpow_sub_succ_le hn (s := (σ : ℂ)) (by simpa using hσ)
  have h1 : ((n : ℂ) ^ (-(σ : ℂ))) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  have h2 : (((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ))) = ((((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  rw [h1, h2, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Complex.ofReal_re] at h
  have hnn : 0 ≤ (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast Nat.le_succ n) (by linarith)
    linarith
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hσ.le] at h
  exact h

/-- Discrete summation by parts on `Finset.Icc 1 N`. -/
lemma sum_by_parts_Icc (a : ℕ → ℂ) (b : ℕ → ℂ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, a n * b n =
      (∑ k ∈ Finset.Icc 1 N, a k) * b N +
        ∑ n ∈ Finset.Icc 1 (N - 1), (∑ k ∈ Finset.Icc 1 n, a k) * (b n - b (n + 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc_succ : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hIcc_m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem_m : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
    have h1 : ∑ n ∈ Finset.Icc 1 m, (∑ k ∈ Finset.Icc 1 n, a k) * (b n - b (n + 1)) =
        (∑ k ∈ Finset.Icc 1 m, a k) * (b m - b (m + 1)) +
        ∑ n ∈ Finset.Icc 1 (m - 1), (∑ k ∈ Finset.Icc 1 n, a k) * (b n - b (n + 1)) := by
      have h := Finset.sum_insert (f := fun n => (∑ k ∈ Finset.Icc 1 n, a k) * (b n - b (n + 1))) hnotmem_m
      rwa [← hIcc_m] at h
    rw [hIcc_succ, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih]
    simp only [Nat.add_sub_cancel]
    rw [h1]
    ring

/-- Absolute summability of `idealNormCount n * n^(-σ)` for all `σ > 1`. -/
theorem summable_idealNormCount_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => (idealNormCount n : ℝ) * (n : ℝ) ^ (-σ)) := by
  obtain ⟨M, hMpos, hM⟩ := idealCount_linear_bound
  have hσpos : 0 < σ := by linarith
  have hp_sum : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
    have h1 := Real.summable_nat_rpow_inv.mpr hσ
    convert h1 using 1
    ext n; rw [Real.rpow_neg (Nat.cast_nonneg n)]
  set B : ℝ := M + M * σ * ∑' n : ℕ, (n : ℝ) ^ (-σ)
  refine summable_of_sum_range_le (c := B) (fun n => by positivity) ?_
  intro N
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    dsimp only [B]
    have htsum : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-σ) := tsum_nonneg fun _ => by positivity
    positivity
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, idealNormCount_zero, Nat.cast_zero, zero_mul]
      dsimp only [B]
      have htsum : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-σ) := tsum_nonneg fun _ => by positivity
      positivity
    | succ k =>
      set K : ℕ := k + 1
      have hK1 : 1 ≤ K := Nat.succ_pos k
      have hrange : ∑ n ∈ Finset.range (K + 1), (idealNormCount n : ℝ) * (n : ℝ) ^ (-σ) =
          ∑ n ∈ Finset.Icc 1 K, (idealNormCount n : ℝ) * (n : ℝ) ^ (-σ) := by
        rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K), idealNormCount_zero, Nat.cast_zero,
            zero_mul, zero_add]
        rfl
      rw [hrange]
      have hsbp_C := sum_by_parts_Icc (fun n => ((idealNormCount n : ℝ) : ℂ))
        (fun n => (((n : ℝ) ^ (-σ) : ℝ) : ℂ)) K hK1
      have hsbp : ∑ n ∈ Finset.Icc 1 K, (idealNormCount n : ℝ) * (n : ℝ) ^ (-σ) =
          (∑ j ∈ Finset.Icc 1 K, (idealNormCount j : ℝ)) * (K : ℝ) ^ (-σ) +
          ∑ n ∈ Finset.Icc 1 (K - 1),
            (∑ j ∈ Finset.Icc 1 n, (idealNormCount j : ℝ)) *
              ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
        have := congrArg Complex.re hsbp_C
        simpa [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sum,
               ← Complex.ofReal_add] using this
      rw [hsbp]
      have hsum_eq : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, (idealNormCount j : ℝ) = (idealCount (n : ℝ) : ℝ) := by
        intro n
        exact_mod_cast sum_idealNormCount_eq_idealCount n
      simp_rw [hsum_eq]
      have hterm1 : (idealCount (K : ℝ) : ℝ) * (K : ℝ) ^ (-σ) ≤ M := by
        have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
        have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        have hpow : (K : ℝ) * (K : ℝ) ^ (-σ) ≤ 1 := by
          rw [← Real.rpow_one_add' hKpos.le (by linarith)]
          exact Real.rpow_le_one_of_one_le_of_nonpos hKge1 (by linarith)
        calc (idealCount (K : ℝ) : ℝ) * (K : ℝ) ^ (-σ)
            ≤ (M * (K : ℝ)) * (K : ℝ) ^ (-σ) :=
              mul_le_mul_of_nonneg_right (hM K) (by positivity)
          _ = M * ((K : ℝ) * (K : ℝ) ^ (-σ)) := by ring
          _ ≤ M * 1 := mul_le_mul_of_nonneg_left hpow hMpos.le
          _ = M := mul_one M
      have hterm2 : ∑ n ∈ Finset.Icc 1 (K - 1),
          (idealCount (n : ℝ) : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) ≤
          M * σ * ∑' n : ℕ, (n : ℝ) ^ (-σ) := by
        have hle_each : ∀ n ∈ Finset.Icc 1 (K - 1),
            (idealCount (n : ℝ) : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) ≤
            M * σ * (n : ℝ) ^ (-σ) := by
          intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hdiff_nn : 0 ≤ (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
            have hle_n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
            have := Real.rpow_le_rpow_of_nonpos hn_pos hle_n (by linarith : -σ ≤ 0)
            linarith
          have hdiff_le := rpow_sub_succ_le hn1 hσpos
          calc (idealCount (n : ℝ) : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ))
              ≤ (M * (n : ℝ)) * (σ * (n : ℝ) ^ (-σ - 1)) :=
                mul_le_mul (hM n) hdiff_le hdiff_nn (by positivity)
            _ = M * σ * ((n : ℝ) * (n : ℝ) ^ (-σ - 1)) := by ring
            _ = M * σ * (n : ℝ) ^ (-σ) := by
                congr 1
                rw [← Real.rpow_one_add' hn_pos.le (by linarith)]
                congr 1; ring
        calc ∑ n ∈ Finset.Icc 1 (K - 1),
              (idealCount (n : ℝ) : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ))
            ≤ ∑ n ∈ Finset.Icc 1 (K - 1), M * σ * (n : ℝ) ^ (-σ) := Finset.sum_le_sum hle_each
          _ = M * σ * ∑ n ∈ Finset.Icc 1 (K - 1), (n : ℝ) ^ (-σ) := by rw [← Finset.mul_sum]
          _ ≤ M * σ * ∑' n : ℕ, (n : ℝ) ^ (-σ) :=
              mul_le_mul_of_nonneg_left (hp_sum.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
      dsimp only [B]
      linarith

/-- **Hecke L-function `L(s, ν_{(j, k)})`** for `K = Q(2^(1/3))` on `{Re(s) > 1}`. -/
def heckeL (j k : ℤ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, idealCoeff j k n * (n : ℂ) ^ (-s)

/-- **Dedekind Zeta Function `ζ_K(s)`** of `K = Q(2^(1/3))` on `{Re(s) > 1}`. -/
def dedekindZetaCubic (s : ℂ) : ℂ := heckeL 0 0 s

/-- Absolute summability of `heckeL j k s` for `1 < s.re`. -/
theorem summable_heckeL (j k : ℤ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => idealCoeff j k n * (n : ℂ) ^ (-s)) := by
  rw [← summable_norm_iff]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (summable_idealNormCount_rpow hs)
  intro n
  cases n with
  | zero => simp
  | succ m =>
    rw [norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
    simp only [Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (norm_idealCoeff_le j k (m + 1)) (by positivity)

/-- **Holomorphicity of `heckeL j k`** on `{s : ℂ | 1 < s.re}`. -/
theorem differentiableOn_heckeL (j k : ℤ) :
    DifferentiableOn ℂ (heckeL j k) {s : ℂ | 1 < s.re} := by
  intro s0 hs0
  set σ : ℝ := (1 + s0.re) / 2
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith [Set.mem_ofPred.mp hs0]
  have hσs : σ < s0.re := by dsimp only [σ]; linarith [Set.mem_ofPred.mp hs0]
  set U : Set ℂ := {w : ℂ | σ < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hs0U : s0 ∈ U := hσs
  have hdiffU : DifferentiableOn ℂ (heckeL j k) U := by
    unfold heckeL
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun n : ℕ => (idealNormCount n : ℝ) * (n : ℝ) ^ (-σ))
      (summable_idealNormCount_rpow hσ1) ?_ hU_open ?_
    · intro n
      cases n with
      | zero =>
        simp only [idealCoeff_zero, zero_mul]
        exact differentiableOn_const 0
      | succ m =>
        apply DifferentiableOn.mul (differentiableOn_const _)
        intro w _
        have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        exact ((differentiableAt_id.neg).const_cpow (Or.inl hne)).differentiableWithinAt
    · intro n w hw
      cases n with
      | zero => simp
      | succ m =>
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hm_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        rw [norm_mul, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, Complex.neg_re]
        have hpow : ((m + 1 : ℕ) : ℝ) ^ (-w.re) ≤ ((m + 1 : ℕ) : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith [Set.mem_ofPred.mp hw])
        exact mul_le_mul (norm_idealCoeff_le j k (m + 1)) hpow (by positivity) (Nat.cast_nonneg _)
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs0U)).differentiableWithinAt

/-! ### 3. Meromorphic Continuation of `ζ_K(s)` to `{Re(s) > 2/3}` and 3-4-1 Inequality -/

/-- Holomorphic remainder `H_K(s) = ζ_K(s) - γ_0 * ζ(s)` via discrete Abel summation,
    valid on the entire half-plane `{Re(s) > 2/3}`. -/
def dedekindZetaSubZeta (s : ℂ) : ℂ :=
  ∑' n : ℕ,
    if n = 0 then 0
    else (((idealCount (n : ℝ) : ℝ) - gamma0 * (n : ℝ) : ℝ) : ℂ) *
      ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))

/-- Absolute summability of `dedekindZetaSubZeta s` for all `2/3 < s.re`. -/
theorem summable_dedekindZetaSubZeta {s : ℂ} (hs : (2 : ℝ) / 3 < s.re) :
    Summable (fun n : ℕ =>
      if n = 0 then (0 : ℂ)
      else (((idealCount (n : ℝ) : ℝ) - gamma0 * (n : ℝ) : ℝ) : ℂ) *
        ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))) := by
  obtain ⟨C, hCpos, hC⟩ := weber_ideal_count
  have hs_pos : 0 < s.re := by linarith
  have hexp_gt1 : 1 < s.re + (1 : ℝ) / 3 := by linarith
  have hp_sum : Summable (fun n : ℕ => (C * ‖s‖) * (n : ℝ) ^ (-(s.re + (1 : ℝ) / 3))) := by
    have h1 := Real.summable_nat_rpow_inv.mpr hexp_gt1
    refine (by convert h1 using 1; ext n; rw [Real.rpow_neg (Nat.cast_nonneg n)] :
      Summable (fun n : ℕ => (n : ℝ) ^ (-(s.re + (1 : ℝ) / 3)))).mul_left (C * ‖s‖)
  rw [← summable_norm_iff]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hp_sum
  intro n
  cases n with
  | zero => simp; positivity
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm1
    have hm_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm1
    have herr := hC ((m + 1 : ℕ) : ℝ) hm_ge1
    have hdiff := norm_nat_cpow_sub_succ_le hm1 hs_pos
    calc |(idealCount ((m + 1 : ℕ) : ℝ) : ℝ) - gamma0 * ((m + 1 : ℕ) : ℝ)| *
          ‖((m + 1 : ℕ) : ℂ) ^ (-s) - ((m + 1 + 1 : ℕ) : ℂ) ^ (-s)‖
        ≤ (C * ((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) * (‖s‖ * ((m + 1 : ℕ) : ℝ) ^ (-s.re - 1)) :=
          mul_le_mul herr hdiff (norm_nonneg _) (by positivity)
      _ = (C * ‖s‖) * (((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * ((m + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by ring
      _ = (C * ‖s‖) * ((m + 1 : ℕ) : ℝ) ^ (-(s.re + (1 : ℝ) / 3)) := by
          congr 1
          rw [← Real.rpow_add hm_pos]
          congr 1; ring

/-- **Holomorphicity of `dedekindZetaSubZeta`** on `{s : ℂ | 2/3 < s.re}`. -/
theorem differentiableOn_dedekindZetaSubZeta :
    DifferentiableOn ℂ dedekindZetaSubZeta {s : ℂ | (2 : ℝ) / 3 < s.re} := by
  obtain ⟨C, hCpos, hC⟩ := weber_ideal_count
  intro s0 hs0
  set σ : ℝ := ((2 : ℝ) / 3 + s0.re) / 2
  have hσ23 : (2 : ℝ) / 3 < σ := by dsimp only [σ]; linarith [Set.mem_ofPred.mp hs0]
  have hσs : σ < s0.re := by dsimp only [σ]; linarith [Set.mem_ofPred.mp hs0]
  set r : ℝ := (s0.re - σ) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  set U : Set ℂ := Metric.ball s0 r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hs0U : s0 ∈ U := Metric.mem_ball_self hr_pos
  set R : ℝ := ‖s0‖ + r
  have hexp_gt1 : 1 < σ + (1 : ℝ) / 3 := by linarith
  have hu_sum : Summable (fun n : ℕ => (C * R) * (n : ℝ) ^ (-(σ + (1 : ℝ) / 3))) := by
    have h1 := Real.summable_nat_rpow_inv.mpr hexp_gt1
    refine (by convert h1 using 1; ext n; rw [Real.rpow_neg (Nat.cast_nonneg n)] :
      Summable (fun n : ℕ => (n : ℝ) ^ (-(σ + (1 : ℝ) / 3)))).mul_left (C * R)
  have hdiffU : DifferentiableOn ℂ dedekindZetaSubZeta U := by
    unfold dedekindZetaSubZeta
    refine Complex.differentiableOn_tsum_of_summable_norm hu_sum ?_ hU_open ?_
    · intro n
      cases n with
      | zero =>
        simp only [↓reduceIte]
        exact differentiableOn_const 0
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        apply DifferentiableOn.mul (differentiableOn_const _)
        apply DifferentiableOn.sub
        · intro w _
          have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          exact ((differentiableAt_id.neg).const_cpow (Or.inl hne)).differentiableWithinAt
        · intro w _
          have hne : ((m + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          exact ((differentiableAt_id.neg).const_cpow (Or.inl hne)).differentiableWithinAt
    · intro n w hw
      have hw_dist : ‖w - s0‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
      have hw_re : σ < w.re := by
        have hre : |w.re - s0.re| ≤ ‖w - s0‖ := by
          simpa using Complex.abs_re_le_norm (w - s0)
        have : s0.re - r < w.re := by linarith [(abs_le.mp hre).1]
        dsimp only [r] at this; linarith
      have hw_norm : ‖w‖ ≤ R := by
        have htri : ‖w‖ ≤ ‖w - s0‖ + ‖s0‖ := by
          simpa [sub_add_cancel] using norm_add_le (w - s0) s0
        dsimp only [R]; linarith
      cases n with
      | zero => simp; positivity
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm1
        have hm_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm1
        have herr := hC ((m + 1 : ℕ) : ℝ) hm_ge1
        have hdiff := norm_nat_cpow_sub_succ_le hm1 (by linarith : 0 < w.re)
        have hpow_le : ((m + 1 : ℕ) : ℝ) ^ (-w.re - 1) ≤ ((m + 1 : ℕ) : ℝ) ^ (-σ - 1) :=
          Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
        calc |(idealCount ((m + 1 : ℕ) : ℝ) : ℝ) - gamma0 * ((m + 1 : ℕ) : ℝ)| *
              ‖((m + 1 : ℕ) : ℂ) ^ (-w) - ((m + 1 + 1 : ℕ) : ℂ) ^ (-w)‖
            ≤ (C * ((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) * (R * ((m + 1 : ℕ) : ℝ) ^ (-σ - 1)) := by
              refine mul_le_mul herr (hdiff.trans ?_) (norm_nonneg _) (by positivity)
              exact mul_le_mul hw_norm hpow_le (by positivity) (by positivity)
          _ = (C * R) * (((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * ((m + 1 : ℕ) : ℝ) ^ (-σ - 1)) := by ring
          _ = (C * R) * ((m + 1 : ℕ) : ℝ) ^ (-(σ + (1 : ℝ) / 3)) := by
              congr 1; rw [← Real.rpow_add hm_pos]; congr 1; ring
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs0U)).differentiableWithinAt

/-- **Exact Decomposition `ζ_K(s) = γ_0 * ζ(s) + H_K(s)`** for all `1 < s.re`,
    giving the meromorphic continuation of `ζ_K(s)` to `{Re(s) > 2/3}` with a simple pole
    at `s = 1` of residue `γ_0`. -/
theorem dedekindZetaCubic_eq_gamma0_riemannZeta_add {s : ℂ} (hs : 1 < s.re) :
    dedekindZetaCubic s = (gamma0 : ℂ) * riemannZeta s + dedekindZetaSubZeta s := by
  have hzeta : riemannZeta s = ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ s :=
    zeta_eq_tsum_one_div_nat_cpow hs
  have hsum_L : Summable (fun n : ℕ => idealCoeff 0 0 n * (n : ℂ) ^ (-s)) :=
    summable_heckeL 0 0 hs
  have hsum_Z : Summable (fun n : ℕ => (gamma0 : ℂ) * ((1 : ℂ) / (n : ℂ) ^ s)) := by
    have h1 : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s) := by
      rw [← summable_norm_iff]
      have h2 := Real.summable_nat_rpow_inv.mpr hs
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ h2
      intro n
      cases n with
      | zero =>
        have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
        simp [Complex.zero_cpow hs0]
        positivity
      | succ m =>
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [norm_div, norm_one, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, one_div]
    exact h1.mul_left (gamma0 : ℂ)
  have hsum_H := summable_dedekindZetaSubZeta (by linarith : (2 : ℝ) / 3 < s.re)
  -- Compare finite sums on `Finset.range (N + 1)` and take `N -> ∞`.
  have htend_L := hsum_L.hasSum.tendsto_sum_nat
  have htend_Z := (hsum_Z.hasSum.tendsto_sum_nat)
  have htend_H := hsum_H.hasSum.tendsto_sum_nat
  have hdiff_tend : Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range (N + 1), idealCoeff 0 0 n * (n : ℂ) ^ (-s)) -
      (∑ n ∈ Finset.range (N + 1), (gamma0 : ℂ) * ((1 : ℂ) / (n : ℂ) ^ s)))
      Filter.atTop (nhds (dedekindZetaCubic s - (gamma0 : ℂ) * riemannZeta s)) := by
    have h1 := htend_L.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 := htend_Z.comp (Filter.tendsto_add_atTop_nat 1)
    have hZeq : (∑' n : ℕ, (gamma0 : ℂ) * ((1 : ℂ) / (n : ℂ) ^ s)) = (gamma0 : ℂ) * riemannZeta s := by
      rw [tsum_mul_left, hzeta]
    rw [hZeq] at h2
    exact h1.sub h2
  have hpart_eq : ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.range (N + 1), idealCoeff 0 0 n * (n : ℂ) ^ (-s)) -
      (∑ n ∈ Finset.range (N + 1), (gamma0 : ℂ) * ((1 : ℂ) / (n : ℂ) ^ s)) =
      (((idealCount (N : ℝ) : ℝ) - gamma0 * (N : ℝ) : ℝ) : ℂ) * (N : ℂ) ^ (-s) +
      ∑ n ∈ Finset.range N,
        (if n = 0 then (0 : ℂ)
         else (((idealCount (n : ℝ) : ℝ) - gamma0 * (n : ℝ) : ℝ) : ℂ) *
           ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))) := by
    intro N hN
    have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
    rw [← Finset.sum_sub_distrib, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N)]
    have h0term : idealCoeff 0 0 0 * (0 : ℂ) ^ (-s) - (gamma0 : ℂ) * ((1 : ℂ) / (0 : ℂ) ^ s) = 0 := by
      simp [Complex.zero_cpow hs0]
    rw [Nat.cast_zero, h0term, zero_add]
    have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := rfl
    rw [hIco]
    have hterm_eq : ∀ n ∈ Finset.Icc 1 N,
        idealCoeff 0 0 n * (n : ℂ) ^ (-s) - (gamma0 : ℂ) * ((1 : ℂ) / (n : ℂ) ^ s) =
        (((idealNormCount n : ℝ) - gamma0 : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
      intro n hn
      rw [idealCoeff_trivial, one_div, ← Complex.cpow_neg]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm_eq,
        sum_by_parts_Icc (fun n => (((idealNormCount n : ℝ) - gamma0 : ℝ) : ℂ))
          (fun n => (n : ℂ) ^ (-s)) N hN]
    have hpsum : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (((idealNormCount k : ℝ) - gamma0 : ℝ) : ℂ) =
        (((idealCount (m : ℝ) : ℝ) - gamma0 * (m : ℝ) : ℝ) : ℂ) := by
      intro m
      rw [← Complex.ofReal_sum]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          mul_comm]
      have : ∑ k ∈ Finset.Icc 1 m, (idealNormCount k : ℝ) = (idealCount (m : ℝ) : ℝ) := by
        exact_mod_cast sum_idealNormCount_eq_idealCount m
      rw [this]
    rw [hpsum N]
    congr 1
    rw [Finset.sum_range_eq_add_Ico _ hN]
    simp only [↓reduceIte, zero_add]
    have hIco2 : Finset.Ico 1 N = Finset.Icc 1 (N - 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco2]
    apply Finset.sum_congr rfl; intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp only [hn0, ↓reduceIte, hpsum n]
  have hrem_tend : Filter.Tendsto (fun N : ℕ =>
      (((idealCount (N : ℝ) : ℝ) - gamma0 * (N : ℝ) : ℝ) : ℂ) * (N : ℂ) ^ (-s))
      Filter.atTop (nhds 0) := by
    obtain ⟨C, hCpos, hC⟩ := weber_ideal_count
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun N : ℕ => C * (N : ℝ) ^ ((2 : ℝ) / 3 - s.re)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Complex.neg_re]
      calc |(idealCount (N : ℝ) : ℝ) - gamma0 * (N : ℝ)| * (N : ℝ) ^ (-s.re)
          ≤ (C * (N : ℝ) ^ ((2 : ℝ) / 3)) * (N : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (hC (N : ℝ) hNge1) (by positivity)
        _ = C * ((N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-s.re)) := by ring
        _ = C * (N : ℝ) ^ ((2 : ℝ) / 3 - s.re) := by
            congr 1; rw [← Real.rpow_add hNpos]; rfl
    · have h0 := tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < s.re - (2 : ℝ) / 3)
      have hnat := h0.comp tendsto_natCast_atTop_atTop
      have hmul := hnat.const_mul C
      simp only [mul_zero] at hmul
      convert hmul using 1
      ext N; dsimp only [Function.comp_apply]; congr 2; ring
  have hrhs_tend : Filter.Tendsto (fun N : ℕ =>
      (((idealCount (N : ℝ) : ℝ) - gamma0 * (N : ℝ) : ℝ) : ℂ) * (N : ℂ) ^ (-s) +
      ∑ n ∈ Finset.range N,
        (if n = 0 then (0 : ℂ)
         else (((idealCount (n : ℝ) : ℝ) - gamma0 * (n : ℝ) : ℝ) : ℂ) *
           ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))))
      Filter.atTop (nhds (0 + dedekindZetaSubZeta s)) :=
    hrem_tend.add htend_H
  have hev : (fun N : ℕ =>
      (∑ n ∈ Finset.range (N + 1), idealCoeff 0 0 n * (n : ℂ) ^ (-s)) -
      (∑ n ∈ Finset.range (N + 1), (gamma0 : ℂ) * ((1 : ℂ) / (n : ℂ) ^ s))) =ᶠ[Filter.atTop]
      (fun N : ℕ =>
      (((idealCount (N : ℝ) : ℝ) - gamma0 * (N : ℝ) : ℝ) : ℂ) * (N : ℂ) ^ (-s) +
      ∑ n ∈ Finset.range N,
        (if n = 0 then (0 : ℂ)
         else (((idealCount (n : ℝ) : ℝ) - gamma0 * (n : ℝ) : ℝ) : ℂ) *
           ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact hpart_eq N hN
  have heq := tendsto_nhds_unique hdiff_tend (hrhs_tend.congr' hev.symm)
  rw [zero_add] at heq
  exact eq_add_of_sub_eq' heq

/-- **De la Vallee Poussin 3-4-1 Trigonometric Inequality**:
    `3 + 4 * cos θ + cos (2θ) = 2 * (1 + cos θ)^2 >= 0` for all `θ : ℝ`. -/
lemma three_four_one_trig (θ : ℝ) :
    0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  have h : 3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
    rw [Real.cos_two_mul]; ring
  rw [h]; positivity

end

end HeathBrown2001
