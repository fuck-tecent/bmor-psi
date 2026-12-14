import Mathlib

open scoped BigOperators
open Finset

/- Adapted from Conjectures.Goldbach.MauduitRivat2010SumOfDigitsPrimesGelfond
   in goldbach-proofs at 9fa89c4cdf73341c84acc2a7f45eef5346152ebf (Apache-2.0).
   Renamed the namespace and adjusted module references for this proof. -/
namespace BealDigitMR

noncomputable section

def eAdd (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

lemma eAdd_zero : eAdd 0 = 1 := by
  simp [eAdd]

lemma eAdd_add (x y : ℝ) : eAdd (x + y) = eAdd x * eAdd y := by
  simp only [eAdd, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma eAdd_neg (x : ℝ) : eAdd (-x) = (eAdd x)⁻¹ := by
  simp only [eAdd, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

lemma eAdd_sub (x y : ℝ) : eAdd (x - y) = eAdd x * (eAdd y)⁻¹ := by
  rw [sub_eq_add_neg, eAdd_add, eAdd_neg]

lemma star_eAdd (x : ℝ) : star (eAdd x) = eAdd (-x) := by
  simp only [eAdd, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat, Complex.conj_ofReal, mul_comm, mul_left_comm]

lemma eAdd_nat_mul (n : ℕ) (x : ℝ) : eAdd ((n : ℝ) * x) = (eAdd x) ^ n := by
  simp only [eAdd, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma eAdd_int (k : ℤ) : eAdd (k : ℝ) = 1 := by
  simp only [eAdd]
  have h : (2 : ℂ) * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eAdd_add_int (x : ℝ) (k : ℤ) : eAdd (x + k) = eAdd x := by
  rw [eAdd_add, eAdd_int, mul_one]

lemma eAdd_add_nat (x : ℝ) (k : ℕ) : eAdd (x + k) = eAdd x := by
  simpa using eAdd_add_int x (k : ℤ)

lemma norm_eAdd (x : ℝ) : ‖eAdd x‖ = 1 := by
  simp only [eAdd]
  have h : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma eAdd_eq_one_iff (x : ℝ) : eAdd x = 1 ↔ ∃ k : ℤ, x = k := by
  simp only [eAdd, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) =
        (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) := by
      rw [hk]; ring
    have h2 : (x : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi h1
    exact_mod_cast h2
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := by
  simpa [distInt] using abs_sub_round x

lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - k| := by
  unfold distInt
  by_cases h : k = round x
  · subst h; exact le_rfl
  · have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    have hdiff_ge : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      have hne : (round x : ℤ) - k ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have habs : (1 : ℤ) ≤ |(round x : ℤ) - k| := Int.one_le_abs hne
      have habsR : (1 : ℝ) ≤ (|(round x : ℤ) - k| : ℝ) := by exact_mod_cast habs
      simpa only [Int.cast_abs, Int.cast_sub] using habsR
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have heq : (round x : ℝ) - (k : ℝ) = -(x - (round x : ℝ)) + (x - (k : ℝ)) := by ring
      calc |(round x : ℝ) - (k : ℝ)|
          = |-(x - (round x : ℝ)) + (x - (k : ℝ))| := by rw [heq]
        _ ≤ |-(x - (round x : ℝ))| + |x - (k : ℝ)| := abs_add_le _ _
        _ = |x - (round x : ℝ)| + |x - (k : ℝ)| := by rw [abs_neg]
    linarith

lemma distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + k) = distInt x := by
  unfold distInt
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  have h1 : distInt (-x) ≤ distInt x := by
    calc distInt (-x) ≤ |-x - (-(round x) : ℤ)| := distInt_le_abs_sub_int (-x) (-(round x))
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = distInt x := by rw [abs_neg]; rfl
  have h2 : distInt x ≤ distInt (-x) := by
    calc distInt x ≤ |x - (-(round (-x)) : ℤ)| := distInt_le_abs_sub_int x (-(round (-x)))
      _ = |-(-x - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = distInt (-x) := by rw [abs_neg]; rfl
  linarith

lemma distInt_eq_zero_iff (x : ℝ) : distInt x = 0 ↔ ∃ k : ℤ, x = k := by
  constructor
  · intro h
    have h0 : x - (round x : ℝ) = 0 := abs_eq_zero.mp h
    exact ⟨round x, by linarith⟩
  · rintro ⟨k, rfl⟩
    have hle := distInt_le_abs_sub_int (k : ℝ) k
    have hge := distInt_nonneg (k : ℝ)
    simp at hle
    linarith

lemma norm_eAdd_sub_one_ge (x : ℝ) : 4 * distInt x ≤ ‖eAdd x - 1‖ := by
  set y : ℝ := x - (round x : ℝ)
  have hxy : eAdd x = eAdd y := by
    have : x = y + (round x : ℝ) := by simp [y]
    rw [this, eAdd_add_int]
  rw [hxy]
  have hy_half : |y| ≤ 1 / 2 := abs_sub_round x
  have hfac : eAdd y - 1 = eAdd (y / 2) * (eAdd (y / 2) - eAdd (-(y / 2))) := by
    rw [mul_sub, ← eAdd_add, ← eAdd_add]
    have h1 : y / 2 + y / 2 = y := by ring
    have h2 : y / 2 + -(y / 2) = 0 := by ring
    rw [h1, h2, eAdd_zero]
  have hsin : eAdd (y / 2) - eAdd (-(y / 2)) = 2 * Complex.I * Complex.sin (Real.pi * y) := by
    rw [Complex.sin]
    simp only [eAdd]
    have h1 : (2 : ℂ) * Real.pi * Complex.I * ((y / 2 : ℝ) : ℂ) = (Real.pi * y : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : (2 : ℂ) * Real.pi * Complex.I * ((-(y / 2) : ℝ) : ℂ) = -((Real.pi * y : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, h2]
    have hneg : -((Real.pi : ℂ) * (y : ℂ) * Complex.I) = -(Real.pi * (y : ℂ)) * Complex.I := by ring
    rw [hneg]
    have hmul : 2 * Complex.I * (((Complex.exp (-(Real.pi * (y : ℂ)) * Complex.I) -
        Complex.exp (Real.pi * (y : ℂ) * Complex.I)) * Complex.I) / 2) =
      (Complex.exp (-(Real.pi * (y : ℂ)) * Complex.I) -
        Complex.exp (Real.pi * (y : ℂ) * Complex.I)) * (Complex.I ^ 2) := by ring
    rw [hmul, Complex.I_sq]
    ring
  rw [hfac, hsin, norm_mul, norm_eAdd, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one]
  have hsinR : ‖Complex.sin ((Real.pi * y : ℝ) : ℂ)‖ = |Real.sin (Real.pi * y)| := by
    rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  have hcast : (Real.pi : ℂ) * (y : ℂ) = ((Real.pi * y : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, hsinR]
  have hpiy_nonneg : 0 ≤ Real.pi * |y| := by positivity
  have hpiy_le : Real.pi * |y| ≤ Real.pi / 2 := by
    nlinarith [Real.pi_pos]
  have hsin_abs : |Real.sin (Real.pi * y)| = Real.sin (Real.pi * |y|) := by
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0]
      have hy_le : y ≤ 1 / 2 := by rw [abs_of_nonneg hy0] at hy_half; exact hy_half
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]))
    · rw [abs_of_neg hy0]
      have hny_le : -y ≤ 1 / 2 := by rw [abs_of_neg hy0] at hy_half; exact hy_half
      have hnonneg : 0 ≤ Real.sin (Real.pi * (-y)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      have hneg : Real.sin (Real.pi * y) = -Real.sin (Real.pi * (-y)) := by
        rw [show Real.pi * (-y) = -(Real.pi * y) by ring, Real.sin_neg, neg_neg]
      rw [hneg, abs_neg, abs_of_nonneg hnonneg]
  rw [hsin_abs]
  have hmul := Real.mul_le_sin hpiy_nonneg hpiy_le
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have h4 : 2 * (2 / Real.pi * (Real.pi * |y|)) = 4 * |y| := by
    field_simp [hpi_ne]
    ring
  change 4 * |y| ≤ 2 * Real.sin (Real.pi * |y|)
  linarith

lemma norm_geom_eAdd_le (M : ℕ) (x : ℝ) :
    ‖∑ m ∈ range M, eAdd ((m : ℝ) * x)‖ ≤ M := by
  calc ‖∑ m ∈ range M, eAdd ((m : ℝ) * x)‖
      ≤ ∑ m ∈ range M, ‖eAdd ((m : ℝ) * x)‖ := norm_sum_le _ _
    _ = ∑ _m ∈ range M, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun m _ => norm_eAdd _
    _ = M := by simp

lemma norm_geom_eAdd_le_inv (M : ℕ) (x : ℝ) (hx : 0 < distInt x) :
    ‖∑ m ∈ range M, eAdd ((m : ℝ) * x)‖ ≤ 1 / (2 * distInt x) := by
  have hne : eAdd x ≠ 1 := by
    intro h1
    have h0 : distInt x = 0 := (distInt_eq_zero_iff x).mpr ((eAdd_eq_one_iff x).mp h1)
    linarith
  have hsum : ∑ m ∈ range M, eAdd ((m : ℝ) * x) = ((eAdd x) ^ M - 1) / (eAdd x - 1) := by
    have h1 : ∑ m ∈ range M, eAdd ((m : ℝ) * x) = ∑ m ∈ range M, (eAdd x) ^ m :=
      Finset.sum_congr rfl fun m _ => eAdd_nat_mul m x
    rw [h1, geom_sum_eq hne]
  rw [hsum, norm_div]
  have hnum : ‖(eAdd x) ^ M - 1‖ ≤ 2 := by
    calc ‖(eAdd x) ^ M - 1‖ ≤ ‖(eAdd x) ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, norm_eAdd, one_pow, norm_one]
      _ = 2 := by norm_num
  have hden : 4 * distInt x ≤ ‖eAdd x - 1‖ := norm_eAdd_sub_one_ge x
  have hden_pos : 0 < 4 * distInt x := by positivity
  calc ‖(eAdd x) ^ M - 1‖ / ‖eAdd x - 1‖
      ≤ 2 / (4 * distInt x) := div_le_div₀ (by norm_num) hnum hden_pos hden
    _ = 1 / (2 * distInt x) := by field_simp; ring

lemma sum_eAdd_div_eq_ite (Q : ℕ) (hQ : 0 < Q) (a : ℤ) :
    ∑ n ∈ range Q, eAdd ((a : ℝ) * (n : ℝ) / (Q : ℝ)) =
      if (Q : ℤ) ∣ a then (Q : ℂ) else 0 := by
  have hQne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQ)
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩
    have h1 : ∀ n ∈ range Q, eAdd (((Q : ℤ) * k : ℤ) * (n : ℝ) / (Q : ℝ)) = 1 := by
      intro n _
      have harg : (((Q : ℤ) * k : ℤ) : ℝ) * (n : ℝ) / (Q : ℝ) = ((k * (n : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [hQne]
      rw [harg, eAdd_int]
    rw [Finset.sum_congr rfl h1]
    simp
  · have hne : eAdd ((a : ℝ) / (Q : ℝ)) ≠ 1 := by
      intro h1
      rcases (eAdd_eq_one_iff _).mp h1 with ⟨k, hk⟩
      apply hdvd
      refine ⟨k, ?_⟩
      have h2 : (a : ℝ) = (Q : ℝ) * (k : ℝ) := by
        have := congrArg (fun z : ℝ => z * (Q : ℝ)) hk
        simp only [div_mul_cancel₀ _ hQne] at this
        linarith
      exact_mod_cast h2
    have hsum : ∑ n ∈ range Q, eAdd ((a : ℝ) * (n : ℝ) / (Q : ℝ)) =
        ∑ n ∈ range Q, (eAdd ((a : ℝ) / (Q : ℝ))) ^ n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← eAdd_nat_mul]
      congr 1
      ring
    rw [hsum, geom_sum_eq hne]
    have hpow : (eAdd ((a : ℝ) / (Q : ℝ))) ^ Q = 1 := by
      rw [← eAdd_nat_mul]
      have harg : (Q : ℝ) * ((a : ℝ) / (Q : ℝ)) = (a : ℝ) := by field_simp [hQne]
      rw [harg, eAdd_int]
    rw [hpow, sub_self, zero_div]

def sumDigits (q n : ℕ) : ℕ := (Nat.digits q n).sum

lemma sumDigits_zero (q : ℕ) : sumDigits q 0 = 0 := by
  simp [sumDigits]

lemma sumDigits_of_lt {q n : ℕ} (_hq : 2 ≤ q) (hn : n < q) : sumDigits q n = n := by
  rcases eq_or_ne n 0 with rfl | hne
  · simp [sumDigits]
  · simp [sumDigits, Nat.digits_of_lt q n hne hn]

lemma sumDigits_div_add_mod {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    sumDigits q n = n % q + sumDigits q (n / q) := by
  rcases eq_or_ne n 0 with rfl | hne
  · simp [sumDigits]
  · unfold sumDigits
    rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hne)]
    simp

lemma sumDigits_mul_q_add {q : ℕ} (hq : 2 ≤ q) (a b : ℕ) (hb : b < q) :
    sumDigits q (a * q + b) = sumDigits q a + b := by
  rw [sumDigits_div_add_mod hq (a * q + b)]
  have hmod : (a * q + b) % q = b := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
  have hdiv : (a * q + b) / q = a := by
    rw [mul_comm a q, Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt hb, Nat.add_zero]
  rw [hmod, hdiv, Nat.add_comm]

lemma sumDigits_mul_pow_add {q : ℕ} (hq : 2 ≤ q) :
    ∀ (k a b : ℕ), b < q ^ k → sumDigits q (a * q ^ k + b) = sumDigits q a + sumDigits q b
  | 0, a, b, hb => by
      have hb0 : b = 0 := by simpa using hb
      subst hb0
      simp [sumDigits_zero]
  | k + 1, a, b, hb => by
      have hqpos : 0 < q := by omega
      have hb_div : b / q < q ^ k := by
        rw [Nat.div_lt_iff_lt_mul hqpos]
        simpa [pow_succ] using hb
      have hmod : b % q < q := Nat.mod_lt b hqpos
      have heq : a * q ^ (k + 1) + b = (a * q ^ k + b / q) * q + b % q := by
        have hbd : b = b / q * q + b % q := by
          have := Nat.div_add_mod b q
          linarith
        calc a * q ^ (k + 1) + b
            = a * (q ^ k * q) + (b / q * q + b % q) := by rw [pow_succ, ← hbd]
          _ = (a * q ^ k + b / q) * q + b % q := by ring
      rw [heq, sumDigits_mul_q_add hq _ _ hmod, sumDigits_mul_pow_add hq k a (b / q) hb_div,
        sumDigits_div_add_mod hq b]
      omega

lemma sumDigits_mul_q {q : ℕ} (hq : 2 ≤ q) (a : ℕ) : sumDigits q (a * q) = sumDigits q a := by
  simpa using sumDigits_mul_q_add hq a 0 (by omega)

lemma sumDigits_succ_of_dvd {q : ℕ} (hq : 2 ≤ q) (a : ℕ) (ha : q ∣ a) :
    sumDigits q (a + 1) = sumDigits q a + 1 := by
  rcases ha with ⟨c, rfl⟩
  rw [mul_comm, sumDigits_mul_q_add hq c 1 (by omega), sumDigits_mul_q hq c]

def fDigit (q : ℕ) (α : ℝ) (n : ℕ) : ℂ :=
  eAdd (α * (sumDigits q n : ℝ))

def fTrunc (q : ℕ) (α : ℝ) (μ : ℕ) (n : ℕ) : ℂ :=
  fDigit q α (n % q ^ μ)

lemma norm_fDigit (q : ℕ) (α : ℝ) (n : ℕ) : ‖fDigit q α n‖ = 1 :=
  norm_eAdd _

lemma norm_fTrunc (q : ℕ) (α : ℝ) (μ n : ℕ) : ‖fTrunc q α μ n‖ = 1 :=
  norm_eAdd _

lemma fDigit_mul_pow_add {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (k a b : ℕ) (hb : b < q ^ k) :
    fDigit q α (a * q ^ k + b) = fDigit q α a * fDigit q α b := by
  unfold fDigit
  rw [sumDigits_mul_pow_add hq k a b hb, Nat.cast_add, mul_add, eAdd_add]

lemma fTrunc_periodic (q : ℕ) (α : ℝ) (μ n k : ℕ) :
    fTrunc q α μ (n + k * q ^ μ) = fTrunc q α μ n := by
  simp [fTrunc, Nat.add_mul_mod_self_right]

lemma fTrunc_eq_mul_split {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (μ a b : ℕ) (hb : b < q ^ μ) :
    fTrunc q α (2 * μ) (a * q ^ μ + b) = fTrunc q α μ a * fDigit q α b := by
  unfold fTrunc
  have hqpow : q ^ (2 * μ) = q ^ μ * q ^ μ := by rw [two_mul, pow_add]
  have hmod : (a * q ^ μ + b) % q ^ (2 * μ) = (a % q ^ μ) * q ^ μ + b := by
    rw [hqpow]
    have hlt : (a % q ^ μ) * q ^ μ + b < q ^ μ * q ^ μ := by
      have ha : a % q ^ μ + 1 ≤ q ^ μ := Nat.mod_lt a (by positivity)
      nlinarith
    have heq : a * q ^ μ + b = (a / q ^ μ) * (q ^ μ * q ^ μ) + ((a % q ^ μ) * q ^ μ + b) := by
      have had := Nat.div_add_mod a (q ^ μ)
      calc a * q ^ μ + b = (q ^ μ * (a / q ^ μ) + a % q ^ μ) * q ^ μ + b := by rw [had]
        _ = (a / q ^ μ) * (q ^ μ * q ^ μ) + ((a % q ^ μ) * q ^ μ + b) := by ring
    rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [hmod, fDigit_mul_pow_add hq α μ (a % q ^ μ) b hb]

def fHat (q : ℕ) (α : ℝ) (μ : ℕ) (h : ℤ) : ℂ :=
  ((1 : ℂ) / (q ^ μ : ℂ)) *
    ∑ x ∈ range (q ^ μ), fDigit q α x * eAdd (-(h : ℝ) * (x : ℝ) / (q ^ μ : ℝ))

def fHatR (q : ℕ) (α : ℝ) (μ : ℕ) (ξ : ℝ) : ℂ :=
  ((1 : ℂ) / (q ^ μ : ℂ)) *
    ∑ x ∈ range (q ^ μ), fDigit q α x * eAdd (-ξ * (x : ℝ) / (q ^ μ : ℝ))

lemma fHat_eq_fHatR (q : ℕ) (α : ℝ) (μ : ℕ) (h : ℤ) :
    fHat q α μ h = fHatR q α μ (h : ℝ) := rfl

def phiC (q : ℕ) (α t : ℝ) : ℂ :=
  ((1 : ℂ) / (q : ℂ)) * ∑ d ∈ range q, eAdd ((α - t) * (d : ℝ))

def phiDigit (q : ℕ) (α t : ℝ) : ℝ := ‖phiC q α t‖

lemma phiC_periodic (q : ℕ) (α t : ℝ) (k : ℤ) :
    phiC q α (t + k) = phiC q α t := by
  unfold phiC
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have h : (α - (t + (k : ℝ))) * (d : ℝ) = (α - t) * (d : ℝ) + ((-k * (d : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [h, eAdd_add_int]

lemma phiDigit_periodic (q : ℕ) (α t : ℝ) (k : ℤ) :
    phiDigit q α (t + k) = phiDigit q α t := by
  simp [phiDigit, phiC_periodic]

lemma phiDigit_nonneg (q : ℕ) (α t : ℝ) : 0 ≤ phiDigit q α t := norm_nonneg _

lemma phiDigit_le_one {q : ℕ} (hq : 2 ≤ q) (α t : ℝ) : phiDigit q α t ≤ 1 := by
  unfold phiDigit phiC
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hsum : ‖∑ d ∈ range q, eAdd ((α - t) * (d : ℝ))‖ ≤ q := by
    calc ‖∑ d ∈ range q, eAdd ((α - t) * (d : ℝ))‖
        ≤ ∑ d ∈ range q, ‖eAdd ((α - t) * (d : ℝ))‖ := norm_sum_le _ _
      _ = q := by simp [norm_eAdd]
  have hqpos : (0 : ℝ) < q := by positivity
  calc 1 / (q : ℝ) * ‖∑ d ∈ range q, eAdd ((α - t) * (d : ℝ))‖
      ≤ 1 / (q : ℝ) * q := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp

lemma continuous_eAdd : Continuous eAdd := by
  unfold eAdd
  fun_prop

lemma continuous_sum_finset {ι : Type*} {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) (f : ι → ℝ → M) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun t : ℝ => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun t : ℝ => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_prod_finset {ι : Type*} {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] (s : Finset ι) (f : ι → ℝ → M) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun t : ℝ => ∏ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun t : ℝ => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      ext t; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_phiDigit (q : ℕ) (α : ℝ) : Continuous (phiDigit q α) := by
  unfold phiDigit phiC
  have h1 : Continuous fun t : ℝ => ∑ d ∈ range q, eAdd ((α - t) * (d : ℝ)) :=
    continuous_sum_finset (range q) (fun d t => eAdd ((α - t) * (d : ℝ)))
      fun d _ => continuous_eAdd.comp (by fun_prop)
  exact (continuous_const.mul h1).norm

lemma sum_range_mul {α : Type*} [AddCommMonoid α] (a b : ℕ) (g : ℕ → α) :
    ∑ x ∈ range (a * b), g x = ∑ q ∈ range a, ∑ r ∈ range b, g (q * b + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma fHatR_zero (q : ℕ) (α ξ : ℝ) : fHatR q α 0 ξ = 1 := by
  simp [fHatR, fDigit, sumDigits_zero, eAdd_zero]

lemma fHatR_succ {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (μ : ℕ) (ξ : ℝ) :
    fHatR q α (μ + 1) ξ = fHatR q α μ ξ * phiC q α (ξ / (q ^ (μ + 1) : ℝ)) := by
  unfold fHatR phiC
  have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqRne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqpow : q ^ (μ + 1) = q ^ μ * q := pow_succ q μ
  rw [hqpow, sum_range_mul]
  have hterm : ∀ b ∈ range (q ^ μ), ∀ d ∈ range q,
      fDigit q α (b * q + d) * eAdd (-ξ * ((b * q + d : ℕ) : ℝ) / ((q ^ μ * q : ℕ) : ℝ)) =
        (fDigit q α b * eAdd (-ξ * (b : ℝ) / (q ^ μ : ℝ))) *
          eAdd ((α - ξ / ((q ^ (μ + 1) : ℕ) : ℝ)) * (d : ℝ)) := by
    intro b _ d hd
    have hdlt : d < q := Finset.mem_range.mp hd
    have hfd : fDigit q α (b * q + d) = fDigit q α b * eAdd (α * (d : ℝ)) := by
      unfold fDigit
      rw [sumDigits_mul_q_add hq b d hdlt, Nat.cast_add, mul_add, eAdd_add]
    rw [hfd]
    have hqpow_ne : (q ^ μ : ℝ) ≠ 0 := pow_ne_zero μ hqRne
    have harg : -ξ * ((b * q + d : ℕ) : ℝ) / ((q ^ μ * q : ℕ) : ℝ) =
        -ξ * (b : ℝ) / (q ^ μ : ℝ) + (-(ξ / ((q ^ (μ + 1) : ℕ) : ℝ))) * (d : ℝ) := by
      rw [hqpow]
      push_cast
      field_simp [hqRne, hqpow_ne]
      ring
    rw [harg, eAdd_add]
    have harg2 : (α - ξ / ((q ^ (μ + 1) : ℕ) : ℝ)) * (d : ℝ) =
        α * (d : ℝ) + (-(ξ / ((q ^ (μ + 1) : ℕ) : ℝ))) * (d : ℝ) := by ring
    rw [harg2, eAdd_add]
    ring
  have hsum :
      ∑ b ∈ range (q ^ μ), ∑ d ∈ range q,
        fDigit q α (b * q + d) * eAdd (-ξ * ((b * q + d : ℕ) : ℝ) / ((q ^ μ * q : ℕ) : ℝ)) =
      (∑ b ∈ range (q ^ μ), fDigit q α b * eAdd (-ξ * (b : ℝ) / (q ^ μ : ℝ))) *
        (∑ d ∈ range q, eAdd ((α - ξ / ((q ^ (μ + 1) : ℕ) : ℝ)) * (d : ℝ))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d hd => hterm b hb d hd
  have hcast_lhs :
      ∑ b ∈ range (q ^ μ), ∑ d ∈ range q,
        fDigit q α (b * q + d) * eAdd (-ξ * ((b * q + d : ℕ) : ℝ) / ((q : ℝ) ^ (μ + 1))) =
      ∑ b ∈ range (q ^ μ), ∑ d ∈ range q,
        fDigit q α (b * q + d) * eAdd (-ξ * ((b * q + d : ℕ) : ℝ) / ((q ^ μ * q : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    congr 2; rw [← Nat.cast_pow, hqpow]
  rw [hcast_lhs, hsum]
  have hcast_phi :
      ∑ d ∈ range q, eAdd ((α - ξ / ((q ^ (μ + 1) : ℕ) : ℝ)) * (d : ℝ)) =
      ∑ d ∈ range q, eAdd ((α - ξ / ((q : ℝ) ^ (μ + 1))) * (d : ℝ)) := by
    simp only [Nat.cast_pow]
  rw [hcast_phi]
  push_cast
  ring

lemma fHatR_eq_prod_phiC {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (μ : ℕ) (ξ : ℝ) :
    fHatR q α μ ξ = ∏ j ∈ range μ, phiC q α (ξ / (q ^ (j + 1) : ℝ)) := by
  induction μ with
  | zero => simp [fHatR_zero]
  | succ μ ih =>
    rw [fHatR_succ hq, ih, Finset.prod_range_succ]

lemma norm_fHatR_eq_prod_phi {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (μ : ℕ) (ξ : ℝ) :
    ‖fHatR q α μ ξ‖ = ∏ j ∈ range μ, phiDigit q α (ξ / (q ^ (j + 1) : ℝ)) := by
  rw [fHatR_eq_prod_phiC hq, norm_prod]
  rfl

lemma norm_fHat_eq_prod_phi {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (μ : ℕ) (h : ℤ) :
    ‖fHat q α μ h‖ = ∏ j ∈ range μ, phiDigit q α ((h : ℝ) / (q ^ (j + 1) : ℝ)) :=
  norm_fHatR_eq_prod_phi hq α μ (h : ℝ)

lemma fTrunc_eq_sum_fHat {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (μ n : ℕ) :
    fTrunc q α μ n = ∑ h ∈ range (q ^ μ), fHat q α μ (h : ℤ) * eAdd ((h : ℝ) * (n : ℝ) / (q ^ μ : ℝ)) := by
  set Q := q ^ μ
  have hQpos : 0 < Q := pow_pos (by omega) μ
  have hQne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQpos)
  have hQRne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQpos)
  unfold fHat
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ range Q,
      ∑ h ∈ range Q,
        (1 : ℂ) / (Q : ℂ) * (fDigit q α x * eAdd (-(h : ℝ) * (x : ℝ) / (Q : ℝ))) *
          eAdd ((h : ℝ) * (n : ℝ) / (Q : ℝ)) =
      if x = n % Q then fDigit q α x else 0 := by
    intro x hx
    have hxlt : x < Q := Finset.mem_range.mp hx
    have hfactor :
        ∑ h ∈ range Q,
          (1 : ℂ) / (Q : ℂ) * (fDigit q α x * eAdd (-(h : ℝ) * (x : ℝ) / (Q : ℝ))) *
            eAdd ((h : ℝ) * (n : ℝ) / (Q : ℝ)) =
        ((1 : ℂ) / (Q : ℂ) * fDigit q α x) *
          ∑ h ∈ range Q, eAdd (((n : ℤ) - (x : ℤ) : ℤ) * (h : ℝ) / (Q : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      have harg : -(h : ℝ) * (x : ℝ) / (Q : ℝ) + (h : ℝ) * (n : ℝ) / (Q : ℝ) =
          (((n : ℤ) - (x : ℤ) : ℤ) : ℝ) * (h : ℝ) / (Q : ℝ) := by
        push_cast; ring
      calc (1 : ℂ) / (Q : ℂ) * (fDigit q α x * eAdd (-(h : ℝ) * (x : ℝ) / (Q : ℝ))) *
            eAdd ((h : ℝ) * (n : ℝ) / (Q : ℝ))
          = ((1 : ℂ) / (Q : ℂ) * fDigit q α x) *
            (eAdd (-(h : ℝ) * (x : ℝ) / (Q : ℝ)) * eAdd ((h : ℝ) * (n : ℝ) / (Q : ℝ))) := by ring
        _ = ((1 : ℂ) / (Q : ℂ) * fDigit q α x) *
            eAdd (-(h : ℝ) * (x : ℝ) / (Q : ℝ) + (h : ℝ) * (n : ℝ) / (Q : ℝ)) := by rw [← eAdd_add]
        _ = _ := by rw [harg]
    rw [hfactor, sum_eAdd_div_eq_ite Q hQpos ((n : ℤ) - (x : ℤ))]
    have hdvd_iff : (Q : ℤ) ∣ ((n : ℤ) - (x : ℤ)) ↔ x = n % Q := by
      constructor
      · intro h
        have h1 : (n : ℤ) % (Q : ℤ) = (x : ℤ) % (Q : ℤ) :=
          Int.ModEq.symm (Int.modEq_iff_dvd.mpr h)
        have h2 : ((n % Q : ℕ) : ℤ) = ((x % Q : ℕ) : ℤ) := by
          simpa [Int.natCast_emod] using h1
        have h3 : n % Q = x % Q := by exact_mod_cast h2
        rw [Nat.mod_eq_of_lt hxlt] at h3
        exact h3.symm
      · intro h
        subst h
        refine ⟨(n / Q : ℕ), ?_⟩
        have hdm := Nat.div_add_mod n Q
        omega
    by_cases h1 : (Q : ℤ) ∣ ((n : ℤ) - (x : ℤ))
    · have h2 : x = n % Q := hdvd_iff.mp h1
      rw [if_pos h1, if_pos h2]
      field_simp [hQne]
    · have h2 : x ≠ n % Q := fun h => h1 (hdvd_iff.mpr h)
      rw [if_neg h1, if_neg h2, mul_zero]
  have hrew :
      ∑ x ∈ range (q ^ μ), ∑ h ∈ range (q ^ μ),
        (1 : ℂ) / (q ^ μ : ℂ) * (fDigit q α x * eAdd (-((h : ℤ) : ℝ) * (x : ℝ) / (q ^ μ : ℝ))) *
          eAdd ((h : ℝ) * (n : ℝ) / (q ^ μ : ℝ)) =
      ∑ x ∈ range Q, ∑ h ∈ range Q,
        (1 : ℂ) / (Q : ℂ) * (fDigit q α x * eAdd (-(h : ℝ) * (x : ℝ) / (Q : ℝ))) *
          eAdd ((h : ℝ) * (n : ℝ) / (Q : ℝ)) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
    simp only [Q, Int.cast_natCast, Nat.cast_pow]
  rw [hrew, Finset.sum_congr rfl hinner]
  have hmem : n % Q ∈ range Q := Finset.mem_range.mpr (Nat.mod_lt n hQpos)
  simp only [Finset.sum_ite_eq', hmem, ite_true]
  rfl

lemma sum_phiDigit_sq_eq_one {q : ℕ} (hq : 2 ≤ q) (α t : ℝ) :
    ∑ d ∈ range q, phiDigit q α (t + (d : ℝ) / (q : ℝ)) ^ 2 = 1 := by
  have hqpos : 0 < q := by omega
  have hqRne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqCne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC :
      ((∑ d ∈ range q, phiDigit q α (t + (d : ℝ) / (q : ℝ)) ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    have hterm : ∀ d ∈ range q,
        ((phiDigit q α (t + (d : ℝ) / (q : ℝ)) : ℂ) ^ 2) =
        ((1 : ℂ) / ((q : ℂ) ^ 2)) *
          ∑ c₁ ∈ range q, ∑ c₂ ∈ range q,
            eAdd ((α - (t + (d : ℝ) / (q : ℝ))) * ((c₁ : ℤ) - (c₂ : ℤ) : ℝ)) := by
      intro d _
      have hsq : ((phiDigit q α (t + (d : ℝ) / (q : ℝ)) : ℂ) ^ 2) =
          phiC q α (t + (d : ℝ) / (q : ℝ)) * star (phiC q α (t + (d : ℝ) / (q : ℝ))) := by
        unfold phiDigit
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
      rw [hsq]
      unfold phiC
      rw [star_mul', Complex.star_def, map_div₀, map_one, Complex.conj_natCast, map_sum]
      have hmul :
          (1 : ℂ) / (q : ℂ) * (∑ c₁ ∈ range q, eAdd ((α - (t + (d : ℝ) / (q : ℝ))) * (c₁ : ℝ))) *
            (((1 : ℂ) / (q : ℂ)) *
              (∑ c₂ ∈ range q, (starRingEnd ℂ) (eAdd ((α - (t + (d : ℝ) / (q : ℝ))) * (c₂ : ℝ))))) =
          ((1 : ℂ) / ((q : ℂ) ^ 2)) *
            ((∑ c₁ ∈ range q, eAdd ((α - (t + (d : ℝ) / (q : ℝ))) * (c₁ : ℝ))) *
              (∑ c₂ ∈ range q, eAdd (-((α - (t + (d : ℝ) / (q : ℝ))) * (c₂ : ℝ))))) := by
        have hst : ∀ c₂ ∈ range q,
            (starRingEnd ℂ) (eAdd ((α - (t + (d : ℝ) / (q : ℝ))) * (c₂ : ℝ))) =
              eAdd (-((α - (t + (d : ℝ) / (q : ℝ))) * (c₂ : ℝ))) := fun c₂ _ => star_eAdd _
        rw [Finset.sum_congr rfl hst]
        ring
      rw [hmul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      rw [← eAdd_add]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hswap :
        ∑ d ∈ range q, ∑ c₁ ∈ range q, ∑ c₂ ∈ range q,
          eAdd ((α - (t + (d : ℝ) / (q : ℝ))) * ((c₁ : ℤ) - (c₂ : ℤ) : ℝ)) =
        ∑ c₁ ∈ range q, ∑ c₂ ∈ range q,
          eAdd ((α - t) * ((c₁ : ℤ) - (c₂ : ℤ) : ℝ)) *
            ∑ d ∈ range q, eAdd (((c₂ : ℤ) - (c₁ : ℤ) : ℤ) * (d : ℝ) / (q : ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← eAdd_add]
      congr 1
      push_cast
      ring
    rw [hswap]
    have hdiag :
        ∑ c₁ ∈ range q, ∑ c₂ ∈ range q,
          eAdd ((α - t) * ((c₁ : ℤ) - (c₂ : ℤ) : ℝ)) *
            ∑ d ∈ range q, eAdd (((c₂ : ℤ) - (c₁ : ℤ) : ℤ) * (d : ℝ) / (q : ℝ)) =
        (q : ℂ) ^ 2 := by
      have h1 : ∀ c₁ ∈ range q,
          ∑ c₂ ∈ range q,
            eAdd ((α - t) * ((c₁ : ℤ) - (c₂ : ℤ) : ℝ)) *
              ∑ d ∈ range q, eAdd (((c₂ : ℤ) - (c₁ : ℤ) : ℤ) * (d : ℝ) / (q : ℝ)) = (q : ℂ) := by
        intro c₁ hc₁
        have hc₁lt : c₁ < q := Finset.mem_range.mp hc₁
        have h2 : ∀ c₂ ∈ range q,
            eAdd ((α - t) * ((c₁ : ℤ) - (c₂ : ℤ) : ℝ)) *
              ∑ d ∈ range q, eAdd (((c₂ : ℤ) - (c₁ : ℤ) : ℤ) * (d : ℝ) / (q : ℝ)) =
            if c₂ = c₁ then (q : ℂ) else 0 := by
          intro c₂ hc₂
          have hc₂lt : c₂ < q := Finset.mem_range.mp hc₂
          rw [sum_eAdd_div_eq_ite q hqpos ((c₂ : ℤ) - (c₁ : ℤ))]
          have hdvd : (q : ℤ) ∣ ((c₂ : ℤ) - (c₁ : ℤ)) ↔ c₂ = c₁ := by
            constructor
            · rintro ⟨k, hk⟩
              have hqZ : (0 : ℤ) < (q : ℤ) := by omega
              have hlt1 : -(q : ℤ) < (c₂ : ℤ) - (c₁ : ℤ) := by omega
              have hlt2 : (c₂ : ℤ) - (c₁ : ℤ) < (q : ℤ) := by omega
              have hk0 : k = 0 := by nlinarith
              rw [hk0, mul_zero] at hk
              omega
            · rintro rfl; simp
          by_cases hA : (q : ℤ) ∣ ((c₂ : ℤ) - (c₁ : ℤ))
          · have hB : c₂ = c₁ := hdvd.mp hA
            subst hB
            simp [hA, eAdd_zero]
          · have hB : c₂ ≠ c₁ := fun h => hA (hdvd.mpr h)
            simp [hA, hB]
        rw [Finset.sum_congr rfl h2]
        simp [hc₁]
      rw [Finset.sum_congr rfl h1]
      simp [sq]
    rw [hdiag]
    field_simp [hqCne]
  exact_mod_cast hC

lemma sum_norm_fHatR_sq_eq_one {q : ℕ} (hq : 2 ≤ q) (α : ℝ) :
    ∀ (μ : ℕ) (θ : ℝ), ∑ x ∈ range (q ^ μ), ‖fHatR q α μ ((x : ℝ) + θ)‖ ^ 2 = 1
  | 0, θ => by simp [fHatR_zero]
  | μ + 1, θ => by
    have hqpow : q ^ (μ + 1) = q * q ^ μ := by rw [pow_succ']
    rw [hqpow, sum_range_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ range (q ^ μ),
        ∑ d ∈ range q, ‖fHatR q α (μ + 1) (((d * q ^ μ + r : ℕ) : ℝ) + θ)‖ ^ 2 =
          ‖fHatR q α μ ((r : ℝ) + θ)‖ ^ 2 := by
      intro r _
      have hterm : ∀ d ∈ range q,
          ‖fHatR q α (μ + 1) (((d * q ^ μ + r : ℕ) : ℝ) + θ)‖ ^ 2 =
            ‖fHatR q α μ ((r : ℝ) + θ)‖ ^ 2 *
              phiDigit q α (((r : ℝ) + θ) / ((q ^ (μ + 1) : ℕ) : ℝ) + (d : ℝ) / (q : ℝ)) ^ 2 := by
        intro d _
        rw [norm_fHatR_eq_prod_phi hq, norm_fHatR_eq_prod_phi hq, Finset.prod_range_succ, mul_pow]
        have hleft :
            ∏ j ∈ range μ, phiDigit q α ((((d * q ^ μ + r : ℕ) : ℝ) + θ) / (q ^ (j + 1) : ℝ)) =
            ∏ j ∈ range μ, phiDigit q α (((r : ℝ) + θ) / (q ^ (j + 1) : ℝ)) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hjlt : j < μ := Finset.mem_range.mp hj
          have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpowne : (q ^ (j + 1) : ℝ) ≠ 0 := pow_ne_zero _ hqne
          have harg : (((d * q ^ μ + r : ℕ) : ℝ) + θ) / (q ^ (j + 1) : ℝ) =
              ((r : ℝ) + θ) / (q ^ (j + 1) : ℝ) + ((d * q ^ (μ - (j + 1)) : ℕ) : ℤ) := by
            have hexp : q ^ μ = q ^ (μ - (j + 1)) * q ^ (j + 1) := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            rw [hexp]
            push_cast
            field_simp [hpowne]
            ring
          rw [harg, phiDigit_periodic]
        have hright :
            (((d * q ^ μ + r : ℕ) : ℝ) + θ) / (q ^ (μ + 1) : ℝ) =
              ((r : ℝ) + θ) / ((q ^ (μ + 1) : ℕ) : ℝ) + (d : ℝ) / (q : ℝ) := by
          have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hqpowne : (q ^ μ : ℝ) ≠ 0 := pow_ne_zero _ hqne
          push_cast
          rw [pow_succ]
          field_simp [hqne, hqpowne]
          ring
        rw [hleft, hright]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_phiDigit_sq_eq_one hq, mul_one]
    rw [Finset.sum_congr rfl hinner, sum_norm_fHatR_sq_eq_one hq α μ θ]

private def twoStepL1 (q : ℕ) (α θ : ℝ) : ℝ :=
  ∑ b ∈ range (q ^ 2), ‖fHatR q α 2 ((b : ℝ) + θ)‖

private lemma twoStepL1_continuous (q : ℕ) (α : ℝ) (hq : 2 ≤ q) :
    Continuous (twoStepL1 q α) := by
  unfold twoStepL1
  refine continuous_sum_finset (range (q ^ 2)) _ fun b _ => ?_
  have heq : (fun θ : ℝ => ‖fHatR q α 2 ((b : ℝ) + θ)‖) =
      fun θ : ℝ => ∏ j ∈ range 2, phiDigit q α (((b : ℝ) + θ) / (q ^ (j + 1) : ℝ)) := by
    ext θ; exact norm_fHatR_eq_prod_phi hq α 2 _
  rw [heq]
  exact continuous_prod_finset (range 2) _ fun j _ => (continuous_phiDigit q α).comp (by fun_prop)

private lemma twoStepL1_periodic {q : ℕ} (hq : 2 ≤ q) (α θ : ℝ) :
    twoStepL1 q α (θ + 1) = twoStepL1 q α θ := by
  unfold twoStepL1
  have hpos : 0 < q ^ 2 := by positivity
  have hsplit1 : ∑ b ∈ range (q ^ 2), ‖fHatR q α 2 ((b : ℝ) + (θ + 1))‖ =
      (∑ b ∈ range (q ^ 2 - 1), ‖fHatR q α 2 (((b + 1 : ℕ) : ℝ) + θ)‖) +
        ‖fHatR q α 2 (((q ^ 2 : ℕ) : ℝ) + θ)‖ := by
    have hq2 : q ^ 2 = (q ^ 2 - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    conv_lhs => rw [hq2, Finset.sum_range_succ]
    have hA : ∑ b ∈ range (q ^ 2 - 1), ‖fHatR q α 2 ((b : ℝ) + (θ + 1))‖ =
        ∑ b ∈ range (q ^ 2 - 1), ‖fHatR q α 2 (((b + 1 : ℕ) : ℝ) + θ)‖ := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have harg : (b : ℝ) + (θ + 1) = ((b + 1 : ℕ) : ℝ) + θ := by push_cast; ring
      rw [harg]
    have hB : ‖fHatR q α 2 (((q ^ 2 - 1 : ℕ) : ℝ) + (θ + 1))‖ =
        ‖fHatR q α 2 (((q ^ 2 : ℕ) : ℝ) + θ)‖ := by
      have harg : ((q ^ 2 - 1 : ℕ) : ℝ) + (θ + 1) = ((q ^ 2 : ℕ) : ℝ) + θ := by
        rw [hq2]; push_cast; ring
      rw [harg]
    rw [hA, hB]
  have hsplit2 : ∑ b ∈ range (q ^ 2), ‖fHatR q α 2 ((b : ℝ) + θ)‖ =
      ‖fHatR q α 2 ((0 : ℕ) + θ)‖ +
        ∑ b ∈ range (q ^ 2 - 1), ‖fHatR q α 2 (((b + 1 : ℕ) : ℝ) + θ)‖ := by
    have hq2 : q ^ 2 = (q ^ 2 - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    conv_lhs => rw [hq2, Finset.sum_range_succ']
    ring
  have hend : ‖fHatR q α 2 (((q ^ 2 : ℕ) : ℝ) + θ)‖ = ‖fHatR q α 2 ((0 : ℕ) + θ)‖ := by
    rw [norm_fHatR_eq_prod_phi hq, norm_fHatR_eq_prod_phi hq]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjlt : j < 2 := Finset.mem_range.mp hj
    have hqRne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpowne : (q ^ (j + 1) : ℝ) ≠ 0 := pow_ne_zero _ hqRne
    have harg : (((q ^ 2 : ℕ) : ℝ) + θ) / (q ^ (j + 1) : ℝ) =
        (((0 : ℕ) : ℝ) + θ) / (q ^ (j + 1) : ℝ) + ((q ^ (2 - (j + 1)) : ℕ) : ℤ) := by
      have hexp : q ^ 2 = q ^ (2 - (j + 1)) * q ^ (j + 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hexp]
      push_cast
      field_simp [hpowne]
      ring
    rw [harg, phiDigit_periodic]
  rw [hsplit1, hsplit2, hend, add_comm]

private lemma twoStepL1_lt_q {q : ℕ} (hq : 2 ≤ q) (α θ : ℝ) :
    twoStepL1 q α θ < (q : ℝ) := by
  have hqRpos : (0 : ℝ) < q := by positivity
  have hqRne : (q : ℝ) ≠ 0 := ne_of_gt hqRpos
  have hqCne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq_nonneg :
      0 ≤ ∑ b ∈ range (q ^ 2), (‖fHatR q α 2 ((b : ℝ) + θ)‖ - 1 / (q : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand :
      ∑ b ∈ range (q ^ 2), (‖fHatR q α 2 ((b : ℝ) + θ)‖ - 1 / (q : ℝ)) ^ 2 =
        2 - 2 * twoStepL1 q α θ / (q : ℝ) := by
    have h1 : ∀ b ∈ range (q ^ 2),
        (‖fHatR q α 2 ((b : ℝ) + θ)‖ - 1 / (q : ℝ)) ^ 2 =
          ‖fHatR q α 2 ((b : ℝ) + θ)‖ ^ 2 - (2 / (q : ℝ)) * ‖fHatR q α 2 ((b : ℝ) + θ)‖ +
            1 / ((q : ℝ) ^ 2) := fun b _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_norm_fHatR_sq_eq_one hq α 2 θ]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow]
    change 1 - 2 / (q : ℝ) * twoStepL1 q α θ + (q : ℝ) ^ 2 * (1 / (q : ℝ) ^ 2) =
      2 - 2 * twoStepL1 q α θ / (q : ℝ)
    field_simp [hqRne]
    ring
  have hle : twoStepL1 q α θ ≤ (q : ℝ) := by
    have : 2 * twoStepL1 q α θ / (q : ℝ) ≤ 2 := by linarith
    have : 2 * twoStepL1 q α θ ≤ 2 * (q : ℝ) := by
      rwa [div_le_iff₀ hqRpos] at this
    linarith
  by_contra hnotlt
  have heq : twoStepL1 q α θ = (q : ℝ) := le_antisymm hle (not_lt.mp hnotlt)
  have hsum0 : ∑ b ∈ range (q ^ 2), (‖fHatR q α 2 ((b : ℝ) + θ)‖ - 1 / (q : ℝ)) ^ 2 = 0 := by
    rw [hexpand, heq]
    field_simp [hqRne]
    ring
  have hconst : ∀ b ∈ range (q ^ 2), ‖fHatR q α 2 ((b : ℝ) + θ)‖ = 1 / (q : ℝ) := by
    intro b hb
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 b hb
    linarith [sq_eq_zero_iff.mp h0]
  have hphi1 : ∀ b₀ ∈ range q, phiDigit q α (((b₀ : ℝ) + θ) / (q : ℝ)) ^ 2 = 1 / (q : ℝ) := by
    intro b₀ hb₀
    have hsum_b1 :
        ∑ b₁ ∈ range q, ‖fHatR q α 2 (((b₁ * q + b₀ : ℕ) : ℝ) + θ)‖ ^ 2 = 1 / (q : ℝ) := by
      have hterm : ∀ b₁ ∈ range q,
          ‖fHatR q α 2 (((b₁ * q + b₀ : ℕ) : ℝ) + θ)‖ ^ 2 = 1 / ((q : ℝ) ^ 2) := by
        intro b₁ hb₁
        have hlt : b₁ * q + b₀ < q ^ 2 := by
          have hb0' : b₀ < q := Finset.mem_range.mp hb₀
          have hb1' : b₁ + 1 ≤ q := Finset.mem_range.mp hb₁
          nlinarith [sq q]
        rw [hconst (b₁ * q + b₀) (Finset.mem_range.mpr hlt)]
        ring
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hqRne]
    have hsum_b1' :
        ∑ b₁ ∈ range q, ‖fHatR q α 2 (((b₁ * q + b₀ : ℕ) : ℝ) + θ)‖ ^ 2 =
          phiDigit q α (((b₀ : ℝ) + θ) / (q : ℝ)) ^ 2 := by
      have hterm : ∀ b₁ ∈ range q,
          ‖fHatR q α 2 (((b₁ * q + b₀ : ℕ) : ℝ) + θ)‖ ^ 2 =
            phiDigit q α (((b₀ : ℝ) + θ) / (q : ℝ)) ^ 2 *
              phiDigit q α ((((b₀ : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ)) + (b₁ : ℝ) / (q : ℝ)) ^ 2 := by
        intro b₁ _
        rw [norm_fHatR_eq_prod_phi hq, Finset.prod_range_succ, Finset.prod_range_one, mul_pow]
        have harg1 : (((b₁ * q + b₀ : ℕ) : ℝ) + θ) / (q ^ 1 : ℝ) =
            ((b₀ : ℝ) + θ) / (q : ℝ) + (b₁ : ℤ) := by
          push_cast; field_simp [hqRne]; ring
        have harg2 : (((b₁ * q + b₀ : ℕ) : ℝ) + θ) / (q ^ 2 : ℝ) =
            ((b₀ : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ) + (b₁ : ℝ) / (q : ℝ) := by
          push_cast; field_simp [hqRne]; ring
        rw [harg1, phiDigit_periodic, harg2]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_phiDigit_sq_eq_one hq, mul_one]
    linarith
  have hphi2 : ∀ b ∈ range (q ^ 2), phiDigit q α (((b : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ)) ^ 2 = 1 / (q : ℝ) := by
    intro b hb
    have hprod := hconst b hb
    rw [norm_fHatR_eq_prod_phi hq, Finset.prod_range_succ, Finset.prod_range_one] at hprod
    have hsq : phiDigit q α (((b : ℝ) + θ) / (q ^ 1 : ℝ)) ^ 2 *
        phiDigit q α (((b : ℝ) + θ) / (q ^ 2 : ℝ)) ^ 2 = 1 / ((q : ℝ) ^ 2) := by
      have := congrArg (fun z : ℝ => z ^ 2) hprod
      simpa [mul_pow] using this
    have hb_mod : phiDigit q α (((b : ℝ) + θ) / (q ^ 1 : ℝ)) ^ 2 = 1 / (q : ℝ) := by
      have harg : (((b : ℝ) + θ) / (q ^ 1 : ℝ)) =
          (((b % q : ℕ) : ℝ) + θ) / (q : ℝ) + ((b / q : ℕ) : ℤ) := by
        have hdm := Nat.div_add_mod b q
        have hdmR : (b : ℝ) = (q : ℝ) * (b / q : ℕ) + (b % q : ℕ) := by exact_mod_cast hdm.symm
        rw [hdmR, pow_one, Int.cast_natCast]
        field_simp [hqRne]; ring
      rw [harg, phiDigit_periodic]
      exact hphi1 (b % q) (Finset.mem_range.mpr (Nat.mod_lt b (by omega)))
    rw [hb_mod] at hsq
    have hinv_ne : (1 / (q : ℝ)) ≠ 0 := by positivity
    have : phiDigit q α (((b : ℝ) + θ) / (q ^ 2 : ℝ)) ^ 2 = 1 / (q : ℝ) := by
      have hmul_eq : (1 / (q : ℝ)) * (phiDigit q α (((b : ℝ) + θ) / (q ^ 2 : ℝ)) ^ 2) =
          (1 / (q : ℝ)) * (1 / (q : ℝ)) := by
        rw [hsq]; ring
      exact mul_left_cancel₀ hinv_ne hmul_eq
    simpa [Nat.cast_pow] using this
  -- Orthogonality against eAdd ((q - 1) * (b + θ) / q^2) yields eAdd (α * (q - 1)) = 0
  have hzero :
      ∑ b ∈ range (q ^ 2),
        (((phiDigit q α (((b : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) - 1 / (q : ℂ)) *
          eAdd (((q - 1 : ℕ) : ℝ) * ((b : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [hphi2 b hb]
    simp
  have heval :
      ∑ b ∈ range (q ^ 2),
        (((phiDigit q α (((b : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) - 1 / (q : ℂ)) *
          eAdd (((q - 1 : ℕ) : ℝ) * ((b : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ)) =
        eAdd (α * ((q - 1 : ℕ) : ℝ)) := by
    have hq2pos : 0 < q ^ 2 := by positivity
    have hsub :
        ∑ b ∈ range (q ^ 2),
          (((phiDigit q α (((b : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) - 1 / (q : ℂ)) *
            eAdd (((q - 1 : ℕ) : ℝ) * ((b : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ)) =
        (∑ b ∈ range (q ^ 2),
          ((phiDigit q α (((b : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) *
            eAdd (((q - 1 : ℕ) : ℝ) * ((b : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ))) -
        (1 / (q : ℂ)) *
          ∑ b ∈ range (q ^ 2),
            eAdd (((q - 1 : ℕ) : ℝ) * ((b : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsecond :
        ∑ b ∈ range (q ^ 2),
          eAdd (((q - 1 : ℕ) : ℝ) * ((b : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ)) = 0 := by
      have hfac :
          ∑ b ∈ range (q ^ 2),
            eAdd (((q - 1 : ℕ) : ℝ) * ((b : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ)) =
          eAdd (((q - 1 : ℕ) : ℝ) * θ / ((q ^ 2 : ℕ) : ℝ)) *
            ∑ b ∈ range (q ^ 2), eAdd ((((q - 1 : ℕ) : ℤ) : ℝ) * (b : ℝ) / ((q ^ 2 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← eAdd_add]; congr 1; push_cast; ring
      rw [hfac, sum_eAdd_div_eq_ite (q ^ 2) hq2pos ((q - 1 : ℕ) : ℤ)]
      have hndvd : ¬ ((q ^ 2 : ℕ) : ℤ) ∣ ((q - 1 : ℕ) : ℤ) := by
        rintro ⟨k, hk⟩
        have hq1_pos : (0 : ℤ) < ((q - 1 : ℕ) : ℤ) := by omega
        have hq2_gt : ((q - 1 : ℕ) : ℤ) < ((q ^ 2 : ℕ) : ℤ) := by
          have hsq : q ^ 2 = q * q := sq q
          have h1 : q - 1 < q := by omega
          have h2 : q < q * q := by nlinarith
          have : q - 1 < q ^ 2 := by omega
          exact_mod_cast this
        have hk1 : 1 ≤ k := by nlinarith
        nlinarith
      rw [if_neg hndvd, mul_zero]
    rw [hsub, hsecond, mul_zero, sub_zero]
    have hterm : ∀ b ∈ range (q ^ 2),
        ((phiDigit q α (((b : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) *
          eAdd (((q - 1 : ℕ) : ℝ) * ((b : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ)) =
        ((1 : ℂ) / ((q : ℂ) ^ 2)) *
          ∑ d₁ ∈ range q, ∑ d₂ ∈ range q,
            eAdd (α * ((d₁ : ℤ) - (d₂ : ℤ) : ℝ)) *
              eAdd ((((q - 1 : ℕ) : ℤ) - ((d₁ : ℤ) - (d₂ : ℤ)) : ℝ) * θ / ((q ^ 2 : ℕ) : ℝ)) *
              eAdd (((((q - 1 : ℕ) : ℤ) - ((d₁ : ℤ) - (d₂ : ℤ)) : ℤ) : ℝ) * (b : ℝ) / ((q ^ 2 : ℕ) : ℝ)) := by
      intro b _
      set t := ((b : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ)
      have hsq : ((phiDigit q α t ^ 2 : ℝ) : ℂ) = phiC q α t * star (phiC q α t) := by
        unfold phiDigit
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq]
      unfold phiC
      rw [star_mul', Complex.star_def, map_div₀, map_one, Complex.conj_natCast, map_sum]
      have hst : ∀ d₂ ∈ range q,
          (starRingEnd ℂ) (eAdd ((α - t) * (d₂ : ℝ))) = eAdd (-((α - t) * (d₂ : ℝ))) :=
        fun d₂ _ => star_eAdd _
      rw [Finset.sum_congr rfl hst]
      have hmul :
          (1 : ℂ) / (q : ℂ) * (∑ d₁ ∈ range q, eAdd ((α - t) * (d₁ : ℝ))) *
            (((1 : ℂ) / (q : ℂ)) * (∑ d₂ ∈ range q, eAdd (-((α - t) * (d₂ : ℝ))))) *
            eAdd (((q - 1 : ℕ) : ℝ) * t) =
          ((1 : ℂ) / ((q : ℂ) ^ 2)) *
            ∑ d₁ ∈ range q, ∑ d₂ ∈ range q,
              (eAdd ((α - t) * (d₁ : ℝ)) * eAdd (-((α - t) * (d₂ : ℝ)))) *
                eAdd (((q - 1 : ℕ) : ℝ) * t) := by
        have hdist :
            (∑ d₁ ∈ range q, eAdd ((α - t) * (d₁ : ℝ))) *
              (∑ d₂ ∈ range q, eAdd (-((α - t) * (d₂ : ℝ)))) *
              eAdd (((q - 1 : ℕ) : ℝ) * t) =
            ∑ d₁ ∈ range q, ∑ d₂ ∈ range q,
              (eAdd ((α - t) * (d₁ : ℝ)) * eAdd (-((α - t) * (d₂ : ℝ)))) *
                eAdd (((q - 1 : ℕ) : ℝ) * t) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        calc _ = ((1 : ℂ) / ((q : ℂ) ^ 2)) *
              ((∑ d₁ ∈ range q, eAdd ((α - t) * (d₁ : ℝ))) *
                (∑ d₂ ∈ range q, eAdd (-((α - t) * (d₂ : ℝ)))) *
                eAdd (((q - 1 : ℕ) : ℝ) * t)) := by ring
          _ = _ := by rw [hdist]
      have harg_t : ((q - 1 : ℕ) : ℝ) * ((b : ℝ) + θ) / ((q ^ 2 : ℕ) : ℝ) =
          ((q - 1 : ℕ) : ℝ) * t := by simp only [t]; ring
      rw [harg_t, hmul]
      refine congrArg (fun z : ℂ => ((1 : ℂ) / ((q : ℂ) ^ 2)) * z) ?_
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
      rw [← eAdd_add, ← eAdd_add, ← eAdd_add, ← eAdd_add]
      refine congrArg eAdd ?_
      simp only [t]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ d₁ ∈ range q,
        ∑ b ∈ range (q ^ 2), ∑ d₂ ∈ range q,
          eAdd (α * ((d₁ : ℤ) - (d₂ : ℤ) : ℝ)) *
            eAdd ((((q - 1 : ℕ) : ℤ) - ((d₁ : ℤ) - (d₂ : ℤ)) : ℝ) * θ / ((q ^ 2 : ℕ) : ℝ)) *
            eAdd (((((q - 1 : ℕ) : ℤ) - ((d₁ : ℤ) - (d₂ : ℤ)) : ℤ) : ℝ) * (b : ℝ) / ((q ^ 2 : ℕ) : ℝ)) =
        if d₁ = q - 1 then (q : ℂ) ^ 2 * eAdd (α * ((q - 1 : ℕ) : ℝ)) else 0 := by
      intro d₁ hd₁
      have hd₁lt : d₁ < q := Finset.mem_range.mp hd₁
      rw [Finset.sum_comm]
      have h2 : ∀ d₂ ∈ range q,
          ∑ b ∈ range (q ^ 2),
            eAdd (α * ((d₁ : ℤ) - (d₂ : ℤ) : ℝ)) *
              eAdd ((((q - 1 : ℕ) : ℤ) - ((d₁ : ℤ) - (d₂ : ℤ)) : ℝ) * θ / ((q ^ 2 : ℕ) : ℝ)) *
              eAdd (((((q - 1 : ℕ) : ℤ) - ((d₁ : ℤ) - (d₂ : ℤ)) : ℤ) : ℝ) * (b : ℝ) / ((q ^ 2 : ℕ) : ℝ)) =
          if d₁ = q - 1 ∧ d₂ = 0 then (q : ℂ) ^ 2 * eAdd (α * ((q - 1 : ℕ) : ℝ)) else 0 := by
        intro d₂ hd₂
        have hd₂lt : d₂ < q := Finset.mem_range.mp hd₂
        rw [← Finset.mul_sum, sum_eAdd_div_eq_ite (q ^ 2) hq2pos (((q - 1 : ℕ) : ℤ) - ((d₁ : ℤ) - (d₂ : ℤ)))]
        have hdvd_iff : ((q ^ 2 : ℕ) : ℤ) ∣ (((q - 1 : ℕ) : ℤ) - ((d₁ : ℤ) - (d₂ : ℤ))) ↔
            d₁ = q - 1 ∧ d₂ = 0 := by
          constructor
          · rintro ⟨k, hk⟩
            have hge0 : (0 : ℤ) ≤ ((q - 1 : ℕ) : ℤ) - ((d₁ : ℤ) - (d₂ : ℤ)) := by omega
            have hlt : ((q - 1 : ℕ) : ℤ) - ((d₁ : ℤ) - (d₂ : ℤ)) < ((q ^ 2 : ℕ) : ℤ) := by
              have hsq : q ^ 2 = q * q := sq q
              have h2q : 2 * q ≤ q * q := by nlinarith
              have : 2 * (q - 1) < q ^ 2 := by omega
              omega
            have hk0 : k = 0 := by nlinarith
            rw [hk0, mul_zero] at hk
            omega
          · rintro ⟨rfl, rfl⟩; simp
        by_cases hA : ((q ^ 2 : ℕ) : ℤ) ∣ (((q - 1 : ℕ) : ℤ) - ((d₁ : ℤ) - (d₂ : ℤ)))
        · have hB : d₁ = q - 1 ∧ d₂ = 0 := hdvd_iff.mp hA
          rw [if_pos hA, if_pos hB]
          rcases hB with ⟨rfl, rfl⟩
          simp only [Int.cast_natCast, Nat.cast_zero, Int.cast_zero, Nat.cast_pow]
          have h0 : ((q - 1 : ℕ) : ℝ) - ((q - 1 : ℕ) : ℝ) = 0 := sub_self _
          have h1 : (((q - 1 : ℕ) : ℝ) - (0 : ℝ)) = ((q - 1 : ℕ) : ℝ) := sub_zero _
          rw [h1, h0, zero_mul, zero_div, eAdd_zero, mul_one]
          ring
        · have hB : ¬ (d₁ = q - 1 ∧ d₂ = 0) := fun h => hA (hdvd_iff.mpr h)
          rw [if_neg hA, if_neg hB, mul_zero]
      rw [Finset.sum_congr rfl h2]
      by_cases hd₁eq : d₁ = q - 1
      · subst hd₁eq
        have h0mem : 0 ∈ range q := Finset.mem_range.mpr (by omega)
        simp [h0mem]
      · simp [hd₁eq]
    rw [Finset.sum_congr rfl hinner]
    have hmem : q - 1 ∈ range q := Finset.mem_range.mpr (by omega)
    simp only [Finset.sum_ite_eq', hmem, ite_true]
    field_simp [hqCne]
  have h1 : eAdd (α * ((q - 1 : ℕ) : ℝ)) = 0 := heval.symm.trans hzero
  have hnorm := congrArg norm h1
  rw [norm_eAdd, norm_zero] at hnorm
  norm_num at hnorm

private lemma twoStepL1_periodic_int {q : ℕ} (hq : 2 ≤ q) (α θ : ℝ) (k : ℤ) :
    twoStepL1 q α (θ + k) = twoStepL1 q α θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h : θ + ((n : ℤ) + 1 : ℤ) = (θ + (n : ℤ)) + 1 := by push_cast; ring
    rw [h, twoStepL1_periodic hq, ih]
  | pred n ih =>
    have h : θ + (-(n : ℤ) : ℤ) = (θ + (-(n : ℤ) - 1 : ℤ)) + 1 := by push_cast; ring
    have h2 := twoStepL1_periodic hq α (θ + (-(n : ℤ) - 1 : ℤ))
    rw [← h] at h2
    exact h2.symm.trans ih

theorem l1_fHat_bound {q : ℕ} (hq : 2 ≤ q) (α : ℝ) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧
      ∀ μ : ℕ, ∑ h ∈ range (q ^ μ), ‖fHat q α μ (h : ℤ)‖ ≤
        (q : ℝ) * ((q ^ μ : ℕ) : ℝ) ^ ((1 - δ₁) / 2) := by
  have hcont : ContinuousOn (twoStepL1 q α) (Set.Icc (0 : ℝ) 1) :=
    (twoStepL1_continuous q α hq).continuousOn
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  rcases isCompact_Icc.exists_isMaxOn hne hcont with ⟨θ₀, _, hmax⟩
  have hlt : twoStepL1 q α θ₀ < (q : ℝ) := twoStepL1_lt_q hq α θ₀
  have hqRpos : (0 : ℝ) < q := by positivity
  set γ₁ : ℝ := max (twoStepL1 q α θ₀ / (q : ℝ)) (1 / 2)
  have hγ_ge_half : (1 : ℝ) / 2 ≤ γ₁ := le_max_right _ _
  have hγ_pos : 0 < γ₁ := by linarith
  have hγ_lt_one : γ₁ < 1 := by
    apply max_lt
    · rwa [div_lt_one hqRpos]
    · norm_num
  have hbound_all : ∀ θ : ℝ, twoStepL1 q α θ ≤ γ₁ * (q : ℝ) := by
    intro θ
    set θ' : ℝ := θ - (Int.floor θ : ℝ)
    have hmem : θ' ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg θ, le_of_lt (Int.fract_lt_one θ)⟩
    have hper : twoStepL1 q α θ = twoStepL1 q α θ' := by
      have heq : θ = θ' + (Int.floor θ : ℤ) := by simp [θ']
      rw [heq, twoStepL1_periodic_int hq]
    rw [hper]
    calc twoStepL1 q α θ' ≤ twoStepL1 q α θ₀ := hmax hmem
      _ = (twoStepL1 q α θ₀ / (q : ℝ)) * (q : ℝ) := by field_simp
      _ ≤ γ₁ * (q : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hqRpos)
  have hind : ∀ μ : ℕ, ∑ h ∈ range (q ^ μ), ‖fHat q α μ (h : ℤ)‖ ≤
      (q : ℝ) * (γ₁ * (q : ℝ)) ^ (μ / 2) := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | ind μ ih =>
      match μ with
      | 0 =>
        simp only [pow_zero, range_one, sum_singleton, fHat_eq_fHatR, fHatR_zero,
          norm_one, Nat.zero_div, mul_one]
        exact_mod_cast (by omega : 1 ≤ q)
      | 1 =>
        have h12 : (1 : ℕ) / 2 = 0 := by decide
        rw [pow_one, h12, pow_zero, mul_one]
        calc ∑ h ∈ range q, ‖fHat q α 1 (h : ℤ)‖
            ≤ ∑ _h ∈ range q, (1 : ℝ) := by
              refine Finset.sum_le_sum fun h _ => ?_
              rw [norm_fHat_eq_prod_phi hq, Finset.prod_range_one]
              exact phiDigit_le_one hq _ _
          _ = (q : ℝ) := by simp
      | μ + 2 =>
        have hqpow : q ^ (μ + 2) = q ^ 2 * q ^ μ := by rw [pow_add, mul_comm]
        rw [hqpow, sum_range_mul, Finset.sum_comm]
        have hinner : ∀ a ∈ range (q ^ μ),
            ∑ b ∈ range (q ^ 2), ‖fHat q α (μ + 2) ((b * q ^ μ + a : ℕ) : ℤ)‖ =
              ‖fHat q α μ (a : ℤ)‖ * twoStepL1 q α ((a : ℝ) / ((q ^ μ : ℕ) : ℝ)) := by
          intro a _
          unfold twoStepL1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [norm_fHat_eq_prod_phi hq, norm_fHat_eq_prod_phi hq, norm_fHatR_eq_prod_phi hq,
            Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
            Finset.prod_range_one, mul_assoc]
          have hprod_left :
              ∏ j ∈ range μ, phiDigit q α ((((b * q ^ μ + a : ℕ) : ℤ) : ℝ) / (q ^ (j + 1) : ℝ)) =
              ∏ j ∈ range μ, phiDigit q α (((a : ℤ) : ℝ) / (q ^ (j + 1) : ℝ)) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hjlt : j < μ := Finset.mem_range.mp hj
            have hqRne : (q : ℝ) ≠ 0 := ne_of_gt hqRpos
            have hpowne : (q ^ (j + 1) : ℝ) ≠ 0 := pow_ne_zero _ hqRne
            have harg : (((b * q ^ μ + a : ℕ) : ℤ) : ℝ) / (q ^ (j + 1) : ℝ) =
                ((a : ℤ) : ℝ) / (q ^ (j + 1) : ℝ) + ((b * q ^ (μ - (j + 1)) : ℕ) : ℤ) := by
              have hexp : q ^ μ = q ^ (μ - (j + 1)) * q ^ (j + 1) := by
                rw [← pow_add, Nat.sub_add_cancel (by omega)]
              rw [hexp]
              push_cast
              field_simp [hpowne]
              ring
            rw [harg, phiDigit_periodic]
          have harg1 : (((b * q ^ μ + a : ℕ) : ℤ) : ℝ) / (q ^ (μ + 1) : ℝ) =
              ((b : ℝ) + (a : ℝ) / ((q ^ μ : ℕ) : ℝ)) / (q ^ 1 : ℝ) := by
            have hqRne : (q : ℝ) ≠ 0 := ne_of_gt hqRpos
            have hqpowne : (q ^ μ : ℝ) ≠ 0 := pow_ne_zero _ hqRne
            push_cast
            rw [pow_succ]
            field_simp [hqRne, hqpowne]
          have harg2 : (((b * q ^ μ + a : ℕ) : ℤ) : ℝ) / (q ^ (μ + 1 + 1) : ℝ) =
              ((b : ℝ) + (a : ℝ) / ((q ^ μ : ℕ) : ℝ)) / (q ^ 2 : ℝ) := by
            have hqRne : (q : ℝ) ≠ 0 := ne_of_gt hqRpos
            have hqpowne : (q ^ μ : ℝ) ≠ 0 := pow_ne_zero _ hqRne
            push_cast
            rw [pow_succ, pow_succ, sq]
            field_simp [hqRne, hqpowne]
          rw [hprod_left, harg1, harg2]
        rw [Finset.sum_congr rfl hinner]
        have hstep :
            ∑ a ∈ range (q ^ μ), ‖fHat q α μ (a : ℤ)‖ * twoStepL1 q α ((a : ℝ) / ((q ^ μ : ℕ) : ℝ)) ≤
              (γ₁ * (q : ℝ)) * ∑ a ∈ range (q ^ μ), ‖fHat q α μ (a : ℤ)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hbound_all _) (norm_nonneg _)
        have hih := ih μ (by omega)
        have hγq_nonneg : 0 ≤ γ₁ * (q : ℝ) := by positivity
        have hdiv : (μ + 2) / 2 = μ / 2 + 1 := by omega
        rw [hdiv, pow_succ]
        calc _ ≤ (γ₁ * (q : ℝ)) * ((q : ℝ) * (γ₁ * (q : ℝ)) ^ (μ / 2)) :=
              le_trans hstep (mul_le_mul_of_nonneg_left hih hγq_nonneg)
          _ = (q : ℝ) * ((γ₁ * (q : ℝ)) ^ (μ / 2) * (γ₁ * (q : ℝ))) := by ring
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  set δ₁ : ℝ := -Real.log γ₁ / Real.log (q : ℝ)
  have hδ₁_pos : 0 < δ₁ := by
    have hlogγ_neg : Real.log γ₁ < 0 := Real.log_neg hγ_pos hγ_lt_one
    exact div_pos (neg_pos.mpr hlogγ_neg) hlogq_pos
  have hδ₁_le_one : δ₁ ≤ 1 := by
    rw [div_le_one hlogq_pos]
    have h1 : (1 : ℝ) / (q : ℝ) ≤ γ₁ := by
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
      linarith
    have h2 : Real.log (1 / (q : ℝ)) ≤ Real.log γ₁ := Real.log_le_log (by positivity) h1
    rw [one_div, Real.log_inv] at h2
    linarith
  refine ⟨δ₁, hδ₁_pos, hδ₁_le_one, fun μ => ?_⟩
  have hγq_ge_one : 1 ≤ γ₁ * (q : ℝ) := by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hγq_eq : γ₁ * (q : ℝ) = (q : ℝ) ^ (1 - δ₁) := by
    rw [Real.rpow_def_of_pos hqRpos]
    have hexp : Real.log (q : ℝ) * (1 - δ₁) = Real.log (γ₁ * (q : ℝ)) := by
      rw [Real.log_mul (ne_of_gt hγ_pos) (ne_of_gt hqRpos)]
      simp only [δ₁]
      field_simp [ne_of_gt hlogq_pos]
      ring
    rw [hexp, Real.exp_log (by positivity)]
  calc ∑ h ∈ range (q ^ μ), ‖fHat q α μ (h : ℤ)‖
      ≤ (q : ℝ) * (γ₁ * (q : ℝ)) ^ (μ / 2) := hind μ
    _ ≤ (q : ℝ) * (γ₁ * (q : ℝ)) ^ ((μ : ℝ) / 2) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hqRpos)
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le hγq_ge_one
        have hle : (μ / 2 : ℕ) * 2 ≤ μ := Nat.div_mul_le_self μ 2
        have hleR : ((μ / 2 : ℕ) : ℝ) * 2 ≤ (μ : ℝ) := by exact_mod_cast hle
        linarith
    _ = (q : ℝ) * ((q ^ μ : ℕ) : ℝ) ^ ((1 - δ₁) / 2) := by
        congr 1
        rw [hγq_eq, ← Real.rpow_mul (le_of_lt hqRpos)]
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hqRpos)]
        congr 1
        ring

end

end BealDigitMR
