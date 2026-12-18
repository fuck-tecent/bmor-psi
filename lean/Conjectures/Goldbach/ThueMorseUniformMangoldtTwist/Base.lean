import Mathlib

/- Adapted from MauduitRivat2010SumOfDigitsPrimesGelfond in goldbach-proofs,
   Apache-2.0, revision c16c29f20. Uniform linear twist and explicit binary rates. -/
open scoped BigOperators
open Finset
namespace UniformTM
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
  eAdd ((1 / 2) * (sumDigits q n : ℝ) + α * n)

def fTrunc (q : ℕ) (α : ℝ) (μ : ℕ) (n : ℕ) : ℂ :=
  fDigit q α (n % q ^ μ)

lemma norm_fDigit (q : ℕ) (α : ℝ) (n : ℕ) : ‖fDigit q α n‖ = 1 :=
  norm_eAdd _

lemma norm_fTrunc (q : ℕ) (α : ℝ) (μ n : ℕ) : ‖fTrunc q α μ n‖ = 1 :=
  norm_eAdd _

lemma fDigit_mul_pow_add {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (k a b : ℕ) (hb : b < q ^ k) :
    fDigit q α (a * q ^ k + b) = fDigit q (α * q ^ k) a * fDigit q α b := by
  unfold fDigit
  rw [sumDigits_mul_pow_add hq k a b hb, ← eAdd_add]
  congr 1
  push_cast
  ring

def fHat (q : ℕ) (α : ℝ) (μ : ℕ) (h : ℤ) : ℂ :=
  ((1 : ℂ) / (q ^ μ : ℂ)) *
    ∑ x ∈ range (q ^ μ), fDigit q α x * eAdd (-(h : ℝ) * (x : ℝ) / (q ^ μ : ℝ))

lemma sum_range_mul {α : Type*} [AddCommMonoid α] (a b : ℕ) (g : ℕ → α) :
    ∑ x ∈ range (a * b), g x = ∑ q ∈ range a, ∑ r ∈ range b, g (q * b + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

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

end
end UniformTM
