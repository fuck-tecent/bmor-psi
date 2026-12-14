import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PrimeLogDefs

/-!
# Certification of the integer logarithm algorithm

The Horner step scales earlier errors by at most `1/9`, so rounding costs a
bounded number of units independently of the series length. We combine this
with Mathlib's remainder estimate `Real.sum_range_sub_log_div_le` for the odd
power series. The last step undoes the binary normalization.
-/

namespace CesOsc

open Fixed

namespace PrimeLog

/-- The polynomial remaining after removing the first `i` odd coefficients
and factoring out the corresponding odd power of `x`. -/
private noncomputable def poly (x : ℝ) (i len : ℕ) : ℝ :=
  ∑ u ∈ Finset.range len, (x^2)^u / ((2 * (i + u) + 1 : ℕ) : ℝ)

private theorem poly_succ (x : ℝ) (i j : ℕ) :
    poly x i (j + 1) = 1 / ((2 * i + 1 : ℕ) : ℝ) + x^2 * poly x (i + 1) j := by
  unfold poly
  rw [Finset.sum_range_succ', add_comm, pow_zero, Nat.add_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [show i + (u + 1) = i + 1 + u by omega, pow_succ', mul_div_assoc]

/-- Propagating a three-unit bound across an integer multiply-and-divide. -/
private theorem mul_div_err {p q u : ℕ} (hq : 0 < q) {U : ℝ} (hu : |(u : ℝ) - U| ≤ 3) :
    |((p * u / q : ℕ) : ℝ) - (p : ℝ) / q * U| ≤ 1 + (p : ℝ) / q * 3 := by
  refine (abs_sub_le _ (((p * u : ℕ) : ℝ) / q) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    exact (div_bound _ _ hq).le
  · rw [Nat.cast_mul, mul_div_right_comm, ← mul_sub, abs_mul, abs_of_nonneg
      (show 0 ≤ (p : ℝ) / q by positivity)]
    exact mul_le_mul_of_nonneg_left hu (by positivity)

private theorem horner_err {a b : ℕ} (hb : 0 < b) (hx : (a : ℝ) / b ≤ 1 / 3)
    (scale m j : ℕ) (hj : j ≤ m + 1) :
    |(horner scale (a * a) (b * b) m j : ℝ) -
      scale * poly ((a : ℝ) / b) (m + 1 - j) j| ≤ 3 := by
  induction j with
  | zero => simp [horner, poly]
  | succ j ih =>
    have h := mul_div_err (p := a * a) (Nat.mul_pos hb hb) (ih (by omega))
    rw [Nat.cast_mul, Nat.cast_mul, ← sq (a : ℝ), ← sq (b : ℝ), ← div_pow,
      show m + 1 - j = m - j + 1 by omega] at h
    have hs : ((a : ℝ) / b)^2 ≤ (1 / 3 : ℝ)^2 := pow_le_pow_left₀ (by positivity) hx 2
    have hstep := (div_bound scale (2 * (m - j) + 1) (by omega)).le
    rw [abs_sub_comm] at hstep
    rw [horner, Nat.cast_add, show m + 1 - (j + 1) = m - j by omega, poly_succ, mul_add,
      ← mul_div_assoc, mul_one, mul_left_comm (scale : ℝ), add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add hstep h).trans ?_)
    linarith

private theorem round_poly (k : ℕ) {a b : ℕ} (hb : 0 < b) (hx : (a : ℝ) / b ≤ 1 / 3) :
    |(roundLog k a b : ℝ) / S k -
      2 * ((a : ℝ) / b) * poly ((a : ℝ) / b) 0 (k / 3 + 1)| ≤ 3 / (S k : ℝ) := by
  have hs := cast_S_pos k
  have h := mul_div_err (p := 2 * a) hb (horner_err hb hx (S k) (k / 3) (k / 3 + 1) le_rfl)
  rw [Nat.sub_self, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc,
    mul_left_comm _ (S k : ℝ)] at h
  rw [roundLog, div_sub' hs.ne', abs_div, abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  exact h.trans (by linarith)

private theorem poly_eq (x : ℝ) (m : ℕ) :
    x * poly x 0 m =
      ∑ i ∈ Finset.range m, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
  rw [poly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ' x (2 * i), pow_mul, ← mul_div_assoc, Nat.zero_add]
  push_cast
  rfl

private theorem tail_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 3)
    {k m : ℕ} (hm : k ≤ 3 * m) :
    |2 * x * poly x 0 m - Real.log ((1+x)/(1-x))| ≤ 1 / (S k : ℝ) := by
  have h1 : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have hs : x^2 ≤ (1 / 3 : ℝ)^2 := pow_le_pow_left₀ hx hx' 2
  have hpow : (x^2)^m ≤ 1 / (S k : ℝ) := by
    calc
      _ ≤ ((2 : ℝ)^3)⁻¹ ^ m := pow_le_pow_left₀ (sq_nonneg x) (by linarith) _
      _ = 1 / (2 : ℝ)^(3*m) := by rw [inv_pow, ← pow_mul, one_div]
      _ ≤ 1 / (S k : ℝ) := by
        refine div_le_div_of_nonneg_left zero_le_one (cast_S_pos _) ?_
        simp only [S, Nat.cast_pow, Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) hm
  have hfrac : x / (1-x^2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - x^2)]
    linarith
  have h := Real.sum_range_sub_log_div_le h1 m
  rw [← poly_eq, abs_of_nonneg hx, pow_succ, pow_mul, mul_div_assoc] at h
  rw [show 2 * x * poly x 0 m - Real.log ((1+x)/(1-x)) =
    -2 * (1/2 * Real.log ((1+x)/(1-x)) - x * poly x 0 m) by ring, abs_mul]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
  have hprod := mul_le_mul hpow hfrac
    (div_nonneg hx (by linarith)) (one_div_nonneg.mpr (cast_S_pos k).le)
  rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem roundLog_err (k : ℕ) {a b : ℕ} (hb : 0 < b) (ha : 3 * a ≤ b) :
    |(roundLog k a b : ℝ) / S k - Real.log (((b : ℝ) + a) / (b - a : ℝ))| ≤ 4 / (S k : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx : (a : ℝ) / b ≤ 1 / 3 := by
    have ha' : (3 : ℝ) * a ≤ b := by exact_mod_cast ha
    rw [div_le_iff₀ hb']
    linarith
  have he : (1 + (a : ℝ) / b) / (1 - (a : ℝ) / b) = ((b : ℝ) + a) / (b - a : ℝ) := by
    rw [← div_div_div_cancel_right₀ hb'.ne' ((b : ℝ) + a) (b - a : ℝ), add_div (b : ℝ) a,
      sub_div (b : ℝ) a,
      div_self hb'.ne']
  have ht := tail_bound (show 0 ≤ (a : ℝ) / b by positivity) hx
    (show k ≤ 3 * (k / 3 + 1) by omega)
  rw [he] at ht
  refine (abs_sub_le _ _ _).trans ((add_le_add (round_poly k hb hx) ht).trans ?_)
  rw [← add_div]
  norm_num

private theorem roundLog_two (k : ℕ) :
    |(roundLog k 1 3 : ℝ) / S k - Real.log 2| ≤ 4 / (S k : ℝ) := by
  have h := roundLog_err k (b := 3) (a := 1) (by decide) (by decide)
  norm_num at h
  exact h

private theorem roundLog_residual (k : ℕ) {n d : ℕ} (h : d ≤ n) (h' : n < 2 * d) :
    |(roundLog k (n - d) (n + d) : ℝ) / S k - Real.log ((n : ℝ) / d)| ≤ 4 / (S k : ℝ) := by
  have he : (((n + d : ℕ) : ℝ) + ((n - d : ℕ) : ℝ)) /
      (((n + d : ℕ) : ℝ) - ((n - d : ℕ) : ℝ)) = (n : ℝ) / d := by
    rw [Nat.cast_add, Nat.cast_sub h, add_add_sub_cancel,
      show (n : ℝ) + d - (n - d) = 2 * d by ring, ← two_mul]
    exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
  have hlog := roundLog_err k (a := n - d) (b := n + d) (by omega) (by omega)
  rwa [he] at hlog

end PrimeLog

open PrimeLog

/-- A uniform 52-unit error bound for all positive integers through 4096. -/
theorem abs_primeLog_sub_small (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 4096) :
    |v k 0 (primeLog k n) - Real.log (n : ℝ)| ≤ 52 / (S k : ℝ) := by
  let r := Nat.log2 n
  let d := 2 ^ r
  have hn0 : n ≠ 0 := by omega
  have hd : 0 < d := by unfold d; positivity
  have hdn : d ≤ n := (Nat.le_log2 hn0).mp le_rfl
  have hnd : n < 2 * d := by
    have h := (Nat.log2_lt hn0).mp (Nat.lt_succ_self r)
    rwa [pow_succ'] at h
  have hr : (r : ℝ) ≤ 12 := by
    have h : r < 13 := (Nat.log2_lt hn0).mpr (by norm_num; omega)
    exact_mod_cast (show r ≤ 12 by omega)
  have h := roundLog_residual k hdn hnd
  rw [Real.log_div (by positivity) (by positivity), show (d : ℝ) = (2 : ℝ) ^ r by
    simp [d], Real.log_pow] at h
  have hmul := mul_le_mul_of_nonneg_left (roundLog_two k) (Nat.cast_nonneg r)
  have hmul' : (r : ℝ) * (4 / (S k : ℝ)) ≤ 12 * (4 / (S k : ℝ)) :=
    mul_le_mul_of_nonneg_right hr (div_nonneg (by norm_num) (cast_S_pos _).le)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r), ← abs_mul] at hmul
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)] at hmul
  have he : v k 0 (primeLog k n) - Real.log (n : ℝ) =
      (r : ℝ) * ((roundLog k 1 3 : ℝ) / S k - Real.log 2) +
        ((roundLog k (n - d) (n + d) : ℝ) / S k -
          (Real.log (n : ℝ) - (r : ℝ) * Real.log 2)) := by
    simp only [v, primeLog, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_mul, d, r]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (hmul.trans hmul') h).trans ?_)
  exact le_of_eq (by ring)

theorem abs_primeLog_sub (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 4096) :
    |v k 0 (primeLog k n) - Real.log (n : ℝ)| ≤ 10000 / (S k : ℝ) :=
  (abs_primeLog_sub_small k hn hn').trans
    (div_le_div_of_nonneg_right (by norm_num) (cast_S_pos k).le)

end CesOsc
