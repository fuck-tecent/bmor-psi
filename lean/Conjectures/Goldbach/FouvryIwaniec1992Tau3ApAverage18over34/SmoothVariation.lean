import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.SmoothDefs

/-! Uniform variation of the smoothed Fourier weights in the reciprocal modulus.
We lift both signs of the integer frequency before comparing distinct moduli. -/

noncomputable section
open Finset
namespace Dwork.Tau.Mean.Abel

private lemma exp_lip (x y : ℝ) :
    ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ ‖x - y‖ := by
  have h : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      (Complex.exp (Complex.I * ↑(x-y)) - 1) * Complex.exp (Complex.I * y) := by
    rw [sub_mul, one_mul, ← Complex.exp_add, ← mul_add, Complex.ofReal_sub, sub_add_cancel]
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma phase_lift (q : ℕ) [NeZero q] (x : ℕ) (t : ℤ) :
    phase (-(x : ZMod q) * (t : ZMod q)) =
      Complex.exp (Complex.I * ↑(2 * Real.pi * (-(x : ℝ)) * t * (q : ℝ)⁻¹)) := by
  unfold phase
  rw [show -(x : ZMod q) * (t : ZMod q) = ((-(x : ℤ)*t : ℤ) : ZMod q) by simp,
    ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

variable {q r B H : ℕ} [NeZero q] [NeZero r]

private lemma phase_lip {x : ℕ} (hx : x ≤ B) {t : ℤ} (ht : |(t : ℝ)| ≤ H) :
    ‖phase (-(x : ZMod q) * (t : ZMod q)) - phase (-(x : ZMod r) * (t : ZMod r))‖ ≤
      2 * Real.pi * B * H * |(q : ℝ)⁻¹ - (r : ℝ)⁻¹| := by
  rw [phase_lift, phase_lift]
  refine (exp_lip _ _).trans ?_
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (x : ℝ))]
  gcongr

private lemma coef_lip {I : Finset ℕ} (hI : ∀ x ∈ I, x ≤ B)
    {t : ℤ} (ht : |(t : ℝ)| ≤ H) :
    ‖coef I (t : ZMod q) - coef I (t : ZMod r)‖ ≤
      I.card * (2 * Real.pi * B * H * |(q : ℝ)⁻¹ - (r : ℝ)⁻¹|) := by
  unfold coef
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum (s := I) fun x hx => phase_lip (q := q) (r := r) (hI x hx) ht)

/-- Change one factor at a time. -/
lemma prod_diff (x y u v : ℂ) :
    ‖x*u-y*v‖ ≤ ‖x-y‖ * ‖u‖ + ‖y‖ * ‖u-v‖ := by
  rw [← norm_mul, ← norm_mul]
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  congr 1
  ring

private lemma pow_diff {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (m : ℕ) :
    ‖x^m - y^m‖ ≤ (m : ℝ) * ‖x-y‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    refine (prod_diff _ _ _ _).trans ?_
    have hy' : ‖y^m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy
    calc
      _ ≤ (m : ℝ) * ‖x-y‖ * 1 + 1 * ‖x-y‖ := by gcongr
      _ = _ := by push_cast; ring

variable {L : ℕ}

private lemma shift_norm (hL : 1 ≤ L) (z : ZMod q) :
    ‖coef (Icc 1 L) z / (L : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_natCast, div_le_one (by positivity : 0 < (L:ℝ))]
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using norm_coef_le_card (Icc 1 L) z

private lemma shift_lip (hL : 1 ≤ L) (hLB : L ≤ B) {t : ℕ} (ht : t ≤ H) :
    ‖coef (Icc 1 L) (-(t : ZMod q)) / (L : ℂ) -
      coef (Icc 1 L) (-(t : ZMod r)) / (L : ℂ)‖ ≤
        2 * Real.pi * B * H * |(q : ℝ)⁻¹ - (r : ℝ)⁻¹| := by
  rw [← sub_div, norm_div, Complex.norm_natCast,
    div_le_iff₀ (by positivity : 0 < (L:ℝ)), mul_comm]
  have ht' : |((-(t:ℤ) : ℤ):ℝ)| ≤ H := by simpa using ht
  have hI : ∀ x ∈ Icc 1 L, x ≤ B := fun _ hx => (mem_Icc.mp hx).2.trans hLB
  simpa only [Int.cast_neg, Int.cast_natCast, Nat.card_Icc, Nat.add_sub_cancel] using
    coef_lip (q := q) (r := r) hI ht'

theorem weight_le_card (I : Finset ℕ) (hL : 1 ≤ L) (m : ℕ) (t : ZMod q) :
    ‖weight I L m t‖ ≤ I.card := by
  rw [weight, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (shift_norm hL _))).trans (norm_coef_le_card I t)

theorem weight_lip {I : Finset ℕ} (hI : ∀ x ∈ I, x ≤ B)
    (hL : 1 ≤ L) (hLB : L ≤ B) (m : ℕ) {t : ℕ} (ht : t ≤ H) :
    ‖weight I L m (t : ZMod q) - weight I L m (t : ZMod r)‖ ≤
      I.card * ((m:ℝ)+1) * (2 * Real.pi * B * H * |(q : ℝ)⁻¹ - (r : ℝ)⁻¹|) := by
  have ht' : |((t:ℤ):ℝ)| ≤ H := by simpa using ht
  have hfirst := coef_lip (q := q) (r := r) hI ht'
  simp only [Int.cast_natCast] at hfirst
  have hpow := (pow_diff (shift_norm hL (-(t : ZMod q)))
      (shift_norm hL (-(t : ZMod r))) m).trans
        (mul_le_mul_of_nonneg_left (shift_lip hL hLB ht) (by positivity))
  unfold weight
  refine (prod_diff _ _ _ _).trans ?_
  have hone : ‖(coef (Icc 1 L) (-(t : ZMod q)) / (L : ℂ))^m‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (shift_norm hL _)
  refine le_trans (add_le_add (mul_le_mul hfirst hone (norm_nonneg _) (by positivity))
    (mul_le_mul (norm_coef_le_card I _) hpow (norm_nonneg _) (by positivity))) ?_
  exact le_of_eq (by ring)

end Dwork.Tau.Mean.Abel
