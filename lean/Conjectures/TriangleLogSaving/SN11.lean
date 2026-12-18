import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.TriangleLogSaving.SN7
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
open Filter MeasureTheory

/-! ### Part 1: Exponential sums and Abel summation -/

private def sn11E (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))
private def sn11P (t x : ℝ) : ℂ := Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ))
private def sn11A (t : ℝ) (n : ℕ) : ℂ := (n : ℂ) ^ (1 + (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I)

private lemma sn11Pn (t x : ℝ) : ‖sn11P t x‖ = 1 := by simp [sn11P, Complex.norm_exp]
private lemma sn11En (x : ℝ) : ‖sn11E x‖ = 1 := by simp [sn11E, Complex.norm_exp]

private lemma sn11Pow (t : ℝ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ ((t : ℂ) * Complex.I) = sn11P t x := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le, sn11P]
  push_cast
  congr 1
  ring

private lemma sn11Dist (t : ℝ) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (hd : y ≤ x + 1) :
    ‖sn11P t y - sn11P t x‖ ≤ |t| / x := by
  have hp : 0 < y := by linarith
  have he : sn11P t y - sn11P t x =
      (Complex.exp (Complex.I * ((t * (Real.log y - Real.log x) : ℝ) : ℂ)) - 1) * sn11P t x := by
    unfold sn11P
    rw [sub_mul, one_mul, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [he, norm_mul, sn11Pn, mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx hy)), div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Real.log_div hp.ne' hx.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hp hx)).trans ?_
  field_simp
  linarith

private lemma sn11Step {X : ℝ} (hx : 4 ≤ X) (t : ℝ) (n : ℕ) (hn : X / 2 ≤ (n : ℝ)) :
    ‖sn11P t n - (sn11A t n - sn11A t (n - 1))‖ ≤ 4 * |t| / X := by
  have hX : 0 < X := by linarith
  have h1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hr : -1 < ((t : ℂ) * Complex.I).re := by simp
  have he : sn11A t n - sn11A t (n - 1) =
      ∫ x : ℝ in (n : ℝ) - 1..(n : ℝ), (x : ℂ) ^ ((t : ℂ) * Complex.I) := by
    rw [integral_cpow (Or.inl hr), add_comm _ (1 : ℂ), sub_div]
    simp only [sn11A, Nat.cast_sub h1, Nat.cast_one, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_one]
  have hc : (∫ _x : ℝ in (n : ℝ) - 1..(n : ℝ), sn11P t n) = sn11P t n := by
    rw [intervalIntegral.integral_const, sub_sub_cancel, one_smul]
  rw [he, ← hc, ← intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_cpow' hr)]
  have hl : (n : ℝ) - 1 ≤ n := by linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * |t| / X) ?_).trans_eq
    (by rw [sub_sub_cancel, abs_one, mul_one])
  intro x hx'
  rw [Set.uIoc_of_le hl] at hx'
  obtain ⟨ha, hb⟩ := hx'
  have hxp : 0 < x := by linarith
  rw [sn11Pow _ hxp]
  refine (sn11Dist t hxp hb (by linarith)).trans ?_
  rw [div_le_div_iff₀ hxp hX]
  nlinarith [mul_le_mul_of_nonneg_left (show X ≤ 4 * x by linarith) (abs_nonneg t)]

private lemma sn11Plain {X t : ℝ} (hx : 4 ≤ X) (ht : |t| ≤ 3 * Real.sqrt X)
    {a b : ℕ} (ha : X / 2 ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ 2 * X) :
    ‖(∑ n ∈ Icc a b, sn11P t n) - (sn11A t b - sn11A t (a - 1))‖ ≤ 24 * Real.sqrt X := by
  have hp : 0 < X := by linarith
  have ha' : 1 ≤ a := by exact_mod_cast (show (1 : ℝ) ≤ a by linarith)
  have he : (∑ n ∈ Icc a b, (sn11A t n - sn11A t (n - 1))) = sn11A t b - sn11A t (a - 1) := by
    rw [show Icc a b = Ico a (b + 1) by ext n; simp only [mem_Icc, mem_Ico]; omega]
    simpa only [Nat.add_sub_cancel] using sum_Ico_sub (fun j => sn11A t (j - 1)) (show a ≤ b + 1 by omega)
  rw [← he, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 4 * |t| / X) ?_).trans ?_)
  · intro n hn
    exact sn11Step hx t n (ha.trans (Nat.cast_le.mpr (mem_Icc.mp hn).1))
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hc : ((b + 1 - a : ℕ) : ℝ) ≤ 2 * X := (Nat.cast_le.mpr (show b + 1 - a ≤ b by omega)).trans hb
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4 * |t| / X)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left ht hp.le]

private lemma sn11Abnd {X t : ℝ} (ht : 0 < t) (n : ℕ) (hn : 0 < n) (hx : (n : ℝ) ≤ 2 * X) :
    ‖sn11A t n‖ ≤ 2 * X / t := by
  have h1 : 0 < (n : ℝ) := by positivity
  have he : (n : ℂ) ^ ((t : ℂ) * Complex.I) = sn11P t n := by simpa using sn11Pow t h1
  rw [sn11A, Complex.cpow_add _ _ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0), Complex.cpow_one,
    he, norm_div, norm_mul, sn11Pn, mul_one, Complex.norm_natCast]
  have ht' := Complex.abs_im_le_norm (1 + (t : ℂ) * Complex.I)
  simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, abs_of_pos ht] at ht'
  exact div_le_div₀ (h1.le.trans hx) hx ht ht'

private lemma sn11WaveSumPos {X t : ℝ} (hx : 4 ≤ X) (ht0 : 0 < t) (ht : t ≤ 3 * Real.sqrt X)
    {a b : ℕ} (ha : X / 2 ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ 2 * X) :
    ‖∑ n ∈ Icc a b, sn11P t ((n : ℝ) / X)‖ ≤ 76 * X / t := by
  have ha' : 2 ≤ a := by exact_mod_cast (show (2 : ℝ) ≤ a by linarith)
  have hp : 0 < X := by linarith
  have he (n : ℕ) (hn : n ∈ Icc a b) : sn11P t ((n : ℝ) / X) = sn11P t n * sn11P (-t) X := by
    have hn' : 0 < n := by have := mem_Icc.mp hn; omega
    rw [sn11P, sn11P, sn11P, ← Complex.exp_add, Real.log_div (by positivity) hp.ne']
    congr 1
    push_cast
    ring
  rw [sum_congr rfl he, ← sum_mul, norm_mul, sn11Pn, mul_one]
  have h1 := sn11Plain hx (show |t| ≤ 3 * Real.sqrt X by rwa [abs_of_pos ht0]) ha hab hb
  have h2 := sn11Abnd ht0 b (by omega) hb
  have h3 := sn11Abnd ht0 (a - 1) (by omega) ((Nat.cast_le.mpr (show a - 1 ≤ b by omega)).trans hb)
  refine (norm_le_norm_sub_add _ (sn11A t b - sn11A t (a - 1))).trans
    ((add_le_add h1 ((norm_sub_le _ _).trans (add_le_add h2 h3))).trans ?_)
  have hu : 24 * Real.sqrt X ≤ 72 * X / t := by
    rw [le_div_iff₀ ht0]
    nlinarith [mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg X), Real.sq_sqrt hp.le]
  exact (add_le_add hu le_rfl).trans_eq (by ring)

private lemma sn11WaveSum {X t : ℝ} (hx : 4 ≤ X) (ht0 : t ≠ 0) (ht : |t| ≤ 3 * Real.sqrt X)
    {a b : ℕ} (ha : X / 2 ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ 2 * X) :
    ‖∑ n ∈ Icc a b, sn11P t ((n : ℝ) / X)‖ ≤ 76 * X / |t| := by
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have habs : |t| = -t := abs_of_neg hneg
    have hconj : (∑ n ∈ Icc a b, sn11P t ((n : ℝ) / X)) =
        star (∑ n ∈ Icc a b, sn11P (-t) ((n : ℝ) / X)) := by
      rw [star_sum]
      refine sum_congr rfl fun n _ => ?_
      unfold sn11P
      rw [show ∀ z : ℂ, star z = starRingEnd ℂ z from fun _ => rfl, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    rw [hconj, norm_star, habs]
    exact sn11WaveSumPos hx (neg_pos.mpr hneg) (habs ▸ ht) ha hab hb
  · rw [abs_of_pos hpos]
    exact sn11WaveSumPos hx hpos (abs_of_pos hpos ▸ ht) ha hab hb

private lemma sn11Abel {a b : ℕ} (hab : a ≤ b) (w : ℕ → ℝ) (f : ℕ → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, a ≤ i → w (i + 1) ≤ w i)
    {C : ℝ} (_hc : 0 ≤ C) (h : ∀ j, a ≤ j → j ≤ b → ‖∑ i ∈ Icc a j, f i‖ ≤ C) :
    ‖∑ i ∈ Icc a b, f i * (w i : ℂ)‖ ≤ C * w a := by
  let S (j : ℕ) := ∑ i ∈ Icc a j, f i
  let T (j : ℕ) := ∑ i ∈ Icc a j, f i * (w i : ℂ)
  have hr (j : ℕ) (ha : a ≤ j) (hj : j ≤ b) :
      ‖T j - S j * (w j : ℂ)‖ ≤ C * (w a - w j) := by
    induction j, ha using Nat.le_induction with
    | base => simp [T, S]
    | succ j h1 ih =>
      have he : Icc a (j + 1) = insert (j + 1) (Icc a j) := by
        ext; simp only [mem_insert, mem_Icc]; omega
      have hh : T (j + 1) - S (j + 1) * (w (j + 1) : ℂ) =
          (T j - S j * (w j : ℂ)) + S j * ((w j - w (j + 1) : ℝ) : ℂ) := by
        unfold T S
        rw [he, sum_insert (by simp), sum_insert (by simp), Complex.ofReal_sub]
        ring
      rw [hh]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hm j h1))]
      exact (add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_right (h j h1 (by omega))
        (sub_nonneg.mpr (hm j h1)))).trans_eq (by ring)
  refine (norm_le_norm_sub_add (T b) (S b * (w b : ℂ))).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw b)]
  exact (add_le_add (hr b hab le_rfl)
    (mul_le_mul_of_nonneg_right (h b hab le_rfl) (hw b))).trans_eq (by ring)

private lemma sn11AbelAnti {a b : ℕ} (hab : a ≤ b) (w : ℕ → ℝ) (f : ℕ → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, a ≤ i → w (i + 1) ≤ w i)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ j, a ≤ j → j ≤ b → ‖∑ i ∈ Icc a j, f i‖ ≤ C) :
    ‖∑ i ∈ Icc a b, (w i : ℂ) * f i‖ ≤ w a * C := by
  have h1 : (∑ i ∈ Icc a b, (w i : ℂ) * f i) = ∑ i ∈ Icc a b, f i * (w i : ℂ) := by
    refine sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, mul_comm]
  exact sn11Abel hab w f hw hm hc h

private lemma sn11Root {X : ℝ} (hx : 4 ≤ X) {n : ℕ} (hn : X / 2 ≤ (n : ℝ)) :
    (Real.sqrt n)⁻¹ ≤ 2 / Real.sqrt X := by
  have hp : 0 < X := by linarith
  have hn' : 0 < (n : ℝ) := by linarith
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, Real.sqrt_le_iff]
  rw [mul_pow, Real.sq_sqrt hn'.le]
  exact ⟨by positivity, by linarith⟩

private def sn11VnHyp (C : ℝ) : Prop :=
  ∀ (X y : ℝ) (a b : ℕ), 4 ≤ X → |y| ≤ 3 * Real.sqrt X →
    X / 2 ≤ (a : ℝ) → a ≤ b → (b : ℝ) ≤ 2 * X →
    ‖∑ n ∈ Icc a b, ((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) * sn11P y ((n : ℝ) / X)‖ ≤
      C * Real.sqrt X * Real.log X ^ 4

private lemma sn11MangoldtTwist {C X u : ℝ} (hc : 0 < C) (hSN7 : sn11VnHyp C)
    (hx : 4 ≤ X) (hu0 : u ≠ 0) (hu : |u| ≤ 3 * Real.sqrt X)
    {a b : ℕ} (ha : X / 2 ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ 2 * X) :
    ‖∑ n ∈ Icc a b, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        sn11P u ((n : ℝ) / X) / (Real.sqrt n : ℂ)‖ ≤
      2 * C * Real.log X ^ 4 + 152 * Real.sqrt X / |u| := by
  have hp : 0 < X := by linarith
  have hfa : ∀ j, a ≤ j → j ≤ b →
      ‖∑ n ∈ Icc a j, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * sn11P u ((n : ℝ) / X)‖ ≤
        C * Real.sqrt X * Real.log X ^ 4 + 76 * X / |u| := by
    intro j hj hj'
    have hsplit : (∑ n ∈ Icc a j, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * sn11P u ((n : ℝ) / X)) =
        (∑ n ∈ Icc a j, ((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) * sn11P u ((n : ℝ) / X)) +
        ∑ n ∈ Icc a j, sn11P u ((n : ℝ) / X) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact hSN7 X u a j hx hu ha hj ((Nat.cast_le.mpr hj').trans hb)
    · exact sn11WaveSum hx hu0 hu ha hj ((Nat.cast_le.mpr hj').trans hb)
  let w (i : ℕ) : ℝ := (Real.sqrt i)⁻¹
  have hm (i : ℕ) (hi : a ≤ i) : w (i + 1) ≤ w i := by
    have hi' : (0 : ℝ) < i := (show (0 : ℝ) < X / 2 by positivity).trans_le (ha.trans (Nat.cast_le.mpr hi))
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ i)))
  have hK : 0 ≤ C * Real.sqrt X * Real.log X ^ 4 + 76 * X / |u| := by positivity
  have hw := sn11Abel hab w
    (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * sn11P u ((n : ℝ) / X))
    (fun i => by unfold w; positivity) hm hK hfa
  have heq : (∑ n ∈ Icc a b, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      sn11P u ((n : ℝ) / X) / (Real.sqrt n : ℂ)) =
      ∑ n ∈ Icc a b, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        sn11P u ((n : ℝ) / X) * (w n : ℂ) := by
    refine sum_congr rfl fun n _ => ?_
    simp [w, div_eq_mul_inv]
  rw [heq]
  refine hw.trans ((mul_le_mul_of_nonneg_left (sn11Root hx ha) hK).trans ?_)
  have hsq : X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hp.le).symm
  have hXne : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hune : |u| ≠ 0 := abs_ne_zero.mpr hu0
  refine le_of_eq ?_
  calc
    (C * Real.sqrt X * Real.log X ^ 4 + 76 * X / |u|) * (2 / Real.sqrt X)
        = (C * Real.sqrt X * Real.log X ^ 4 + 76 * (Real.sqrt X * Real.sqrt X) / |u|) * (2 / Real.sqrt X) := by
          rw [← hsq]
    _ = 2 * C * Real.log X ^ 4 + 152 * Real.sqrt X / |u| := by
          field_simp [hXne, hune]
          ring

private lemma sn11CosSum {C X u : ℝ} (hc : 0 < C) (hSN7 : sn11VnHyp C)
    (hx : 4 ≤ X) (hu0 : 0 < u) (hu : u ≤ 3 * Real.sqrt X)
    {a b : ℕ} (ha : X / 2 ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ 2 * X) :
    ‖∑ n ∈ Icc a b, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        ((Real.cos (u * Real.log n) / Real.sqrt n : ℝ) : ℂ)‖ ≤
      2 * C * Real.log X ^ 4 + 152 * Real.sqrt X / u := by
  have hp : 0 < X := by linarith
  have ha1 : 1 ≤ a := by exact_mod_cast (show (1 : ℝ) ≤ a by linarith)
  have hsplit : (∑ n ∈ Icc a b, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((Real.cos (u * Real.log n) / Real.sqrt n : ℝ) : ℂ)) =
      (sn11P u X / 2) * (∑ n ∈ Icc a b, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        sn11P u ((n : ℝ) / X) / (Real.sqrt n : ℂ)) +
      (sn11P (-u) X / 2) * (∑ n ∈ Icc a b, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        sn11P (-u) ((n : ℝ) / X) / (Real.sqrt n : ℂ)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by
      have hna := (mem_Icc.mp hn).1
      exact_mod_cast (show 0 < n by omega)
    have hlog : Real.log ((n : ℝ) / X) = Real.log n - Real.log X :=
      Real.log_div hn0.ne' hp.ne'
    have h1 : sn11P u X * sn11P u ((n : ℝ) / X) = Complex.exp (Complex.I * ((u * Real.log n : ℝ) : ℂ)) := by
      unfold sn11P
      rw [← Complex.exp_add, hlog]
      push_cast
      congr 1
      ring
    have h2 : sn11P (-u) X * sn11P (-u) ((n : ℝ) / X) =
        Complex.exp (- (Complex.I * ((u * Real.log n : ℝ) : ℂ))) := by
      unfold sn11P
      rw [← Complex.exp_add, hlog]
      push_cast
      congr 1
      ring
    have hcos : ((Real.cos (u * Real.log n) : ℝ) : ℂ) =
        (Complex.exp (Complex.I * ((u * Real.log n : ℝ) : ℂ)) +
         Complex.exp (- (Complex.I * ((u * Real.log n : ℝ) : ℂ)))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, Complex.ofReal_mul]
      ring
    simp only [Complex.ofReal_div, hcos]
    rw [← h1, ← h2]
    ring
  rw [hsplit]
  have habs : |u| = u := abs_of_pos hu0
  have habsn : |-u| = u := by rw [abs_neg, habs]
  have hpos := sn11MangoldtTwist hc hSN7 hx hu0.ne' (show |u| ≤ 3 * Real.sqrt X by rw [habs]; exact hu) ha hab hb
  have hneg := sn11MangoldtTwist hc hSN7 hx (neg_ne_zero.mpr hu0.ne')
    (show |-u| ≤ 3 * Real.sqrt X by rw [habsn]; exact hu) ha hab hb
  rw [habs] at hpos
  rw [habsn] at hneg
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_div, sn11Pn, Complex.norm_ofNat]
  linarith

/-! ### Part 2: Zeta zero-count & multiplicity bounds -/

private def sn11ZnM (y : ℝ) : ℕ := analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)
private def sn11ZnMain (T : ℝ) : ℝ :=
  T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8
private def sn11ZnZ : Prop := ∀ T : ℝ, 3 ≤ T → ∃ Z : Finset ℂ,
  (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) ∧
  |((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) - sn11ZnMain T| ≤ 0.2 * Real.log T + 5

private def sn11ZnJ (Γ : Finset ℝ) (a b : ℝ) : Finset ℝ := Γ.filter (fun y => a < y ∧ y ≤ b)
private def sn11ZnCnt (Γ : Finset ℝ) (a b : ℝ) : ℝ := ∑ y ∈ sn11ZnJ Γ a b, (sn11ZnM y : ℝ)

set_option maxHeartbeats 900000 in
private lemma sn11ZnDisc (Z : sn11ZnZ) (rh : RiemannHypothesis) {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b)
    (Γ : Finset ℝ) (hΓ : ∀ y : ℝ, a < y → y ≤ b → (y ∈ Γ ↔ 0 < sn11ZnM y)) :
    |sn11ZnCnt Γ a b - (sn11ZnMain b - sn11ZnMain a)| ≤ 0.2 * Real.log a + 0.2 * Real.log b + 10 := by
  obtain ⟨S, hS, h1⟩ := Z a ha
  obtain ⟨T, hT, h2⟩ := Z b (ha.trans hab)
  let L (y : ℝ) : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
  have hi (y : ℝ) : (L y).im = y := by simp [L]
  have hr (y : ℝ) : (L y).re = 1 / 2 := by norm_num [L]
  have hsub : S ⊆ T := by
    intro z hz
    obtain ⟨h, h', hx, hy, he⟩ := (hS z).mp hz
    exact (hT z).mpr ⟨h, h', hx, hy.trans hab, he⟩
  have himg : (sn11ZnJ Γ a b).image L ⊆ T \ S := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hg, hy1, hy2⟩ := mem_filter.mp hy
    have he : riemannZeta (L y) = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero ((hΓ y hy1 hy2).mp hg).ne'
    apply Finset.mem_sdiff.mpr
    rw [hT, hS, hr, hi]
    exact ⟨⟨by norm_num, by norm_num, by linarith, hy2, he⟩, fun h => hy1.not_ge h.2.2.2.1⟩
  let f (z : ℂ) := analyticOrderNatAt riemannZeta z
  have he : (∑ z ∈ (sn11ZnJ Γ a b).image L, f z) = ∑ z ∈ T \ S, f z := by
    apply sum_subset himg
    intro z hz hn
    by_contra h0
    obtain ⟨hzt, hzs⟩ := mem_sdiff.mp hz
    obtain ⟨hu, hv, hw, hx, hz0⟩ := (hT z).mp hzt
    have hl : a < z.im := lt_of_not_ge fun h =>
      hzs ((hS z).mpr ⟨hu, hv, hw, h, hz0⟩)
    have htr : ¬ ∃ n : ℕ, z = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      simp at hw
    have hn1 : z ≠ 1 := by intro h; subst z; simp at hw
    have hline : L z.im = z := Complex.ext ((hr _).trans (rh z hz0 htr hn1).symm) (hi _)
    have hm : 0 < sn11ZnM z.im := by
      change 0 < f (L z.im)
      rw [hline]
      exact Nat.pos_of_ne_zero h0
    exact hn (mem_image.mpr ⟨z.im, mem_filter.mpr ⟨(hΓ _ hl hx).mpr hm, hl, hx⟩, hline⟩)
  rw [sum_image (show Set.InjOn L (sn11ZnJ Γ a b) from fun x _ y _ h =>
    (hi x).symm.trans ((congrArg Complex.im h).trans (hi y)))] at he
  have hh := sum_sdiff (f := f) hsub
  rw [← he] at hh
  have heq : (∑ z ∈ T, (f z : ℝ)) = sn11ZnCnt Γ a b + ∑ z ∈ S, (f z : ℝ) := by
    unfold sn11ZnCnt sn11ZnM
    have ht := congrArg (fun n : ℕ => (n : ℝ)) hh.symm
    push_cast at ht
    exact ht
  push_cast at h1 h2
  unfold f at heq
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

private lemma sn11ZnMainBounds {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b) (hla : 12 ≤ Real.log a) :
    b - a ≤ sn11ZnMain b - sn11ZnMain a ∧ sn11ZnMain b - sn11ZnMain a ≤ (b - a) * Real.log b := by
  have ha0 : 0 < a := by linarith
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h1 := Real.log_le_log ha0 hab
  have h2 := Real.log_nonneg hp
  have h3 : Real.log (2 * Real.pi) ≤ 3 := by
    have h := Real.log_le_log (by positivity : 0 < 2 * Real.pi)
      (show 2 * Real.pi ≤ 2 ^ 3 by linarith [Real.pi_le_four])
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h4 : a * (Real.log b - Real.log a) ≤ b - a := by
    rw [← Real.log_div (ha0.trans_le hab).ne' ha0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos (ha0.trans_le hab) ha0)
    rw [div_sub_one ha0.ne', le_div_iff₀ ha0] at h
    rwa [mul_comm]
  have he : sn11ZnMain b - sn11ZnMain a = ((b - a) * (Real.log b - Real.log (2 * Real.pi) - 1) +
      a * (Real.log b - Real.log a)) / (2 * Real.pi) := by
    rw [sn11ZnMain, sn11ZnMain, Real.log_div (ha0.trans_le hab).ne' (by positivity),
      Real.log_div ha0.ne' (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp]
    ring
  rw [he, le_div_iff₀ (by positivity)]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left
      (show 2 * Real.pi ≤ Real.log b - Real.log (2 * Real.pi) - 1 by linarith [Real.pi_le_four])
      (sub_nonneg.mpr hab), mul_nonneg ha0.le (sub_nonneg.mpr h1)]
  refine le_trans (b := (b - a) * Real.log b / (2 * Real.pi)) ?_
    (div_le_self (mul_nonneg (sub_nonneg.mpr hab) (by linarith)) hp)
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) h2]) (by positivity)

private lemma sn11YnCap (Z : sn11ZnZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {A B N : ℝ} (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hab : A ≤ B)
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn11ZnM y)
    (hc : ((∑ y ∈ Γ, sn11ZnM y : ℕ) : ℝ) ≤ Real.sqrt N / 4)
    (he : A + 10 ≤ Real.sqrt N / 4) : B ≤ Real.sqrt N := by
  have h := sn11ZnDisc Z rh (by linarith : 3 ≤ A) hab Γ (fun y hy hy' =>
    (hg y).trans ⟨fun hh => hh.2.2, fun hh => ⟨hy, hy', hh⟩⟩)
  have heq : sn11ZnJ Γ A B = Γ := filter_eq_self.mpr fun y hy =>
    ⟨((hg y).mp hy).1, ((hg y).mp hy).2.1⟩
  rw [sn11ZnCnt, heq] at h
  rw [Nat.cast_sum] at hc
  linarith [(abs_le.mp h).1, (sn11ZnMainBounds ha hab hla).1, Real.log_le_log (by linarith) hab,
    Real.log_le_sub_one_of_pos (show 0 < B by linarith)]

private lemma sn11MultLe (Z : sn11ZnZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {A B N : ℝ} (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hBN : B ≤ N) (hlN : 1 ≤ Real.log N)
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn11ZnM y)
    {y : ℝ} (hy : y ∈ Γ) :
    (sn11ZnM y : ℝ) ≤ 12 * Real.log N := by
  have hyA : A < y := ((hg y).mp hy).1
  have hyB : y ≤ B := ((hg y).mp hy).2.1
  let a := max A (y - 1)
  have haa : A ≤ a := le_max_left _ _
  have ha10 : 10 ≤ a := ha.trans haa
  have hala : 12 ≤ Real.log a := hla.trans (Real.log_le_log (by linarith) haa)
  have hay : a ≤ y := max_le hyA.le (by linarith)
  have haylt : a < y := max_lt hyA (by linarith)
  have hya : y - a ≤ 1 := by linarith [le_max_right A (y - 1)]
  have hyN : y ≤ N := hyB.trans hBN
  have hlog_a : Real.log a ≤ Real.log N := Real.log_le_log (by linarith) (hay.trans hyN)
  have hlog_y : Real.log y ≤ Real.log N := Real.log_le_log (by linarith) hyN
  have hdisc := sn11ZnDisc Z rh (by linarith : 3 ≤ a) hay Γ fun z hz1 hz2 =>
    (hg z).trans ⟨fun h => h.2.2, fun h => ⟨haa.trans_lt hz1, hz2.trans hyB, h⟩⟩
  have hmain := sn11ZnMainBounds ha10 hay hala
  have hmem : y ∈ sn11ZnJ Γ a y := mem_filter.mpr ⟨hy, haylt, le_rfl⟩
  have hsingle : (sn11ZnM y : ℝ) ≤ sn11ZnCnt Γ a y :=
    single_le_sum (fun _ _ => Nat.cast_nonneg _) hmem
  have hstep1 : sn11ZnCnt Γ a y ≤ (y - a) * Real.log y + 0.2 * Real.log a + 0.2 * Real.log y + 10 := by
    linarith [(abs_le.mp hdisc).2, hmain.2]
  have hstep2 : (y - a) * Real.log y ≤ Real.log N := by
    calc
      (y - a) * Real.log y ≤ 1 * Real.log N :=
        mul_le_mul hya hlog_y (Real.log_nonneg (by linarith)) (by linarith)
      _ = Real.log N := one_mul _
  linarith

private lemma sn11SqMultSum (Z : sn11ZnZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {A B N : ℝ} (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hBN : B ≤ N) (hlN : 1 ≤ Real.log N)
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn11ZnM y)
    (hc : ((∑ y ∈ Γ, sn11ZnM y : ℕ) : ℝ) ≤ Real.sqrt N / 4) :
    ∑ y ∈ Γ, (sn11ZnM y : ℝ) ^ 2 ≤ 3 * Real.sqrt N * Real.log N := by
  calc
    ∑ y ∈ Γ, (sn11ZnM y : ℝ) ^ 2
        = ∑ y ∈ Γ, (sn11ZnM y : ℝ) * (sn11ZnM y : ℝ) := by refine sum_congr rfl fun y _ => sq _
    _ ≤ ∑ y ∈ Γ, (12 * Real.log N) * (sn11ZnM y : ℝ) := by
        refine sum_le_sum fun y hy => ?_
        exact mul_le_mul_of_nonneg_right (sn11MultLe Z rh Γ ha hla hBN hlN hg hy) (Nat.cast_nonneg _)
    _ = (12 * Real.log N) * ((∑ y ∈ Γ, sn11ZnM y : ℕ) : ℝ) := by
        rw [← mul_sum, Nat.cast_sum]
    _ ≤ (12 * Real.log N) * (Real.sqrt N / 4) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 3 * Real.sqrt N * Real.log N := by ring

private lemma sn11DyadicSplit : ∀ m : ℕ, ∀ y : ℝ, 1 < y → y ≤ (2 : ℝ) ^ m →
    ∃ k < m, (2 : ℝ) ^ k < y ∧ y ≤ (2 : ℝ) ^ (k + 1) := by
  intro m
  induction m with
  | zero =>
    intro y hy1 hy2
    norm_num at hy2
    linarith
  | succ m ih =>
    intro y hy1 hy2
    by_cases hle : y ≤ (2 : ℝ) ^ m
    · obtain ⟨k, hk, h1, h2⟩ := ih y hy1 hle
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · refine ⟨m, Nat.lt_succ_self m, lt_of_not_ge hle, hy2⟩

private lemma sn11InvZeroSum (Z : sn11ZnZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {A B : ℝ} {N : ℕ} (hN1 : 10 ≤ N) (ha : 10 ≤ A) (hla : 12 ≤ Real.log A)
    (hBN : B ≤ (N : ℝ)) (_hlN : 1 ≤ Real.log (N : ℝ))
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn11ZnM y) :
    ∑ y ∈ Γ, (sn11ZnM y : ℝ) / y ≤ 36 * Real.log (N : ℝ) ^ 2 := by
  let m := Nat.log 2 N + 1
  have hm_pow : (N : ℝ) ≤ (2 : ℝ) ^ m := by
    have hlt : N < 2 ^ m := Nat.lt_pow_succ_log_self (by norm_num) N
    exact_mod_cast hlt.le
  have hcover : Γ ⊆ (range m).biUnion (fun k => Γ.filter (fun y => (2 : ℝ) ^ k < y ∧ y ≤ (2 : ℝ) ^ (k + 1))) := by
    intro y hy
    have hy1 : 1 < y := by linarith [((hg y).mp hy).1]
    have hyN : y ≤ (2 : ℝ) ^ m := (((hg y).mp hy).2.1.trans hBN).trans hm_pow
    obtain ⟨k, hk, h1, h2⟩ := sn11DyadicSplit m y hy1 hyN
    exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_filter.mpr ⟨hy, h1, h2⟩⟩
  have hdisj : ∀ i ∈ range m, ∀ j ∈ range m, i ≠ j →
      Disjoint (Γ.filter (fun y => (2 : ℝ) ^ i < y ∧ y ≤ (2 : ℝ) ^ (i + 1)))
               (Γ.filter (fun y => (2 : ℝ) ^ j < y ∧ y ≤ (2 : ℝ) ^ (j + 1))) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro y hyi hyj
    obtain ⟨_, hi1, hi2⟩ := mem_filter.mp hyi
    obtain ⟨_, hj1, hj2⟩ := mem_filter.mp hyj
    rcases lt_or_gt_of_ne hij with h | h
    · have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  have hle_sum : (∑ y ∈ Γ, (sn11ZnM y : ℝ) / y) ≤
      ∑ k ∈ range m, ∑ y ∈ Γ.filter (fun y => (2 : ℝ) ^ k < y ∧ y ≤ (2 : ℝ) ^ (k + 1)),
        (sn11ZnM y : ℝ) / y := by
    rw [← sum_biUnion hdisj]
    refine sum_le_sum_of_subset_of_nonneg hcover ?_
    intro y hy _
    obtain ⟨hyG, _, _⟩ := mem_filter.mp (mem_biUnion.mp hy).choose_spec.2
    have hy0 : 0 < y := by linarith [((hg y).mp hyG).1]
    positivity
  have hblock : ∀ k ∈ range m,
      (∑ y ∈ Γ.filter (fun y => (2 : ℝ) ^ k < y ∧ y ≤ (2 : ℝ) ^ (k + 1)),
        (sn11ZnM y : ℝ) / y) ≤ 12 * Real.log (N : ℝ) := by
    intro k _
    let a := max A ((2 : ℝ) ^ k)
    let b := min B ((2 : ℝ) ^ (k + 1))
    by_cases hba : b ≤ a
    · have hempty : Γ.filter (fun y => (2 : ℝ) ^ k < y ∧ y ≤ (2 : ℝ) ^ (k + 1)) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro y hy
        obtain ⟨hyG, hy1, hy2⟩ := mem_filter.mp hy
        have hA := ((hg y).mp hyG).1
        have hB := ((hg y).mp hyG).2.1
        have ha_lt : a < y := max_lt hA hy1
        have hy_le_b : y ≤ b := le_min hB hy2
        linarith
      rw [hempty, sum_empty]
      positivity
    · have hab : a < b := lt_of_not_ge hba
      have ha10 : 10 ≤ a := ha.trans (le_max_left _ _)
      have hala : 12 ≤ Real.log a := hla.trans (Real.log_le_log (by linarith) (le_max_left _ _))
      have hbN : b ≤ (N : ℝ) := (min_le_left _ _).trans hBN
      have hsub : Γ.filter (fun y => (2 : ℝ) ^ k < y ∧ y ≤ (2 : ℝ) ^ (k + 1)) ⊆ sn11ZnJ Γ a b := by
        intro y hy
        obtain ⟨hyG, hy1, hy2⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hyG, max_lt ((hg y).mp hyG).1 hy1, le_min ((hg y).mp hyG).2.1 hy2⟩
      have h1 : (∑ y ∈ Γ.filter (fun y => (2 : ℝ) ^ k < y ∧ y ≤ (2 : ℝ) ^ (k + 1)),
          (sn11ZnM y : ℝ) / y) ≤ sn11ZnCnt Γ a b / (2 : ℝ) ^ k := by
        calc
          _ ≤ ∑ y ∈ Γ.filter (fun y => (2 : ℝ) ^ k < y ∧ y ≤ (2 : ℝ) ^ (k + 1)),
                (sn11ZnM y : ℝ) / (2 : ℝ) ^ k := by
              refine sum_le_sum fun y hy => ?_
              have hyk : (2 : ℝ) ^ k < y := (mem_filter.mp hy).2.1
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hyk.le
          _ ≤ ∑ y ∈ sn11ZnJ Γ a b, (sn11ZnM y : ℝ) / (2 : ℝ) ^ k :=
              sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = sn11ZnCnt Γ a b / (2 : ℝ) ^ k := by
              rw [sn11ZnCnt, ← sum_div]
      have hdisc := sn11ZnDisc Z rh (by linarith : 3 ≤ a) hab.le Γ fun z hz1 hz2 =>
        (hg z).trans ⟨fun h => h.2.2, fun h =>
          ⟨(le_max_left A ((2 : ℝ) ^ k)).trans_lt hz1, hz2.trans (min_le_left _ _), h⟩⟩
      have hmain := sn11ZnMainBounds ha10 hab.le hala
      have hdiff : b - a ≤ (2 : ℝ) ^ k := by
        have hb1 : b ≤ (2 : ℝ) ^ (k + 1) := min_le_right _ _
        have ha2 : (2 : ℝ) ^ k ≤ a := le_max_right _ _
        rw [pow_succ] at hb1
        linarith
      have hlog_a : Real.log a ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) (hab.le.trans hbN)
      have hlog_b : Real.log b ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) hbN
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hcnt : sn11ZnCnt Γ a b ≤ 12 * (2 : ℝ) ^ k * Real.log (N : ℝ) := by
        have hstep1 : sn11ZnCnt Γ a b ≤ (b - a) * Real.log b + 0.2 * Real.log a + 0.2 * Real.log b + 10 := by
          linarith [(abs_le.mp hdisc).2, hmain.2]
        have hstep2 : (b - a) * Real.log b ≤ (2 : ℝ) ^ k * Real.log (N : ℝ) :=
          mul_le_mul hdiff hlog_b (Real.log_nonneg (by linarith)) (by positivity)
        have hstep3 : 0.2 * Real.log a + 0.2 * Real.log b + 10 ≤ 11 * (2 : ℝ) ^ k * Real.log (N : ℝ) := by
          nlinarith
        linarith
      refine h1.trans ?_
      rw [div_le_iff₀ (by positivity)]
      linarith
  have hm_le : (m : ℝ) ≤ 3 * Real.log (N : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpowN : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      have h := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      exact_mod_cast h
    have hln := Real.log_le_log (by positivity) hpowN
    rw [Real.log_pow] at hln
    have hn2 : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by nlinarith
    have hm' : (m : ℝ) = (Nat.log 2 N : ℝ) + 1 := by simp [m]
    linarith
  calc
    (∑ y ∈ Γ, (sn11ZnM y : ℝ) / y)
        ≤ ∑ _k ∈ range m, 12 * Real.log (N : ℝ) := hle_sum.trans (sum_le_sum hblock)
    _ = (m : ℝ) * (12 * Real.log (N : ℝ)) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (3 * Real.log (N : ℝ)) * (12 * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hm_le (by positivity)
    _ = 36 * Real.log (N : ℝ) ^ 2 := by ring

/-! ### Part 3: Rounding shift, interval decomposition, and measurability -/

private def sn11S (L y c : ℝ) : ℝ :=
  let δ := 2 * Real.pi / L
  δ * ((⌊y / δ - c + 1 / 2⌋ : ℤ) + c)

private lemma sn11S_dist {L : ℝ} (hL : 0 < L) (y c : ℝ) :
    |sn11S L y c - y| ≤ Real.pi / L := by
  let δ := 2 * Real.pi / L
  have hδ : 0 < δ := div_pos (by positivity) hL
  let t := y / δ - c
  have heq : sn11S L y c - y = δ * ((⌊t + 1 / 2⌋ : ℤ) - t) := by
    unfold sn11S
    change δ * ((⌊t + 1 / 2⌋ : ℤ) + c) - y = δ * ((⌊t + 1 / 2⌋ : ℤ) - t)
    have ht : y = δ * (t + c) := by
      dsimp [t]
      field_simp [hδ.ne']
      ring
    rw [ht]
    ring
  have hfl : (⌊t + 1 / 2⌋ : ℝ) ≤ t + 1 / 2 := Int.floor_le (t + 1 / 2)
  have hfl2 : t + 1 / 2 - 1 < (⌊t + 1 / 2⌋ : ℝ) := Int.sub_one_lt_floor (t + 1 / 2)
  have habs : |(⌊t + 1 / 2⌋ : ℝ) - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [heq, abs_mul, abs_of_pos hδ]
  calc
    δ * |(⌊t + 1 / 2⌋ : ℝ) - t| ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left habs hδ.le
    _ = Real.pi / L := by dsimp [δ]; ring

private lemma sn11S_measurable (L y c₀ : ℝ) :
    Measurable (fun c : ℝ => sn11S L y (c + c₀)) := by
  unfold sn11S
  have h1 : Measurable (fun c : ℝ => y / (2 * Real.pi / L) - (c + c₀) + 1 / 2) :=
    ((measurable_const.sub (measurable_id.add_const c₀)).add_const (1 / 2))
  have h2 : Measurable (fun c : ℝ => ((⌊y / (2 * Real.pi / L) - (c + c₀) + 1 / 2⌋ : ℤ) : ℝ)) :=
    (measurable_from_top).comp (Int.measurable_floor.comp h1)
  exact measurable_const.mul (h2.add (measurable_id.add_const c₀))

private lemma sn11J_partition {A : ℝ} {Γ : Finset ℝ} {W : ℕ} {t : ℕ → ℝ} (ht0 : t 0 = A)
    (hmono : ∀ i j : ℕ, i ≤ j → j ≤ W → t i ≤ t j)
    (hg : ∀ y : ℝ, y ∈ Γ → A < y ∧ y ≤ t W)
    (J : ℕ → Finset ℝ) (hJ : ∀ i, J i = Γ.filter (fun y => t i < y ∧ y ≤ t (i + 1))) :
    (∀ i ∈ range W, ∀ j ∈ range W, i ≠ j → Disjoint (J i) (J j)) ∧
    (range W).biUnion J = Γ := by
  constructor
  · intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro y hyi hyj
    rw [hJ i, mem_filter] at hyi
    rw [hJ j, mem_filter] at hyj
    rcases lt_or_gt_of_ne hij with h | h
    · have hle : t (i + 1) ≤ t j := hmono (i + 1) j (by omega) (mem_range.mp hj).le
      linarith [hyi.2.2, hyj.2.1]
    · have hle : t (j + 1) ≤ t i := hmono (j + 1) i (by omega) (mem_range.mp hi).le
      linarith [hyj.2.2, hyi.2.1]
  · ext y
    simp only [mem_biUnion, mem_range]
    constructor
    · rintro ⟨i, _, hi⟩
      rw [hJ i, mem_filter] at hi
      exact hi.1
    · intro hy
      obtain ⟨hA, hB⟩ := hg y hy
      have hex : ∀ k : ℕ, k ≤ W → t 0 < y → y ≤ t k → ∃ i < k, t i < y ∧ y ≤ t (i + 1) := by
        intro k hk
        induction k with
        | zero => intro h1 h2; linarith
        | succ k ih =>
          intro h1 h2
          by_cases hk' : y ≤ t k
          · obtain ⟨i, hi, ha, hb⟩ := ih (by omega) h1 hk'
            exact ⟨i, Nat.lt_succ_of_lt hi, ha, hb⟩
          · exact ⟨k, Nat.lt_succ_self k, lt_of_not_ge hk', h2⟩
      obtain ⟨i, hi, ha, hb⟩ := hex W le_rfl (ht0 ▸ hA) hB
      exact ⟨i, hi, by rw [hJ i, mem_filter]; exact ⟨hy, ha, hb⟩⟩

/-! ### Part 4: Bilinear operator D and main asymptotic bound -/

private def sn11D (I : Finset ℕ) (N : ℕ) (f g : ℕ → ℂ) : ℂ :=
  ∑ n ∈ I, ∑ m ∈ I, if n + m ≤ N then
    ((ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * f n * g m else 0

private lemma sn11D_add_left (I : Finset ℕ) (N : ℕ) (f₁ f₂ g : ℕ → ℂ) :
    sn11D I N (fun n => f₁ n + f₂ n) g = sn11D I N f₁ g + sn11D I N f₂ g := by
  unfold sn11D
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> ring

private lemma sn11D_add_right (I : Finset ℕ) (N : ℕ) (f g₁ g₂ : ℕ → ℂ) :
    sn11D I N f (fun n => g₁ n + g₂ n) = sn11D I N f g₁ + sn11D I N f g₂ := by
  unfold sn11D
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> ring

private lemma sn11D_smul_left (I : Finset ℕ) (N : ℕ) (c : ℂ) (f g : ℕ → ℂ) :
    sn11D I N (fun n => c * f n) g = c * sn11D I N f g := by
  unfold sn11D
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> ring

private lemma sn11D_smul_right (I : Finset ℕ) (N : ℕ) (c : ℂ) (f g : ℕ → ℂ) :
    sn11D I N f (fun n => c * g n) = c * sn11D I N f g := by
  unfold sn11D
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> ring

private lemma sn11D_sum_left {ι : Type*} (S : Finset ι) (I : Finset ℕ) (N : ℕ)
    (f : ι → ℕ → ℂ) (g : ℕ → ℂ) :
    sn11D I N (fun n => ∑ i ∈ S, f i n) g = ∑ i ∈ S, sn11D I N (f i) g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sn11D]
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    rw [← ih, ← sn11D_add_left]

private lemma sn11D_sum_right {ι : Type*} (S : Finset ι) (I : Finset ℕ) (N : ℕ)
    (f : ℕ → ℂ) (g : ι → ℕ → ℂ) :
    sn11D I N f (fun n => ∑ i ∈ S, g i n) = ∑ i ∈ S, sn11D I N f (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sn11D]
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    rw [← ih, ← sn11D_add_right]

private lemma sn11D_symm (I : Finset ℕ) (N : ℕ) (f g : ℕ → ℂ) :
    sn11D I N f g = sn11D I N g f := by
  unfold sn11D
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  by_cases h1 : n + m ≤ N <;> by_cases h2 : m + n ≤ N
  · simp only [if_pos h1, if_pos h2, Complex.ofReal_mul]
    ring
  · exact absurd (show m + n ≤ N by omega) h2
  · exact absurd (show n + m ≤ N by omega) h1
  · simp only [if_neg h1, if_neg h2]

private lemma sn11D_sub_sq (I : Finset ℕ) (N : ℕ) (f δ : ℕ → ℂ) :
    sn11D I N (fun n => f n + δ n) (fun n => f n + δ n) - sn11D I N f f =
      2 * sn11D I N f δ + sn11D I N δ δ := by
  rw [sn11D_add_left, sn11D_add_right, sn11D_add_right, sn11D_symm I N δ f]
  ring

private lemma sn11D_norm_le (I : Finset ℕ) (N : ℕ) (f g : ℕ → ℂ) :
    ‖sn11D I N f g‖ ≤ (∑ n ∈ I, ArithmeticFunction.vonMangoldt n * ‖f n‖) *
      (∑ m ∈ I, ArithmeticFunction.vonMangoldt m * ‖g m‖) := by
  unfold sn11D
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  split_ifs
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)]
    ring_nf
    rfl
  · simp only [norm_zero]
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (norm_nonneg _))
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (norm_nonneg _))

private lemma sn11SumSqLe {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, (f i) ^ 2 ≤ (∑ i ∈ S, f i) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, add_sq]
    have hfi : 0 ≤ f i := hf i (mem_insert_self i S)
    have hsum : 0 ≤ ∑ j ∈ S, f j := sum_nonneg fun j hj => hf j (mem_insert_of_mem hj)
    have hsub := ih fun j hj => hf j (mem_insert_of_mem hj)
    nlinarith

private lemma sn11I_eq {N : ℕ} {X η : ℝ} (hN : (N : ℝ) = 2 * X) (hx : 4 ≤ X)
    (he0 : 0 < η) (he : η ≤ 1 / 5) (hηX : 1 ≤ η * X) :
    let I := (Finset.Icc 1 N).filter (fun n : ℕ => X * (1 - η) ≤ (n : ℝ) ∧ (n : ℝ) ≤ X * (1 + η))
    let a₀ := ⌈X * (1 - η)⌉₊
    let b₀ := ⌊X * (1 + η)⌋₊
    1 ≤ a₀ ∧ a₀ ≤ b₀ ∧ b₀ ≤ N ∧ I = Finset.Icc a₀ b₀ ∧
    X / 2 ≤ (a₀ : ℝ) ∧ (b₀ : ℝ) ≤ 2 * X ∧ (I.card : ℝ) ≤ 3 * η * X := by
  intro I a₀ b₀
  have hlo : 1 ≤ X * (1 - η) := by nlinarith
  have hhi : X * (1 + η) ≤ (N : ℝ) := by nlinarith
  have ha1 : 1 ≤ a₀ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hbN : b₀ ≤ N := Nat.floor_le_of_le hhi
  have hab_real : X * (1 - η) + 2 ≤ X * (1 + η) := by nlinarith
  have hab : a₀ ≤ b₀ := by
    have ha_lt : (a₀ : ℝ) < X * (1 - η) + 1 := Nat.ceil_lt_add_one (by linarith)
    have hb_gt : X * (1 + η) - 1 < (b₀ : ℝ) := Nat.sub_one_lt_floor (X * (1 + η))
    have hlt : (a₀ : ℝ) < (b₀ : ℝ) := by linarith
    exact_mod_cast hlt.le
  have hIeq : I = Finset.Icc a₀ b₀ := by
    ext n
    simp only [I, mem_filter, mem_Icc, a₀, b₀]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨ha1.trans h1, h2.trans hbN⟩, Nat.ceil_le.mp h1, (Nat.le_floor_iff (by linarith)).mp h2⟩
  have ha_ge : X / 2 ≤ (a₀ : ℝ) := by
    have h1 : X / 2 ≤ X * (1 - η) := by nlinarith
    exact h1.trans (Nat.le_ceil _)
  have hb_le : (b₀ : ℝ) ≤ 2 * X := by
    have h1 : X * (1 + η) ≤ 2 * X := by nlinarith
    exact (Nat.floor_le (by linarith)).trans h1
  have hcard : (I.card : ℝ) ≤ 3 * η * X := by
    rw [hIeq, Nat.card_Icc]
    have hle1 : a₀ ≤ b₀ + 1 := by omega
    have hcast : ((b₀ + 1 - a₀ : ℕ) : ℝ) = (b₀ : ℝ) + 1 - (a₀ : ℝ) := by
      rw [Nat.cast_sub hle1, Nat.cast_add, Nat.cast_one]
    rw [hcast]
    have ha_ge' : X * (1 - η) ≤ (a₀ : ℝ) := Nat.le_ceil _
    have hb_le' : (b₀ : ℝ) ≤ X * (1 + η) := Nat.floor_le (by linarith)
    nlinarith
  exact ⟨ha1, hab, hbN, hIeq, ha_ge, hb_le, hcard⟩

private def sn11P0 (L y σ : ℝ) (n : ℕ) : ℂ :=
  ((-2 * (sn11ZnM y : ℝ) / Real.sqrt n *
    (Real.cos (sn11S L y σ * Real.log n) - Real.cos (y * Real.log n)) : ℝ) : ℂ)

private def sn11B0 (L z σ : ℝ) (m : ℕ) : ℝ :=
  2 * (sn11ZnM z : ℝ) ^ 2 / (m : ℝ) * (1 - Real.cos ((sn11S L z σ - z) * Real.log m))

private def sn11B0C (L z σ : ℝ) (m : ℕ) : ℂ := ((sn11B0 L z σ m : ℝ) : ℂ)

private lemma sn11B0_nonneg (L z σ : ℝ) (m : ℕ) : 0 ≤ sn11B0 L z σ m := by
  unfold sn11B0
  have h1 : 0 ≤ 1 - Real.cos ((sn11S L z σ - z) * Real.log m) :=
    sub_nonneg.mpr (Real.cos_le_one _)
  positivity

private lemma sn11B0_le {X L : ℝ} (hX : 0 < X) (z σ : ℝ) {m : ℕ} (hm : X / 2 ≤ (m : ℝ)) :
    sn11B0 L z σ m ≤ 8 * (sn11ZnM z : ℝ) ^ 2 / X := by
  unfold sn11B0
  have hm0 : 0 < (m : ℝ) := by linarith
  have hcos : 1 - Real.cos ((sn11S L z σ - z) * Real.log m) ≤ 2 := by
    linarith [Real.neg_one_le_cos ((sn11S L z σ - z) * Real.log m)]
  calc
    2 * (sn11ZnM z : ℝ) ^ 2 / (m : ℝ) * (1 - Real.cos ((sn11S L z σ - z) * Real.log m))
        ≤ 2 * (sn11ZnM z : ℝ) ^ 2 / (X / 2) * 2 := by
          refine mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hm)
            hcos (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)
    _ = 8 * (sn11ZnM z : ℝ) ^ 2 / X := by ring

private lemma sn11MangoldtSumLe {N : ℕ} {X η : ℝ} (hN : (N : ℝ) = 2 * X) (hx : 4 ≤ X)
    (he0 : 0 < η) (he : η ≤ 1 / 5) (hηX : 1 ≤ η * X) :
    let I := (Finset.Icc 1 N).filter (fun n : ℕ => X * (1 - η) ≤ (n : ℝ) ∧ (n : ℝ) ≤ X * (1 + η))
    ∑ n ∈ I, ArithmeticFunction.vonMangoldt n ≤ 2 * η * (N : ℝ) * Real.log (N : ℝ) := by
  intro I
  obtain ⟨_, _, _, _, _, _, hcard⟩ := sn11I_eq hN hx he0 he hηX
  have hNpos : (1 : ℝ) ≤ N := by linarith
  calc
    ∑ n ∈ I, ArithmeticFunction.vonMangoldt n
        ≤ ∑ _n ∈ I, Real.log (N : ℝ) := by
          refine sum_le_sum fun n hn => ?_
          have hnI := (mem_filter.mp hn).1
          have hn1 : 1 ≤ n := (mem_Icc.mp hnI).1
          have hnN : n ≤ N := (mem_Icc.mp hnI).2
          exact (ArithmeticFunction.vonMangoldt_le_log).trans
            (Real.log_le_log (by positivity) (by exact_mod_cast hnN))
    _ = (I.card : ℝ) * Real.log (N : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (3 * η * X) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hNpos)
    _ ≤ 2 * η * (N : ℝ) * Real.log (N : ℝ) := by
        have h1 : 3 * η * X ≤ 2 * η * (N : ℝ) := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 (Real.log_nonneg hNpos)

set_option maxHeartbeats 1200000 in
private lemma sn11SinglePairBound {C : ℝ} (hC : 0 < C) (hSN7 : sn11VnHyp C)
    {N : ℕ} {X L η : ℝ} (hN : (N : ℝ) = 2 * X) (hx : 4 ≤ X) (hL : 4 ≤ L)
    (he0 : 0 < η) (he : η ≤ 1 / 5) (hηX : 1 ≤ η * X) (hXN : Real.log X ≤ Real.log (N : ℝ))
    {y z : ℝ} (hy0 : 10 ≤ y) (hyB : y ≤ Real.sqrt (N : ℝ)) (σ₁ σ₂ : ℝ) :
    let I := (Finset.Icc 1 N).filter (fun n : ℕ => X * (1 - η) ≤ (n : ℝ) ∧ (n : ℝ) ≤ X * (1 + η))
    ‖sn11D I N (sn11P0 L y σ₁) (sn11B0C L z σ₂)‖ ≤
      64 * η * Real.log (N : ℝ) * (sn11ZnM z : ℝ) ^ 2 * (sn11ZnM y : ℝ) *
        (4 * C * Real.log (N : ℝ) ^ 4 + 456 * Real.sqrt (N : ℝ) / y) := by
  intro I
  obtain ⟨ha1, hab, hbN, hIeq, ha_ge, hb_le, _⟩ := sn11I_eq hN hx he0 he hηX
  let a₀ := ⌈X * (1 - η)⌉₊
  let b₀ := ⌊X * (1 + η)⌋₊
  change I = Finset.Icc a₀ b₀ at hIeq
  let w (n : ℕ) : ℝ := ∑ m ∈ I.filter (fun m => n + m ≤ N), ArithmeticFunction.vonMangoldt m * sn11B0 L z σ₂ m
  have hw_nonneg : ∀ n, 0 ≤ w n := fun n =>
    sum_nonneg fun m _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sn11B0_nonneg L z σ₂ m)
  have hw_anti : ∀ n, a₀ ≤ n → w (n + 1) ≤ w n := fun n _ => by
    refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun m _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sn11B0_nonneg L z σ₂ m))
    simp only [mem_filter] at hm ⊢
    exact ⟨hm.1, by omega⟩
  have hSΛ := sn11MangoldtSumLe hN hx he0 he hηX
  have hw_top : w a₀ ≤ 32 * η * Real.log (N : ℝ) * (sn11ZnM z : ℝ) ^ 2 := by
    have h1 : w a₀ ≤ ∑ m ∈ I, ArithmeticFunction.vonMangoldt m * sn11B0 L z σ₂ m :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ =>
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sn11B0_nonneg L z σ₂ m)
    have h2 : ∑ m ∈ I, ArithmeticFunction.vonMangoldt m * sn11B0 L z σ₂ m ≤
        ∑ m ∈ I, ArithmeticFunction.vonMangoldt m * (8 * (sn11ZnM z : ℝ) ^ 2 / X) := by
      refine sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
      have hm_ge : X / 2 ≤ (m : ℝ) := ha_ge.trans (Nat.cast_le.mpr (mem_Icc.mp (hIeq ▸ hm)).1)
      exact sn11B0_le (by linarith) z σ₂ hm_ge
    rw [← sum_mul] at h2
    calc
      w a₀ ≤ (∑ m ∈ I, ArithmeticFunction.vonMangoldt m) * (8 * (sn11ZnM z : ℝ) ^ 2 / X) := h1.trans h2
      _ ≤ (2 * η * (N : ℝ) * Real.log (N : ℝ)) * (8 * (sn11ZnM z : ℝ) ^ 2 / X) :=
          mul_le_mul_of_nonneg_right hSΛ (by positivity)
      _ = 32 * η * Real.log (N : ℝ) * (sn11ZnM z : ℝ) ^ 2 := by
          have hX0 : X ≠ 0 := by linarith
          rw [hN]
          field_simp [hX0]
          ring
  have hs_dist : |sn11S L y σ₁ - y| ≤ 1 := by
    refine (sn11S_dist (by linarith) y σ₁).trans ?_
    rw [div_le_one (by linarith)]
    linarith [Real.pi_le_four]
  have hs_lo : y / 2 ≤ sn11S L y σ₁ := by linarith [(abs_le.mp hs_dist).1]
  have hs_pos : 0 < sn11S L y σ₁ := by linarith
  have hsq : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt X := by
    have hrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
    rw [hN, Real.sqrt_mul (by norm_num) X]
    nlinarith [Real.sqrt_nonneg X]
  have hs_hi : sn11S L y σ₁ ≤ 3 * Real.sqrt X := by
    have h2 : 2 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by linarith)
    linarith [(abs_le.mp hs_dist).2]
  have hy_hi : y ≤ 3 * Real.sqrt X := by
    have h2 : 2 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  have hprefix : ∀ j, a₀ ≤ j → j ≤ b₀ →
      ‖∑ n ∈ Icc a₀ j, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * sn11P0 L y σ₁ n‖ ≤
        2 * (sn11ZnM y : ℝ) * (4 * C * Real.log (N : ℝ) ^ 4 + 456 * Real.sqrt (N : ℝ) / y) := by
    intro j hj hj'
    have hrew : (∑ n ∈ Icc a₀ j, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * sn11P0 L y σ₁ n) =
        ((-2 * (sn11ZnM y : ℝ) : ℝ) : ℂ) *
          ((∑ n ∈ Icc a₀ j, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              ((Real.cos (sn11S L y σ₁ * Real.log n) / Real.sqrt n : ℝ) : ℂ)) -
           (∑ n ∈ Icc a₀ j, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              ((Real.cos (y * Real.log n) / Real.sqrt n : ℝ) : ℂ))) := by
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      unfold sn11P0
      push_cast
      ring
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)),
      show -(-2 * (sn11ZnM y : ℝ)) = 2 * (sn11ZnM y : ℝ) by ring]
    have hc1 := sn11CosSum hC hSN7 hx hs_pos hs_hi ha_ge hj ((Nat.cast_le.mpr hj').trans hb_le)
    have hc2 := sn11CosSum hC hSN7 hx (by linarith) hy_hi ha_ge hj ((Nat.cast_le.mpr hj').trans hb_le)
    have hlog_pow : Real.log X ^ 4 ≤ Real.log (N : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hXN 4
    have hsqrtX : Real.sqrt X ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hinv_s : 152 * Real.sqrt X / sn11S L y σ₁ ≤ 304 * Real.sqrt (N : ℝ) / y := by
      calc
        152 * Real.sqrt X / sn11S L y σ₁
            ≤ 152 * Real.sqrt (N : ℝ) / (y / 2) :=
              div_le_div₀ (by positivity) (by gcongr) (by linarith) hs_lo
        _ = 304 * Real.sqrt (N : ℝ) / y := by ring
    have hinv_y : 152 * Real.sqrt X / y ≤ 152 * Real.sqrt (N : ℝ) / y :=
      div_le_div_of_nonneg_right (by gcongr) (by linarith)
    have hC_pow : 2 * C * Real.log X ^ 4 ≤ 2 * C * Real.log (N : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left hlog_pow (by positivity)
    have hdiff : ‖(∑ n ∈ Icc a₀ j, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        ((Real.cos (sn11S L y σ₁ * Real.log n) / Real.sqrt n : ℝ) : ℂ)) -
      (∑ n ∈ Icc a₀ j, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        ((Real.cos (y * Real.log n) / Real.sqrt n : ℝ) : ℂ))‖ ≤
        4 * C * Real.log (N : ℝ) ^ 4 + 456 * Real.sqrt (N : ℝ) / y := by
      refine (norm_sub_le _ _).trans ((add_le_add hc1 hc2).trans ?_)
      calc
        2 * C * Real.log X ^ 4 + 152 * Real.sqrt X / sn11S L y σ₁ +
            (2 * C * Real.log X ^ 4 + 152 * Real.sqrt X / y)
            ≤ (2 * C * Real.log (N : ℝ) ^ 4 + 304 * Real.sqrt (N : ℝ) / y) +
                (2 * C * Real.log (N : ℝ) ^ 4 + 152 * Real.sqrt (N : ℝ) / y) := by
              exact add_le_add (add_le_add hC_pow hinv_s) (add_le_add hC_pow hinv_y)
        _ = 4 * C * Real.log (N : ℝ) ^ 4 + 456 * Real.sqrt (N : ℝ) / y := by ring
    exact mul_le_mul_of_nonneg_left hdiff (by positivity)
  have hD_rew : sn11D I N (sn11P0 L y σ₁) (sn11B0C L z σ₂) =
      ∑ n ∈ Icc a₀ b₀, (w n : ℂ) * (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * sn11P0 L y σ₁ n) := by
    unfold sn11D
    rw [hIeq]
    refine sum_congr rfl fun n _ => ?_
    simp only [w, sn11B0C, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
    rw [← hIeq, ← sum_filter]
    refine sum_congr rfl fun m _ => ?_
    push_cast
    ring
  rw [hD_rew]
  have habel := sn11AbelAnti hab w
    (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * sn11P0 L y σ₁ n)
    hw_nonneg hw_anti (by positivity) hprefix
  refine habel.trans ?_
  calc
    w a₀ * (2 * (sn11ZnM y : ℝ) * (4 * C * Real.log (N : ℝ) ^ 4 + 456 * Real.sqrt (N : ℝ) / y))
        ≤ (32 * η * Real.log (N : ℝ) * (sn11ZnM z : ℝ) ^ 2) *
            (2 * (sn11ZnM y : ℝ) * (4 * C * Real.log (N : ℝ) ^ 4 + 456 * Real.sqrt (N : ℝ) / y)) :=
          mul_le_mul_of_nonneg_right hw_top (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
private lemma sn11PointwiseBound (Z : sn11ZnZ) (rh : RiemannHypothesis)
    {C7 : ℝ} (hC7 : 0 < C7) (hSN7 : sn11VnHyp C7)
    {N : ℕ} {X L η A : ℝ}
    (hN : (N : ℝ) = 2 * X) (hN10 : 10 ≤ N)
    (hx : 4 ≤ X) (hL : L = Real.log X) (hL4 : 4 ≤ L) (hlN : 1 ≤ Real.log (N : ℝ))
    (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hc : A + 10 ≤ Real.sqrt (N : ℝ) / 4)
    (he0 : 0 < η) (he : η ≤ 1 / 5) (hηX : 1 ≤ η * X)
    (W : ℕ) (t : ℕ → ℝ) (Γ : Finset ℝ) (ht0 : t 0 = A)
    (hstep : ∀ i < W, t i < t (i + 1) ∧ t (i + 1) = min (t W) (t i + Real.log (N : ℝ) ^ 2 * Real.sqrt (t i)))
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ t W ∧ 0 < sn11ZnM y)
    (hm : (∑ y ∈ Γ, sn11ZnM y) ≤ ⌊Real.sqrt (X * (1 - η)) / 4⌋₊)
    (J : ℕ → Finset ℝ) (hJ : ∀ i, J i = Γ.filter (fun y => t i < y ∧ y ≤ t (i + 1)))
    (I : Finset ℕ) (hI : I = (Finset.Icc 1 N).filter (fun n : ℕ => X * (1 - η) ≤ (n : ℝ) ∧ (n : ℝ) ≤ X * (1 + η)))
    (c : ℝ) :
    let d : ℕ → ℕ → ℝ → ℕ → ℂ := fun r i c n =>
      ∑ y ∈ J i, let m := (sn11ZnM y : ℝ)
                 let v := Real.log n
                 let u := sn11S L y c
                 let b := 2 * m ^ 2 / (n : ℝ) * (1 - Real.cos ((u - y) * v))
                 ((-2 * m / Real.sqrt n * (Real.cos (u * v) - Real.cos (y * v)) + (if r = 1 then b else 0) : ℝ) : ℂ)
    let P : ℕ → ℕ → ℕ → ℝ → ℕ → ℂ := fun r k i c n => (d r i c n + (if k = 0 then 1 else -1) * d r i (c + 1 / 2) n) / 2
    let V : ℕ → ℕ → ℝ → ℕ → ℂ := fun r k c n => ∑ i ∈ range W, P r k i c n
    ‖(sn11D I N (V 1 0 c) (V 1 0 c) + ∑ i ∈ range W, sn11D I N (P 1 1 i c) (P 1 1 i c)) -
     (sn11D I N (V 0 0 c) (V 0 0 c) + ∑ i ∈ range W, sn11D I N (P 0 1 i c) (P 0 1 i c))‖ ≤
      (4000 * C7 + 65000000) * η * Real.log (N : ℝ) ^ 3 * ((N : ℝ) * Real.log (N : ℝ) ^ 3) := by
  intro d P V
  have hmono : ∀ i j : ℕ, i ≤ j → j ≤ W → t i ≤ t j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih => exact (ih (by omega)).trans (hstep j (by omega)).1.le
  have hAB : A ≤ t W := ht0 ▸ hmono 0 W (Nat.zero_le W) le_rfl
  have hcap_le : ((∑ y ∈ Γ, sn11ZnM y : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) / 4 :=
    (Nat.cast_le.mpr hm).trans ((Nat.floor_le (by positivity)).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) (by norm_num)))
  have hB_sqrtN : t W ≤ Real.sqrt (N : ℝ) := sn11YnCap Z rh Γ ha hla hAB hg hcap_le hc
  have hN10r : (10 : ℝ) ≤ N := by exact_mod_cast hN10
  have hsqrtN_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (N : ℝ))]
  have hBN : t W ≤ (N : ℝ) := hB_sqrtN.trans hsqrtN_N
  have hSqSum : ∑ y ∈ Γ, (sn11ZnM y : ℝ) ^ 2 ≤ 3 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
    sn11SqMultSum Z rh Γ ha hla hBN hlN hg hcap_le
  have hInvSum : ∑ y ∈ Γ, (sn11ZnM y : ℝ) / y ≤ 36 * Real.log (N : ℝ) ^ 2 :=
    sn11InvZeroSum Z rh Γ hN10 ha hla hBN hlN hg
  obtain ⟨hJdisj, hJunion⟩ := sn11J_partition ht0 hmono (fun y hy => ⟨((hg y).mp hy).1, ((hg y).mp hy).2.1⟩) J hJ
  have hXN : Real.log X ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) (by linarith)
  have hSΛ : ∑ n ∈ I, ArithmeticFunction.vonMangoldt n ≤ 2 * η * (N : ℝ) * Real.log (N : ℝ) := by
    rw [hI]; exact sn11MangoldtSumLe hN hx he0 he hηX
  have hSΛ_nn : 0 ≤ ∑ n ∈ I, ArithmeticFunction.vonMangoldt n :=
    sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  obtain ⟨_, _, _, hIeq, ha_ge, _, _⟩ := sn11I_eq hN hx he0 he hηX
  rw [← hI] at hIeq

  let Δd (i : ℕ) (σ : ℝ) (n : ℕ) : ℂ := ∑ z ∈ J i, sn11B0C L z σ n
  let ΔP (k i : ℕ) (σ : ℝ) (n : ℕ) : ℂ := (Δd i σ n + (if k = 0 then 1 else -1) * Δd i (σ + 1 / 2) n) / 2
  let ΔV (σ : ℝ) (n : ℕ) : ℂ := ∑ i ∈ range W, ΔP 0 i σ n

  have hd0_eq (i : ℕ) (σ : ℝ) (n : ℕ) : d 0 i σ n = ∑ y ∈ J i, sn11P0 L y σ n := by
    refine sum_congr rfl fun y _ => ?_
    simp [sn11P0, sn11S]
  have hd1_eq (i : ℕ) (σ : ℝ) (n : ℕ) : d 1 i σ n = d 0 i σ n + Δd i σ n := by
    simp only [d, Δd, sn11B0C, sn11B0, sn11S, ite_true]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [zero_ne_one, ite_false]
    push_cast
    ring
  have hP1_eq (k i : ℕ) (σ : ℝ) (n : ℕ) : P 1 k i σ n = P 0 k i σ n + ΔP k i σ n := by
    simp only [P, ΔP, hd1_eq]
    ring
  have hV1_eq (σ : ℝ) (n : ℕ) : V 1 0 σ n = V 0 0 σ n + ΔV σ n := by
    simp only [V, ΔV, hP1_eq, sum_add_distrib]

  have hsplit : (sn11D I N (V 1 0 c) (V 1 0 c) + ∑ i ∈ range W, sn11D I N (P 1 1 i c) (P 1 1 i c)) -
      (sn11D I N (V 0 0 c) (V 0 0 c) + ∑ i ∈ range W, sn11D I N (P 0 1 i c) (P 0 1 i c)) =
      2 * sn11D I N (V 0 0 c) (ΔV c) + sn11D I N (ΔV c) (ΔV c) +
      ∑ i ∈ range W, (2 * sn11D I N (P 0 1 i c) (ΔP 1 i c) + sn11D I N (ΔP 1 i c) (ΔP 1 i c)) := by
    have hVsub : sn11D I N (V 1 0 c) (V 1 0 c) - sn11D I N (V 0 0 c) (V 0 0 c) =
        2 * sn11D I N (V 0 0 c) (ΔV c) + sn11D I N (ΔV c) (ΔV c) := by
      have hv : V 1 0 c = fun n => V 0 0 c n + ΔV c n := funext (hV1_eq c)
      rw [hv, sn11D_sub_sq]
    have hPsub : (∑ i ∈ range W, sn11D I N (P 1 1 i c) (P 1 1 i c)) -
        (∑ i ∈ range W, sn11D I N (P 0 1 i c) (P 0 1 i c)) =
        ∑ i ∈ range W, (2 * sn11D I N (P 0 1 i c) (ΔP 1 i c) + sn11D I N (ΔP 1 i c) (ΔP 1 i c)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hp : P 1 1 i c = fun n => P 0 1 i c n + ΔP 1 i c n := funext (hP1_eq 1 i c)
      rw [hp, sn11D_sub_sq]
    linear_combination hVsub + hPsub

  -- Bound 1: Δd and ΔP pointwise bounds
  have hΔd_norm (i : ℕ) (σ : ℝ) {n : ℕ} (hn : n ∈ I) :
      ‖Δd i σ n‖ ≤ 8 * (∑ z ∈ J i, (sn11ZnM z : ℝ) ^ 2) / X := by
    have hn_ge : X / 2 ≤ (n : ℝ) := ha_ge.trans (Nat.cast_le.mpr (mem_Icc.mp (hIeq ▸ hn)).1)
    calc
      ‖Δd i σ n‖ ≤ ∑ z ∈ J i, ‖sn11B0C L z σ n‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ J i, 8 * (sn11ZnM z : ℝ) ^ 2 / X := by
          refine sum_le_sum fun z _ => ?_
          rw [sn11B0C, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sn11B0_nonneg L z σ n)]
          exact sn11B0_le (by linarith) z σ hn_ge
      _ = 8 * (∑ z ∈ J i, (sn11ZnM z : ℝ) ^ 2) / X := by rw [← sum_div, ← mul_sum]

  have hΔP_norm (k i : ℕ) (σ : ℝ) {n : ℕ} (hn : n ∈ I) :
      ‖ΔP k i σ n‖ ≤ 8 * (∑ z ∈ J i, (sn11ZnM z : ℝ) ^ 2) / X := by
    have hsgn : ‖if k = 0 then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
    calc
      ‖ΔP k i σ n‖ = ‖Δd i σ n + (if k = 0 then (1 : ℂ) else -1) * Δd i (σ + 1 / 2) n‖ / 2 := by
          simp [ΔP]
      _ ≤ (‖Δd i σ n‖ + ‖(if k = 0 then (1 : ℂ) else -1) * Δd i (σ + 1 / 2) n‖) / 2 :=
          div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
      _ = (‖Δd i σ n‖ + ‖Δd i (σ + 1 / 2) n‖) / 2 := by rw [norm_mul, hsgn, one_mul]
      _ ≤ (8 * (∑ z ∈ J i, (sn11ZnM z : ℝ) ^ 2) / X +
            8 * (∑ z ∈ J i, (sn11ZnM z : ℝ) ^ 2) / X) / 2 :=
          div_le_div_of_nonneg_right (add_le_add (hΔd_norm i σ hn) (hΔd_norm i (σ + 1 / 2) hn)) (by norm_num)
      _ = 8 * (∑ z ∈ J i, (sn11ZnM z : ℝ) ^ 2) / X := by ring

  have hJsum_sq : (∑ i ∈ range W, ∑ z ∈ J i, (sn11ZnM z : ℝ) ^ 2) = ∑ z ∈ Γ, (sn11ZnM z : ℝ) ^ 2 := by
    rw [← sum_biUnion (fun i hi j hj hij => hJdisj i hi j hj hij), hJunion]

  have hΔV_norm (σ : ℝ) {n : ℕ} (hn : n ∈ I) :
      ‖ΔV σ n‖ ≤ 8 * (∑ z ∈ Γ, (sn11ZnM z : ℝ) ^ 2) / X := by
    calc
      ‖ΔV σ n‖ ≤ ∑ i ∈ range W, ‖ΔP 0 i σ n‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range W, 8 * (∑ z ∈ J i, (sn11ZnM z : ℝ) ^ 2) / X :=
          sum_le_sum fun i _ => hΔP_norm 0 i σ hn
      _ = 8 * (∑ i ∈ range W, ∑ z ∈ J i, (sn11ZnM z : ℝ) ^ 2) / X := by
          rw [← sum_div, ← mul_sum]
      _ = 8 * (∑ z ∈ Γ, (sn11ZnM z : ℝ) ^ 2) / X := by rw [hJsum_sq]

  -- Bound 2: Double correction terms
  have hDΔV_norm : ‖sn11D I N (ΔV c) (ΔV c)‖ ≤
      9216 * η * Real.log (N : ℝ) ^ 3 * ((N : ℝ) * Real.log (N : ℝ) ^ 3) := by
    have hsum_le : ∑ n ∈ I, ArithmeticFunction.vonMangoldt n * ‖ΔV c n‖ ≤
        (∑ n ∈ I, ArithmeticFunction.vonMangoldt n) * (8 * (∑ z ∈ Γ, (sn11ZnM z : ℝ) ^ 2) / X) := by
      rw [sum_mul]
      exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hΔV_norm c hn) ArithmeticFunction.vonMangoldt_nonneg
    have h1 : ∑ n ∈ I, ArithmeticFunction.vonMangoldt n * ‖ΔV c n‖ ≤
        96 * η * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
      calc
        _ ≤ (2 * η * (N : ℝ) * Real.log (N : ℝ)) * (8 * (3 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) / X) :=
            hsum_le.trans (mul_le_mul hSΛ (div_le_div_of_nonneg_right (by gcongr) (by linarith))
              (by positivity) (by positivity))
        _ = 96 * η * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
            have hX0 : X ≠ 0 := by linarith
            rw [hN]; field_simp [hX0]; ring
    calc
      ‖sn11D I N (ΔV c) (ΔV c)‖
          ≤ (∑ n ∈ I, ArithmeticFunction.vonMangoldt n * ‖ΔV c n‖) ^ 2 := by
            simpa [sq] using sn11D_norm_le I N (ΔV c) (ΔV c)
      _ ≤ (96 * η * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (norm_nonneg _)) h1 2
      _ = 9216 * η ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 4 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ 9216 * η * Real.log (N : ℝ) ^ 3 * ((N : ℝ) * Real.log (N : ℝ) ^ 3) := by
          have hη1 : η ^ 2 ≤ η := by nlinarith
          have hlog2 : 1 ≤ Real.log (N : ℝ) ^ 2 := one_le_pow₀ hlN
          calc
            9216 * η ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 4
                ≤ 9216 * η * (N : ℝ) * Real.log (N : ℝ) ^ 4 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hη1 (by positivity)) (by positivity)) (by positivity)
            _ ≤ 9216 * η * (N : ℝ) * (Real.log (N : ℝ) ^ 4 * Real.log (N : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hlog2) (by positivity)
            _ = 9216 * η * Real.log (N : ℝ) ^ 3 * ((N : ℝ) * Real.log (N : ℝ) ^ 3) := by ring

  have hDΔP_norm : ‖∑ i ∈ range W, sn11D I N (ΔP 1 i c) (ΔP 1 i c)‖ ≤
      9216 * η * Real.log (N : ℝ) ^ 3 * ((N : ℝ) * Real.log (N : ℝ) ^ 3) := by
    let α (i : ℕ) : ℝ := (∑ n ∈ I, ArithmeticFunction.vonMangoldt n) *
      (8 * (∑ z ∈ J i, (sn11ZnM z : ℝ) ^ 2) / X)
    have hα_nn (i : ℕ) : 0 ≤ α i := by positivity
    have hterm (i : ℕ) : ‖sn11D I N (ΔP 1 i c) (ΔP 1 i c)‖ ≤ α i ^ 2 := by
      have hsum_le : ∑ n ∈ I, ArithmeticFunction.vonMangoldt n * ‖ΔP 1 i c n‖ ≤ α i := by
        dsimp [α]; rw [sum_mul]
        exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hΔP_norm 1 i c hn) ArithmeticFunction.vonMangoldt_nonneg
      calc
        ‖sn11D I N (ΔP 1 i c) (ΔP 1 i c)‖
            ≤ (∑ n ∈ I, ArithmeticFunction.vonMangoldt n * ‖ΔP 1 i c n‖) ^ 2 := by
              simpa [sq] using sn11D_norm_le I N (ΔP 1 i c) (ΔP 1 i c)
        _ ≤ α i ^ 2 := pow_le_pow_left₀ (sum_nonneg fun _ _ =>
              mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (norm_nonneg _)) hsum_le 2
    have hsum_α : ∑ i ∈ range W, α i ≤ 96 * η * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
      have heq : ∑ i ∈ range W, α i =
          (∑ n ∈ I, ArithmeticFunction.vonMangoldt n) * (8 * (∑ z ∈ Γ, (sn11ZnM z : ℝ) ^ 2) / X) := by
        dsimp [α]
        rw [← mul_sum, ← sum_div, ← mul_sum, hJsum_sq]
      rw [heq]
      calc
        _ ≤ (2 * η * (N : ℝ) * Real.log (N : ℝ)) * (8 * (3 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) / X) :=
            mul_le_mul hSΛ (div_le_div_of_nonneg_right (by gcongr) (by linarith)) (by positivity) (by positivity)
        _ = 96 * η * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
            have hX0 : X ≠ 0 := by linarith
            rw [hN]; field_simp [hX0]; ring
    calc
      ‖∑ i ∈ range W, sn11D I N (ΔP 1 i c) (ΔP 1 i c)‖
          ≤ ∑ i ∈ range W, ‖sn11D I N (ΔP 1 i c) (ΔP 1 i c)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range W, α i ^ 2 := sum_le_sum fun i _ => hterm i
      _ ≤ (∑ i ∈ range W, α i) ^ 2 := sn11SumSqLe (range W) α (fun i _ => hα_nn i)
      _ ≤ (96 * η * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sum_nonneg fun i _ => hα_nn i) hsum_α 2
      _ = 9216 * η ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 4 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ 9216 * η * Real.log (N : ℝ) ^ 3 * ((N : ℝ) * Real.log (N : ℝ) ^ 3) := by
          have hη1 : η ^ 2 ≤ η := by nlinarith
          have hlog2 : 1 ≤ Real.log (N : ℝ) ^ 2 := one_le_pow₀ hlN
          calc
            9216 * η ^ 2 * (N : ℝ) * Real.log (N : ℝ) ^ 4
                ≤ 9216 * η * (N : ℝ) * Real.log (N : ℝ) ^ 4 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hη1 (by positivity)) (by positivity)) (by positivity)
            _ ≤ 9216 * η * (N : ℝ) * (Real.log (N : ℝ) ^ 4 * Real.log (N : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hlog2) (by positivity)
            _ = 9216 * η * Real.log (N : ℝ) ^ 3 * ((N : ℝ) * Real.log (N : ℝ) ^ 3) := by ring

  -- Bound 3: Shared Γ × Γ mixed-term bound
  let pairBound (y z : ℝ) : ℝ :=
    64 * η * Real.log (N : ℝ) * (sn11ZnM z : ℝ) ^ 2 * (sn11ZnM y : ℝ) *
      (4 * C7 * Real.log (N : ℝ) ^ 4 + 456 * Real.sqrt (N : ℝ) / y)
  have hPair_sum : (∑ y ∈ Γ, ∑ z ∈ Γ, pairBound y z) ≤
      (192 * C7 + 3151872) * η * Real.log (N : ℝ) ^ 3 * ((N : ℝ) * Real.log (N : ℝ) ^ 3) := by
    have hfactor : (∑ y ∈ Γ, ∑ z ∈ Γ, pairBound y z) =
        64 * η * Real.log (N : ℝ) * (∑ z ∈ Γ, (sn11ZnM z : ℝ) ^ 2) *
          (∑ y ∈ Γ, (sn11ZnM y : ℝ) * (4 * C7 * Real.log (N : ℝ) ^ 4 + 456 * Real.sqrt (N : ℝ) / y)) := by
      simp only [pairBound]
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      calc
        ∑ z ∈ Γ, 64 * η * Real.log (N : ℝ) * (sn11ZnM z : ℝ) ^ 2 * (sn11ZnM y : ℝ) *
            (4 * C7 * Real.log (N : ℝ) ^ 4 + 456 * Real.sqrt (N : ℝ) / y)
            = ∑ z ∈ Γ, (sn11ZnM z : ℝ) ^ 2 * (64 * η * Real.log (N : ℝ) *
                ((sn11ZnM y : ℝ) * (4 * C7 * Real.log (N : ℝ) ^ 4 + 456 * Real.sqrt (N : ℝ) / y))) := by
              refine sum_congr rfl fun z _ => by ring
        _ = (∑ z ∈ Γ, (sn11ZnM z : ℝ) ^ 2) * (64 * η * Real.log (N : ℝ) *
              ((sn11ZnM y : ℝ) * (4 * C7 * Real.log (N : ℝ) ^ 4 + 456 * Real.sqrt (N : ℝ) / y))) := by
            rw [← sum_mul]
        _ = _ := by ring
    have hy_sum : (∑ y ∈ Γ, (sn11ZnM y : ℝ) * (4 * C7 * Real.log (N : ℝ) ^ 4 + 456 * Real.sqrt (N : ℝ) / y)) ≤
        (C7 + 16416) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 4 := by
      have heq : (∑ y ∈ Γ, (sn11ZnM y : ℝ) * (4 * C7 * Real.log (N : ℝ) ^ 4 + 456 * Real.sqrt (N : ℝ) / y)) =
          4 * C7 * Real.log (N : ℝ) ^ 4 * ((∑ y ∈ Γ, sn11ZnM y : ℕ) : ℝ) +
          456 * Real.sqrt (N : ℝ) * (∑ y ∈ Γ, (sn11ZnM y : ℝ) / y) := by
        simp only [mul_add, sum_add_distrib, Nat.cast_sum]
        congr 1
        · rw [mul_sum]
          refine sum_congr rfl fun y _ => by ring
        · rw [mul_sum]
          refine sum_congr rfl fun y _ => by ring
      rw [heq]
      have h1 : 4 * C7 * Real.log (N : ℝ) ^ 4 * ((∑ y ∈ Γ, sn11ZnM y : ℕ) : ℝ) ≤
          C7 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 4 := by
        calc
          _ ≤ 4 * C7 * Real.log (N : ℝ) ^ 4 * (Real.sqrt (N : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left hcap_le (by positivity)
          _ = C7 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 4 := by ring
      have hlog_sq_le : Real.log (N : ℝ) ^ 2 ≤ Real.log (N : ℝ) ^ 4 :=
        pow_le_pow_right₀ hlN (by norm_num)
      have h2 : 456 * Real.sqrt (N : ℝ) * (∑ y ∈ Γ, (sn11ZnM y : ℝ) / y) ≤
          16416 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 4 := by
        calc
          _ ≤ 456 * Real.sqrt (N : ℝ) * (36 * Real.log (N : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hInvSum (by positivity)
          _ ≤ 456 * Real.sqrt (N : ℝ) * (36 * Real.log (N : ℝ) ^ 4) := by gcongr
          _ = 16416 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 4 := by ring
      linarith
    rw [hfactor]
    calc
      _ ≤ 64 * η * Real.log (N : ℝ) * (3 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) *
            ((C7 + 16416) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSqSum (by positivity)) hy_sum
            (sum_nonneg fun y hy => by
              have hy0 : 0 < y := by linarith [((hg y).mp hy).1]
              positivity)
            (by positivity)
      _ = (192 * C7 + 3151872) * η * Real.log (N : ℝ) ^ 3 *
            ((Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * Real.log (N : ℝ) ^ 3) := by ring
      _ = (192 * C7 + 3151872) * η * Real.log (N : ℝ) ^ 3 * ((N : ℝ) * Real.log (N : ℝ) ^ 3) := by
          rw [Real.mul_self_sqrt (by positivity)]

  have hSingle_J (i j : ℕ) (σ₁ σ₂ : ℝ) :
      ‖sn11D I N (d 0 i σ₁) (Δd j σ₂)‖ ≤ ∑ y ∈ J i, ∑ z ∈ J j, pairBound y z := by
    have h1 : sn11D I N (d 0 i σ₁) (Δd j σ₂) =
        ∑ y ∈ J i, ∑ z ∈ J j, sn11D I N (sn11P0 L y σ₁) (sn11B0C L z σ₂) := by
      have hf : d 0 i σ₁ = fun n => ∑ y ∈ J i, sn11P0 L y σ₁ n := funext (hd0_eq i σ₁)
      have hg' : Δd j σ₂ = fun n => ∑ z ∈ J j, sn11B0C L z σ₂ n := funext fun n => rfl
      rw [hf, hg', sn11D_sum_left]
      refine sum_congr rfl fun y _ => sn11D_sum_right _ _ _ _ _
    rw [h1]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_))
    have hyG : y ∈ Γ := (mem_filter.mp (by rw [hJ i] at hy; exact hy)).1
    have hy0 : 10 ≤ y := ha.trans (((hg y).mp hyG).1.le)
    have hyB : y ≤ Real.sqrt (N : ℝ) := (((hg y).mp hyG).2.1).trans hB_sqrtN
    rw [hI, hL]
    exact sn11SinglePairBound hC7 hSN7 hN hx (hL ▸ hL4) he0 he hηX hXN hy0 hyB σ₁ σ₂

  have hMixP (k i j : ℕ) :
      ‖sn11D I N (P 0 k i c) (ΔP k j c)‖ ≤ ∑ y ∈ J i, ∑ z ∈ J j, pairBound y z := by
    have hP0_eq : P 0 k i c = fun n =>
        (1 / 2 : ℂ) * d 0 i c n + ((if k = 0 then (1 : ℂ) else -1) / 2) * d 0 i (c + 1 / 2) n := by
      ext n; simp only [P]; ring
    have hΔP_eq : ΔP k j c = fun n =>
        (1 / 2 : ℂ) * Δd j c n + ((if k = 0 then (1 : ℂ) else -1) / 2) * Δd j (c + 1 / 2) n := by
      ext n; simp only [ΔP]; ring
    have h4 : sn11D I N (P 0 k i c) (ΔP k j c) =
        ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * sn11D I N (d 0 i c) (Δd j c)) +
         (1 / 2 : ℂ) * (((if k = 0 then (1 : ℂ) else -1) / 2) * sn11D I N (d 0 i c) (Δd j (c + 1 / 2)))) +
        (((if k = 0 then (1 : ℂ) else -1) / 2) * ((1 / 2 : ℂ) * sn11D I N (d 0 i (c + 1 / 2)) (Δd j c)) +
         ((if k = 0 then (1 : ℂ) else -1) / 2) * (((if k = 0 then (1 : ℂ) else -1) / 2) *
           sn11D I N (d 0 i (c + 1 / 2)) (Δd j (c + 1 / 2)))) := by
      rw [hP0_eq, hΔP_eq]
      simp only [sn11D_add_left, sn11D_add_right, sn11D_smul_left, sn11D_smul_right]
      ring
    rw [h4]
    have hns : ‖if k = 0 then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
    have hn1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hn2 : ‖(if k = 0 then (1 : ℂ) else -1) / 2‖ = 1 / 2 := by rw [norm_div, hns]; norm_num
    have ht1 := hSingle_J i j c c
    have ht2 := hSingle_J i j c (c + 1 / 2)
    have ht3 := hSingle_J i j (c + 1 / 2) c
    have ht4 := hSingle_J i j (c + 1 / 2) (c + 1 / 2)
    have hsub1 : ‖(1 / 2 : ℂ) * ((1 / 2 : ℂ) * sn11D I N (d 0 i c) (Δd j c)) +
         (1 / 2 : ℂ) * (((if k = 0 then (1 : ℂ) else -1) / 2) * sn11D I N (d 0 i c) (Δd j (c + 1 / 2)))‖ ≤
        (1 / 4) * (∑ y ∈ J i, ∑ z ∈ J j, pairBound y z) +
        (1 / 4) * (∑ y ∈ J i, ∑ z ∈ J j, pairBound y z) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, hn1]; linarith
      · rw [norm_mul, norm_mul, hn1, hn2]; linarith
    have hsub2 : ‖((if k = 0 then (1 : ℂ) else -1) / 2) * ((1 / 2 : ℂ) * sn11D I N (d 0 i (c + 1 / 2)) (Δd j c)) +
         ((if k = 0 then (1 : ℂ) else -1) / 2) * (((if k = 0 then (1 : ℂ) else -1) / 2) *
           sn11D I N (d 0 i (c + 1 / 2)) (Δd j (c + 1 / 2)))‖ ≤
        (1 / 4) * (∑ y ∈ J i, ∑ z ∈ J j, pairBound y z) +
        (1 / 4) * (∑ y ∈ J i, ∑ z ∈ J j, pairBound y z) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, hn2, hn1]; linarith
      · rw [norm_mul, norm_mul, hn2]; linarith
    refine (norm_add_le _ _).trans ?_
    linarith

  have hMixV : ‖sn11D I N (V 0 0 c) (ΔV c)‖ ≤
      (192 * C7 + 3151872) * η * Real.log (N : ℝ) ^ 3 * ((N : ℝ) * Real.log (N : ℝ) ^ 3) := by
    have hv0 : V 0 0 c = fun n => ∑ i ∈ range W, P 0 0 i c n := rfl
    have hdv : ΔV c = fun n => ∑ j ∈ range W, ΔP 0 j c n := rfl
    rw [hv0, hdv, sn11D_sum_left]
    calc
      ‖∑ i ∈ range W, sn11D I N (P 0 0 i c) (fun n => ∑ j ∈ range W, ΔP 0 j c n)‖
          ≤ ∑ i ∈ range W, ‖sn11D I N (P 0 0 i c) (fun n => ∑ j ∈ range W, ΔP 0 j c n)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range W, ∑ j ∈ range W, ‖sn11D I N (P 0 0 i c) (ΔP 0 j c)‖ := by
          refine sum_le_sum fun i _ => ?_
          rw [sn11D_sum_right]
          exact norm_sum_le _ _
      _ ≤ ∑ i ∈ range W, ∑ j ∈ range W, ∑ y ∈ J i, ∑ z ∈ J j, pairBound y z :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hMixP 0 i j
      _ = ∑ y ∈ Γ, ∑ z ∈ Γ, pairBound y z := by
          have hinner : ∀ y : ℝ, ∑ j ∈ range W, ∑ z ∈ J j, pairBound y z = ∑ z ∈ Γ, pairBound y z := by
            intro y
            rw [← sum_biUnion (fun i hi j hj hij => hJdisj i hi j hj hij), hJunion]
          calc
            _ = ∑ i ∈ range W, ∑ y ∈ J i, ∑ j ∈ range W, ∑ z ∈ J j, pairBound y z := by
                refine sum_congr rfl fun i _ => sum_comm
            _ = ∑ i ∈ range W, ∑ y ∈ J i, ∑ z ∈ Γ, pairBound y z := by
                refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => hinner y
            _ = ∑ y ∈ Γ, ∑ z ∈ Γ, pairBound y z := by
                rw [← sum_biUnion (fun i hi j hj hij => hJdisj i hi j hj hij), hJunion]
      _ ≤ _ := hPair_sum

  have hMixOdd : ‖∑ i ∈ range W, sn11D I N (P 0 1 i c) (ΔP 1 i c)‖ ≤
      (192 * C7 + 3151872) * η * Real.log (N : ℝ) ^ 3 * ((N : ℝ) * Real.log (N : ℝ) ^ 3) := by
    calc
      ‖∑ i ∈ range W, sn11D I N (P 0 1 i c) (ΔP 1 i c)‖
          ≤ ∑ i ∈ range W, ‖sn11D I N (P 0 1 i c) (ΔP 1 i c)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range W, ∑ y ∈ J i, ∑ z ∈ J i, pairBound y z :=
          sum_le_sum fun i _ => hMixP 1 i i
      _ ≤ ∑ i ∈ range W, ∑ y ∈ J i, ∑ z ∈ Γ, pairBound y z := by
          refine sum_le_sum fun i _ => sum_le_sum fun y hy => ?_
          have hyG : y ∈ Γ := (mem_filter.mp (by rw [hJ i] at hy; exact hy)).1
          have hy0 : 0 < y := by linarith [((hg y).mp hyG).1]
          have hsub : J i ⊆ Γ := by rw [hJ i]; exact filter_subset _ _
          exact sum_le_sum_of_subset_of_nonneg hsub fun z hz _ => by
            dsimp [pairBound]
            positivity
      _ = ∑ y ∈ Γ, ∑ z ∈ Γ, pairBound y z := by
          rw [← sum_biUnion (fun i hi j hj hij => hJdisj i hi j hj hij), hJunion]
      _ ≤ _ := hPair_sum

  -- Combine everything!
  rw [hsplit]
  have h2norm : (‖(2 : ℂ)‖ : ℝ) = 2 := by norm_num
  have h1 := norm_add_le (2 * sn11D I N (V 0 0 c) (ΔV c)) (sn11D I N (ΔV c) (ΔV c))
  have h2 : ‖∑ i ∈ range W, (2 * sn11D I N (P 0 1 i c) (ΔP 1 i c) + sn11D I N (ΔP 1 i c) (ΔP 1 i c))‖ ≤
      2 * ‖∑ i ∈ range W, sn11D I N (P 0 1 i c) (ΔP 1 i c)‖ +
        ‖∑ i ∈ range W, sn11D I N (ΔP 1 i c) (ΔP 1 i c)‖ := by
    rw [sum_add_distrib, ← mul_sum]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, h2norm]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [norm_mul, h2norm]
  let U : ℝ := η * Real.log (N : ℝ) ^ 3 * ((N : ℝ) * Real.log (N : ℝ) ^ 3)
  have hU : 0 ≤ U := by positivity
  calc
    2 * ‖sn11D I N (V 0 0 c) (ΔV c)‖ + ‖sn11D I N (ΔV c) (ΔV c)‖ +
        (2 * ‖∑ i ∈ range W, sn11D I N (P 0 1 i c) (ΔP 1 i c)‖ +
          ‖∑ i ∈ range W, sn11D I N (ΔP 1 i c) (ΔP 1 i c)‖)
        ≤ 2 * ((192 * C7 + 3151872) * U) + 9216 * U +
            (2 * ((192 * C7 + 3151872) * U) + 9216 * U) := by
          linarith [hMixV, hDΔV_norm, hMixOdd, hDΔP_norm]
    _ = (768 * C7 + 12625920) * U := by ring
    _ ≤ (4000 * C7 + 65000000) * U :=
          mul_le_mul_of_nonneg_right (by linarith) hU
    _ = (4000 * C7 + 65000000) * η * Real.log (N : ℝ) ^ 3 * ((N : ℝ) * Real.log (N : ℝ) ^ 3) := by
          dsimp [U]; ring

/-! ### Part 5: Final theorem -/

private lemma sn11Large (C7 ε : ℝ) (hc : 0 < C7) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 100 ≤ N ∧
      let A := (N : ℝ) ^ (1 / 4 : ℝ)
      let X := (N : ℝ) / 2
      let η := (N : ℝ) ^ (-1 / 10 : ℝ)
      10 ≤ A ∧ 12 ≤ Real.log A ∧ A + 10 ≤ Real.sqrt (N : ℝ) / 4 ∧
      4 ≤ X ∧ 4 ≤ Real.log X ∧ 1 ≤ Real.log (N : ℝ) ∧ η ≤ 1 / 5 ∧ 1 ≤ η * X ∧
      (4000 * C7 + 65000000) * η * Real.log (N : ℝ) ^ 3 ≤ ε := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hA : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hn
  have hx : Tendsto (fun N : ℕ => (N : ℝ) / 2) atTop atTop :=
    hn.atTop_div_const (by norm_num)
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hn
  have hηX : Tendsto (fun N : ℕ => (N : ℝ) ^ (9 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp hn
  have hs := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (by positivity : 0 < ε / (4000 * C7 + 65000000))
  filter_upwards [eventually_ge_atTop 100, hA.eventually_ge_atTop 12,
    hA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 12),
    hx.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 4),
    hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5)),
    hηX.eventually_ge_atTop 2,
    hn.eventually hs] with N hN ha hal hxl hnl het hxp h
  have h0 : (0 : ℝ) < N := by positivity
  have h1 : (100 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (N : ℝ) := by
    rw [← Real.rpow_mul_natCast h0.le, Real.sqrt_eq_rpow]
    norm_num
  refine ⟨hN, by linarith, hal, by nlinarith, by linarith, hxl, hnl, ?_, ?_, ?_⟩
  · rw [neg_div]
    exact le_of_lt het
  · have hmul : (N : ℝ) ^ (-1 / 10 : ℝ) * ((N : ℝ) / 2) = (N : ℝ) ^ (9 / 10 : ℝ) / 2 := by
      have hpow : (N : ℝ) ^ (-1 / 10 : ℝ) * (N : ℝ) = (N : ℝ) ^ (9 / 10 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add h0]
        norm_num
      linarith
    rw [hmul]
    linarith
  simp only [Real.norm_eq_abs, show Real.log (N : ℝ) ^ (3 : ℝ) = Real.log (N : ℝ) ^ (3 : ℕ) by
      simpa using Real.rpow_natCast (Real.log (N : ℝ)) 3,
    abs_of_pos (by positivity : 0 < Real.log (N : ℝ) ^ 3),
    abs_of_nonneg (Real.rpow_nonneg h0.le _)] at h
  rw [neg_div, Real.rpow_neg h0.le, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  linarith

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SN11 : (RiemannHypothesis →
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I)
let X := (N:ℝ)/2
let L := Real.log X
let η := (N:ℝ)^(-1/10:ℝ)
let A := (N:ℝ)^(1/4:ℝ)
let cap := ⌊Real.sqrt (X*(1-η))/4⌋₊
∀ (W : ℕ) (t : ℕ → ℝ) (Γ : Finset ℝ), 0 < W → t 0 = A →
let B := t W
(∀ i < W, t i < t (i+1) ∧ t (i+1) = min B (t i + Real.log N^2*Real.sqrt (t i))) →
(∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < mult y) → B ∈ Γ →
let M := ∑ y ∈ Γ, mult y
M ≤ cap → (∀ y : ℝ, B < y → 0 < mult y →
  (∀ z : ℝ, B < z → z < y → mult z = 0) → cap < M+mult y) →
let J : ℕ → Finset ℝ := fun i => Γ.filter (fun y => t i < y ∧ y ≤ t (i+1))
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let δ := 2*Real.pi/L
let s : ℝ → ℝ → ℝ := fun y c => δ*((⌊y/δ-c+1/2⌋:ℤ)+c)
let d : ℕ → ℕ → ℝ → ℕ → ℂ := fun r i c n =>
  ∑ y ∈ J i, let m := (mult y:ℝ)
             let v := Real.log n
             let u := s y c
             let b := 2*m^2/(n:ℝ)*(1-Real.cos ((u-y)*v))
             ((-2*m/Real.sqrt n*(Real.cos (u*v)-Real.cos (y*v)) + (if r = 1 then b else 0):ℝ):ℂ)
let P : ℕ → ℕ → ℕ → ℝ → ℕ → ℂ := fun r k i c n =>
  (d r i c n + (if k = 0 then 1 else -1)*d r i (c+1/2) n)/2
let V : ℕ → ℕ → ℝ → ℕ → ℂ := fun r k c n => ∑ i ∈ Finset.range W, P r k i c n
let H : (ℝ → ℂ) → ℂ := fun f => ∫ c in Set.Icc (0:ℝ) 1, f c*e (-4*Real.pi*c)
let Λ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
let I := (Finset.Icc 1 N).filter (fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η))
let D : (ℕ → ℂ) → (ℕ → ℂ) → ℂ := fun f g =>
 ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ N then ((Λ n*Λ m:ℝ):ℂ)*f n*g m else 0
let Q : ℕ → ℂ := fun r => H (fun c =>
  D (V r 0 c) (V r 0 c) + ∑ i ∈ Finset.range W, D (P r 1 i c) (P r 1 i c))
‖Q 1-Q 0‖ ≤ ε*(N:ℝ)*Real.log N^3) := by
  intro rh ε hε
  obtain ⟨C7, hC7, hSN7_raw⟩ := Conjectures.TriangleLogSaving.SN7 rh
  have hSN7 : sn11VnHyp C7 := fun X y a b hX hy ha hab hb =>
    hSN7_raw X y a b hX ⟨ha, hab, hb, hy⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (sn11Large C7 ε hC7 hε)
  refine ⟨N₀, (hN₀ N₀ le_rfl).1, ?_⟩
  intro N hN mult X L η A cap W t Γ hw ht0 B hstep hg _ M hm _ J e δ s d P V H Λ I D Q
  obtain ⟨hN100, ha, hla, hc, hx, hL4, hlN, he', hηX, hε'⟩ := hN₀ N hN
  have he0 : 0 < η := by unfold η; positivity
  have hN10 : 10 ≤ N := by omega
  -- Identify local `D`, `P`, `V`, `s` with our helpers
  have hs_eq (y σ : ℝ) : s y σ = sn11S L y σ := rfl
  have hD_eq (f g : ℕ → ℂ) : D f g = sn11D I N f g := rfl
  have hd_eq (r i : ℕ) (σ : ℝ) (n : ℕ) :
      d r i σ n = ∑ y ∈ J i,
        ((-2 * (sn11ZnM y : ℝ) / Real.sqrt n * (Real.cos (sn11S L y σ * Real.log n) - Real.cos (y * Real.log n)) +
          (if r = 1 then 2 * (sn11ZnM y : ℝ) ^ 2 / (n : ℝ) * (1 - Real.cos ((sn11S L y σ - y) * Real.log n)) else 0) : ℝ) : ℂ) := by
    rfl
  -- Measurability & integrability of the two integrands on Set.Icc (0 : ℝ) 1
  have hm_d (r i : ℕ) (c₀ : ℝ) (n : ℕ) : Measurable (fun c : ℝ => d r i (c + c₀) n) := by
    refine Finset.measurable_sum _ fun y _ => Complex.measurable_ofReal.comp ?_
    have hs_m : Measurable (fun c : ℝ => sn11S L y (c + c₀)) := sn11S_measurable L y c₀
    have hcos1 : Measurable (fun c : ℝ => Real.cos (sn11S L y (c + c₀) * Real.log n)) :=
      Real.measurable_cos.comp (hs_m.mul_const _)
    have hcos2 : Measurable (fun c : ℝ => Real.cos ((sn11S L y (c + c₀) - y) * Real.log n)) :=
      Real.measurable_cos.comp ((hs_m.sub_const y).mul_const _)
    exact (measurable_const.mul (hcos1.sub_const _)).add
      (by
        by_cases hr : r = 1 <;> simp only [hr, ite_true, ite_false]
        · exact measurable_const.mul (measurable_const.sub hcos2)
        · exact measurable_const)
  have hm_P (r k i : ℕ) (n : ℕ) : Measurable (fun c : ℝ => P r k i c n) := by
    have h1 : Measurable (fun c : ℝ => d r i (c + 0) n) := hm_d r i 0 n
    simp only [add_zero] at h1
    exact (h1.add (measurable_const.mul (hm_d r i (1 / 2) n))).div_const 2
  have hm_V (r k : ℕ) (n : ℕ) : Measurable (fun c : ℝ => V r k c n) :=
    Finset.measurable_sum _ fun i _ => hm_P r k i n
  have hm_D (f g : ℝ → ℕ → ℂ) (hf : ∀ n, Measurable (fun c => f c n))
      (hg' : ∀ n, Measurable (fun c => g c n)) : Measurable (fun c : ℝ => D (f c) (g c)) := by
    refine Finset.measurable_sum _ fun n _ => Finset.measurable_sum _ fun m _ => ?_
    by_cases hnm : n + m ≤ N
    · simp only [hnm, ite_true]
      exact (measurable_const.mul (hf n)).mul (hg' m)
    · simp only [hnm, ite_false]
      exact measurable_const
  have hm_integrand (r : ℕ) : Measurable (fun c : ℝ =>
      (D (V r 0 c) (V r 0 c) + ∑ i ∈ range W, D (P r 1 i c) (P r 1 i c)) * e (-4 * Real.pi * c)) := by
    have he_m : Measurable (fun c : ℝ => e (-4 * Real.pi * c)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)))).measurable
    exact ((hm_D (V r 0) (V r 0) (hm_V r 0) (hm_V r 0)).add
      (Finset.measurable_sum _ fun i _ => hm_D (P r 1 i) (P r 1 i) (hm_P r 1 i) (hm_P r 1 i))).mul he_m
  -- Uniform bound on Set.Icc (0 : ℝ) 1 for integrability
  have hbd_d (r i : ℕ) (σ : ℝ) (n : ℕ) : ‖d r i σ n‖ ≤
      ∑ y ∈ J i, (4 * (sn11ZnM y : ℝ) + 4 * (sn11ZnM y : ℝ) ^ 2) := by
    calc
      ‖d r i σ n‖ ≤ ∑ y ∈ J i, ‖((-2 * (sn11ZnM y : ℝ) / Real.sqrt n *
          (Real.cos (sn11S L y σ * Real.log n) - Real.cos (y * Real.log n)) +
          (if r = 1 then 2 * (sn11ZnM y : ℝ) ^ 2 / (n : ℝ) *
            (1 - Real.cos ((sn11S L y σ - y) * Real.log n)) else 0) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ y ∈ J i, (4 * (sn11ZnM y : ℝ) + 4 * (sn11ZnM y : ℝ) ^ 2) := by
          refine sum_le_sum fun y _ => ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          have hcos1 : |Real.cos (sn11S L y σ * Real.log n) - Real.cos (y * Real.log n)| ≤ 2 :=
            (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one (sn11S L y σ * Real.log n), Real.abs_cos_le_one (y * Real.log n)])
          have hcos2 : |1 - Real.cos ((sn11S L y σ - y) * Real.log n)| ≤ 2 :=
            (abs_sub _ _).trans (by rw [abs_one]; linarith [Real.abs_cos_le_one ((sn11S L y σ - y) * Real.log n)])
          have hsqrt : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
          have h1 : |-2 * (sn11ZnM y : ℝ) / Real.sqrt n *
              (Real.cos (sn11S L y σ * Real.log n) - Real.cos (y * Real.log n))| ≤ 4 * (sn11ZnM y : ℝ) := by
            rw [abs_mul, abs_div, abs_mul, abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), neg_neg,
              abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hsqrt]
            by_cases hn0 : Real.sqrt n = 0
            · simp [hn0]
            · have hn1 : 1 ≤ Real.sqrt n := by
                have hnz : n ≠ 0 := fun h => by simp [h] at hn0
                exact Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hnz))
              calc
                2 * (sn11ZnM y : ℝ) / Real.sqrt n * |Real.cos (sn11S L y σ * Real.log n) - Real.cos (y * Real.log n)|
                    ≤ 2 * (sn11ZnM y : ℝ) / 1 * 2 :=
                      mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by norm_num) hn1) hcos1 (abs_nonneg _) (by positivity)
                _ = 4 * (sn11ZnM y : ℝ) := by ring
          have h2 : |if r = 1 then 2 * (sn11ZnM y : ℝ) ^ 2 / (n : ℝ) *
              (1 - Real.cos ((sn11S L y σ - y) * Real.log n)) else 0| ≤ 4 * (sn11ZnM y : ℝ) ^ 2 := by
            split_ifs
            · by_cases hn0 : n = 0
              · simp [hn0]
              · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
                rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)),
                  abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
                calc
                  2 * (sn11ZnM y : ℝ) ^ 2 / (n : ℝ) * |1 - Real.cos ((sn11S L y σ - y) * Real.log n)|
                      ≤ 2 * (sn11ZnM y : ℝ) ^ 2 / 1 * 2 :=
                        mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by norm_num) hn1) hcos2 (abs_nonneg _) (by positivity)
                  _ = 4 * (sn11ZnM y : ℝ) ^ 2 := by ring
            · simp
          exact (abs_add_le _ _).trans (add_le_add h1 h2)
  let K₀ : ℝ := ∑ y ∈ Γ, (4 * (sn11ZnM y : ℝ) + 4 * (sn11ZnM y : ℝ) ^ 2)
  have hK₀_nn : 0 ≤ K₀ := sum_nonneg fun _ _ => by positivity
  have hbd_J (r i : ℕ) (σ : ℝ) (n : ℕ) : ‖d r i σ n‖ ≤ K₀ := by
    refine (hbd_d r i σ n).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    rw [show J i = Γ.filter (fun y => t i < y ∧ y ≤ t (i + 1)) from rfl]
    exact filter_subset _ _
  have hbd_P (r k i : ℕ) (σ : ℝ) (n : ℕ) : ‖P r k i σ n‖ ≤ K₀ := by
    have hsgn : ‖if k = 0 then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
    calc
      ‖P r k i σ n‖ = ‖d r i σ n + (if k = 0 then (1 : ℂ) else -1) * d r i (σ + 1 / 2) n‖ / 2 := by
          simp [P]
      _ ≤ (‖d r i σ n‖ + ‖d r i (σ + 1 / 2) n‖) / 2 := by
          refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (by norm_num)
          rw [norm_mul, hsgn, one_mul]
      _ ≤ (K₀ + K₀) / 2 := div_le_div_of_nonneg_right (add_le_add (hbd_J r i σ n) (hbd_J r i (σ + 1 / 2) n)) (by norm_num)
      _ = K₀ := by ring
  have hbd_V (r k : ℕ) (σ : ℝ) (n : ℕ) : ‖V r k σ n‖ ≤ (W : ℝ) * K₀ := by
    calc
      ‖V r k σ n‖ ≤ ∑ i ∈ range W, ‖P r k i σ n‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range W, K₀ := sum_le_sum fun i _ => hbd_P r k i σ n
      _ = (W : ℝ) * K₀ := by rw [sum_const, card_range, nsmul_eq_mul]
  let S_Λ := ∑ n ∈ I, Λ n
  have hSΛ_nn : 0 ≤ S_Λ := sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  let M_int : ℝ := (S_Λ * ((W : ℝ) * K₀)) ^ 2 + (W : ℝ) * (S_Λ * K₀) ^ 2
  have hInt (r : ℕ) : IntegrableOn (fun c : ℝ =>
      (D (V r 0 c) (V r 0 c) + ∑ i ∈ range W, D (P r 1 i c) (P r 1 i c)) * e (-4 * Real.pi * c)) (Set.Icc (0 : ℝ) 1) := by
    refine IntegrableOn.of_bound (measure_Icc_lt_top) (hm_integrand r).aestronglyMeasurable M_int ?_
    filter_upwards with c
    have he1 : ‖e (-4 * Real.pi * c)‖ = 1 := by simp [e, Complex.norm_exp]
    rw [norm_mul, he1, mul_one]
    have hV_bd : ‖D (V r 0 c) (V r 0 c)‖ ≤ (S_Λ * ((W : ℝ) * K₀)) ^ 2 := by
      have hsum : ∑ n ∈ I, Λ n * ‖V r 0 c n‖ ≤ S_Λ * ((W : ℝ) * K₀) := by
        dsimp [S_Λ]; rw [sum_mul]
        exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hbd_V r 0 c n) ArithmeticFunction.vonMangoldt_nonneg
      calc
        ‖D (V r 0 c) (V r 0 c)‖ ≤ (∑ n ∈ I, Λ n * ‖V r 0 c n‖) ^ 2 := by
            simpa only [hD_eq, sq] using sn11D_norm_le I N (V r 0 c) (V r 0 c)
        _ ≤ (S_Λ * ((W : ℝ) * K₀)) ^ 2 :=
            pow_le_pow_left₀ (sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (norm_nonneg _)) hsum 2
    have hP_bd : ‖∑ i ∈ range W, D (P r 1 i c) (P r 1 i c)‖ ≤ (W : ℝ) * (S_Λ * K₀) ^ 2 := by
      calc
        ‖∑ i ∈ range W, D (P r 1 i c) (P r 1 i c)‖
            ≤ ∑ i ∈ range W, ‖D (P r 1 i c) (P r 1 i c)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ range W, (S_Λ * K₀) ^ 2 := by
            refine sum_le_sum fun i _ => ?_
            have hsum : ∑ n ∈ I, Λ n * ‖P r 1 i c n‖ ≤ S_Λ * K₀ := by
              dsimp [S_Λ]; rw [sum_mul]
              exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hbd_P r 1 i c n) ArithmeticFunction.vonMangoldt_nonneg
            calc
              ‖D (P r 1 i c) (P r 1 i c)‖ ≤ (∑ n ∈ I, Λ n * ‖P r 1 i c n‖) ^ 2 := by
                  simpa only [hD_eq, sq] using sn11D_norm_le I N (P r 1 i c) (P r 1 i c)
              _ ≤ (S_Λ * K₀) ^ 2 :=
                  pow_le_pow_left₀ (sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (norm_nonneg _)) hsum 2
        _ = (W : ℝ) * (S_Λ * K₀) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
    exact (norm_add_le _ _).trans (add_le_add hV_bd hP_bd)
  have hQ_sub : Q 1 - Q 0 = ∫ c in Set.Icc (0 : ℝ) 1,
      ((D (V 1 0 c) (V 1 0 c) + ∑ i ∈ range W, D (P 1 1 i c) (P 1 1 i c)) -
       (D (V 0 0 c) (V 0 0 c) + ∑ i ∈ range W, D (P 0 1 i c) (P 0 1 i c))) * e (-4 * Real.pi * c) := by
    dsimp [Q, H]
    rw [← integral_sub (hInt 1) (hInt 0)]
    refine setIntegral_congr_fun measurableSet_Icc fun c _ => ?_
    ring
  rw [hQ_sub]
  let B_tot := (4000 * C7 + 65000000) * η * Real.log (N : ℝ) ^ 3 * ((N : ℝ) * Real.log (N : ℝ) ^ 3)
  have hpt : ∀ c ∈ Set.Icc (0 : ℝ) 1,
      ‖((D (V 1 0 c) (V 1 0 c) + ∑ i ∈ range W, D (P 1 1 i c) (P 1 1 i c)) -
        (D (V 0 0 c) (V 0 0 c) + ∑ i ∈ range W, D (P 0 1 i c) (P 0 1 i c))) * e (-4 * Real.pi * c)‖ ≤ B_tot := by
    intro c _
    have he1 : ‖e (-4 * Real.pi * c)‖ = 1 := by simp [e, Complex.norm_exp]
    rw [norm_mul, he1, mul_one]
    exact sn11PointwiseBound Conjectures.Goldbach.ZetaZeroCountExplicit rh hC7 hSN7
      (show (N : ℝ) = 2 * X by dsimp [X]; ring) hN10 hx rfl hL4 hlN ha hla hc he0 he' hηX
      W t Γ ht0 hstep hg hm J (fun i => rfl) I rfl c
  have hvol : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by
    simp [Measure.real, Real.volume_Icc]
  have hnorm := norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hpt
  rw [hvol, mul_one] at hnorm
  refine hnorm.trans ?_
  dsimp [B_tot]
  have hmul : (4000 * C7 + 65000000) * η * Real.log (N : ℝ) ^ 3 * ((N : ℝ) * Real.log (N : ℝ) ^ 3) ≤
      ε * ((N : ℝ) * Real.log (N : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_right hε' (by positivity)
  linarith
