import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.TriangleLogSaving.SN9
import Conjectures.TriangleLogSaving.SN10
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
open Filter MeasureTheory

/-! ### Part 1: Exponential sums, general Abel summation, and non-stationary phase bounds -/

def sn13E (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))
def sn13P (t x : ℝ) : ℂ := Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ))
def sn13A (t : ℝ) (n : ℕ) : ℂ := (n : ℂ) ^ (1 + (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I)

lemma sn13Pn (t x : ℝ) : ‖sn13P t x‖ = 1 := by simp [sn13P, Complex.norm_exp]
lemma sn13En (x : ℝ) : ‖sn13E x‖ = 1 := by simp [sn13E, Complex.norm_exp]

lemma sn13Pow (t : ℝ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ ((t : ℂ) * Complex.I) = sn13P t x := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le, sn13P]
  push_cast
  congr 1
  ring

lemma sn13Dist (t : ℝ) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (hd : y ≤ x + 1) :
    ‖sn13P t y - sn13P t x‖ ≤ |t| / x := by
  have hp : 0 < y := by linarith
  have he : sn13P t y - sn13P t x =
      (Complex.exp (Complex.I * ((t * (Real.log y - Real.log x) : ℝ) : ℂ)) - 1) * sn13P t x := by
    unfold sn13P
    rw [sub_mul, one_mul, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [he, norm_mul, sn13Pn, mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx hy)), div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Real.log_div hp.ne' hx.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hp hx)).trans ?_
  field_simp
  linarith

lemma sn13Step {X : ℝ} (hx : 4 ≤ X) (t : ℝ) (n : ℕ) (hn : X / 2 ≤ (n : ℝ)) :
    ‖sn13P t n - (sn13A t n - sn13A t (n - 1))‖ ≤ 4 * |t| / X := by
  have hX : 0 < X := by linarith
  have h1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hr : -1 < ((t : ℂ) * Complex.I).re := by simp
  have he : sn13A t n - sn13A t (n - 1) =
      ∫ x : ℝ in (n : ℝ) - 1..(n : ℝ), (x : ℂ) ^ ((t : ℂ) * Complex.I) := by
    rw [integral_cpow (Or.inl hr), add_comm _ (1 : ℂ), sub_div]
    simp only [sn13A, Nat.cast_sub h1, Nat.cast_one, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_one]
  have hc : (∫ _x : ℝ in (n : ℝ) - 1..(n : ℝ), sn13P t n) = sn13P t n := by
    rw [intervalIntegral.integral_const, sub_sub_cancel, one_smul]
  rw [he, ← hc, ← intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_cpow' hr)]
  have hl : (n : ℝ) - 1 ≤ n := by linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * |t| / X) ?_).trans_eq
    (by rw [sub_sub_cancel, abs_one, mul_one])
  intro x hx'
  rw [Set.uIoc_of_le hl] at hx'
  obtain ⟨_, hb⟩ := hx'
  have hxp : 0 < x := by linarith
  rw [sn13Pow _ hxp]
  refine (sn13Dist t hxp hb (by linarith)).trans ?_
  rw [div_le_div_iff₀ hxp hX]
  nlinarith [mul_le_mul_of_nonneg_left (show X ≤ 4 * x by linarith) (abs_nonneg t)]

lemma sn13Plain {X t : ℝ} (hx : 4 ≤ X) (ht : |t| ≤ 3 * Real.sqrt X)
    {a b : ℕ} (ha : X / 2 ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ 2 * X) :
    ‖(∑ n ∈ Icc a b, sn13P t n) - (sn13A t b - sn13A t (a - 1))‖ ≤ 24 * Real.sqrt X := by
  have hp : 0 < X := by linarith
  have ha' : 1 ≤ a := by exact_mod_cast (show (1 : ℝ) ≤ a by linarith)
  have he : (∑ n ∈ Icc a b, (sn13A t n - sn13A t (n - 1))) = sn13A t b - sn13A t (a - 1) := by
    rw [show Icc a b = Ico a (b + 1) by ext n; simp only [mem_Icc, mem_Ico]; omega]
    simpa only [Nat.add_sub_cancel] using sum_Ico_sub (fun j => sn13A t (j - 1)) (show a ≤ b + 1 by omega)
  rw [← he, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 4 * |t| / X) ?_).trans ?_)
  · intro n hn
    exact sn13Step hx t n (ha.trans (Nat.cast_le.mpr (mem_Icc.mp hn).1))
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hc : ((b + 1 - a : ℕ) : ℝ) ≤ 2 * X := (Nat.cast_le.mpr (show b + 1 - a ≤ b by omega)).trans hb
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4 * |t| / X)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left ht hp.le]

lemma sn13Abnd {X t : ℝ} (ht : 0 < t) (n : ℕ) (hn : 0 < n) (hx : (n : ℝ) ≤ 2 * X) :
    ‖sn13A t n‖ ≤ 2 * X / t := by
  have h1 : 0 < (n : ℝ) := by positivity
  have he : (n : ℂ) ^ ((t : ℂ) * Complex.I) = sn13P t n := by simpa using sn13Pow t h1
  rw [sn13A, Complex.cpow_add _ _ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0), Complex.cpow_one,
    he, norm_div, norm_mul, sn13Pn, mul_one, Complex.norm_natCast]
  have ht' := Complex.abs_im_le_norm (1 + (t : ℂ) * Complex.I)
  simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, abs_of_pos ht] at ht'
  exact div_le_div₀ (h1.le.trans hx) hx ht ht'

lemma sn13WaveSumPos {X t : ℝ} (hx : 4 ≤ X) (ht0 : 0 < t) (ht : t ≤ 3 * Real.sqrt X)
    {a b : ℕ} (ha : X / 2 ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ 2 * X) :
    ‖∑ n ∈ Icc a b, sn13P t ((n : ℝ) / X)‖ ≤ 76 * X / t := by
  have ha' : 2 ≤ a := by exact_mod_cast (show (2 : ℝ) ≤ a by linarith)
  have hp : 0 < X := by linarith
  have he (n : ℕ) (hn : n ∈ Icc a b) : sn13P t ((n : ℝ) / X) = sn13P t n * sn13P (-t) X := by
    have hn' : 0 < n := by have := mem_Icc.mp hn; omega
    rw [sn13P, sn13P, sn13P, ← Complex.exp_add, Real.log_div (by positivity) hp.ne']
    congr 1
    push_cast
    ring
  rw [sum_congr rfl he, ← sum_mul, norm_mul, sn13Pn, mul_one]
  have h1 := sn13Plain hx (show |t| ≤ 3 * Real.sqrt X by rwa [abs_of_pos ht0]) ha hab hb
  have h2 := sn13Abnd ht0 b (by omega) hb
  have h3 := sn13Abnd ht0 (a - 1) (by omega) ((Nat.cast_le.mpr (show a - 1 ≤ b by omega)).trans hb)
  refine (norm_le_norm_sub_add _ (sn13A t b - sn13A t (a - 1))).trans
    ((add_le_add h1 ((norm_sub_le _ _).trans (add_le_add h2 h3))).trans ?_)
  have hu : 24 * Real.sqrt X ≤ 72 * X / t := by
    rw [le_div_iff₀ ht0]
    nlinarith [mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg X), Real.sq_sqrt hp.le]
  exact (add_le_add hu le_rfl).trans_eq (by ring)

lemma sn13WaveSum {X t : ℝ} (hx : 4 ≤ X) (ht0 : t ≠ 0) (ht : |t| ≤ 3 * Real.sqrt X)
    {a b : ℕ} (ha : X / 2 ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ 2 * X) :
    ‖∑ n ∈ Icc a b, sn13P t ((n : ℝ) / X)‖ ≤ 76 * X / |t| := by
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have habs : |t| = -t := abs_of_neg hneg
    have hconj : (∑ n ∈ Icc a b, sn13P t ((n : ℝ) / X)) =
        star (∑ n ∈ Icc a b, sn13P (-t) ((n : ℝ) / X)) := by
      rw [star_sum]
      refine sum_congr rfl fun n _ => ?_
      unfold sn13P
      rw [show ∀ z : ℂ, star z = starRingEnd ℂ z from fun _ => rfl, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    rw [hconj, norm_star, habs]
    exact sn13WaveSumPos hx (neg_pos.mpr hneg) (habs ▸ ht) ha hab hb
  · rw [abs_of_pos hpos]
    exact sn13WaveSumPos hx hpos (abs_of_pos hpos ▸ ht) ha hab hb

lemma sn13AbelVar {a b : ℕ} (hab : a ≤ b) (α : ℕ → ℝ) (f : ℕ → ℂ)
    {C : ℝ} (_hC : 0 ≤ C) (h : ∀ j, a ≤ j → j ≤ b → ‖∑ n ∈ Icc a j, f n‖ ≤ C) :
    ‖∑ n ∈ Icc a b, (α n : ℂ) * f n‖ ≤
      (|α b| + ∑ j ∈ Ico a b, |α j - α (j + 1)|) * C := by
  let S (j : ℕ) := ∑ n ∈ Icc a j, f n
  let T (j : ℕ) := ∑ n ∈ Icc a j, (α n : ℂ) * f n
  have hr (j : ℕ) (ha : a ≤ j) (hj : j ≤ b) :
      ‖T j - (α j : ℂ) * S j‖ ≤ (∑ i ∈ Ico a j, |α i - α (i + 1)|) * C := by
    induction j, ha using Nat.le_induction with
    | base => simp [T, S]
    | succ j h1 ih =>
      have he : Icc a (j + 1) = insert (j + 1) (Icc a j) := by
        ext; simp only [mem_insert, mem_Icc]; omega
      have hico : Ico a (j + 1) = insert j (Ico a j) := by
        ext; simp only [mem_insert, mem_Ico]; omega
      have hh : T (j + 1) - (α (j + 1) : ℂ) * S (j + 1) =
          (T j - (α j : ℂ) * S j) + ((α j - α (j + 1) : ℝ) : ℂ) * S j := by
        unfold T S
        rw [he, sum_insert (by simp), sum_insert (by simp), Complex.ofReal_sub]
        ring
      rw [hh, hico, sum_insert (by simp)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        ‖T j - (α j : ℂ) * S j‖ + |α j - α (j + 1)| * ‖S j‖
            ≤ (∑ i ∈ Ico a j, |α i - α (i + 1)|) * C + |α j - α (j + 1)| * C := by
              exact add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left (h j h1 (by omega)) (abs_nonneg _))
        _ = (|α j - α (j + 1)| + ∑ i ∈ Ico a j, |α i - α (i + 1)|) * C := by ring
  refine (norm_le_norm_sub_add (T b) ((α b : ℂ) * S b)).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    ‖T b - (α b : ℂ) * S b‖ + |α b| * ‖S b‖
        ≤ (∑ i ∈ Ico a b, |α i - α (i + 1)|) * C + |α b| * C := by
          exact add_le_add (hr b hab le_rfl) (mul_le_mul_of_nonneg_left (h b hab le_rfl) (abs_nonneg _))
    _ = (|α b| + ∑ j ∈ Ico a b, |α j - α (j + 1)|) * C := by ring

lemma sn13PointLeVar {a b : ℕ} (α : ℕ → ℝ) {k : ℕ} (hk : k ∈ Icc a b) :
    |α k| ≤ |α b| + ∑ j ∈ Ico a b, |α j - α (j + 1)| := by
  have hk' := mem_Icc.mp hk
  have h1 : α k = α b + ∑ j ∈ Ico k b, (α j - α (j + 1)) := by
    have hs := sum_Ico_sub (fun j => α j) hk'.2
    have hneg : ∑ j ∈ Ico k b, (α j - α (j + 1)) = -(∑ j ∈ Ico k b, (α (j + 1) - α j)) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
    linarith
  calc
    |α k| = |α b + ∑ j ∈ Ico k b, (α j - α (j + 1))| := by rw [h1]
    _ ≤ |α b| + |∑ j ∈ Ico k b, (α j - α (j + 1))| := abs_add_le _ _
    _ ≤ |α b| + ∑ j ∈ Ico k b, |α j - α (j + 1)| := by
        exact add_le_add le_rfl (abs_sum_le_sum_abs _ _)
    _ ≤ |α b| + ∑ j ∈ Ico a b, |α j - α (j + 1)| := by
        refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _))
        intro j hj
        rw [mem_Ico] at hj ⊢
        omega

lemma sn13Root {X : ℝ} (hx : 4 ≤ X) {n : ℕ} (hn : X / 2 ≤ (n : ℝ)) :
    (Real.sqrt n)⁻¹ ≤ 2 / Real.sqrt X := by
  have hp : 0 < X := by linarith
  have hn' : 0 < (n : ℝ) := by linarith
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, Real.sqrt_le_iff]
  rw [mul_pow, Real.sq_sqrt hn'.le]
  exact ⟨by positivity, by linarith⟩

lemma sn13VarDivSqrt {X : ℝ} (hx : 4 ≤ X) {a b : ℕ} (ha : X / 2 ≤ (a : ℝ)) (hab : a ≤ b)
    (α : ℕ → ℝ) {M : ℝ} (hM : |α b| + ∑ j ∈ Ico a b, |α j - α (j + 1)| ≤ M) :
    |α b / Real.sqrt b| + ∑ j ∈ Ico a b, |α j / Real.sqrt j - α (j + 1) / Real.sqrt (j + 1)| ≤
      (4 / Real.sqrt X) * M := by
  have hX : 0 < X := by linarith
  have hM0 : 0 ≤ M := by
    refine le_trans ?_ hM
    exact add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have hb_sqrt : (Real.sqrt b)⁻¹ ≤ 2 / Real.sqrt X :=
    sn13Root hx (ha.trans (Nat.cast_le.mpr hab))
  have ha_sqrt : (Real.sqrt a)⁻¹ ≤ 2 / Real.sqrt X := sn13Root hx ha
  have hterm1 : |α b / Real.sqrt b| ≤ |α b| * (2 / Real.sqrt X) := by
    rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left hb_sqrt (abs_nonneg _)
  have hterm2 : ∑ j ∈ Ico a b, |α j / Real.sqrt j - α (j + 1) / Real.sqrt (j + 1)| ≤
      (2 / Real.sqrt X) * (∑ j ∈ Ico a b, |α j - α (j + 1)|) +
      M * (∑ j ∈ Ico a b, ((Real.sqrt j)⁻¹ - (Real.sqrt (j + 1 : ℕ))⁻¹)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_Ico.mp hj
    have hj_pos : (0 : ℝ) < j := by
      have : X / 2 ≤ (j : ℝ) := ha.trans (Nat.cast_le.mpr hj'.1)
      linarith
    have hj1_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hsj : (Real.sqrt j)⁻¹ ≤ 2 / Real.sqrt X := sn13Root hx (ha.trans (Nat.cast_le.mpr hj'.1))
    have hdiff_nn : 0 ≤ (Real.sqrt j)⁻¹ - (Real.sqrt (j + 1 : ℕ))⁻¹ := by
      rw [sub_nonneg]
      exact inv_anti₀ (Real.sqrt_pos.mpr hj_pos) (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j))
    have hαj1 : |α (j + 1)| ≤ M :=
      (sn13PointLeVar α (mem_Icc.mpr ⟨by omega, hj'.2⟩)).trans hM
    have heq : α j / Real.sqrt j - α (j + 1) / Real.sqrt (j + 1) =
        (α j - α (j + 1)) * (Real.sqrt j)⁻¹ +
        α (j + 1) * ((Real.sqrt j)⁻¹ - (Real.sqrt (j + 1 : ℕ))⁻¹) := by
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_nonneg hdiff_nn]
    exact add_le_add (by rw [mul_comm (2 / Real.sqrt X)]; exact mul_le_mul_of_nonneg_left hsj (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hαj1 hdiff_nn)
  have htel : ∑ j ∈ Ico a b, ((Real.sqrt j)⁻¹ - (Real.sqrt (j + 1 : ℕ))⁻¹) ≤ 2 / Real.sqrt X := by
    have hs := sum_Ico_sub (fun j => (Real.sqrt j)⁻¹) hab
    have hbd : (Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹ ≤ (Real.sqrt a)⁻¹ := sub_le_self _ (by positivity)
    calc
      ∑ j ∈ Ico a b, ((Real.sqrt j)⁻¹ - (Real.sqrt (j + 1 : ℕ))⁻¹)
          = (Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹ := by
            have hneg : ∑ j ∈ Ico a b, ((Real.sqrt j)⁻¹ - (Real.sqrt (j + 1 : ℕ))⁻¹) =
                -(∑ j ∈ Ico a b, ((Real.sqrt (j + 1 : ℕ))⁻¹ - (Real.sqrt j)⁻¹)) := by
              rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
            linarith
      _ ≤ (Real.sqrt a)⁻¹ := hbd
      _ ≤ 2 / Real.sqrt X := ha_sqrt
  calc
    |α b / Real.sqrt b| + ∑ j ∈ Ico a b, |α j / Real.sqrt j - α (j + 1) / Real.sqrt (j + 1)|
        ≤ |α b| * (2 / Real.sqrt X) +
          ((2 / Real.sqrt X) * (∑ j ∈ Ico a b, |α j - α (j + 1)|) + M * (2 / Real.sqrt X)) := by
            exact add_le_add hterm1 (hterm2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left htel hM0)))
    _ = (2 / Real.sqrt X) * (|α b| + ∑ j ∈ Ico a b, |α j - α (j + 1)|) + M * (2 / Real.sqrt X) := by ring
    _ ≤ (2 / Real.sqrt X) * M + M * (2 / Real.sqrt X) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hM (by positivity)) le_rfl
    _ = (4 / Real.sqrt X) * M := by ring

lemma sn13VarSq {a b : ℕ} (α : ℕ → ℝ) {M : ℝ}
    (hM : |α b| + ∑ j ∈ Ico a b, |α j - α (j + 1)| ≤ M) :
    |(α b) ^ 2| + ∑ j ∈ Ico a b, |(α j) ^ 2 - (α (j + 1)) ^ 2| ≤ 3 * M ^ 2 := by
  have hM0 : 0 ≤ M := by
    refine le_trans ?_ hM
    exact add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have h1 : |(α b) ^ 2| ≤ M ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)).trans hM) 2
  have h2 : ∑ j ∈ Ico a b, |(α j) ^ 2 - (α (j + 1)) ^ 2| ≤ 2 * M ^ 2 := by
    by_cases hab : a ≤ b
    · have hsum : ∑ j ∈ Ico a b, |(α j) ^ 2 - (α (j + 1)) ^ 2| ≤
          ∑ j ∈ Ico a b, (2 * M) * |α j - α (j + 1)| := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_Ico.mp hj
        have haj : |α j| ≤ M := (sn13PointLeVar α (mem_Icc.mpr ⟨hj'.1, hj'.2.le⟩)).trans hM
        have haj1 : |α (j + 1)| ≤ M := (sn13PointLeVar α (mem_Icc.mpr ⟨by omega, hj'.2⟩)).trans hM
        have heq : (α j) ^ 2 - (α (j + 1)) ^ 2 = (α j + α (j + 1)) * (α j - α (j + 1)) := by ring
        rw [heq, abs_mul]
        exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
      rw [← mul_sum] at hsum
      have hvar : ∑ j ∈ Ico a b, |α j - α (j + 1)| ≤ M :=
        (le_add_of_nonneg_left (abs_nonneg (α b))).trans hM
      refine hsum.trans ?_
      calc
        2 * M * ∑ j ∈ Ico a b, |α j - α (j + 1)| ≤ 2 * M * M :=
          mul_le_mul_of_nonneg_left hvar (by positivity)
        _ = 2 * M ^ 2 := by ring
    · have hico : Ico a b = ∅ := Ico_eq_empty_of_le (by omega)
      simp [hico]
      positivity
  linarith

lemma sn13NonStatSum {X Y y σ r : ℝ} (hX : 100 ≤ X)
    (hY0 : 0 < Y) (hYy1 : Y < y) (hYy2 : y ≤ 2 * Y) (hyX : y ≤ Real.sqrt (2 * X))
    (hσ : σ = 1 ∨ σ = -1) (hr : |r| ≤ 1 / 2)
    (hns : |r| < Y / (16 * Real.pi * X) ∨ 16 * Y / (Real.pi * X) < |r|)
    {a b : ℕ} (ha : X / 2 ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ 2 * X) :
    ‖∑ n ∈ Icc a b, sn13E (σ * y * Real.log ((n : ℝ) / X) + 2 * Real.pi * (n : ℝ) * r)‖ ≤
      420 * X / Y := by
  have hXp : 0 < X := by linarith
  have hy0 : 0 < y := hY0.trans hYy1
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let φ (n : ℕ) : ℝ := σ * y * Real.log ((n : ℝ) / X) + 2 * Real.pi * (n : ℝ) * r
  let Δ (n : ℕ) : ℝ := φ (n + 1) - φ n
  have hlog_bds (n : ℕ) (hn : n ∈ Icc a b) :
      1 / (3 * X) ≤ Real.log (1 + 1 / (n : ℝ)) ∧ Real.log (1 + 1 / (n : ℝ)) ≤ 2 / X := by
    have hn' := mem_Icc.mp hn
    have hna : X / 2 ≤ (n : ℝ) := ha.trans (Nat.cast_le.mpr hn'.1)
    have hnb : (n : ℝ) ≤ 2 * X := (Nat.cast_le.mpr hn'.2).trans hb
    have hnpos : (0 : ℝ) < n := by linarith
    have h1p : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
    constructor
    · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1p)
      have h3 : (n : ℝ) + 1 ≤ 3 * X := by linarith
      have hdiv : 1 - (1 + 1 / (n : ℝ))⁻¹ = 1 / ((n : ℝ) + 1) := by field_simp; ring
      rw [hdiv]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h3
    · refine (Real.log_le_sub_one_of_pos h1p).trans ?_
      rw [add_sub_cancel_left]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hna).trans_eq (by ring)
  have hΔ_eq (n : ℕ) (hn : n ∈ Icc a b) :
      Δ n = σ * y * Real.log (1 + 1 / (n : ℝ)) + 2 * Real.pi * r := by
    have hn' := mem_Icc.mp hn
    have hna : X / 2 ≤ (n : ℝ) := ha.trans (Nat.cast_le.mpr hn'.1)
    have hnpos : (0 : ℝ) < n := by linarith
    have hlog : Real.log (((n + 1 : ℕ) : ℝ) / X) - Real.log ((n : ℝ) / X) = Real.log (1 + 1 / (n : ℝ)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp [hnpos.ne', hXp.ne']
    unfold Δ φ
    push_cast
    have hlin : σ * y * Real.log (((n : ℝ) + 1) / X) + 2 * Real.pi * ((n : ℝ) + 1) * r -
        (σ * y * Real.log ((n : ℝ) / X) + 2 * Real.pi * (n : ℝ) * r) =
        σ * y * (Real.log (((n + 1 : ℕ) : ℝ) / X) - Real.log ((n : ℝ) / X)) + 2 * Real.pi * r := by
      push_cast
      ring
    rw [hlin, hlog]
  have hy_sqrt_bnd : y / X ≤ 0.15 := by
    have h1 : (y / X) ^ 2 ≤ 2 / X := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have hsq : y ^ 2 ≤ 2 * X := by
        calc
          y ^ 2 ≤ Real.sqrt (2 * X) ^ 2 := pow_le_pow_left₀ hy0.le hyX 2
          _ = 2 * X := Real.sq_sqrt (by positivity)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [hsq, hXp]
    have h2 : (y / X) ^ 2 ≤ 0.15 ^ 2 := h1.trans (by rw [div_le_iff₀ hXp]; linarith)
    nlinarith [sq_nonneg (y / X + 0.15)]
  have hstep_bds (n : ℕ) (hn : n ∈ Icc a b) :
      Y / (10 * X) ≤ ‖sn13E (Δ n) - 1‖ := by
    have hlb := (hlog_bds n hn).1
    have hub := (hlog_bds n hn).2
    have hΔn := hΔ_eq n hn
    have hsy_lo : Y / (3 * X) ≤ |σ * y * Real.log (1 + 1 / (n : ℝ))| := by
      rw [abs_mul, abs_mul, hσabs, one_mul, abs_of_pos hy0,
        abs_of_pos ((by positivity : 0 < 1 / (3 * X)).trans_le hlb)]
      calc
        Y / (3 * X) = Y * (1 / (3 * X)) := by ring
        _ ≤ y * Real.log (1 + 1 / (n : ℝ)) := mul_le_mul hYy1.le hlb (by positivity) hy0.le
    have hsy_hi : |σ * y * Real.log (1 + 1 / (n : ℝ))| ≤ 4 * Y / X := by
      rw [abs_mul, abs_mul, hσabs, one_mul, abs_of_pos hy0,
        abs_of_pos ((by positivity : 0 < 1 / (3 * X)).trans_le hlb)]
      calc
        y * Real.log (1 + 1 / (n : ℝ)) ≤ (2 * Y) * (2 / X) :=
          mul_le_mul hYy2 hub (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity])) (by positivity)
        _ = 4 * Y / X := by ring
    have hsin_eq : ‖sn13E (Δ n) - 1‖ = 2 * |Real.sin (Δ n / 2)| := by
      unfold sn13E
      rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hsin_eq]
    rcases hns with hr_lt | hr_gt
    · have h2pi : |2 * Real.pi * r| ≤ Y / (8 * X) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have hlt : |r| ≤ Y / (16 * Real.pi * X) := hr_lt.le
        calc
          2 * Real.pi * |r| ≤ 2 * Real.pi * (Y / (16 * Real.pi * X)) :=
            mul_le_mul_of_nonneg_left hlt (by positivity)
          _ = Y / (8 * X) := by field_simp [Real.pi_ne_zero]; norm_num
      have hΔlo : 5 * Y / (24 * X) ≤ |Δ n| := by
        have htri : |σ * y * Real.log (1 + 1 / (n : ℝ))| - |2 * Real.pi * r| ≤ |Δ n| := by
          rw [hΔn]; exact abs_sub_abs_le_abs_add _ _
        have : Y / (3 * X) - Y / (8 * X) = 5 * Y / (24 * X) := by ring
        linarith
      have hΔhi : |Δ n| ≤ 5 * Y / X := by
        have htri : |Δ n| ≤ |σ * y * Real.log (1 + 1 / (n : ℝ))| + |2 * Real.pi * r| := by
          rw [hΔn]; exact abs_add_le _ _
        have h8 : Y / (8 * X) ≤ Y / X := div_le_div_of_nonneg_left hY0.le (by positivity) (by linarith)
        have : 4 * Y / X + Y / X = 5 * Y / X := by ring
        linarith
      have hhalf : |Δ n / 2| ≤ Real.pi / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hYx : Y / X ≤ 0.15 := le_trans (div_le_div_of_nonneg_right hYy1.le hXp.le) hy_sqrt_bnd
        have hy_small : 5 * Y / X ≤ Real.pi := by
          rw [show 5 * Y / X = 5 * (Y / X) by ring]
          linarith [Real.pi_gt_three]
        linarith
      have hsin := Real.mul_abs_le_abs_sin hhalf
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
      have hbd : Y / (10 * X) ≤ 2 * |Δ n| / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]
        calc
          Y / (10 * X) * Real.pi ≤ Y / (10 * X) * 4 :=
            mul_le_mul_of_nonneg_left Real.pi_le_four (by positivity)
          _ = (4 * Y) / (10 * X) := by ring
          _ ≤ (10 * Y) / (24 * X) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [hY0, hXp]
          _ = 2 * (5 * Y / (24 * X)) := by ring
          _ ≤ 2 * |Δ n| := mul_le_mul_of_nonneg_left hΔlo (by norm_num)
      have hmul : 2 * |Δ n| / Real.pi = 2 * (2 / Real.pi * (|Δ n| / 2)) := by ring
      linarith
    · have h2pi_lo : 32 * Y / X ≤ |2 * Real.pi * r| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        calc
          32 * Y / X = 2 * Real.pi * (16 * Y / (Real.pi * X)) := by field_simp [Real.pi_ne_zero]; ring
          _ ≤ 2 * Real.pi * |r| := mul_le_mul_of_nonneg_left hr_gt.le (by positivity)
      have h2pi_hi : |2 * Real.pi * r| ≤ Real.pi := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        nlinarith [Real.pi_pos]
      have hΔlo : 28 * Y / X ≤ |Δ n| := by
        have htri : |2 * Real.pi * r| - |σ * y * Real.log (1 + 1 / (n : ℝ))| ≤ |Δ n| := by
          rw [hΔn, add_comm (σ * y * Real.log (1 + 1 / (n : ℝ)))]; exact abs_sub_abs_le_abs_add _ _
        have : 32 * Y / X - 4 * Y / X = 28 * Y / X := by ring
        linarith
      have hΔhi : |Δ n / 2| ≤ Real.pi / 2 + 0.3 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hsum : |Δ n| ≤ |σ * y * Real.log (1 + 1 / (n : ℝ))| + |2 * Real.pi * r| := by
          rw [hΔn]; exact abs_add_le _ _
        have hYx : Y / X ≤ 0.15 := le_trans (div_le_div_of_nonneg_right hYy1.le hXp.le) hy_sqrt_bnd
        have hY1 : 4 * Y / X ≤ 0.6 := by rw [show 4 * Y / X = 4 * (Y / X) by ring]; linarith
        linarith
      by_cases hhalf : |Δ n / 2| ≤ Real.pi / 2
      · have hsin := Real.mul_abs_le_abs_sin hhalf
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
        have hbd : Y / (10 * X) ≤ 2 * |Δ n| / Real.pi := by
          rw [le_div_iff₀ Real.pi_pos]
          calc
            Y / (10 * X) * Real.pi ≤ Y / (10 * X) * 4 :=
              mul_le_mul_of_nonneg_left Real.pi_le_four (by positivity)
            _ = (4 * Y) / (10 * X) := by ring
            _ ≤ (56 * Y) / X := by
                rw [div_le_div_iff₀ (by positivity) hXp]
                nlinarith [hY0, hXp]
            _ = 2 * (28 * Y / X) := by ring
            _ ≤ 2 * |Δ n| := mul_le_mul_of_nonneg_left hΔlo (by norm_num)
        have hmul : 2 * |Δ n| / Real.pi = 2 * (2 / Real.pi * (|Δ n| / 2)) := by ring
        linarith
      · have hlt : Real.pi / 2 < |Δ n / 2| := lt_of_not_ge hhalf
        have hpi_sub : 0 ≤ Real.pi - |Δ n / 2| ∧ Real.pi - |Δ n / 2| ≤ Real.pi / 2 := by
          constructor <;> linarith [Real.pi_gt_three]
        have hsin_eq' : |Real.sin (Δ n / 2)| = |Real.sin (Real.pi - |Δ n / 2|)| := by
          rw [Real.sin_pi_sub]
          rcases le_total 0 (Δ n / 2) with hp | hn'
          · rw [abs_of_nonneg hp]
          · rw [abs_of_nonpos hn', Real.sin_neg, abs_neg]
        have hsin := Real.mul_abs_le_abs_sin (by rw [abs_of_nonneg hpi_sub.1]; exact hpi_sub.2)
        rw [abs_of_nonneg hpi_sub.1] at hsin
        have hlow : 1.2 ≤ Real.pi - |Δ n / 2| := by linarith [Real.pi_gt_three]
        have h2sin : 1.2 ≤ 2 * |Real.sin (Δ n / 2)| := by
          rw [hsin_eq']
          have h1 : (2 / Real.pi) * (Real.pi - |Δ n / 2|) ≤ |Real.sin (Real.pi - |Δ n / 2|)| := hsin
          have h2 : 2 * ((2 / Real.pi) * 1.2) ≤ 2 * |Real.sin (Real.pi - |Δ n / 2|)| :=
            mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hlow (by positivity)) h1) (by norm_num)
          have h3 : 1.2 ≤ 2 * ((2 / Real.pi) * 1.2) := by
            have : 2 * ((2 / Real.pi) * 1.2) = 4.8 / Real.pi := by ring
            rw [this, le_div_iff₀ Real.pi_pos]
            linarith [Real.pi_le_four]
          linarith
        have hYx : Y / (10 * X) ≤ 0.15 := by
          have := le_trans (div_le_div_of_nonneg_right hYy1.le hXp.le) hy_sqrt_bnd
          rw [show Y / (10 * X) = (Y / X) / 10 by ring]
          linarith
        linarith
  let z (n : ℕ) : ℂ := sn13E (φ n)
  let w (n : ℕ) : ℂ := (sn13E (Δ n) - 1)⁻¹
  have hw_bnd (n : ℕ) (hn : n ∈ Icc a b) : ‖w n‖ ≤ 10 * X / Y := by
    have hs := hstep_bds n hn
    have hpos : 0 < ‖sn13E (Δ n) - 1‖ := lt_of_lt_of_le (by positivity) hs
    unfold w
    rw [norm_inv, ← one_div, div_le_iff₀ hpos, mul_comm]
    rw [div_le_iff₀ (by positivity : 0 < 10 * X)] at hs
    calc
      (1 : ℝ) ≤ (10 * X / Y) * ‖sn13E (Δ n) - 1‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hY0]; linarith
      _ = ‖sn13E (Δ n) - 1‖ * (10 * X / Y) := by ring
  have hzne (n : ℕ) (hn : n ∈ Icc a b) : sn13E (Δ n) - 1 ≠ 0 := by
    have h := hstep_bds n hn
    intro hz
    rw [hz, norm_zero] at h
    linarith [show 0 < Y / (10 * X) by positivity]
  have hz_step (n : ℕ) (hn : n ∈ Icc a b) : z n = w n * (z (n + 1) - z n) := by
    have he : z (n + 1) = sn13E (Δ n) * z n := by
      unfold z sn13E Δ
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have he2 : z (n + 1) - z n = (sn13E (Δ n) - 1) * z n := by rw [he]; ring
    rw [he2, ← mul_assoc, inv_mul_cancel₀ (hzne n hn), one_mul]
  have hsum_tel : (∑ n ∈ Icc a b, z n) =
      w b * z (b + 1) - w a * z a + ∑ n ∈ Ico a b, (w n - w (n + 1)) * z (n + 1) := by
    rw [sum_congr rfl hz_step]
    have hs1 : (∑ n ∈ Icc a b, w n * (z (n + 1) - z n)) =
        (∑ n ∈ Icc a b, w n * z (n + 1)) - ∑ n ∈ Icc a b, w n * z n := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun n _ => mul_sub _ _ _
    have hsp1 : (∑ n ∈ Icc a b, w n * z (n + 1)) =
        w b * z (b + 1) + ∑ n ∈ Ico a b, w n * z (n + 1) := by
      have he : Icc a b = insert b (Ico a b) := by
        ext n; simp only [mem_insert, mem_Icc, mem_Ico]; omega
      rw [he, sum_insert (by simp)]
    have hsp2 : (∑ n ∈ Icc a b, w n * z n) =
        w a * z a + ∑ n ∈ Ico a b, w (n + 1) * z (n + 1) := by
      have he : Icc a b = insert a (Icc (a + 1) b) := by
        ext n; simp only [mem_insert, mem_Icc]; omega
      rw [he, sum_insert (by simp), add_right_inj]
      refine sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [mem_Icc] at hn; simp only [mem_Ico]; omega
      · intro n₁ hn₁ n₂ hn₂ heq; simp only [mem_Icc] at hn₁ hn₂; omega
      · intro m hm; simp only [mem_Ico] at hm; exact ⟨m + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn; simp only [mem_Icc] at hn; congr 2 <;> omega
    rw [hs1, hsp1, hsp2,
      show w b * z (b + 1) + ∑ n ∈ Ico a b, w n * z (n + 1) - (w a * z a + ∑ n ∈ Ico a b, w (n + 1) * z (n + 1)) =
        (w b * z (b + 1) - w a * z a) + (∑ n ∈ Ico a b, w n * z (n + 1) - ∑ n ∈ Ico a b, w (n + 1) * z (n + 1)) by ring,
      ← sum_sub_distrib]
    have hsub : (∑ n ∈ Ico a b, (w n * z (n + 1) - w (n + 1) * z (n + 1))) =
        ∑ n ∈ Ico a b, (w n - w (n + 1)) * z (n + 1) :=
      sum_congr rfl fun n _ => by ring
    rw [hsub]
  have hw_diff : ∑ n ∈ Ico a b, ‖(w n - w (n + 1)) * z (n + 1)‖ ≤ 400 * X / Y := by
    have htel_Δ : ∑ n ∈ Ico a b, (Real.log (1 + 1 / (n : ℝ)) - Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ))) ≤ 2 / X := by
      rw [show (∑ n ∈ Ico a b, (Real.log (1 + 1 / (n : ℝ)) - Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ)))) =
          Real.log (1 + 1 / (a : ℝ)) - Real.log (1 + 1 / (b : ℝ)) by
        have hs := sum_Ico_sub (fun n => Real.log (1 + 1 / (n : ℝ))) hab
        have hneg : ∑ n ∈ Ico a b, (Real.log (1 + 1 / (n : ℝ)) - Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ))) =
            -(∑ n ∈ Ico a b, (Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ)) - Real.log (1 + 1 / (n : ℝ)))) := by
          rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by push_cast; ring
        linarith]
      have ha_mem : a ∈ Icc a b := mem_Icc.mpr ⟨le_rfl, hab⟩
      have hb_pos : (0 : ℝ) ≤ Real.log (1 + 1 / (b : ℝ)) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (b : ℝ) by positivity])
      linarith [(hlog_bds a ha_mem).2]
    have hstep (n : ℕ) (hn : n ∈ Ico a b) :
        ‖(w n - w (n + 1)) * z (n + 1)‖ ≤
          (100 * X ^ 2 / Y ^ 2) * y * (Real.log (1 + 1 / (n : ℝ)) - Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ))) := by
      have hn' := mem_Ico.mp hn
      have hn0 : n ∈ Icc a b := mem_Icc.mpr ⟨hn'.1, hn'.2.le⟩
      have hn1 : n + 1 ∈ Icc a b := mem_Icc.mpr ⟨by omega, hn'.2⟩
      have heq : w n - w (n + 1) = w n * w (n + 1) * (sn13E (Δ (n + 1)) - sn13E (Δ n)) := by
        unfold w
        have h1 := hzne n hn0
        have h2 := hzne (n + 1) hn1
        field_simp [h1, h2]
        ring
      have hed : ‖sn13E (Δ (n + 1)) - sn13E (Δ n)‖ ≤ |Δ (n + 1) - Δ n| := by
        have hfact : sn13E (Δ (n + 1)) - sn13E (Δ n) =
            (Complex.exp (Complex.I * ((Δ (n + 1) - Δ n : ℝ) : ℂ)) - 1) * sn13E (Δ n) := by
          unfold sn13E
          rw [sub_mul, one_mul, ← Complex.exp_add]
          push_cast
          congr 2
          ring
        rw [hfact, norm_mul, sn13En, mul_one]
        exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rw [Real.norm_eq_abs])
      have hΔdiff : |Δ (n + 1) - Δ n| =
          y * (Real.log (1 + 1 / (n : ℝ)) - Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ))) := by
        rw [hΔ_eq (n + 1) hn1, hΔ_eq n hn0]
        have hsub : (σ * y * Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ)) + 2 * Real.pi * r) -
            (σ * y * Real.log (1 + 1 / (n : ℝ)) + 2 * Real.pi * r) =
            (-σ) * y * (Real.log (1 + 1 / (n : ℝ)) - Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ))) := by
          ring
        have hmono : Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ)) ≤ Real.log (1 + 1 / (n : ℝ)) := by
          have hnpos : (0 : ℝ) < n := by linarith [ha.trans (Nat.cast_le.mpr hn'.1)]
          refine Real.log_le_log (by positivity) ?_
          gcongr
          exact_mod_cast Nat.le_succ n
        rw [hsub, abs_mul, abs_mul, abs_neg, hσabs, one_mul, abs_of_pos hy0,
          abs_of_nonneg (sub_nonneg.mpr hmono)]
      rw [norm_mul, show ‖z (n + 1)‖ = 1 from sn13En _, mul_one, heq, norm_mul, norm_mul]
      calc
        ‖w n‖ * ‖w (n + 1)‖ * ‖sn13E (Δ (n + 1)) - sn13E (Δ n)‖
            ≤ (10 * X / Y) * (10 * X / Y) * |Δ (n + 1) - Δ n| := by
              exact mul_le_mul (mul_le_mul (hw_bnd n hn0) (hw_bnd (n + 1) hn1) (norm_nonneg _) (by positivity))
                hed (norm_nonneg _) (by positivity)
        _ = (100 * X ^ 2 / Y ^ 2) * y * (Real.log (1 + 1 / (n : ℝ)) - Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ))) := by
              rw [hΔdiff]; ring
    refine (sum_le_sum hstep).trans ?_
    rw [← mul_sum]
    calc
      100 * X ^ 2 / Y ^ 2 * y * ∑ n ∈ Ico a b, (Real.log (1 + 1 / (n : ℝ)) - Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ)))
          ≤ 100 * X ^ 2 / Y ^ 2 * (2 * Y) * (2 / X) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hYy2 (by positivity)) htel_Δ
              (sum_nonneg fun n hn => sub_nonneg.mpr (by
                have hn' := mem_Ico.mp hn
                have hnpos : (0 : ℝ) < n := by linarith [ha.trans (Nat.cast_le.mpr hn'.1)]
                exact Real.log_le_log (by positivity) (by gcongr; exact_mod_cast Nat.le_succ n)))
              (by positivity)
      _ = 400 * X / Y := by field_simp [hXp.ne', hY0.ne']; ring
  change ‖∑ n ∈ Icc a b, z n‖ ≤ 420 * X / Y
  rw [hsum_tel]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖w b * z (b + 1) - w a * z a‖ ≤ 20 * X / Y := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, show ‖z (b + 1)‖ = 1 from sn13En _, show ‖z a‖ = 1 from sn13En _, mul_one, mul_one]
    have : 10 * X / Y + 10 * X / Y = 20 * X / Y := by ring
    linarith [hw_bnd b (mem_Icc.mpr ⟨hab, le_rfl⟩), hw_bnd a (mem_Icc.mpr ⟨le_rfl, hab⟩)]
  have h2 : ‖∑ n ∈ Ico a b, (w n - w (n + 1)) * z (n + 1)‖ ≤ 400 * X / Y :=
    (norm_sum_le _ _).trans hw_diff
  have : 20 * X / Y + 400 * X / Y = 420 * X / Y := by ring
  linarith

lemma sn13NonStatWeighted {X Y y σ r : ℝ} (hX : 100 ≤ X)
    (hY0 : 0 < Y) (hYy1 : Y < y) (hYy2 : y ≤ 2 * Y) (hyX : y ≤ Real.sqrt (2 * X))
    (hσ : σ = 1 ∨ σ = -1) (hr : |r| ≤ 1 / 2)
    (hns : |r| < Y / (16 * Real.pi * X) ∨ 16 * Y / (Real.pi * X) < |r|)
    {a b : ℕ} (ha : X / 2 ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ 2 * X)
    (α : ℕ → ℝ) {M : ℝ} (hM : |α b| + ∑ j ∈ Ico a b, |α j - α (j + 1)| ≤ M) :
    ‖∑ n ∈ Icc a b, ((α n / Real.sqrt n : ℝ) : ℂ) *
        sn13E (σ * y * Real.log ((n : ℝ) / X) + 2 * Real.pi * (n : ℝ) * r)‖ ≤
      1680 * M * Real.sqrt X / Y := by
  have hXp : 0 < X := by linarith
  have hC : 0 ≤ 420 * X / Y := by positivity
  have hw := sn13AbelVar hab (fun n => α n / Real.sqrt n)
    (fun n => sn13E (σ * y * Real.log ((n : ℝ) / X) + 2 * Real.pi * (n : ℝ) * r)) hC
    (fun j hj hj' => sn13NonStatSum hX hY0 hYy1 hYy2 hyX hσ hr hns ha hj
      ((Nat.cast_le.mpr hj').trans hb))
  have hvar := sn13VarDivSqrt (by linarith) ha hab α hM
  simp only [Nat.cast_add, Nat.cast_one] at hw
  refine hw.trans ((mul_le_mul_of_nonneg_right hvar hC).trans_eq ?_)
  have hsq : X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hXp.le).symm
  have hsne : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hXp).ne'
  calc
    (4 / Real.sqrt X * M) * (420 * X / Y)
        = (4 / Real.sqrt X * M) * (420 * (Real.sqrt X * Real.sqrt X) / Y) := by rw [← hsq]
    _ = 1680 * M * Real.sqrt X / Y := by field_simp [hsne, hY0.ne']; ring


/-! ### Part 2: Zeta zero-count and dyadic shell pair bounds -/

def sn13ZnM (y : ℝ) : ℕ := analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)
def sn13ZnMain (T : ℝ) : ℝ :=
  T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8
def sn13ZnZ : Prop := ∀ T : ℝ, 3 ≤ T → ∃ Z : Finset ℂ,
  (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) ∧
  |((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) - sn13ZnMain T| ≤ 0.2 * Real.log T + 5

def sn13ZnJ (Γ : Finset ℝ) (a b : ℝ) : Finset ℝ := Γ.filter (fun y => a < y ∧ y ≤ b)
def sn13ZnCnt (Γ : Finset ℝ) (a b : ℝ) : ℝ := ∑ y ∈ sn13ZnJ Γ a b, (sn13ZnM y : ℝ)

set_option maxHeartbeats 900000 in
lemma sn13ZnDisc (Z : sn13ZnZ) (rh : RiemannHypothesis) {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b)
    (Γ : Finset ℝ) (hΓ : ∀ y : ℝ, a < y → y ≤ b → (y ∈ Γ ↔ 0 < sn13ZnM y)) :
    |sn13ZnCnt Γ a b - (sn13ZnMain b - sn13ZnMain a)| ≤ 0.2 * Real.log a + 0.2 * Real.log b + 10 := by
  obtain ⟨S, hS, h1⟩ := Z a ha
  obtain ⟨T, hT, h2⟩ := Z b (ha.trans hab)
  let L (y : ℝ) : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
  have hi (y : ℝ) : (L y).im = y := by simp [L]
  have hr (y : ℝ) : (L y).re = 1 / 2 := by norm_num [L]
  have hsub : S ⊆ T := by
    intro z hz
    obtain ⟨h, h', hx, hy, he⟩ := (hS z).mp hz
    exact (hT z).mpr ⟨h, h', hx, hy.trans hab, he⟩
  have himg : (sn13ZnJ Γ a b).image L ⊆ T \ S := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hg, hy1, hy2⟩ := mem_filter.mp hy
    have he : riemannZeta (L y) = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero ((hΓ y hy1 hy2).mp hg).ne'
    apply Finset.mem_sdiff.mpr
    rw [hT, hS, hr, hi]
    exact ⟨⟨by norm_num, by norm_num, by linarith, hy2, he⟩, fun h => hy1.not_ge h.2.2.2.1⟩
  let f (z : ℂ) := analyticOrderNatAt riemannZeta z
  have he : (∑ z ∈ (sn13ZnJ Γ a b).image L, f z) = ∑ z ∈ T \ S, f z := by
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
    have hm : 0 < sn13ZnM z.im := by
      change 0 < f (L z.im)
      rw [hline]
      exact Nat.pos_of_ne_zero h0
    exact hn (mem_image.mpr ⟨z.im, mem_filter.mpr ⟨(hΓ _ hl hx).mpr hm, hl, hx⟩, hline⟩)
  rw [sum_image (show Set.InjOn L (sn13ZnJ Γ a b) from fun x _ y _ h =>
    (hi x).symm.trans ((congrArg Complex.im h).trans (hi y)))] at he
  have hh := sum_sdiff (f := f) hsub
  rw [← he] at hh
  have heq : (∑ z ∈ T, (f z : ℝ)) = sn13ZnCnt Γ a b + ∑ z ∈ S, (f z : ℝ) := by
    unfold sn13ZnCnt sn13ZnM
    have ht := congrArg (fun n : ℕ => (n : ℝ)) hh.symm
    push_cast at ht
    exact ht
  push_cast at h1 h2
  unfold f at heq
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

lemma sn13ZnMainBounds {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b) (hla : 12 ≤ Real.log a) :
    b - a ≤ sn13ZnMain b - sn13ZnMain a ∧ sn13ZnMain b - sn13ZnMain a ≤ (b - a) * Real.log b := by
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
  have he : sn13ZnMain b - sn13ZnMain a = ((b - a) * (Real.log b - Real.log (2 * Real.pi) - 1) +
      a * (Real.log b - Real.log a)) / (2 * Real.pi) := by
    rw [sn13ZnMain, sn13ZnMain, Real.log_div (ha0.trans_le hab).ne' (by positivity),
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

lemma sn13YnCap (Z : sn13ZnZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {A B N : ℝ} (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hab : A ≤ B)
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn13ZnM y)
    (hc : ((∑ y ∈ Γ, sn13ZnM y : ℕ) : ℝ) ≤ Real.sqrt N / 4)
    (he : A + 10 ≤ Real.sqrt N / 4) : B ≤ Real.sqrt N := by
  have h := sn13ZnDisc Z rh (by linarith : 3 ≤ A) hab Γ (fun y hy hy' =>
    (hg y).trans ⟨fun hh => hh.2.2, fun hh => ⟨hy, hy', hh⟩⟩)
  have heq : sn13ZnJ Γ A B = Γ := filter_eq_self.mpr fun y hy =>
    ⟨((hg y).mp hy).1, ((hg y).mp hy).2.1⟩
  rw [sn13ZnCnt, heq] at h
  rw [Nat.cast_sum] at hc
  linarith [(abs_le.mp h).1, (sn13ZnMainBounds ha hab hla).1, Real.log_le_log (by linarith) hab,
    Real.log_le_sub_one_of_pos (show 0 < B by linarith)]

lemma sn13DyadicSplit : ∀ m : ℕ, ∀ y : ℝ, 1 < y → y ≤ (2 : ℝ) ^ m →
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

lemma sn13IntervalMult (Z : sn13ZnZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {A B N : ℝ} (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hab : A ≤ B) (hBN : B ≤ N)
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn13ZnM y)
    {u v : ℝ} (huv : 1 ≤ v - u) :
    ∑ y ∈ Γ.filter (fun y => u < y ∧ y ≤ v), (sn13ZnM y : ℝ) ≤ 12 * (v - u) * Real.log N := by
  have hlA : 12 ≤ Real.log N := hla.trans (Real.log_le_log (by linarith) (hab.trans hBN))
  by_cases hne : max A u < min B v
  · let u' := max A u
    let v' := min B v
    have hu' : A ≤ u' := le_max_left _ _
    have hu10 : 10 ≤ u' := ha.trans hu'
    have hlu' : 12 ≤ Real.log u' := hla.trans (Real.log_le_log (by linarith) hu')
    have hvB : v' ≤ B := min_le_left _ _
    have hvN : v' ≤ N := hvB.trans hBN
    have hdiff : v' - u' ≤ v - u := by
      have : u ≤ u' := le_max_right _ _
      have : v' ≤ v := min_le_right _ _
      linarith
    have heq : Γ.filter (fun y => u < y ∧ y ≤ v) = sn13ZnJ Γ u' v' := by
      ext y
      simp only [mem_filter, sn13ZnJ]
      constructor
      · rintro ⟨hy, h1, h2⟩
        have hyAB := (hg y).mp hy
        exact ⟨hy, max_lt hyAB.1 h1, le_min hyAB.2.1 h2⟩
      · rintro ⟨hy, h1, h2⟩
        exact ⟨hy, (le_max_right A u).trans_lt h1, h2.trans (min_le_right B v)⟩
    rw [heq]
    have hdisc := sn13ZnDisc Z rh (by linarith : 3 ≤ u') hne.le Γ fun z hz1 hz2 =>
      (hg z).trans ⟨fun h => h.2.2, fun h => ⟨hu'.trans_lt hz1, hz2.trans hvB, h⟩⟩
    have hmain := sn13ZnMainBounds hu10 hne.le hlu'
    have hlu_N : Real.log u' ≤ Real.log N := Real.log_le_log (by linarith) (hne.le.trans hvN)
    have hlv_N : Real.log v' ≤ Real.log N := Real.log_le_log (by linarith) hvN
    have hstep1 : sn13ZnCnt Γ u' v' ≤ (v' - u') * Real.log v' + 0.2 * Real.log u' + 0.2 * Real.log v' + 10 := by
      linarith [(abs_le.mp hdisc).2, hmain.2]
    have hstep2 : (v' - u') * Real.log v' ≤ (v - u) * Real.log N := by
      exact mul_le_mul hdiff hlv_N (Real.log_nonneg (by linarith)) (by linarith)
    have hstep3 : 0.2 * Real.log u' + 0.2 * Real.log v' + 10 ≤ 11 * (v - u) * Real.log N := by
      nlinarith
    unfold sn13ZnCnt at hstep1
    linarith
  · have hzero : Γ.filter (fun y => u < y ∧ y ≤ v) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨hyG, h1, h2⟩ := mem_filter.mp hy
      have hyAB := (hg y).mp hyG
      have hlt : max A u < min B v := lt_of_lt_of_le (max_lt hyAB.1 h1) (le_min hyAB.2.1 h2)
      exact hne hlt
    rw [hzero, sum_empty]
    have : 0 ≤ Real.log N := by linarith
    nlinarith

lemma sn13ShellPairSum (Z : sn13ZnZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {A B η : ℝ} {N : ℕ} (hN : 100 ≤ N) (ha : 10 ≤ A) (hla : 12 ≤ Real.log A)
    (hab : A ≤ B) (hBN : B ≤ (N : ℝ)) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn13ZnM y)
    {S : Finset ℝ} (hS : S ⊆ Γ) {y : ℝ} (hy : y ∈ Γ) :
    ∑ z ∈ S, (sn13ZnM z : ℝ) * (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|) ≤
      90000 * Real.log (N : ℝ) ^ 2 := by
  have hlN : 12 ≤ Real.log (N : ℝ) := hla.trans (Real.log_le_log (by linarith) (hab.trans hBN))
  have h1η : 1 ≤ 1 / η := one_le_div hη0 |>.mpr hη1
  let K := Nat.floor (η * (N : ℝ)) + 1
  have hcover : S ⊆ (range K).biUnion (fun d => S.filter (fun z => Nat.floor (η * |y - z|) = d)) := by
    intro z hz
    have hzG := hS hz
    have hyAB := (hg y).mp hy
    have hzAB := (hg z).mp hzG
    have hdiff : |y - z| ≤ (N : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    have hd_lt : Nat.floor (η * |y - z|) < K := by
      unfold K
      exact Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left hdiff hη0.le))
    exact mem_biUnion.mpr ⟨Nat.floor (η * |y - z|), mem_range.mpr hd_lt, mem_filter.mpr ⟨hz, rfl⟩⟩
  have hdisj : ∀ i ∈ range K, ∀ j ∈ range K, i ≠ j →
      Disjoint (S.filter (fun z => Nat.floor (η * |y - z|) = i))
               (S.filter (fun z => Nat.floor (η * |y - z|) = j)) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro z hzi hzj
    exact hij ((mem_filter.mp hzi).2.symm.trans (mem_filter.mp hzj).2)
  have hle_split :
      ∑ z ∈ S, (sn13ZnM z : ℝ) * (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|) ≤
      ∑ d ∈ range K, ∑ z ∈ S.filter (fun z => Nat.floor (η * |y - z|) = d),
        (sn13ZnM z : ℝ) * (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|) := by
    rw [← sum_biUnion hdisj]
    exact sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by split_ifs <;> positivity
  have hd0 : (∑ z ∈ S.filter (fun z => Nat.floor (η * |y - z|) = 0),
      (sn13ZnM z : ℝ) * (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|)) ≤
      216 * Real.log (N : ℝ) := by
    have hbin0 : S.filter (fun z => Nat.floor (η * |y - z|) = 0) ⊆
        Γ.filter (fun z => y - 1 / η - 1 < z ∧ z ≤ y + 1 / η) := by
      intro z hz
      obtain ⟨hzS, hfl⟩ := mem_filter.mp hz
      have hlt : η * |y - z| < 1 := (Nat.floor_eq_zero.mp hfl)
      have hbd : |y - z| < 1 / η := (lt_div_iff₀' hη0).mpr hlt
      rw [abs_lt] at hbd
      exact mem_filter.mpr ⟨hS hzS, by linarith, by linarith⟩
    have hterm (z : ℝ) (hz : z ∈ S.filter (fun z => Nat.floor (η * |y - z|) = 0)) :
        (sn13ZnM z : ℝ) * (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|) ≤
          (sn13ZnM z : ℝ) * (6 * η) := by
      have hfl := (mem_filter.mp hz).2
      have hlt : η * |y - z| < 1 := Nat.floor_eq_zero.mp hfl
      have hbd : |y - z| ≤ 1 / η := ((lt_div_iff₀' hη0).mpr hlt).le
      rw [ite_eq_left hbd]
    have hsum1 := sum_le_sum hterm
    rw [← sum_mul] at hsum1
    have hcnt := sn13IntervalMult Z rh Γ ha hla hab hBN hg (u := y - 1 / η - 1) (v := y + 1 / η) (by linarith)
    have hcnt2 : (∑ z ∈ S.filter (fun z => Nat.floor (η * |y - z|) = 0), (sn13ZnM z : ℝ)) ≤
        12 * (3 / η) * Real.log (N : ℝ) := by
      refine (sum_le_sum_of_subset_of_nonneg hbin0 fun _ _ _ => Nat.cast_nonneg _).trans (hcnt.trans ?_)
      have hlen : (y + 1 / η) - (y - 1 / η - 1) ≤ 3 / η := by
        have hdiff_eq : (y + 1 / η) - (y - 1 / η - 1) = 2 * (1 / η) + 1 := by ring
        have h3_eq : 3 / η = 3 * (1 / η) := by ring
        linarith [hdiff_eq, h3_eq, h1η]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by norm_num)) (by linarith)
    refine hsum1.trans ((mul_le_mul_of_nonneg_right hcnt2 (by positivity)).trans ?_)
    have heq : 12 * (3 / η) * Real.log (N : ℝ) * (6 * η) = 216 * Real.log (N : ℝ) := by
      field_simp [hη0.ne']
      ring
    linarith
  have hd_pos (d : ℕ) (hd : 1 ≤ d) :
      (∑ z ∈ S.filter (fun z => Nat.floor (η * |y - z|) = d),
        (sn13ZnM z : ℝ) * (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|)) ≤
        43776 * Real.log (N : ℝ) / (d : ℝ) := by
    have hd_r : (0 : ℝ) < d := by positivity
    have hterm (z : ℝ) (hz : z ∈ S.filter (fun z => Nat.floor (η * |y - z|) = d)) :
        (sn13ZnM z : ℝ) * (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|) ≤
          (sn13ZnM z : ℝ) * (912 * η / (d : ℝ)) := by
      have hfl := (mem_filter.mp hz).2
      have hle_d : (d : ℝ) ≤ η * |y - z| := by
        have := Nat.floor_le (mul_nonneg hη0.le (abs_nonneg (y - z)))
        rw [hfl] at this
        exact this
      have hyz_lo : (d : ℝ) / η ≤ |y - z| := (div_le_iff₀' hη0).mpr hle_d
      have hyz_pos : 0 < |y - z| := lt_of_lt_of_le (by positivity) hyz_lo
      have hinv : 912 / |y - z| ≤ 912 * η / (d : ℝ) := by
        rw [div_le_div_iff₀ hyz_pos hd_r]
        calc
          912 * (d : ℝ) = 912 * ((d : ℝ) / η) * η := by field_simp [hη0.ne']
          _ ≤ 912 * |y - z| * η := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyz_lo (by norm_num)) hη0.le
          _ = 912 * η * |y - z| := by ring
      split_ifs with hcond
      · have : 6 * η ≤ 912 * η / (d : ℝ) := by
          by_cases hd1 : d = 1
          · have hd_r : (d : ℝ) = 1 := by exact_mod_cast hd1
            rw [hd_r, div_one]
            linarith [hη0]
          · -- wait: if d ≥ 2, |y - z| ≥ d/η ≥ 2/η > 1/η so hcond is impossible!
            have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
            have : 1 / η < |y - z| := by
              calc
                1 / η < 2 / η := by gcongr; norm_num
                _ ≤ (d : ℝ) / η := by gcongr
                _ ≤ |y - z| := hyz_lo
            linarith
        exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      · exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
    have hsum1 := sum_le_sum hterm
    rw [← sum_mul] at hsum1
    let S1 := Γ.filter (fun z => y + (d : ℝ) / η - 1 < z ∧ z ≤ y + ((d : ℝ) + 1) / η)
    let S2 := Γ.filter (fun z => y - ((d : ℝ) + 1) / η - 1 < z ∧ z ≤ y - (d : ℝ) / η)
    have hsub : S.filter (fun z => Nat.floor (η * |y - z|) = d) ⊆ S1 ∪ S2 := by
      intro z hz
      obtain ⟨hzS, hfl⟩ := mem_filter.mp hz
      have h1 : (d : ℝ) ≤ η * |y - z| := by
        have := Nat.floor_le (mul_nonneg hη0.le (abs_nonneg (y - z)))
        rw [hfl] at this; exact this
      have h2 : η * |y - z| < (d : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (η * |y - z|)
        rw [hfl] at this; exact this
      have hlo : (d : ℝ) / η ≤ |y - z| := (div_le_iff₀' hη0).mpr h1
      have hhi : |y - z| < ((d : ℝ) + 1) / η := (lt_div_iff₀' hη0).mpr h2
      rw [mem_union]
      rcases le_or_gt y z with hyz | hyz
      · left
        have habs : |y - z| = z - y := by rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hyz)
        rw [habs] at hlo hhi
        exact mem_filter.mpr ⟨hS hzS, by linarith, by linarith⟩
      · right
        have habs : |y - z| = y - z := abs_of_nonneg (sub_nonneg.mpr hyz.le)
        rw [habs] at hlo hhi
        exact mem_filter.mpr ⟨hS hzS, by linarith, by linarith⟩
    have hcnt1 := sn13IntervalMult Z rh Γ ha hla hab hBN hg
      (u := y + (d : ℝ) / η - 1) (v := y + ((d : ℝ) + 1) / η) (by
        have : ((d : ℝ) + 1) / η - (d : ℝ) / η = 1 / η := by ring
        linarith)
    have hcnt2 := sn13IntervalMult Z rh Γ ha hla hab hBN hg
      (u := y - ((d : ℝ) + 1) / η - 1) (v := y - (d : ℝ) / η) (by
        have : -((d : ℝ) / η) - (-(((d : ℝ) + 1) / η)) = 1 / η := by ring
        linarith)
    have hcnt_tot : (∑ z ∈ S.filter (fun z => Nat.floor (η * |y - z|) = d), (sn13ZnM z : ℝ)) ≤
        48 / η * Real.log (N : ℝ) := by
      have hu := sum_le_sum_of_subset_of_nonneg (f := fun z => (sn13ZnM z : ℝ)) hsub
        (fun _ _ _ => Nat.cast_nonneg _)
      have hinter : (∑ z ∈ S1 ∪ S2, (sn13ZnM z : ℝ)) ≤
          (∑ z ∈ S1, (sn13ZnM z : ℝ)) + ∑ z ∈ S2, (sn13ZnM z : ℝ) := by
        have h := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun z => (sn13ZnM z : ℝ))
        have hnn : 0 ≤ ∑ z ∈ S1 ∩ S2, (sn13ZnM z : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
        linarith
      have hlen1 : (y + ((d : ℝ) + 1) / η) - (y + (d : ℝ) / η - 1) ≤ 2 / η := by
        have h1 : (y + ((d : ℝ) + 1) / η) - (y + (d : ℝ) / η - 1) = 1 / η + 1 := by ring
        have h2 : (1 : ℝ) ≤ 1 / η := one_le_one_div hη0 (by linarith)
        have h3 : 1 / η + 1 / η = 2 / η := by ring
        linarith
      have hlen2 : (y - (d : ℝ) / η) - (y - ((d : ℝ) + 1) / η - 1) ≤ 2 / η := by
        have h1 : (y - (d : ℝ) / η) - (y - ((d : ℝ) + 1) / η - 1) = 1 / η + 1 := by ring
        have h2 : (1 : ℝ) ≤ 1 / η := one_le_one_div hη0 (by linarith)
        have h3 : 1 / η + 1 / η = 2 / η := by ring
        linarith
      have hb1 : (∑ z ∈ S1, (sn13ZnM z : ℝ)) ≤ 24 / η * Real.log (N : ℝ) :=
        hcnt1.trans (by
          calc
            12 * ((y + ((d : ℝ) + 1) / η) - (y + (d : ℝ) / η - 1)) * Real.log (N : ℝ)
                ≤ 12 * (2 / η) * Real.log (N : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen1 (by norm_num)) (by linarith)
            _ = 24 / η * Real.log (N : ℝ) := by ring)
      have hb2 : (∑ z ∈ S2, (sn13ZnM z : ℝ)) ≤ 24 / η * Real.log (N : ℝ) :=
        hcnt2.trans (by
          calc
            12 * ((y - (d : ℝ) / η) - (y - ((d : ℝ) + 1) / η - 1)) * Real.log (N : ℝ)
                ≤ 12 * (2 / η) * Real.log (N : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen2 (by norm_num)) (by linarith)
            _ = 24 / η * Real.log (N : ℝ) := by ring)
      have : 24 / η * Real.log (N : ℝ) + 24 / η * Real.log (N : ℝ) = 48 / η * Real.log (N : ℝ) := by ring
      linarith
    refine hsum1.trans ((mul_le_mul_of_nonneg_right hcnt_tot (by positivity)).trans ?_)
    have heq : 48 / η * Real.log (N : ℝ) * (912 * η / (d : ℝ)) = 43776 * Real.log (N : ℝ) / (d : ℝ) := by
      field_simp [hη0.ne', hd_r.ne']
      ring
    linarith
  have hharm : ∑ d ∈ Ico 1 K, (1 : ℝ) / (d : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    let M := Nat.floor (η * (N : ℝ))
    have hM : K = M + 1 := rfl
    have hrew : ∑ d ∈ Ico 1 K, (1 : ℝ) / (d : ℝ) = ∑ j ∈ range M, ((j : ℝ) + 1)⁻¹ := by
      rw [hM]
      refine sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
      · intro d hd; simp only [mem_Ico] at hd; simp only [mem_range]; omega
      · intro d₁ hd₁ d₂ hd₂ he; simp only [mem_Ico] at hd₁ hd₂; omega
      · intro j hj; simp only [mem_range] at hj; exact ⟨j + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro d hd
        have hd1 : 1 ≤ d := (mem_Ico.mp hd).1
        rw [one_div, Nat.cast_sub hd1, Nat.cast_one, sub_add_cancel]
    rw [hrew]
    by_cases hM0 : M = 0
    · rw [hM0]; simp; linarith [hlN]
    · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
      have hh := harmonic_le_one_add_log M
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Rat.cast_add, Rat.cast_one,
        Nat.cast_add, Nat.cast_one] at hh
      have hMN : (M : ℝ) ≤ (N : ℝ) := by
        refine (Nat.floor_le (mul_nonneg hη0.le (Nat.cast_nonneg _))).trans ?_
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hlog : Real.log (M : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast hM1) hMN
      linarith
  have hrange : range K = insert 0 (Ico 1 K) := by
    ext d; simp only [mem_insert, mem_range, mem_Ico, K]; omega
  refine hle_split.trans ?_
  rw [hrange, sum_insert (by simp)]
  have hpos_sum : (∑ d ∈ Ico 1 K, ∑ z ∈ S.filter (fun z => Nat.floor (η * |y - z|) = d),
      (sn13ZnM z : ℝ) * (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|)) ≤
      43776 * Real.log (N : ℝ) * (2 * Real.log (N : ℝ)) := by
    calc
      ∑ d ∈ Ico 1 K, ∑ z ∈ S.filter (fun z => Nat.floor (η * |y - z|) = d),
          (sn13ZnM z : ℝ) * (if |y - z| ≤ 1 / η then 6 * η else 912 / |y - z|)
          ≤ ∑ d ∈ Ico 1 K, 43776 * Real.log (N : ℝ) / (d : ℝ) := by
            exact sum_le_sum fun d hd => hd_pos d (mem_Ico.mp hd).1
      _ = 43776 * Real.log (N : ℝ) * ∑ d ∈ Ico 1 K, (1 : ℝ) / (d : ℝ) := by
            rw [mul_sum]
            refine sum_congr rfl fun d _ => by ring
      _ ≤ 43776 * Real.log (N : ℝ) * (2 * Real.log (N : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hharm (by linarith)
  nlinarith [show 1 ≤ Real.log (N : ℝ) by linarith]

