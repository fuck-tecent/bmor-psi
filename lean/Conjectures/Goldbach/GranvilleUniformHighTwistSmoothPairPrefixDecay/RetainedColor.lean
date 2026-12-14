import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai30
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Directed bilinear testing by real quadratic tests.  For a single bin
each allowed jump advances the block index by one, two, or three.
Reducing the block index modulo nine separates forward and backward edges. -/
namespace DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
open Finset
open scoped Classical

noncomputable section

def colour (D : ℝ) (n : ℕ) : Fin 9 := ⟨⌊(n : ℝ) / D⌋₊ % 9, Nat.mod_lt _ (by norm_num)⟩

def advances (u v : Fin 9) : Prop :=
  1 ≤ (v.val + 9 - u.val) % 9 ∧ (v.val + 9 - u.val) % 9 ≤ 3

lemma colour_advance {n k : ℕ} {D : ℝ} (hD : 0 < D)
    (hlo : D ≤ (k : ℝ)) (hhi : (k : ℝ) < 3 * D) :
    advances (colour D n) (colour D (n + k)) := by
  have h₁ : (1 : ℝ) ≤ (k : ℝ) / D := (one_le_div hD).mpr hlo
  have h₂ : (k : ℝ) / D < 3 := (div_lt_iff₀ hD).mpr hhi
  have hlt : ⌊(n : ℝ) / D⌋₊ < ⌊((n + k : ℕ) : ℝ) / D⌋₊ := by
    apply Nat.le_floor
    push_cast
    rw [add_div]
    linarith [Nat.floor_le (show 0 ≤ (n : ℝ) / D by positivity)]
  have hle : ⌊((n + k : ℕ) : ℝ) / D⌋₊ < ⌊(n : ℝ) / D⌋₊ + 4 := by
    apply (Nat.floor_lt (by positivity : 0 ≤ ((n + k : ℕ) : ℝ) / D)).mpr
    push_cast
    rw [add_div]
    linarith [Nat.lt_floor_add_one ((n : ℝ) / D)]
  unfold advances colour
  dsimp only
  omega

lemma numerical_advance {h d q : ℕ} {L η : ℝ} {j : ℤ} (n : ℕ) (hh : 0 < h)
    (hη : η ≤ 1) (he : numericalBinEligible L η j d q) :
    advances (colour (h * Real.exp (j * η)) n)
      (colour (h * Real.exp (j * η)) (n + h * q * d)) := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast he.1
  have hq : 0 < (q : ℝ) := by exact_mod_cast he.2.1
  have hb := numericalBinEligible_bin L η j d q he
  have hlo := Real.exp_le_exp.mpr hb.1
  have hhi := Real.exp_lt_exp.mpr hb.2
  rw [Real.exp_add, Real.exp_log hq, Real.exp_log hd] at hlo hhi
  rw [add_mul, one_mul, Real.exp_add] at hhi
  have h3 := (Real.exp_le_exp.mpr hη).trans_lt Real.exp_one_lt_three
  apply colour_advance (by positivity)
  · push_cast
    rw [mul_assoc]
    gcongr
  · push_cast
    rw [mul_assoc, mul_left_comm (3 : ℝ), mul_comm (3 : ℝ)]
    exact mul_lt_mul_of_pos_left (hhi.trans (mul_lt_mul_of_pos_left h3 (Real.exp_pos _)))
      (by positivity)

abbrev Palette := Bool × Bool × Fin 9 × Fin 9

def piece (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

def phasePiece (b : Bool) : ℂ := if b then Complex.I else 1

def paint (D : ℝ) (f g : ℕ → ℂ) (a : Palette) (n : ℕ) : ℝ :=
  if advances a.2.2.1 a.2.2.2 then
    if colour D n = a.2.2.1 then piece a.1 (f n)
    else if colour D n = a.2.2.2 then piece a.2.1 (g n) else 0
  else 0

def dye (a : Palette) : ℂ := phasePiece a.1 * phasePiece a.2.1

lemma dye_norm (a : Palette) : ‖dye a‖ = 1 := by
  unfold dye phasePiece
  rw [norm_mul]
  split_ifs <;> simp

lemma paint_bound {f g : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (D : ℝ) (a : Palette) (n : ℕ) : |paint D f g a n| ≤ 1 := by
  have hpiece (z : ℂ) (b : Bool) : |piece b z| ≤ ‖z‖ := by
    unfold piece
    split
    · exact Complex.abs_im_le_norm _
    · exact Complex.abs_re_le_norm _
  unfold paint
  split_ifs
  · exact (hpiece _ _).trans (hf n)
  · exact (hpiece _ _).trans (hg n)
  all_goals norm_num

private lemma paint_eq {D : ℝ} {n m : ℕ} (h : advances (colour D n) (colour D m))
    (f g : ℕ → ℂ) (b c : Bool) (a : Fin 9 × Fin 9) :
    paint D f g (b, c, a) n * paint D f g (b, c, a) m =
      if a = (colour D n, colour D m) then piece b (f n) * piece c (g m) else 0 := by
  have hne : colour D n ≠ colour D m := by unfold advances at h; omega
  have hr : ¬ advances (colour D m) (colour D n) := by unfold advances at *; omega
  rcases a with ⟨u,v⟩
  by_cases h₁ : colour D n = u
  · subst u
    by_cases h₂ : colour D m = v
    · subst v
      simp [paint, h, hne.symm]
    · simp [paint, hne.symm, h₂, Ne.symm h₂]
  · by_cases h₂ : colour D n = v
    · subst v
      by_cases h₃ : colour D m = u
      · subst u
        simp [paint, hr, hne.symm]
      · simp [paint, h₃, hne.symm, Ne.symm h₁]
    · simp [paint, h₁, h₂, Ne.symm h₁]

theorem paint_sum {D : ℝ} {n m : ℕ} (h : advances (colour D n) (colour D m))
    (f g : ℕ → ℂ) :
    (∑ a : Palette, dye a * ((paint D f g a n : ℂ) * paint D f g a m)) = f n * g m := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁ := Bool) (α₂ := Fin 9 × Fin 9), dye,
    ← Complex.ofReal_mul, paint_eq h, apply_ite Complex.ofReal, Complex.ofReal_zero,
    mul_ite, mul_zero, Fintype.sum_ite_eq']
  simp only [Fintype.sum_bool, phasePiece, piece, Bool.false_eq_true, ite_false,
    ite_true, Complex.ofReal_mul]
  linear_combination ((g m).re + (g m).im * Complex.I : ℂ) * (Complex.re_add_im (f n)) +
    (f n) * (Complex.re_add_im (g m))

end
end DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
