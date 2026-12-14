import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Representation

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Exceptions.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Cl} {T : Finset Idl}


def multiples (I : Idl) (X : ℝ) :=
  (ball (X * invN I)).biUnion fun J => gens (I*J)

def repetitive (L : ℝ) := (band L (8*L)).biUnion fun p => multiples (p*p) (extent L)
def exceptions (L : ℝ) := multiples 1 (exp (7931/1000*L)) ∪ repetitive L

theorem mem_multiples (hx : mass (prin a) ≤ X) (ha : prin a ≠ 0) (hd : I ∣ prin a) :
    a ∈ multiples I X := by
  have hi := ne_zero_of_dvd_ne_zero ha hd
  have hp := mass_pos hi
  have hX := (mass_pos ha).le.trans hx
  obtain ⟨J,hj⟩ := hd
  have hn : J ≠ 0 := fun he => ha (by rw [hj,he,mul_zero])
  rw [hj,mass_mul] at hx
  have he : mass J ≤ X * invN I := by
    rw [invN,← div_eq_mul_inv,le_div_iff₀ hp,mul_comm];exact hx
  exact mem_biUnion.mpr ⟨J,(mem_ball (mul_nonneg hX (invN_nonneg _))).mpr ⟨hn,he⟩,
    mem_gens.mpr hj⟩

theorem card_multiples {C : ℝ}
    (hc : ∀ X : ℝ, 0 ≤ X → ((ball X).card:ℝ) ≤ C*X) (I : Idl) (hx : 0 ≤ X) :
    ((multiples I X).card:ℝ) ≤ 2*C*X*invN I := by
  have hu : (multiples I X).card ≤ ∑ _J ∈ ball (X * invN I), 2 :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => gens_card _)
  rw [sum_const,smul_eq_mul] at hu
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hu
  push_cast at hh
  linarith [hc _ (mul_nonneg hx (invN_nonneg I))]

theorem small_or_clean (hL : 100000 ≤ L) (ha : a ∈ disk (extent L)) (hf : F ≠ 0)
    (hb : ell F ≤ 1) (hi : Rough L I) (he : prin a = F*I) (hu : a ∉ exceptions L) :
    793/100*L ≤ ell I ∧ Squarefree I := by
  have hn := he.trans_ne (mul_ne_zero hf hi.1)
  have hv := (mem_disk (extent_pos _).le).mp ha
  have hl : ell (prin a) = ell F + ell I := by rw [he,ell_mul hf hi.1]
  constructor
  · by_contra! hh
    exact hu (mem_union_left _ (mem_multiples ((ell_le hn).mp (by linarith)) hn (one_dvd _)))
  by_contra hh
  obtain ⟨p,hp,hd⟩ := unclean hi.1 hh
  have hd' := (dvd_mul_right p p).trans hd
  have hi' : I ∣ prin a := by rw [he];exact dvd_mul_left ..
  have h₁ := ell_mono (hd'.trans hi') hn
  have h₂ := log_le_log (mass_pos hn) hv
  change ell (prin a) ≤ _ at h₂
  have hs : p ∈ band L (8*L) := mem_band.mpr
    ⟨hp,hi.2 _ hp hd',by linarith [(log_extent L).2]⟩
  exact hu (mem_union_right _ (mem_biUnion.mpr
    ⟨p,hs,mem_multiples hv hn (hd.trans hi')⟩))

theorem large_inverse (hp : p ∈ band L (8*L)) :
    invN p ≤ exp (-L) := by
  obtain ⟨hp,h,_⟩ := mem_band.mp hp
  rw [exp_neg,invN]
  exact inv_anti₀ (exp_pos _) (by rw [← exp_ell hp.ne_zero];exact exp_le_exp.mpr h.le)

theorem card_repetitive {C : ℝ} (hp : 1 ≤ C)
    (hc : ∀ X : ℝ, 0 ≤ X → ((ball X).card:ℝ) ≤ C*X)
    (hl : (∑ p ∈ band L (8*L), invN p) ≤ 4) :
    ((repetitive L).card:ℝ) ≤ 16*C*radius L*exp (-L) := by
  have hh : (repetitive L).card ≤ ∑ p ∈ band L (8*L), (multiples (p*p) (extent L)).card :=
    card_biUnion_le
  have he := Nat.cast_le (α:=ℝ) |>.mpr hh
  rw [Nat.cast_sum] at he
  have hp' : 0 ≤ C := by linarith
  have hx : extent L ≤ 2*radius L := by unfold extent;linarith [radius_pos L]
  apply he.trans
  calc
    _ ≤ ∑ p ∈ band L (8*L), 2*C*extent L*(exp (-L)*invN p) := by
      refine sum_le_sum fun p h => (card_multiples hc _ (extent_pos _).le).trans ?_
      rw [invN_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (large_inverse h) (invN_nonneg _))
        (mul_nonneg (by positivity) (extent_pos L).le)
    _ = 2*C*extent L*(exp (-L) * ∑ p ∈ band L (8*L), invN p) := by rw [← mul_sum,← mul_sum]
    _ ≤ 2*C*(2*radius L)*(exp (-L)*4) := by
      have h₀ : 0 ≤ ∑ p ∈ band L (8*L), invN p := sum_nonneg fun _ _ => invN_nonneg _
      have h₁ := radius_pos L
      have h₂ := extent_pos L
      gcongr
    _ = _ := by ring

theorem exceptions_small :
    ∀ᶠ L in atTop, ((exceptions L).card:ℝ) ≤ radius L * loss L 20 := by
  obtain ⟨C,hp,hc⟩ := ball_count
  have hh := prime_band (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) ≤ 8)
  have hlog : log ((8:ℝ)/1) < 4 := by
    rw [div_one,log_lt_iff_lt_exp (by norm_num)]
    have hx := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : (2:ℝ) ≤ exp 1) 4
    rw [← exp_nat_mul] at hx
    norm_num at hx
    linarith
  filter_upwards [hh.eventually_lt_const hlog,loss_small 21 (9/1000) (by norm_num),
    eventually_ge_atTop (18*C)] with L hL hl h
  rw [one_mul] at hL
  have h₀ := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (multiples 1 (exp (7931/1000*L)))
    (repetitive L))
  rw [Nat.cast_add] at h₀
  have h₁ := card_multiples hc 1 (exp_pos (7931/1000*L)).le
  rw [invN_one,mul_one] at h₁
  have h₂ := card_repetitive hp hc hL.le
  have h₃ : exp (7931/1000*L) = radius L * exp (-(9/1000)*L) := by
    rw [radius,← exp_add];congr 1;ring
  rw [h₃] at h₁
  have h₄ := (exp_le_exp.mpr (show -L ≤ -(9/1000)*L by linarith)).trans hl
  have h₅ := mul_nonneg (zero_le_one.trans hp) (radius_pos L).le
  apply h₀.trans
  rw [h₃]
  apply le_trans _ (loss_pay (by linarith : 0 < L) (radius_pos L).le 20 h)
  rw [show (20:ℕ)+1 = 21 from rfl]
  linarith [mul_le_mul_of_nonneg_left hl h₅,mul_le_mul_of_nonneg_left h₄ h₅]

end Disc47
