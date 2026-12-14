import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Circles

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Tiles.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


def zone (D : Finset R) (I : Idl) (r : O ⧸ I) :=
  D.filter fun a => red I a = r

theorem mem_zone {D : Finset R} {r : O ⧸ I} :
    a ∈ zone D I r ↔ a ∈ D ∧ red I a = r := mem_filter

def expectation (D : Finset R) (I : Idl) := (D.card:ℝ) * invN I

def Flat (D : Finset R) (L : ℝ) : Prop :=
  ∀ ⦃I : Idl⦄, I ≠ 0 → ell I ≤ 793/100*L → ∀ r : O ⧸ I,
    |((zone D I r).card:ℝ) - expectation D I| ≤ loss L 53 * expectation D I

theorem tile_card (L : ℝ) (x : R) : (tile L x).card = (widthN L)^2 := by
  rw [tile,card_image_of_injective _ (add_right_injective _),square,size_box]

theorem zone_tile (x : R) (L : ℝ) (r : O ⧸ I) :
    (zone (tile L x) I r).card = (fibre I (r-red I x) 0 (widthN L)).card := by
  have he : zone (tile L x) I r =
      (fibre I (r-red I x) 0 (widthN L)).image (x+·) := by
    ext a
    simp only [zone,mem_filter,tile,mem_image,square,fibre]
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,he⟩
      rw [map_add] at he
      exact ⟨b,⟨hb,eq_sub_of_add_eq (by rwa [add_comm])⟩,rfl⟩
    rintro ⟨b,⟨hb,he⟩,rfl⟩
    exact ⟨⟨b,hb,rfl⟩,by rw [map_add,he,add_sub_cancel]⟩
  rw [he,card_image_of_injective _ (add_right_injective _)]

theorem all_flat : ∀ᶠ L in atTop, ∀ x, Flat (tile L x) L := by
  filter_upwards [eventually_ge_atTop (10000:ℝ),
    loss_small 54 (2/1000) (by norm_num)] with L hL h x I hi hb r
  obtain ⟨_,hn,_⟩ := width_bounds hL
  have hp : 0 < L := by linarith
  have he : 252 * sqrt I.absNorm ≤ loss L 53 * widthN L := by
    have hs : sqrt I.absNorm ≤ exp (3965/1000*L) := by
      rw [sqrt_le_iff,sq,← exp_add,show 3965/1000*L+3965/1000*L=793/100*L by ring]
      exact ⟨(exp_pos _).le,(ell_le hi).mp hb⟩
    have ha : exp (3965/1000*L) ≤ loss L 54 * exp (3967/1000*L) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right h (exp_pos _).le)
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
    have ha' := (hs.trans ha).trans (mul_le_mul_of_nonneg_left hn (loss_pos ..).le)
    rw [← loss_rule L 53 hp,show (53:ℕ)+1 = 54 from rfl]
    linarith [mul_le_mul_of_nonneg_right (show 504 ≤ L by linarith)
      (mul_nonneg (loss_pos L 54).le (Nat.cast_nonneg (α:=ℝ) (widthN L)))]
  have hh := area_error hi (r-red I x) 0 (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by simp) (Real.log_nonneg (by linarith)))) he
  have hv := mass_pos hi
  rw [expectation,tile_card,zone_tile,Nat.cast_pow]
  apply (mul_le_mul_iff_right₀ hv).mp
  rw [← abs_of_pos hv,← abs_mul,abs_of_pos hv,mul_sub,mul_left_comm (mass I) (loss L 53),
    show mass I * ((widthN L:ℝ)^2 * invN I) = (widthN L:ℝ)^2 by
      rw [invN,mul_left_comm,mul_inv_cancel₀ hv.ne',mul_one]]
  exact hh

theorem square_size (hL : 10000 ≤ L) : 0 < ((square L).card:ℝ) := by
  rw [square,size_box,Nat.cast_pow]
  exact pow_pos (Nat.cast_pos.mpr (width_bounds hL).1) _

variable (D : Finset R)

theorem average_upper (f : R → ℝ) (hf : ∀ a, 0 ≤ f a) (hL : 100000 ≤ L)
    {y : ℝ} (hu : ∀ x ∈ disk (middle L), (∑ a ∈ tile L x, f a) ≤ (widthN L:ℝ)^2*y) :
    (∑ a ∈ disk (radius L), f a) ≤ ((disk (middle L)).card:ℝ)*y := by
  have ht := sum_le_sum hu
  simp only [tile,sum_image (add_right_injective _).injOn,sum_const,nsmul_eq_mul] at ht
  rw [sum_comm] at ht
  apply (mul_le_mul_iff_right₀ (square_size (by linarith : 10000 ≤ L))).mp
  calc
    _ = ∑ _u ∈ square L, ∑ a ∈ disk (radius L), f a := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ u ∈ square L, ∑ a ∈ disk (middle L), f (a+u) := by
      refine sum_le_sum fun u hu => sum_le_sum_of_injOn (· - u)
        (fun _ _ _ _ he => sub_left_inj.mp he) ?_ (fun a _ => by simp) (fun _ _ _ => hf _)
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact inner_shift ha (tiny_shifts hL hu)
    _ ≤ _ := by apply ht.trans;rw [square,size_box,Nat.cast_pow];exact le_of_eq (by ring)

theorem average_lower (f : R → ℝ) (hf : ∀ a, 0 ≤ f a) (hL : 100000 ≤ L)
    {y : ℝ} (hu : ∀ x ∈ disk (middle L), (widthN L:ℝ)^2*y ≤ ∑ a ∈ tile L x, f a) :
    ((disk (middle L)).card:ℝ)*y ≤ ∑ a ∈ disk (outer L), f a := by
  have ht := sum_le_sum hu
  simp only [tile,sum_image (add_right_injective _).injOn,sum_const,nsmul_eq_mul] at ht
  rw [sum_comm] at ht
  apply (mul_le_mul_iff_right₀ (square_size (by linarith : 10000 ≤ L))).mp
  calc
    _ ≤ ∑ u ∈ square L, ∑ a ∈ disk (middle L), f (a+u) := by
      apply le_trans _ ht
      rw [square,size_box,Nat.cast_pow];exact le_of_eq (by ring)
    _ ≤ ∑ _u ∈ square L, ∑ a ∈ disk (outer L), f a := by
      refine sum_le_sum fun u hu => sum_le_sum_of_injOn (· + u)
        (fun _ _ _ _ he => add_right_cancel he) ?_ (fun a _ => le_rfl) (fun _ _ _ => hf _)
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact outer_shift ha (tiny_shifts hL hu)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end Disc47
