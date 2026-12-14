import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Paid

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Circles.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


def disk (X : ℝ) := insert (0 : R) ((ball X).biUnion gens)

theorem mem_disk (h : 0 ≤ X) : a ∈ disk X ↔ mass (prin a) ≤ X := by
  rw [disk,mem_insert,mem_biUnion]
  constructor
  · rintro (rfl|⟨i,hi,he⟩)
    · rw [prin_zero,mass,map_zero,Nat.cast_zero]
      exact h
    rw [mem_gens.mp he]
    exact (mem_ball h |>.mp hi).2
  intro hu
  by_cases ha : a = 0
  · exact Or.inl ha
  exact Or.inr ⟨prin a,(mem_ball h).mpr ⟨prin_nz ha,hu⟩,mem_gens.mpr rfl⟩

theorem zero_disk (X : ℝ) : 0 ∈ disk X := mem_insert_self ..

def radius (L : ℝ) := exp (794/100*L)
def middle (L : ℝ) := 10001/10000 * radius L
def outer (L : ℝ) := 10002/10000 * radius L
def extent (L : ℝ) := 10003/10000 * radius L

theorem radius_pos (L : ℝ) : 0 < radius L := exp_pos _
theorem middle_pos (L : ℝ) : 0 < middle L := mul_pos (by norm_num) (radius_pos _)
theorem outer_pos (L : ℝ) : 0 < outer L := mul_pos (by norm_num) (radius_pos _)
theorem extent_pos (L : ℝ) : 0 < extent L := mul_pos (by norm_num) (radius_pos _)

def widthN (L : ℝ) := ⌊exp (3967/1000*L)⌋₊
def square (L : ℝ) := box 0 (widthN L)
def tile (L : ℝ) (x : R) := (square L).image (x+·)

theorem width_bounds (h : 10000 ≤ L) : 1 ≤ widthN L ∧
    exp (3967/1000*L) ≤ 2 * (widthN L:ℝ) ∧ (widthN L:ℝ) ≤ exp (3967/1000*L) := by
  have he : 2 ≤ exp (3967/1000*L) := by linarith [add_one_le_exp (3967/1000*L)]
  have hl : exp (3967/1000*L) < widthN L + 1 := Nat.lt_floor_add_one _
  refine ⟨Nat.le_floor (by norm_num;linarith),by linarith,Nat.floor_le (exp_pos _).le⟩

theorem shift_bound (a b : R) :
    mass (prin (a+b)) ≤ 40001/40000 * mass (prin a) + 40001 * mass (prin b) := by
  simp only [mass,norm_cast,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,Int.cast_add]
  linarith [sq_nonneg (2*((a.re:ℝ)-40000*b.re) + ((a.im:ℝ)-40000*b.im)),sq_nonneg ((a.im:ℝ)-40000*b.im)]

def ShortShift (L : ℝ) (u : R) := 10^9 * mass (prin u) ≤ radius L

theorem tiny_shifts (hL : 100000 ≤ L) (hu : a ∈ square L) : ShortShift L a := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_box.mp hu
  simp only [zero_add] at h₂ h₄
  have hh : mass (prin a) ≤ 15 * (widthN L:ℝ)^2 := by
    rw [mass,norm_cast]
    have h₅ : (a.re:ℝ)^2 ≤ (widthN L:ℝ)^2 :=
      pow_le_pow_left₀ (by exact_mod_cast h₁) (by exact_mod_cast h₂.le) _
    have h₆ : (a.im:ℝ)^2 ≤ (widthN L:ℝ)^2 :=
      pow_le_pow_left₀ (by exact_mod_cast h₃) (by exact_mod_cast h₄.le) _
    linarith [sq_nonneg ((a.re:ℝ)-a.im),sq_nonneg (widthN L:ℝ)]
  have h₇ := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (widthN L))
    (width_bounds (by linarith : 10000 ≤ L)).2.2 2
  have h₈ : (10:ℝ)^9 * 15 ≤ exp (6/1000*L) := by
    have he : (2:ℝ)^40 ≤ exp 1 ^ 40 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    rw [← exp_nat_mul] at he
    apply le_trans _ (exp_le_exp.mpr (show (40:ℕ)*(1:ℝ) ≤ 6/1000*L by norm_num;linarith))
    linarith
  have he := mul_le_mul h₈ h₇ (by positivity) (exp_pos _).le
  rw [sq (exp _),← exp_add,← exp_add,show 6/1000*L+(3967/1000*L+3967/1000*L) =
      794/100*L by ring] at he
  unfold ShortShift radius
  linarith

theorem tiny_fixed (z : R) : ∀ᶠ L in atTop, ShortShift L z := by
  exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
    (by norm_num : (0:ℝ) < 794/100))).eventually (eventually_ge_atTop _)

theorem inner_shift (ha : a ∈ disk (radius L)) (hb : ShortShift L b) :
    a-b ∈ disk (middle L) := by
  rw [mem_disk (middle_pos L).le,sub_eq_add_neg]
  have he := shift_bound a (-b)
  rw [prin_neg] at he
  unfold middle
  unfold ShortShift at hb
  linarith [(mem_disk (radius_pos L).le).mp ha,radius_pos L]

theorem outer_shift (ha : a ∈ disk (middle L)) (hb : ShortShift L b) :
    a+b ∈ disk (outer L) := by
  rw [mem_disk (middle_pos L).le] at ha
  rw [mem_disk (outer_pos L).le]
  unfold ShortShift at hb
  unfold middle at ha
  unfold outer
  linarith [shift_bound a b,radius_pos L]

theorem swap_shift (ha : a ∈ disk (outer L)) (hz : ShortShift L z) :
    z-a ∈ disk (extent L) := by
  rw [mem_disk (outer_pos L).le] at ha
  rw [mem_disk (extent_pos L).le,sub_eq_neg_add]
  have he := shift_bound (-a) z
  rw [prin_neg] at he
  unfold ShortShift at hz
  unfold outer at ha
  unfold extent
  linarith [radius_pos L]

theorem outer_subset (L : ℝ) : disk (outer L) ⊆ disk (extent L) :=
  fun _ ha => (mem_disk (extent_pos L).le).mpr (((mem_disk (outer_pos L).le).mp ha).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (radius_pos L).le))

end Disc47
