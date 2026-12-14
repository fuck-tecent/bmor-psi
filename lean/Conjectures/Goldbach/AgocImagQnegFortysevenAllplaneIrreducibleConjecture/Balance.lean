import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Branch
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Weighted

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Balance.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

namespace Sieve

open Mine41

variable {ι X : Type*} [DecidableEq ι]
variable {s d e : Finset ι} {i : ι} {w g : ι → ℝ} {t u y : ℝ} {a : Weight X} {m : ι → X → Prop}


def Control (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ)
    (s : Finset ι) (y t σ b : ℝ) : Prop :=
  σ * (screened a m s - y * V g s) ≤ y * V g s * b + cap a m g w s y t

variable {σ b c ρ : ℝ}

omit [DecidableEq ι] in
theorem Control.enlarge (h : Control a m g w s y t σ b) (hy : 0 ≤ y)
    (hg : Regular g s) (hb : b ≤ c) : Control a m g w s y t σ c :=
  h.trans (add_le_add (mul_le_mul_of_nonneg_left hb (mul_nonneg hy hg.V_pos.le)) le_rfl)

omit [DecidableEq ι] in
theorem empty (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hσ : |σ| ≤ 1) (hb : 0 ≤ b) : Control a m g w ∅ y t σ b := by
  rw [Control,cap_empty a m g w y ht,show V g ∅ = 1 by simp [V],mul_one]
  exact (le_abs_self _).trans (by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans (le_add_of_nonneg_left (mul_nonneg hy hb)))

theorem upper (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hy : 0 ≤ y) (hu : 0 ≤ u) (hut : 2*u ≤ t) (h : 1 ≤ cdf g w s u * (1+b)) :
    Control a m g w s y t 1 b := by
  rw [mul_comm] at h
  have hb := (inv_le_iff_one_le_mul₀ (cdf_pos hg w hu)).mpr h
  have he := (weighted_upper (a:=a) (m:=m) (y:=y) hg hw hu hut).trans
    (add_le_add (mul_le_mul_of_nonneg_left hb (mul_nonneg hy hg.V_pos.le)) le_rfl)
  rw [Control]
  linarith

theorem combine (hg : Regular g s) (hd : d ⊆ s)
    (h : Control a m g w d y t σ b)
    (hs : ∀ i ∈ s, ∀ e ⊆ s, i ∉ e → Control (strike a m i) m g w e (y*g i) (t-w i) (-σ) c) :
    σ * (screened a m s - y * V g s) ≤
      y * V g d * (b+c) - y * V g s * c + cap a m g w s y t := by
  refine grow (P:=fun e => σ * (screened a m e - y * V g e) ≤
    y * V g d * (b+c) - y * V g e * c + cap a m g w e y t) hd ?_ ?_
  · unfold Control at h
    linarith
  intro i hi e he hn ih
  have hc := cap_fork (hg.sub (insert_subset hi he)) hn a m w y t
  have hp := hs i hi e he hn
  unfold Control at hp
  rw [V_insert _ hn,eq_sub_of_add_eq (balance a m e i)]
  linarith

theorem step (hg : Regular g s) (hy : 0 ≤ y) (hd : d ⊆ s)
    (h : Control a m g w d y t σ b)
    (hs : ∀ i ∈ s, ∀ e ⊆ s, i ∉ e → Control (strike a m i) m g w e (y*g i) (t-w i) (-σ) c)
    (hr : V g d ≤ V g s * ρ) (hb : 0 ≤ b+c) {b' : ℝ} (hb' : ρ*(b+c) ≤ b'+c) :
    Control a m g w s y t σ b' := by
  refine (combine hg hd h hs).trans (add_le_add ?_ le_rfl)
  rw [sub_le_iff_le_add,← mul_add]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hy) hb)
    (by rw [← mul_assoc,mul_assoc _ ρ];exact mul_le_mul_of_nonneg_left hb' (mul_nonneg hy hg.V_pos.le))

end Sieve
end Disc47
