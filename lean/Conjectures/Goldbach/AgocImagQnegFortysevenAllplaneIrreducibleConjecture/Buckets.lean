import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Circles

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Buckets.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


namespace Sums

variable {i j n : ℕ}

def bucket (L : ℝ) (p : Idl) := ⌈100 * ell p / L⌉₊ - 1
def stock (L : ℝ) := band L (7*L)
def shelf (L : ℝ) (j : ℕ) := (stock L).filter (fun p => bucket L p = j)
def idxSet (L : ℝ) (n : ℕ) := (stock L).powerset.filter fun q => idx (bucket L) q = n
def capital (L : ℝ) (n : ℕ) := ∑ q ∈ idxSet L n, invN (md q)
def supply (L : ℝ) := (stock L).powerset.filter fun q => idx (bucket L) q ≤ 694

theorem mem_index : s ∈ idxSet L n ↔ s ⊆ stock L ∧ idx (bucket L) s = n := by
  rw [idxSet,mem_filter,mem_powerset]

theorem mem_supply : s ∈ supply L ↔ s ⊆ stock L ∧ idx (bucket L) s ≤ 694 := by
  rw [supply,mem_filter,mem_powerset]

theorem bucket_eq (hl : 0 < L) (hp : L < ell p) (j : ℕ) :
    bucket L p = j ↔ (j:ℝ)/100 * L < ell p ∧ ell p ≤ ((j:ℝ)+1)/100 * L := by
  have hx := Nat.ceil_pos.mpr (show 0 < 100*ell p / L by
    have := hl.trans hp;positivity)
  have he : bucket L p = j ↔ j < ⌈100*ell p / L⌉₊ ∧ ⌈100*ell p/L⌉₊ ≤ j+1 := by
    unfold bucket
    omega
  rw [he,Nat.lt_ceil,Nat.ceil_le,Nat.cast_add,Nat.cast_one,lt_div_iff₀ hl,div_le_iff₀ hl]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem bucket_min (hl : 0 < L) (hp : p ∈ stock L) : 100 ≤ bucket L p := by
  have hh : 100 < ⌈100*ell p / L⌉₊ := by
    rw [Nat.lt_ceil,lt_div_iff₀ hl]
    push_cast
    linarith [(mem_band.mp hp).2.1]
  unfold bucket
  omega

theorem shelf_eq (hl : 0 < L) (hj : j ∈ Icc 100 694) :
    shelf L j = band ((j:ℝ)/100*L) (((j:ℝ)+1)/100*L) := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hh : 100 ≤ (j:ℝ) := by exact_mod_cast h₁
  have hh' : (j:ℝ) ≤ 694 := by exact_mod_cast h₂
  ext p
  rw [shelf,mem_filter,stock,mem_band,mem_band]
  constructor
  · rintro ⟨⟨hp,he,_⟩,h⟩
    exact ⟨hp,(bucket_eq hl he j).mp h⟩
  rintro ⟨hp,h₃,h₄⟩
  have he : L < ell p := by nlinarith
  exact ⟨⟨hp,he,by nlinarith⟩,(bucket_eq hl he j).mpr ⟨h₃,h₄⟩⟩

theorem band_cost (hj : j ∈ Icc 100 694) :
    ∀ᶠ L in atTop, (j:ℝ)*(∑ p ∈ shelf L j, invN p) ≤ 1 := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from
    lt_of_lt_of_le (by decide) (mem_Icc.mp hj).1)
  have h := (prime_band (a:=(j:ℝ)/100) (b:=((j:ℝ)+1)/100) (by positivity)
    (by linarith)).const_mul (j:ℝ)
  rw [div_div_div_cancel_right₀ (by norm_num : (100:ℝ) ≠ 0)] at h
  have he : ((j:ℝ)+1)/j ≠ 1 := ne_of_gt ((one_lt_div hj').mpr (by linarith))
  have ht := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (by positivity) he) hj'
  rw [mul_sub,mul_div_cancel₀ _ hj'.ne'] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),h.eventually_lt_const
    (show _ < (1:ℝ) from ht.trans_eq (by ring))] with L hl hu
  rw [shelf_eq hl hj]
  exact hu.le

theorem band_floor (hj : j ∈ Icc 100 694) (C : Cl) :
    ∀ᶠ L in atTop, density * (1/((j:ℝ)+1)) ≤
      ∑ p ∈ shelf L j with cl p = C, invN p := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from
    lt_of_lt_of_le (by decide) (mem_Icc.mp hj).1)
  have h := class_band C (a:=(j:ℝ)/100) (b:=((j:ℝ)+1)/100) (by positivity)
    (by linarith)
  rw [div_div_div_cancel_right₀ (by norm_num : (100:ℝ) ≠ 0)] at h
  have he : (j:ℝ)/(j+1) ≠ 1 := ne_of_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have ht := log_lt_sub_one_of_pos (by positivity) he
  rw [← inv_div,log_inv] at ht
  have hn : 1/((j:ℝ)+1) < log (((j:ℝ)+1)/j) := by
    have h₁ : 1/((j:ℝ)+1) = 1-(((j:ℝ)+1)/j)⁻¹ := by field_simp;ring
    linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),h.eventually_const_lt
    (mul_lt_mul_of_pos_left hn density_pos)] with L hl hu
  rw [shelf_eq hl hj]
  exact hu.le

structure Sound (L : ℝ) : Prop where
  pos : 0 < L
  cost : ∀ j ∈ Icc (100:ℕ) 694, (j:ℝ)*(∑ p ∈ shelf L j, invN p) ≤ 1
  floor : ∀ j ∈ Icc (100:ℕ) 694, ∀ C : Cl, density * (1/((j:ℝ)+1)) ≤
    ∑ p ∈ shelf L j with cl p = C, invN p

theorem sound : ∀ᶠ L in atTop, Sound L := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(eventually_all_finset _).mpr
    (fun _ hj => band_cost hj),(eventually_all_finset _).mpr
    (fun _ hj => eventually_all.mpr (band_floor hj))] with L h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end Sums

def lot (L : ℝ) := (Sums.supply L).image md

end Disc47
