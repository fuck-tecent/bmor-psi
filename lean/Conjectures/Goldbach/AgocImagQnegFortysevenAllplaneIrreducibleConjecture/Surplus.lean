import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Pairs
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Samples

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Surplus.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


open Sums

theorem allowance_pos (u : Cl) : 0 < allowance u := by norm_num [allowance]

theorem budget_bound {u : Cl} {c : ℝ} (hs : Sound L) (hc : 0 ≤ c)
    {f w : Idl → ℝ} {T : Finset Idl} (ht : T ⊆ lot L) (ha : ∀ J ∈ T, ¬Favor u J)
    (hf : ∀ J ∈ lot L, 0 ≤ f J)
    (hu : ∀ J ∈ lot L, f J ≤ 1001/1000*c * invN J)
    (hl : ∀ J ∈ core L u, 999/1000*c * invN J ≤ f J)
    (hw : ∀ J ∈ T, w J ≤ f J + 2/1000*c * invN J) :
    (∑ J ∈ T, w J) ≤ allowance u * ∑ J ∈ lot L, f J := by
  have hd : Disjoint T (core L u) :=
    disjoint_left.mpr fun J hj he => ha _ hj (mem_filter.mp he).2.1
  have hm := sum_le_sum hw
  have hm' := sum_le_sum hu
  have hm'' := sum_le_sum hl
  rw [sum_add_distrib,← mul_sum] at hm
  rw [← mul_sum] at hm' hm''
  have hsum : (∑ J ∈ T, f J) + (∑ J ∈ core L u, f J) ≤ ∑ J ∈ lot L, f J := by
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg (union_subset ht (filter_subset _ _)) fun j hj _ => hf j hj
  have he : (∑ J ∈ T, invN J) ≤ ∑ J ∈ lot L, invN J :=
    sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => invN_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left he hc
  have h₂ := mul_le_mul_of_nonneg_left (hs.enough u) hc
  have h₃ := mul_nonneg hc (sum_nonneg (s:=lot L) fun j _ => invN_nonneg j)
  norm_num [allowance] at h₂ ⊢ <;> linarith

open MaynardFiniteRay

def source (F D : Idl) (L : ℝ) := residueDensity D * (radius L * invN F)
def limitLog (F J : Idl) (L : ℝ) := 794/100*L - ell F - ell J
def topLog (F J : Idl) (L : ℝ) := log (extent L) - ell F - ell J

namespace Channel

variable {F D : Idl}

theorem source_pos (h : Channel F D r) (L : ℝ) : 0 < source F D L :=
  mul_pos (residueDensity_bounds h.modulus).1 (mul_pos (radius_pos _) (invN_pos h.fixed))

theorem exp_limit (hF : F ≠ 0) (hJ : J ≠ 0) (L : ℝ) :
    exp (limitLog F J L) = radius L * invN F * invN J := by
  rw [limitLog,exp_sub,exp_sub,exp_ell hF,exp_ell hJ,div_eq_mul_inv,div_eq_mul_inv]
  rfl

theorem exp_top (hF : F ≠ 0) (hJ : J ≠ 0) (L : ℝ) :
    exp (topLog F J L) = extent L * invN F * invN J := by
  rw [topLog,exp_sub,exp_sub,exp_log (extent_pos _),exp_ell hF,exp_ell hJ,
    div_eq_mul_inv,div_eq_mul_inv]
  rfl

def pay (F D : Idl) (r : R) (L : ℝ) (J : Idl) :=
  window F D r J L (max L (limitLog F J L))

theorem window_nonneg (F D : Idl) (r : R) (J : Idl) (L m : ℝ) :
    0 ≤ window F D r J L m := by
  exact sum_nonneg fun p hp => mul_nonneg (ell_pos (mem_band.mp hp).1).le
    (sum_nonneg fun _ _ => by split <;> norm_num)

theorem pay_nonneg (F D : Idl) (r : R) (L : ℝ) (J : Idl) : 0 ≤ pay F D r L J :=
  window_nonneg ..

end Channel
end Disc47
