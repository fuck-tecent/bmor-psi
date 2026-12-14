import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Marginal

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Cells.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Cl} {T : Finset Idl}


def rejected (F : Idl) (L : ℝ) (u : Cl) :=
  (lot L).filter (fun J => ¬ Favor u J ∧ L ≤ topLog F J L)

def tag (J : Idl) := ⌊10000*ell J⌋₊
def start (i : ℕ) : ℝ := i/10000
def stop (i : ℕ) : ℝ := start i + 1/10000
def endAt (F : Idl) (L : ℝ) (i : ℕ) := log (extent L) - ell F - start i
def liftMax (F : Idl) (L : ℝ) (J : Idl) := endAt F L (tag J)
def batch (F : Idl) (L : ℝ) (u : Cl) := tickets L (rejected F L u) (liftMax F L)

theorem tag_bounds (h : J ≠ 0) : start (tag J) ≤ ell J ∧ ell J < stop (tag J) := by
  have he := Nat.floor_le (mul_nonneg (show (0:ℝ) ≤ 10000 by norm_num) (ell_nonneg h))
  have hu := Nat.lt_floor_add_one (10000*ell J)
  unfold stop start tag
  constructor <;> linarith

theorem log_extent (L : ℝ) :
    794/100*L ≤ log (extent L) ∧ log (extent L) ≤ 794/100*L+1/2000 := by
  rw [extent,radius,log_mul (by norm_num) (exp_pos _).ne',log_exp]
  have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 10003/10000)
  have hu := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10003/10000)
  constructor <;> linarith

theorem top_le_lift (h : J ≠ 0) : topLog F J L ≤ liftMax F L J :=
  sub_le_sub_left (tag_bounds h).1 _

theorem lift_upper (h : J ≠ 0) (F : Idl) (L : ℝ) :
    exp (liftMax F L J) ≤ 1001/1000 * exp (limitLog F J L) := by
  have he : liftMax F L J ≤ 1/2000 + limitLog F J L := by
    have ht := (tag_bounds h).2
    unfold stop at ht
    unfold liftMax endAt limitLog
    rw [extent,radius,log_mul (by norm_num) (exp_pos _).ne',log_exp]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10003/10000)]
  refine (exp_le_exp.mpr he).trans ?_
  rw [exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [exp_line (by norm_num : (0:ℝ) ≤ 1/2000) (by norm_num)]) (exp_pos _).le

theorem reject_data (hj : J ∈ rejected F L u) :
    J ∈ lot L ∧ Rough L J ∧ ¬ Favor u J ∧ L < ell J ∧ L ≤ liftMax F L J := by
  obtain ⟨hj,hn,he⟩ := mem_filter.mp hj
  have h := lot_rough hj
  exact ⟨hj,h,hn,lot_large hj (fun e => hn (Or.inl e)),he.trans (top_le_lift h.1)⟩

namespace Stage

variable {i : ℕ}

theorem bounds (h : Stage F D r B L) (hi : i ∈ (rejected F L u).image tag) :
    L ≤ endAt F L i ∧ endAt F L i ≤ 10*L ∧ L ≤ stop i ∧
    790/100*L ≤ endAt F L i + stop i ∧ endAt F L i + stop i ≤ 794/100*L+1/1000 := by
  obtain ⟨J,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨_,hr,_,hl,ht⟩ := reject_data hj
  refine ⟨ht,?_,(hl.trans (tag_bounds hr.1).2).le,?_,?_⟩
  · unfold endAt start
    linarith [(log_extent L).2,ell_nonneg h.line.fixed,Nat.cast_nonneg (α:=ℝ) (tag J),h.data.big]
  · unfold endAt stop
    linarith [(log_extent L).1,h.small,h.data.big]
  unfold endAt stop
  linarith [(log_extent L).2,ell_nonneg h.line.fixed]

theorem box_total (h : Stage F D r B L) (hi : i ∈ (rejected F L u).image tag) :
    exp (endAt F L i) * exp (stop i) ≤ 2*radius L := by
  rw [← exp_add]
  apply (exp_le_exp.mpr (h.bounds hi).2.2.2.2).trans
  rw [exp_add,mul_comm,radius]
  exact mul_le_mul_of_nonneg_right (by linarith [exp_line (by norm_num : (0:ℝ) ≤ 1/1000) (by norm_num)]) (exp_pos _).le

theorem batches (h : Stage F D r B L) (u : Cl) :
    (((rejected F L u).image tag).card:ℝ) ≤ L^2 := by
  have hs : (rejected F L u).image tag ⊆ range ⌈90000*L⌉₊ := by
    intro i hi
    have hh := (h.bounds hi).1
    rw [mem_range,Nat.lt_ceil]
    unfold endAt start at hh
    linarith [(log_extent L).2,ell_nonneg h.line.fixed,h.data.big]
  have he := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)
  rw [card_range] at he
  exact he.trans ((Nat.ceil_lt_add_one (show 0 ≤ 90000*L by linarith [h.data.big])).le.trans
    (by nlinarith [h.data.big]))

end Stage
end Disc47
