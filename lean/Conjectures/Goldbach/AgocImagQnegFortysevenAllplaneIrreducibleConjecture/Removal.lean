import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Buckets

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Removal.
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


theorem cap_nonneg (L : ℝ) (n : ℕ) : 0 ≤ capital L n :=
  sum_nonneg fun _ _ => invN_nonneg _

theorem respects (hs : s ∈ idxSet L n) (hp : p ∈ s) : bucket L p ≤ n := by
  rw [← (mem_index.mp hs).2]
  exact single_le_sum (fun _ _ => Nat.zero_le _) hp

theorem cap_remove (p : Idl) (L : ℝ) (n : ℕ) :
    (∑ q ∈ idxSet L n with p ∈ q, invN (md q)) ≤ invN p * capital L (n-bucket L p) := by
  rw [capital,mul_sum]
  apply sum_le_sum_of_injOn (fun q => erase q p)
  · intro q hq r hr h
    simpa only [insert_erase (mem_filter.mp hq).2,insert_erase (mem_filter.mp hr).2]
      using congrArg (insert p) h
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
    obtain ⟨hr,hp⟩ := mem_filter.mp hr
    obtain ⟨h₁,h₂⟩ := mem_index.mp hr
    apply mem_index.mpr
    refine ⟨(erase_subset ..).trans h₁,?_⟩
    have he : idx (bucket L) (r.erase p) + bucket L p = n := (sum_erase_add _ _ hp).trans h₂
    omega
  · intro q hq
    rw [← invN_mul,md,md,mul_prod_erase q (fun x => x) (mem_filter.mp hq).2]
  exact fun _ _ _ => mul_nonneg (invN_nonneg _) (invN_nonneg _)

theorem cap_decompose (hL : 0 < L) (n : ℕ) :
    (n:ℝ) * capital L n = ∑ j ∈ Icc 100 n, ∑ p ∈ shelf L j,
      (bucket L p:ℝ) * ∑ q ∈ idxSet L n with p ∈ q, invN (md q) := by
  unfold shelf capital
  rw [sum_fibers,mul_sum]
  conv_rhs =>
    arg 2;ext p
    rw [sum_filter,mul_sum]
  rw [sum_comm (s:=filter _ (stock L))]
  refine sum_congr rfl fun q hq => ?_
  have hs : (filter (fun p => bucket L p ∈ Icc 100 n) (stock L)).filter (· ∈ q) = q := by
    ext p
    rw [mem_filter,mem_filter]
    refine ⟨And.right,fun hp => ?_⟩
    have he := (mem_index.mp hq).1 hp
    exact ⟨⟨he,mem_Icc.mpr ⟨bucket_min hL he,respects hq hp⟩⟩,hp⟩
  conv_rhs => simp only [mul_ite_zero,← sum_filter]
  rw [hs,← sum_mul,← Nat.cast_sum]
  rw [← (mem_index.mp hq).2]
  rfl

theorem Sound.recur (h : Sound L) (hn : n ≤ 694) :
    (n:ℝ)*capital L n ≤ ∑ j ∈ Icc 100 n, capital L (n-j) := by
  rw [cap_decompose h.pos]
  refine sum_le_sum fun j hj => ?_
  have he := h.cost j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans hn⟩)
  apply le_trans _ (mul_le_of_le_one_left (cap_nonneg L (n-j)) he)
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro p hp
  have hh := cap_remove p L n
  rw [(mem_filter.mp hp).2] at hh ⊢
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

theorem zero_cap (hL : 0 < L) : capital L 0 = 1 := by
  have he : idxSet L 0 = {∅} := by
    ext q
    rw [mem_singleton]
    refine ⟨fun hq => ?_,by rintro rfl;rw [mem_index];simp [idx]⟩
    by_contra hn
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hn
    have hl := bucket_min hL ((mem_index.mp hq).1 hp)
    have hu := respects hq hp
    omega
  rw [capital,he,sum_singleton,md,prod_empty,invN_one]

theorem reverse_sum (j : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Icc 100 j, f (j-r)) = ∑ t ∈ range (j+1-100), f t := by
  apply sum_bij' (fun i _ => j-i) (fun i _ => j-i)
  · intro i hi;rw [mem_Icc] at hi;rw [mem_range];omega
  · intro i hi;rw [mem_range] at hi;rw [mem_Icc];omega
  · intro i hi;rw [mem_Icc] at hi;omega
  · intro i hi;rw [mem_range] at hi;omega
  intro i hi
  rfl

end Sums
end Disc47
