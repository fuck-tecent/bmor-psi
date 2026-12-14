import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Moments

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Branch.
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


def strike (a : Weight X) (m : ι → X → Prop) (i : ι) :=
  a.restrict (hit m i) (fun _ => bit_nonneg _)

theorem struck (a : Weight X) (m : ι → X → Prop) (hi : i ∉ d) (g : ι → ℝ) (y : ℝ) :
    err (strike a m i) (hit m) g (y*g i) d = err a (hit m) g y (insert i d) := by
  simp only [err,moment,prod_insert hi,coeff_insert _ hi,mul_assoc]
  rfl

theorem balance (a : Weight X) (m : ι → X → Prop) (s : Finset ι) (i : ι) :
    screened a m (insert i s) + screened (strike a m i) m s = screened a m s := by
  change a _ + a (fun x => hit m i x * bit (safe m s x)) = a _
  rw [← a.add]
  refine a.congr fun x => ?_
  have hs : safe m (insert i s) x ↔ ¬ m i x ∧ safe m s x := by simp [safe]
  by_cases h : m i x <;> simp [hit,bit,h,hs]

theorem fork (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ) (hi : i ∉ s)
    (y t : ℝ) :
    bill (err a (hit m) g y) 8 w s t +
    bill (err (strike a m i) (hit m) g (y*g i)) 8 w s (t-w i) ≤
    bill (err a (hit m) g y) 8 w (insert i s) t := by
  unfold bill
  rw [← sum_filter_add_sum_filter_not (cut w (insert i s) t) (i ∈ ·)]
  conv_rhs => rw [add_comm]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ ?_) ?_
  · intro d hd
    obtain ⟨hs,ht⟩ := mem_cut.mp hd
    exact mem_filter.mpr ⟨mem_cut.mpr ⟨hs.trans (subset_insert _ _),ht⟩,fun h => hi (hs h)⟩
  · exact fun _ _ _ => mul_nonneg (by positivity) (abs_nonneg _)
  apply sum_le_sum_of_injOn (insert i)
  · intro d hd e he h
    have hn : i ∉ d := fun h => hi ((mem_cut.mp hd).1 h)
    have hn' : i ∉ e := fun h => hi ((mem_cut.mp he).1 h)
    simpa only [erase_insert hn,erase_insert hn'] using congrArg (fun d => erase d i) h
  · intro d hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    obtain ⟨hs,ht⟩ := mem_cut.mp hq
    have hn : i ∉ q := fun h => hi (hs h)
    refine mem_filter.mpr ⟨mem_cut.mpr ⟨insert_subset_insert i hs,?_⟩,mem_insert_self ..⟩
    rw [wt,sum_insert hn,add_comm]
    exact le_sub_iff_add_le.mp ht
  · intro d hd
    have hn : i ∉ d := fun h => hi ((mem_cut.mp hd).1 h)
    rw [struck a m hn,card_insert_of_notMem hn,pow_succ]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by norm_num))
        (abs_nonneg _)
  · exact fun _ _ _ => mul_nonneg (by positivity) (abs_nonneg _)

theorem cap_fork (hg : Regular g (insert i s)) (hi : i ∉ s)
    (a : Weight X) (m : ι → X → Prop) (w : ι → ℝ) (y t : ℝ) :
    cap a m g w s y t + cap (strike a m i) m g w s (y*g i) (t-w i) ≤
    cap a m g w (insert i s) y t := by
  unfold cap
  rw [← add_mul]
  have hv := (hg.sub (subset_insert i s)).V_pos
  have hv' := hg.V_pos
  exact mul_le_mul (fork a m g w hi y t) (pow_le_pow_left₀ (by positivity)
    (inv_anti₀ hv' (hg.V_le (subset_insert _ _))) _) (by positivity)
        (bill_nonneg (fun _ => abs_nonneg _) _ _ _ _)

omit [DecidableEq ι] in
theorem cap_empty (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ)
    (y : ℝ) (ht : 0 ≤ t) :
    cap a m g w ∅ y t = |screened a m ∅ - y| := by
  have h : cut w ∅ t = {∅} := by
    ext d
    rw [mem_cut,mem_singleton,subset_empty]
    exact ⟨And.left,fun hd => ⟨hd,by rw [hd];simpa [wt] using ht⟩⟩
  simp [cap,bill,h,err,moment,coeff,V,screened,safe,bit]

end Sieve
end Disc47
