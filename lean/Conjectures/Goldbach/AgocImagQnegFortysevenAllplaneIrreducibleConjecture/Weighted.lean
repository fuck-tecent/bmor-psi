import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Moments

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Weighted.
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


theorem cross_bound (hg : Regular g s) (hd : d ⊆ s) (he : e ⊆ s) :
    a (fun x => score g m d x * score g m e x) ≤
    y * (if d = e then coeff (odds g) d else 0) + spread (err a (hit m) g y) g (d ∪ e) := by
  let b (i : ι) := both d e i (odds g i)
  let c (i : ι) := both d e i (-1) - b i
  have hb (i) (hi : i ∈ d ∪ e) : |b i| ≤ odds g i := by
    have hn := hg.odds_nonneg (union_subset hd he hi)
    have ho := hg.odds_le (union_subset hd he hi)
    unfold b both
    rw [abs_mul]
    rw [mem_union] at hi
    split_ifs <;> simp only [abs_of_nonneg hn,abs_one,one_mul,mul_one] <;>
      first | exact le_rfl | exact mul_le_of_le_one_right hn ho | tauto
  have hc (i) (hi : i ∈ d ∪ e) : |c i| ≤ 2 := by
    have ha : |both d e i (-1)| = 1 := by unfold both; split_ifs <;> norm_num
    apply (abs_sub _ _).trans
    linarith [hb i hi,hg.odds_le (union_subset hd he hi)]
  have h := transfer (a:=a) (f:=hit m) (p:=g) (y:=y) hg (union_subset hd he) hb hc
  have ha : (fun x => score g m d x * score g m e x) =
      (fun x => ∏ i ∈ d ∪ e, (c i * hit m i x + b i)) := by
    ext x
    rw [cross]
    refine prod_congr rfl fun i _ => ?_
    unfold c hit bit b
    split <;> ring
  have hm : coeff (fun i => c i * g i + b i) (d ∪ e) =
      if d = e then coeff (odds g) d else 0 := by
    rw [← orthogonal hg hd e he]
    exact prod_congr rfl fun i _ => by unfold c b;ring
  rw [err,hm,moment,← ha] at h
  linarith [(le_abs_self _).trans h]

set_option maxHeartbeats 620000 in
theorem square_bound (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i) (hu : 2*u ≤ t) :
    a (fun x => (test m g w s u x)^2) ≤ y * H g w s u + cap a m g w s y t := by
  let U := cut w s u
  have eq : a (fun x => (test m g w s u x)^2) =
      ∑ d ∈ U, ∑ e ∈ U, a (fun x => score g m d x * score g m e x) := by
    simp only [test,sq,sum_mul,mul_sum]
    rw [a.sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun e _ => a.sum U (fun d x => score g m d x * score g m e x)
  rw [eq]
  have hx (d) (hd : d ∈ U) (e) (he : e ∈ U) :=
    cross_bound (a:=a) (m:=m) (y:=y) hg (mem_cut.mp hd).1 (mem_cut.mp he).1
  apply (sum_le_sum fun d hd => sum_le_sum (hx d hd)).trans
  simp only [sum_add_distrib,← mul_sum]
  rw [sum_diagonal]
  refine add_le_add le_rfl ((unions (E:=spread (err a (hit m) g y) g) hw hu (fun _ hq =>
    spread_nonneg hg (fun _ => abs_nonneg _) hq)).trans ?_)
  exact bill_spread (E:=err a (hit m) g y) hg hw (fun _ => abs_nonneg _) 4

theorem weighted_upper (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hu : 0 ≤ u) (hut : 2*u ≤ t) :
    screened a m s ≤ y * V g s * (cdf g w s u)⁻¹ + cap a m g w s y t := by
  have hh := H_ge hg w hu
  have hp := zero_lt_one.trans_le hh
  have hv := hg.V_pos
  apply (mul_le_mul_iff_left₀ (pow_pos hp 2)).mp
  have hl : screened a m s * (H g w s u)^2 ≤ a (fun x => (test m g w s u x)^2) := by
    rw [screened,← a.const_mul]
    apply a.mono
    intro x
    by_cases h : safe m s x
    · have eq : test m g w s u x = H g w s u :=
        sum_congr rfl fun d hd =>
          prod_congr rfl fun i hi => ite_eq_right (h i ((mem_cut.mp hd).1 hi))
      rw [bit_yes h,one_mul,eq]
    · rw [bit_no h,zero_mul]
      exact sq_nonneg _
  apply (hl.trans (square_bound (y:=y) hg hw hut)).trans
  rw [cdf_eq,add_mul,show y * V g s * (V g s * H g w s u)⁻¹ * H g w s u ^ 2 =
    y * H g w s u by field_simp]
  exact add_le_add le_rfl (le_mul_of_one_le_right (cap_nonneg ..) (one_le_pow₀ hh))

end Sieve
end Disc47
