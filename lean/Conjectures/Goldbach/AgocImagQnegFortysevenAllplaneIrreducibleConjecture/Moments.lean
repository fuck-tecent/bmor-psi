import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Expense

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Moments.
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


def hit (m : ι → X → Prop) (i : ι) (x : X) := bit (m i x)
def center (m : ι → X → Prop) (g : ι → ℝ) (i : ι) (x : X) := hit m i x - g i
def moment (a : Weight X) (f : ι → X → ℝ) (d : Finset ι) :=
  a (fun x => ∏ i ∈ d, f i x)
def err (a : Weight X) (f : ι → X → ℝ) (p : ι → ℝ) (y : ℝ) (d : Finset ι) :=
  |moment a f d - y * coeff p d|

def cap (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ) (s : Finset ι) (y t : ℝ) :=
  bill (err a (hit m) g y) 8 w s t * (V g s)⁻¹ ^ 4

def screened (a : Weight X) (m : ι → X → Prop) (s : Finset ι) :=
  a (fun x => bit (safe m s x))

omit [DecidableEq ι] in
theorem cap_nonneg (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ)
    (s : Finset ι) (y t : ℝ) : 0 ≤ cap a m g w s y t :=
  mul_nonneg (bill_nonneg (fun _ => abs_nonneg _) _ _ _ _) (by positivity)

variable {f : ι → X → ℝ} {b c p : ι → ℝ}

theorem transform (a : Weight X) (f : ι → X → ℝ) (b c : ι → ℝ) (d : Finset ι) :
    moment a (fun i x => c i * f i x + b i) d =
    ∑ r ∈ d.powerset, moment a f r * coeff c r * coeff b (d \ r) := by
  have he (x : X) : (∏ i ∈ d, (c i * f i x + b i)) =
      ∑ r ∈ d.powerset, (∏ i ∈ r, f i x) * coeff c r * coeff b (d \ r) := by
    rw [prod_add]
    exact sum_congr rfl fun r _ => by rw [prod_mul_distrib,mul_comm];unfold coeff;ring
  unfold moment
  simp_rw [he]
  rw [a.sum]
  refine sum_congr rfl fun r _ => ?_
  rw [a.const_mul,a.const_mul]

theorem transfer (_hg : Regular g s) (_hd : d ⊆ s)
    (hb : ∀ i ∈ d, |b i| ≤ odds g i) (hc : ∀ i ∈ d, |c i| ≤ 2) :
    err a (fun i x => c i * f i x + b i) (fun i => c i * p i + b i) y d ≤
      spread (err a f p y) g d := by
  have he : y * coeff (fun i => c i * p i + b i) d =
      ∑ r ∈ d.powerset, y * coeff p r * coeff c r * coeff b (d \ r) := by
    unfold coeff
    rw [prod_add,mul_sum]
    exact sum_congr rfl fun r _ => by rw [prod_mul_distrib];ring
  rw [err,transform,he,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  have hcr : |coeff c r| ≤ 2^r.card := by
    rw [coeff,Finset.abs_prod,← prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun _ hi =>
      hc _ ((mem_powerset.mp hr) hi)
  have hbr : |coeff b (d \ r)| ≤ coeff (odds g) (d \ r) := by
    rw [coeff,Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun _ hi =>
      hb _ (mem_sdiff.mp hi).1
  rw [← sub_mul,← sub_mul,abs_mul,abs_mul,mul_comm _ |coeff c r|]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hcr (abs_nonneg _)) hbr
    (abs_nonneg _) (mul_nonneg (by positivity) (abs_nonneg _))

theorem center_err (hg : Regular g s) (hd : d ⊆ s) :
    err a (hit m) g y d ≤ spread (err a (center m g) (fun _ => 0) y) g d := by
  have h := transfer (a:=a) (f:=center m g) (p:=fun _ => 0) (y:=y)
    (b:=g) (c:=fun _ => 1) hg hd
    (fun i hi => (abs_of_nonneg (hg _ (hd hi)).1).le.trans (hg.g_le_odds (hd hi)))
    (by simp)
  simpa only [one_mul,zero_add,center,sub_add_cancel] using h

theorem cap_center (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i) :
    cap a m g w s y t ≤
      bill (err a (center m g) (fun _ => 0) y) 16 w s t * (V g s)⁻¹ ^ 12 := by
  rw [show 12 = 8 + 4 from rfl,pow_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ (bill_spread hg hw (fun _ => abs_nonneg _) 8)
  exact sum_le_sum fun _ hq => mul_le_mul_of_nonneg_left
    (center_err hg (mem_cut.mp hq).1) (by positivity)

omit [DecidableEq ι] in
theorem count_moment (x : Finset X) :
    moment (Weight.counting x) (hit m) d = tally x m d := by
  rw [moment,Weight.count]
  simp only [hit,bit,prod_ite_zero,prod_const_one,tally,sum_boole]
  congr 2
  ext z
  simp only [mem_filter,allHit]

theorem cap_count {x : Finset X} {ε : ℝ} (hg : Regular g s)
    (h : Level x m w g s y ε t) (hp : 0 ≤ ε*y) :
    cap (Weight.counting x) m g w s y t ≤ ε*y*(V g s)⁻¹ ^ 12 := by
  rw [show 12 = 8 + 4 from rfl,pow_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (prod_ceil hg 8) hp)
  rw [mul_sum]
  refine le_trans (b:=∑ d ∈ cut w s t, ε*y*((↑(8:ℕ):ℝ)^d.card * coeff (odds g) d))
    (sum_le_sum fun d hd => ?_) ?_
  · obtain ⟨hs,ht⟩ := mem_cut.mp hd
    rw [err,count_moment,mul_left_comm (ε*y)]
    exact mul_le_mul_of_nonneg_left ((h d hs ht).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i hi => (hg _ (hs hi)).1) fun _ hi => hg.g_le_odds (hs hi)) hp))
      (by positivity)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d hd _ =>
      mul_nonneg hp (mul_nonneg (by positivity) (hg.coeff_nonneg (mem_powerset.mp hd)))

end Sieve
end Disc47
