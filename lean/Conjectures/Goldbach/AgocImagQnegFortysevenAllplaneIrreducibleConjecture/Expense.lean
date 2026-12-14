import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Mean
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Discrete

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Expense.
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


def bill (E : Finset ι → ℝ) (k : ℕ) (w : ι → ℝ) (s : Finset ι) (t : ℝ) :=
  ∑ q ∈ cut w s t, (k:ℝ)^q.card * E q

def spread (E : Finset ι → ℝ) (g : ι → ℝ) (q : Finset ι) : ℝ :=
  ∑ r ∈ q.powerset, 2^r.card * E r * coeff (odds g) (q \ r)

variable {E : Finset ι → ℝ}

omit [DecidableEq ι] in
theorem bill_nonneg (h : ∀ q, 0 ≤ E q) (k : ℕ) (w : ι → ℝ) (s : Finset ι) (t : ℝ) :
    0 ≤ bill E k w s t := sum_nonneg fun _ _ => mul_nonneg (by positivity) (h _)

theorem spread_nonneg (hg : Regular g s) (h : ∀ q, 0 ≤ E q) (hd : d ⊆ s) :
    0 ≤ spread E g d :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (by positivity) (h _))
    (hg.coeff_nonneg (sdiff_subset.trans hd))

theorem prod_ceil (hg : Regular g s) (k : ℕ) :
    (∑ d ∈ s.powerset, (k:ℝ)^d.card * coeff (odds g) d) ≤ (V g s)⁻¹ ^ k := by
  have he : (∑ d ∈ s.powerset, (k:ℝ)^d.card * coeff (odds g) d) =
      ∏ i ∈ s, ((k:ℝ) * odds g i + 1) := by
    simp only [prod_add,prod_mul_distrib,prod_const,one_pow,mul_one,coeff]
  rw [he,V,← prod_inv_distrib,← prod_pow]
  refine Finset.prod_le_prod₀ (fun i hi => by have := hg.odds_nonneg hi;positivity) ?_
  intro i hi
  have eq : (1-g i)⁻¹ = 1 + odds g i := by
    apply mul_right_cancel₀ (hg.pos hi).ne'
    rw [inv_mul_cancel₀ (hg.pos hi).ne',add_mul,one_mul,mul_comm (odds g i),hg.odds_eq hi]
    ring
  rw [eq,add_comm]
  exact one_add_mul_le_pow (by linarith [hg.odds_nonneg hi]) k

theorem spread_aux (hg : Regular g s) (h : ∀ q, 0 ≤ E q) (k : ℕ)
    (r : Finset ι) :
    (∑ q ∈ (cut w s t).filter (r ⊆ ·),
      (k:ℝ)^q.card * (2^r.card * E r * coeff (odds g) (q \ r))) ≤
      (↑(2*k):ℝ)^r.card * E r * (V g s)⁻¹ ^ k := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (prod_ceil hg k)
    (mul_nonneg (by positivity) (h r)))
  rw [mul_sum]
  apply sum_le_sum_of_injOn (fun q => q \ r)
  · intro q hq p hp he
    simpa only [sdiff_union_of_subset (mem_filter.mp hq).2,
      sdiff_union_of_subset (mem_filter.mp hp).2] using congrArg (· ∪ r) he
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact mem_powerset.mpr (sdiff_subset.trans (mem_cut.mp (mem_filter.mp hp).1).1)
  · intro q hq
    have he : (k:ℝ)^q.card = k^r.card * (k:ℝ)^(q \ r).card := by
      rw [← pow_add,card_sdiff_of_subset (mem_filter.mp hq).2,
        Nat.add_sub_of_le (card_le_card (mem_filter.mp hq).2)]
    rw [he,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    exact le_of_eq (by ring)
  · intro q hq _
    exact mul_nonneg (mul_nonneg (by positivity) (h r))
      (mul_nonneg (by positivity) (hg.coeff_nonneg (mem_powerset.mp hq)))

theorem bill_spread (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ q, 0 ≤ E q) (k : ℕ) :
    bill (spread E g) k w s t ≤ bill E (2*k) w s t * (V g s)⁻¹ ^ k := by
  have eq (q) (hq : q ∈ cut w s t) :
      q.powerset = (cut w s t).filter (· ⊆ q) := by
    ext r
    rw [mem_powerset,mem_filter,iff_comm,and_iff_right_iff_imp]
    obtain ⟨hq₁,hq₂⟩ := mem_cut.mp hq
    exact fun hr => mem_cut.mpr ⟨hr.trans hq₁,
      (wt_mono (fun i hi => hw _ (hq₁ hi)) hr).trans hq₂⟩
  unfold bill spread
  conv_lhs =>
    arg 2
    ext q
    rw [mul_sum]
  have he := sum_congr (s₁ := cut w s t) (s₂ := cut w s t) rfl fun q hq =>
    congrArg (fun U => ∑ r ∈ U,
      (k:ℝ)^q.card * (2^r.card * E r * coeff (odds g) (q \ r))) (eq q hq)
  apply he.le.trans
  simp only [sum_filter]
  rw [sum_comm,sum_mul]
  exact sum_le_sum fun r _ => by rw [← sum_filter];exact spread_aux hg h k r


theorem unions (hw : ∀ i ∈ s, 0 ≤ w i) (ht : 2*u ≤ t)
    (h : ∀ q ⊆ s, 0 ≤ E q) :
    (∑ d ∈ cut w s u, ∑ e ∈ cut w s u, E (d ∪ e)) ≤ bill E 4 w s t := by
  let V (q : Finset ι) := q.powerset ×ˢ q.powerset
  let W := (cut w s t).sigma V
  have he : bill E 4 w s t = ∑ r ∈ W, E r.1 := by
    rw [sum_sigma]
    unfold bill
    refine sum_congr rfl fun q hq => ?_
    simp only [sum_const,nsmul_eq_mul,V,card_product,card_powerset,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
    norm_num
  rw [he,← sum_product']
  let f (r : Finset ι × Finset ι) : Σ _ : Finset ι, Finset ι × Finset ι :=
    ⟨r.1 ∪ r.2,r⟩
  apply sum_le_sum_of_injOn f
  · exact fun _ _ _ _ eq => congrArg (fun z : Σ _ : Finset ι, Finset ι × Finset ι => z.2) eq
  · intro r hr
    obtain ⟨⟨d,e⟩,hde,rfl⟩ := mem_image.mp hr
    obtain ⟨hd,he⟩ := mem_product.mp hde
    obtain ⟨hd,h₁⟩ := mem_cut.mp hd
    obtain ⟨he,h₂⟩ := mem_cut.mp he
    have hu := union_subset hd he
    exact mem_sigma.mpr ⟨mem_cut.mpr ⟨hu,(wt_union (fun _ hi => hw _ (hu hi))).trans
      (by linarith)⟩,mem_product.mpr ⟨mem_powerset.mpr subset_union_left,
      mem_powerset.mpr subset_union_right⟩⟩
  · exact fun _ _ => le_rfl
  · exact fun r hr _ => h _ (mem_cut.mp (mem_sigma.mp hr).1).1

end Sieve
end Disc47
