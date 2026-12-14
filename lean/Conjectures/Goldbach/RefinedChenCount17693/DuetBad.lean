import Conjectures.Goldbach.RefinedChenCount17693.DuetPairs
import Conjectures.Goldbach.RefinedChenCount17693.WangBaseDensity

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 tazocin.
-/

/-!
# Passing from bad complements to ordered prime pairs

If r is below the lower endpoint then (rq)^377 < r^877
forces rq ≤ N^0.99999. The diagonal has r ≤ √N. Counting both
exceptions by images of a common interval saves a fixed power of N.
Each remaining complement contributes at least two ordered pairs.
-/

noncomputable section
namespace DuetMass

open Finset Filter
open scoped Classical

def bad (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun p => p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧
    r ≤ q ∧ N = p+r*q ∧ q^377 < r^500)

private def cutoff (N : ℕ) := (N:ℝ)^(99999/100000:ℝ)

private def losses (N : ℕ) : Finset ℕ :=
  let I := range (⌊cutoff N⌋₊+1)
  I.image (fun m => N-m) ∪ I.image (fun r => N-r*r)

private theorem small_product {N r q : ℕ} (hN : 1 ≤ (N:ℝ))
    (hr : (r:ℝ) ≤ (N:ℝ)^(42987/100000:ℝ)) (h : q^377 < r^500) :
    ((r*q:ℕ):ℝ) ≤ cutoff N := by
  unfold cutoff
  apply le_of_pow_le_pow_left₀ (n:=377) (by decide) (by positivity)
  rw [Nat.cast_mul,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  calc
    _ ≤ (r:ℝ)^377 * (r:ℝ)^500 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h.le) (by positivity)
    _ = (r:ℝ)^(377+500:ℕ) := (pow_add ..).symm
    _ ≤ ((N:ℝ)^(42987/100000:ℝ))^(377+500:ℕ) := pow_le_pow_left₀ (by positivity) hr _
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
      exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)

private theorem diagonal {N r : ℕ} (hN : 1 ≤ (N:ℝ)) (hr : r*r ≤ N) :
    (r:ℝ) ≤ cutoff N := by
  unfold cutoff
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  refine le_trans (b:=(N:ℝ)) (by rw [sq]; exact_mod_cast hr) ?_
  exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))

private def fiber (N p : ℕ) : Finset (ℕ × ℕ) :=
  (switched N).filter fun v => N-v.1*v.2 = p

private theorem count_fiber {N p : ℕ} (hN : 1 ≤ (N:ℝ)) (hp : p ∈ bad N)
    (hl : p ∉ losses N) : 2 ≤ (fiber N p).card := by
  obtain ⟨_,hp,r,q,hr,hq,hord,he,hpow⟩ := mem_filter.mp hp
  have hm : r*q < N := by have := hp.pos; omega
  have hlo : (N:ℝ)^(42987/100000:ℝ) ≤ r := by
    by_contra! ht
    have hu := Nat.le_floor (small_product hN ht.le hpow)
    exact hl (mem_union_left _ (mem_image.mpr
      ⟨r*q,mem_range.mpr (Nat.lt_succ_of_le hu),by omega⟩))
  have hhi := hlo.trans (Nat.cast_le.mpr hord)
  have hne : (r,q) ≠ (q,r) := by
    intro hh
    have : r = q := congrArg Prod.fst hh
    subst q
    have hu := Nat.le_floor (diagonal hN hm.le)
    exact hl (mem_union_right _ (mem_image.mpr
      ⟨r,mem_range.mpr (Nat.lt_succ_of_le hu),by omega⟩))
  have both (a b : ℕ) (ha : a.Prime) (hb : b.Prime)
      (ha' : (N:ℝ)^(42987/100000:ℝ) ≤ a) (hb' : (N:ℝ)^(42987/100000:ℝ) ≤ b)
      (hab : a*b = r*q) : (a,b) ∈ fiber N p := by
    have hm' := hab.trans_lt hm
    have hc : N-a*b = p := by omega
    have haN := (Nat.le_mul_of_pos_right a hb.pos).trans hm'.le
    have hbN := (Nat.le_mul_of_pos_left b ha.pos).trans hm'.le
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha.two_le,haN⟩,mem_Icc.mpr ⟨hb.two_le,hbN⟩⟩,
        ha,hb,ha',hb',hm'⟩,?_⟩,hc⟩
    change Nat.Prime (N-a*b)
    rwa [hc]
  have sub : {(r,q),(q,r)} ⊆ fiber N p := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact both r q hr hq hlo hhi rfl
    exact both q r hq hr hhi hlo (mul_comm q r)
  rw [← card_pair hne]
  exact card_le_card sub

private theorem count_bad {N : ℕ} (hN : 1 ≤ (N:ℝ)) :
    ((bad N).card:ℝ) ≤ ((switched N).card:ℝ)/2 + ((losses N).card:ℝ) := by
  let A := bad N \ losses N
  have hsub : bad N ⊆ A ∪ losses N := by
    intro p hp
    by_cases h : p ∈ losses N
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  have h₁ : (bad N).card ≤ A.card + (losses N).card :=
    (card_le_card hsub).trans (card_union_le ..)
  have h₂ : A.card * 2 ≤ (switched N).card := by
    calc
      _ = ∑ _p ∈ A, 2 := by simp
      _ ≤ ∑ p ∈ A, (fiber N p).card := sum_le_sum fun _ hp =>
        count_fiber hN (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
      _ ≤ _ := by
        rw [show (∑ p ∈ A, (fiber N p).card) = _ from
          sum_card_fiberwise_eq_card_filter (switched N) A (fun v => N-v.1*v.2)]
        exact card_filter_le _ _
  have h₁' : ((bad N).card:ℝ) ≤ (A.card:ℝ) + (losses N).card := by exact_mod_cast h₁
  have h₂' : (A.card:ℝ) * 2 ≤ (switched N).card := by exact_mod_cast h₂
  linarith only [h₁',h₂']

private theorem losses_card {N : ℕ} (hN : 1 ≤ (N:ℝ)) :
    ((losses N).card:ℝ) ≤ 4 * cutoff N := by
  let I := range (⌊cutoff N⌋₊+1)
  have hu : (losses N).card ≤ I.card + I.card :=
    (card_union_le (I.image (fun m => N-m)) (I.image (fun r => N-r*r))).trans
      (Nat.add_le_add card_image_le card_image_le)
  have h : 1 ≤ cutoff N := Real.one_le_rpow hN (by norm_num)
  have hu' : ((losses N).card:ℝ) ≤ (I.card:ℝ) + I.card := by exact_mod_cast hu
  rw [show I.card = _ from card_range _,Nat.cast_add,Nat.cast_one] at hu'
  linarith only [hu',h,Nat.floor_le (zero_le_one.trans h)]

private theorem losses_bound :
    ∀ᶠ N : ℕ in atTop, ((losses N).card:ℝ) ≤ 1/1000 * WangSieve.H N := by
  have ho := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/100000)).bound
    (by norm_num : (0:ℝ) < 1/8000)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho,eventually_gt_atTop 1] with N hn hN
  have hN₁ : (1:ℝ) < N := by exact_mod_cast hN
  have hN₀ : (0:ℝ) < N := zero_lt_one.trans hN₁
  have hl := Real.log_pos hN₁
  simp only [Real.rpow_two,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hN₀.le ((1:ℝ)/100000))] at hn
  rw [WangSieve.H,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hl)]
  calc
    _ ≤ 4 * cutoff N * (1/8000 * (N:ℝ)^(1/100000:ℝ)) :=
      mul_le_mul (losses_card hN₁.le) ((le_abs_self _).trans hn) (sq_nonneg _)
        (by unfold cutoff; positivity)
    _ = 1/2000 * (cutoff N * (N:ℝ)^(1/100000:ℝ)) := by ring
    _ = 1/2000 * (N:ℝ) := by
      rw [cutoff,← Real.rpow_add hN₀]
      norm_num
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [WangSieve.sing_half N]) hN₀.le

theorem bad_bound :
    ∀ᶠ N : ℕ in atTop,
      ((bad N).card:ℝ) ≤ ((switched N).card:ℝ)/2 + 1/1000 * WangSieve.H N := by
  filter_upwards [losses_bound,eventually_ge_atTop 1] with N h hN
  exact (count_bad (N:=N) (by exact_mod_cast hN)).trans (add_le_add le_rfl h)

end DuetMass
end
