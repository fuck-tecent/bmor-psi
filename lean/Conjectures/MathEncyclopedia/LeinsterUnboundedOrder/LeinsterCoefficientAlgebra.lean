import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterDigits
import Mathlib

namespace SelectionLeinster

open BigOperators Polynomial

theorem weighted_inclusion_switches {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℤ) (u : ι → ℤ) (δ : ℤ) :
    (∑ bits : ι → Bool, (δ*p) * ∏ i, if bits i then 1+p*u i else -1) =
      δ*p^(Fintype.card ι+1) * ∏ i, u i := by
  rw [← Finset.mul_sum, inclusion_switches]
  rw [pow_succ]
  ring

theorem product_switch_indicator {ι : Type*} [Fintype ι] (q : ι → Prop)
    [DecidablePred q] [Decidable (∀ i, q i)] :
    (∏ i, if q i then (1:ℤ) else 0) = if ∀ i, q i then 1 else 0 := by
  by_cases h : ∀ i, q i
  · simp [h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem difference_binary_expansion {R T I x y : ℕ} (hR : 0 < R) (hB : R ≤ 2^T)
    (hx : x < R^(I+1)) (hy : y < R^(I+1)) :
    (∑ i ∈ Finset.range (I+1), (R:ℤ)^i *
      (∑ t ∈ Finset.range T, (2:ℤ)^t *
        ((if binaryDigit (positionDigit R x i) t then 1 else 0) -
         (if binaryDigit (positionDigit R y i) t then 1 else 0)))) = (x:ℤ)-y := by
  have hx' : (x:ℤ) = ∑ i ∈ Finset.range (I+1), (R:ℤ)^i *
      (∑ t ∈ Finset.range T, (2:ℤ)^t *
        (if binaryDigit (positionDigit R x i) t then 1 else 0)) := by
    exact_mod_cast digit_bit_expansion hR hB hx
  have hy' : (y:ℤ) = ∑ i ∈ Finset.range (I+1), (R:ℤ)^i *
      (∑ t ∈ Finset.range T, (2:ℤ)^t *
        (if binaryDigit (positionDigit R y i) t then 1 else 0)) := by
    exact_mod_cast digit_bit_expansion hR hB hy
  rw [hx',hy',← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [mul_sub]

theorem sum_switch_polynomial {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] (p δ : ℤ) (q : ι → A → Prop)
    [∀ i, DecidablePred (q i)] [∀ a, Decidable (∀ i, q i a)]
    (n : A → ℕ) :
    (∑ a : A, ∑ bits : ι → Bool, C ((δ*p : ℤ) *
        ∏ i, if bits i then 1+p*(if q i a then 1 else 0) else -1) * X^(n a)) =
      C (δ*p^(Fintype.card ι+1)) *
        ∑ a : A, if ∀ i, q i a then X^(n a) else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_mul,← map_sum,weighted_inclusion_switches, product_switch_indicator]
  by_cases h : ∀ i, q i a <;> simp [h]

theorem binary_base_bounds (b : ℕ) :
    0 < (1+2^b)^2 ∧ 2^(2*b) < (1+2^b)^2 ∧ (1+2^b)^2 ≤ 2^(2*b+2) := by
  have hp : 0 < (2:ℕ)^b := by positivity
  have hl : (2:ℕ)^b < 1+2^b := by omega
  have hu : 1+2^b ≤ (2:ℕ)^(b+1) := by rw [pow_succ]; omega
  refine ⟨by positivity,?_,?_⟩
  · have h := Nat.pow_lt_pow_left hl (by decide : (2:ℕ) ≠ 0)
    rwa [← pow_mul, Nat.mul_comm b] at h
  · have h := Nat.pow_le_pow_left hu 2
    rwa [← pow_mul, show (b+1)*2=2*b+2 by ring] at h

theorem offset_digit_bound (b c m n : ℕ) (hb : 1 ≤ b) (hm : m ≤ n*b) :
    (2:ℕ)^(c*m+1) < ((1+2^b)^2)^(c*n+1) := by
  have h := (binary_base_bounds b).2.1
  have h' := Nat.pow_lt_pow_left h (show c*n+1 ≠ 0 by omega)
  rw [← pow_mul] at h'
  apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ?_) h'
  have h₁ := Nat.mul_le_mul_left c hm
  calc
    c*m+1 ≤ c*(n*b)+1 := Nat.add_le_add_right h₁ _
    _ ≤ c*(n*b)+2*b := by omega
    _ ≤ 2*b*(c*n+1) := by
      rw [show 2*b*(c*n+1)=(c*(n*b)+2*b)+c*(n*b) by ring]
      exact Nat.le_add_right _ _

def signedOffset (H : ℕ) (a : ℤ) : ℕ := Int.toNat ((H:ℤ)+a)

theorem signedOffset_nat_cast (H : ℕ) (a : ℤ) (ha : |a| ≤ H) :
    (signedOffset H a : ℤ) = (H:ℤ)+a := by
  have ha' := (abs_le.mp ha).1
  exact Int.toNat_of_nonneg (by omega)

theorem signedOffset_le (H : ℕ) (a : ℤ) (ha : |a| ≤ H) :
    signedOffset H a ≤ 2*H := by
  apply Int.ofNat_le.mp
  rw [signedOffset_nat_cast H a ha]
  push_cast
  have ha' := (abs_le.mp ha).2
  omega

def digitChange (R H : ℕ) (a : ℤ) (i t : ℕ) : ℤ :=
  (if binaryDigit (positionDigit R (signedOffset H a) i) t then 1 else 0) -
  (if binaryDigit (positionDigit R H i) t then 1 else 0)

theorem sum_digitChange {R H I T : ℕ} {a : ℤ} (ha : |a| ≤ H)
    (hR : 0 < R) (hB : R ≤ 2^T) (hH : 2*H < R^(I+1)) :
    (∑ i ∈ Finset.range (I+1), (R:ℤ)^i *
      (∑ t ∈ Finset.range T, (2:ℤ)^t * digitChange R H a i t)) = a := by
  have hs := difference_binary_expansion hR hB ((signedOffset_le H a ha).trans_lt hH)
    ((Nat.le_mul_of_pos_left H (by decide : 0 < 2)).trans_lt hH)
  dsimp [digitChange]
  rw [hs, signedOffset_nat_cast H a ha]
  ring

theorem scalar_change_polynomial {R H I T k : ℕ} {a : ℤ} (p : ℤ)
    (F : Polynomial ℤ) (ha : |a| ≤ H)
    (hR : 0 < R) (hB : R ≤ 2^T) (hH : 2*H < R^(I+1)) :
    (∑ i ∈ Finset.range (I+1), ∑ t ∈ Finset.range T,
      C ((R:ℤ)^i * (2:ℤ)^t * digitChange R H a i t * p^(k+1)) * F) =
      C (a*p^(k+1)) * F := by
  simp_rw [← Finset.sum_mul, ← map_sum]
  congr 2
  simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, sum_digitChange ha hR hB hH]

end SelectionLeinster
