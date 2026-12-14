import Conjectures.Goldbach.Anon12Artin.Local
import Conjectures.SieveParity.KloostermanGeneralWeilBound

namespace Conjectures.Goldbach.Anon12Artin_aux.Circle

open Finset SieveParity.KloostermanGeneralWeilBound_aux

noncomputable section

variable {q : ℕ} [Fact q.Prime]

lemma neg_char (hq : 2 < q) : quadraticChar (ZMod q) (-1) = ZMod.χ₄ q := by
  rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; omega), ZMod.card]

lemma row (hq : 2 < q) (u t : ZMod q) :
    (∑ v : ZMod q, if u^2 + v^2 = t then (1 : ℤ) else 0) =
      ZMod.χ₄ q * quadraticChar (ZMod q) (u^2 - t) + 1 := by
  rw [← neg_char hq, ← map_mul, neg_one_mul, neg_sub]
  have he := FiDiag.sqCount hq 1 (t-u^2) one_ne_zero
  rw [mul_one] at he
  refine Eq.trans (sum_congr rfl fun v _ => ?_) he
  have iffRow : 1 * v^2 = t - u^2 ↔ u^2 + v^2 = t := by rw [one_mul, eq_sub_iff_add_eq, add_comm]
  simp only [iffRow]

lemma circle_size (hq : 2 < q) (t : ZMod q) :
    (∑ u : ZMod q, ∑ v : ZMod q, if u^2 + v^2 = t then (1 : ℤ) else 0) =
      (q : ℤ) - ZMod.χ₄ q + (if t = 0 then q * ZMod.χ₄ q else 0) := by
  simp_rw [row hq]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  by_cases ht : t = 0
  · have he (u : ZMod q) : quadraticChar (ZMod q) (u^2 - 0) = 1 - (if u = 0 then 1 else 0) := by
      by_cases hu : u = 0
      · simp [hu]
      · rw [sub_zero, quadraticChar_sq_one' hu, ite_eq_right hu, sub_zero]
    simp only [ht, he, ite_true, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
      sum_ite_eq', mem_univ, mul_one]
    ring
  · rw [FiDiag.quadSum hq t ht, ite_eq_right ht]
    ring

lemma orthogonal (t : ZMod q) :
    (∑ freq : ZMod q, ZMod.stdAddChar (freq * t)) = if t = 0 then (q : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  split <;> simp

lemma gauss (hq : 2 < q) {freq : ZMod q} (hf : freq ≠ 0) :
    (∑ u : ZMod q, ∑ v : ZMod q, ZMod.stdAddChar (freq * (u^2 + v^2))) =
      (q : ℂ) * (ZMod.χ₄ q : ℂ) := by
  have hs : (∑ t : ZMod q, ZMod.stdAddChar (freq * t)) = 0 := by
    simp_rw [mul_comm freq, orthogonal, ite_eq_right hf]
  have hcount (t : ZMod q) : (∑ u : ZMod q, ∑ v : ZMod q,
      if u^2 + v^2 = t then (1 : ℂ) else 0) =
      (q : ℂ) - ZMod.χ₄ q + (if t = 0 then q * (ZMod.χ₄ q : ℂ) else 0) := by
    have ht := congrArg (Int.cast : ℤ → ℂ) (circle_size hq t)
    push_cast at ht
    exact ht
  calc
    _ = ∑ t : ZMod q, (∑ u : ZMod q, ∑ v : ZMod q,
        if u^2 + v^2 = t then (1 : ℂ) else 0) * ZMod.stdAddChar (freq * t) := by
      simp only [sum_mul, ite_mul, one_mul, zero_mul]
      symm
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      simp
    _ = _ := by
      simp only [hcount, add_mul, sum_add_distrib, ← mul_sum, hs, mul_zero, zero_add,
        ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, AddChar.map_zero_eq_one, mul_one]

def kernel (u v : ZMod q) : ℂ := (if u^2 + v^2 = 1 then 1 else 0) - (q : ℂ)⁻¹

def transform (first second : ZMod q) := ∑ u : ZMod q, ∑ v : ZMod q,
  kernel u v * ZMod.stdAddChar (first * u + second * v)

lemma kernel_sum (u v : ZMod q) : (q : ℂ) * kernel u v =
    ∑ freq : ZMod q, if IsUnit freq then ZMod.stdAddChar (freq * (u^2 + v^2 - 1)) else 0 := by
  have he (freq : ZMod q) : (if IsUnit freq then ZMod.stdAddChar (freq * (u^2 + v^2 - 1)) else 0) =
      ZMod.stdAddChar (freq * (u^2 + v^2 - 1)) - (if freq = 0 then 1 else 0) := by
    by_cases hf : freq = 0 <;> simp [hf, isUnit_iff_ne_zero]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [he, sum_sub_distrib, orthogonal, sub_eq_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [kernel, mul_sub, mul_inv_cancel₀ hq0, mul_ite, mul_one, mul_zero]

lemma complete (hq : 2 < q) (first second : ZMod q) {freq : ZMod q} (hf : freq ≠ 0) :
    (∑ u : ZMod q, ∑ v : ZMod q, ZMod.stdAddChar (freq * (u^2 + v^2 - 1)) *
      ZMod.stdAddChar (first * u + second * v)) =
    (q : ℂ) * ZMod.χ₄ q * ZMod.stdAddChar
      (-1 * freq + (-(first^2 + second^2)/4) * freq⁻¹) := by
  have htwo : (2 : ZMod q) ≠ 0 := by
    exact_mod_cast (show (↑(2 : ℕ) : ZMod q) ≠ 0 from
      mt (ZMod.natCast_eq_zero_iff 2 q).mp (Nat.not_dvd_of_pos_of_lt (by decide) hq))
  have hfour : (4 : ZMod q) ≠ 0 := by rw [show (4 : ZMod q) = 2^2 by ring]; positivity
  let shift := fun a : ZMod q => Equiv.addRight (a/(2*freq))
  have he (u v : ZMod q) : freq * (u^2 + v^2 - 1) + (first * u + second * v) =
      freq * ((shift first u)^2 + (shift second v)^2) +
      (-1 * freq + (-(first^2 + second^2)/4) * freq⁻¹) := by
    simp only [shift, Equiv.coe_addRight]
    field_simp
    ring
  rw [← gauss hq hf]
  simp only [sum_mul, ← AddChar.map_add_eq_mul, he]
  rw [Equiv.sum_comp (shift first) (fun u => ∑ v : ZMod q, ZMod.stdAddChar
    (freq * (u^2 + (shift second v)^2) + (-1 * freq + (-(first^2 + second^2)/4) * freq⁻¹)))]
  exact sum_congr rfl fun u _ => Equiv.sum_comp (shift second) (fun v => ZMod.stdAddChar
    (freq * (u^2 + v^2) + (-1 * freq + (-(first^2 + second^2)/4) * freq⁻¹)))

set_option maxHeartbeats 800000 in
theorem transform_bound (hq : 2 < q) (first second : ZMod q) :
    ‖transform first second‖ ≤ 2 * Real.sqrt (q : ℝ) := by
  let arg := -(first^2 + second^2)/4
  let num := (arg.val : ℤ)
  have hn : (num : ZMod q) = arg := by simp [num]
  have he : transform first second = (ZMod.χ₄ q : ℂ) * completeKloosterman q ((-1 : ℤ) : ZMod q) num := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : ℂ) ≠ 0)
    rw [transform, completeKloosterman_eq, ← mul_assoc]
    simp only [mul_sum, ← mul_assoc, kernel_sum, sum_mul, ite_mul, zero_mul]
    conv_lhs => arg 2; ext; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun freq _ => ?_
    by_cases hf : IsUnit freq
    · simp only [ite_eq_left hf, Int.cast_neg, Int.cast_one, hn]
      exact complete hq first second (isUnit_iff_ne_zero.mp hf)
    · simp only [ite_eq_right hf, sum_const_zero, mul_zero]
  have hchi : ‖(ZMod.χ₄ q : ℂ)‖ ≤ 1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> norm_num
  have hprim : ¬ (q : ℤ) ∣ -1 := by
    rw [Int.dvd_neg]
    exact_mod_cast (show ¬ q ∣ 1 from fun hd => (Fact.out : q.Prime).ne_one (Nat.dvd_one.mp hd))
  rw [he, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hchi).trans
    (completeKloosterman_prime_primitive_weil q (-1) num (.inl hprim))

end

end Conjectures.Goldbach.Anon12Artin_aux.Circle
