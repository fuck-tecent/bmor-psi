import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.Elements

/-! Counting two-term reciprocal sums by a divisor of the squared denominator. -/

open Finset
namespace Slope

private theorem num_two (w : Fin 2 → ℕ) : num w = w 0 + w 1 := by
  unfold num
  rw [Fin.sum_univ_two,
    show (univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (univ : Finset (Fin 2)).erase 1 = {0} by decide,
    prod_singleton, prod_singleton, add_comm]

private theorem two_factor {a b c e : ℕ} (hb : 0 < b) (hc : 0 < c)
    (h : a * (c * e) = (c + e) * b) :
    b < a * c ∧ (a * c - b) * e = b * c ∧ (a * c - b) * (a * e - b) = b ^ 2 := by
  have hk : (a * c - b) * e = b * c := by
    rw [Nat.sub_mul, mul_assoc, h, add_mul, mul_comm b e, Nat.add_sub_cancel, mul_comm]
  have ht : b < a * c := by
    by_contra! hle
    rw [Nat.sub_eq_zero_of_le hle, zero_mul] at hk
    exact (Nat.mul_pos hb hc).ne hk
  refine ⟨ht, hk, ?_⟩
  have hh := Nat.mul_le_mul_right b ht.le
  rw [Nat.mul_sub, mul_left_comm, hk, Nat.sub_mul, show a * (b * c) = a * c * b by ring,
    Nat.sub_sub_self hh, sq]

private theorem two_fiber {U : Finset ℕ} (hu : ∀ u ∈ U, 0 < u)
    (z : Fin 2 → ℕ) (hz : z ∈ vec 2 U) :
    ((vec 2 U).filter fun w => diff z w = 0).card ≤ (den z ^ 2).divisors.card := by
  have hz' : ∀ i, z i ∈ U := Fintype.mem_piFinset.mp hz
  have ha : 0 < num z := by rw [num_two]; exact Nat.add_pos_left (hu _ (hz' 0)) _
  have hb : 0 < den z := by
    rw [den, Fin.prod_univ_two]
    exact Nat.mul_pos (hu _ (hz' 0)) (hu _ (hz' 1))
  let W := (vec 2 U).filter fun w => diff z w = 0
  let f := fun w : Fin 2 → ℕ => num z * w 0 - den z
  have prop (w : Fin 2 → ℕ) (hw : w ∈ W) :
      den z < num z * w 0 ∧ f w * w 1 = den z * w 0 ∧
      f w * (num z * w 1 - den z) = den z ^ 2 := by
    obtain ⟨hm, h⟩ := mem_filter.mp hw
    apply two_factor hb (hu _ (Fintype.mem_piFinset.mp hm 0))
    rw [diff, sub_eq_zero, num_two w, show den w = w 0 * w 1 from Fin.prod_univ_two w] at h
    exact_mod_cast h
  refine card_le_card_of_injOn f ?_ ?_
  · intro w hw
    exact Nat.mem_divisors.mpr ⟨⟨_, (prop w hw).2.2.symm⟩, by positivity⟩
  · intro w hw v hv he
    obtain ⟨hw0, hw1, _⟩ := prop w hw
    obtain ⟨hv0, hv1, _⟩ := prop v hv
    have h0 : w 0 = v 0 := by
      apply Nat.eq_of_mul_eq_mul_left ha
      unfold f at he
      omega
    have h1 : w 1 = v 1 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < f w from Nat.sub_pos_of_lt hw0)
      rw [hw1, he, hv1, h0]
    funext i
    fin_cases i
    · exact h0
    · exact h1

theorem exact_two {X : ℝ} (hX : 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ X^200000 → (m.divisors.card : ℝ) ≤ X)
    (U : Finset ℕ) (hu : ∀ u ∈ U, 0 < u ∧ (u : ℝ) ≤ 2*X^10923)
    (hc : (U.card : ℝ) ≤ 2*X^10923) : exactCount 2 U ≤ X^21849 := by
  have h1 : 1 ≤ X := by linarith
  have h0 : 0 ≤ X := by linarith
  have hx : 2 * X^10923 ≤ X^10924 := by
    rw [show 10924 = 1 + 10923 by rfl, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_right hX (pow_nonneg h0 _)
  have hcard : (vec 2 U).card = U.card ^ 2 := by
    simp [vec, Fintype.card_piFinset]
  unfold exactCount
  calc
    _ ≤ ∑ _z ∈ vec 2 U, X := by
      apply sum_le_sum
      intro z hz
      have hz' : ∀ i, z i ∈ U := Fintype.mem_piFinset.mp hz
      have hd : den z = z 0 * z 1 := Fin.prod_univ_two z
      have hden : 0 < den z := hd.symm ▸ Nat.mul_pos (hu _ (hz' 0)).1 (hu _ (hz' 1)).1
      have hupper : (den z : ℝ) ≤ X^21848 := by
        rw [hd, Nat.cast_mul, show 21848 = 10924 + 10924 by rfl, pow_add]
        exact mul_le_mul ((hu _ (hz' 0)).2.trans hx) ((hu _ (hz' 1)).2.trans hx)
          (Nat.cast_nonneg _) (pow_nonneg h0 _)
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      apply (Nat.cast_le.mpr (two_fiber (fun u h => (hu u h).1) z hz)).trans
      apply hτ _ (pow_pos hden _)
      rw [Nat.cast_pow]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hupper 2).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ h1 (by decide))
    _ ≤ X^21849 := by
      rw [sum_const, nsmul_eq_mul, hcard, Nat.cast_pow,
        show 21849 = 10924 * 2 + 1 by rfl, pow_add, pow_mul, pow_one]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hc.trans hx) 2) h0

end Slope
