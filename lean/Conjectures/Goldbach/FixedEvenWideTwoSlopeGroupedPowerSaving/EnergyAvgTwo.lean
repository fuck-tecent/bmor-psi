import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.EnergyTwo

/-! Average the two-term congruence by counting the divisors of each
nonzero cleared difference. Equal rational sums are counted separately. -/

open Finset
namespace Slope

private theorem two_size {X : ℝ} (hX : 2 ≤ X) {U : Finset ℕ}
    (hu : ∀ u ∈ U, 0 < u ∧ (u : ℝ) ≤ 2 * X^10923)
    {z : Fin 2 → ℕ} (hz : z ∈ vec 2 U) :
    (num z : ℝ) ≤ X^10925 ∧ (den z : ℝ) ≤ X^21848 := by
  have h0 : 0 ≤ X := by linarith
  have hv (i : Fin 2) : (z i : ℝ) ≤ X^10924 := by
    apply (hu _ (Fintype.mem_piFinset.mp hz i)).2.trans
    rw [show 10924 = 1 + 10923 by rfl, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_right hX (pow_nonneg h0 _)
  constructor
  · unfold num
    rw [Fin.sum_univ_two,
      show (univ : Finset (Fin 2)).erase 0 = {1} by decide,
      show (univ : Finset (Fin 2)).erase 1 = {0} by decide,
      prod_singleton, prod_singleton, Nat.cast_add,
      show 10925 = 1 + 10924 by rfl, pow_add, pow_one]
    refine (add_le_add (hv 1) (hv 0)).trans ?_
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right hX (pow_nonneg h0 _)
  · rw [den, Fin.prod_univ_two, Nat.cast_mul,
      show 21848 = 10924 + 10924 by rfl, pow_add]
    exact mul_le_mul (hv 0) (hv 1) (Nat.cast_nonneg _) (pow_nonneg h0 _)

private theorem two_cleared_size {X : ℝ} (hX : 2 ≤ X) {U : Finset ℕ}
    (hu : ∀ u ∈ U, 0 < u ∧ (u : ℝ) ≤ 2 * X^10923)
    {z w : Fin 2 → ℕ} (hz : z ∈ vec 2 U) (hw : w ∈ vec 2 U)
    {c : ℤ} (hc : |(c : ℝ)| ≤ X^80000) :
    ((c * diff z w).natAbs : ℝ) ≤ X^200000 := by
  have h0 : 0 ≤ X := by linarith
  have hA := two_size hX hu hz
  have hB := two_size hX hu hw
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul, diff,
    Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast]
  have hdiff : |(num z : ℝ) * den w - (num w : ℝ) * den z| ≤ X^10925 * X^21848 := by
    apply abs_sub_le_iff.mpr
    constructor
    · exact (sub_le_self _ (by positivity)).trans
        (mul_le_mul hA.1 hB.2 (Nat.cast_nonneg _) (pow_nonneg h0 _))
    · exact (sub_le_self _ (by positivity)).trans
        (mul_le_mul hB.1 hA.2 (Nat.cast_nonneg _) (pow_nonneg h0 _))
  apply (mul_le_mul hc hdiff (abs_nonneg _) (pow_nonneg h0 _)).trans
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by decide)

private theorem two_moduli {X : ℝ} (hX : 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ X^200000 → (m.divisors.card : ℝ) ≤ X)
    {Y U : Finset ℕ} (hy : ∀ y ∈ Y, 0 < y)
    (hu : ∀ u ∈ U, 0 < u ∧ (u : ℝ) ≤ 2 * X^10923)
    {z w : Fin 2 → ℕ} (hz : z ∈ vec 2 U) (hw : w ∈ vec 2 U)
    {c : ℤ} (hc : c ≠ 0 ∧ |(c : ℝ)| ≤ X^80000) :
    (∑ y ∈ Y, if (y : ℤ) ∣ c * diff z w then (1 : ℝ) else 0) ≤
      (Y.card : ℝ) * (if diff z w = 0 then 1 else 0) + X := by
  by_cases he : diff z w = 0
  · simp [he]; linarith
  have hm := Int.natAbs_pos.mpr (mul_ne_zero hc.1 he)
  simp only [he, ↓reduceIte, mul_zero, zero_add, sum_boole]
  apply le_trans _ (hτ _ hm (two_cleared_size hX hu hz hw hc.2))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y h
  obtain ⟨hy', hd⟩ := mem_filter.mp h
  have heq : (y : ℤ).natAbs = y :=
    Int.ofNat_inj.mp (Int.natAbs_of_nonneg (by exact_mod_cast (hy _ hy').le))
  exact Nat.mem_divisors.mpr ⟨heq ▸ Int.natAbs_dvd_natAbs.mpr hd, hm.ne'⟩

private theorem two_moduli_sum {X : ℝ} (hX : 1000000 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ X^200000 → (m.divisors.card : ℝ) ≤ X)
    {Y U : Finset ℕ} (hy : ∀ y ∈ Y, 0 < y) (hY : (Y.card : ℝ) ≤ 2 * X^20000)
    (hu : ∀ u ∈ U, 0 < u ∧ (u : ℝ) ≤ 2 * X^10923)
    (hU : (U.card : ℝ) ≤ 2 * X^10923)
    {c : ℤ} (hc : c ≠ 0 ∧ |(c : ℝ)| ≤ X^80000) :
    (∑ y ∈ Y, hits 2 U y c) ≤ X^43695 := by
  have h0 : 0 ≤ X := by linarith
  have h1 : 1 ≤ X := by linarith
  have h2 : 2 ≤ X := by linarith
  have hV : (vec 2 U).card = U.card^2 := by simp [vec, Fintype.card_piFinset]
  unfold hits
  rw [sum_comm]
  calc
    _ ≤ ∑ z ∈ vec 2 U, ∑ w ∈ vec 2 U,
        ((Y.card : ℝ) * (if diff z w = 0 then 1 else 0) + X) := by
      refine sum_le_sum fun z hz => ?_
      rw [sum_comm]
      exact sum_le_sum fun w hw => two_moduli h2 hτ hy hu hz hw hc
    _ = (Y.card : ℝ) * exactCount 2 U + (U.card : ℝ)^4 * X := by
      simp only [sum_add_distrib, ← mul_sum, exactCount, sum_const, nsmul_eq_mul,
        hV, Nat.cast_pow]
      ring
    _ ≤ X^43694 + X^43694 := by
      apply add_le_add
      · have hY' : (Y.card : ℝ) ≤ X^20001 := by
          rw [show 20001 = 1 + 20000 by rfl, pow_add, pow_one]
          exact hY.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg h0 _))
        calc
          _ ≤ (Y.card : ℝ) * X^21849 :=
            mul_le_mul_of_nonneg_left (exact_two h2 hτ U hu hU) (Nat.cast_nonneg _)
          _ ≤ X^20001 * X^21849 := mul_le_mul_of_nonneg_right hY' (pow_nonneg h0 _)
          _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ h1 (by decide)
      · calc
          _ ≤ (2 * X^10923)^4 * X :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hU _) h0
          _ = (2:ℝ)^4 * X^43693 := by
            rw [mul_pow, ← pow_mul, mul_assoc, ← pow_succ]
          _ ≤ _ := by
            rw [show 43694 = 1 + 43693 by rfl, pow_add, pow_one]
            exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h0 _)
    _ ≤ _ := by
      rw [← two_mul, show 43695 = 1 + 43694 by rfl, pow_add, pow_one]
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg h0 _)

theorem avg_hits_two {X : ℝ} (hX : 1000000 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ X^200000 → (m.divisors.card:ℝ) ≤ X)
    (Y S U : Finset ℕ)
    (hy : ∀ y ∈ Y, 0 < y) (hY : (Y.card:ℝ) ≤ 2*X^20000)
    (hS : (S.card:ℝ) ≤ 2*X^10080)
    (hu : ∀ u ∈ U, 0 < u ∧ (u:ℝ) ≤ 2*X^10923)
    (hU : (U.card:ℝ) ≤ 2*X^10923)
    (c : ℕ → ℕ → ℤ)
    (hc : ∀ s ∈ S, ∀ r ∈ S.erase s, c s r ≠ 0 ∧ |(c s r:ℝ)| ≤ X^80000) :
    (∑ y ∈ Y, ∑ s ∈ S, ∑ r ∈ S.erase s, hits 2 U y (c s r)) ≤ X^63857 := by
  have h0 : 0 ≤ X := by linarith
  have hS' : (S.card:ℝ) ≤ X^10081 := by
    rw [show 10081 = 1 + 10080 by rfl, pow_add, pow_one]
    exact hS.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h0 _))
  rw [sum_comm]
  calc
    _ ≤ ∑ _s ∈ S, X^53776 := by
      refine sum_le_sum fun s hs => ?_
      rw [sum_comm]
      calc
        _ ≤ ∑ _r ∈ S.erase s, X^43695 :=
          sum_le_sum fun r hr => two_moduli_sum hX hτ hy hY hu hU (hc s hs r hr)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, show 53776 = 10081 + 43695 by rfl, pow_add]
          exact mul_le_mul_of_nonneg_right
            ((Nat.cast_le.mpr card_erase_le).trans hS') (pow_nonneg h0 _)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, show 63857 = 10081 + 53776 by rfl, pow_add]
      exact mul_le_mul_of_nonneg_right hS' (pow_nonneg h0 _)

end Slope
