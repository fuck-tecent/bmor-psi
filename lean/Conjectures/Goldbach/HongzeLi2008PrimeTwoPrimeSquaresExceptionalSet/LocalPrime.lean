import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.Local

/-! Bounds for the prime terms of the Ramanujan approximation. -/
namespace HLi

open Finset
open scoped Classical

noncomputable section

private lemma rho_two_odd {n : ℕ} (hodd : Odd n) : rho 2 n = 0 := by
  have h : res 2 = {1} := by decide
  simp [rho, h, Nat.odd_iff.mp hodd]

private lemma rho_three_mod {n : ℕ} (h3 : n % 3 ≠ 2) : rho 3 n = 0 := by
  have h : res 3 = {1, 2} := by decide
  unfold rho
  rw [h, show (({1, 2} : Finset ℕ) ×ˢ ({1, 2} : Finset ℕ)).filter
      (fun z : ℕ × ℕ => (z.1 ^ 2 + z.2 ^ 2) % 3 = n % 3) = ∅ from ?_,
    card_empty, Nat.cast_zero]
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ hxy
  simp only [mem_filter, mem_product, mem_insert, mem_singleton] at hxy
  rcases hxy with ⟨⟨rfl | rfl, rfl | rfl⟩, he⟩ <;> exact h3 he.symm

private lemma term_at_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    term p n = (((p : ℝ) - 1) ^ 2 - p * rho p n) / ((p : ℝ) - 1) ^ 3 := by
  have hx : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hw : 0 < (p : ℝ) - 1 := sub_pos.mpr hx
  unfold term
  rw [hp.divisors, sum_insert (by simp [hp.ne_one.symm]), sum_singleton, Nat.div_one,
    Nat.div_self hp.pos, Nat.totient_one, Nat.totient_prime hp, rho_one,
    Nat.cast_sub hp.one_lt.le]
  simp only [mu, ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one,
    Nat.cast_one, Int.cast_neg, Int.cast_one]
  field_simp
  ring

private lemma ratio_abs_bound (x r : ℝ) (hx : 5 ≤ x) (hr : 0 ≤ r)
    (hr' : r ≤ 2 * (x - 1)) :
    |((x - 1) ^ 2 - x * r) / (x - 1) ^ 3| ≤ 2 / (x - 1) := by
  have hw : 0 < x - 1 := by linarith
  have hxr : x * r ≤ 3 * (x - 1) ^ 2 := by
    calc
      _ ≤ (3 / 2 * (x - 1)) * (2 * (x - 1)) :=
        mul_le_mul (by linarith) hr' hr (by positivity)
      _ = _ := by ring
  have hnum : |(x - 1) ^ 2 - x * r| ≤ 2 * (x - 1) ^ 2 := by
    rw [abs_le]
    constructor
    · linarith only [hxr]
    · linarith only [mul_nonneg (show 0 ≤ x by linarith) hr, sq_nonneg (x - 1)]
  rw [abs_div, abs_of_pos (pow_pos hw 3), div_le_div_iff₀ (pow_pos hw 3) hw]
  exact (mul_le_mul_of_nonneg_right hnum hw.le).trans_eq (by ring)

private lemma ratio_abs_close (x r : ℝ) (hx : 5 ≤ x) (hr : |r - x| ≤ 5) :
    |((x - 1) ^ 2 - x * r) / (x - 1) ^ 3| ≤ 100 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hw : 0 < x - 1 := by linarith
  have hnum : |(x - 1) ^ 2 - x * r| ≤ 7 * x := by
    rw [abs_le] at hr ⊢
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hr.2 hx0.le]
    · linarith only [mul_le_mul_of_nonneg_left hr.1 hx0.le, hx]
  rw [abs_div, abs_of_pos (pow_pos hw 3), div_le_div_iff₀ (pow_pos hw 3) (pow_pos hx0 2)]
  calc
    _ ≤ 7 * x * x ^ 2 := mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
    _ = 7 * x ^ 3 := by ring
    _ ≤ 7 * (2 * (x - 1)) ^ 3 := by gcongr; linarith
    _ ≤ 100 * (x - 1) ^ 3 := by linarith only [pow_pos hw 3]

theorem term_prime_bounds {p n : ℕ} (hp : p.Prime) (hodd : Odd n) (h3 : n % 3 ≠ 2) :
    -(1/2 : ℝ) ≤ term p n ∧ |term p n| ≤ 20 / (p : ℝ) ∧
      (¬p ∣ n → |term p n| ≤ 100 / (p : ℝ) ^ 2) := by
  rw [term_at_prime hp]
  rcases eq_or_ne p 2 with rfl | htwo
  · rw [rho_two_odd hodd]
    norm_num
  rcases eq_or_ne p 3 with rfl | hthree
  · rw [rho_three_mod h3]
    norm_num
  have h5 : 5 ≤ p := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two htwo
    have := hp.one_lt
    omega
  have hx : 5 ≤ (p : ℝ) := by exact_mod_cast h5
  have hw : 0 < (p : ℝ) - 1 := by linarith
  have hr : 0 ≤ rho p n := by unfold rho; positivity
  have hb := ratio_abs_bound _ _ hx hr (rho_prime hp n)
  refine ⟨(abs_le.mp (hb.trans ?_)).1, hb.trans ?_, fun hn =>
    ratio_abs_close _ _ hx (rho_close hp (by omega) hn)⟩
  · rw [div_le_div_iff₀ hw (by norm_num : (0:ℝ) < 2)]
    linarith
  · rw [div_le_div_iff₀ hw (show 0 < (p:ℝ) by linarith)]
    linarith

end
end HLi
