import Mathlib

theorem Conjectures.TwinPrimes.SingleSurvivingDivisorAndUniformGeometricRemainder : (by
  classical
  exact
    ∀ (f e D J : ℕ) (p z E : ℝ) (h : ℕ → ℝ), 1 < f → 0 < e → e ≤ D → D < e*f.minFac →
      h 1 = 0 → 0 ≤ p → p ≤ 151/1000 → 1 ≤ z → 0 ≤ E → E ≤ 165/1000 →
      let A := ∑ a ∈ f.divisors, if a*e ≤ D then
        (ArithmeticFunction.moebius a : ℝ) * (1-(E + h a)/(z-p)) else 0
      let T := 1 - E * ∑ j ∈ Finset.range J, p^j / z^(j+1)
      T - A = E/(z-p)*(p/z)^J ∧ |T - A| ≤ (151/1000:ℝ)^J) := by
  classical
  intro f e D J p z E h hf _ he hD h1 hp hp' hz hE hE' A T
  have hz0 : 0 < z := by linarith
  have hd : 0 < z - p := by linarith
  have ha : A = 1 - E / (z-p) := by
    unfold A
    rw [Finset.sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr (by omega))]
    · simp [he, h1]
    · intro a hmem hne
      have ha := Nat.pos_of_mem_divisors hmem
      have hmin := Nat.minFac_le_of_dvd (by omega : 2 ≤ a) (Nat.dvd_of_mem_divisors hmem)
      have ht := hD.trans_le (Nat.mul_le_mul_left e hmin)
      rw [mul_comm e] at ht
      exact ite_eq_right (not_le.mpr ht)
  have hg : (∑ j ∈ Finset.range J, p^j / z^(j+1)) * (z-p) = 1 - (p/z)^J := by
    rw [← geom_sum_mul_neg, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow, pow_succ]
    field_simp
  have ht : T - A = E/(z-p)*(p/z)^J := by
    unfold T
    rw [ha]
    field_simp
    linear_combination -E * hg
  refine ⟨ht, ?_⟩
  rw [ht, abs_of_nonneg (by positivity)]
  have hratio : p/z ≤ 151/1000 := (div_le_self hp hz).trans hp'
  have hcoef : E/(z-p) ≤ 1 := (div_le_one hd).mpr (by linarith)
  exact (mul_le_of_le_one_left (by positivity) hcoef).trans
    (pow_le_pow_left₀ (by positivity) hratio J)
