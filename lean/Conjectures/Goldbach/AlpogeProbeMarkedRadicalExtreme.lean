import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeMarkedRadicalExtreme : (by
  classical
  exact
    let R : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
    ∀ a b : ℕ, 0 < a → 0 < b → 4*R (a*b) = (a+b)^2 → a = 1 ∧ b = 1) := by
  classical
  intro R a b ha hb h
  have hdvd : R (a * b) ∣ a * b := by
    have hR : R (a * b) = ∏ p ∈ (a * b).primeFactors, p := rfl
    rw [hR]
    exact Nat.prod_primeFactors_dvd (a * b)
  have hdvd4 : (a + b) ^ 2 ∣ 4 * (a * b) := by
    rw [← h]
    exact mul_dvd_mul_left 4 hdvd
  have hle : (a + b) ^ 2 ≤ 4 * (a * b) := Nat.le_of_dvd (by positivity) hdvd4
  have hab : a = b := by nlinarith [hle]
  subst hab
  have hp2 : (a + a) ^ 2 = 4 * a ^ 2 := by ring
  have hR2 : R (a * a) = R a := by
    show (∏ p ∈ (a * a).primeFactors, p) = ∏ p ∈ a.primeFactors, p
    rw [Nat.primeFactors_mul (ne_of_gt ha) (ne_of_gt ha), Finset.union_self]
  have hval : R a = a ^ 2 := by
    have h4 : 4 * R (a * a) = 4 * a ^ 2 := by
      rw [h, hp2]
    rw [hR2] at h4
    nlinarith
  have hleR : R a ∣ a := by
    have hR : R a = ∏ p ∈ a.primeFactors, p := rfl
    rw [hR]
    exact Nat.prod_primeFactors_dvd a
  have hleR' : R a ≤ a := Nat.le_of_dvd ha hleR
  have hsq : a ^ 2 ≤ a := by
    rw [← hval]
    exact hleR'
  have ha1 : a = 1 := by nlinarith
  exact ⟨ha1, ha1⟩
