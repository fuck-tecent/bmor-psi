import Mathlib

theorem Conjectures.EhMomentFrontier.EhMuFirst : (by
  classical
  exact ∀ M m : ℕ, M < m → m ≤ 2*M →
    (∑ d ∈ m.divisors, if M < d then (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d else 0) =
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) m) := by
  intro M m hM hm
  have h0 : m ≠ 0 := by omega
  rw [Finset.sum_eq_single_of_mem m (Nat.mem_divisors.mpr ⟨dvd_refl m,h0⟩), if_pos hM]
  intro d hd hne
  apply if_neg
  intro hdM
  obtain ⟨k, hk⟩ := (Nat.mem_divisors.mp hd).1
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp [hk] at h0
  have hk1 : k ≠ 1 := by
    rintro rfl
    simp [hk] at hne
  have hdk := Nat.mul_le_mul_left d (show 2 ≤ k by omega)
  omega
