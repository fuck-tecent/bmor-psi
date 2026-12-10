import Mathlib

open Finset

theorem Conjectures.Goldbach.AlpogeWangZeroModeGcdDiagonalization : (by
  classical
  exact
    ∀ (N : ℕ) (f : ℤ) (c z : ℕ → ℂ),
      (∀ g ∈ Finset.Icc 1 N, (∑ q ∈ g.divisors, c q) =
        if (g : ℤ) ∣ f then (g : ℂ) else 0) →
      (∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N,
        (if (Nat.gcd d₁ d₂ : ℤ) ∣ f then (Nat.gcd d₁ d₂ : ℂ) else 0) *
          z d₁ * star (z d₂)) =
        ∑ q ∈ Finset.Icc 1 N,
          c q * (∑ d ∈ (Finset.Icc 1 N).filter (q ∣ ·), z d) *
            star (∑ d ∈ (Finset.Icc 1 N).filter (q ∣ ·), z d)) := by
  classical
  intro N f c z hc
  let S := Icc 1 N
  let T (q d : ℕ) := if q ∣ d then z d else 0
  have pair (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) :
      (if (i.gcd j : ℤ) ∣ f then (i.gcd j : ℂ) else 0) * z i * star (z j) =
        ∑ q ∈ S, c q * T q i * star (T q j) := by
    obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
    obtain ⟨hj₁,_⟩ := mem_Icc.mp hj
    have hp : 0 < i.gcd j := Nat.gcd_pos_of_pos_left j hi₁
    have hu : i.gcd j ≤ N := (Nat.le_of_dvd hi₁ (Nat.gcd_dvd_left i j)).trans hi₂
    have hd : (i.gcd j).divisors = S.filter (fun q => q ∣ i ∧ q ∣ j) := by
      ext q
      simp only [Nat.mem_divisors, mem_filter, S, mem_Icc]
      constructor
      · rintro ⟨h,_⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h hp, (Nat.le_of_dvd hp h).trans hu⟩,
          dvd_trans h (Nat.gcd_dvd_left _ _), dvd_trans h (Nat.gcd_dvd_right _ _)⟩
      · rintro ⟨_,h₁,h₂⟩
        exact ⟨Nat.dvd_gcd h₁ h₂, hp.ne'⟩
    rw [← hc (i.gcd j) (mem_Icc.mpr ⟨hp,hu⟩), hd, sum_mul, sum_mul, sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases hiq : q ∣ i <;> by_cases hjq : q ∣ j <;> simp [T, hiq, hjq]
  change (∑ i ∈ S, ∑ j ∈ S, _) = ∑ q ∈ S, _
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ q ∈ S, c q * T q i * star (T q j) := by
      apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj; exact pair i hi j hj
    _ = ∑ q ∈ S, ∑ i ∈ S, ∑ j ∈ S, c q * T q i * star (T q j) := by
      conv_lhs => enter [2,i]; rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl; intro q _
      simp only [sum_filter, ← mul_sum, star_sum, T, S]
      rw [← sum_mul, ← mul_sum]
