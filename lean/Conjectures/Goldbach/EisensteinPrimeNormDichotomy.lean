import Mathlib

namespace EisensteinPrimeNormDichotomy

abbrev QA : Type := QuadraticAlgebra ℤ (-1) 1

lemma norm_four (z : QA) : 4 * QuadraticAlgebra.norm z
    = (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 := by
  simp [QuadraticAlgebra.norm_def]
  ring

lemma norm_eq_zero_imp (z : QA) (h0 : QuadraticAlgebra.norm z = 0) : z = 0 := by
  have h4 := norm_four z
  rw [h0] at h4
  have h1 : 2 * z.re + z.im = 0 := by
    nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
  have h2 : z.im = 0 := by
    nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
  have h3 : z.re = 0 := by omega
  ext <;> simp [h2, h3]

lemma my_norm_nonneg (z : QA) : 0 ≤ QuadraticAlgebra.norm z := by
  have h4 := norm_four z
  nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

end EisensteinPrimeNormDichotomy

theorem Conjectures.Goldbach.EisensteinPrimeNormDichotomy : (by
    classical
    exact ∀ z : QuadraticAlgebra ℤ (-1) 1, Prime z →
      (QuadraticAlgebra.norm z).natAbs.Prime ∨
        ∃ p : ℕ, p.Prime ∧ QuadraticAlgebra.norm z = (p : ℤ) ^ 2) := by
  intro z hz
  have hnn : 0 ≤ QuadraticAlgebra.norm z := EisensteinPrimeNormDichotomy.my_norm_nonneg z
  have hne : QuadraticAlgebra.norm z ≠ 0 := by
    intro h0
    exact hz.ne_zero (EisensteinPrimeNormDichotomy.norm_eq_zero_imp z h0)
  have hpos : 0 < QuadraticAlgebra.norm z := by omega
  have hone : QuadraticAlgebra.norm z ≠ 1 := by
    intro h1
    exact hz.not_isUnit
      (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by rw [h1]; exact isUnit_one))
  have hge : (2 : ℤ) ≤ QuadraticAlgebra.norm z := by omega
  set n : ℕ := (QuadraticAlgebra.norm z).natAbs with hn
  have hnc : (n : ℤ) = QuadraticAlgebra.norm z := by
    rw [hn]
    rw [Int.natAbs_of_nonneg hnn]
  have hn2 : 2 ≤ n := by
    have : (2 : ℤ) ≤ (n : ℤ) := by rw [hnc]; exact hge
    omega
  have hstar : ((QuadraticAlgebra.norm z : ℤ) : QuadraticAlgebra ℤ (-1) 1) = z * star z := by
    have h := QuadraticAlgebra.algebraMap_norm_eq_mul_star (a := (-1 : ℤ)) (b := 1) z
    simpa using h
  have hdvd : z ∣ (n : QuadraticAlgebra ℤ (-1) 1) := by
    refine ⟨star z, ?_⟩
    have h : ((n : ℤ) : QuadraticAlgebra ℤ (-1) 1) = z * star z := by
      rw [hnc]
      exact hstar
    rw [← Int.cast_natCast]
    exact h
  have key : ∀ m : ℕ, 1 < m → z ∣ (m : QuadraticAlgebra ℤ (-1) 1) →
      ∃ p : ℕ, p.Prime ∧ z ∣ (p : QuadraticAlgebra ℤ (-1) 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm1 hd
      by_cases hpm : m.Prime
      · exact ⟨m, hpm, hd⟩
      · obtain ⟨a, hadvd, ha2, ham⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hpm
        obtain ⟨b, hb⟩ := hadvd
        have hb2 : 2 ≤ b := by rw [hb] at ham; nlinarith
        have hbm : b < m := by rw [hb]; nlinarith
        have hcast : ((m : ℕ) : QuadraticAlgebra ℤ (-1) 1)
            = (a : QuadraticAlgebra ℤ (-1) 1) * (b : QuadraticAlgebra ℤ (-1) 1) := by
          rw [hb]
          push_cast
          ring
        rw [hcast] at hd
        rcases hz.dvd_mul.mp hd with h | h
        · exact ih a ham (by omega) h
        · exact ih b hbm hb2 h
  obtain ⟨p, hp, hpdvd⟩ := key n hn2 hdvd
  have hnorm_p : QuadraticAlgebra.norm ((p : ℕ) : QuadraticAlgebra ℤ (-1) 1) = (p : ℤ) ^ 2 := by
    simpa using QuadraticAlgebra.norm_natCast (R := ℤ) (a := (-1 : ℤ)) (b := 1) p
  have hnd : QuadraticAlgebra.norm z ∣ (p : ℤ) ^ 2 := by
    obtain ⟨w, hw⟩ := hpdvd
    refine ⟨QuadraticAlgebra.norm w, ?_⟩
    calc (p : ℤ) ^ 2 = QuadraticAlgebra.norm ((p : ℕ) : QuadraticAlgebra ℤ (-1) 1) := by
            rw [hnorm_p]
      _ = QuadraticAlgebra.norm (z * w) := by rw [hw]
      _ = QuadraticAlgebra.norm z * QuadraticAlgebra.norm w := map_mul _ _ _
  have hnat : n ∣ p ^ 2 := by
    have h := hnd
    rw [← hnc] at h
    exact_mod_cast h
  obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hp).mp hnat
  have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk3 with h0 | h1 | h2
  · rw [h0, pow_zero] at hk
    omega
  · left
    rw [h1, pow_one] at hk
    rw [hk]
    exact hp
  · right
    refine ⟨p, hp, ?_⟩
    rw [h2] at hk
    rw [← hnc, hk, Nat.cast_pow]
