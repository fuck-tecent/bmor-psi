import Mathlib

theorem Conjectures.Goldbach.AgfPolyPrimeEvalOneFloorAndCyclotomicObstruction : (by
  classical
  exact
    (∀ m : ℕ, 1 ≤ m →
      ¬ ∃ g h : Polynomial ℤ,
        g.natDegree = 2 * m + 1 ∧ h.natDegree = 2 * m + 1 ∧
        (∀ k : ℕ, k ≤ 2 * m + 1 → 1 ≤ g.coeff k ∧ 1 ≤ h.coeff k) ∧
        (Polynomial.eval 1 g).natAbs.Prime ∧ (Polynomial.eval 1 h).natAbs.Prime ∧
        g + h = Finset.sum (Finset.range (2 * m + 2)) (fun k => Polynomial.C 2 * Polynomial.X ^ k)) ∧
    (¬ ∃ g h : Polynomial ℤ,
      g.natDegree = 4 ∧ h.natDegree = 4 ∧
      (∀ k : ℕ, k ≤ 4 → 1 ≤ g.coeff k ∧ 1 ≤ h.coeff k) ∧
      Irreducible g ∧ Irreducible h ∧
      (Polynomial.eval 1 g).natAbs.Prime ∧ (Polynomial.eval 1 h).natAbs.Prime ∧
      g + h = Polynomial.C 3 * Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 3 +
              Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 3)) := by
  refine ⟨?_, ?_⟩
  · rintro m hm ⟨g, h, hg, hh, hc, hpg, hph, hsum⟩
    have hco : ∀ k, k ≤ 2 * m + 1 → g.coeff k = 1 := by
      intro k hk
      have := congrArg (fun p => p.coeff k) hsum
      simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range] at this
      rw [if_pos (by omega)] at this
      have := hc k hk
      omega
    have he : Polynomial.eval 1 g = ((2 * m + 2 : ℕ) : ℤ) := by
      rw [Polynomial.eval_eq_sum_range, hg]
      have : ∀ i ∈ Finset.range (2 * m + 1 + 1), g.coeff i * (1 : ℤ) ^ i = 1 := fun i hi => by
        rw [hco i (by simp at hi; omega)]; simp
      rw [Finset.sum_congr rfl this]
      simp
      ring
    rw [he, Int.natAbs_natCast] at hpg
    have h2 := hpg.eq_one_or_self_of_dvd 2 ⟨m + 1, by ring⟩
    omega
  · rintro ⟨g, h, hg, hh, hc, hig, hih, hpg, hph, hsum⟩
    have hk : ∀ k, g.coeff k + h.coeff k = (Polynomial.C 3 * Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 3 +
              Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C (3 : ℤ)).coeff k :=
      fun k => by rw [← Polynomial.coeff_add, hsum]
    have k0 := hk 0
    have k1 := hk 1
    have k2 := hk 2
    have k3 := hk 3
    have k4 := hk 4
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X] at k0 k1 k2 k3 k4
    have c0 := hc 0 (by norm_num)
    have c1 := hc 1 (by norm_num)
    have c2 := hc 2 (by norm_num)
    have c3 := hc 3 (by norm_num)
    have c4 := hc 4 (by norm_num)
    have form : ∀ p : Polynomial ℤ, p.natDegree = 4 → p = Polynomial.C (p.coeff 0)
        + Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 2) * Polynomial.X ^ 2
        + Polynomial.C (p.coeff 3) * Polynomial.X ^ 3 + Polynomial.C (p.coeff 4) * Polynomial.X ^ 4 := by
      intro p hp
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hp]
      simp [Finset.sum_range_succ]
    have red : ¬ Irreducible (Polynomial.C (2 : ℤ) + Polynomial.C 1 * Polynomial.X
        + Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X ^ 3
        + Polynomial.C 2 * Polynomial.X ^ 4) := by
      intro hirr
      have hf : (Polynomial.C (2 : ℤ) + Polynomial.C 1 * Polynomial.X
        + Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X ^ 3
        + Polynomial.C 2 * Polynomial.X ^ 4) = (Polynomial.X ^ 2 - Polynomial.X + 1) *
          (2 * Polynomial.X ^ 2 + 3 * Polynomial.X + 2) := by
        simp only [map_ofNat, map_one]
        ring
      rcases hirr.isUnit_or_isUnit hf with h1 | h1
      · have := h1.map (Polynomial.evalRingHom (2 : ℤ))
        simp [Int.isUnit_iff] at this
      · have := h1.map (Polynomial.evalRingHom (0 : ℤ))
        simp [Int.isUnit_iff] at this
    have hg' := form g hg
    have hh' := form h hh
    rw [hg'] at hig hpg
    rw [hh'] at hih hph
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one] at hpg hph
    have g1 : g.coeff 1 = 1 := by omega
    have g2 : g.coeff 2 = 1 := by omega
    have g3 : g.coeff 3 = 1 := by omega
    have q1 : h.coeff 1 = 1 := by omega
    have q2 : h.coeff 2 = 1 := by omega
    have q3 : h.coeff 3 = 1 := by omega
    rw [g1, g2, g3] at hig hpg
    rw [q1, q2, q3] at hih hph
    have a0 : g.coeff 0 = 1 ∨ g.coeff 0 = 2 := by omega
    have a4 : g.coeff 4 = 1 ∨ g.coeff 4 = 2 := by omega
    rcases a0 with a0 | a0 <;> rcases a4 with a4 | a4
    · have b0 : h.coeff 0 = 2 := by omega
      have b4 : h.coeff 4 = 2 := by omega
      rw [b0, b4] at hih
      exact red hih
    · rw [a0, a4] at hpg
      norm_num at hpg
    · rw [a0, a4] at hpg
      norm_num at hpg
    · rw [a0, a4] at hig
      exact red hig
