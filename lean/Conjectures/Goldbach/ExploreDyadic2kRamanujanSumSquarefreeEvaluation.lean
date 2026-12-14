import Mathlib
import Conjectures.Goldbach.RamanujanCoprimeMoebius

/-! The verified `Conjectures.Goldbach.RamanujanCoprimeMoebius` gives `c_q(h) = μ(q)` for every
`h` coprime to `q`; here `h = 2^k` and `q` is odd. -/

theorem Conjectures.Goldbach.ExploreDyadic2kRamanujanSumSquarefreeEvaluation : (letI := Classical.propDecidable;
∀ (q k : ℕ), 1 ≤ q → ¬ (2 ∣ q) → Squarefree q → 1 ≤ k →
  (∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((a * (2 ^ k) : ℕ) : ℝ) : ℂ) / (q : ℂ))) =
  ((ArithmeticFunction.moebius q : ℤ) : ℂ)) := by
  intro q k hq h2 _ _
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · have hq' : q = 1 := by omega
    subst hq'
    refine (Finset.sum_eq_single_of_mem 1 ?_ ?_).trans ?_
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, le_rfl⟩, Nat.coprime_one_right 1⟩
    · intro b hb hne
      simp only [Finset.mem_filter, Finset.mem_Icc] at hb
      exact absurd (by omega) hne
    rw [ArithmeticFunction.moebius_apply_one, Int.cast_one]
    apply Complex.exp_eq_one_iff.mpr
    exact ⟨((2 ^ k : ℕ) : ℤ), by push_cast; ring⟩
  · have hcop : Nat.Coprime (2 ^ k) q :=
      Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2)
    have h := Conjectures.Goldbach.RamanujanCoprimeMoebius q (2 ^ k) hq hcop
    beta_reduce at h
    rw [← h]
    refine Finset.sum_congr ?_ fun a _ => ?_
    · ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, haq⟩, hc⟩
        refine ⟨lt_of_le_of_ne haq ?_, hc⟩
        rintro rfl
        rw [Nat.coprime_self] at hc
        omega
      · rintro ⟨hlt, hc⟩
        refine ⟨⟨?_, hlt.le⟩, hc⟩
        rcases Nat.eq_zero_or_pos a with h0 | h0
        · subst h0
          rw [Nat.coprime_zero_left] at hc
          omega
        · exact h0
    · congr 1
      push_cast
      ring
