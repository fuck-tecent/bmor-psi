import Mathlib

/-! 81 never occurs in OEIS A110566 via 3-adic valuations of harmonic numbers.
Adapted from the Left to Solve proof of OeisA110566.conjecture (Apache-2.0). -/

private def R (n : ℕ) : ℚ := harmonic n - harmonic (n / 3) / 3

private lemma rem (n : ℕ) : 0 ≤ padicValRat 3 (R n) := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    unfold R
    by_cases hd : 3 ∣ n + 1
    · rw [show (n + 1) / 3 = n / 3 + 1 by omega, harmonic_succ, harmonic_succ]
      have hn : (n + 1 : ℚ) = 3 * ((n / 3 : ℕ) + 1 : ℚ) := by exact_mod_cast (by omega : n + 1 = 3 * (n / 3 + 1))
      convert ih using 1; unfold R; congr 1; push_cast; rw [hn, mul_inv_rev]; ring
    · rw [show (n + 1) / 3 = n / 3 by omega, harmonic_succ, add_sub_right_comm]
      by_cases hz : R n + ((n + 1 : ℕ) : ℚ)⁻¹ = 0
      · simp [R] at hz; simp [hz]
      · refine (le_min ih ?_).trans (padicValRat.min_le_padicValRat_add hz)
        rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd]; simp

private lemma bnd (n : ℕ) (hn : 27 ≤ n) : padicValRat 3 (harmonic n) + Nat.log 3 n ≤ 3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h81 : n < 81
    · interval_cases n <;>
        simp only [padicValRat_def, padicValInt, ← Nat.padicValNat_def] <;>
        decide +kernel
    have prev := ih (n / 3) (by omega) (by omega)
    have : 3 ≤ Nat.log 3 (n / 3) := Nat.le_log_of_pow_le (by decide) (by omega)
    have q0 := (harmonic_pos (by omega : n / 3 ≠ 0)).ne'
    have hv : padicValRat 3 (harmonic (n / 3) / 3) = padicValRat 3 (harmonic (n / 3)) - 1 := by
      rw [padicValRat.div q0 (by norm_num), show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.self (p := 3) (by norm_num)]
    have he : harmonic n = harmonic (n / 3) / 3 + R n := by unfold R; ring
    have := rem n
    have : padicValRat 3 (harmonic n) = padicValRat 3 (harmonic (n / 3)) - 1 := by
      rw [he]; by_cases hz : R n = 0
      · simpa [hz] using hv
      · rw [padicValRat.add_eq_of_lt (he ▸ (harmonic_pos (by omega : n ≠ 0)).ne')
          (div_ne_zero q0 (by norm_num)) hz (by omega), hv]
    have := Nat.log_div_base 3 n; omega


theorem Conjectures.Cuts.Refutecdc72a083b926f3519594982 : ¬ (by
  classical
  exact
    let a (n : ℕ) : ℕ :=
      (Finset.Icc 1 n).lcm id / (harmonic n).den
    ∀ m : ℕ, Odd m → ∃ n > 0, a n = m) := by
  intro all
  dsimp only at all
  obtain ⟨n, _, eq⟩ := all 81 (by decide)
  have dvd : (harmonic n).den ∣ (Finset.Icc 1 n).lcm id := by
    rw [harmonic_eq_sum_Icc]
    refine (Finset.Rat.den_sum_dvd_lcm_den _ _).trans (Finset.lcm_dvd fun k hk => ?_)
    rw [Rat.inv_natCast_den_of_pos (Finset.mem_Icc.mp hk).1]
    exact Finset.dvd_lcm (f := id) hk
  have vL : padicValNat 3 ((Finset.Icc 1 n).lcm id) = Nat.log 3 n := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_three]
    exact Nat.factorization_lcmUpto n Nat.prime_three
  have hdiv : padicValNat 3 ((Finset.Icc 1 n).lcm id / (harmonic n).den) =
      padicValNat 3 ((Finset.Icc 1 n).lcm id) - padicValNat 3 ((harmonic n).den) := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_div_of_dvd dvd]
  have val := congrArg (padicValNat 3) eq
  rw [hdiv, vL, show padicValNat 3 81 = 4 by decide +kernel] at val
  by_cases sm : n < 27
  · have := Nat.log_mono_right (b := 3) (by omega : n ≤ 26)
    have : Nat.log 3 26 = 2 := by decide
    omega
  · have h := bnd n (by omega)
    rw [padicValRat_def, padicValInt, ← Nat.padicValNat_def, ← Nat.padicValNat_def] at h
    have hnum : (0 : ℤ) ≤ (padicValNat 3 (harmonic n).num.natAbs : ℤ) := by positivity
    omega
