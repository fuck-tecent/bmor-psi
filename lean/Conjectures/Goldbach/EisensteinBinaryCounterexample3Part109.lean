import Conjectures.Goldbach.EisensteinPrimeNormDichotomy

private lemma eisenstein_norm_1_prime {b : ℕ} (hb : 1 ≤ b)
    (hp : Prime (⟨1, (b : ℤ)⟩ : QuadraticAlgebra ℤ (-1) 1)) :
    (1 + b + b * b).Prime := by
  have hnorm : QuadraticAlgebra.norm (⟨1, (b : ℤ)⟩ : QuadraticAlgebra ℤ (-1) 1) =
      ((1 + b + b * b : ℕ) : ℤ) := by
    simp [QuadraticAlgebra.norm_def]
  rcases Conjectures.Goldbach.EisensteinPrimeNormDichotomy _ hp with h | ⟨r, _, hr⟩
  · rw [hnorm, Int.natAbs_natCast] at h
    exact h
  · exfalso
    have hsq : 1 + b + b * b = r * r := by
      rw [hnorm] at hr
      have hr' : ((1 + b + b * b : ℕ) : ℤ) = ((r * r : ℕ) : ℤ) := by
        simpa [sq] using hr
      exact_mod_cast hr'
    have h1 : b < r := by nlinarith
    have h2 : r < b + 1 := by nlinarith
    omega

private lemma eisenstein_norm_2_prime {d : ℕ} (hd : 1 ≤ d)
    (hp : Prime (⟨2, (d : ℤ)⟩ : QuadraticAlgebra ℤ (-1) 1)) :
    (4 + 2 * d + d * d).Prime := by
  have hnorm : QuadraticAlgebra.norm (⟨2, (d : ℤ)⟩ : QuadraticAlgebra ℤ (-1) 1) =
      ((4 + 2 * d + d * d : ℕ) : ℤ) := by
    simp [QuadraticAlgebra.norm_def]
  rcases Conjectures.Goldbach.EisensteinPrimeNormDichotomy _ hp with h | ⟨r, _, hr⟩
  · rw [hnorm, Int.natAbs_natCast] at h
    exact h
  · exfalso
    have hsq : 4 + 2 * d + d * d = r * r := by
      rw [hnorm] at hr
      have hr' : ((4 + 2 * d + d * d : ℕ) : ℤ) = ((r * r : ℕ) : ℤ) := by
        simpa [sq] using hr
      exact_mod_cast hr'
    have h1 : d + 1 < r := by nlinarith
    have h2 : r < d + 2 := by nlinarith
    omega

private def wits109 : Array (Bool × ℕ) := #[(true, 2), (true, 3), (true, 2), (false, 3), (true, 2), (true, 31), (false, 3), (true, 3), (false, 7), (false, 3), (false, 7), (true, 13), (false, 3), (true, 3), (true, 2), (false, 3), (true, 2), (false, 7), (false, 3), (true, 3), (true, 2), (false, 3), (false, 7), (true, 7), (false, 3), (false, 19), (true, 2), (false, 3), (false, 13), (false, 7), (false, 3), (false, 7), (true, 2), (false, 3), (false, 13), (false, 31), (false, 3), (true, 3), (false, 7), (false, 3), (true, 2), (false, 13), (false, 3), (false, 7), (false, 19), (false, 3), (false, 37), (false, 13), (false, 3), (true, 3), (false, 7), (false, 3), (false, 7), (true, 43), (false, 3), (false, 31), (true, 2), (false, 3), (true, 2), (false, 7), (false, 3), (true, 3), (false, 37), (false, 3), (false, 7), (true, 7), (false, 3), (false, 13), (true, 2), (false, 3), (true, 2), (false, 7), (false, 3), (false, 7), (true, 2), (false, 3), (true, 2), (true, 13), (false, 3), (true, 3), (false, 7), (false, 3), (false, 19), (false, 37), (false, 3), (false, 7), (false, 13), (false, 3), (true, 2), (true, 13), (false, 3), (false, 43), (false, 7), (false, 3), (false, 7), (false, 67), (false, 3), (false, 31), (true, 2), (false, 3), (true, 2), (false, 7), (false, 3), (false, 67), (true, 2), (false, 3), (false, 7), (false, 61)]

private def checkOne109 (i : ℕ) : Bool :=
  let b := i + 1
  let w := wits109.getD i (false, 2)
  let n := if w.1 then 4 + 2 * (109 - b) + (109 - b) * (109 - b) else 1 + b + b * b
  decide (2 ≤ w.2 ∧ w.2 < n ∧ Nat.mod n w.2 = 0)

private lemma check_all_109 : (List.range 108).all checkOne109 = true := by decide

private lemma no_prime_pair_109 {b : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 108)
    (h1 : (1 + b + b * b).Prime)
    (h2 : (4 + 2 * (109 - b) + (109 - b) * (109 - b)).Prime) : False := by
  have hmem : b - 1 ∈ List.range 108 := List.mem_range.mpr (by omega)
  have hok : checkOne109 (b - 1) = true := List.all_eq_true.mp check_all_109 (b - 1) hmem
  unfold checkOne109 at hok
  have hb_eq : b - 1 + 1 = b := by omega
  rw [hb_eq] at hok
  set w := wits109.getD (b - 1) (false, 2)
  have hdec := of_decide_eq_true hok
  by_cases hs : w.1 = true
  · rw [if_pos hs] at hdec
    have hdvd : w.2 ∣ 4 + 2 * (109 - b) + (109 - b) * (109 - b) := Nat.dvd_of_mod_eq_zero hdec.2.2
    rcases h2.eq_one_or_self_of_dvd w.2 hdvd with h | h <;> omega
  · rw [if_neg hs] at hdec
    have hdvd : w.2 ∣ 1 + b + b * b := Nat.dvd_of_mod_eq_zero hdec.2.2
    rcases h1.eq_one_or_self_of_dvd w.2 hdvd with h | h <;> omega

theorem Conjectures.Goldbach.EisensteinBinaryCounterexample3Part109 : (by
    classical
    exact ¬ ∃ p q : QuadraticAlgebra ℤ (-1) 1, Prime p ∧ Prime q ∧
      0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧ p + q = ⟨3, 109⟩) := by
  classical
  rintro ⟨p, q, hp, hq, hpre, hpim, hqre, hqim, hsum⟩
  have hre : p.re + q.re = 3 := by
    have h := congrArg QuadraticAlgebra.re hsum
    simpa using h
  have him : p.im + q.im = 109 := by
    have h := congrArg QuadraticAlgebra.im hsum
    simpa using h
  have hcases : (p.re = 1 ∧ q.re = 2) ∨ (p.re = 2 ∧ q.re = 1) := by omega
  rcases hcases with ⟨hpr, hqr⟩ | ⟨hpr, hqr⟩
  · lift p.im to ℕ using (by omega) with b hb
    have hb1 : 1 ≤ b := by omega
    have hb2 : b ≤ 108 := by omega
    have hp_eq : p = ⟨1, (b : ℤ)⟩ := by ext <;> dsimp <;> omega
    have hq_eq : q = ⟨2, ((109 - b : ℕ) : ℤ)⟩ := by ext <;> dsimp <;> omega
    rw [hp_eq] at hp
    rw [hq_eq] at hq
    exact no_prime_pair_109 hb1 hb2
      (eisenstein_norm_1_prime hb1 hp)
      (eisenstein_norm_2_prime (by omega) hq)
  · lift q.im to ℕ using (by omega) with b hb
    have hb1 : 1 ≤ b := by omega
    have hb2 : b ≤ 108 := by omega
    have hq_eq : q = ⟨1, (b : ℤ)⟩ := by ext <;> dsimp <;> omega
    have hp_eq : p = ⟨2, ((109 - b : ℕ) : ℤ)⟩ := by ext <;> dsimp <;> omega
    rw [hq_eq] at hq
    rw [hp_eq] at hp
    exact no_prime_pair_109 hb1 hb2
      (eisenstein_norm_1_prime hb1 hq)
      (eisenstein_norm_2_prime (by omega) hp)
