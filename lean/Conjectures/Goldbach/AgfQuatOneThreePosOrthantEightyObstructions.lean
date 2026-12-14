import Mathlib

private lemma not_prime_of_mul {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : n = a * b) :
    ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd a ⟨b, h⟩ with h1 | h2
  · omega
  · nlinarith

theorem Conjectures.Goldbach.AgfQuatOneThreePosOrthantEightyObstructions : (by
  classical
  exact
    let isPosPrime13 : QuaternionAlgebra ℤ (-1) 0 (-3) → Prop := fun q =>
      0 < q.re ∧ 0 < q.imI ∧ 0 < q.imJ ∧ 0 < q.imK ∧
      (q.re ^ 2 + q.imI ^ 2 + 3 * q.imJ ^ 2 + 3 * q.imK ^ 2).natAbs.Prime
    (¬ ∃ p q : QuaternionAlgebra ℤ (-1) 0 (-3), isPosPrime13 p ∧ isPosPrime13 q ∧ p + q = ⟨2, 2, 2, 2⟩) ∧
    (¬ ∃ p q : QuaternionAlgebra ℤ (-1) 0 (-3), isPosPrime13 p ∧ isPosPrime13 q ∧ p + q = ⟨2, 4, 2, 4⟩)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rintro ⟨p, q, ⟨hp1, hp2, hp3, hp4, hpp⟩, ⟨hq1, hq2, hq3, hq4, _⟩, hsum⟩
    have hre : p.re + q.re = 2 := by have h := congrArg QuaternionAlgebra.re hsum; simpa using h
    have himI : p.imI + q.imI = 2 := by have h := congrArg QuaternionAlgebra.imI hsum; simpa using h
    have himJ : p.imJ + q.imJ = 2 := by have h := congrArg QuaternionAlgebra.imJ hsum; simpa using h
    have himK : p.imK + q.imK = 2 := by have h := congrArg QuaternionAlgebra.imK hsum; simpa using h
    have e1 : p.re = 1 := by omega
    have e2 : p.imI = 1 := by omega
    have e3 : p.imJ = 1 := by omega
    have e4 : p.imK = 1 := by omega
    rw [e1, e2, e3, e4] at hpp
    exact not_prime_of_mul (a := 2) (b := 4) (by omega) (by omega) (by norm_num) hpp
  · rintro ⟨p, q, ⟨hp1, hp2, hp3, hp4, hpp⟩, ⟨hq1, hq2, hq3, hq4, hqp⟩, hsum⟩
    have hre : p.re + q.re = 2 := by have h := congrArg QuaternionAlgebra.re hsum; simpa using h
    have himI : p.imI + q.imI = 4 := by have h := congrArg QuaternionAlgebra.imI hsum; simpa using h
    have himJ : p.imJ + q.imJ = 2 := by have h := congrArg QuaternionAlgebra.imJ hsum; simpa using h
    have himK : p.imK + q.imK = 4 := by have h := congrArg QuaternionAlgebra.imK hsum; simpa using h
    have hpre : p.re = 1 := by omega
    have hqre : q.re = 1 := by omega
    have hpJ : p.imJ = 1 := by omega
    have hqJ : q.imJ = 1 := by omega
    have hI : p.imI = 1 ∨ p.imI = 2 ∨ p.imI = 3 := by omega
    have hK : p.imK = 1 ∨ p.imK = 2 ∨ p.imK = 3 := by omega
    rcases hI with hI1 | hI2 | hI3 <;> rcases hK with hK1 | hK2 | hK3
    · rw [hpre, hI1, hpJ, hK1] at hpp
      exact not_prime_of_mul (a := 2) (b := 4) (by omega) (by omega) (by norm_num) hpp
    · have hqI : q.imI = 3 := by omega
      have hqK : q.imK = 2 := by omega
      rw [hqre, hqI, hqJ, hqK] at hqp
      exact not_prime_of_mul (a := 5) (b := 5) (by omega) (by omega) (by norm_num) hqp
    · rw [hpre, hI1, hpJ, hK3] at hpp
      exact not_prime_of_mul (a := 2) (b := 16) (by omega) (by omega) (by norm_num) hpp
    · have hqI : q.imI = 2 := by omega
      have hqK : q.imK = 3 := by omega
      rw [hqre, hqI, hqJ, hqK] at hqp
      exact not_prime_of_mul (a := 5) (b := 7) (by omega) (by omega) (by norm_num) hqp
    · rw [hpre, hI2, hpJ, hK2] at hpp
      exact not_prime_of_mul (a := 2) (b := 10) (by omega) (by omega) (by norm_num) hpp
    · rw [hpre, hI2, hpJ, hK3] at hpp
      exact not_prime_of_mul (a := 5) (b := 7) (by omega) (by omega) (by norm_num) hpp
    · rw [hpre, hI3, hpJ, hK1] at hpp
      exact not_prime_of_mul (a := 2) (b := 8) (by omega) (by omega) (by norm_num) hpp
    · rw [hpre, hI3, hpJ, hK2] at hpp
      exact not_prime_of_mul (a := 5) (b := 5) (by omega) (by omega) (by norm_num) hpp
    · rw [hpre, hI3, hpJ, hK3] at hpp
      exact not_prime_of_mul (a := 2) (b := 20) (by omega) (by omega) (by norm_num) hpp
