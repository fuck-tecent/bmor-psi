import Mathlib

theorem Conjectures.Goldbach.AlgfMatrixNonnegTriangularObstruction : (by
  classical
  exact ∀ (a b : ℤ), 3 ≤ a → 0 ≤ b →
    ¬ ∃ (X Y : Matrix (Fin 2) (Fin 2) ℤ) (p q : ℕ),
      (∀ i j : Fin 2, 0 ≤ X i j ∧ 0 ≤ Y i j) ∧
      p.Prime ∧ q.Prime ∧
      X.det = (p : ℤ) ∧ Y.det = (q : ℤ) ∧
      X + Y = Matrix.of ![![a, 0], ![b, 5]]) := by
  intro a b ha hb
  rintro ⟨X, Y, p, q, hnn, hp, hq, hdetX, hdetY, hsum⟩
  have h00 : X 0 0 + Y 0 0 = a := by simpa using congrArg (fun M => M 0 0) hsum
  have h01 : X 0 1 + Y 0 1 = 0 := by simpa using congrArg (fun M => M 0 1) hsum
  have h11 : X 1 1 + Y 1 1 = 5 := by simpa using congrArg (fun M => M 1 1) hsum
  have hX01 : X 0 1 = 0 := by have := (hnn 0 1).1; have := (hnn 0 1).2; omega
  have hY01 : Y 0 1 = 0 := by have := (hnn 0 1).1; have := (hnn 0 1).2; omega
  have hXd : X 0 0 * X 1 1 = (p : ℤ) := by
    rw [← hdetX, Matrix.det_fin_two, hX01]; ring
  have hYd : Y 0 0 * Y 1 1 = (q : ℤ) := by
    rw [← hdetY, Matrix.det_fin_two, hY01]; ring
  have hX00_nn := (hnn 0 0).1
  have hY00_nn := (hnn 0 0).2
  have hX11_nn := (hnn 1 1).1
  have hY11_nn := (hnn 1 1).2
  have hX11_pos : 0 < X 1 1 := by
    have : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    nlinarith
  have hY11_pos : 0 < Y 1 1 := by
    have : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
    nlinarith
  have hcase : (X 1 1 = 1 ∧ Y 1 1 = 4) ∨ (X 1 1 = 2 ∧ Y 1 1 = 3) ∨
      (X 1 1 = 3 ∧ Y 1 1 = 2) ∨ (X 1 1 = 4 ∧ Y 1 1 = 1) := by omega
  rcases hcase with ⟨hx1, hy4⟩ | ⟨hx2, hy3⟩ | ⟨hx3, hy2⟩ | ⟨hx4, hy1⟩
  · rw [hy4] at hYd
    have h4q : 4 ∣ q := by omega
    have h4 : q = 4 ∨ q = 2 := by
      have h2q : 2 ∣ q := dvd_trans (by decide : 2 ∣ 4) h4q
      have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q
      omega
    rcases h4 with rfl | rfl
    · exact (by decide : ¬ Nat.Prime 4) hq
    · omega
  · rw [hx2] at hXd
    rw [hy3] at hYd
    have h2p : 2 ∣ p := by omega
    have h3q : 3 ∣ q := by omega
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
    have hq3 : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q).symm
    omega
  · rw [hx3] at hXd
    rw [hy2] at hYd
    have h3p : 3 ∣ p := by omega
    have h2q : 2 ∣ q := by omega
    have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
    have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm
    omega
  · rw [hx4] at hXd
    have h4p : 4 ∣ p := by omega
    have h2p : 2 ∣ p := dvd_trans (by decide : 2 ∣ 4) h4p
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
    omega
