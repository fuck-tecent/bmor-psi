import Mathlib

theorem Conjectures.Goldbach.AgfMatSymPosInfiniteRayObstruction : (by
  classical
  exact ∀ k : ℕ,
    let m : ℤ := 110 * (k : ℤ) + 20
    ¬ ∃ X Y : Matrix (Fin 2) (Fin 2) ℤ,
      X.transpose = X ∧ Y.transpose = Y ∧
      (∀ i j : Fin 2, 1 ≤ X i j ∧ 1 ≤ Y i j) ∧
      0 < X.det ∧ 0 < Y.det ∧
      X.det.natAbs.Prime ∧ Y.det.natAbs.Prime ∧
      X + Y = Matrix.of ![![m, 3], ![3, m]]) := by
  intro k
  dsimp only
  rintro ⟨X, Y, hX, hY, hpos, hXd, hYd, hXp, hYp, hsum⟩
  have key : ∀ z : ℤ, 0 < z → z.natAbs.Prime → ∀ d : ℤ, 1 < d → d ∣ z → d = z := by
    intro z hz hp d hd hdz
    have h1 := Int.natAbs_dvd_natAbs.mpr hdz
    rcases hp.eq_one_or_self_of_dvd _ h1 with h | h
    · have h2 : ((d.natAbs : ℕ) : ℤ) = d := Int.natAbs_of_nonneg (by linarith)
      rw [h] at h2
      push_cast at h2
      linarith
    · have h2 : ((d.natAbs : ℕ) : ℤ) = d := Int.natAbs_of_nonneg (by linarith)
      have h3 : ((z.natAbs : ℕ) : ℤ) = z := Int.natAbs_of_nonneg (by linarith)
      rw [← h2, ← h3, h]
  have hk : (0 : ℤ) ≤ (k : ℤ) := by positivity
  have L : ∀ a c P Q : ℤ, 1 ≤ a → 1 ≤ c → 1 ≤ 110 * (k : ℤ) + 20 - a → 1 ≤ 110 * (k : ℤ) + 20 - c →
      P = a * c - 1 → Q = (110 * (k : ℤ) + 20 - a) * (110 * (k : ℤ) + 20 - c) - 4 →
      0 < P → 0 < Q → P.natAbs.Prime → Q.natAbs.Prime → False := by
    intro a c P Q ha hc ha' hc' hP hQ hP0 hQ0 hPp hQp
    rcases Int.even_or_odd P with ⟨r, hr⟩ | ⟨t, ht⟩
    · have h2 : P = 2 := (key P hP0 hPp 2 (by norm_num) ⟨r, by linarith⟩).symm
      have hac : a * c = 3 := by linarith
      have ha3 : a ≤ 3 := by nlinarith
      have hc3 : c ≤ 3 := by nlinarith
      have hs : a + c = 4 := by
        interval_cases a <;> interval_cases c <;> omega
      have h11 : (11 : ℤ) ∣ Q := ⟨1100 * (k : ℤ) ^ 2 + 360 * (k : ℤ) + 29, by
        rw [hQ]; linear_combination (-(110 * (k : ℤ) + 20)) * hs + hac⟩
      have hQ11 : (11 : ℤ) = Q := key Q hQ0 hQp 11 (by norm_num) h11
      obtain ⟨w, hw⟩ := h11
      nlinarith
    · have h2 : (2 : ℤ) ∣ Q := ⟨(55 * (k : ℤ) + 10) * (110 * (k : ℤ) + 20) - (55 * (k : ℤ) + 10) * (a + c) + t - 1, by
        rw [hQ]; rw [hP] at ht; linear_combination ht⟩
      have hQ2 : (2 : ℤ) = Q := key Q hQ0 hQp 2 (by norm_num) h2
      have hq6 : (110 * (k : ℤ) + 20 - a) * (110 * (k : ℤ) + 20 - c) = 6 := by linarith
      have h5 : (5 : ℤ) ∣ P := ⟨(22 * (k : ℤ) + 4) * (110 * (k : ℤ) + 20) - (22 * (k : ℤ) + 4) * ((110 * (k : ℤ) + 20 - a) + (110 * (k : ℤ) + 20 - c)) + 1, by
        rw [hP]; linear_combination hq6⟩
      have hP5 : (5 : ℤ) = P := key P hP0 hPp 5 (by norm_num) h5
      have hac : a * c = 6 := by linarith
      have ha6 : a ≤ 6 := by nlinarith
      have hc6 : c ≤ 6 := by nlinarith
      have : (14 : ℤ) * 14 ≤ (110 * (k : ℤ) + 20 - a) * (110 * (k : ℤ) + 20 - c) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      linarith
  have s := fun i j => congrFun (congrFun hsum i) j
  have s00 := s 0 0
  have s01 := s 0 1
  have s11 := s 1 1
  simp only [Matrix.add_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons] at s00 s01 s11
  have tX : X 1 0 = X 0 1 := by
    have := congrFun (congrFun hX 0) 1
    simpa [Matrix.transpose_apply] using this
  have tY : Y 1 0 = Y 0 1 := by
    have := congrFun (congrFun hY 0) 1
    simpa [Matrix.transpose_apply] using this
  rw [Matrix.det_fin_two] at hXd hYd hXp hYp
  rw [tX] at hXd hXp
  rw [tY] at hYd hYp
  have p00 := hpos 0 0
  have p01 := hpos 0 1
  have p11 := hpos 1 1
  have hY00 : Y 0 0 = 110 * (k : ℤ) + 20 - X 0 0 := by linarith
  have hY11 : Y 1 1 = 110 * (k : ℤ) + 20 - X 1 1 := by linarith
  have hb : X 0 1 = 1 ∨ X 0 1 = 2 := by omega
  rcases hb with hb | hb
  · have hY01 : Y 0 1 = 2 := by linarith
    rw [hb] at hXd hXp
    rw [hY01, hY00, hY11] at hYd hYp
    exact L (X 0 0) (X 1 1) _ _ p00.1 p11.1 (by linarith) (by linarith) (by ring) (by ring) hXd hYd hXp hYp
  · have hY01 : Y 0 1 = 1 := by linarith
    rw [hb] at hXd hXp
    rw [hY01] at hYd hYp
    have hX00 : X 0 0 = 110 * (k : ℤ) + 20 - Y 0 0 := by linarith
    have hX11 : X 1 1 = 110 * (k : ℤ) + 20 - Y 1 1 := by linarith
    rw [hX00, hX11] at hXd hXp
    exact L (Y 0 0) (Y 1 1) _ _ p00.2 p11.2 (by linarith) (by linarith) (by ring) (by ring) hYd hXd hYp hXp
