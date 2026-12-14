import Mathlib

theorem Conjectures.Goldbach.AntWaringQneg7KPrimeSquaresObstruction : (by
  classical
  exact ∀ (z : QuadraticAlgebra ℤ (-2) 1),
    (z.re % 8 ≠ 3 ∨ z.im % 8 ≠ 0) →
    ¬ ∃ p q r : QuadraticAlgebra ℤ (-2) 1,
      Prime p ∧ Prime q ∧ Prime r ∧
      2 < QuadraticAlgebra.norm p ∧
      2 < QuadraticAlgebra.norm q ∧
      2 < QuadraticAlgebra.norm r ∧
      p ^ 2 + q ^ 2 + r ^ 2 = z) := by
  have key : ∀ p : QuadraticAlgebra ℤ (-2) 1, Prime p → 2 < QuadraticAlgebra.norm p →
      (p ^ 2).re % 8 = 1 ∧ (p ^ 2).im % 8 = 0 := by
    intro p hp hn
    have hnd : QuadraticAlgebra.norm p = p.re * p.re + 1 * p.re * p.im - (-2) * p.im * p.im :=
      QuadraticAlgebra.norm_def p
    have fact : ∀ w c : QuadraticAlgebra ℤ (-2) 1, QuadraticAlgebra.norm w = 2 → p = w * c →
        False := by
      intro w c hw hpc
      rcases hp.dvd_or_dvd (show p ∣ w * c from ⟨1, by rw [mul_one, ← hpc]⟩) with h | h
      · obtain ⟨d, hd⟩ := h
        have : QuadraticAlgebra.norm w = QuadraticAlgebra.norm p * QuadraticAlgebra.norm d := by
          rw [hd, map_mul]
        rw [hw] at this
        rcases le_or_gt (QuadraticAlgebra.norm d) 0 with h0 | h0
        · nlinarith
        · nlinarith
      · obtain ⟨d, hd⟩ := h
        have : QuadraticAlgebra.norm p =
            QuadraticAlgebra.norm w * (QuadraticAlgebra.norm p * QuadraticAlgebra.norm d) := by
          conv_lhs => rw [hpc, hd]
          rw [map_mul, map_mul]
        rw [hw] at this
        have h3 : QuadraticAlgebra.norm p * (1 - 2 * QuadraticAlgebra.norm d) = 0 := by
          linarith
        rcases mul_eq_zero.mp h3 with h4 | h4 <;> omega
    have hx : p.re % 2 = 1 := by
      by_contra hne
      obtain ⟨k, hk⟩ : ∃ k, p.re = 2 * k := ⟨p.re / 2, by omega⟩
      apply fact ⟨0, 1⟩ ⟨p.im + k, -k⟩ (by rw [QuadraticAlgebra.norm_def]; norm_num)
      ext <;> simp <;> omega
    have hy : p.im % 2 = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ : ∃ k, p.re + p.im = 2 * k := ⟨(p.re + p.im) / 2, by omega⟩
      apply fact ⟨1, -1⟩ ⟨-p.im, k⟩ (by rw [QuadraticAlgebra.norm_def]; norm_num)
      ext <;> simp <;> omega
    have hre : (p ^ 2).re = p.re * p.re + (-2) * p.im * p.im := by
      rw [pow_two, QuadraticAlgebra.re_mul]
    have him : (p ^ 2).im = p.re * p.im + p.im * p.re + 1 * p.im * p.im := by
      rw [pow_two, QuadraticAlgebra.im_mul]
    rw [hre, him]
    obtain ⟨j, hj⟩ : ∃ j, p.re = 2 * j + 1 := ⟨p.re / 2, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, p.im = 2 * m := ⟨p.im / 2, by omega⟩
    rw [hj, hm]
    have h1 : (j * (j + 1)) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one j with h | h
      · rw [Int.mul_emod, h]; simp
      · rw [Int.mul_emod, Int.add_emod, h]; simp
    have h2 : (m * (2 * j + 1 + m)) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one m with h | h
      · rw [Int.mul_emod, h]; simp
      · rw [Int.mul_emod, Int.add_emod, h]
        rw [Int.add_emod (2 * j), Int.mul_emod 2]; simp
    constructor
    · have e : (2 * j + 1) * (2 * j + 1) + (-2) * (2 * m) * (2 * m)
          = 4 * (j * (j + 1)) + 1 - 8 * (m * m) := by ring
      rw [e]; omega
    · have e : (2 * j + 1) * (2 * m) + 2 * m * (2 * j + 1) + 1 * (2 * m) * (2 * m)
          = 4 * (m * (2 * j + 1 + m)) := by ring
      rw [e]; omega
  intro z hz ⟨p, q, r, hp, hq, hr, hnp, hnq, hnr, hsum⟩
  obtain ⟨a1, a2⟩ := key p hp hnp
  obtain ⟨b1, b2⟩ := key q hq hnq
  obtain ⟨c1, c2⟩ := key r hr hnr
  have e1 : z.re = (p ^ 2).re + (q ^ 2).re + (r ^ 2).re := by rw [← hsum]; simp
  have e2 : z.im = (p ^ 2).im + (q ^ 2).im + (r ^ 2).im := by rw [← hsum]; simp
  omega
