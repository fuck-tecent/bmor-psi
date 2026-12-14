import Mathlib

theorem Conjectures.Goldbach.AntWaringZsqrt3PrimeSquareModSixAndFour : (by
  classical
  exact ∀ p : Zsqrtd 3,
    Prime p → 3 < p.norm.natAbs →
    (p ^ 2).re % 6 = 1 ∧ (p ^ 2).im % 4 = 0) := by
  intro p hp hN
  have key : ∀ c d : Zsqrtd 3, p = c * d →
      (c.norm.natAbs = 2 ∨ c.norm.natAbs = 3) → False := by
    intro c d hcd hc
    have hdiv : p ∣ c * d := ⟨1, by rw [mul_one, ← hcd]⟩
    have hNp : p.norm.natAbs = c.norm.natAbs * d.norm.natAbs := by
      rw [hcd, Zsqrtd.norm_mul, Int.natAbs_mul]
    rcases hp.2.2 c d hdiv with ⟨e, he⟩ | ⟨e, he⟩
    · have h4 : c.norm.natAbs = p.norm.natAbs * e.norm.natAbs := by
        rw [he, Zsqrtd.norm_mul, Int.natAbs_mul]
      rcases Nat.eq_zero_or_pos e.norm.natAbs with h0 | h0
      · rw [h0, Nat.mul_zero] at h4
        omega
      · have h5 : p.norm.natAbs ≤ p.norm.natAbs * e.norm.natAbs := by
          first
            | exact Nat.le_mul_of_pos_right _ h0
            | nlinarith
        rw [← h4] at h5
        omega
    · have h4 : d.norm.natAbs = p.norm.natAbs * e.norm.natAbs := by
        rw [he, Zsqrtd.norm_mul, Int.natAbs_mul]
      rcases Nat.eq_zero_or_pos e.norm.natAbs with h0 | h0
      · rw [h0, Nat.mul_zero] at h4
        rw [h4, Nat.mul_zero] at hNp
        omega
      · have h5 : p.norm.natAbs ≤ p.norm.natAbs * e.norm.natAbs := by
          first
            | exact Nat.le_mul_of_pos_right _ h0
            | nlinarith
        rw [← h4] at h5
        have h6 : 2 * d.norm.natAbs ≤ c.norm.natAbs * d.norm.natAbs := by
          first
            | exact Nat.mul_le_mul_right _ (by omega)
            | nlinarith
        rw [← hNp] at h6
        omega
  have hpar : (p.re + p.im) % 2 = 1 := by
    by_contra h
    obtain ⟨m, hm⟩ : ∃ m, p.re = p.im + 2 * m := ⟨(p.re - p.im) / 2, by omega⟩
    refine key ⟨1, 1⟩ ⟨p.im - m, m⟩ ?_ (Or.inl ?_)
    · ext
      · simp only [Zsqrtd.re_mul]
        linarith
      · simp only [Zsqrtd.im_mul]
        linarith
    · first
        | decide
        | (rw [Zsqrtd.norm_def]; norm_num)
  have h3 : p.re % 3 ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ : ∃ n, p.re = 3 * n := ⟨p.re / 3, by omega⟩
    refine key ⟨0, 1⟩ ⟨p.im, n⟩ ?_ (Or.inr ?_)
    · ext
      · simp only [Zsqrtd.re_mul]
        linarith
      · simp only [Zsqrtd.im_mul]
        linarith
    · first
        | decide
        | (rw [Zsqrtd.norm_def]; norm_num)
  have hre : (p ^ 2).re = p.re * p.re + 3 * p.im * p.im := by
    rw [pow_two, Zsqrtd.re_mul]
  have him : (p ^ 2).im = 2 * (p.re * p.im) := by
    rw [pow_two, Zsqrtd.im_mul]
    ring
  rw [hre, him]
  generalize p.re = a at hpar h3 ⊢
  generalize p.im = b at hpar h3 ⊢
  rcases (by omega : a % 6 = 1 ∨ a % 6 = 5 ∨ a % 6 = 2 ∨ a % 6 = 4) with h | h | h | h
  · obtain ⟨q, rfl⟩ : ∃ q, a = 6 * q + 1 := ⟨a / 6, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, b = 2 * t := ⟨b / 2, by omega⟩
    have e1 : (6 * q + 1) * (6 * q + 1) + 3 * (2 * t) * (2 * t) =
        6 * (6 * q * q + 2 * q + 2 * t * t) + 1 := by ring
    have e2 : 2 * ((6 * q + 1) * (2 * t)) = 4 * ((6 * q + 1) * t) := by ring
    rw [e1, e2]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, a = 6 * q + 5 := ⟨a / 6, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, b = 2 * t := ⟨b / 2, by omega⟩
    have e1 : (6 * q + 5) * (6 * q + 5) + 3 * (2 * t) * (2 * t) =
        6 * (6 * q * q + 10 * q + 4 + 2 * t * t) + 1 := by ring
    have e2 : 2 * ((6 * q + 5) * (2 * t)) = 4 * ((6 * q + 5) * t) := by ring
    rw [e1, e2]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, a = 6 * q + 2 := ⟨a / 6, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, b = 2 * t + 1 := ⟨b / 2, by omega⟩
    have e1 : (6 * q + 2) * (6 * q + 2) + 3 * (2 * t + 1) * (2 * t + 1) =
        6 * (6 * q * q + 4 * q + 2 * t * t + 2 * t + 1) + 1 := by ring
    have e2 : 2 * ((6 * q + 2) * (2 * t + 1)) = 4 * ((3 * q + 1) * (2 * t + 1)) := by ring
    rw [e1, e2]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, a = 6 * q + 4 := ⟨a / 6, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, b = 2 * t + 1 := ⟨b / 2, by omega⟩
    have e1 : (6 * q + 4) * (6 * q + 4) + 3 * (2 * t + 1) * (2 * t + 1) =
        6 * (6 * q * q + 8 * q + 2 * t * t + 2 * t + 3) + 1 := by ring
    have e2 : 2 * ((6 * q + 4) * (2 * t + 1)) = 4 * ((3 * q + 2) * (2 * t + 1)) := by ring
    rw [e1, e2]
    omega
