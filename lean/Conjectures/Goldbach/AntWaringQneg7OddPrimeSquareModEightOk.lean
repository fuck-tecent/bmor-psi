import Mathlib

theorem Conjectures.Goldbach.AntWaringQneg7OddPrimeSquareModEightOk : (by
  classical
  exact ∀ p : QuadraticAlgebra ℤ (-2) 1,
    Prime p → 2 < QuadraticAlgebra.norm p →
    (⟨8, 0⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ (p ^ 2 - 1)) := by
  intro p hp hN
  have key : ∀ c d : QuadraticAlgebra ℤ (-2) 1, p = c * d →
      (QuadraticAlgebra.norm c).natAbs = 2 → False := by
    intro c d hcd hc
    have hdiv : p ∣ c * d := ⟨1, by rw [mul_one, ← hcd]⟩
    have hNp : (QuadraticAlgebra.norm p).natAbs = (QuadraticAlgebra.norm c).natAbs * (QuadraticAlgebra.norm d).natAbs := by
      rw [hcd, map_mul, Int.natAbs_mul]
    rcases hp.2.2 c d hdiv with ⟨e, he⟩ | ⟨e, he⟩
    · have h4 : (QuadraticAlgebra.norm c).natAbs = (QuadraticAlgebra.norm p).natAbs * (QuadraticAlgebra.norm e).natAbs := by
        rw [he, map_mul, Int.natAbs_mul]
      have hpos := Int.natAbs_eq (QuadraticAlgebra.norm p)
      rcases Nat.eq_zero_or_pos (QuadraticAlgebra.norm e).natAbs with h0 | h0
      · rw [h0, Nat.mul_zero] at h4
        omega
      · have h5 : (QuadraticAlgebra.norm p).natAbs ≤ (QuadraticAlgebra.norm p).natAbs * (QuadraticAlgebra.norm e).natAbs := by
          first
            | exact Nat.le_mul_of_pos_right _ h0
            | nlinarith
        rw [← h4] at h5
        omega
    · have h4 : (QuadraticAlgebra.norm d).natAbs = (QuadraticAlgebra.norm p).natAbs * (QuadraticAlgebra.norm e).natAbs := by
        rw [he, map_mul, Int.natAbs_mul]
      have hpos := Int.natAbs_eq (QuadraticAlgebra.norm p)
      rcases Nat.eq_zero_or_pos (QuadraticAlgebra.norm e).natAbs with h0 | h0
      · rw [h0, Nat.mul_zero] at h4
        rw [h4, Nat.mul_zero] at hNp
        omega
      · have h5 : (QuadraticAlgebra.norm p).natAbs ≤ (QuadraticAlgebra.norm p).natAbs * (QuadraticAlgebra.norm e).natAbs := by
          first
            | exact Nat.le_mul_of_pos_right _ h0
            | nlinarith
        rw [← h4] at h5
        have h6 : 2 * (QuadraticAlgebra.norm d).natAbs ≤ (QuadraticAlgebra.norm c).natAbs * (QuadraticAlgebra.norm d).natAbs := by
          first
            | exact Nat.mul_le_mul_right _ (by omega)
            | nlinarith
        rw [← hNp] at h6
        omega
  have hx : p.re % 2 = 1 := by
    by_contra h
    obtain ⟨s, hs⟩ : ∃ s, p.re = 2 * s := ⟨p.re / 2, by omega⟩
    refine key ⟨0, 1⟩ ⟨p.im + s, -s⟩ ?_ ?_
    · ext
      · simp only [QuadraticAlgebra.re_mul]
        linarith
      · simp only [QuadraticAlgebra.im_mul]
        linarith
    · first
        | decide
        | rfl
        | (rw [QuadraticAlgebra.norm_def]; norm_num)
  have hy : p.im % 2 = 0 := by
    by_contra h
    obtain ⟨m, hm⟩ : ∃ m, p.re + p.im = 2 * m := ⟨(p.re + p.im) / 2, by omega⟩
    refine key ⟨1, -1⟩ ⟨-p.im, m⟩ ?_ ?_
    · ext
      · simp only [QuadraticAlgebra.re_mul]
        linarith
      · simp only [QuadraticAlgebra.im_mul]
        linarith
    · first
        | decide
        | rfl
        | (rw [QuadraticAlgebra.norm_def]; norm_num)
  rcases (by omega : p.re % 4 = 1 ∨ p.re % 4 = 3) with h1 | h1 <;>
    rcases (by omega : p.im % 4 = 0 ∨ p.im % 4 = 2) with h2 | h2
  · obtain ⟨u, hu⟩ : ∃ u, p.re = 4 * u + 1 := ⟨p.re / 4, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, p.im = 4 * v := ⟨p.im / 4, by omega⟩
    refine ⟨⟨2 * u * u + u - 4 * v * v, 4 * u * v + v + 2 * v * v⟩, ?_⟩
    ext
    · simp only [pow_two, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.re_one, hu, hv]
      ring
    · simp only [pow_two, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.im_one, hu, hv]
      ring
  · obtain ⟨u, hu⟩ : ∃ u, p.re = 4 * u + 1 := ⟨p.re / 4, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, p.im = 4 * v + 2 := ⟨p.im / 4, by omega⟩
    refine ⟨⟨2 * u * u + u - 4 * v * v - 4 * v - 1, 4 * u * v + 2 * u + 2 * v * v + 3 * v + 1⟩, ?_⟩
    ext
    · simp only [pow_two, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.re_one, hu, hv]
      ring
    · simp only [pow_two, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.im_one, hu, hv]
      ring
  · obtain ⟨u, hu⟩ : ∃ u, p.re = 4 * u + 3 := ⟨p.re / 4, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, p.im = 4 * v := ⟨p.im / 4, by omega⟩
    refine ⟨⟨2 * u * u + 3 * u + 1 - 4 * v * v, 4 * u * v + 3 * v + 2 * v * v⟩, ?_⟩
    ext
    · simp only [pow_two, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.re_one, hu, hv]
      ring
    · simp only [pow_two, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.im_one, hu, hv]
      ring
  · obtain ⟨u, hu⟩ : ∃ u, p.re = 4 * u + 3 := ⟨p.re / 4, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, p.im = 4 * v + 2 := ⟨p.im / 4, by omega⟩
    refine ⟨⟨2 * u * u + 3 * u - 4 * v * v - 4 * v, 4 * u * v + 2 * u + 2 * v * v + 5 * v + 2⟩, ?_⟩
    ext
    · simp only [pow_two, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.re_one, hu, hv]
      ring
    · simp only [pow_two, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.im_one, hu, hv]
      ring
