import Mathlib

theorem Conjectures.Goldbach.R20RingAffineM53 : (by
    classical
    exact ∀ (g : ℕ → ℤ),
      (∀ p ∈ (Finset.Icc 3 53).filter (fun p => p.Prime ∧ Odd p), ∀ q ∈ (Finset.Icc 3 53).filter (fun p => p.Prime ∧ Odd p), ∀ p' ∈ (Finset.Icc 3 53).filter (fun p => p.Prime ∧ Odd p), ∀ q' ∈ (Finset.Icc 3 53).filter (fun p => p.Prime ∧ Odd p),
        p + q = p' + q' → g p + g q = g p' + g q') →
      ∀ p ∈ (Finset.Icc 3 53).filter (fun p => p.Prime ∧ Odd p), g p = g 3 + ((p - 3) / 2 : ℕ) * (g 5 - g 3)) := by
  intro g h p hp
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  obtain ⟨⟨hp3, hpM⟩, hpp, hpo⟩ := hp
  have m3 : 3 ∈ (Finset.Icc 3 53).filter (fun p => p.Prime /\ Odd p) := by decide
  have m5 : 5 ∈ (Finset.Icc 3 53).filter (fun p => p.Prime /\ Odd p) := by decide
  have m7 : 7 ∈ (Finset.Icc 3 53).filter (fun p => p.Prime /\ Odd p) := by decide
  have m11 : 11 ∈ (Finset.Icc 3 53).filter (fun p => p.Prime /\ Odd p) := by decide
  have m13 : 13 ∈ (Finset.Icc 3 53).filter (fun p => p.Prime /\ Odd p) := by decide
  have m17 : 17 ∈ (Finset.Icc 3 53).filter (fun p => p.Prime /\ Odd p) := by decide
  have m19 : 19 ∈ (Finset.Icc 3 53).filter (fun p => p.Prime /\ Odd p) := by decide
  have m23 : 23 ∈ (Finset.Icc 3 53).filter (fun p => p.Prime /\ Odd p) := by decide
  have m29 : 29 ∈ (Finset.Icc 3 53).filter (fun p => p.Prime /\ Odd p) := by decide
  have m31 : 31 ∈ (Finset.Icc 3 53).filter (fun p => p.Prime /\ Odd p) := by decide
  have m37 : 37 ∈ (Finset.Icc 3 53).filter (fun p => p.Prime /\ Odd p) := by decide
  have m41 : 41 ∈ (Finset.Icc 3 53).filter (fun p => p.Prime /\ Odd p) := by decide
  have m43 : 43 ∈ (Finset.Icc 3 53).filter (fun p => p.Prime /\ Odd p) := by decide
  have m47 : 47 ∈ (Finset.Icc 3 53).filter (fun p => p.Prime /\ Odd p) := by decide
  have m53 : 53 ∈ (Finset.Icc 3 53).filter (fun p => p.Prime /\ Odd p) := by decide
  have h3 : g 3 = g 3 + 0 * (g 5 - g 3) := by ring
  have h5 : g 5 = g 3 + 1 * (g 5 - g 3) := by ring
  have h7 : g 7 = g 3 + 2 * (g 5 - g 3) := by
    have hpq := h 7 m7 3 m3 5 m5 5 m5 (by norm_num)
    linear_combination hpq + h5 + h5
  have h11 : g 11 = g 3 + 4 * (g 5 - g 3) := by
    have hpq := h 11 m11 3 m3 7 m7 7 m7 (by norm_num)
    linear_combination hpq + h7 + h7
  have h13 : g 13 = g 3 + 5 * (g 5 - g 3) := by
    have hpq := h 13 m13 3 m3 5 m5 11 m11 (by norm_num)
    linear_combination hpq + h5 + h11
  have h17 : g 17 = g 3 + 7 * (g 5 - g 3) := by
    have hpq := h 17 m17 3 m3 7 m7 13 m13 (by norm_num)
    linear_combination hpq + h7 + h13
  have h19 : g 19 = g 3 + 8 * (g 5 - g 3) := by
    have hpq := h 19 m19 3 m3 5 m5 17 m17 (by norm_num)
    linear_combination hpq + h5 + h17
  have h23 : g 23 = g 3 + 10 * (g 5 - g 3) := by
    have hpq := h 23 m23 3 m3 7 m7 19 m19 (by norm_num)
    linear_combination hpq + h7 + h19
  have h29 : g 29 = g 3 + 13 * (g 5 - g 3) := by
    have hpq := h 29 m29 3 m3 13 m13 19 m19 (by norm_num)
    linear_combination hpq + h13 + h19
  have h31 : g 31 = g 3 + 14 * (g 5 - g 3) := by
    have hpq := h 31 m31 3 m3 5 m5 29 m29 (by norm_num)
    linear_combination hpq + h5 + h29
  have h37 : g 37 = g 3 + 17 * (g 5 - g 3) := by
    have hpq := h 37 m37 3 m3 11 m11 29 m29 (by norm_num)
    linear_combination hpq + h11 + h29
  have h41 : g 41 = g 3 + 19 * (g 5 - g 3) := by
    have hpq := h 41 m41 3 m3 7 m7 37 m37 (by norm_num)
    linear_combination hpq + h7 + h37
  have h43 : g 43 = g 3 + 20 * (g 5 - g 3) := by
    have hpq := h 43 m43 3 m3 5 m5 41 m41 (by norm_num)
    linear_combination hpq + h5 + h41
  have h47 : g 47 = g 3 + 22 * (g 5 - g 3) := by
    have hpq := h 47 m47 3 m3 7 m7 43 m43 (by norm_num)
    linear_combination hpq + h7 + h43
  have h53 : g 53 = g 3 + 25 * (g 5 - g 3) := by
    have hpq := h 53 m53 3 m3 13 m13 43 m43 (by norm_num)
    linear_combination hpq + h13 + h43
  interval_cases p <;> norm_num at hpp
  · have hr : ((3 - 3) / 2 : ℕ) = 0 := by norm_num
    rw [hr]
    exact h3
  · have hr : ((5 - 3) / 2 : ℕ) = 1 := by norm_num
    rw [hr]
    exact h5
  · have hr : ((7 - 3) / 2 : ℕ) = 2 := by norm_num
    rw [hr]
    exact h7
  · have hr : ((11 - 3) / 2 : ℕ) = 4 := by norm_num
    rw [hr]
    exact h11
  · have hr : ((13 - 3) / 2 : ℕ) = 5 := by norm_num
    rw [hr]
    exact h13
  · have hr : ((17 - 3) / 2 : ℕ) = 7 := by norm_num
    rw [hr]
    exact h17
  · have hr : ((19 - 3) / 2 : ℕ) = 8 := by norm_num
    rw [hr]
    exact h19
  · have hr : ((23 - 3) / 2 : ℕ) = 10 := by norm_num
    rw [hr]
    exact h23
  · have hr : ((29 - 3) / 2 : ℕ) = 13 := by norm_num
    rw [hr]
    exact h29
  · have hr : ((31 - 3) / 2 : ℕ) = 14 := by norm_num
    rw [hr]
    exact h31
  · have hr : ((37 - 3) / 2 : ℕ) = 17 := by norm_num
    rw [hr]
    exact h37
  · have hr : ((41 - 3) / 2 : ℕ) = 19 := by norm_num
    rw [hr]
    exact h41
  · have hr : ((43 - 3) / 2 : ℕ) = 20 := by norm_num
    rw [hr]
    exact h43
  · have hr : ((47 - 3) / 2 : ℕ) = 22 := by norm_num
    rw [hr]
    exact h47
  · have hr : ((53 - 3) / 2 : ℕ) = 25 := by norm_num
    rw [hr]
    exact h53


