import Mathlib

theorem Conjectures.Goldbach.Gs04NewPrimeLayer : (by
  classical
  exact
    let D := fun m : ℕ => (Finset.Icc 1 m).filter (fun d => d ∣ m ∧ Squarefree d)
    ∀ m r : ℕ, 0 < m → Nat.Prime r → ¬ r ∣ m →
      D (m*r) = D m ∪ (D m).image (fun d => r*d) ∧
      Disjoint (D m) ((D m).image (fun d => r*d))) := by
  classical
  intro D m r hm hr hfresh
  have mem {n d : ℕ} (hn : 0 < n) : d ∈ D n ↔ d ∣ n ∧ Squarefree d := by
    simp only [D, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨And.right, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn, Nat.le_of_dvd hn h.1⟩, h⟩⟩
  constructor
  · ext d
    rw [mem (Nat.mul_pos hm hr.pos), Finset.mem_union, mem hm, Finset.mem_image]
    constructor
    · rintro ⟨hd, hs⟩
      by_cases h : r ∣ d
      · obtain ⟨a, rfl⟩ := h
        rw [mul_comm m r] at hd
        exact Or.inr ⟨a, (mem hm).mpr ⟨Nat.dvd_of_mul_dvd_mul_left hr.pos hd,
          (Nat.squarefree_mul_iff.mp hs).2.2⟩, rfl⟩
      · exact Or.inl ⟨(hr.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right hd, hs⟩
    · rintro (⟨hd, hs⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_left hd r, hs⟩
      · obtain ⟨hd, hs⟩ := (mem hm).mp ha
        rw [mul_comm m r]
        exact ⟨mul_dvd_mul_left r hd, Nat.squarefree_mul_iff.mpr
          ⟨hr.coprime_iff_not_dvd.mpr (fun h => hfresh (dvd_trans h hd)), hr.squarefree, hs⟩⟩
  · apply Finset.disjoint_left.mpr
    intro d hd hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    exact hfresh (dvd_trans (dvd_mul_right r a) ((mem hm).mp hd).1)
