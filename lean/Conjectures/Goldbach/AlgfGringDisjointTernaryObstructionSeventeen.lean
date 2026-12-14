import Mathlib

theorem Conjectures.Goldbach.AlgfGringDisjointTernaryObstructionSeventeen : (by
  classical
  exact ¬ ∃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ,
    p₁ ∈ (Finset.Icc 3 17).filter (fun r => r.Prime ∧ Odd r) ∧
    p₂ ∈ (Finset.Icc 3 17).filter (fun r => r.Prime ∧ Odd r) ∧
    p₃ ∈ (Finset.Icc 3 17).filter (fun r => r.Prime ∧ Odd r) ∧
    q₁ ∈ (Finset.Icc 3 17).filter (fun r => r.Prime ∧ Odd r) ∧
    q₂ ∈ (Finset.Icc 3 17).filter (fun r => r.Prime ∧ Odd r) ∧
    q₃ ∈ (Finset.Icc 3 17).filter (fun r => r.Prime ∧ Odd r) ∧
    p₁ < p₂ ∧ p₂ < p₃ ∧ q₁ < q₂ ∧ q₂ < q₃ ∧
    Disjoint ({p₁, p₂, p₃} : Finset ℕ) ({q₁, q₂, q₃} : Finset ℕ) ∧
    p₁ + p₂ + p₃ = q₁ + q₂ + q₃) := by
  rintro ⟨p₁, p₂, p₃, q₁, q₂, q₃, h1, h2, h3, h4, h5, h6,
    hp12, hp23, hq12, hq23, hdisj, hsum⟩
  have ho1 : Odd p₁ := ((Finset.mem_filter.mp h1).2).2
  have ho2 : Odd p₂ := ((Finset.mem_filter.mp h2).2).2
  have ho3 : Odd p₃ := ((Finset.mem_filter.mp h3).2).2
  have hF : ((Finset.Icc 3 17).filter (fun r => r.Prime ∧ Odd r)) =
      ({3, 5, 7, 11, 13, 17} : Finset ℕ) := by
    decide
  rw [hF] at h1 h2 h3 h4 h5 h6
  obtain ⟨a, ha⟩ := ho1
  obtain ⟨b, hb⟩ := ho2
  obtain ⟨c, hc⟩ := ho3
  have hnp1 : p₁ ∉ ({p₂, p₃} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  have hnp2 : p₂ ∉ ({p₃} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have hnq1 : q₁ ∉ ({q₂, q₃} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  have hnq2 : q₂ ∉ ({q₃} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have hcardP : ({p₁, p₂, p₃} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem hnp1, Finset.card_insert_of_notMem hnp2,
      Finset.card_singleton]
  have hcardQ : ({q₁, q₂, q₃} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem hnq1, Finset.card_insert_of_notMem hnq2,
      Finset.card_singleton]
  have hcardS : ({3, 5, 7, 11, 13, 17} : Finset ℕ).card = 6 := by decide
  have hsub : ({p₁, p₂, p₃} : Finset ℕ) ∪ ({q₁, q₂, q₃} : Finset ℕ) ⊆
      ({3, 5, 7, 11, 13, 17} : Finset ℕ) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  have hcardU : (({p₁, p₂, p₃} : Finset ℕ) ∪ ({q₁, q₂, q₃} : Finset ℕ)).card = 6 := by
    rw [Finset.card_union_of_disjoint hdisj, hcardP, hcardQ]
  have heq : ({p₁, p₂, p₃} : Finset ℕ) ∪ ({q₁, q₂, q₃} : Finset ℕ) =
      ({3, 5, 7, 11, 13, 17} : Finset ℕ) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hcardU, hcardS]
  have hPsum : ({p₁, p₂, p₃} : Finset ℕ).sum id = p₁ + p₂ + p₃ := by
    rw [Finset.sum_insert hnp1, Finset.sum_insert hnp2, Finset.sum_singleton]
    simp only [id_eq]
    omega
  have hQsum : ({q₁, q₂, q₃} : Finset ℕ).sum id = q₁ + q₂ + q₃ := by
    rw [Finset.sum_insert hnq1, Finset.sum_insert hnq2, Finset.sum_singleton]
    simp only [id_eq]
    omega
  have hSsum : ({3, 5, 7, 11, 13, 17} : Finset ℕ).sum id = 56 := by decide
  have htotal : p₁ + p₂ + p₃ + (q₁ + q₂ + q₃) = 56 := by
    have hcongr := congrArg (fun s : Finset ℕ => s.sum id) heq
    rw [Finset.sum_union hdisj, hPsum, hQsum, hSsum] at hcongr
    exact hcongr
  rw [← hsum] at htotal
  omega
