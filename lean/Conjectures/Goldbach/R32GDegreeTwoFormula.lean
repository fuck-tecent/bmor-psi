import Mathlib

open scoped Nat.Prime

theorem Conjectures.Goldbach.R32GDegreeTwoFormula : ∀ n : ℕ, 1 ≤ n →
  ((Finset.Icc 1 n).filter (fun j : ℕ => j ≠ 2 ∧ (2 + j).Prime)).card =
  Nat.primeCounting (n + 2) - 1 := by
  intro n hn
  have hbij : ((Finset.Icc 1 n).filter (fun j : ℕ => j ≠ 2 ∧ (2 + j).Prime)).card
      = ((Finset.Icc 3 (n + 2)).filter Nat.Prime).card := by
    apply Finset.card_nbij (fun j => j + 2)
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      obtain ⟨⟨hj1, hjn⟩, hj2, hjp⟩ := hj
      exact ⟨⟨by omega, by omega⟩, by simpa [Nat.add_comm] using hjp⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
      change a + 2 = b + 2 at hab
      omega
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨⟨hp3, hpn⟩, hpp⟩ := hp
      refine ⟨p - 2, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
        · intro h
          have hp4 : p = 4 := by omega
          rw [hp4] at hpp
          norm_num at hpp
        · have h2p : 2 + (p - 2) = p := by omega
          rwa [h2p]
      · change p - 2 + 2 = p
        omega
  rw [hbij]
  have hset : (Finset.Icc 1 (n + 2)).filter Nat.Prime =
      insert 2 ((Finset.Icc 3 (n + 2)).filter Nat.Prime) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hpx⟩
      by_cases hx : x = 2
      · exact Or.inl hx
      · right
        refine ⟨⟨?_, hx2⟩, hpx⟩
        have h2x : 2 ≤ x := hpx.two_le
        omega
    · rintro (rfl | ⟨⟨hx3, hx2⟩, hpx⟩)
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hx2⟩, hpx⟩
  have h2T : 2 ∉ (Finset.Icc 3 (n + 2)).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hπ : Nat.primeCounting (n + 2) =
      ((Finset.Icc 3 (n + 2)).filter Nat.Prime).card + 1 := by
    rw [← Nat.primesLE_card_eq_primeCounting (n + 2),
      Nat.primesLE_eq_filter_Icc_one, hset, Finset.card_insert_of_notMem h2T]
  omega
