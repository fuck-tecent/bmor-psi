import Mathlib

private lemma card_filter_prime_Icc_three (m : ℕ) (hm : 2 ≤ m) :
    ((Finset.Icc 3 m).filter (fun p : ℕ => p.Prime)).card = Nat.primeCounting m - 1 := by
  have hsplit :
      Nat.primesLE m = insert 2 ((Finset.Icc 3 m).filter (fun p : ℕ => p.Prime)) := by
    rw [Nat.primesLE_eq_filter_Icc_two]
    ext p
    constructor
    · intro hp
      obtain ⟨hpmem, hpp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp2, hple⟩ := Finset.mem_Icc.mp hpmem
      by_cases h : p = 2
      · rw [h]
        exact Finset.mem_insert_self 2 _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hple⟩, hpp⟩)
    · intro hp
      rcases Finset.mem_insert.mp hp with h | h
      · rw [h]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, Nat.prime_two⟩
      · obtain ⟨hpmem, hpp⟩ := Finset.mem_filter.mp h
        obtain ⟨hp3, hple⟩ := Finset.mem_Icc.mp hpmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hple⟩, hpp⟩
  have hnot : (2 : ℕ) ∉ (Finset.Icc 3 m).filter (fun p : ℕ => p.Prime) := by
    intro h
    have h32 : 3 ≤ 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
    omega
  have hcard := Nat.primesLE_card_eq_primeCounting m
  rw [hsplit, Finset.card_insert_of_notMem hnot] at hcard
  omega


private lemma filter_deg_one (n : ℕ) :
    (Finset.Icc 1 n).filter (fun j : ℕ => j ≠ 1 ∧ (1 + j).Prime) =
    ((Finset.Icc 3 (n + 1)).filter (fun p : ℕ => p.Prime)).image (fun p : ℕ => p - 1) := by
  ext j
  constructor
  · intro hj
    obtain ⟨hmem, hne, hp⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hmem
    refine Finset.mem_image.mpr
      ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
    have h : j + 1 = 1 + j := by omega
    rw [h]
    exact hp
  · intro hj
    obtain ⟨p, hp, hpj⟩ := Finset.mem_image.mp hj
    obtain ⟨hpmem, hpp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp3, hpn⟩ := Finset.mem_Icc.mp hpmem
    rw [← hpj]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · omega
    · have h : 1 + (p - 1) = p := by omega
      rw [h]
      exact hpp

theorem Conjectures.Goldbach.R32GDegreeOneCount :
by
    classical
    exact ∀ n : ℕ, 1 ≤ n →
      ((Finset.Icc 1 n).filter (fun j : ℕ => j ≠ 1 ∧ (1 + j).Prime)).card =
      Nat.primeCounting (n + 1) - 1 := by
  intro n hn
  rw [filter_deg_one n]
  have hinj : Set.InjOn (fun p : ℕ => p - 1)
      ↑((Finset.Icc 3 (n + 1)).filter (fun p : ℕ => p.Prime)) := by
    intro a ha b hb hab
    have hab' : a - 1 = b - 1 := hab
    have ha3 : 3 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).1
    have hb3 : 3 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).1
    omega
  rw [Finset.card_image_of_injOn hinj]
  exact card_filter_prime_Icc_three (n + 1) (by omega)
