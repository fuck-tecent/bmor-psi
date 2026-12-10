import Mathlib

theorem Conjectures.Goldbach.R32SdMod01Card : ∀ n : ℕ, 1 ≤ n →
  ((Finset.Icc 1 n).filter (fun k : ℕ => k % 3 ≠ 2)).card = n - (n + 1) / 3 := by
  intro n hn
  have hrange : (Finset.Icc 1 n).filter (fun k : ℕ => k % 3 = 2)
      = (Finset.range (n + 1)).filter (fun k : ℕ => k % 3 = 2) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨-, hle⟩, h2⟩
      exact ⟨Nat.lt_succ_of_le hle, h2⟩
    · rintro ⟨hlt, h2⟩
      refine ⟨⟨?_, Nat.lt_succ_iff.mp hlt⟩, h2⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h2
      · exact hk
  have hIcc : ((Finset.Icc 1 n)).card = n := by simp
  have hcard : ((Finset.Icc 1 n).filter (fun k : ℕ => k % 3 = 2)).card = (n + 1) / 3 := by
    rw [hrange]
    have hswap : (Finset.range (n + 1)).filter (fun k : ℕ => k % 3 = 2)
        = (Finset.range (n + 1)).filter (fun k : ℕ => k ≡ 2 [MOD 3]) := by
      apply Finset.filter_congr
      intro k _
      simp [Nat.ModEq]
    rw [hswap, ← Nat.count_eq_card_filter_range]
    have hcount := Nat.count_modEq_card (b := n + 1) (r := 3) (v := 2) (by norm_num)
    rw [hcount]
    have h2 : (2 : ℕ) % 3 = 2 := by norm_num
    rw [h2]
    have hlt : ¬ (2 < (n + 1) % 3) := by
      have := Nat.mod_lt (n + 1) (by norm_num : 0 < 3)
      omega
    simp [hlt]
  have hsub : ((Finset.Icc 1 n).filter (fun k : ℕ => k % 3 = 2)) ⊆ (Finset.Icc 1 n) :=
    Finset.filter_subset _ _
  have hsd : (Finset.Icc 1 n).filter (fun k : ℕ => k % 3 ≠ 2)
      = (Finset.Icc 1 n) \ ((Finset.Icc 1 n).filter (fun k : ℕ => k % 3 = 2)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hsd, Finset.card_sdiff_of_subset hsub, hcard, hIcc]
