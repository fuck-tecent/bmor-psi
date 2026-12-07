import Mathlib

theorem Conjectures.Goldbach.AddcharSumOverUnits : (by
    classical
    exact ∀ (p : ℕ) [Fact p.Prime] (χ : AddChar (ZMod p) ℂ), χ ≠ 1 →
      (∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0), χ x) = -1) := by
  intro p _ χ hχ
  have hsum : ∑ x : ZMod p, χ x = 0 := AddChar.sum_eq_zero_of_ne_one hχ
  have hsplit : ∑ x : ZMod p, χ x =
      χ 0 + ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0), χ x := by
    have hsub : Finset.univ.filter (fun x : ZMod p => x ≠ 0) = Finset.univ.erase (0 : ZMod p) := by
      ext x; simp
    rw [hsub, Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  rw [AddChar.map_zero_eq_one] at hsplit
  linear_combination hsum - hsplit

