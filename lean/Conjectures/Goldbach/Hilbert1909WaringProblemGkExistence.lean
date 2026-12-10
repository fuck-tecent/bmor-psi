import Mathlib
import Conjectures.Goldbach.HardyLittlewood1922WaringAsymptoticMajorMinor

namespace Conjectures.Goldbach.Hilbert1909WaringProblemGkExistenceAux

theorem pad_step (k n : ℕ) (hk : 1 ≤ k) (m : ℕ)
    (h : ∃ y : Fin n → ℕ, Finset.sum Finset.univ (fun i : Fin n => (y i) ^ k) = m) :
    ∃ x : Fin (n + 1) → ℕ, Finset.sum Finset.univ (fun i : Fin (n + 1) => (x i) ^ k) = m := by
  obtain ⟨y, hy⟩ := h
  refine ⟨(Fin.snoc y 0 : Fin (n + 1) → ℕ), ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hy, zero_pow (by omega), add_zero]

theorem pad (k : ℕ) (hk : 1 ≤ k) (m s g : ℕ) (hsg : s ≤ g)
    (h : ∃ y : Fin s → ℕ, Finset.sum Finset.univ (fun i : Fin s => (y i) ^ k) = m) :
    ∃ x : Fin g → ℕ, Finset.sum Finset.univ (fun i : Fin g => (x i) ^ k) = m := by
  induction g, hsg using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact pad_step k n hk m ih

theorem main
    (hHL : (letI := Classical.propDecidable;
      ∀ k s : ℕ, 2 ≤ k → 2 ^ k + 1 ≤ s →
        ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∃ N0 : ℕ, 1 ≤ N0 ∧
          ∀ N : ℕ, N0 ≤ N →
            let r : ℝ :=
              (Nat.card {x : Fin s → ℕ //
                Finset.sum Finset.univ (fun i : Fin s => (x i) ^ k) = N} : ℝ)
            c1 * ((N : ℝ) ^ (((s : ℝ) / (k : ℝ)) - 1)) ≤ r ∧
            r ≤ c2 * ((N : ℝ) ^ (((s : ℝ) / (k : ℝ)) - 1)))) :
    ∀ k : ℕ, 1 ≤ k →
      ∃ g : ℕ, 1 ≤ g ∧
        ∀ n : ℕ, ∃ x : Fin g → ℕ,
          Finset.sum Finset.univ (fun i : Fin g => (x i) ^ k) = n := by
  intro k hk
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    exact ⟨1, le_rfl, fun n => ⟨fun _ => n, by simp⟩⟩
  · obtain ⟨c1, c2, hc1, _, N0, hN0, hN⟩ := hHL k (2 ^ k + 1) hk2 le_rfl
    refine ⟨max (2 ^ k + 1) N0, le_trans hN0 (le_max_right _ _), fun n => ?_⟩
    rcases Nat.lt_or_ge n N0 with hlt | hge
    · exact pad k hk n n _ (le_trans hlt.le (le_max_right _ _)) ⟨fun _ => 1, by simp⟩
    · obtain ⟨h, _⟩ := hN n hge
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpos := lt_of_lt_of_le (mul_pos hc1 (Real.rpow_pos_of_pos hnpos _)) h
      have hne : Nat.card {x : Fin (2 ^ k + 1) → ℕ //
          Finset.sum Finset.univ (fun i : Fin (2 ^ k + 1) => (x i) ^ k) = n} ≠ 0 := by
        intro h0
        rw [h0] at hpos
        simp at hpos
      obtain ⟨⟨x, hx⟩⟩ := (Nat.card_ne_zero.mp hne).1
      exact pad k hk n _ _ (le_max_left _ _) ⟨x, hx⟩

end Conjectures.Goldbach.Hilbert1909WaringProblemGkExistenceAux

theorem Conjectures.Goldbach.Hilbert1909WaringProblemGkExistence : (letI := Classical.propDecidable;
∀ k : ℕ, 1 ≤ k →
  ∃ g : ℕ, 1 ≤ g ∧
    ∀ n : ℕ, ∃ x : Fin g → ℕ,
      Finset.sum Finset.univ (fun i : Fin g => (x i) ^ k) = n) := by
  exact Conjectures.Goldbach.Hilbert1909WaringProblemGkExistenceAux.main Conjectures.Goldbach.HardyLittlewood1922WaringAsymptoticMajorMinor
