import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.OaiStepMultiplicity : (by
  classical
  exact
    ∀ E k : ℕ, 0 < E → ∃ m : Fin E → ℕ, (∑ x, m x * (x.val+1)) = k ∧ (∑ x, m x) * E ≤ E+k) := by
  classical
  intro E k hE
  let q : ℕ := k / E
  let r : ℕ := k % E
  have hdiv : q * E + r = k := by
    have := Nat.div_add_mod k E
    rw [Nat.mul_comm] at this
    exact this
  have hr_lt : r < E := Nat.mod_lt k hE
  let top : Fin E := ⟨E - 1, by omega⟩
  by_cases hr0 : r = 0
  · refine ⟨fun x => if x = top then q else 0, ?_, ?_⟩
    · have h1 : (∑ x : Fin E, (if x = top then q else 0) * (x.val + 1)) =
          ∑ x : Fin E, if x = top then q * (x.val + 1) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x = top
        · simp only [hx, ↓reduceIte]
        · simp only [hx, ↓reduceIte, zero_mul]
      rw [h1, Finset.sum_ite_eq' Finset.univ top]
      simp only [Finset.mem_univ, ↓reduceIte, top]
      have hE1 : E - 1 + 1 = E := by omega
      rw [hE1]
      omega
    · rw [Finset.sum_ite_eq' Finset.univ top]
      simp only [Finset.mem_univ, ↓reduceIte]
      omega
  · have hr_pos : 0 < r := by omega
    let rem : Fin E := ⟨r - 1, by omega⟩
    have hne : rem ≠ top := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only [rem, top] at hv
      omega
    let m : Fin E → ℕ := fun x => (if x = top then q else 0) + (if x = rem then 1 else 0)
    refine ⟨m, ?_, ?_⟩
    · have h1 : (∑ x : Fin E, m x * (x.val + 1)) =
          (∑ x : Fin E, if x = top then q * (x.val + 1) else 0) +
          (∑ x : Fin E, if x = rem then 1 * (x.val + 1) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [m]
        rw [Nat.add_mul]
        congr 1
        · by_cases hx : x = top
          · simp only [hx, ↓reduceIte]
          · simp only [hx, ↓reduceIte, zero_mul]
        · by_cases hx : x = rem
          · simp only [hx, ↓reduceIte]
          · simp only [hx, ↓reduceIte, zero_mul]
      rw [h1, Finset.sum_ite_eq' Finset.univ top, Finset.sum_ite_eq' Finset.univ rem]
      simp only [Finset.mem_univ, ↓reduceIte, top, rem, one_mul]
      have hE1 : E - 1 + 1 = E := by omega
      have hr1 : r - 1 + 1 = r := by omega
      rw [hE1, hr1]
      exact hdiv
    · have hsum : (∑ x : Fin E, m x) = q + 1 := by
        dsimp only [m]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ top, Finset.sum_ite_eq' Finset.univ rem]
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hsum, Nat.add_mul, one_mul]
      omega
