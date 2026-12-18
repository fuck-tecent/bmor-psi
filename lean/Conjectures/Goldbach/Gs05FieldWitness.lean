import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic

theorem Conjectures.Goldbach.Gs05FieldWitness : (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n → let P := (Finset.Ico 3 n).filter Nat.Prime; let h := fun i : ℕ => (if i ∈ P then 1 else 0 : ℝ)+(if n-i ∈ P then 1 else 0 : ℝ); ∀ i < n, 1 < h i → Nat.Prime i ∧ Nat.Prime (n-i) ∧ i+(n-i)=n) := by
  classical
  intro n _ _ P h i hi hh
  unfold h at hh
  by_cases a : i ∈ P
  · by_cases b : n-i ∈ P
    · exact ⟨(Finset.mem_filter.mp a).2, (Finset.mem_filter.mp b).2,
        Nat.add_sub_of_le hi.le⟩
    · simp [a, b] at hh
  · by_cases b : n-i ∈ P <;> simp [a, b] at hh
    exact (not_lt_of_ge zero_le_one hh).elim
