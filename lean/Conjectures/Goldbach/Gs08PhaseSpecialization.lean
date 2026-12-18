import Mathlib

theorem Conjectures.Goldbach.Gs08PhaseSpecialization : (by
  classical
  exact
    let H := fun (p : ℕ) (a d t : ℝ) => ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d; ∀ n : ℕ, 65536 ≤ n → Even n → let P := (Finset.Ico 3 n).filter Nat.Prime; let k := Nat.log 2 n + 1; let C := P.filter (fun p => n < 2*p ∧ n-p ∈ P); let d := (k:ℝ)^3/n; (∀ a : ℕ → ℝ, (∀ p ∈ C, a p ∈ Set.Ico (0:ℝ) 1) → 1-1/(k:ℝ) < (MeasureTheory.volume {t : ℝ | t ∈ (Set.Icc (0:ℝ) 1) ∧ ∃ p ∈ C, H p (a p) d t}).toReal) → C.Nonempty ∧ ∀ b ∈ Set.Ico (0:ℝ) 1, 1-1/(k:ℝ) < (MeasureTheory.volume {t : ℝ | t ∈ (Set.Icc (0:ℝ) 1) ∧ ∃ p ∈ C, H p b d t}).toReal) := by
  classical
  intro H n _ _ P k C d h
  constructor
  · by_contra hC
    have hempty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    have hz := h (fun _ => 0) (fun _ _ => ⟨le_rfl, zero_lt_one⟩)
    have hk : (1 : ℝ) ≤ k := by
      exact_mod_cast Nat.succ_pos (Nat.log 2 n)
    have hnonneg : (0 : ℝ) ≤ 1 - 1 / k :=
      sub_nonneg.mpr (div_le_self zero_le_one hk)
    simp only [hempty, Finset.notMem_empty, false_and, exists_false,
      and_false, Set.setOf_false, MeasureTheory.measure_empty, ENNReal.toReal_zero] at hz
    exact (not_lt_of_ge hnonneg) hz
  · intro b hb
    exact h (fun _ => b) (fun _ _ => hb)
