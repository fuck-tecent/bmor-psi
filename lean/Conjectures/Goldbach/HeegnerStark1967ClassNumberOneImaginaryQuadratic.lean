import Mathlib
import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.Determinant
import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.Small
import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.AnalyticSetting

theorem HeegnerForm.classification (d : ℕ) (hd : 3 ≤ d)
    (hf : (d % 4 = 3 ∧ Squarefree d) ∨
      ∃ m : ℕ, d = 4*m ∧ (m % 4 = 1 ∨ m % 4 = 2) ∧ Squarefree m) :
    (∃! t, HeegnerForm.Reduced d t) ↔ d ∈ ({3,4,7,8,11,19,43,67,163} : Finset ℕ) := by
  refine ⟨?_, HeegnerForm.unique_of_mem⟩
  intro hu
  rcases hf with ⟨h4, hs⟩ | ⟨m, rfl, hm, _⟩
  · by_cases h8 : d % 8 = 3
    · by_cases hsmall : d < 32768
      · have h27 : d ≠ 27 := by
          rintro rfl
          have hunit := hs 3 (show (3:ℕ)*3 ∣ 27 by decide)
          exact (by decide : ¬ IsUnit (3:ℕ)) hunit
        exact HeegnerForm.small_eq_of_unique hsmall h8 h27 hu
      · exact (ELEM.impossible (HeegnerForm.analytic_setting (by omega) hs h8 hu)).elim
    · have h7 : d % 8 = 7 := by omega
      have hle : d ≤ 7 := by
        by_contra! h
        exact HeegnerForm.not_unique_seven_mod_eight h h7 hu
      have : d = 7 := by omega
      simp [this]
  · have hle : m ≤ 2 := by
      by_contra! h
      exact HeegnerForm.not_unique_four_mul h hm hu
    have h : m = 1 ∨ m = 2 := by omega
    rcases h with rfl | rfl <;> decide


theorem Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic : (letI := Classical.propDecidable;
∀ (d : ℕ), 3 ≤ d →
  ((d % 4 = 3 ∧ Squarefree d) ∨ (∃ m : ℕ, d = 4 * m ∧ (m % 4 = 1 ∨ m % 4 = 2) ∧ Squarefree m)) →
  let isReduced (t : ℤ × ℤ × ℤ) : Prop :=
    0 < t.1 ∧ 0 < t.2.2 ∧
    Nat.gcd (Nat.gcd t.1.natAbs t.2.1.natAbs) t.2.2.natAbs = 1 ∧
    t.2.1 ^ 2 - 4 * t.1 * t.2.2 = -(d : ℤ) ∧
    -t.1 < t.2.1 ∧ t.2.1 ≤ t.1 ∧ t.1 ≤ t.2.2 ∧ (t.1 = t.2.2 → 0 ≤ t.2.1);
  ((∃! t : ℤ × ℤ × ℤ, isReduced t) ↔ d ∈ ({3, 4, 7, 8, 11, 19, 43, 67, 163} : Finset ℕ))) := by
  intro d hd hf
  change (∃! t, HeegnerForm.Reduced d t) ↔ _
  simpa only [Finset.mem_insert, Finset.mem_singleton] using HeegnerForm.classification d hd hf
