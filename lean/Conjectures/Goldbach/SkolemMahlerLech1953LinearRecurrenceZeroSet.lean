import Conjectures.Goldbach.SkolemMahlerLech1953LinearRecurrenceZeroSet.IntegerCore
import Conjectures.Goldbach.SkolemMahlerLech1953LinearRecurrenceZeroSet.Progressions

theorem Conjectures.Goldbach.SkolemMahlerLech1953LinearRecurrenceZeroSet : (letI := Classical.propDecidable;
∀ (k : ℕ) (c : Fin k → ℤ) (u : ℕ → ℤ), 1 ≤ k →
  (∀ n : ℕ, u (n + k) = Finset.sum Finset.univ (fun j : Fin k => c j * u (n + j.1))) →
  ∃ (F : Finset ℕ) (n0 M : ℕ) (R : Finset ℕ),
    0 < M ∧ (∀ r ∈ R, r < M) ∧
    ∀ n : ℕ, u n = 0 ↔ (n ∈ F ∨ (n0 ≤ n ∧ n % M ∈ R))) := by
  intro k c u hk hrec
  let c' : ℕ → ℤ := fun i => if hi : i < k then c ⟨i,hi⟩ else 0
  have hrec' (n : ℕ) : u (n + k) =
      ∑ i ∈ Finset.range k, c' i * u (n + i) := by
    rw [hrec n, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [c',i.isLt]
  obtain ⟨F,P,hP,hZ⟩ := MetaMathlibExt.skolemMahlerLechInt k c' u hrec'
  exact Dot.SML.progression_union_normal_form {n | u n = 0} F P hP hZ
