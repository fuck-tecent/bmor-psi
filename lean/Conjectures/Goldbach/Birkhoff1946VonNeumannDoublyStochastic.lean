import Mathlib

namespace BkHelp

theorem aux (n : ℕ) (A : Fin n → Fin n → ℝ)
    (h0 : ∀ i j, 0 ≤ A i j) (hr : ∀ i, (∑ j : Fin n, A i j) = 1)
    (hc : ∀ j, (∑ i : Fin n, A i j) = 1) :
    ∃ (w : Equiv.Perm (Fin n) → ℝ), (∀ σ, 0 ≤ w σ) ∧ (∑ σ : Equiv.Perm (Fin n), w σ) = 1 ∧
      ∀ i j : Fin n, A i j = ∑ σ : Equiv.Perm (Fin n), if σ i = j then w σ else 0 := by
  have hM : Matrix.of A ∈ doublyStochastic ℝ (Fin n) :=
    mem_doublyStochastic_iff_sum.mpr ⟨h0, hr, hc⟩
  obtain ⟨w, hw0, hw1, hw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  refine ⟨w, hw0, hw1, fun i j => ?_⟩
  have h2 : A i j = (∑ σ, w σ • Equiv.Perm.permMatrix ℝ σ) i j :=
    (congrFun (congrFun hw i) j).symm
  rw [h2, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

end BkHelp

open BkHelp in
theorem Conjectures.Goldbach.Birkhoff1946VonNeumannDoublyStochastic : (
letI := Classical.propDecidable;
∀ (n : ℕ) (A : Fin n → Fin n → ℝ),
  (∀ i j, 0 ≤ A i j) →
  (∀ i, (∑ j : Fin n, A i j) = 1) →
  (∀ j, (∑ i : Fin n, A i j) = 1) →
  ∃ (w : Equiv.Perm (Fin n) → ℝ),
    (∀ σ, 0 ≤ w σ) ∧
    (∑ σ : Equiv.Perm (Fin n), w σ) = 1 ∧
    ∀ i j : Fin n, A i j = ∑ σ : Equiv.Perm (Fin n), if σ i = j then w σ else 0
) := by
  intro n A h0 hr hc
  obtain ⟨w, hw0, hw1, hw⟩ := aux n A h0 hr hc
  refine ⟨w, hw0, ?_, fun i j => ?_⟩
  · convert hw1
  · rw [hw i j]
    convert rfl
