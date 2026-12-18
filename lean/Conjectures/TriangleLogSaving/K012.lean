import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

open scoped BigOperators Classical

theorem Conjectures.TriangleLogSaving.K012 :
    ∀ (B : ℕ) (m : Fin B → ℕ)
      (p : ∀ b : Fin B, Finset (Fin (m b)) → ℝ)
      (detK : ∀ b : Fin B, Finset (Fin (m b)) → ℝ),
      (∀ b : Fin B, (∀ S : Finset (Fin (m b)), 0 ≤ p b S) ∧
        (∑ S : Finset (Fin (m b)), p b S) = 1) →
      (∀ b : Fin B, ∀ A : Finset (Fin (m b)),
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (m b)) => A ⊆ S), p b S) = detK b A) →
      (∀ S : ∀ b : Fin B, Finset (Fin (m b)), 0 ≤ ∏ b : Fin B, p b (S b)) ∧
      (∑ S : (∀ b : Fin B, Finset (Fin (m b))), ∏ b : Fin B, p b (S b)) = 1 ∧
      (∀ A : ∀ b : Fin B, Finset (Fin (m b)),
        (∑ S ∈ Finset.univ.filter
          (fun S : (∀ b : Fin B, Finset (Fin (m b))) => ∀ b, A b ⊆ S b),
          ∏ b : Fin B, p b (S b))
        = ∏ b : Fin B, detK b (A b)) := by
  intro B m p detK hp hdet
  refine ⟨?_, ?_, ?_⟩
  · intro S
    exact Finset.prod_nonneg (fun b _ => (hp b).1 (S b))
  · have h := (Finset.prod_univ_sum
        (fun b : Fin B => (Finset.univ : Finset (Finset (Fin (m b)))))
        (fun b (S : Finset (Fin (m b))) => p b S)).symm
    rw [Fintype.piFinset_univ] at h
    rw [h]
    simp [hp]
  · intro A
    let t : ∀ b : Fin B, Finset (Finset (Fin (m b))) := fun b =>
      Finset.univ.filter (fun S : Finset (Fin (m b)) => A b ⊆ S)
    have hpi : Fintype.piFinset t =
        Finset.univ.filter (fun S : (∀ b : Fin B, Finset (Fin (m b))) => ∀ b, A b ⊆ S b) := by
      ext S
      simp [Fintype.mem_piFinset, t]
    have h := (Finset.prod_univ_sum t (fun b (S : Finset (Fin (m b))) => p b S)).symm
    rw [hpi] at h
    rw [h]
    apply Finset.prod_congr rfl
    intro b hb
    exact hdet b (A b)
