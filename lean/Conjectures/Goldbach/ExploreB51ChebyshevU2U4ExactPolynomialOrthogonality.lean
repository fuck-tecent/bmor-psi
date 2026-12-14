import Mathlib

namespace Conjectures.Goldbach.ExploreB51ChebyshevU2U4ExactPolynomialOrthogonalityAux

theorem cheb (N : ℕ) (hN : 0 < N) (x : Fin N → ℝ)
    (h2 : Finset.univ.sum (fun i : Fin N => 4 * (x i) ^ (2 : ℕ) - 1) = 0)
    (h4 : Finset.univ.sum (fun i : Fin N => 16 * (x i) ^ (4 : ℕ) - 12 * (x i) ^ (2 : ℕ) + 1) = 0) :
    (Finset.univ.sum (fun i : Fin N => (x i) ^ (2 : ℕ))) / (N : ℝ) = 1 / 4 ∧
    (Finset.univ.sum (fun i : Fin N => (x i) ^ (4 : ℕ))) / (N : ℝ) = 1 / 8 ∧
    (Finset.univ.sum (fun i : Fin N => (4 * (x i) ^ (2 : ℕ) - 1) ^ (2 : ℕ))) / (N : ℝ) = 1 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have a2 : Finset.univ.sum (fun i : Fin N => 4 * (x i) ^ (2 : ℕ) - 1) =
      4 * Finset.univ.sum (fun i : Fin N => (x i) ^ (2 : ℕ)) - (N : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have a4 : Finset.univ.sum (fun i : Fin N => 16 * (x i) ^ (4 : ℕ) - 12 * (x i) ^ (2 : ℕ) + 1) =
      16 * Finset.univ.sum (fun i : Fin N => (x i) ^ (4 : ℕ)) -
        12 * Finset.univ.sum (fun i : Fin N => (x i) ^ (2 : ℕ)) + (N : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have a5 : Finset.univ.sum (fun i : Fin N => (4 * (x i) ^ (2 : ℕ) - 1) ^ (2 : ℕ)) =
      16 * Finset.univ.sum (fun i : Fin N => (x i) ^ (4 : ℕ)) -
        8 * Finset.univ.sum (fun i : Fin N => (x i) ^ (2 : ℕ)) + (N : ℝ) := by
    have h1 : ∀ i : Fin N, (4 * (x i) ^ (2 : ℕ) - 1) ^ (2 : ℕ) =
        16 * (x i) ^ (4 : ℕ) - 8 * (x i) ^ (2 : ℕ) + 1 := fun i => by ring
    simp only [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [a2] at h2
  rw [a4] at h4
  rw [a5]
  generalize Finset.univ.sum (fun i : Fin N => (x i) ^ (2 : ℕ)) = A at h2 h4 ⊢
  generalize Finset.univ.sum (fun i : Fin N => (x i) ^ (4 : ℕ)) = B at h4 ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_iff hN0.ne']
    linarith
  · rw [div_eq_iff hN0.ne']
    linarith
  · rw [div_eq_iff hN0.ne']
    linarith

end Conjectures.Goldbach.ExploreB51ChebyshevU2U4ExactPolynomialOrthogonalityAux

theorem Conjectures.Goldbach.ExploreB51ChebyshevU2U4ExactPolynomialOrthogonality : (letI := Classical.propDecidable;
∀ (N : ℕ), 0 < N → ∀ (x : Fin N → ℝ),
  let U0 : ℝ → ℝ := fun _ => 1
  let U2 : ℝ → ℝ := fun t => 4 * t ^ (2 : ℕ) - 1
  let U4 : ℝ → ℝ := fun t => 16 * t ^ (4 : ℕ) - 12 * t ^ (2 : ℕ) + 1
  (∀ t : ℝ, t ^ (4 : ℕ) = U4 t / 16 + 3 * U2 t / 16 + U0 t / 8) ∧
  (∀ t : ℝ, (U2 t) ^ (2 : ℕ) = U4 t + U2 t + U0 t) ∧
  (Finset.univ.sum (fun i : Fin N => U2 (x i)) = 0 →
   Finset.univ.sum (fun i : Fin N => U4 (x i)) = 0 →
   (Finset.univ.sum (fun i : Fin N => (x i) ^ (4 : ℕ))) / (N : ℝ) = 1 / 8 ∧
   (Finset.univ.sum (fun i : Fin N => (U2 (x i)) ^ (2 : ℕ))) / (N : ℝ) = 1)) := by
  intro N hN x U0 U2 U4
  refine ⟨fun t => ?_, fun t => ?_, fun h2 h4 => ?_⟩
  · show t ^ (4 : ℕ) = (16 * t ^ (4 : ℕ) - 12 * t ^ (2 : ℕ) + 1) / 16 + 3 * (4 * t ^ (2 : ℕ) - 1) / 16 + 1 / 8
    ring
  · show (4 * t ^ (2 : ℕ) - 1) ^ (2 : ℕ) = (16 * t ^ (4 : ℕ) - 12 * t ^ (2 : ℕ) + 1) + (4 * t ^ (2 : ℕ) - 1) + 1
    ring
  · have h := Conjectures.Goldbach.ExploreB51ChebyshevU2U4ExactPolynomialOrthogonalityAux.cheb N hN x h2 h4
    exact ⟨h.2.1, h.2.2⟩
