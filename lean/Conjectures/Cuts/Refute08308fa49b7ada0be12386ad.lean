import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum

theorem Conjectures.Cuts.Refute08308fa49b7ada0be12386ad : ¬ (∀ (m : ℕ) (p : Finset (Fin m) → ℝ) (K H : Fin m → Fin m → ℂ) (ρ : Fin m → ℝ),
  (∀ S, 0 ≤ p S) → (∑ S : Finset (Fin m), p S) = 1 →
  (∀ i j, K i j = starRingEnd ℂ (K j i)) →
  (∀ i, (∑ S : Finset (Fin m), if i ∈ S then p S else 0) = ρ i) →
  (∀ i j, i ≠ j →
    (∑ S : Finset (Fin m), if i ∈ S ∧ j ∈ S then p S else 0) = ρ i * ρ j - ‖K i j‖ ^ 2) →
  (∑ S : Finset (Fin m), ((p S : ℝ) : ℂ) *
      (∑ i : Fin m, ∑ j : Fin m, if i ∈ S ∧ j ∈ S then H i j else 0))
    - (∑ i : Fin m, ∑ j : Fin m, H i j * ((ρ i * ρ j : ℝ) : ℂ))
    = (∑ i : Fin m, H i i * ((ρ i : ℝ) : ℂ))
      - (∑ i : Fin m, ∑ j : Fin m, H i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ)) ∧
  ((∑ i : Fin m, H i i * ((ρ i : ℝ) : ℂ))
      - (∑ i : Fin m, ∑ j : Fin m, H i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ)))
    = (∑ i : Fin m, H i i * ((ρ i - ∑ j : Fin m, ‖K i j‖ ^ 2 : ℝ) : ℂ))
      + (1 / 2 : ℂ) * (∑ i : Fin m, ∑ j : Fin m,
          (H i i + H j j - H i j - H j i) * ((‖K i j‖ ^ 2 : ℝ) : ℂ))) := by
  intro h
  let p : Finset (Fin 1) → ℝ := fun S => if S = Finset.univ then 1 else 0
  let K : Fin 1 → Fin 1 → ℂ := fun _ _ => 0
  let H : Fin 1 → Fin 1 → ℂ := fun _ _ => 1
  let ρ : Fin 1 → ℝ := fun _ => 1
  have hp_nn : ∀ S : Finset (Fin 1), 0 ≤ p S := by
    intro S; dsimp only [p]; split_ifs <;> norm_num
  have hp_sum : (∑ S : Finset (Fin 1), p S) = 1 := by
    rw [Finset.sum_eq_single (Finset.univ : Finset (Fin 1))]
    · simp [p]
    · intro S _ hS; simp only [p, hS, ↓reduceIte]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hK_sym : ∀ i j : Fin 1, K i j = starRingEnd ℂ (K j i) := by
    intro i j; simp [K]
  have h1pt : ∀ i : Fin 1, (∑ S : Finset (Fin 1), if i ∈ S then p S else 0) = ρ i := by
    intro i
    rw [Finset.sum_eq_single (Finset.univ : Finset (Fin 1))]
    · simp only [Finset.mem_univ, ↓reduceIte, p, ρ]
    · intro S _ hS
      simp only [p, hS, ↓reduceIte, ite_self]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have h2pt : ∀ i j : Fin 1, i ≠ j →
      (∑ S : Finset (Fin 1), if i ∈ S ∧ j ∈ S then p S else 0) = ρ i * ρ j - ‖K i j‖ ^ 2 := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  have hres := (h 1 p K H ρ hp_nn hp_sum hK_sym h1pt h2pt).1
  have hlhs1 : (∑ S : Finset (Fin 1), ((p S : ℝ) : ℂ) *
      (∑ i : Fin 1, ∑ j : Fin 1, if i ∈ S ∧ j ∈ S then H i j else 0)) = 1 := by
    rw [Finset.sum_eq_single (Finset.univ : Finset (Fin 1))]
    · simp only [p, ↓reduceIte, Complex.ofReal_one, one_mul, Finset.mem_univ, and_self, H,
        Fin.sum_univ_one]
    · intro S _ hS
      simp only [p, hS, ↓reduceIte, Complex.ofReal_zero, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hlhs2 : (∑ i : Fin 1, ∑ j : Fin 1, H i j * ((ρ i * ρ j : ℝ) : ℂ)) = 1 := by
    simp only [H, ρ, Fin.sum_univ_one, mul_one, Complex.ofReal_one]
  have hrhs1 : (∑ i : Fin 1, H i i * ((ρ i : ℝ) : ℂ)) = 1 := by
    simp only [H, ρ, Fin.sum_univ_one, Complex.ofReal_one, mul_one]
  have hrhs2 : (∑ i : Fin 1, ∑ j : Fin 1, H i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    simp only [H, K, Fin.sum_univ_one, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      Complex.ofReal_zero, mul_zero]
  rw [hlhs1, hlhs2, hrhs1, hrhs2] at hres
  norm_num at hres
