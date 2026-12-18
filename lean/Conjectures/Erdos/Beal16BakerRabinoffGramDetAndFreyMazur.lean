import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Rat.Defs

open Matrix

private lemma gram_det (N : ℕ) (hN : 2 ≤ N) (d : ℤ) :
    (Matrix.of (fun i j : Fin (N-1) => if i = j then 2 * d else d)).det =
      (N : ℤ) * d ^ (N-1) := by
  let u : Fin (N-1) → ℤ := fun _ => 1
  have hm : Matrix.of (fun i j : Fin (N-1) => if i = j then 2 * d else d) =
      d • (1 + replicateCol Unit u * replicateRow Unit u) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.mul_apply, u, h, two_mul, mul_two]
  rw [hm, Matrix.det_smul, det_one_add_replicateCol_mul_replicateRow]
  have he : 1 + ((N - 1 : ℕ) : ℤ) = (N : ℤ) := by omega
  simp only [Fintype.card_fin, dotProduct, u, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, he]
  exact mul_comm _ _

theorem Conjectures.Erdos.Beal16BakerRabinoffGramDetAndFreyMazur : (
let bananaGramMatrix : (N : ℕ) → ℤ → Matrix (Fin (N - 1)) (Fin (N - 1)) ℤ :=
  fun N d => Matrix.of fun i j => if i = j then 2 * d else d
let IsPrimitiveBealSolution : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → Prop :=
  fun r q p x y z => x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ Int.gcd x y = 1 ∧ Int.gcd x z = 1 ∧ Int.gcd y z = 1 ∧ x ^ r + y ^ q = z ^ p
let bealRatio : ℕ → ℕ → ℤ → ℤ → ℚ := fun r q x y => -((y ^ q : ℤ) : ℚ) / ((x ^ r : ℤ) : ℚ)
∀ (isModularFamily : ℕ → ℕ → ℚ → Prop)
  (hasRealization : ℕ → ℕ → ℤ → ℤ → ℤ → Prop),
  let DarmonElim : Prop :=
    ∀ r q : ℕ, 2 ≤ r → r < q → Nat.Prime q → (r = 2 ∨ r = 3 ∨ Nat.Prime r) →
      ∀ E : Finset ℚ,
        (∀ t : ℚ, t ≠ 0 → t ≠ 1 → t ∉ E → isModularFamily r q t) →
        ∃ P : ℕ, ∃ E_all : Finset ℚ,
          ∀ p : ℕ, Nat.Prime p → P < p →
            ∀ x y z : ℤ, IsPrimitiveBealSolution r q p x y z →
              hasRealization r q x y z → bealRatio r q x y ∈ E_all
  ((∀ N : ℕ, 2 ≤ N → ∀ d : ℤ, Matrix.det (bananaGramMatrix N d) = (N : ℤ) * d ^ (N - 1)) → DarmonElim) →
  (∀ N : ℕ, 2 ≤ N → ∀ d : ℤ,
    Matrix.det (bananaGramMatrix N d) = (N : ℤ) * d ^ (N - 1) ∧
    (∀ p : ℤ, p ∣ d → ∀ i j : Fin (N - 1), p ∣ bananaGramMatrix N d i j)) ∧
  DarmonElim) := by
  dsimp only
  intro isModularFamily hasRealization bridge
  refine ⟨?_,bridge gram_det⟩
  intro N hN d
  refine ⟨gram_det N hN d,?_⟩
  intro p hd i j
  rw [Matrix.of_apply]
  split
  · exact dvd_mul_of_dvd_right hd _
  · exact hd
