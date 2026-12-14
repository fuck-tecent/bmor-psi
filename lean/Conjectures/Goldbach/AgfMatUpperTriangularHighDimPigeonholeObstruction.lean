import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity

private lemma unique_even_diagonal {n : ℕ} {X : Matrix (Fin n) (Fin n) ℤ}
    (ht : X.IsUpperTriangular) (hp : X.det.natAbs.Prime)
    {i j : Fin n} (hi : (2 : ℤ) ∣ X i i) (hj : (2 : ℤ) ∣ X j j) : i = j := by
  by_contra h
  have hd : X i i * X j j ∣ X.det := by
    rw [Matrix.det_of_isUpperTriangular ht]
    simpa [h] using Finset.prod_dvd_prod_of_subset {i, j} Finset.univ
      (fun k => X k k) (Finset.subset_univ _)
  have hf : (4 : ℤ) ∣ X.det := (mul_dvd_mul hi hj).trans hd
  have he := (Nat.dvd_prime hp).mp (show 4 ∣ X.det.natAbs by omega)
  have : X.det.natAbs = 4 := by omega
  rw [this] at hp
  exact (by decide : ¬ Nat.Prime 4) hp

theorem Conjectures.Goldbach.AgfMatUpperTriangularHighDimPigeonholeObstruction : (by
  classical
  exact ∀ (n : ℕ), 3 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℤ,
    (∀ i : Fin n, Odd (A i i)) →
    ¬ ∃ X Y : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j : Fin n, j < i → X i j = 0 ∧ Y i j = 0) ∧
      X.det.natAbs.Prime ∧ Y.det.natAbs.Prime ∧
      X + Y = A) := by
  rintro n hn A ha ⟨X, Y, ht, hx, hy, rfl⟩
  have tx : X.IsUpperTriangular := fun i j h => (ht i j h).1
  have ty : Y.IsUpperTriangular := fun i j h => (ht i j h).2
  have cover (i : Fin n) : (2 : ℤ) ∣ X i i ∨ (2 : ℤ) ∣ Y i i := by
    have h : Odd (X i i + Y i i) := ha i
    rw [Int.odd_iff] at h
    omega
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hik : i ≠ k := by simp [i, k]
  have hjk : j ≠ k := by simp [j, k]
  rcases cover i with ai | bi <;> rcases cover j with aj | bj
  · exact hij (unique_even_diagonal tx hx ai aj)
  · exact (cover k).elim (fun h => hik (unique_even_diagonal tx hx ai h))
      (fun h => hjk (unique_even_diagonal ty hy bj h))
  · exact (cover k).elim (fun h => hjk (unique_even_diagonal tx hx aj h))
      (fun h => hik (unique_even_diagonal ty hy bi h))
  · exact hij (unique_even_diagonal ty hy bi bj)
