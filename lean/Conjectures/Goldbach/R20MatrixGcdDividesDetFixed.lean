import Mathlib

theorem Conjectures.Goldbach.R20MatrixGcdDividesDetFixed : (by
    classical
    exact ∀ (n : ℕ) (_ : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ),
      (Finset.univ.gcd (fun x : Fin n × Fin n => A x.1 x.2)) ∣ A.det) := by
  intro n hn A
  have hdiv : ∀ i j : Fin n, (Finset.univ.gcd (fun x : Fin n × Fin n => A x.1 x.2)) ∣ A i j :=
    fun i j => Finset.gcd_dvd (Finset.mem_univ (i, j))
  rw [Matrix.det_apply]
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact (hdiv (σ i0) i0).trans
    (Finset.dvd_prod_of_mem (fun i => A (σ i) i) (Finset.mem_univ i0))
