import Conjectures.Erdos.P725.Gurvits.ProductPolynomial
import Conjectures.Erdos.P725.ProductAsymptotics

open LatinAsymptotics

theorem Conjectures.Goldbach.EgorychevFalikman1981VanDerWaerdenPermanent : (letI := Classical.propDecidable;
∀ (n : ℕ), 1 ≤ n →
  ∀ (A : Fin n → Fin n → ℝ),
    (∀ i j, 0 ≤ A i j) →
    (∀ i, (∑ j : Fin n, A i j) = 1) →
    (∀ j, (∑ i : Fin n, A i j) = 1) →
    (Nat.factorial n : ℝ) / (n : ℝ) ^ n ≤
    ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)) := by
  classical
  intro n _ A hnonneg hrow hcol
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => A j i
  have hB : B ∈ doublyStochastic ℝ (Fin n) :=
    mem_doublyStochastic_iff_sum.mpr ⟨fun i j => hnonneg j i, hcol, hrow⟩
  have h := gurvits_permanent B hB n (fun j => by
    simpa using (Finset.card_filter_le Finset.univ (fun i => B i j ≠ 0)))
  simp only [min_eq_left (Nat.succ_le_of_lt (Fin.isLt _))] at h
  rw [Fin.prod_univ_eq_prod_range (fun i => gurvitsG (i + 1)) n,
    prod_gurvitsG_range] at h
  unfold Matrix.permanent at h
  dsimp only [B] at h
  convert h using 1 <;> congr!
