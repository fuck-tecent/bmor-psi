import Conjectures.Goldbach.AssingBlomerLi2021UniformPrimesApBeyondRoot.EndLimit
import Conjectures.Goldbach.AssingBlomerLi2021UniformPrimesApBeyondRoot.MeshJoin

/-!
A uniform distribution estimate with moving residue, in the range of
Assing, Blomer and Li, Adv. Math. 393 (2021), 108076, Theorem 2.1.
We use the project proof of Dirichlet GRH from Main for the small conductors
and the verified spectral estimates for the dispersion bound.
-/

theorem Conjectures.Goldbach.AssingBlomerLi2021UniformPrimesApBeyondRoot : (letI := Classical.propDecidable;
∃ δ : ℝ, 0 < δ ∧ δ < (1 : ℝ) / 4 ∧
  ∀ A : ℝ, 0 < A →
    ∃ C_abl : ℝ, 0 < C_abl ∧
      ∀ (X Y Q₁ Q₂ : ℝ) (a : ℤ) (c c₀ : ℕ),
        4 ≤ X → 0 ≤ Y → Y < X →
        1 ≤ Q₁ → Q₁ ≤ Q₂ → Q₂ ≤ (X ^ (((1 : ℝ) / 2) + δ)) →
        a ≠ 0 → (Int.natAbs a : ℝ) ≤ (X ^ (1 + δ)) →
        1 ≤ c → (c : ℝ) ≤ (X ^ δ) → Nat.Coprime c₀ c →
        |∑ q ∈ (Finset.Icc ⌊Q₁⌋₊ ⌊Q₂⌋₊).filter
            (fun q : ℕ => 1 ≤ q ∧ Nat.Coprime q (Int.natAbs a) ∧ q % c = c₀ % c),
          ((∑ n ∈ (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter
              (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
              ArithmeticFunction.vonMangoldt n) -
           (1 / (Nat.totient q : ℝ)) *
             (∑ n ∈ (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter
               (fun n : ℕ => Nat.Coprime n q),
               ArithmeticFunction.vonMangoldt n))| ≤
          C_abl * X / ((Real.log X) ^ A)) := by
  exact ABL.settle ABL.Mesh.projected_bound
