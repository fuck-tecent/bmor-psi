import Conjectures.Goldbach.ZwsSharp.CubatureTreeWitness
import Conjectures.Goldbach.ZwsSharp.SharpCount

/- Adapted from Zhe Wei (nabla), A spectral proof of Chen’s theorem,
   Higgsinos/goldbach, revision 8e970333, chen-spectral/lean/SpectralChen.
   The conductor bound uses the verified CosetLograngeAp by OpenAI and
   goldbach-proofs contributors. Both sources are licensed under Apache-2.0. -/

theorem Conjectures.Goldbach.ZwsSharp : (by
  classical
  exact
    let S := fun N : ℕ =>
      2 * (⨅ n : ℕ, ∏ i ∈ Finset.range n, if (i+3).Prime then 1 - 1 / ((i:ℝ)+2)^2 else (1:ℝ)) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let count := fun (N : ℕ) (A : ℕ → Prop) =>
      ((Finset.range N).filter (fun p : ℕ => p.Prime ∧ 2 ≤ N-p ∧ A (N-p))).card
    let first := fun m : ℕ => m.primeFactorsList.length = 1
    let second := fun m : ℕ => m.primeFactorsList.length = 2
    let outside := fun (N m : ℕ) => (first m ∨ second m) ∧ ¬ (N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    (count N (outside N) : ℝ) + S N * (N : ℝ) / (74 * Real.log N ^ 2) < (count N first : ℝ) + count N second) := by
  exact SpectralChen.PaperCount.sharp_statement
    (SpectralChen.Endpoint.high_certified SpectralChen.Endpoint.Mesh.witness)
