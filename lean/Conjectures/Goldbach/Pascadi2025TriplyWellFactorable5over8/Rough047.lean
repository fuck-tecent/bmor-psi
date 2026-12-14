import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Zero046

-- Fixed-residue adaptation of RoughHighInput.
open Finset Filter Real TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical

namespace Pascal.Rough

noncomputable section

 
def ColumnFactor (a X : ℕ) (f : ℕ → ℝ) : Prop :=
  (∀ n, |f n| ≤ 1) ∧ (∀ n, f n ≠ 0 → n ∈ Icc X (2*X) ∧ Odd n ∧ n.Coprime a)

 
def HighDyadic (a : ℕ) (η ε δ : ℝ) (P : ℕ) : Prop :=
  ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
    ∀ M N i j k : ℕ,
      let Q : ℕ := 2^i
      let R : ℕ := 2^j
      let S : ℕ := 2^k
      let n := log (N:ℝ)/log (H:ℝ)
      0 < M → 0 < N → (H:ℝ)^(59/1000:ℝ) ≤ N → (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ) →
      M*N ≤ H → (H:ℝ)/log H^P ≤ (M:ℝ)*N →
      (Q:ℝ) ≤ (H:ℝ)^(n-η/4) → (R:ℝ) ≤ (H:ℝ)^(3/8-n) →
      (S:ℝ) ≤ (H:ℝ)^(1/4-η/2) → (H:ℝ)^(1/2-ε) ≤ ((8*Q*R*S:ℕ):ℝ) →
      4*(R*S) ≤ H → ∀ mods : Finset ℕ, mods ⊆ Icc Q (2*Q) →
      (∀ q ∈ mods, q.Coprime a) →
      ∀ ρ σ F : ℕ → ℝ, ColumnFactor a R ρ → ColumnFactor a S σ →
      let β := splitWeight R S (fun r s => (ρ r:ℂ)*(σ s:ℂ))
      ColumnWeight H R S 1 K β → (∀ t ∈ bulkT R S, β t ≠ 0 → t.Coprime a) →
      ShortWeight H N K F →
      (∑ q ∈ mods, ‖weightedPairs N (bulkT R S) β F q (pairCount a M) -
        Zero.goodZero M N (bulkT R S) β F q‖) ≤ (M:ℝ)*N^2/(Q*(H:ℝ)^δ)

end

end Pascal.Rough
