import Mathlib
import Conjectures.Goldbach.KcRadicalWeightedAsymptotic.EdgeAndAssembly

theorem Conjectures.Goldbach.KcRadicalWeightedAsymptotic : (by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let S : ℕ → ℝ := fun N => 2 * C₀ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let P : ℕ → ℝ → ℕ → Finset ℕ := fun N B i =>
      (Finset.Icc 1 ⌈(Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ (i : ℝ) * B)⌉₊).filter (fun p =>
        Nat.Prime p ∧ (Real.log (N : ℝ)) ^ ((7 : ℝ) ^ (i : ℝ) * B) < (p : ℝ) ∧
          (p : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ (i : ℝ) * B) ∧ ¬ p ∣ N)
    let A : ℕ → ℝ → ℕ → Finset ℕ := fun k B N =>
      (Fintype.piFinset (fun i : Fin k => P N B i.val)).image (fun f => ∏ i : Fin k, f i)
    let W : ℕ → ℕ → ℝ := fun N a =>
      ∑ q ∈ Finset.Icc 1 N, if a * q ≤ N ∧ Nat.Prime q ∧ Nat.Prime (N - a * q) then
        Real.log ((N - a * q : ℕ) : ℝ) * Real.log (q : ℝ) else 0
    let M : ℕ → ℝ → ℕ → ℝ := fun k B N =>
      S N * (N : ℝ) * ∑ a ∈ A k B N, (1 / (a : ℝ)) * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
    ∀ k : ℕ, 8 ≤ k → ∃ B : ℝ, 2 ≤ B ∧ ∀ As : ℝ, 1 ≤ As → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → Even N → rad N ≤ (Real.log (N : ℝ)) ^ As →
      let lhs := ∑ a ∈ A k B N, W N a
      |lhs - M k B N| ≤ ε * M k B N ∧
      |lhs - (Real.log 2) ^ k * S N * (N : ℝ)| ≤ ε * ((Real.log 2) ^ k * S N * (N : ℝ))) := by
  classical
  dsimp only
  intro k hk
  obtain ⟨B, hB, hmain⟩ := KcRadWAsym.main_asymptotic_k8 k hk
  refine ⟨B, hB, fun _As _hAs ε hε => ?_⟩
  obtain ⟨N₀, hN₀, hN⟩ := hmain ε hε
  refine ⟨N₀, hN₀, fun N hge hEven _hrad => ?_⟩
  have hS :
      2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
      KcSieveInterior.SN N := by
    unfold KcSieveInterior.SN
    congr 1
    rw [Finset.prod_filter]
  simpa only [hS, KcRadWAsym.Afrozen, KcRadWAsym.Pfrozen, KcRadWAsym.Wfrozen] using hN N hge hEven
