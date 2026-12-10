import Mathlib
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2
import Conjectures.Goldbach.KcShiftCor112LargeShiftV2.Assembly

/-!
# Corollary 1.12 of Karalis--Cleveland (v4): counting form, shifts up to `x ^ θ`

Deduced from Theorem 1.11 (the verified module `KcShiftThm111LargeShiftV2`) with `D = 0`:
the logarithmic weights are removed by comparing `log p * log q` with `(log x) ^ 2` for
primes above `x / (log x) ^ 3`, and the primes below that point are counted trivially.
Parts of `Count` adapt lemmas of the verified module `KcShiftAlmostEveryMultiplier`.
-/

theorem Conjectures.Goldbach.KcShiftCor112LargeShiftV2 : (let mult := fun (k : ℕ) (B x : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i; let mset := fun (k : ℕ) (B x : ℝ) => @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x)) (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1)); let S := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Sa := fun (N : ℤ) (a : ℕ) => S N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let msetN := fun (k : ℕ) (B x : ℝ) (N : ℤ) => (mset k B x).filter (fun a => Nat.Coprime a N.natAbs); let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ; let cnt := fun (x : ℝ) (N : ℤ) (a : ℕ) => @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) (Classical.decPred _) (Finset.range (Nat.floor x + 1)); let cntP := fun (k : ℕ) (B x : ℝ) (N : ℤ) (u v : ℝ) => @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v ∧ ∃ a ∈ msetN k B x N, ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) (Classical.decPred _) (Finset.range (Nat.floor x + 1)); ∀ k : ℕ, 7 ≤ k → ∀ γ θ : ℝ, 0 < γ → γ ≤ 1 → γ < ((k : ℝ) - 6) / 4 → 0 < θ → θ < 1 / 2 →
  ∃ B₅ : ℝ, 2 ≤ B₅ ∧ ∃ ζ : ℝ, 99 / 100 ≤ ζ ∧ ζ < 1 ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
    ∀ B : ℝ, B₅ ≤ B → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ → ¬ bad x ζ A₀ N.natAbs →
        (|(((cntP k B x N 0 x).card : ℝ)) - (∑ a ∈ msetN k B x N, Sa N a / (a : ℝ)) * x / (Real.log x) ^ 2| ≤
          C * (Real.log x) ^ (-(γ / 2)) * (∑ a ∈ msetN k B x N, Sa N a / (a : ℝ)) * x / (Real.log x) ^ 2) ∧
        (∃ E : Finset ℕ, E ⊆ msetN k B x N ∧ (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C * (Real.log x) ^ (-(γ / 2)) ∧
          ((E.card : ℝ) ≤ C * (Real.log (Real.log x)) ^ k * (Real.log x) ^ (-(γ / 2)) * ((msetN k B x N).card : ℝ)) ∧
          ∀ a ∈ msetN k B x N, a ∉ E →
            |(((cnt x N a).card : ℝ)) - Sa N a * x / ((a : ℝ) * (Real.log x) ^ 2)| ≤ C * (Real.log x) ^ (-(γ / 2)) * Sa N a * x / ((a : ℝ) * (Real.log x) ^ 2))) :=
  KcC112.main Conjectures.Goldbach.KcShiftThm111LargeShiftV2
