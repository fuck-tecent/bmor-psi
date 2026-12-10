import Mathlib
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Assembly

/-!
# Theorem 1.11 of Karalis--Cleveland (v4): shifts up to `x ^ θ`

The analytic input is the regular-shift engine of the verified module
`KcShiftCor132SumOverMultipliersRegular` (`KcShiftReg.cor132Sharp_assembled`, `KcShiftReg.massR`).
The files in the folder `KcShiftThm111LargeShiftV2` choose the parameters, identify the frozen
multiplier family with the engine family, count the family, and run the Markov argument.
Parts of `Family`, `Band` and `Count` adapt lemmas of the verified modules
`KcShiftSevenPrimeMultiplier` and `KcShiftAlmostEveryMultiplier`.
-/

theorem Conjectures.Goldbach.KcShiftThm111LargeShiftV2 : (let mult := fun (k : ℕ) (B x : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i; let mset := fun (k : ℕ) (B x : ℝ) => @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x)) (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1)); let S := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Sa := fun (N : ℤ) (a : ℕ) => S N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Rw := fun (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) => ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * Real.log (q : ℝ) else 0; let msetN := fun (k : ℕ) (B x : ℝ) (N : ℤ) => (mset k B x).filter (fun a => Nat.Coprime a N.natAbs); let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ; ∀ (D γ θ : ℝ), 0 ≤ D → 0 < γ → 0 < θ → θ < 1 / 2 → ∀ k : ℕ, 6 + 4 * (D + γ) < (k : ℝ) →
  ∃ B₅ : ℝ, 2 ≤ B₅ ∧ ∃ ζ : ℝ, 99 / 100 ≤ ζ ∧ ζ < 1 ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
    ((∀ B : ℝ, B₅ ≤ B → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧
        ((∀ x : ℝ, x₀ ≤ x → ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ → ¬ bad x ζ A₀ N.natAbs →
            (∀ u v : ℕ → ℝ, (∀ a ∈ msetN k B x N, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
              ∑ a ∈ msetN k B x N, |Rw x N a (u a) (v a) - Sa N a * (v a - u a) / (a : ℝ)| ≤ C * x * (Real.log x) ^ (-D - γ)) ∧
            (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ x →
              |∑ a ∈ msetN k B x N, Rw x N a u v - (v - u) * ∑ a ∈ msetN k B x N, Sa N a / (a : ℝ)| ≤ C * x * (Real.log x) ^ (-D - γ)) ∧
            (∃ E : Finset ℕ, E ⊆ msetN k B x N ∧ (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C * (Real.log x) ^ (-(γ / 2)) ∧
              ((E.card : ℝ) ≤ C * (Real.log (Real.log x)) ^ k * (Real.log x) ^ (-(γ / 2)) * ((msetN k B x N).card : ℝ)) ∧
              ∀ a ∈ msetN k B x N, a ∉ E → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ x →
                |Rw x N a u v - Sa N a * (v - u) / (a : ℝ)| ≤ (Real.log x) ^ (-D - γ / 2) * Sa N a * x / (a : ℝ))) ∧
         (∀ ε : ℝ, 0 < ε → ∃ x₁ : ℝ, x₀ ≤ x₁ ∧ ∀ x : ℝ, x₁ ≤ x → ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ → ¬ bad x ζ A₀ N.natAbs →
            |∑ a ∈ msetN k B x N, Sa N a / (a : ℝ) - (Real.log 2) ^ k * S N| ≤ ε * (Real.log 2) ^ k * S N)) ∧
     (∀ A : ℝ, 0 < A → ∃ x₂ : ℝ, 3 ≤ x₂ ∧ ∀ x : ℝ, x₂ ≤ x →
        (∀ Y : ℝ, 1 ≤ Y → Y ≤ x → ((@Finset.filter ℕ (bad x ζ A₀) (Classical.decPred (bad x ζ A₀)) (Finset.Icc 1 (Nat.floor Y))).card : ℝ) ≤ Y * (Real.log x) ^ (-A)) ∧
        (∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ x → (∏ p ∈ H.primeFactors, (p : ℝ)) ≤ (Real.log x) ^ A → ¬ bad x ζ A₀ H) ∧
        ((@Finset.filter ℕ (fun l : ℕ => Nat.Prime l ∧ bad x ζ A₀ (2 * l)) (Classical.decPred _) (Finset.Icc 1 (Nat.floor (x / 2)))).card : ℝ) ≤ Real.exp ((Real.log x) ^ (1 / 50 : ℝ)))))) :=
  KcT111.main KcShiftReg.cor132Sharp_assembled KcShiftReg.massR
