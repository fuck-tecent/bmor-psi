import Mathlib
import Conjectures.Goldbach.TgfqtShort.FinalEstimate

theorem Conjectures.Goldbach.TgfqtShort : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    let L := fun (f : Polynomial K) => ∑ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a then (P.natDegree : ℝ) else 0
    let phi := fun (g : Polynomial K) => (Set.ncard {a : Polynomial K | a.degree < g.degree ∧ IsCoprime a g} : ℝ)
    ∀ (p : ℕ) [CharP K p], p.Prime → Odd p → (600 * Real.exp 1 * p : ℝ) ^ 2 < q →
    let δ := Real.logb q (Real.sqrt q / (600 * Real.exp 1 * p)) / 2
    ∃ B : ℝ, 0 < B ∧ ∀ (n m : ℕ) (g a : Polynomial K), 1 ≤ m → m ≤ 101*n/200 → M m g → Squarefree g → IsCoprime a g →
    |(∑ᶠ f : Polynomial K, if M n f ∧ g ∣ f-a then L f else 0) - q^n / phi g| ≤ B * q ^ ((1-δ) * ((n-m : ℕ) : ℝ))) := by
  classical
  intro K _ _ q M L phi p _ hp ho hq
  let _ : Fact p.Prime := ⟨hp⟩
  exact TgfqtShortProof.ProductFiber.uniform_ap (K := K) p ho hq
