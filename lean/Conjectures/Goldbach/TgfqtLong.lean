import Mathlib
import Conjectures.Goldbach.TgfqtLong.Descent

theorem Conjectures.Goldbach.TgfqtLong : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    let L := fun (f : Polynomial K) => ∑ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a then (P.natDegree : ℝ) else 0
    let mu := fun (f : Polynomial K) => if Squarefree f then (-1 : ℝ) ^ Set.ncard {P : Polynomial K | P.Monic ∧ Irreducible P ∧ P ∣ f} else 0
    let term := fun (n : ℕ) (h : Polynomial K) (j : ℕ) =>
      (j : ℝ) * ∑ᶠ C : Polynomial K, if M j C ∧ IsCoprime C h then
        mu C * (∑ᶠ b : Polynomial K, if M (n-j) b ∧ IsCoprime b h then L (h+C*b) else 0)
      else 0
    ∀ (p : ℕ) [CharP K p], p.Prime → Odd p → (600 * Real.exp 1 * p : ℝ) ^ 2 < q →
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
    ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 → h.natDegree < n →
    |∑ j ∈ Finset.Ioc (101*n/200) n, term n h j| ≤ B * (n:ℝ)^4 * q ^ ((1-c) * n)) := by
  exact TgfqtLongProof.link TgfqtLongProof.Polar.Forms.Glass.comparison
