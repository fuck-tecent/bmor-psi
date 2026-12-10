import Mathlib
import Main
import Conjectures.Goldbach.KcTargetCor112ListTargetSets.Analytic.SupBadSetCore

/-!
General-`(D, β, γ, k)` supremum-over-intervals bad-set reciprocal bound for
`L-goldbach-kc-target-cor112-list-target-sets`, discharging GRH via `Main.LFunction_eq_zero_re`.
-/

namespace GoldbachCor112

open scoped Classical

theorem sup_bad_set_reciprocal_small
    (hGRH : ∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0)
    (D β γ : ℝ) (hD : 0 ≤ D) (hβ : 0 ≤ β) (hβγ : β < γ)
    (k : ℕ) (hk : 6 + 4 * (D + γ) < (k : ℝ)) :
    ∃ Bmark : ℝ, max 2 (γ + 2) ≤ Bmark ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let L := Real.log (N : ℝ)
      let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ =>
        ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ L ^ ((7 : ℝ) ^ (i : ℕ) * Bmark) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * Bmark))
      let InA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1
      let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
      let R := fun (a : ℕ) (x y : ℝ) =>
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
          a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)),
          Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
      let Sa := fun a : ℕ => S * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
      let failsSup := fun a : ℕ =>
        ∃ x y : ℝ, 0 ≤ x ∧ x ≤ y ∧ y ≤ (N : ℝ) ∧
          L ^ (-(D + (γ - β) / 2)) * Sa a * (N : ℝ) / (a : ℝ) < |R a x y - Sa a * (y - x) / (a : ℝ)|
      ∑ a ∈ ((Finset.Icc 1 N).filter InA).filter failsSup, (1 : ℝ) / (a : ℝ) ≤
        L ^ (-((γ + β) / 2)) :=
  let _ := hGRH
  sup_bad_set_reciprocal_small_of_grh
    (fun Q _ χ s hs0 hs1 hz => LFunction_eq_zero_re Q χ s hs0 hs1 hz)
    D β γ hD hβ hβγ k hk

end GoldbachCor112
