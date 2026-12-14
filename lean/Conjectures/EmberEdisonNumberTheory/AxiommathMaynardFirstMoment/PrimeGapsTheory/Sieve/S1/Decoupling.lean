import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardFirstMoment.PrimeGapsTheory.Sieve.Common.Decoupling

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.Sieve.S1.Decoupling (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

open scoped ArithmeticFunction.Moebius

open scoped BigOperators

namespace PrimeGaps
namespace LemS1RestrictSij

noncomputable def T {k : ℕ} (lam : (Fin k → ℕ) → ℝ)
    (u : Fin k → ℕ) (s : Fin k → Fin k → ℕ) (d e : Fin k → ℕ) : ℝ :=
  (∏ i, (Nat.totient (u i) : ℝ)) *
  (∏ p ∈ (Finset.univ.offDiag : Finset (Fin k × Fin k)),
      ((μ (s p.1 p.2) : ℤ) : ℝ)) *
  (lam d * lam e / (((∏ i, d i) : ℕ) * ((∏ i, e i) : ℕ)))

noncomputable def SigmaFull {k : ℕ} (D : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, ∑ u ∈ uDomain d e, ∑ s ∈ sDomain d e, T lam u s d e

theorem lem_S1_mobius_coprime {k : ℕ} (D : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) :
    (∑ d ∈ D, ∑ e ∈ D, (∑ u ∈ Fintype.piFinset (fun i ↦ (Nat.gcd (d i) (e i)).divisors),
            (∏ i, (Nat.totient (u i) : ℝ))) * (if (∀ i j, i ≠ j → Nat.Coprime (d i) (e j))
            then lam d * lam e / (∏ i, ((d i : ℝ) * e i)) else 0)) = SigmaFull D lam := by
  unfold SigmaFull
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [uDomain]
  have hK : ∀ u : Fin k → ℕ, (∑ s ∈ sDomain d e, T lam u s d e) = (∏ i, (Nat.totient (u i) : ℝ)) *
        (lam d * lam e / (((∏ i, d i) : ℕ) * ((∏ i, e i) : ℕ))) *
        (if (∀ i j, i ≠ j → Nat.Coprime (d i) (e j)) then (1 : ℝ) else 0) := by
    intro u
    unfold T
    rw [← Finset.sum_mul, ← Finset.mul_sum, msum d e]
    ring
  rw [Finset.sum_congr rfl fun u _ ↦ hK u, ← Finset.sum_mul, ← Finset.sum_mul]
  have hden : (∏ i, ((d i : ℝ) * e i)) = (((∏ i, d i) : ℕ) * ((∏ i, e i) : ℕ) : ℝ) := by
    push_cast
    rw [Finset.prod_mul_distrib]
  by_cases hP : ∀ i j, i ≠ j → Nat.Coprime (d i) (e j)
  · rw [if_pos hP, if_pos hP, mul_one, hden]
  · rw [if_neg hP, if_neg hP, mul_zero, mul_zero]

end LemS1RestrictSij

end PrimeGaps
