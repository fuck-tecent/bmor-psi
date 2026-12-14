import Conjectures.EmberEdisonNumberTheory.SieveMomentExpansion.PrimeGapsTheory.Sieve.Common.Expansion
import Conjectures.EmberEdisonNumberTheory.SieveMomentExpansion.PrimeGapsTheory.Sieve.Common.SijOne
import Conjectures.EmberEdisonNumberTheory.SieveMomentExpansion.PrimeGapsTheory.Sieve.Common.SijD0_Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Axiom Math. All rights reserved.
https://github.com/AxiomMath/PrimeGapsLib
-/

theorem Conjectures.EmberEdisonNumberTheory.SieveMomentExpansion :
    (∀ (k : ℕ) (T : Finset ℕ) (h : Fin k → ℕ) (j : Fin k)
      (w : ℕ → ℝ) (D : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ),
      T.sum (fun n => if (n + h j).Prime then
        w n * ((D.filter (fun d => ∀ i : Fin k, d i ∣ n + h i)).sum lam) ^ 2
        else 0) =
      D.sum (fun d => D.sum (fun e => lam d * lam e *
        T.sum (fun n => if (n + h j).Prime ∧
          (∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i)
          then w n else 0)))) := by
  intro k T h j w D lam
  have hQ (n : ℕ) (d e : Fin k → ℕ) :
      ((∀ i : Fin k, d i ∣ n + h i) ∧ (∀ i : Fin k, e i ∣ n + h i)) ↔
        (∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i) := by
    constructor
    · intro hde i
      exact Nat.lcm_dvd (hde.1 i) (hde.2 i)
    · intro hd
      exact ⟨fun i => (Nat.dvd_lcm_left (d i) (e i)).trans (hd i),
        fun i => (Nat.dvd_lcm_right (d i) (e i)).trans (hd i)⟩
  exact PrimeGaps.Expansion.sum_ite_mul_sq T (fun n => (n + h j).Prime)
    w (fun n d => ∀ i : Fin k, d i ∣ n + h i) hQ D lam
