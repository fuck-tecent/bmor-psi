import Mathlib
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardTransforms

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathMaynardCoordinateSupportBound :
    (∀ (k : ℕ) (R : ℝ) (W : ℕ) (l : (Fin k → ℕ) →₀ ℝ),
    l.HasPermissibleSupport ⌊R⌋₊ W →
    ∀ (d : Fin k → ℕ) (i : Fin k) (n : ℕ),
      l d ≠ 0 → n ∣ d i → Squarefree (d i) → (n : ℝ) ≤ R) := by
  intro k R W l hSS d i n hld hdvd hsqd
  have hprodNat := hSS.prod_lt_R_of_ne_zero hld
  have hsqprod := hSS.squarefree_prod_of_ne_zero hld
  have hfloorpos : 0 < ⌊R⌋₊ :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hsqprod.ne_zero) hprodNat
  have hn : n ≤ ∏ j, d j :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hsqd.ne_zero) hdvd).trans <|
      Nat.le_of_dvd (Nat.pos_of_ne_zero hsqprod.ne_zero) <|
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  exact le_trans (by exact_mod_cast hn.trans hprodNat)
    (Nat.floor_le (Nat.pos_of_floor_pos hfloorpos).le)
