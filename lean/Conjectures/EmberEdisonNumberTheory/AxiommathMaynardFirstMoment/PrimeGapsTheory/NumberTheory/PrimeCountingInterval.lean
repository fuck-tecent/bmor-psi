import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.NumberTheory.PrimeCounting

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.NumberTheory.PrimeCountingInterval (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

open Finset

namespace Nat

def primeCountingIoc (x y : ℕ) : ℕ := #{n ∈ Ioc x y | n.Prime}

theorem primesLE_sdiff_eq_filter_Ioc (x y : ℕ) :
    y.primesLE \ x.primesLE = {n ∈ Ioc x y | n.Prime} := by
  ext p
  by_cases hp : p.Prime <;>
    simp only [mem_sdiff, mem_primesLE, mem_filter, mem_Ioc, hp, and_true, and_false,
      not_false_eq_true]
  omega

theorem primeCountingIoc_add_primeCounting {x y : ℕ} (h : x ≤ y) :
    primeCountingIoc x y + x.primeCounting = y.primeCounting := by
  simpa only [primeCountingIoc, ← primesLE_sdiff_eq_filter_Ioc, primesLE_card_eq_primeCounting]
    using card_sdiff_add_card_eq_card (primesLE_mono h)

theorem primeCountingIoc_eq_sub (x y : ℕ) :
    primeCountingIoc x y = y.primeCounting - x.primeCounting := by
  rcases le_or_gt x y with h | h
  · have := primeCountingIoc_add_primeCounting h
    omega
  · simp [primeCountingIoc, Ioc_eq_empty_of_le h.le,
      Nat.sub_eq_zero_of_le (monotone_primeCounting h.le)]

theorem cast_primeCountingIoc {R : Type*} [AddGroupWithOne R] {x y : ℕ} (h : x ≤ y) :
    (primeCountingIoc x y : R) = y.primeCounting - x.primeCounting := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, primeCountingIoc_add_primeCounting h]

end Nat

def ZMod.primeCountingIoc (x y : ℕ) {q : ℕ} (a : ZMod q) : ℕ :=
  #{n ∈ Ioc x y | (n : ℕ).Prime ∧ n = a}


namespace Nat

noncomputable def primeCountingIocError (x y q : ℕ) : ℝ :=
  1 + ⨆ a : (ZMod q)ˣ, |((ZMod.primeCountingIoc x y (q := q) a) - (Nat.primeCountingIoc x y) / q.totient : ℝ)|

end Nat

namespace Nat

theorem primeCountingIocError_bddAbove (x y q : ℕ) [NeZero q] :
    BddAbove (Set.range fun a : (ZMod q)ˣ ↦ |((ZMod.primeCountingIoc x y (q := q) a) - (Nat.primeCountingIoc x y) / q.totient : ℝ)|) :=
  Set.Finite.bddAbove (Set.finite_range _)

theorem one_le_primeCountingIocError (x y q : ℕ) : 1 ≤ primeCountingIocError x y q :=
  le_add_of_nonneg_right <| Real.iSup_nonneg fun _ ↦ abs_nonneg _

theorem primeCountingIocError_nonneg (x y q : ℕ) : 0 ≤ primeCountingIocError x y q :=
  zero_le_one.trans (one_le_primeCountingIocError x y q)

theorem abs_sub_div_le_primeCountingIocError_sub_one (x y q : ℕ) [NeZero q] (a : (ZMod q)ˣ) :
    |((ZMod.primeCountingIoc x y (q := q) a) - (Nat.primeCountingIoc x y) / q.totient : ℝ)| ≤ primeCountingIocError x y q - 1 := by
  simpa [primeCountingIocError] using le_ciSup (primeCountingIocError_bddAbove x y q) a

end Nat
