import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
New formalization of the short-side witness for the Type-I clearance of Visio-Vanitas.
Upstream repository: https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit
Upstream revision: 45d84ca2e8d1cbf91c205cdf0f42d087002edae4
Upstream file: verification/pkg3_typeI_and_obstructions/verify_z9_typeI_clearance.py
The upstream repository carries only the Python certificate for this finite witness.
-/

open scoped BigOperators

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.EmberEdisonNumberTheory.VisioZ9ShortSidePrimorialWitness :
    (let N : ℕ := 30030
     let M : ℕ := 342
     let L : ℕ := 11
     let rows : Finset ℕ := (Finset.Ioc M (2 * M)).filter (fun m => m % 2 = 1)
     let cols : Finset ℕ := (Finset.Ico L (2 * L)).filter (fun n => n % 2 = 1)
     let a (m n : ℕ) : ℤ := (if 33 ∣ N - m * n then 1 else 0) + (if 39 ∣ N - m * n then 1 else 0)
     let s (m : ℕ) : ℤ := ∑ n ∈ cols, a m n * (3 * (ArithmeticFunction.moebius n : ℤ) + 1)
     rows.card = 171 ∧ cols.card = 6 ∧
     (∑ n ∈ cols, (ArithmeticFunction.moebius n : ℤ)) = -2 ∧
     (∀ m ∈ rows, Nat.Coprime m 143 → s m = if 3 ∣ m then -4 else 0) ∧
     (rows.filter (fun m => Nat.Coprime m 143 ∧ ¬ 3 ∣ m)).card = 96 ∧
     (rows.filter (fun m => Nat.Coprime m 143 ∧ 3 ∣ m)).card = 48 ∧
     (∑ m ∈ rows, (171 * s m + 64) ^ 2) = 171 * 329696 ∧
     (∑ m ∈ rows, ((s m : ℚ) / 3 + 64 / 513) ^ 2) / 171 = 329696 / 263169 ∧
     (8192 : ℚ) / 29241 ≤ 329696 / 263169 ∧
     (96 * 48 : ℚ) / 171 ^ 2 * (2 * (-1 - (-1 / 3 : ℚ))) ^ 2 = 8192 / 29241) := by
  intro N M L rows cols a s
  have hcols : cols = ({11, 13, 15, 17, 19, 21} : Finset ℕ) := by decide +kernel
  have h11 : ArithmeticFunction.moebius 11 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by decide)
  have h13 : ArithmeticFunction.moebius 13 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by decide)
  have h17 : ArithmeticFunction.moebius 17 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by decide)
  have h19 : ArithmeticFunction.moebius 19 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by decide)
  have h3 : ArithmeticFunction.moebius 3 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by decide)
  have h5 : ArithmeticFunction.moebius 5 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by decide)
  have h7 : ArithmeticFunction.moebius 7 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by decide)
  have h15 : ArithmeticFunction.moebius 15 = 1 := by
    change ArithmeticFunction.moebius (3 * 5) = 1
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (show Nat.Coprime 3 5 by decide), h3, h5]
    norm_num
  have h21 : ArithmeticFunction.moebius 21 = 1 := by
    change ArithmeticFunction.moebius (3 * 7) = 1
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (show Nat.Coprime 3 7 by decide), h3, h7]
    norm_num
  have hsum : (∑ n ∈ cols, ArithmeticFunction.moebius n) = -2 := by
    rw [hcols]
    norm_num [Finset.sum_insert, Finset.sum_singleton, h11, h13, h15, h17, h19, h21]
  let score (m : ℕ) : ℤ :=
    -2 * a m 11 - 2 * a m 13 + 4 * a m 15 - 2 * a m 17 - 2 * a m 19 + 4 * a m 21
  have heval (m : ℕ) : s m = score m := by
    change (∑ n ∈ cols, a m n * (3 * ArithmeticFunction.moebius n + 1)) = score m
    rw [hcols]
    norm_num [score, Finset.sum_insert, Finset.sum_singleton, h11, h13, h15, h17, h19, h21]
    <;> ring
  have hscore : ∀ m ∈ rows, Nat.Coprime m 143 → score m = if 3 ∣ m then -4 else 0 := by
    decide +kernel
  have hsquares : (∑ m ∈ rows, (171 * score m + 64) ^ 2) = 171 * 329696 := by
    decide +kernel
  have hint : (∑ m ∈ rows, (171 * s m + 64) ^ 2) = 171 * 329696 := by
    simpa only [heval] using hsquares
  refine ⟨by decide +kernel, by decide +kernel, hsum, ?_, by decide +kernel, by decide +kernel, hint, ?_,
    by norm_num, by norm_num⟩
  · simpa only [heval] using hscore
  have hq : (∑ m ∈ rows, ((s m : ℚ) / 3 + 64 / 513) ^ 2) =
      ((∑ m ∈ rows, (171 * s m + 64) ^ 2 : ℤ) : ℚ) / 263169 := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast
    ring
  rw [hq, hint]
  push_cast
  norm_num
