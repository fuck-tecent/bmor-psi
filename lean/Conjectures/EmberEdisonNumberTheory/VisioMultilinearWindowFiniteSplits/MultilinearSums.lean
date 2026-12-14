import Conjectures.EmberEdisonNumberTheory.VisioMultilinearWindowFiniteSplits.FiniteReductions

/-
SPDX-License-Identifier: Apache-2.0
Support module for the mathematics of Visio-Vanitas, adapted from the sieve
parity toolkit. The upstream namespaces, declarations and proofs are kept
verbatim; only comments, file level resource settings and upstream audit
commands were removed.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/ZArith/MultilinearSums.lean
-/

open scoped BigOperators
noncomputable section

namespace ZArith

def paritySign (liouville : Bool) (n : ℕ) : ℝ :=
  if liouville then (ArithmeticFunction.liouville n : ℝ)
  else (ArithmeticFunction.moebius n : ℝ)

def factorizationSet (k r : ℕ) : Finset (Fin k → Fin (r + 1)) :=
  Finset.univ.filter fun m => (∀ i, 0 < (m i : ℕ)) ∧ ∏ i, (m i : ℕ) = r

def tauK (k r : ℕ) : ℕ := (factorizationSet k r).card

def titchmarshSum (k H : ℕ) (liouville : Bool) : ℝ :=
  ∑ p ∈ (Finset.range H).filter Nat.Prime,
    paritySign liouville (H - p) * (tauK k (H - p) : ℝ)

def titchmarshExceptional (e : ℕ → ℕ → ℝ) (k H : ℕ) (liouville : Bool) : ℝ :=
  ∑ p ∈ (Finset.range H).filter Nat.Prime,
    ∑ m ∈ factorizationSet k (H - p),
      paritySign liouville (H - p) * ∏ i, e H (m i)

theorem titchmarsh_factorization_expansion (k H : ℕ) (b : Bool) :
    titchmarshSum k H b =
      ∑ p ∈ (Finset.range H).filter Nat.Prime,
        ∑ _m ∈ factorizationSet k (H - p), paritySign b (H - p) := by
  simp [titchmarshSum, tauK, mul_comm]

def tupleProduct {k H : ℕ} (m : Fin k → Fin H) : ℕ := ∏ i, (m i : ℕ)

def tupleSign {k H : ℕ} (m : Fin k → Fin H) : ℝ :=
  ∏ i, (ArithmeticFunction.moebius (m i) : ℝ)

def windowTuples (k H : ℕ) (M : Fin k → ℝ) (Δ : ℝ) (dyadic : Bool) :
    Finset (Fin k → Fin H) :=
  Finset.univ.filter fun m =>
    (∀ i, 0 < (m i : ℕ) ∧
      (if dyadic then M i < (m i : ℝ) else M i ≤ (m i : ℝ)) ∧
      (m i : ℝ) ≤ M i * Δ) ∧ tupleProduct m < H

def narrowWindowSum (k H : ℕ) (M : Fin k → ℝ) (Δ : ℝ) : ℝ :=
  ∑ m ∈ (windowTuples k H M Δ false).filter (fun m => Nat.Prime (H - tupleProduct m)),
    tupleSign m

def narrowWindowExceptional (e : ℕ → ℕ → ℝ) (k H : ℕ) (M : Fin k → ℝ)
    (Δ : ℝ) : ℝ :=
  ∑ m ∈ (windowTuples k H M Δ false).filter (fun m => Nat.Prime (H - tupleProduct m)),
    tupleSign m * ∏ i, e H (m i)

def multilinearSum (k H : ℕ) (M : Fin k → ℝ) (b : Bool) : ℝ :=
  ∑ m ∈ windowTuples k H M 2 true,
    tupleSign m * paritySign b (H - tupleProduct m)

def multilinearExceptional (e : ℕ → ℕ → ℝ) (k H : ℕ) (M : Fin k → ℝ)
    (b : Bool) : ℝ :=
  ∑ m ∈ windowTuples k H M 2 true,
    (tupleSign m * paritySign b (H - tupleProduct m)) *
      (e H (H - tupleProduct m) * ∏ i, e H (m i))

def windowDivisorCount (H r : ℕ) : ℕ :=
  (r.divisors.filter fun d : ℕ => Real.sqrt H ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * Real.sqrt H).card

def fordSum (H : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range H).filter Nat.Prime,
    (ArithmeticFunction.moebius (H - p) : ℝ) * (windowDivisorCount H (H - p) : ℝ)

def scale2A (k : ℕ) (ε : ℝ) (H : ℕ) : ℝ :=
  (H : ℝ) * Real.log (H : ℝ) ^ ((k : ℝ) / 2 - 2 + ε)

def scale2B (k : ℕ) (ε Δ : ℝ) (H : ℕ) : ℝ :=
  (H : ℝ) * max 1 (Real.log Δ) ^ (k - 1) /
    Real.log (H : ℝ) ^ (1 + (k : ℝ) / 2 - ε)

def scale2C (k : ℕ) (ε : ℝ) (H : ℕ) : ℝ :=
  (H : ℝ) / Real.log (H : ℝ) ^ (((k : ℝ) + 1) / 2 - ε)

def scaleFord (ε : ℝ) (H : ℕ) : ℝ :=
  (((Finset.range H).filter Nat.Prime).card : ℝ) / Real.log (H : ℝ) ^ (1 - ε)

theorem titchmarsh_exceptional_split (e : ℕ → ℕ → ℝ) (k H : ℕ) (b : Bool) :
    titchmarshSum k H b = titchmarshExceptional e k H b +
      ∑ p ∈ (Finset.range H).filter Nat.Prime,
        ∑ m ∈ factorizationSet k (H - p),
          paritySign b (H - p) * (1 - ∏ i, e H (m i)) := by
  rw [titchmarsh_factorization_expansion, titchmarshExceptional, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  exact finite_exceptional_split (factorizationSet k (H - p))
    (fun _ => paritySign b (H - p)) (fun m => ∏ i, e H (m i))

theorem narrow_window_exceptional_split (e : ℕ → ℕ → ℝ) (k H : ℕ)
    (M : Fin k → ℝ) (Δ : ℝ) :
    narrowWindowSum k H M Δ = narrowWindowExceptional e k H M Δ +
      ∑ m ∈ (windowTuples k H M Δ false).filter (fun m => Nat.Prime (H - tupleProduct m)),
        tupleSign m * (1 - ∏ i, e H (m i)) :=
  finite_exceptional_split _ _ _

theorem multilinear_three_way_split (e : ℕ → ℕ → ℝ) (k H : ℕ)
    (M : Fin k → ℝ) (b : Bool) :
    multilinearSum k H M b = multilinearExceptional e k H M b +
      (∑ m ∈ windowTuples k H M 2 true,
        (tupleSign m * paritySign b (H - tupleProduct m)) * (1 - ∏ i, e H (m i))) +
      (∑ m ∈ windowTuples k H M 2 true,
        (tupleSign m * paritySign b (H - tupleProduct m)) *
          ((1 - e H (H - tupleProduct m)) * ∏ i, e H (m i))) := by
  simpa only [multilinearSum, multilinearExceptional, sub_sub_cancel] using
    finite_three_way_split (windowTuples k H M 2 true)
      (fun m => tupleSign m * paritySign b (H - tupleProduct m))
      (fun m => ∏ i, e H (m i)) (fun m => 1 - e H (H - tupleProduct m))

end ZArith
