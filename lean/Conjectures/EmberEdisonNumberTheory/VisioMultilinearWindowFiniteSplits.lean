import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.VisioMultilinearWindowFiniteSplits.FiniteReductions
import Conjectures.EmberEdisonNumberTheory.VisioMultilinearWindowFiniteSplits.MultilinearSums
import Conjectures.EmberEdisonNumberTheory.VisioMultilinearWindowFiniteSplits.AsymptoticAssembly

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of Visio-Vanitas.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/ZArith/MultilinearSums.lean
-/

open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.VisioMultilinearWindowFiniteSplits :
    ((let paritySign := fun (liouville : Bool) (n : ℕ) =>
    if liouville then (ArithmeticFunction.liouville n : ℝ) else (ArithmeticFunction.moebius n : ℝ);
  let factorizationSet := fun (k r : ℕ) =>
    (Finset.univ : Finset (Fin k → Fin (r + 1))).filter fun m =>
      (∀ i, 0 < (m i : ℕ)) ∧ ∏ i, (m i : ℕ) = r;
  let tauK := fun (k r : ℕ) => (factorizationSet k r).card;
  let titchmarshSum := fun (k H : ℕ) (liouville : Bool) =>
    ∑ p ∈ (Finset.range H).filter Nat.Prime,
      paritySign liouville (H - p) * (tauK k (H - p) : ℝ);
  let titchmarshExceptional := fun (e : ℕ → ℕ → ℝ) (k H : ℕ) (liouville : Bool) =>
    ∑ p ∈ (Finset.range H).filter Nat.Prime,
      ∑ m ∈ factorizationSet k (H - p),
        paritySign liouville (H - p) * ∏ i, e H (m i);
  let tupleProduct := fun {k H : ℕ} (m : Fin k → Fin H) => ∏ i, (m i : ℕ);
  let tupleSign := fun {k H : ℕ} (m : Fin k → Fin H) => ∏ i, (ArithmeticFunction.moebius (m i) : ℝ);
  let windowTuples := fun (k H : ℕ) (M : Fin k → ℝ) (Δ : ℝ) (dyadic : Bool) =>
    (Finset.univ : Finset (Fin k → Fin H)).filter fun m =>
      (∀ i, 0 < (m i : ℕ) ∧
        (if dyadic then M i < (m i : ℝ) else M i ≤ (m i : ℝ)) ∧
        (m i : ℝ) ≤ M i * Δ) ∧ tupleProduct m < H;
  let narrowWindowSum := fun (k H : ℕ) (M : Fin k → ℝ) (Δ : ℝ) =>
    ∑ m ∈ (windowTuples k H M Δ false).filter (fun m => Nat.Prime (H - tupleProduct m)),
      tupleSign m;
  let narrowWindowExceptional := fun (e : ℕ → ℕ → ℝ) (k H : ℕ) (M : Fin k → ℝ) (Δ : ℝ) =>
    ∑ m ∈ (windowTuples k H M Δ false).filter (fun m => Nat.Prime (H - tupleProduct m)),
      tupleSign m * ∏ i, e H (m i);
  let multilinearSum := fun (k H : ℕ) (M : Fin k → ℝ) (b : Bool) =>
    ∑ m ∈ windowTuples k H M 2 true,
      tupleSign m * paritySign b (H - tupleProduct m);
  let multilinearExceptional := fun (e : ℕ → ℕ → ℝ) (k H : ℕ) (M : Fin k → ℝ) (b : Bool) =>
    ∑ m ∈ windowTuples k H M 2 true,
      (tupleSign m * paritySign b (H - tupleProduct m)) *
        (e H (H - tupleProduct m) * ∏ i, e H (m i));
  (∀ (e : ℕ → ℕ → ℝ) (k H : ℕ) (b : Bool),
      titchmarshSum k H b = titchmarshExceptional e k H b +
        ∑ p ∈ (Finset.range H).filter Nat.Prime,
          ∑ m ∈ factorizationSet k (H - p),
            paritySign b (H - p) * (1 - ∏ i, e H (m i))) ∧
    (∀ (e : ℕ → ℕ → ℝ) (k H : ℕ) (M : Fin k → ℝ) (Δ : ℝ),
      narrowWindowSum k H M Δ = narrowWindowExceptional e k H M Δ +
        ∑ m ∈ (windowTuples k H M Δ false).filter (fun m => Nat.Prime (H - tupleProduct m)),
          tupleSign m * (1 - ∏ i, e H (m i))) ∧
    (∀ (e : ℕ → ℕ → ℝ) (k H : ℕ) (M : Fin k → ℝ) (b : Bool),
      multilinearSum k H M b = multilinearExceptional e k H M b +
        (∑ m ∈ windowTuples k H M 2 true,
          (tupleSign m * paritySign b (H - tupleProduct m)) * (1 - ∏ i, e H (m i))) +
        (∑ m ∈ windowTuples k H M 2 true,
          (tupleSign m * paritySign b (H - tupleProduct m)) *
            ((1 - e H (H - tupleProduct m)) * ∏ i, e H (m i)))) ∧
    (∀ (P : Type*) (engine : Prop) (valid : ℕ → P → Prop) (s e scale : ℕ → P → ℝ),
      ((∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
        ∀ H ≥ H₀, Even H → ∀ p, valid H p → |e H p| ≤ C * scale H p)) →
      (engine → (∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
        ∀ H ≥ H₀, Even H → ∀ p, valid H p → |s H p - e H p| ≤ C * scale H p)) →
      engine → (∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
        ∀ H ≥ H₀, Even H → ∀ p, valid H p → |s H p| ≤ C * scale H p)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e k H b
    change ZArith.titchmarshSum k H b = ZArith.titchmarshExceptional e k H b +
      ∑ p ∈ (Finset.range H).filter Nat.Prime,
        ∑ m ∈ ZArith.factorizationSet k (H - p),
          ZArith.paritySign b (H - p) * (1 - ∏ i, e H (m i))
    exact ZArith.titchmarsh_exceptional_split e k H b
  · intro e k H M Δ
    change ZArith.narrowWindowSum k H M Δ = ZArith.narrowWindowExceptional e k H M Δ +
      ∑ m ∈ (ZArith.windowTuples k H M Δ false).filter (fun m => Nat.Prime (H - ZArith.tupleProduct m)),
        ZArith.tupleSign m * (1 - ∏ i, e H (m i))
    exact ZArith.narrow_window_exceptional_split e k H M Δ
  · intro e k H M b
    change ZArith.multilinearSum k H M b = ZArith.multilinearExceptional e k H M b +
      (∑ m ∈ ZArith.windowTuples k H M 2 true,
        (ZArith.tupleSign m * ZArith.paritySign b (H - ZArith.tupleProduct m)) * (1 - ∏ i, e H (m i))) +
      (∑ m ∈ ZArith.windowTuples k H M 2 true,
        (ZArith.tupleSign m * ZArith.paritySign b (H - ZArith.tupleProduct m)) *
          ((1 - e H (H - ZArith.tupleProduct m)) * ∏ i, e H (m i)))
    exact ZArith.multilinear_three_way_split e k H M b
  · intro P engine valid s e scale hExceptional hTypical hEngine
    change ZArith.EventualBound valid s scale
    exact ZArith.bound_of_split_inputs ⟨hExceptional, hTypical⟩ hEngine
