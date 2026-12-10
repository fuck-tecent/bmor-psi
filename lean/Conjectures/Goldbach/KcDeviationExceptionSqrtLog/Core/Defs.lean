import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

/-
Candidate port from goldbach-frontier b9a1090c996159da138958e0939535a836e49d63.
Original authors and contributors; Apache-2.0. Exact inputs and source removals are bound in the adjacent manifest.
Isolated static candidate: no compilation or formal verification has been run.
-/


/-!
# Goldbach: shared definitions and interface statements

A discrete circle-method route to exceptional-set bounds for sums and differences of two
primes.  Everything here is Mathlib-only.  The Riemann hypothesis for Dirichlet L-functions
enters only as the explicit hypothesis `DirichletLZerosOnLine`, which is consumed in
`Goldbach.MajorArcGRH`, `Goldbach.MajorArcSqrt*` and `Goldbach.MovingWindow*`.

The interface statements are `Prop`-valued definitions.  Each module proves one or more of
them; the assembly module combines them. Every downstream module depends on this file.
-/

namespace Goldbach

open Finset
open scoped Classical

/-- `e x = exp(2π i x)`. -/
def FourierSumBound : Prop :=
  ∀ (f g : ℕ → ℂ) (N : ℕ) (B : ℝ), (∀ α : ℝ, ‖expSum f N α - expSum g N α‖ ≤ B) →
    ∑ n ∈ Icc 1 (2 * N), ‖addCount f f N n - addCount g g N n‖ ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)

/-- I1b (module `Fourier`). -/
def FourierDiffBound : Prop :=
  ∀ (f g : ℕ → ℂ) (N : ℕ) (B : ℝ), (∀ α : ℝ, ‖expSum f N α - expSum g N α‖ ≤ B) →
    ∑ h ∈ Icc 1 N, ‖subCount f f N h - subCount g g N h‖ ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)

/-- I2a (module `ModelMajor`): the model on a major arc. -/
def ModelMajorArcBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Q0 q a N : ℕ) (β Wm : ℝ), 1 ≤ Q0 → 0 < q → a.Coprime q → 1 ≤ N →
    (∀ d, |modelWeight Q0 d| ≤ Wm) → |β| ≤ 1 / (2 * (q : ℝ) * Q0) →
    ‖expSum (model Q0) N ((a : ℝ) / q + β) -
        (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
      C * Wm * ((1 + (N : ℝ) * |β|) * ((Q0 : ℝ) / q) + ((Q0 : ℝ) + q) * (1 + Real.log q))

/-- I2b (module `ModelMajor`): crude size of the weights. -/
def ModelSumLower : Prop :=
  ∀ (Q0 N n : ℕ) (Wm : ℝ), 2 ≤ Q0 → (∀ d, |modelWeight Q0 d| ≤ Wm) → 1 ≤ n → n ≤ N → Even n →
    (n : ℝ) - 2 * ((Q0 : ℝ) * Wm) ^ 2 ≤ (addCount (model Q0) (model Q0) N n).re

/-- I3b (module `ModelCount`): the model's pair count at an even shift `h`. -/
def ModelDiffLower : Prop :=
  ∀ (Q0 N h : ℕ) (Wm : ℝ), 2 ≤ Q0 → (∀ d, |modelWeight Q0 d| ≤ Wm) → 1 ≤ h → h ≤ N → Even h →
    ((N : ℝ) - h) - 2 * ((Q0 : ℝ) * Wm) ^ 2 ≤ (subCount (model Q0) (model Q0) N h).re

/-- I3c (module `ModelCount`): mean square of the model. -/
def ModelL2Bound : Prop :=
  ∀ (Q0 N : ℕ) (Wm : ℝ), 1 ≤ Q0 → (∀ d, |modelWeight Q0 d| ≤ Wm) →
    ∑ m ∈ Icc 1 N, ‖model Q0 m‖ ^ 2 ≤ (N : ℝ) * selbergG Q0 + 2 * ((Q0 : ℝ) * Wm) ^ 2

/-- I3d (module `ModelCount`): `G(Q0) ≪ 1 + log Q0`. -/
def SelbergGLog : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Q0 : ℕ, 1 ≤ Q0 → selbergG Q0 ≤ C * (1 + Real.log Q0)

/-- I4 (module `MajorArcGRH`, proved from `DirichletLZerosOnLine`): `Λ` on a major arc. -/
def MajorArcBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N →
    ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
      K * (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) * (Real.log (2 * q * N)) ^ 2

/-! ## Exceptional sets -/

/-- Even `n ∈ [X, 2X]` that are not a sum of two primes. -/
noncomputable def diffFailures (X Y : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun h => Even h ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ Y ∧ p + h = q)

/-- Even `n ∈ [X, 2X]` that are neither a sum of two primes nor a difference of two primes
`≤ Y`. -/
noncomputable def signedFailures (X Y : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter (fun n => Even n ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ Y ∧ p + n = q)

end Goldbach
