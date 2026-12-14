import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.Defs (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * x * Complex.I)

noncomputable def expSum (f : ℕ → ℂ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 N, f m * e (m * α)

noncomputable def vM (m : ℕ) : ℂ := ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)

noncomputable def muOverPhi (q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)

noncomputable def modelWeight (Q0 d : ℕ) : ℝ :=
  (d : ℝ) * ∑ q ∈ (Icc 1 Q0).filter (fun q => d ∣ q),
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) /
      (Nat.totient q : ℝ)

noncomputable def modelR (Q0 m : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 Q0).filter (fun d => d ∣ m), modelWeight Q0 d

noncomputable def model (Q0 : ℕ) (m : ℕ) : ℂ := ((modelR Q0 m : ℝ) : ℂ)

noncomputable def addCount (f g : ℕ → ℂ) (N n : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N), f m * g (n - m)

noncomputable def subCount (f g : ℕ → ℂ) (N h : ℕ) : ℂ :=
  ∑ m ∈ Icc 1 (N - h), f m * (starRingEnd ℂ) (g (m + h))

noncomputable def selbergG (Q0 : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q0, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ)

def FourierSumBound : Prop :=
  ∀ (f g : ℕ → ℂ) (N : ℕ) (B : ℝ), (∀ α : ℝ, ‖expSum f N α - expSum g N α‖ ≤ B) →
    ∑ n ∈ Icc 1 (2 * N), ‖addCount f f N n - addCount g g N n‖ ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)

def FourierDiffBound : Prop :=
  ∀ (f g : ℕ → ℂ) (N : ℕ) (B : ℝ), (∀ α : ℝ, ‖expSum f N α - expSum g N α‖ ≤ B) →
    ∑ h ∈ Icc 1 N, ‖subCount f f N h - subCount g g N h‖ ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)

def ModelMajorArcBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Q0 q a N : ℕ) (β Wm : ℝ), 1 ≤ Q0 → 0 < q → a.Coprime q → 1 ≤ N →
    (∀ d, |modelWeight Q0 d| ≤ Wm) → |β| ≤ 1 / (2 * (q : ℝ) * Q0) →
    ‖expSum (model Q0) N ((a : ℝ) / q + β) -
        (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
      C * Wm * ((1 + (N : ℝ) * |β|) * ((Q0 : ℝ) / q) + ((Q0 : ℝ) + q) * (1 + Real.log q))

def ModelWeightBound : Prop :=
  ∀ (Q0 d : ℕ), 1 ≤ Q0 → |modelWeight Q0 d| ≤ 8 * (Q0 : ℝ) ^ (1 / 4 : ℝ)

def TotientLowerBound : Prop :=
  ∀ q : ℕ, 1 ≤ q → (q : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (Nat.totient q : ℝ)

def ModelSumLower : Prop :=
  ∀ (Q0 N n : ℕ) (Wm : ℝ), 2 ≤ Q0 → (∀ d, |modelWeight Q0 d| ≤ Wm) → 1 ≤ n → n ≤ N → Even n →
    (n : ℝ) - 2 * ((Q0 : ℝ) * Wm) ^ 2 ≤ (addCount (model Q0) (model Q0) N n).re

def ModelDiffLower : Prop :=
  ∀ (Q0 N h : ℕ) (Wm : ℝ), 2 ≤ Q0 → (∀ d, |modelWeight Q0 d| ≤ Wm) → 1 ≤ h → h ≤ N → Even h →
    ((N : ℝ) - h) - 2 * ((Q0 : ℝ) * Wm) ^ 2 ≤ (subCount (model Q0) (model Q0) N h).re

def ModelL2Bound : Prop :=
  ∀ (Q0 N : ℕ) (Wm : ℝ), 1 ≤ Q0 → (∀ d, |modelWeight Q0 d| ≤ Wm) →
    ∑ m ∈ Icc 1 N, ‖model Q0 m‖ ^ 2 ≤ (N : ℝ) * selbergG Q0 + 2 * ((Q0 : ℝ) * Wm) ^ 2

def SelbergGLog : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Q0 : ℕ, 1 ≤ Q0 → selbergG Q0 ≤ C * (1 + Real.log Q0)

def MajorArcBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N →
    ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
      K * (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) * (Real.log (2 * q * N)) ^ 2

noncomputable def sumFailures (X : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter (fun n => Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)

noncomputable def diffFailures (X Y : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun h => Even h ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ Y ∧ p + h = q)

noncomputable def signedFailures (X Y : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter (fun n => Even n ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ Y ∧ p + n = q)

end Goldbach
