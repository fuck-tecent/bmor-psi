import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions.Goldbach.DoubleSieve5Defs
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6Defs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6Defs (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6

open Finset MeasureTheory
open scoped Classical

noncomputable section

def trapezoid (lo hi width u : ℝ) : ℝ :=
  max 0 (min 1 (min ((u - lo) / width) ((hi - u) / width)))

def commonCutoff (slot : Slot) (X n : ℕ) : ℝ :=
  let width := x X / 1000
  match slot with
  | .left => trapezoid (x X / 4) (x X / 2) width n
  | .right => trapezoid (x X / 2) (x X) width n

structure Branch where
  slot : Slot
  coefficient : ℝ
  decomposed : DSWeight
  whole : DSWeight
  profile : DSWeight

def Branch.physicalValue (b : Branch) (X j k : ℕ) : ℝ :=
  match b.slot with
  | .left => b.decomposed X j * b.whole X k
  | .right => b.whole X j * b.decomposed X k

def Branch.center (b : Branch) (p : SRParams) (X n : ℕ) : ℂ :=
  if n ∈ Icc 1 (Y X) then
    ((b.whole X n - b.profile X n * modelR (srR₀ X p) n : ℝ) : ℂ) else 0

def Branch.correlation (b : Branch) (f : ℕ → ℂ) (X n : ℕ) : ℝ :=
  match b.slot with
  | .left => (addCount (dsWC b.decomposed X) f (Y X) n).re
  | .right => (addCount f (dsWC b.decomposed X) (Y X) n).re

def Branch.mixed (b : Branch) (p : SRParams) (X : ℕ) (A : Finset ℕ) : ℝ :=
  srAvg X (grid (P X)) fun k =>
    dsMixed (expSum (b.center p X) (Y X)) b.decomposed X k * ‖gridFourier (Aℤ A) (P X) k‖

def Targets (X : ℕ) (a : ℝ) (A : Finset ℕ) : Prop :=
  A ⊆ dsTargetSet X ∧ A.card = ⌈x X ^ a⌉₊

def physicalComparison {ι : Type} [Fintype ι] (B : ι → Branch) : Prop :=
  sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
    ∑ i, (B i).coefficient * (B i).correlation (dsWC (B i).whole X) X n ≤ 0

def modelLowerBound {ι : Type} [Fintype ι] (B : ι → Branch) (p : SRParams) (c : ℝ) : Prop :=
  sr2Eventually fun X => ∀ n ∈ dsTargetSet X, c * x X ≤
    ∑ i, (B i).coefficient * ((B i).correlation (dsWC (B i).whole X) X n -
      (B i).correlation ((B i).center p X) X n)

def centeredGap {ι : Type} [Fintype ι] (B : ι → Branch) (p : SRParams) (c : ℝ) : Prop :=
  sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
    ∑ i, (B i).coefficient * (B i).correlation ((B i).center p X) X n ≤ -(c * x X)

def branchBound (b : Branch) (p : SRParams) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → sr2Eventually fun X => ∀ A : Finset ℕ, Targets X a A →
    b.mixed p X A < ε * x X * m A

def analyticInputs (w : Witness) : Prop :=
  DirichletLZerosOnLine → Certificate w → ∀ a : ℝ, (w.exponent : ℝ) < a → a < 1 / 6 →
    ∃ (n : ℕ) (B : Fin n → Branch) (p : SRParams) (c : ℝ),
      0 < c ∧ physicalComparison B ∧ modelLowerBound B p c ∧ ∀ i, branchBound (B i) p a

end

end Goldbach.DS6
