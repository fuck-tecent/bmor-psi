import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.GeneralDefs
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.Fourier

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.LinnikDefs (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset Filter MeasureTheory
open scoped Classical Topology

noncomputable section

namespace Linnik

def signed (l : ℕ) (v : ℕ → ℝ) : ℝ :=
  v 4 - linear * l * v 3 - bias * (l : ℝ)^2 * v 2
def quad (z : ℂ) : ℂ := z^2 - (linear : ℂ)*z - (bias : ℂ)

def signedMean (N : ℕ) : ℝ := meanSeries N 4 - linear*meanSeries N 3 - bias*meanSeries N 2
def centeredIntegral (X : ℕ) : ℂ :=
  ∫ α, F X α ^ 2 * zMean (ell (Y X)) α ^ 2 * quad (zMean (ell (Y X)) α) *
    e (-((Y X : ℕ) : ℝ)*α) ∂haar
def centered (X : ℕ) : ℝ := (centeredIntegral X).re
end Linnik

open Linnik

def lk_quadratic_max : Prop :=
  IsGreatest ((fun z : ℂ => ‖quad z‖) '' region lam) height

def lk_jt_overlap : Prop :=
  JTPairBound → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → h < N → Even h →
    (overlapPairs N h : ℝ) ≤ (C₁+ε)*C₂*(N : ℝ)/(Real.log N)^2*shiftFactor h
def lk_weighted_overlap : Prop :=
  JTPairBound → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → h < N → Even h →
    (subCount vM vM N h).re ≤ (Cs+ε)*N*series h + 4*Real.sqrt N*Real.log N^2
def lk_pair_energy : Prop :=
  DirichletLZerosOnLine → JTPairBound → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    pairEnergy X ≤ (pairConstant+ε)*Y X

def lk_signed_series : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → mainFloor-ε ≤ signedMean N

def lk_expansion : Prop :=
  ∀ X : ℕ, 0 < ell (Y X) →
    let N := Y X
    let l := ell N
    let T := signed l (mangoldtCount N)
    T ≤ mangoldtCount N 4 ∧ T = signed l (pieceCount (g X) (g X) N) +
      2*signed l (pieceCount (f X) (g X) N) + (l : ℝ)^4*centered X ∧
      (signed l (pieceCount (f X) (f X) N) : ℂ) = (l : ℂ)^4*centeredIntegral X
def lk_model_main : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let N := Y X
    |signed (ell N) (pieceCount (g X) (g X) N) - scale N * (2*C₂*signedMean N)| ≤ ε*scale N
def lk_mixed : Prop :=
  DirichletLZerosOnLine → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let N := Y X
    |signed (ell N) (pieceCount (f X) (g X) N)| ≤ ε*scale N
def lk_centered_cost : Prop :=
  DirichletLZerosOnLine → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    |centered X| ≤ height * pairEnergy X + ε*Y X
def lk_prime_powers : Prop :=
  ∀ N : ℕ, 1 ≤ N → 0 ≤ mangoldtCount N 4 - primeCount N 4 ∧
    mangoldtCount N 4 - primeCount N 4 ≤ (ell N : ℝ)^4 * 4 * Real.sqrt N * Real.log N ^ 2
def lk_margin : Prop := 5/1000 < margin

end
end Goldbach
