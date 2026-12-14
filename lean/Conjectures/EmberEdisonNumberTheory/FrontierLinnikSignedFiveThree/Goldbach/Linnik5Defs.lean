import Conjectures.EmberEdisonNumberTheory.FrontierLinnikProductFejer.Goldbach.LinnikDefs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.Linnik5Defs (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset Filter MeasureTheory
open scoped Classical Topology

noncomputable section

open Linnik

def PairBound (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h : ℕ, 0 < h → h < N → Even h →
    (jtPairs N h : ℝ) ≤ (C + ε) * C₂ * (N : ℝ) / (Real.log N)^2 * shiftFactor h

example : JTPairBound = PairBound C₁ := rfl

namespace Linnik5

def selbergC₁ : ℝ := 8

def selbergCs : ℝ := selbergC₁ / 2

def sieveSupport (h z : ℕ) : Finset ℕ :=
  (Icc 1 z).filter (fun d => eligible d ∧ Nat.Coprime d h)

def sieveMass (h z : ℕ) : ℝ := ∑ d ∈ sieveSupport h z, hWeight d

def selbergForm (h z : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  ∑ d₁ ∈ sieveSupport h z, ∑ d₂ ∈ sieveSupport h z,
    ξ d₁ * ξ d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)

def siftedPairs (N h z : ℕ) : ℝ :=
  ∑ k ∈ (Icc 1 (N - h)).filter (fun k => (k + h).Prime ∧ z < k + h),
    ArithmeticFunction.vonMangoldt k

def coeff3 : ℝ := 43 / 400

def cubic (z : ℂ) : ℂ := z^3 - (coeff3 : ℂ) * z

def height5 : ℝ := 7 / 50

def signed5 (l : ℕ) (v : ℕ → ℝ) : ℝ := v 5 - coeff3 * (l : ℝ)^2 * v 3
def scale5 (N : ℕ) : ℝ := N * (ell N : ℝ)^5

def pairConstant5 : ℝ := (1-1/3 : ℝ)*Real.log 2 + (selbergCs-1)*2*C₂*sigma

def signedMean5 (N : ℕ) : ℝ := meanSeries N 5 - coeff3 * meanSeries N 3

def joint5 (n : ℕ) : ℝ :=
  ∑ d ∈ Nat.divisors 105, hWeight d * (orbitProb 5 d n - coeff3 * orbitProb 3 d n)

def jointMin5 : ℝ := 19953401 / 15552000

def mainFloor5 : ℝ := jointMin5 - coeff3 * (sigma - 16/9)
def margin5 : ℝ := 2*C₂*mainFloor5 - height5*pairConstant5

def centeredIntegral5 (X : ℕ) : ℂ :=
  ∫ α, F X α ^ 2 * zMean (ell (Y X)) α ^ 2 * cubic (zMean (ell (Y X)) α) *
    e (-((Y X : ℕ) : ℝ)*α) ∂haar
def centered5 (X : ℕ) : ℝ := (centeredIntegral5 X).re

end Linnik5

open Linnik5

def lk5_mass_lower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
    (1 - ε) * Real.log t ≤ 2 * C₂ * ∑ d ∈ Icc 1 t, hWeight d

def lk5_mass_split : Prop :=
  ∀ h z : ℕ, 0 < h → Even h →
    (∑ d ∈ Icc 1 z, hWeight d) ≤ shiftFactor h * sieveMass h z

def lk5_selberg_weights : Prop :=
  ∀ h z : ℕ, 0 < h → 1 ≤ z → ∃ ξ : ℕ → ℝ, ξ 1 = 1 ∧
    (∀ d, ξ d ≠ 0 → d ∈ sieveSupport h z) ∧ (∀ d, |ξ d| ≤ 1) ∧
    selbergForm h z ξ ≤ 1 / sieveMass h z

def lk5_sieve_upper : Prop :=
  DirichletLZerosOnLine → ∃ K : ℝ, 0 < K ∧ ∀ (N h z : ℕ) (ξ : ℕ → ℝ),
    0 < h → h < N → 1 ≤ z → z^2 ≤ N → ξ 1 = 1 →
    (∀ d, ξ d ≠ 0 → d ∈ sieveSupport h z) → (∀ d, |ξ d| ≤ 1) →
    siftedPairs N h z ≤ ((N - h : ℕ) : ℝ) * selbergForm h z ξ +
      K * (z : ℝ)^2 * Real.sqrt N * Real.log N ^ 2

def lk5_selberg_pair_bound : Prop := DirichletLZerosOnLine → PairBound selbergC₁

def lk5_height : Prop := ∀ z ∈ region lam, ‖cubic z‖ ≤ height5

def lk5_weighted_overlap : Prop :=
  PairBound selbergC₁ → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ h : ℕ, 0 < h → h < N → Even h →
      (subCount vM vM N h).re ≤ (selbergCs+ε)*N*series h + 4*Real.sqrt N*Real.log N^2
def lk5_pair_energy : Prop :=
  DirichletLZerosOnLine → PairBound selbergC₁ → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    pairEnergy X ≤ (pairConstant5+ε)*Y X

def lk5_mod105 : Prop := (∀ n : ℕ, jointMin5 ≤ joint5 n) ∧ joint5 21 = jointMin5
def lk5_signed_series : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → mainFloor5-ε ≤ signedMean5 N

def lk5_expansion : Prop :=
  ∀ X : ℕ, 0 < ell (Y X) →
    let N := Y X
    let l := ell N
    let T := signed5 l (mangoldtCount N)
    T ≤ mangoldtCount N 5 ∧ T = signed5 l (pieceCount (g X) (g X) N) +
      2*signed5 l (pieceCount (f X) (g X) N) + (l : ℝ)^5*centered5 X ∧
      (signed5 l (pieceCount (f X) (f X) N) : ℂ) = (l : ℂ)^5*centeredIntegral5 X
def lk5_model_main : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let N := Y X
    |signed5 (ell N) (pieceCount (g X) (g X) N) - scale5 N * (2*C₂*signedMean5 N)| ≤
      ε*scale5 N
def lk5_mixed : Prop :=
  DirichletLZerosOnLine → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let N := Y X
    |signed5 (ell N) (pieceCount (f X) (g X) N)| ≤ ε*scale5 N
def lk5_centered_cost : Prop :=
  DirichletLZerosOnLine → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    |centered5 X| ≤ height5 * pairEnergy X + ε*Y X
def lk5_prime_powers : Prop :=
  ∀ N : ℕ, 1 ≤ N → 0 ≤ mangoldtCount N 5 - primeCount N 5 ∧
    mangoldtCount N 5 - primeCount N 5 ≤ (ell N : ℝ)^5 * 4 * Real.sqrt N * Real.log N ^ 2
def lk5_margin : Prop := 1/2 < margin5

def lk5_quantitative : Prop :=
  DirichletLZerosOnLine →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → (margin5-ε)*scale5 N ≤ primeCount N 5) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → (1/2 : ℝ)*scale5 N ≤ primeCount N 5

def lk5_target : Prop :=
  DirichletLZerosOnLine → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    ∃ p q ν₁ ν₂ ν₃ ν₄ ν₅ : ℕ, p.Prime ∧ q.Prime ∧
      1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧ 1 ≤ ν₅ ∧
      p + q + 2^ν₁ + 2^ν₂ + 2^ν₃ + 2^ν₄ + 2^ν₅ = N

end
end Goldbach
