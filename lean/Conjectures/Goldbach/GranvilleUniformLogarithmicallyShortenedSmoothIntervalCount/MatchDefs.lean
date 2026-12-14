import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Core

open Finset Filter
open scoped Classical
noncomputable section

namespace Slim

def matchY (N c : ℝ) (H : ℕ) : ℝ := 2 * (H : ℝ) * N / c

def matchL (A N : ℝ) : ℝ := (Real.log N) ^ (1 / A)

def matchI (Y : ℝ) : Finset ℕ := Icc ⌈Y⌉₊ ⌊2 * Y⌋₊

def matchFlag (N θ : ℝ) (n : ℕ) : Bool :=
  if n ∈ Nat.smoothNumbers (⌊N ^ θ⌋₊ + 1) then true else false

def matchS (f : ℕ → Bool) (N c : ℝ) (H : ℕ) : Finset ℕ :=
  (Icc ⌈c * N / (3 * (H : ℝ))⌉₊ ⌊c * N / (2 * (H : ℝ))⌋₊).filter
    (fun m => f m = true)

def matchAvg (f : ℕ → Bool) (H n : ℕ) : ℝ :=
  (∑ i ∈ Icc 1 H, if f (n + i) = true then (1 : ℝ) else 0) / (H : ℝ)

def matchD (f : ℕ → Bool) (Y : ℝ) : ℝ :=
  min 1 ((1 / Y) * ∑ n ∈ matchI Y, if f n = true then (1 : ℝ) else 0)

def matchBit (f : ℕ → Bool) (b : Bool) (n : ℕ) : ℂ :=
  if b then if f n = true then 1 else 0 else 1

def matchE (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

def MatchModes (f : ℕ → Bool) (N c : ℝ) (H : ℕ) (K : ℝ) : Prop :=
  ∀ (k i j : ℕ), 1 ≤ k → (k : ℝ) ≤ (H : ℝ) / c ^ 2 → i < j → j ≤ H →
    ∀ u v : Bool,
    ‖∑ n ∈ matchI (matchY N c H), matchBit f u (n+i) * matchBit f v (n+j) *
      matchE ((k : ℝ) * N ^ 2 / (n : ℝ))‖ ≤ K

def MatchTwist (A ζ : ℝ) : Prop :=
    ∀ (θ : ℝ) (h : ℕ), 0 < θ → θ < 1 → 0 < h →
      ∃ C N₀ : ℝ, 0 < C ∧ 2 ≤ N₀ ∧
        ∀ (N Y T : ℝ) (u v : Bool), N₀ ≤ N → N ≤ Y →
          Y ≤ N * (Real.log N) ^ (1 / A) →
          N ^ (11 / 10 : ℝ) ≤ |T| → |T| ≤ N ^ (3 : ℕ) →
            let s : Bool → ℕ → ℂ := fun b n =>
              if b then
                if n ∈ Nat.smoothNumbers (⌊N ^ θ⌋₊ + 1) then 1 else 0
              else 1
            ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
              s u n * s v (n + h) *
                Complex.exp (((T * Real.log (((n+h : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I)‖
              ≤ C * Y / ((Real.log N) ^ (1 / A)) ^ ζ
end Slim
