import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve5Defs (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS5Plan

open Finset MeasureTheory
open scoped Classical

noncomputable section

def theta : ℝ := 29 / 225
def gamma : ℝ := 65537 / 65536

inductive Key
  | I : List ℕ → Key
  | D : ℕ → Key
  | B : ℕ → ℕ → Key
  | J : ℕ → ℕ → ℕ → Key
  deriving DecidableEq

structure Table where
  constant : ℤ
  coeff : Key → ℤ

structure Layout where
  H : ℕ
  L₀ : ℕ
  primeStep : ℕ
  groupStep : ℕ
  oldStep : ℕ
  pairStep : ℕ

def leftLayout : Layout := ⟨225, 29, 2, 3, 2, 1⟩
def rightLayout : Layout := ⟨156, 20, 2, 3, 2, 1⟩

def Layout.U (g : Layout) : ℕ := (g.H + g.L₀ + 1) / 2

def Layout.cutoff (g : Layout) : ℝ := (g.L₀ : ℝ) / g.H
def Layout.admitsCell (g : Layout) (b : ℕ) : Prop := g.L₀ ≤ b ∧ 8 * (b + 1) < g.H + 2 * g.L₀
def Layout.floor (g : Layout) (y : ℝ) : ℕ := ⌊g.H * y⌋₊
def Layout.primeBucket (g : Layout) (b : ℕ) : ℕ := (b - g.L₀) / g.primeStep
def Layout.groupBucket (g : Layout) (b : ℕ) : ℕ := (b - g.H / 4) / g.groupStep

def properGroups {k : ℕ} : Finset (Finset (Fin k)) :=
  univ.powerset.filter fun s => s.Nonempty ∧ s ≠ univ

def groupFloor {k : ℕ} (g : Layout) (y : Fin k → ℝ) (s : Finset (Fin k)) : ℕ :=
  g.floor (∑ i ∈ s, y i)

def score {k : ℕ} (g : Layout) (τ : Table) (y : Fin k → ℝ) : ℝ :=
  let b := fun i => g.floor (y i)
  let f := groupFloor g y
  let groups : Finset (Finset (Fin k)) := properGroups
  let marked := (univ : Finset (Fin k)).filter fun i => g.admitsCell (b i)
  let old : ℤ := ∑ s ∈ groups,
    if 2 * f s < g.H + g.L₀ then
      let d := if s.card = 1 then 1 else if s.card = 2 then g.pairStep else g.oldStep
      τ.coeff (.I ((s.toList.map fun i => g.L₀ + (b i - g.L₀) / d * d).insertionSort (· ≤ ·)))
    else 0
  let direct : ℤ := ∑ i ∈ marked, (2 : ℤ) ^ (k - 1) * τ.coeff (.D (b i))
  let bands : ℤ := ∑ i ∈ marked, ∑ s ∈ groups,
    if i ∉ s ∧ g.H / 4 ≤ f s ∧ f s < g.H / 2 then
      τ.coeff (.B (g.primeBucket (b i)) (g.groupBucket (f s))) else 0
  let joint : ℤ := ∑ i ∈ marked, ∑ s ∈ groups,
    let z := (univ : Finset (Fin k)) \ (insert i s)
    let u := g.groupBucket (f s)
    let v := g.groupBucket (f z)
    if i ∉ s ∧ z.Nonempty ∧ g.H / 4 ≤ min (f s) (f z) ∧ max (f s) (f z) < 3 * g.H / 5 then
      τ.coeff (.J (g.primeBucket (b i)) (min u v) (max u v)) else 0
  (((τ.constant + old + direct + bands : ℤ) : ℝ) + (joint : ℝ) / 2) / 10 ^ 8

def openType {k : ℕ} (g : Layout) (y : Fin k → ℝ) : Prop :=
  (∑ i, y i) = 1 ∧ (∀ i, g.cutoff ≤ y i) ∧
  ∀ s ∈ properGroups, (groupFloor g y s : ℝ) ≠ g.H * (∑ i ∈ s, y i)

def closeSlice {k : ℕ} (y : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.lastCases (1 - ∑ i, y i) y

def compositeIntegral (g : Layout) (f : (k : ℕ) → (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  ∑ k ∈ Icc 1 6, (1 / ((k + 1).factorial : ℝ)) *
    (∫ y : Fin k → ℝ in {y | ∀ i, g.cutoff ≤ closeSlice y i},
      f k (closeSlice y) / ∏ i, closeSlice y i)

def tableMean (g : Layout) (τ : Table) : ℝ :=
  (τ.constant : ℝ) / 10 ^ 8 + compositeIntegral g (fun _ y => score g τ y)

def halo (g : Layout) (cover : Bool) : ℝ :=
  (10 ^ 5 : ℝ) * (∑ k ∈ Icc (2 : ℕ) 8,
    (2 : ℝ) ^ k * (g.H + 1) * (if cover then 512 else 16 * k) * (9 : ℝ) ^ k) / 10 ^ 36

def TableOK (τ : Table) : Prop := |τ.constant| ≤ 8 * 10 ^ 8 ∧ ∀ b, |τ.coeff b| ≤ 8 * 10 ^ 8

end
end Goldbach.DS5Plan
