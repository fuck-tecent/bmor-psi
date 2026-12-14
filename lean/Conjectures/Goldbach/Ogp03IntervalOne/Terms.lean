import Conjectures.Goldbach.Ogp03IntervalOne.Scale
import Conjectures.Goldbach.Anon03Double.Defs
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Double.Defs.
Carry a sign and allow every bounded weight on the smooth part.
-/

open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace Ogp
open ASingle.TI (Ix rough smooth scale box Cut Wall Valid)
open ADouble.TI (Weight wt)

def step (pos : Bool) (h n : ℕ) := if pos then n+h else n-h

section
variable (pos : Bool) [Weight]

def first (z S W h X : ℕ) (F : ℕ → ℂ) : ℝ :=
  let P₁ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
  ∑ s ∈ smooth z S h, ∑ d₁ ∈ rough z W h, ∑ d₂ ∈ rough z W h,
    (Weight.val s) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
      ∑ m ∈ Ioc 0 ((X - 1) / (s * d₁ * d₂)),
        if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁ * d₂ * m then
          (F (step pos h ((s * d₁ * d₂) * m))).re
        else 0

def second (z S W h X : ℕ) (F : ℕ → ℂ) : ℝ :=
  let isGoodS : ℕ → Prop := fun s =>
    ChowlaCore.isSmooth z s ∧ s ≤ S ∧ s.Coprime h
  let α₀ : ℕ → ℝ := fun m => if m.Coprime h ∧ ChowlaCore.isRough z m then (moebius m : ℝ) else 0
  let β_raw : ℕ → ℝ := fun n =>
    if n.Coprime h ∧ isGoodS (ChowlaCore.smoothPart z n) ∧ W < ChowlaCore.roughPart z n then
      (Weight.val (ChowlaCore.smoothPart z n)) *
        (-(∑ d ∈ (ChowlaCore.roughPart z n).divisors, if d ≤ W then (moebius d : ℝ) else 0))
    else 0
  ∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_raw n * (F (step pos h (m * n))).re else 0

def trimmed (ε : ℝ) (H k X h z S W : ℕ) (F : ℕ → ℂ) : ℝ :=
  ∑ n ∈ (Ioo 0 X).filter (fun n =>
      n.Coprime h ∧ Typical ε H k (step pos h n) ∧
      ChowlaCore.smoothPart z n ≤ S ∧ W < ChowlaCore.roughPart z n),
    (Weight.val (ChowlaCore.smoothPart z n)) *
      (moebius (ChowlaCore.roughPart z n) : ℝ) * (F (step pos h n)).re

end
variable (pos : Bool)

def Test (term : Weight → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℂ) → ℝ) (ε B A : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ [ρ : Weight], ∀ X h : ℕ, Valid B H X h →
    ∀ (F σ : ℕ → ℂ), Good ε H F σ → (∀ v, F v ≠ 0 → v.Coprime h) →
    ∀ J ∈ (range (poolB ε H)).powersetCard (3 * k), ∀ Avoid ⊆ range (poolB ε H), Disjoint J Avoid →
      |term ρ (bigZ ε H) (Cut ε H) (Wall X) h X (masked ε H F J Avoid)| ≤ (X:ℝ)/(Real.log H)^A

def TypeOne : Prop := ∀ {ε B A : ℝ}, 0 < ε → ε < 1 → 0 < B → 0 < A →
    ∀ k : ℕ, 1 ≤ k → Test (@first pos) ε B A k

def TypeTwo : Prop := ∀ {ε B A : ℝ}, 0 < ε → ε < 1 → 0 < B → 0 < A →
    ∃ k : ℕ, 1 ≤ k ∧ Test (@second pos) ε B A k


end Ogp
end
