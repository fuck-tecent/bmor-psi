import Conjectures.Goldbach.Anon03Single.AsIExpandDefs
import Conjectures.Goldbach.Anon03Single.AsCore

open Finset Filter ArithmeticFunction ChowlaPoolTypeI
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ASingle.TI

def second (z S W h X : ℕ) (F : ℕ → ℂ) : ℝ :=
  let isGoodS : ℕ → Prop := fun s =>
    ChowlaCore.isSmooth z s ∧ s ≤ S ∧ s.Coprime h
  let α₀ : ℕ → ℝ := fun m => if m.Coprime h ∧ ChowlaCore.isRough z m then (moebius m : ℝ) else 0
  let β_raw : ℕ → ℝ := fun n =>
    if n.Coprime h ∧ isGoodS (ChowlaCore.smoothPart z n) ∧ W < ChowlaCore.roughPart z n then
      (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n) : ℝ) *
        (-(∑ d ∈ (ChowlaCore.roughPart z n).divisors, if d ≤ W then (moebius d : ℝ) else 0))
    else 0
  ∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_raw n * (F (m * n - h)).re else 0

def Valid (B : ℝ) (H X h : ℕ) : Prop :=
  1 ≤ h ∧ h ∣ H ∧ (h:ℝ) ≤ (Real.log H)^B ∧
  (H:ℝ) * Real.exp (-((Real.log H)^(3/5:ℝ))) ≤ X ∧ X ≤ H

def Test (term : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℂ) → ℝ) (ε B A : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, Valid B H X h →
    ∀ (F σ : ℕ → ℂ), Good ε H F σ → (∀ v, F v ≠ 0 → v.Coprime h) →
    ∀ J ∈ (range (poolB ε H)).powersetCard (3 * k), ∀ Avoid ⊆ range (poolB ε H), Disjoint J Avoid →
      |term (Zed ε H) (Cut ε H) (Wall X) h X (masked ε H F J Avoid)| ≤ (X:ℝ)/(Real.log H)^A

def TypeOne : Prop := ∀ {ε B A : ℝ}, 0 < ε → ε < 1 → 0 < B → 0 < A →
    ∀ k : ℕ, 1 ≤ k → Test first ε B A k

def TypeTwo : Prop := ∀ {ε B A : ℝ}, 0 < ε → ε < 1 → 0 < B → 0 < A →
    ∃ k : ℕ, 1 ≤ k ∧ Test second ε B A k

end ASingle.TI
