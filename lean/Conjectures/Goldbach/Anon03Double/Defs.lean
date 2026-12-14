import Conjectures.Goldbach.Anon03Single.AsInner
import Conjectures.Goldbach.Anon03Double.Shift

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors,
Anon03Single.AsIDefs, AsIExpandDefs and AsInner,
Anon03Single.AsCore,
Anon03Single.AsCombineDefs.

We allow a bounded weight on the smooth part and use the positive translate.

The second orientation is restricted to integers missed by the first.
We keep an arbitrary bounded weight on the smooth part throughout the split.
-/

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (Ix rough smooth scale box Zed Cut Wall Valid)

/-- The weight may depend on H and the exceptional pattern being removed. -/
class Weight where
  val : ℕ → ℝ
  bd : ∀ s, |val s| ≤ 1

section
variable [Weight]

def wt (i : Ix) : ℝ := (Weight.val i.1) * (moebius i.2.1 : ℝ) *
  (moebius i.2.2.1 : ℝ) * (moebius i.2.2.2 : ℝ)

def amp (z S W h p r : ℕ) : ℝ :=
  ∑ i ∈ box z S W h, if p.Coprime (scale i) ∧ r ∣ scale i then wt i / (scale i : ℝ) else 0

def bil (X h : ℕ) (P : Finset ℕ) (σ G : ℕ → ℂ) (K : ℕ → ℕ → ℝ) : ℂ :=
  ∑ p ∈ P, ∑ t ∈ Icc 1 (endpt X h p), σ p * G t * (K p t : ℂ)

def combos (z S W h X : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ i ∈ box z S W h, (wt i : ℂ) *
    ∑ m ∈ Ioc 0 ((X - 1) / scale i), F (scale i * m + h)

def first (z S W h X : ℕ) (F : ℕ → ℂ) : ℝ :=
  let P₁ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
  ∑ s ∈ smooth z S h, ∑ d₁ ∈ rough z W h, ∑ d₂ ∈ rough z W h,
    (Weight.val s) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
      ∑ m ∈ Ioc 0 ((X - 1) / (s * d₁ * d₂)),
        if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁ * d₂ * m then
          (F ((s * d₁ * d₂) * m + h)).re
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
  ∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_raw n * (F (m * n + h)).re else 0

end

def Test (term : Weight → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℂ) → ℝ) (ε B A : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ [ρ : Weight], ∀ X h : ℕ, Valid B H X h →
    ∀ (F σ : ℕ → ℂ), Good ε H F σ → (∀ v, F v ≠ 0 → v.Coprime h) →
    ∀ J ∈ (range (poolB ε H)).powersetCard (3 * k), ∀ Avoid ⊆ range (poolB ε H), Disjoint J Avoid →
      |term ρ (Zed ε H) (Cut ε H) (Wall X) h X (masked ε H F J Avoid)| ≤ (X:ℝ)/(Real.log H)^A

def TypeOne : Prop := ∀ {ε B A : ℝ}, 0 < ε → ε < 1 → 0 < B → 0 < A →
    ∀ k : ℕ, 1 ≤ k → Test (@first) ε B A k

def TypeTwo : Prop := ∀ {ε B A : ℝ}, 0 < ε → ε < 1 → 0 < B → 0 < A →
    ∃ k : ℕ, 1 ≤ k ∧ Test (@second) ε B A k

end ADouble.TI
end
end

section
open ASingle Finset Filter ArithmeticFunction
open scoped Classical
namespace ADouble


/-- Typical cancellation restricted to inputs coprime to the shift. -/
def Core (k₀ : ℕ) : Prop :=
  ∀ {ε B A : ℝ}, 0 < ε → ε < 1 → 0 < B → 0 < A →
  ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, 1 ≤ h → h ∣ H →
    (h : ℝ) ≤ (Real.log H)^B → (H : ℝ) * Real.exp (-((Real.log H)^(3/5 : ℝ))) ≤ X → X ≤ H →
    ∀ F σ : ℕ → ℂ, Good ε H F σ →
    ‖∑ n ∈ (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (n + h) ∧ ¬ Typical ε H k₀ n),
        ((liouville n : ℤ) : ℂ) * F (n + h)‖ ≤ (X : ℝ)/(Real.log H)^A


end ADouble
end

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI

def realSum (ε : ℝ) (H k₀ k X h : ℕ) (F : ℕ → ℂ) : ℝ :=
  ∑ n ∈ (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (n + h) ∧ ¬ Typical ε H k₀ n),
    (liouville n : ℝ) * (F (n + h)).re

def missedWeight (ε : ℝ) (H k₀ : ℕ) : Weight where
  val n := if ¬ Typical ε H k₀ n then (liouville n:ℝ) else 0
  bd n := by
    split
    · exact ChowlaLiouvilleTypeI.abs_liouville_real_le_one n
    · simp

def trimmed [Weight] (ε : ℝ) (H k X h z S W : ℕ) (F : ℕ → ℂ) : ℝ :=
  ∑ n ∈ (Ioo 0 X).filter (fun n =>
      n.Coprime h ∧ Typical ε H k (n + h) ∧
      ChowlaCore.smoothPart z n ≤ S ∧ W < ChowlaCore.roughPart z n),
    (Weight.val (ChowlaCore.smoothPart z n)) *
      (moebius (ChowlaCore.roughPart z n) : ℝ) * (F (n + h)).re

def skipSet (J : Finset ℕ) : Finset ℕ := (range (J.sup id)) \ J

end ADouble.TI
end
end
