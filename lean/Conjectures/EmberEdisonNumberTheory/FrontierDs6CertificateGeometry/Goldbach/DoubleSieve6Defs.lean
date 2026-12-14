import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve5Defs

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

inductive Slot
  | left
  | right
  deriving DecidableEq

structure Term (α β : Type) where
  slot : Slot
  coefficient : ℝ
  left : α → ℝ
  right : β → ℝ

def tensorValue {α β : Type} (terms : List (Term α β)) (x : α) (y : β) : ℝ :=
  (terms.map fun b => b.coefficient * (b.left x * b.right y)).sum

def tensorMean {α β : Type} (meanLeft : (α → ℝ) → ℝ) (meanRight : (β → ℝ) → ℝ)
    (terms : List (Term α β)) : ℝ :=
  (terms.map fun b => b.coefficient * (meanLeft b.left * meanRight b.right)).sum

def indicator {α : Type} (p : α) (x : α) : ℝ := if x = p then 1 else 0

def offPrime {α β : Type} (p : α) (q : β) (x : α) (y : β) : Prop := ¬ (x = p ∧ y = q)

structure ResidualState (α β : Type) where
  terms : List (Term α β)
  left : α → ℝ
  right : β → ℝ

def ResidualState.start {α β : Type} (p : α) (q : β) (D : α → ℝ) : ResidualState α β where
  terms := [⟨.left, 1, D, indicator q⟩]
  left x := max 0 (D x - indicator p x)
  right := indicator q

def ResidualState.subtractRight {α β : Type} (s : ResidualState α β) (D : β → ℝ) :
    ResidualState α β where
  terms := ⟨.right, -1, s.left, D⟩ :: s.terms
  left := s.left
  right y := max 0 (s.right y - D y)

def ResidualState.subtractLeft {α β : Type} (s : ResidualState α β) (D : α → ℝ) :
    ResidualState α β where
  terms := ⟨.left, -1, D, s.right⟩ :: s.terms
  left x := max 0 (s.left x - D x)
  right := s.right

def ResidualState.corrected {α β : Type} (s : ResidualState α β) (slot : Slot) (peak : ℝ) :
    List (Term α β) :=
  match slot with
  | .left => ⟨.left, -peak, fun _ => 1, s.right⟩ :: s.terms
  | .right => ⟨.right, -peak, s.left, fun _ => 1⟩ :: s.terms

def ResidualState.terminalBound {α β : Type} (s : ResidualState α β) (slot : Slot)
    (peak : ℝ) (leftTypes : α → Prop) (rightTypes : β → Prop) : Prop :=
  match slot with
  | .left => ∀ x, leftTypes x → s.left x ≤ peak
  | .right => ∀ y, rightTypes y → s.right y ≤ peak

structure Chain (L R : Type) where
  first : L
  pairs : List (R × L)
  lastRight : Option R

def Chain.eval {α β L R : Type} (c : Chain L R) (p : α) (q : β)
    (leftScore : L → α → ℝ) (rightScore : R → β → ℝ) : ResidualState α β :=
  let s := c.pairs.foldl (fun s pair =>
    (s.subtractRight (rightScore pair.1)).subtractLeft (leftScore pair.2))
    (ResidualState.start p q (leftScore c.first))
  match c.lastRight with
  | none => s
  | some D => s.subtractRight (rightScore D)

def symmetricValue {α : Type} (K : α → α → ℝ) (x y : α) : ℝ :=
  (K x y + K y x) / 2

def rowCorrected {α : Type} (K : α → α → ℝ) (b : α → ℝ) (x y : α) : ℝ :=
  symmetricValue K x y - (b x + b y) / 2

def rowMaximum {α : Type} [Fintype α] (p : α) (K : α → α → ℝ) (x : α) : ℝ :=
  (insert 0 ((univ.filter (offPrime p p x)).image (symmetricValue K x))).sup'
    (insert_nonempty _ _) id

structure Grid where
  denominator : ℕ
  rough : ℕ
  typeILimit : ℕ
  shortLimit : ℕ
  primeKnots : List ℕ
  groupKnots : List ℕ
  aggregateKnots : List ℕ
  sideKnots : List ℕ

def Grid.exponent (g : Grid) : ℚ := (g.rough : ℚ) / g.denominator

structure Grid.Valid (g : Grid) (t : ℚ) : Prop where
  denominator_pos : 0 < g.denominator
  exponent_eq : g.exponent = t
  typeI : (g.typeILimit : ℚ) / g.denominator ≤ (1 + t) / 2
  short : (g.shortLimit : ℚ) / g.denominator ≤ 1 / 8 + t / 4
  prime_order : g.primeKnots.Pairwise (· < ·)
  group_order : g.groupKnots.Pairwise (· < ·)
  aggregate_order : g.aggregateKnots.Pairwise (· < ·)
  side_order : g.sideKnots.Pairwise (· < ·)
  first_prime : g.primeKnots.head? = some g.rough
  knots_le : ∀ b ∈ g.primeKnots ++ g.groupKnots, b ≤ g.denominator
  typeI_wall : g.typeILimit ∈ g.groupKnots
  short_wall : g.shortLimit ≤ g.rough ∨ g.shortLimit ∈ g.primeKnots
  aggregate_walls : ∀ b ∈ g.aggregateKnots, b ∈ g.groupKnots
  side_walls : ∀ b ∈ g.sideKnots, b ∈ g.groupKnots

def Grid.bin (g : Grid) (knots : List ℕ) (u : ℝ) : ℕ :=
  (knots.filter fun b => decide ((b : ℝ) ≤ g.denominator * u)).length

def Grid.primeCell (g : Grid) (u : ℝ) : ℕ := g.bin g.primeKnots u - 1

inductive RoughType
  | prime
  | composite (k : ℕ) (coordinates : Fin k → ℝ)

def Grid.openType (g : Grid) : RoughType → Prop
  | .prime => True
  | .composite k u =>
    2 ≤ k ∧ Monotone u ∧ (∑ i, u i) = 1 ∧ (∀ i, (g.exponent : ℝ) ≤ u i) ∧
      (∀ i, ∀ b ∈ g.shortLimit :: g.primeKnots, g.denominator * u i ≠ (b : ℝ)) ∧
      ∀ s ∈ DS5Plan.properGroups, ∀ b ∈ g.groupKnots,
        g.denominator * (∑ i ∈ s, u i) ≠ (b : ℝ)

inductive Key
  | constant
  | typeI (cells : List ℕ) (aggregate : Option ℕ)
  | full (cell : ℕ)
  | split (cell smaller : ℕ) (larger : Option ℕ)
  deriving DecidableEq

structure Table where
  scale : ℕ
  entries : List (Key × ℤ)

def Table.coeff (D : Table) (key : Key) : ℤ :=
  (D.entries.map fun entry => if entry.1 = key then entry.2 else 0).sum

def Table.Valid (D : Table) : Prop := 0 < D.scale

def Table.score (g : Grid) (D : Table) : RoughType → ℝ
  | .prime => (D.coeff .constant : ℝ) / D.scale
  | .composite k u =>
    let cell := fun i => g.primeCell (u i)
    let weight := fun s : Finset (Fin k) => ∑ i ∈ s, u i
    let old := ∑ s ∈ DS5Plan.properGroups,
      if g.denominator * weight s < (g.typeILimit : ℝ) then
        let cells := (s.toList.map cell).insertionSort (· ≤ ·)
        let aggregate := if s.card = 1 ∨ g.aggregateKnots = [] then none
          else some (g.bin g.aggregateKnots (weight s))
        D.coeff (.typeI cells aggregate)
      else 0
    let marked := univ.filter fun i => g.denominator * u i < (g.shortLimit : ℝ)
    let sides := fun i =>
      let rest := univ.erase i
      rest.powerset.filter fun s => s.Nonempty ∧ s ≠ rest
    let full := ∑ i ∈ marked, (sides i).card * D.coeff (.full (cell i))
    let splits := ∑ i ∈ marked, ∑ s ∈ sides i,
      let a := weight s
      let b := weight (univ.erase i \ s)
      let lo := g.bin g.sideKnots (min a b)
      let hi := g.bin g.sideKnots (max a b)
      D.coeff (.split (cell i) lo none) + D.coeff (.split (cell i) lo (some hi))
    (((D.coeff .constant + old + full : ℤ) : ℝ) + (splits : ℝ) / 2) / D.scale

def sortedSlice (t : ℚ) (k : ℕ) : Set (Fin k → ℝ) :=
  {u | Monotone (DS5Plan.closeSlice u) ∧ ∀ i, (t : ℝ) ≤ DS5Plan.closeSlice u i}

def typeMean (t : ℚ) (f : RoughType → ℝ) : ℝ :=
  f .prime + ∑ k ∈ Icc 1 (⌈(1 / t : ℚ)⌉₊ - 2),
    ∫ u : Fin k → ℝ in sortedSlice t k,
      f (.composite (k + 1) (DS5Plan.closeSlice u)) / ∏ i, DS5Plan.closeSlice u i

structure Witness where
  exponent : ℚ
  leftGrid : Grid
  rightGrid : Grid
  tables : Chain Table Table
  terminalSlot : Slot
  peak : ℚ
  margin : ℚ

def Witness.state (w : Witness) : ResidualState RoughType RoughType :=
  w.tables.eval .prime .prime (Table.score w.leftGrid) (Table.score w.rightGrid)

def Witness.terms (w : Witness) : List (Term RoughType RoughType) :=
  w.state.corrected w.terminalSlot w.peak

def allowance : ℝ := 1 / 10 ^ 12

def Witness.net (w : Witness) : ℝ :=
  tensorMean (typeMean w.exponent) (typeMean w.exponent) w.terms - allowance

structure Certificate (w : Witness) : Prop where
  range : (1 / 8 : ℚ) < w.exponent ∧ w.exponent < 1 / 7
  leftGrid : w.leftGrid.Valid w.exponent
  rightGrid : w.rightGrid.Valid w.exponent
  firstScale : w.tables.first.Valid
  pairScales : ∀ pair ∈ w.tables.pairs, pair.1.Valid ∧ pair.2.Valid
  lastScale : ∀ D ∈ w.tables.lastRight.toList, D.Valid
  prime : Table.score w.leftGrid w.tables.first .prime = 1
  peak : 0 ≤ w.peak
  terminal : w.state.terminalBound w.terminalSlot w.peak w.leftGrid.openType w.rightGrid.openType
  margin : 0 < w.margin ∧ (w.margin : ℝ) ≤ w.net

end
end Goldbach.DS6
