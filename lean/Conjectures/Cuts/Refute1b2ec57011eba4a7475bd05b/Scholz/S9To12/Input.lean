import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S9To12.Letters
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S9To12.Sec10
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S9To12.Sec10b
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S9To12.Sec11Model

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

open Finset

namespace Scholz.S9_12

open Scholz.S58

def Good9 {κ : Type*} [DecidableEq κ] (D9 : Sec9Data κ) (e : ℕ × ℕ) : Prop :=
  e ∈ D9.H ∧ e.1 ≠ 0 ∧ e.1 + 1 ≠ D9.i0 ∧ e.1 ∉ D9.ExRows ∧ e ∉ D9.ExPairs ∧ (0, e.2) ∉ D9.H

def Dom9 {κ : Type*} [DecidableEq κ] (D9 : Sec9Data κ) (Bad1 Bad2 : Finset ℕ)
    (GapRows : ℕ → Finset ℕ) (dp : ℕ → ℕ) (e : ℕ × ℕ) : Prop :=
  Good9 D9 e ∧ e.2 ∉ Bad1 ∧ e.2 ∉ Bad2 ∧ e.1 ∉ GapRows e.2 ∧ (dp e.2 : ℝ) ≤ lam q / 1000

open Classical in
 
structure Input912 (κ Bnd ι Node Ω RL CL Slot Head : Type*) [DecidableEq κ] [Fintype Bnd]
    [DecidableEq ι] [Fintype RL] [Fintype CL] where
  D9 : Sec9Data κ
  hrowLow : ∀ e ∈ D9.H, e.1 < D9.i0
  hcolHigh : ∀ e ∈ D9.H, D9.i0 ≤ e.2
  
  fe : ℕ × ℕ → Bnd
  colOfB : Bnd → ℕ
  hBnd : (Fintype.card Bnd : ℝ) ≤ 2 ^ 1000 * (q : ℝ) ^ 4
  Img : Submodule ℚ ((ℕ → ℚ) × (ℕ → ℚ))
  hImgFin : FiniteDimensional ℚ Img
  hImg : Module.finrank ℚ Img ≤ 2 * m + 2 ^ 30 * q ^ 3
  Qv : Bnd → (ℕ → ℚ) × (ℕ → ℚ)
  hQ1 : ∀ b, (Qv b).1 (colOfB b) = 1
  hQz : ∀ b j, colOfB b < j → (Qv b).1 j = 0 ∧ (Qv b).2 j = 0
  hcentral : ∀ e, Good9 D9 e → colOfB (fe e) = e.2 ∧ Pvec D9.i0 e.1 + Qv (fe e) ∈ Img
  
  Bad1 : Finset ℕ
  Nv : ℕ → (ℕ → ℚ) × (ℕ → ℚ)
  hBad1High : ∀ i ∈ Bad1, D9.i0 ≤ i
  hN1 : ∀ i ∈ Bad1, (Nv i).1 i = 0
  hN2 : ∀ i ∈ Bad1, (Nv i).2 i ≠ 0
  hNz : ∀ i ∈ Bad1, ∀ j, i < j → (Nv i).1 j = 0 ∧ (Nv i).2 j = 0
  hNimg : ∀ i ∈ Bad1, Nv i ∈ Img
  
  Bad2 : Finset ℕ
  Sl : Finset Slot
  colOfSlot : Slot → ℕ
  hs : Slot → ℝ
  δ : ℝ
  hsep : ∀ t ∈ Sl, ∀ t' ∈ Sl, t ≠ t' → δ ≤ |hs t - hs t'|
  Exc : Finset Slot
  hExc : (Exc.card : ℝ) ≤ 2 ^ 20 * (q : ℝ) ^ 3
  Xh : Finset Head
  ht : Head → ℝ
  hXh : (Xh.card : ℝ) ≤ 2 ^ 29 * (q : ℝ) ^ 3
  hBad2 : ∀ i ∈ Bad2, (∃ t ∈ Exc, colOfSlot t = i) ∨
    (∃ t ∈ Sl, colOfSlot t = i ∧ ∃ x ∈ Xh, |ht x - hs t| < δ / 2)
  
  dp : ℕ → ℕ
  hdp : ∑ i ∈ D9.H.image Prod.snd, dp i ≤ 2 ^ 300 * K
  GapRows : ℕ → Finset ℕ
  hGap : ∀ i, (GapRows i).card ≤ 2 * dp i
  
  F : ℕ → ℕ → FlowData (D9.i0 - 1) ι
  k : Fin (D9.i0 - 1) → ℕ
  hFk : ∀ i j, (F i j).k = k
  hFpos : ∀ i j, (F i j).Pos
  hFbal : ∀ i j, (F i j).Balanced
  fo : ℕ × ℕ → ℕ
  hfo : ∀ e, Dom9 D9 Bad1 Bad2 GapRows dp e → fo e < dp e.2
  hfoAct : ∀ (s : Fin (D9.i0 - 1)) i, Dom9 D9 Bad1 Bad2 GapRows dp ((s : ℕ) + 1, i) →
    0 < (F i (fo ((s : ℕ) + 1, i))).h s
  hHpos : ∀ i j (s : Fin (D9.i0 - 1)), 0 < (F i j).h s → ((s : ℕ) + 1, i) ∈ D9.H
  
  rlab : ℕ → ℕ → ι → RL
  clab : ℕ → ℕ → ι → CL
  rowOf : RL → Fin (D9.i0 - 1)
  colOf : CL → ℕ
  hrlab : ∀ i j, ∀ π ∈ (F i j).T, Dom9 D9 Bad1 Bad2 GapRows dp (((F i j).p π : ℕ) + 1, i) →
    fo (((F i j).p π : ℕ) + 1, i) = j → rowOf (rlab i j π) = (F i j).p π
  hclab : ∀ i j, ∀ π ∈ (F i j).T, Dom9 D9 Bad1 Bad2 GapRows dp (((F i j).p π : ℕ) + 1, i) →
    fo (((F i j).p π : ℕ) + 1, i) = j → colOf (clab i j π) = i
  hRL : (Fintype.card RL : ℝ) ≤ 2 ^ 1000 * (q : ℝ) ^ 4
  hCL : (Fintype.card CL : ℝ) ≤ 2 ^ 1000 * (q : ℝ) ^ ((400100 : ℝ) / 100000)
  
  RM : RowModel (D9.i0 - 1) Node Ω RL
  CM : ℕ → ℕ → ColModel RM ι CL
  hCMf : ∀ i j, (CM i j).f = (F i j).f
  hCMk : ∀ i j, (CM i j).k = k
  hCMQ : ∀ i j a γ, (CM i j).Q a γ = (F i j).T.filter fun π =>
    Dom9 D9 Bad1 Bad2 GapRows dp (((F i j).p π : ℕ) + 1, i) ∧ fo (((F i j).p π : ℕ) + 1, i) = j ∧
      rlab i j π = a ∧ clab i j π = γ
  hCMCmp : ∀ i j (s : Fin (D9.i0 - 1)),
    ((∃ e, Dom9 D9 Bad1 Bad2 GapRows dp e ∧ e.2 = i ∧ fo e = j ∧ e.1 = (s : ℕ) + 1) ∨
      (F i j).h s = 0) → (CM i j).Cmp s

end Scholz.S9_12
