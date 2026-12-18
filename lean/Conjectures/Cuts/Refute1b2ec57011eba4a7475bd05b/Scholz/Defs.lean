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

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

def IsAdditionChain (c : List ℕ) : Prop :=
  c.head? = some 1 ∧
  c.Pairwise (· < ·) ∧
  ∀ x ∈ c, x ≠ 1 → ∃ y ∈ c, ∃ z ∈ c, x = y + z

instance (c : List ℕ) : Decidable (IsAdditionChain c) := by
  unfold IsAdditionChain; infer_instance

noncomputable def additionChainLength (n : ℕ) : ℕ :=
  sInf { r | ∃ c : List ℕ, IsAdditionChain c ∧ c.getLast? = some n ∧ c.length = r + 1 }

namespace Scholz

-- The chosen natural equals its argument. Its use avoids eagerly reducing enormous numerals.
noncomputable def selectedNat (n : ℕ) : ℕ :=
  Classical.choose (show ∃ m : ℕ, m = n from ⟨n, rfl⟩)

theorem selectedNat_eq (n : ℕ) : selectedNat n = n :=
  Classical.choose_spec (show ∃ m : ℕ, m = n from ⟨n, rfl⟩)

noncomputable def C : ℕ := selectedNat (2 ^ (10 ^ 6))
theorem C_def : C = 2 ^ (10 ^ 6) := selectedNat_eq _

noncomputable def q : ℕ := selectedNat (Nat.minFac ((2 ^ (C ^ 2)).factorial + 1))
theorem q_def : q = Nat.minFac ((2 ^ (C ^ 2)).factorial + 1) := selectedNat_eq _

theorem q_prime : q.Prime := by
  rw [q_def]
  exact Nat.minFac_prime (by have := Nat.factorial_pos (2 ^ (C ^ 2)); omega)

instance : Fact q.Prime := ⟨q_prime⟩

instance : NeZero q := ⟨q_prime.ne_zero⟩

noncomputable def D0 : ℕ := selectedNat (2 ^ 2 ^ (q ^ 10))
theorem D0_def : D0 = 2 ^ 2 ^ (q ^ 10) := selectedNat_eq _

def E (x : ℕ) : ℕ := 2 ^ (x ^ 20)

def D (i : ℕ) : ℕ := (E^[20])^[i] D0

theorem D_zero : D 0 = D0 := rfl

theorem D_succ (i : ℕ) : D (i + 1) = E^[20] (D i) :=
  Function.iterate_succ_apply' _ _ _

noncomputable def T : ℕ := selectedNat (D (D0 + 20))
theorem T_def : T = D (D0 + 20) := selectedNat_eq _

abbrev V3 := Fin 3 → ZMod q

def IsNormalized (x : V3) : Prop :=
  ∃ i : Fin 3, x i = 1 ∧ ∀ j : Fin 3, j < i → x j = 0

instance : DecidablePred IsNormalized := fun x => by
  unfold IsNormalized; infer_instance

structure Pt where
  vec : V3
  norm : IsNormalized vec
deriving DecidableEq

structure Ln where
  vec : V3
  norm : IsNormalized vec
deriving DecidableEq

theorem Pt.extVec {a b : Pt} (h : a.vec = b.vec) : a = b := by
  cases a; cases b; cases h; rfl

theorem Ln.extVec {a b : Ln} (h : a.vec = b.vec) : a = b := by
  cases a; cases b; cases h; rfl

def Pt.equivSubtype : Pt ≃ {x : V3 // IsNormalized x} where
  toFun P := ⟨P.vec, P.norm⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Ln.equivSubtype : Ln ≃ {x : V3 // IsNormalized x} where
  toFun L := ⟨L.vec, L.norm⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Pt := Fintype.ofEquiv _ Pt.equivSubtype.symm
instance : Fintype Ln := Fintype.ofEquiv _ Ln.equivSubtype.symm

def Inc (P : Pt) (L : Ln) : Prop := P.vec ⬝ᵥ L.vec = 0

instance : DecidableRel Inc := fun P L => by unfold Inc; infer_instance

def code (x : V3) : ℕ := (x 0).val * q ^ 2 + (x 1).val * q + (x 2).val

def Pt.rank (P : Pt) : ℕ := (Finset.univ.filter fun P' : Pt => code P'.vec < code P.vec).card

def Ln.rank (L : Ln) : ℕ := (Finset.univ.filter fun L' : Ln => code L'.vec < code L.vec).card

abbrev PLab := Pt × Fin (q ^ 2)

abbrev LLab := Ln × Fin (q ^ 2)

def pIdx (a : PLab) : ℕ := a.1.rank * q ^ 2 + a.2.val + 1

def lIdx (b : LLab) : ℕ := b.1.rank * q ^ 2 + b.2.val + 1

def v : ℕ := q ^ 2 + q + 1

def m : ℕ := v * q ^ 2

def alpha (a : PLab) : ℕ := T ^ pIdx a

def beta (b : LLab) : ℕ := T ^ (m + lIdx b)

def c : ℕ := T ^ (2 * m + 1)

def K : ℕ := v * (q ^ 2 - 1) + v * q + m

def IncPairs : Finset (PLab × LLab) := Finset.univ.filter fun p => Inc p.1.1 p.2.1

def n : ℕ := 2 ^ c + ∑ p ∈ IncPairs, 2 ^ (alpha p.1 + beta p.2)

def LowerBound : Prop :=
  ∀ ch : List ℕ, IsAdditionChain ch → ch.getLast? = some (2 ^ n - 1) →
    n - 1 + c + K < ch.length - 1

end Scholz
