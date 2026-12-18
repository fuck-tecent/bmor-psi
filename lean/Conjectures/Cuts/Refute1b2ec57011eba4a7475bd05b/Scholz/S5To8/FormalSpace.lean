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
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S5To8.Grouping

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

namespace Scholz.S58

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

abbrev ZV (σ : Type*) := Option σ → ℤ

abbrev QV (σ : Type*) := Option σ → ℚ

def oneZ : ZV σ := Pi.single none 1

def valO (val : σ → ℤ) : Option σ → ℤ := fun o => o.elim 1 val

def evZ (val : σ → ℤ) (x : ZV σ) : ℤ := ∑ o, x o * valO val o

theorem evZ_add (val : σ → ℤ) (x y : ZV σ) : evZ val (x + y) = evZ val x + evZ val y := by
  simp [evZ, add_mul, Finset.sum_add_distrib]

theorem evZ_sub (val : σ → ℤ) (x y : ZV σ) : evZ val (x - y) = evZ val x - evZ val y := by
  simp [evZ, sub_mul, Finset.sum_sub_distrib]

theorem evZ_smul (val : σ → ℤ) (c : ℤ) (x : ZV σ) : evZ val (c • x) = c * evZ val x := by
  unfold evZ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem evZ_oneZ (val : σ → ℤ) : evZ val (oneZ (σ := σ)) = 1 := by
  unfold evZ oneZ
  rw [Finset.sum_eq_single none]
  · simp [valO]
  · intro o _ ho; simp [Pi.single_apply, ho]
  · simp

def toQ (x : ZV σ) : QV σ := fun o => (x o : ℚ)

theorem toQ_add (x y : ZV σ) : toQ (x + y) = toQ x + toQ y := by
  funext o; simp [toQ]

theorem toQ_sub (x y : ZV σ) : toQ (x - y) = toQ x - toQ y := by
  funext o; simp [toQ]

theorem toQ_smul (c : ℤ) (x : ZV σ) : toQ (c • x) = (c : ℚ) • toQ x := by
  funext o; simp [toQ]

def smallRel (val : σ → ℤ) (R : ℕ) : Set (QV σ) :=
  toQ '' {x : ZV σ | (∀ o, |x o| ≤ R) ∧ evZ val x = 0}

def relSpace (val : σ → ℤ) (R : ℕ) : Submodule ℚ (QV σ) :=
  Submodule.span ℚ (smallRel val R)

structure Assignment (val : σ → ℤ) (R : ℕ) where
  φ : QV σ →ₗ[ℚ] ℝ
  kills : ∀ x ∈ relSpace val R, φ x = 0
  one : φ (toQ oneZ) = 1

namespace Assignment

variable {val : σ → ℤ} {R : ℕ} (A : Assignment val R)

noncomputable def z (x : ZV σ) : ℝ := A.φ (toQ x)

theorem z_add (x y : ZV σ) : A.z (x + y) = A.z x + A.z y := by
  simp [z, toQ_add]

theorem z_sub (x y : ZV σ) : A.z (x - y) = A.z x - A.z y := by
  simp [z, toQ_sub]

theorem z_zero : A.z (0 : ZV σ) = 0 := by
  have := A.z_add 0 0; simp at this; linarith

theorem z_neg (x : ZV σ) : A.z (-x) = - A.z x := by
  have := A.z_add x (-x); simp [A.z_zero] at this; linarith

theorem z_smul (c : ℤ) (x : ZV σ) : A.z (c • x) = c * A.z x := by
  simp only [z, toQ_smul]
  rw [LinearMap.map_smul_of_tower]
  simp [Rat.smul_def]

theorem z_sum {ι : Type*} (s : Finset ι) (f : ι → ZV σ) :
    A.z (∑ i ∈ s, f i) = ∑ i ∈ s, A.z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [A.z_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, A.z_add, ih]

theorem z_of_small {x : ZV σ} (hx : ∀ o, |x o| ≤ R) (hv : evZ val x = 0) : A.z x = 0 :=
  A.kills _ (Submodule.subset_span ⟨x, ⟨hx, hv⟩, rfl⟩)

theorem z_sub_eq {x y : ZV σ} (c0 : ℕ) (hx : ∀ o, |x o| ≤ c0) (hy : ∀ o, |y o| ≤ c0)
    (hR : 2 * c0 + |evZ val x - evZ val y| ≤ R) :
    A.z x - A.z y = (evZ val x - evZ val y : ℤ) := by
  set δ := evZ val x - evZ val y
  have hrel : A.z (x - y - δ • oneZ) = 0 := by
    apply A.z_of_small
    · intro o
      cases o with
      | none =>
        simp only [Pi.sub_apply, Pi.smul_apply, oneZ, Pi.single_eq_same, smul_eq_mul, mul_one]
        have h1 := hx none; have h2 := hy none
        calc |x none - y none - δ| ≤ |x none| + |y none| + |δ| := by
              have := abs_sub (x none - y none) δ
              have := abs_sub (x none) (y none)
              linarith
          _ ≤ R := by push_cast; linarith
      | some s =>
        simp only [Pi.sub_apply, Pi.smul_apply, oneZ, smul_eq_mul]
        rw [Pi.single_apply, if_neg (by simp), mul_zero, sub_zero]
        have h1 := hx (some s); have h2 := hy (some s)
        calc |x (some s) - y (some s)| ≤ |x (some s)| + |y (some s)| := abs_sub _ _
          _ ≤ R := by push_cast; linarith [abs_nonneg δ]
    · rw [evZ_sub, evZ_sub, evZ_smul, evZ_oneZ]; ring
  rw [A.z_sub, A.z_sub, A.z_smul] at hrel
  have h1 : A.z oneZ = 1 := A.one
  rw [h1] at hrel
  linarith

end Assignment

theorem transfer_signed {ι : Type*} [DecidableEq ι] (val : σ → ℤ) (R : ℕ)
    (s : Finset ι) (a : ι → ℤ) (E : ι → ZV σ) (c0 g : ℕ)
    (hcoef : ∀ i ∈ s, ∀ o, |E i o| ≤ c0)
    (hsum : ∑ i ∈ s, (a i : ℝ) * (2:ℝ) ^ ((evZ val (E i) : ℤ) : ℝ) = 0)
    (hA : ∑ i ∈ s, |a i| < 2 ^ g) (hR : 2 * c0 + s.card * g ≤ R)
    (A : Assignment val R) :
    ∑ i ∈ s, (a i : ℝ) * (2:ℝ) ^ (A.z (E i)) = 0 := by
  classical
  rcases s.eq_empty_or_nonempty with hse | hne
  · simp [hse]
  set m := (s.image (fun i => evZ val (E i))).min' (hne.image _) with hm
  have hmle : ∀ i ∈ s, m ≤ evZ val (E i) := fun i hi =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
  set e : ι → ℕ := fun i => (evZ val (E i) - m).toNat with he
  have he' : ∀ i ∈ s, (e i : ℤ) = evZ val (E i) - m := fun i hi => by
    simp only [he]; rw [Int.toNat_of_nonneg (by linarith [hmle i hi])]
  have hint : ∑ i ∈ s, a i * 2 ^ e i = 0 := by
    have h1 : ∑ i ∈ s, (a i : ℝ) * (2:ℝ) ^ ((e i : ℕ) : ℝ) = 0 := by
      have : ∑ i ∈ s, (a i : ℝ) * (2:ℝ) ^ ((e i : ℕ) : ℝ) =
          (2:ℝ) ^ (-(m:ℝ)) * ∑ i ∈ s, (a i : ℝ) * (2:ℝ) ^ ((evZ val (E i) : ℤ) : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have : ((e i : ℕ) : ℝ) = -(m:ℝ) + ((evZ val (E i) : ℤ) : ℝ) := by
          have := he' i hi
          have : ((e i : ℤ) : ℝ) = ((evZ val (E i) - m : ℤ) : ℝ) := by rw [this]
          push_cast at this ⊢; linarith
        rw [this, Real.rpow_add (by norm_num)]; ring
      rw [this, hsum, mul_zero]
    have h2 : ((∑ i ∈ s, a i * 2 ^ e i : ℤ) : ℝ) = 0 := by
      push_cast
      rw [← h1]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.rpow_natCast]
    exact_mod_cast h2
  have hx : ∀ i ∈ s, ∀ j ∈ s, Linked s e g i j →
      (A.z (E i) - m) - (A.z (E j) - m) = (e i : ℝ) - e j := by
    intro i hi j hj hl
    have hd : |evZ val (E i) - evZ val (E j)| ≤ s.card * g := by
      have hei := he' i hi; have hej := he' j hj
      rcases le_total (e i) (e j) with hle | hle
      · have := linked_dist_le s e g hl hle
        have hc : ((e j - e i : ℕ) : ℤ) ≤ s.card * g := by exact_mod_cast this
        rw [Nat.cast_sub hle] at hc
        rw [abs_le]; constructor <;> linarith
      · have hl' : Linked s e g j i := fun t ht => (hl t ht).symm
        have := linked_dist_le s e g hl' hle
        have hc : ((e i - e j : ℕ) : ℤ) ≤ s.card * g := by exact_mod_cast this
        rw [Nat.cast_sub hle] at hc
        rw [abs_le]; constructor <;> linarith
    have hz := A.z_sub_eq c0 (hcoef i hi) (hcoef j hj) (by
      have : (2 * c0 + s.card * g : ℤ) ≤ R := by exact_mod_cast hR
      linarith)
    have hei := he' i hi; have hej := he' j hj
    have : ((e i : ℤ) : ℝ) - ((e j : ℤ) : ℝ) = ((evZ val (E i) - evZ val (E j) : ℤ) : ℝ) := by
      rw [hei, hej]; push_cast; ring
    push_cast at this hz ⊢
    linarith
  have := group_transfer a e g (fun i => A.z (E i) - m) s hint hA hx
  have hfin : ∑ i ∈ s, (a i : ℝ) * (2:ℝ) ^ (A.z (E i)) =
      (2:ℝ) ^ (m:ℝ) * ∑ i ∈ s, (a i : ℝ) * (2:ℝ) ^ (A.z (E i) - m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show A.z (E i) = (m:ℝ) + (A.z (E i) - m) by ring, Real.rpow_add (by norm_num)]
    ring_nf
  rw [hfin, this, mul_zero]

end Scholz.S58
