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

namespace Scholz

open Finset

def Avoids (Q : List (ℕ × ℕ)) (pat : ℕ × ℕ → Bool × Bool) (S : Finset ℕ) : Prop :=
  ∀ p ∈ Q, (decide (p.1 ∈ S), decide (p.2 ∈ S)) ≠ pat p

def pairElems (Q : List (ℕ × ℕ)) : List ℕ := Q.flatMap (fun p => [p.1, p.2])

lemma card_powerset_filter_insert {P : Finset ℕ → Prop} [DecidablePred P] {a : ℕ}
    {s : Finset ℕ} (ha : a ∉ s) :
    ((insert a s).powerset.filter P).card =
      (s.powerset.filter P).card + (s.powerset.filter (fun S => P (insert a S))).card := by
  rw [Finset.powerset_insert, Finset.filter_union, Finset.card_union_of_disjoint]
  · congr 1
    rw [Finset.filter_image, Finset.card_image_of_injOn]
    intro S hS T hT he
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hS hT
    have hSa : a ∉ S := fun h => ha (hS.1 h)
    have hTa : a ∉ T := fun h => ha (hT.1 h)
    have := congrArg (fun X => X.erase a) he
    simpa [Finset.erase_insert hSa, Finset.erase_insert hTa] using this
  · rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image] at h1 h2
    obtain ⟨T, -, rfl⟩ := h2.1
    exact ha (h1.1 (Finset.mem_insert_self a T))

open Classical in
theorem card_avoid : ∀ (Q : List (ℕ × ℕ)) (F : Finset ℕ) (pat : ℕ × ℕ → Bool × Bool),
    (pairElems Q).Nodup → (∀ x ∈ pairElems Q, x ∈ F) →
    (F.powerset.filter (fun S => Avoids Q pat S)).card * 4 ^ Q.length =
      3 ^ Q.length * 2 ^ F.card := by
  classical
  intro Q
  induction Q with
  | nil =>
    intro F pat _ _
    simp only [List.length_nil, pow_zero, mul_one, one_mul]
    rw [Finset.filter_true_of_mem (fun S _ => by unfold Avoids; intro p hp; simp at hp),
      Finset.card_powerset]
  | cons q Q ih =>
    intro F pat hnd hsub
    obtain ⟨a, a'⟩ := q
    simp only [pairElems, List.flatMap_cons, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.mem_append] at hnd
    obtain ⟨ha1, ha2, hnd'⟩ := hnd
    have haa : a ≠ a' := fun h => ha1 (Or.inl h)
    have haQ : a ∉ pairElems Q := fun h => ha1 (Or.inr h)
    have ha'Q : a' ∉ pairElems Q := ha2
    have haF : a ∈ F := hsub a (by simp [pairElems])
    have ha'F : a' ∈ F := hsub a' (by simp [pairElems])
    set F' := (F.erase a).erase a' with hF'
    have hF : F = insert a (insert a' F') := by
      rw [hF', Finset.insert_erase (Finset.mem_erase.mpr ⟨haa.symm, ha'F⟩), Finset.insert_erase haF]
    have haF' : a ∉ insert a' F' := by
      simp only [Finset.mem_insert, hF', Finset.mem_erase]; tauto
    have ha'F' : a' ∉ F' := by simp [hF']
    have hsub' : ∀ x ∈ pairElems Q, x ∈ F' := by
      intro x hx
      rw [hF', Finset.mem_erase, Finset.mem_erase]
      have hx2 : x ∈ pairElems ((a, a') :: Q) := by
        unfold pairElems; rw [List.flatMap_cons]; exact List.mem_append_right _ hx
      exact ⟨fun h => ha'Q (h ▸ hx), fun h => haQ (h ▸ hx), hsub x hx2⟩
    have ih' := ih F' pat hnd' hsub'
    
    have indep : ∀ (S : Finset ℕ) (x : ℕ), x ∉ pairElems Q →
        (Avoids Q pat (insert x S) ↔ Avoids Q pat S) := by
      intro S x hx
      unfold Avoids
      apply forall₂_congr
      intro p hp
      have h1 : p.1 ≠ x := fun h => hx (by rw [← h]; exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
      have h2 : p.2 ≠ x := fun h => hx (by rw [← h]; exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
      simp [Finset.mem_insert, h1, h2]
    
    have key : (F.powerset.filter (fun S => Avoids ((a, a') :: Q) pat S)).card =
        3 * (F'.powerset.filter (fun S => Avoids Q pat S)).card := by
      rw [hF, card_powerset_filter_insert haF', card_powerset_filter_insert ha'F',
        card_powerset_filter_insert ha'F']
      have hcons : ∀ S, Avoids ((a, a') :: Q) pat S ↔
          ((decide (a ∈ S), decide (a' ∈ S)) ≠ pat (a, a') ∧ Avoids Q pat S) := by
        intro S; unfold Avoids; simp [List.forall_mem_cons]
      have e : ∀ (b1 b2 : Bool) (T : Finset ℕ), T ⊆ F' →
          (Avoids ((a, a') :: Q) pat
            ((if b1 then insert a else id) ((if b2 then insert a' else id) T)) ↔
          ((b1, b2) ≠ pat (a, a') ∧ Avoids Q pat T)) := by
        intro b1 b2 T hT
        have hTa : a ∉ T := fun h => haF' (Finset.mem_insert_of_mem (hT h))
        have hTa' : a' ∉ T := fun h => ha'F' (hT h)
        rw [hcons]
        cases b1 <;> cases b2 <;>
          simp [hTa, hTa', haa, haa.symm, indep _ _ haQ, indep _ _ ha'Q]
      
      have c00 : ((F'.powerset.filter (fun S => Avoids ((a, a') :: Q) pat S))).card =
          if (false, false) = pat (a, a') then 0 else (F'.powerset.filter (Avoids Q pat)).card := by
        have : F'.powerset.filter (fun S => Avoids ((a, a') :: Q) pat S) =
            F'.powerset.filter (fun S => (false, false) ≠ pat (a, a') ∧ Avoids Q pat S) := by
          apply Finset.filter_congr
          intro S hS; have := e false false S (Finset.mem_powerset.mp hS); simpa using this
        rw [this]; split_ifs with h <;> simp [h]
      have c01 : ((F'.powerset.filter (fun S => Avoids ((a, a') :: Q) pat (insert a' S)))).card =
          if (false, true) = pat (a, a') then 0 else (F'.powerset.filter (Avoids Q pat)).card := by
        have : F'.powerset.filter (fun S => Avoids ((a, a') :: Q) pat (insert a' S)) =
            F'.powerset.filter (fun S => (false, true) ≠ pat (a, a') ∧ Avoids Q pat S) := by
          apply Finset.filter_congr
          intro S hS; have := e false true S (Finset.mem_powerset.mp hS); simpa using this
        rw [this]; split_ifs with h <;> simp [h]
      have c10 : ((F'.powerset.filter (fun S => Avoids ((a, a') :: Q) pat (insert a S)))).card =
          if (true, false) = pat (a, a') then 0 else (F'.powerset.filter (Avoids Q pat)).card := by
        have : F'.powerset.filter (fun S => Avoids ((a, a') :: Q) pat (insert a S)) =
            F'.powerset.filter (fun S => (true, false) ≠ pat (a, a') ∧ Avoids Q pat S) := by
          apply Finset.filter_congr
          intro S hS; have := e true false S (Finset.mem_powerset.mp hS); simpa using this
        rw [this]; split_ifs with h <;> simp [h]
      have c11 : ((F'.powerset.filter
          (fun S => Avoids ((a, a') :: Q) pat (insert a (insert a' S))))).card =
          if (true, true) = pat (a, a') then 0 else (F'.powerset.filter (Avoids Q pat)).card := by
        have : F'.powerset.filter (fun S => Avoids ((a, a') :: Q) pat (insert a (insert a' S))) =
            F'.powerset.filter (fun S => (true, true) ≠ pat (a, a') ∧ Avoids Q pat S) := by
          apply Finset.filter_congr
          intro S hS; have := e true true S (Finset.mem_powerset.mp hS); simpa using this
        rw [this]; split_ifs with h <;> simp [h]
      rw [c00, c01, c10, c11]
      rcases hp : pat (a, a') with ⟨b1, b2⟩
      cases b1 <;> cases b2 <;> simp <;> ring
    rw [key, List.length_cons, pow_succ, pow_succ, hF, Finset.card_insert_of_notMem haF',
      Finset.card_insert_of_notMem ha'F']
    calc 3 * (F'.powerset.filter (fun S => Avoids Q pat S)).card * (4 ^ Q.length * 4)
        = 3 * 4 * ((F'.powerset.filter (fun S => Avoids Q pat S)).card * 4 ^ Q.length) := by ring
      _ = 3 * 4 * (3 ^ Q.length * 2 ^ F'.card) := by rw [ih']
      _ = 3 ^ Q.length * 3 * 2 ^ (F'.card + 1 + 1) := by ring

end Scholz
