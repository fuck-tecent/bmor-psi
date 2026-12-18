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

open Finset

namespace Scholz.S9_12

lemma log_split (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a * Real.logb 2 a + b * Real.logb 2 b + min a b ≤ (a + b) * Real.logb 2 (a + b) := by
  have hlog_mono : ∀ x y : ℝ, 0 < x → x ≤ y → Real.logb 2 x ≤ Real.logb 2 y :=
    fun x y hx hxy => Real.logb_le_logb_of_le (by norm_num) hx hxy
  have hlog2 : ∀ x : ℝ, 0 < x → Real.logb 2 (2 * x) = 1 + Real.logb 2 x := by
    intro x hx
    rw [Real.logb_mul (by norm_num) hx.ne', Real.logb_self_eq_one (by norm_num)]
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab]
    have h1 : a * Real.logb 2 a + a = a * Real.logb 2 (2 * a) := by rw [hlog2 a (by linarith)]; ring
    have h2 : a * Real.logb 2 (2 * a) ≤ a * Real.logb 2 (a + b) :=
      mul_le_mul_of_nonneg_left (hlog_mono _ _ (by linarith) (by linarith)) (by linarith)
    have h3 : b * Real.logb 2 b ≤ b * Real.logb 2 (a + b) :=
      mul_le_mul_of_nonneg_left (hlog_mono _ _ (by linarith) (by linarith)) (by linarith)
    nlinarith
  · rw [min_eq_right hab]
    have h1 : b * Real.logb 2 b + b = b * Real.logb 2 (2 * b) := by rw [hlog2 b (by linarith)]; ring
    have h2 : b * Real.logb 2 (2 * b) ≤ b * Real.logb 2 (a + b) :=
      mul_le_mul_of_nonneg_left (hlog_mono _ _ (by linarith) (by linarith)) (by linarith)
    have h3 : a * Real.logb 2 a ≤ a * Real.logb 2 (a + b) :=
      mul_le_mul_of_nonneg_left (hlog_mono _ _ (by linarith) (by linarith)) (by linarith)
    nlinarith

theorem cut_bound {X ι : Type*} [DecidableEq X] (c : ι → X → ℚ) (M : ℝ) (hM : 0 ≤ M) :
    ∀ (n : ℕ) (S : Finset X) (R : Finset (X × X)), S.card ≤ n → R ⊆ S ×ˢ S →
      (∀ p ∈ R, ∃ e, c e p.1 ≠ c e p.2) →
      (∀ x ∈ S, ∀ e, ((R.filter fun p => (p.1 = x ∨ p.2 = x) ∧ c e p.1 ≠ c e p.2).card : ℝ) ≤ M) →
      (R.card : ℝ) ≤ M * S.card * Real.logb 2 S.card := by
  classical
  intro n
  induction n with
  | zero =>
    intro S R hS hR _ _
    have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    have : R = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp; have := hR hp; simp at this
    subst this; simp
  | succ n ih =>
    intro S R hS hR h1 h2
    rcases R.eq_empty_or_nonempty with hRe | ⟨p, hp⟩
    · subst hRe
      simp only [Finset.card_empty, Nat.cast_zero]
      rcases Nat.eq_zero_or_pos S.card with h0 | h0
      · rw [h0]; simp
      · have : (1 : ℝ) ≤ S.card := by exact_mod_cast h0
        have : 0 ≤ Real.logb 2 (S.card : ℝ) := Real.logb_nonneg (by norm_num) this
        positivity
    obtain ⟨e, he⟩ := h1 p hp
    set θ := min (c e p.1) (c e p.2) with hθ
    set S1 := S.filter fun x => c e x ≤ θ with hS1
    set S2 := S.filter fun x => θ < c e x with hS2
    have hp1 : p.1 ∈ S := (Finset.mem_product.mp (hR hp)).1
    have hp2 : p.2 ∈ S := (Finset.mem_product.mp (hR hp)).2
    have hS1ne : S1.Nonempty := by
      rcases le_total (c e p.1) (c e p.2) with h | h
      · exact ⟨p.1, Finset.mem_filter.mpr ⟨hp1, by rw [hθ, min_eq_left h]⟩⟩
      · exact ⟨p.2, Finset.mem_filter.mpr ⟨hp2, by rw [hθ, min_eq_right h]⟩⟩
    have hS2ne : S2.Nonempty := by
      rcases lt_or_gt_of_ne he with h | h
      · exact ⟨p.2, Finset.mem_filter.mpr ⟨hp2, by rw [hθ, min_eq_left h.le]; exact h⟩⟩
      · exact ⟨p.1, Finset.mem_filter.mpr ⟨hp1, by rw [hθ, min_eq_right h.le]; exact h⟩⟩
    have hsum : S1.card + S2.card = S.card := by
      have h := Finset.card_filter_add_card_filter_not (s := S) (fun x => c e x ≤ θ)
      have h2 : S2 = S.filter (fun x => ¬ (c e x ≤ θ)) :=
        Finset.filter_congr (fun x _ => not_le.symm)
      rw [h2]; exact h
    have hc1 : S1.card ≤ n := by have := hS2ne.card_pos; omega
    have hc2 : S2.card ≤ n := by have := hS1ne.card_pos; omega
    set R1 := R.filter fun q => q.1 ∈ S1 ∧ q.2 ∈ S1 with hR1
    set R2 := R.filter fun q => q.1 ∈ S2 ∧ q.2 ∈ S2 with hR2
    set Rc := R.filter fun q => c e q.1 ≠ c e q.2 ∧ ((q.1 ∈ S1 ∧ q.2 ∈ S2) ∨ (q.1 ∈ S2 ∧ q.2 ∈ S1))
      with hRc
    have hcover : R ⊆ R1 ∪ R2 ∪ Rc := by
      intro q hq
      have hq1 : q.1 ∈ S := (Finset.mem_product.mp (hR hq)).1
      have hq2 : q.2 ∈ S := (Finset.mem_product.mp (hR hq)).2
      simp only [Finset.mem_union, Finset.mem_filter, hR1, hR2, hRc, hS1, hS2]
      by_cases a1 : c e q.1 ≤ θ <;> by_cases a2 : c e q.2 ≤ θ
      · exact Or.inl (Or.inl ⟨hq, ⟨hq1, a1⟩, ⟨hq2, a2⟩⟩)
      · refine Or.inr ⟨hq, ?_, Or.inl ⟨⟨hq1, a1⟩, ⟨hq2, lt_of_not_ge a2⟩⟩⟩
        intro h; rw [h] at a1; exact a2 a1
      · refine Or.inr ⟨hq, ?_, Or.inr ⟨⟨hq1, lt_of_not_ge a1⟩, ⟨hq2, a2⟩⟩⟩
        intro h; rw [h] at a1; exact a1 a2
      · exact Or.inl (Or.inr ⟨hq, ⟨hq1, lt_of_not_ge a1⟩, ⟨hq2, lt_of_not_ge a2⟩⟩)
    
    have hb1 : (R1.card : ℝ) ≤ M * S1.card * Real.logb 2 S1.card := by
      apply ih S1 R1 hc1
      · intro q hq
        have := (Finset.mem_filter.mp hq).2
        exact Finset.mem_product.mpr this
      · intro q hq; exact h1 q (Finset.mem_filter.mp hq).1
      · intro x hx e'
        have hx' : x ∈ S := (Finset.mem_filter.mp hx).1
        refine le_trans ?_ (h2 x hx' e')
        exact_mod_cast Finset.card_le_card (fun q hq => by
          have hq' := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq'.1).1, hq'.2⟩)
    have hb2 : (R2.card : ℝ) ≤ M * S2.card * Real.logb 2 S2.card := by
      apply ih S2 R2 hc2
      · intro q hq
        have := (Finset.mem_filter.mp hq).2
        exact Finset.mem_product.mpr this
      · intro q hq; exact h1 q (Finset.mem_filter.mp hq).1
      · intro x hx e'
        have hx' : x ∈ S := (Finset.mem_filter.mp hx).1
        refine le_trans ?_ (h2 x hx' e')
        exact_mod_cast Finset.card_le_card (fun q hq => by
          have hq' := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq'.1).1, hq'.2⟩)
    
    have hbc : (Rc.card : ℝ) ≤ M * min S1.card S2.card := by
      have key : ∀ Sm : Finset X, (∀ q ∈ Rc, q.1 ∈ Sm ∨ q.2 ∈ Sm) → Sm ⊆ S →
          (Rc.card : ℝ) ≤ M * Sm.card := by
        intro Sm hSm hSmS
        have hsub : Rc ⊆ Sm.biUnion fun x =>
            R.filter fun q => (q.1 = x ∨ q.2 = x) ∧ c e q.1 ≠ c e q.2 := by
          intro q hq
          have hq' := Finset.mem_filter.mp hq
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          rcases hSm q hq with h | h
          · exact ⟨q.1, h, hq'.1, Or.inl rfl, hq'.2.1⟩
          · exact ⟨q.2, h, hq'.1, Or.inr rfl, hq'.2.1⟩
        have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        calc (Rc.card : ℝ) ≤ ∑ x ∈ Sm, ((R.filter fun q => (q.1 = x ∨ q.2 = x) ∧
              c e q.1 ≠ c e q.2).card : ℝ) := by exact_mod_cast this
          _ ≤ ∑ x ∈ Sm, M := Finset.sum_le_sum (fun x hx => h2 x (hSmS hx) e)
          _ = M * Sm.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      rcases le_total S1.card S2.card with h | h
      · rw [min_eq_left (by exact_mod_cast h)]
        apply key S1 _ (Finset.filter_subset _ _)
        intro q hq
        rcases (Finset.mem_filter.mp hq).2.2 with h' | h'
        · exact Or.inl h'.1
        · exact Or.inr h'.2
      · rw [min_eq_right (by exact_mod_cast h)]
        apply key S2 _ (Finset.filter_subset _ _)
        intro q hq
        rcases (Finset.mem_filter.mp hq).2.2 with h' | h'
        · exact Or.inr h'.2
        · exact Or.inl h'.1
    have htot : (R.card : ℝ) ≤ R1.card + R2.card + Rc.card := by
      have a1 := Finset.card_le_card hcover
      have a2 := Finset.card_union_le (R1 ∪ R2) Rc
      have a3 := Finset.card_union_le R1 R2
      have : R.card ≤ R1.card + R2.card + Rc.card := by omega
      exact_mod_cast this
    have hlog := log_split (S1.card : ℝ) (S2.card : ℝ)
      (by exact_mod_cast hS1ne.card_pos) (by exact_mod_cast hS2ne.card_pos)
    have hS : (S.card : ℝ) = S1.card + S2.card := by exact_mod_cast hsum.symm
    rw [hS]
    have : M * (↑S1.card * Real.logb 2 ↑S1.card + ↑S2.card * Real.logb 2 ↑S2.card +
        min (S1.card : ℝ) S2.card) ≤ M * ((↑S1.card + ↑S2.card) * Real.logb 2 (↑S1.card + ↑S2.card)) :=
      mul_le_mul_of_nonneg_left hlog hM
    have hmin : (min S1.card S2.card : ℕ) = (min (S1.card : ℝ) S2.card) := by push_cast; rfl
    rw [hmin] at hbc
    nlinarith

end Scholz.S9_12
