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

structure LModel (d : ℕ) (Node Ω : Type*) where
  Lp : Node → Node → Finset Ω
  cost : Ω → Fin d → ℝ
  Mand : Node → Node → Node → Prop
  split₁ : ∀ u w v, Mand u w v → ∀ o ∈ Lp u v, ∃ o₁ ∈ Lp u w, ∃ o₂ ∈ Lp w v,
    cost o = cost o₁ + cost o₂
  split₂ : ∀ u w v, Mand u w v → ∀ o₁ ∈ Lp u w, ∀ o₂ ∈ Lp w v, ∃ o ∈ Lp u v,
    cost o = cost o₁ + cost o₂

namespace LModel

variable {d : ℕ} {Node Ω : Type*} (M : LModel d Node Ω)

noncomputable def dmin (u v : Node) (s : Fin d) : ℝ :=
  if h : (M.Lp u v).Nonempty then (M.Lp u v).inf' h (fun o => M.cost o s) else 0

noncomputable def dmax (u v : Node) (s : Fin d) : ℝ :=
  if h : (M.Lp u v).Nonempty then (M.Lp u v).sup' h (fun o => M.cost o s) else 0

lemma dmin_le {u v : Node} {o : Ω} (ho : o ∈ M.Lp u v) (s : Fin d) : M.dmin u v s ≤ M.cost o s := by
  unfold dmin; rw [dif_pos ⟨o, ho⟩]; exact Finset.inf'_le (f := fun o => M.cost o s) ho

lemma le_dmax {u v : Node} {o : Ω} (ho : o ∈ M.Lp u v) (s : Fin d) : M.cost o s ≤ M.dmax u v s := by
  unfold dmax; rw [dif_pos ⟨o, ho⟩]; exact Finset.le_sup' (f := fun o => M.cost o s) ho

lemma dmin_attained {u v : Node} (h : (M.Lp u v).Nonempty) (s : Fin d) :
    ∃ o ∈ M.Lp u v, M.cost o s = M.dmin u v s := by
  unfold dmin; rw [dif_pos h]
  obtain ⟨o, ho, e⟩ := Finset.exists_mem_eq_inf' h (fun o => M.cost o s)
  exact ⟨o, ho, e.symm⟩

lemma dmax_attained {u v : Node} (h : (M.Lp u v).Nonempty) (s : Fin d) :
    ∃ o ∈ M.Lp u v, M.cost o s = M.dmax u v s := by
  unfold dmax; rw [dif_pos h]
  obtain ⟨o, ho, e⟩ := Finset.exists_mem_eq_sup' h (fun o => M.cost o s)
  exact ⟨o, ho, e.symm⟩

lemma dmin_split {u w v : Node} (hm : M.Mand u w v) (h : (M.Lp u v).Nonempty) (s : Fin d) :
    M.dmin u v s = M.dmin u w s + M.dmin w v s := by
  obtain ⟨o, ho, e⟩ := M.dmin_attained h s
  obtain ⟨o₁, ho₁, o₂, ho₂, hc⟩ := M.split₁ u w v hm o ho
  have hne₁ : (M.Lp u w).Nonempty := ⟨o₁, ho₁⟩
  have hne₂ : (M.Lp w v).Nonempty := ⟨o₂, ho₂⟩
  obtain ⟨p₁, hp₁, e₁⟩ := M.dmin_attained hne₁ s
  obtain ⟨p₂, hp₂, e₂⟩ := M.dmin_attained hne₂ s
  obtain ⟨p, hp, hcp⟩ := M.split₂ u w v hm p₁ hp₁ p₂ hp₂
  apply le_antisymm
  · have := M.dmin_le hp s
    rw [hcp] at this; simp only [Pi.add_apply] at this; linarith
  · have h1 := M.dmin_le ho₁ s
    have h2 := M.dmin_le ho₂ s
    have := congrFun hc s; simp only [Pi.add_apply] at this; linarith

lemma dmax_split {u w v : Node} (hm : M.Mand u w v) (h : (M.Lp u v).Nonempty) (s : Fin d) :
    M.dmax u v s = M.dmax u w s + M.dmax w v s := by
  obtain ⟨o, ho, e⟩ := M.dmax_attained h s
  obtain ⟨o₁, ho₁, o₂, ho₂, hc⟩ := M.split₁ u w v hm o ho
  have hne₁ : (M.Lp u w).Nonempty := ⟨o₁, ho₁⟩
  have hne₂ : (M.Lp w v).Nonempty := ⟨o₂, ho₂⟩
  obtain ⟨p₁, hp₁, e₁⟩ := M.dmax_attained hne₁ s
  obtain ⟨p₂, hp₂, e₂⟩ := M.dmax_attained hne₂ s
  obtain ⟨p, hp, hcp⟩ := M.split₂ u w v hm p₁ hp₁ p₂ hp₂
  apply le_antisymm
  · have h1 := M.le_dmax ho₁ s
    have h2 := M.le_dmax ho₂ s
    have := congrFun hc s; simp only [Pi.add_apply] at this; linarith
  · have := M.le_dmax hp s
    rw [hcp] at this; simp only [Pi.add_apply] at this; linarith

end LModel

structure RowModel (d : ℕ) (Node Ω RL : Type*) extends LModel d Node Ω where
  src : Node
  snk : Node
   
  nodeOf : RL → Node
   
  leftA : RL → Bool
   
  κA : RL → Fin d → ℝ

structure ColModel {d : ℕ} {Node Ω RL : Type*} (R : RowModel d Node Ω RL) (ι CL : Type*) where
  k : Fin d → ℕ
  f : ι → Fin d → ℝ
  Cmp : Fin d → Prop
  Q : RL → CL → Finset ι
   
  leftG : CL → Bool
  side_eq : ∀ a γ, (Q a γ).Nonempty → R.leftA a = leftG γ
   
  yN : CL → Node
   
  wN : CL → Node
   
  Gs : CL → Finset (Fin d → ℝ)
  mand_left : ∀ a γ, (Q a γ).Nonempty → R.leftA a = true →
    R.Mand (yN γ) (wN γ) (R.nodeOf a) ∧ R.Mand R.src (wN γ) (R.nodeOf a)
  mand_right : ∀ a γ, (Q a γ).Nonempty → R.leftA a = false →
    R.Mand (R.nodeOf a) (wN γ) (yN γ) ∧ R.Mand (R.nodeOf a) (wN γ) R.snk
   
  repr : ∀ a γ, ∀ π ∈ Q a γ, ∀ s, Cmp s →
    ∃ o ∈ (if R.leftA a then R.Lp (yN γ) (R.nodeOf a) else R.Lp (R.nodeOf a) (yN γ)), ∃ g ∈ Gs γ,
      f π s = R.κA a s + R.cost o s + g s
   
  realize : ∀ a γ, (Q a γ).Nonempty → ∀ s, Cmp s →
    ∀ o ∈ (if R.leftA a then R.Lp (yN γ) (R.nodeOf a) else R.Lp (R.nodeOf a) (yN γ)),
      ∀ g ∈ Gs γ, ∃ π ∈ Q a γ, f π s = R.κA a s + R.cost o s + g s
   
  box : ∀ a γ, (Q a γ).Nonempty → ∀ s, Cmp s → ∃ φ : ℝ,
    ∀ o ∈ (if R.leftA a then R.Lp (yN γ) (R.nodeOf a) else R.Lp (R.nodeOf a) (yN γ)),
      ∀ g ∈ Gs γ, 0 ≤ φ + R.cost o s + g s ∧ φ + R.cost o s + g s ≤ (k s : ℝ) - 1
   
  ne_src : ∀ a γ, (Q a γ).Nonempty → R.leftA a = true → (R.Lp R.src (R.nodeOf a)).Nonempty
  ne_snk : ∀ a γ, (Q a γ).Nonempty → R.leftA a = false → (R.Lp (R.nodeOf a) R.snk).Nonempty

noncomputable def fmin {d : ℕ} {ι : Type*} (f : ι → Fin d → ℝ) (Q : Finset ι) (s : Fin d) : ℝ :=
  if h : Q.Nonempty then Q.inf' h (fun π => f π s) else 0

noncomputable def fmax {d : ℕ} {ι : Type*} (f : ι → Fin d → ℝ) (Q : Finset ι) (s : Fin d) : ℝ :=
  if h : Q.Nonempty then Q.sup' h (fun π => f π s) else 0

noncomputable def vmin {d : ℕ} (G : Finset (Fin d → ℝ)) (s : Fin d) : ℝ :=
  if h : G.Nonempty then G.inf' h (fun g => g s) else 0

noncomputable def vmax {d : ℕ} (G : Finset (Fin d → ℝ)) (s : Fin d) : ℝ :=
  if h : G.Nonempty then G.sup' h (fun g => g s) else 0

namespace RowModel

variable {d : ℕ} {Node Ω RL : Type*} (R : RowModel d Node Ω RL)

noncomputable def Am (a : RL) (s : Fin d) : ℝ :=
  R.κA a s + if R.leftA a then R.dmin R.src (R.nodeOf a) s else R.dmin (R.nodeOf a) R.snk s

noncomputable def Ap (a : RL) (s : Fin d) : ℝ :=
  R.κA a s + if R.leftA a then R.dmax R.src (R.nodeOf a) s else R.dmax (R.nodeOf a) R.snk s

end RowModel

namespace ColModel

variable {d : ℕ} {Node Ω RL ι CL : Type*} {R : RowModel d Node Ω RL} (M : ColModel R ι CL)

def adj (a : RL) (γ : CL) : Finset Ω :=
  if R.leftA a then R.Lp (M.yN γ) (R.nodeOf a) else R.Lp (R.nodeOf a) (M.yN γ)

noncomputable def Dm (γ : CL) (s : Fin d) : ℝ :=
  vmin (M.Gs γ) s + if M.leftG γ then R.dmin (M.yN γ) (M.wN γ) s - R.dmin R.src (M.wN γ) s
    else R.dmin (M.wN γ) (M.yN γ) s - R.dmin (M.wN γ) R.snk s

noncomputable def Dp (γ : CL) (s : Fin d) : ℝ :=
  vmax (M.Gs γ) s + if M.leftG γ then R.dmax (M.yN γ) (M.wN γ) s - R.dmax R.src (M.wN γ) s
    else R.dmax (M.wN γ) (M.yN γ) s - R.dmax (M.wN γ) R.snk s

lemma adj_dmin (a : RL) (γ : CL) (hne : (M.Q a γ).Nonempty) (hadj : (M.adj a γ).Nonempty)
    (s : Fin d) :
    (if R.leftA a then R.dmin (M.yN γ) (R.nodeOf a) s else R.dmin (R.nodeOf a) (M.yN γ) s) =
      (if R.leftA a then R.dmin R.src (R.nodeOf a) s else R.dmin (R.nodeOf a) R.snk s) +
      (if M.leftG γ then R.dmin (M.yN γ) (M.wN γ) s - R.dmin R.src (M.wN γ) s
        else R.dmin (M.wN γ) (M.yN γ) s - R.dmin (M.wN γ) R.snk s) := by
  have hside := M.side_eq a γ hne
  cases hl : R.leftA a
  · rw [hl] at hside
    simp only [Bool.false_eq_true, if_false, ← hside]
    obtain ⟨m1, m2⟩ := M.mand_right a γ hne hl
    have hadj' : (R.Lp (R.nodeOf a) (M.yN γ)).Nonempty := by
      unfold adj at hadj; rw [hl] at hadj; simpa using hadj
    rw [R.dmin_split m1 hadj' s, R.dmin_split m2 (M.ne_snk a γ hne hl) s]
    ring
  · rw [hl] at hside
    simp only [if_true, ← hside]
    obtain ⟨m1, m2⟩ := M.mand_left a γ hne hl
    have hadj' : (R.Lp (M.yN γ) (R.nodeOf a)).Nonempty := by
      unfold adj at hadj; rw [hl] at hadj; simpa using hadj
    rw [R.dmin_split m1 hadj' s, R.dmin_split m2 (M.ne_src a γ hne hl) s]
    ring

lemma adj_dmax (a : RL) (γ : CL) (hne : (M.Q a γ).Nonempty) (hadj : (M.adj a γ).Nonempty)
    (s : Fin d) :
    (if R.leftA a then R.dmax (M.yN γ) (R.nodeOf a) s else R.dmax (R.nodeOf a) (M.yN γ) s) =
      (if R.leftA a then R.dmax R.src (R.nodeOf a) s else R.dmax (R.nodeOf a) R.snk s) +
      (if M.leftG γ then R.dmax (M.yN γ) (M.wN γ) s - R.dmax R.src (M.wN γ) s
        else R.dmax (M.wN γ) (M.yN γ) s - R.dmax (M.wN γ) R.snk s) := by
  have hside := M.side_eq a γ hne
  cases hl : R.leftA a
  · rw [hl] at hside
    simp only [Bool.false_eq_true, if_false, ← hside]
    obtain ⟨m1, m2⟩ := M.mand_right a γ hne hl
    have hadj' : (R.Lp (R.nodeOf a) (M.yN γ)).Nonempty := by
      unfold adj at hadj; rw [hl] at hadj; simpa using hadj
    rw [R.dmax_split m1 hadj' s, R.dmax_split m2 (M.ne_snk a γ hne hl) s]
    ring
  · rw [hl] at hside
    simp only [if_true, ← hside]
    obtain ⟨m1, m2⟩ := M.mand_left a γ hne hl
    have hadj' : (R.Lp (M.yN γ) (R.nodeOf a)).Nonempty := by
      unfold adj at hadj; rw [hl] at hadj; simpa using hadj
    rw [R.dmax_split m1 hadj' s, R.dmax_split m2 (M.ne_src a γ hne hl) s]
    ring

theorem eq35 (a : RL) (γ : CL) (hne : (M.Q a γ).Nonempty) (s : Fin d) (hs : M.Cmp s) :
    fmin M.f (M.Q a γ) s = R.Am a s + M.Dm γ s ∧
    fmax M.f (M.Q a γ) s = R.Ap a s + M.Dp γ s ∧
    fmax M.f (M.Q a γ) s ≤ fmin M.f (M.Q a γ) s + ((M.k s : ℝ) - 1) := by
  classical
  obtain ⟨π0, hπ0⟩ := hne
  obtain ⟨o0, ho0, g0, hg0, -⟩ := M.repr a γ π0 hπ0 s hs
  have hadj : (M.adj a γ).Nonempty := ⟨o0, by unfold adj; exact ho0⟩
  have hG : (M.Gs γ).Nonempty := ⟨g0, hg0⟩
  
  set dA := if R.leftA a then R.dmin (M.yN γ) (R.nodeOf a) s else R.dmin (R.nodeOf a) (M.yN γ) s
    with hdA
  set dB := if R.leftA a then R.dmax (M.yN γ) (R.nodeOf a) s else R.dmax (R.nodeOf a) (M.yN γ) s
    with hdB
  have hadjEq : M.adj a γ = (if R.leftA a then R.Lp (M.yN γ) (R.nodeOf a)
      else R.Lp (R.nodeOf a) (M.yN γ)) := rfl
  have hdA_le : ∀ o ∈ M.adj a γ, dA ≤ R.cost o s := by
    intro o ho
    unfold adj at ho
    rw [hdA]; split_ifs with h <;> simp only [h, if_true, Bool.false_eq_true, if_false] at ho <;>
      exact R.dmin_le ho s
  have hle_dB : ∀ o ∈ M.adj a γ, R.cost o s ≤ dB := by
    intro o ho
    unfold adj at ho
    rw [hdB]; split_ifs with h <;> simp only [h, if_true, Bool.false_eq_true, if_false] at ho <;>
      exact R.le_dmax ho s
  have hdA_att : ∃ o ∈ M.adj a γ, R.cost o s = dA := by
    rw [hdA]; unfold adj; split_ifs with h
    · exact R.dmin_attained (by unfold adj at hadj; rw [if_pos h] at hadj; exact hadj) s
    · exact R.dmin_attained (by unfold adj at hadj; rw [if_neg h] at hadj; exact hadj) s
  have hdB_att : ∃ o ∈ M.adj a γ, R.cost o s = dB := by
    rw [hdB]; unfold adj; split_ifs with h
    · exact R.dmax_attained (by unfold adj at hadj; rw [if_pos h] at hadj; exact hadj) s
    · exact R.dmax_attained (by unfold adj at hadj; rw [if_neg h] at hadj; exact hadj) s
  
  have hgmin_le : ∀ g ∈ M.Gs γ, vmin (M.Gs γ) s ≤ g s := by
    intro g hg; unfold vmin; rw [dif_pos hG]; exact Finset.inf'_le (f := fun g => g s) hg
  have hle_gmax : ∀ g ∈ M.Gs γ, g s ≤ vmax (M.Gs γ) s := by
    intro g hg; unfold vmax; rw [dif_pos hG]; exact Finset.le_sup' (f := fun g => g s) hg
  have hgmin_att : ∃ g ∈ M.Gs γ, g s = vmin (M.Gs γ) s := by
    unfold vmin; rw [dif_pos hG]
    obtain ⟨g, hg, e⟩ := Finset.exists_mem_eq_inf' hG (fun g => g s)
    exact ⟨g, hg, e.symm⟩
  have hgmax_att : ∃ g ∈ M.Gs γ, g s = vmax (M.Gs γ) s := by
    unfold vmax; rw [dif_pos hG]
    obtain ⟨g, hg, e⟩ := Finset.exists_mem_eq_sup' hG (fun g => g s)
    exact ⟨g, hg, e.symm⟩
  
  have hQne : (M.Q a γ).Nonempty := ⟨π0, hπ0⟩
  have hmin : fmin M.f (M.Q a γ) s = R.κA a s + dA + vmin (M.Gs γ) s := by
    unfold fmin; rw [dif_pos hQne]
    apply le_antisymm
    · obtain ⟨o, ho, eo⟩ := hdA_att
      obtain ⟨g, hg, eg⟩ := hgmin_att
      obtain ⟨π, hπ, eπ⟩ := M.realize a γ hQne s hs o (by rw [← hadjEq]; exact ho) g hg
      calc (M.Q a γ).inf' hQne (fun π => M.f π s) ≤ M.f π s :=
            Finset.inf'_le (f := fun π => M.f π s) hπ
        _ = _ := by rw [eπ, eo, eg]
    · apply Finset.le_inf'
      intro π hπ
      obtain ⟨o, ho, g, hg, e⟩ := M.repr a γ π hπ s hs
      rw [e]
      have := hdA_le o (by rw [hadjEq]; exact ho)
      have := hgmin_le g hg
      linarith
  have hmax : fmax M.f (M.Q a γ) s = R.κA a s + dB + vmax (M.Gs γ) s := by
    unfold fmax; rw [dif_pos hQne]
    apply le_antisymm
    · apply Finset.sup'_le
      intro π hπ
      obtain ⟨o, ho, g, hg, e⟩ := M.repr a γ π hπ s hs
      rw [e]
      have := hle_dB o (by rw [hadjEq]; exact ho)
      have := hle_gmax g hg
      linarith
    · obtain ⟨o, ho, eo⟩ := hdB_att
      obtain ⟨g, hg, eg⟩ := hgmax_att
      obtain ⟨π, hπ, eπ⟩ := M.realize a γ hQne s hs o (by rw [← hadjEq]; exact ho) g hg
      calc _ = M.f π s := by rw [eπ, eo, eg]
        _ ≤ (M.Q a γ).sup' hQne (fun π => M.f π s) := Finset.le_sup' (f := fun π => M.f π s) hπ
  refine ⟨?_, ?_, ?_⟩
  · rw [hmin, hdA, M.adj_dmin a γ ⟨π0, hπ0⟩ hadj s]
    unfold RowModel.Am Dm; ring
  · rw [hmax, hdB, M.adj_dmax a γ ⟨π0, hπ0⟩ hadj s]
    unfold RowModel.Ap Dp; ring
  · rw [hmin, hmax]
    obtain ⟨φ, hφ⟩ := M.box a γ hQne s hs
    obtain ⟨o1, ho1, e1⟩ := hdA_att
    obtain ⟨g1, hg1, f1⟩ := hgmin_att
    obtain ⟨o2, ho2, e2⟩ := hdB_att
    obtain ⟨g2, hg2, f2⟩ := hgmax_att
    have b1 := (hφ o1 (by rw [← hadjEq]; exact ho1) g1 hg1).1
    have b2 := (hφ o2 (by rw [← hadjEq]; exact ho2) g2 hg2).2
    rw [e1, f1] at b1
    rw [e2, f2] at b2
    linarith

end ColModel

end Scholz.S9_12
