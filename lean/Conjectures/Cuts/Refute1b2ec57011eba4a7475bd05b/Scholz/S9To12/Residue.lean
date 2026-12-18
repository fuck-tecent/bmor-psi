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
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S5To8.Flow
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S9To12.Selection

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

section WalkLemmas

variable {V ε : Type*} {E : Finset ε} {tail head : ε → V}

lemma walk_cons_tail {u w : V} {e : ε} {l : List ε} (h : Walk E tail head u w (e :: l)) :
    u = tail e := by
  cases h with
  | cons _ _ _ => rfl

lemma walk_take {u w : V} {l : List ε} (h : Walk E tail head u w l) (n : ℕ) (hn : n < l.length) :
    Walk E tail head u (tail l[n]) (l.take n) := by
  have hl : l = l.take n ++ l.drop n := (List.take_append_drop n l).symm
  rw [hl] at h
  obtain ⟨v, h1, h2⟩ := Walk.split h
  rw [List.drop_eq_getElem_cons hn] at h2
  rw [← walk_cons_tail h2]
  exact h1

end WalkLemmas

section FlowWalk

variable {d : ℕ} {ι : Type*} [DecidableEq ι] (Fd : FlowData d ι)

lemma disp_append (l₁ l₂ : List (ι × (Fin d → ℕ))) :
    Fd.disp (l₁ ++ l₂) = Fd.disp l₁ + Fd.disp l₂ := by
  simp [FlowData.disp, List.map_append, List.sum_append]

lemma tail_getElem {u w : Fin d → ℝ} {l : List (ι × (Fin d → ℕ))}
    (h : Walk Fd.edges Fd.tail Fd.head u w l) (n : ℕ) (hn : n < l.length) :
    Fd.tail l[n] = u + ncast (Fd.disp (l.take n)) :=
  FlowData.walk_eq (walk_take h n hn)

lemma tail_lt_of_step (hP : Fd.Pos) {u w : Fin d → ℝ} {l : List (ι × (Fin d → ℕ))}
    (h : Walk Fd.edges Fd.tail Fd.head u w l) {n n' n'' : ℕ} (hn : n ≤ n') (hn' : n' < n'')
    (hn'' : n'' < l.length) (s : Fin d) (hs : Fd.p (l[n']'(by omega)).1 = s) :
    Fd.tail (l[n]'(by omega)) s + Fd.k s ≤ Fd.tail l[n''] s := by
  rw [tail_getElem Fd h n (by omega), tail_getElem Fd h n'' hn'']
  have htake : l.take n'' = l.take n ++ (l.drop n).take (n'' - n) := by
    conv_lhs => rw [show n'' = n + (n'' - n) by omega]
    rw [List.take_add]
  rw [htake, disp_append, ncast_add]
  simp only [Pi.add_apply, ncast]
  have hmem : l[n']'(by omega) ∈ (l.drop n).take (n'' - n) := by
    rw [List.mem_iff_getElem]
    refine ⟨n' - n, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]; omega
    · simp only [List.getElem_take, List.getElem_drop]
      congr 1; omega
  have := FlowData.disp_pos_of_mem (D := Fd) hP hmem
  rw [hs] at this
  have : (Fd.k s : ℝ) ≤ (Fd.disp ((l.drop n).take (n'' - n)) s : ℝ) := by exact_mod_cast this
  linarith

lemma tail_dvd {u w : Fin d → ℝ} {l : List (ι × (Fin d → ℕ))}
    (h : Walk Fd.edges Fd.tail Fd.head u w l) (n : ℕ) (hn : n < l.length) (s : Fin d)
    (hu : u s = 0) : ∃ m : ℤ, Fd.tail l[n] s = (Fd.k s : ℝ) * m := by
  classical
  rw [tail_getElem Fd h n hn]
  simp only [Pi.add_apply, ncast, hu, zero_add]
  have hdvd : Fd.k s ∣ Fd.disp (l.take n) s := by
    rw [FlowData.disp_apply]
    apply List.dvd_sum
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have := (List.mem_filter.mp he).2
    simp only [decide_eq_true_eq] at this
    simp [this]
  obtain ⟨m, hm⟩ := hdvd
  exact ⟨m, by rw [hm]; push_cast; ring⟩

end FlowWalk

section Residue

variable {d : ℕ} {ι : Type*} [DecidableEq ι] (Fd : FlowData d ι)

noncomputable def rres (ρ : Fin d → Fin 2) : Fin d → ℕ :=
  fun s => if Fd.h s = 0 ∧ ρ s = 1 then Fd.k s - 1 else 0

lemma rres_mem_box (hP : Fd.Pos) (ρ : Fin d → Fin 2) : rres Fd ρ ∈ box Fd.k := by
  show rres Fd ρ ∈ Fintype.piFinset fun s => Finset.range (Fd.k s)
  rw [Fintype.mem_piFinset]
  intro s
  rw [Finset.mem_range]
  unfold rres
  have := hP.k_pos s
  split_ifs <;> omega

noncomputable def lmin (Q : Finset ι) (s : Fin d) : ℝ :=
  if h : Q.Nonempty then Q.inf' h (fun π => Fd.f π s) else 0

noncomputable def lmax (Q : Finset ι) (s : Fin d) : ℝ :=
  if h : Q.Nonempty then Q.sup' h (fun π => Fd.f π s) else 0

lemma lmin_le {Q : Finset ι} {π : ι} (hπ : π ∈ Q) (s : Fin d) : lmin Fd Q s ≤ Fd.f π s := by
  unfold lmin
  rw [dif_pos ⟨π, hπ⟩]
  exact Finset.inf'_le (f := fun π => Fd.f π s) hπ

lemma le_lmax {Q : Finset ι} {π : ι} (hπ : π ∈ Q) (s : Fin d) : Fd.f π s ≤ lmax Fd Q s := by
  unfold lmax
  rw [dif_pos ⟨π, hπ⟩]
  exact Finset.le_sup' (f := fun π => Fd.f π s) hπ

lemma lmin_attained {Q : Finset ι} (hQ : Q.Nonempty) (s : Fin d) :
    ∃ π ∈ Q, Fd.f π s = lmin Fd Q s := by
  unfold lmin
  rw [dif_pos hQ]
  obtain ⟨π, hπ, h⟩ := Finset.exists_mem_eq_inf' hQ (fun π => Fd.f π s)
  exact ⟨π, hπ, h.symm⟩

lemma lmax_attained {Q : Finset ι} (hQ : Q.Nonempty) (s : Fin d) :
    ∃ π ∈ Q, Fd.f π s = lmax Fd Q s := by
  unfold lmax
  rw [dif_pos hQ]
  obtain ⟨π, hπ, h⟩ := Finset.exists_mem_eq_sup' hQ (fun π => Fd.f π s)
  exact ⟨π, hπ, h.symm⟩

def Usable (Q : Finset ι) (ρ : Fin d → Fin 2) : Prop :=
  ∃ π ∈ Q, ∀ s, Fd.h s = 0 → s < Fd.p π → Fd.f π s = (rres Fd ρ s : ℝ)

noncomputable def Viol (Q : Finset ι) (p : Fin d) : Finset (Fin d) :=
  univ.filter fun s => Fd.h s = 0 ∧
    ¬ (lmin Fd Q s = 0 ∧ lmax Fd Q s = if s < p then (Fd.k s : ℝ) - 1 else 0)

variable {Fd}

lemma forced (hP : Fd.Pos) (hB : Fd.Balanced) {Q : Finset ι} (hQT : Q ⊆ Fd.T) {p : Fin d}
    (hQp : ∀ π ∈ Q, Fd.p π = p) (hQ : Q.Nonempty) {s : Fin d} (hs : s ∈ Viol Fd Q p) :
    ∃ g : Fin 2, ∀ ρ, Usable Fd Q ρ → ρ s = g := by
  classical
  simp only [Viol, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  obtain ⟨hs0, hviol⟩ := hs
  obtain ⟨π0, hπ0⟩ := hQ
  have hp : 0 < Fd.h p := by rw [← hQp π0 hπ0]; exact FlowData.h_pos_of_term hP hB (hQT hπ0)
  have hsp : s ≠ p := by intro h; rw [h] at hs0; rw [hs0] at hp; exact lt_irrefl 0 hp
  rcases lt_or_gt_of_ne hsp with hlt | hgt
  · 
    rw [if_pos hlt] at hviol
    have hk := hP.k_pos s
    have hbd : ∀ π ∈ Q, 0 ≤ Fd.f π s ∧ Fd.f π s + 1 ≤ Fd.k s := fun π hπ =>
      FlowData.f_inactive_below hP hB (hQT hπ) hs0
    have hcast : ((Fd.k s - 1 : ℕ) : ℝ) = (Fd.k s : ℝ) - 1 := by
      rw [Nat.cast_sub hk]; simp
    by_cases hmin : lmin Fd Q s = 0
    · 
      have hmax : lmax Fd Q s ≠ (Fd.k s : ℝ) - 1 := fun h => hviol ⟨hmin, h⟩
      obtain ⟨π1, hπ1, hf1⟩ := lmax_attained Fd ⟨π0, hπ0⟩ s
      have hlt' : lmax Fd Q s < (Fd.k s : ℝ) - 1 := by
        have := (hbd π1 hπ1).2
        rw [hf1] at this
        exact lt_of_le_of_ne (by linarith) hmax
      refine ⟨0, fun ρ hρ => ?_⟩
      obtain ⟨π, hπ, hfπ⟩ := hρ
      have h1 := hfπ s hs0 (by rw [hQp π hπ]; exact hlt)
      have h2 := le_lmax Fd hπ s
      by_contra hne
      have hρ1 : ρ s = 1 := by
        rcases Fin.exists_fin_two.mp ⟨ρ s, rfl⟩ with h | h <;> [exact absurd h hne; exact h]
      simp only [rres, hs0, hρ1, and_self, if_true] at h1
      rw [hcast] at h1
      linarith
    · 
      obtain ⟨π1, hπ1, hf1⟩ := lmin_attained Fd ⟨π0, hπ0⟩ s
      have hpos : 0 < lmin Fd Q s := by
        have := (hbd π1 hπ1).1
        rw [hf1] at this
        exact lt_of_le_of_ne this (Ne.symm hmin)
      refine ⟨1, fun ρ hρ => ?_⟩
      obtain ⟨π, hπ, hfπ⟩ := hρ
      have h1 := hfπ s hs0 (by rw [hQp π hπ]; exact hlt)
      have h2 := lmin_le Fd hπ s
      by_contra hne
      have hρ0 : ¬ (Fd.h s = 0 ∧ ρ s = 1) := fun h => hne h.2
      simp only [rres, hρ0, if_false, Nat.cast_zero] at h1
      linarith
  · 
    exfalso
    rw [if_neg (not_lt.mpr hgt.le)] at hviol
    apply hviol
    have hall : ∀ π ∈ Q, Fd.f π s = 0 := fun π hπ =>
      FlowData.f_inactive_above hP hB (hQT hπ) hs0 (by rw [hQp π hπ]; exact hgt)
    obtain ⟨π1, hπ1, hf1⟩ := lmin_attained Fd ⟨π0, hπ0⟩ s
    obtain ⟨π2, hπ2, hf2⟩ := lmax_attained Fd ⟨π0, hπ0⟩ s
    rw [← hf1, ← hf2, hall π1 hπ1, hall π2 hπ2]
    exact ⟨rfl, rfl⟩

open Classical in
 
lemma card_usable (hP : Fd.Pos) (hB : Fd.Balanced) {Q : Finset ι} (hQT : Q ⊆ Fd.T) {p : Fin d}
    (hQp : ∀ π ∈ Q, Fd.p π = p) (hQ : Q.Nonempty) :
    (univ.filter fun ρ : Fin d → Fin 2 => Usable Fd Q ρ).card * 2 ^ (Viol Fd Q p).card ≤ 2 ^ d := by
  classical
  have hg : ∀ s ∈ Viol Fd Q p, ∃ g : Fin 2, ∀ ρ, Usable Fd Q ρ → ρ s = g :=
    fun s hs => forced hP hB hQT hQp hQ hs
  choose! g hg' using hg
  have hsub : (univ.filter fun ρ : Fin d → Fin 2 => Usable Fd Q ρ) ⊆
      univ.filter fun ρ : Fin d → Fin 2 => ∀ s ∈ Viol Fd Q p, ρ s = g s := by
    intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    intro s hs
    exact hg' s hs ρ hρ
  have h := card_filter_agree (X := Fin d) (N := 2) (Viol Fd Q p) g
  simp only [Fintype.card_fin] at h
  calc _ ≤ (univ.filter fun ρ : Fin d → Fin 2 => ∀ s ∈ Viol Fd Q p, ρ s = g s).card *
        2 ^ (Viol Fd Q p).card := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ = 2 ^ d := by convert h using 3; ext ρ; simp

open Classical in

theorem exists_good_residue {LP : Type*} [Fintype LP] (hP : Fd.Pos) (hB : Fd.Balanced)
    (Q : LP → Finset ι) (hQT : ∀ x, Q x ⊆ Fd.T) (p : LP → Fin d)
    (hQp : ∀ x, ∀ π ∈ Q x, Fd.p π = p x)
    (θ : ℝ) (hθ : ∀ n : ℕ, θ ≤ n → (Fintype.card LP : ℝ) < 2 ^ n) :
    ∃ ρ : Fin d → Fin 2, ∀ x, Usable Fd (Q x) ρ → ((Viol Fd (Q x) (p x)).card : ℝ) < θ := by
  by_contra hcon
  push Not at hcon
  set U : LP → Finset (Fin d → Fin 2) := fun x => univ.filter fun ρ => Usable Fd (Q x) ρ with hU
  set Bad := (univ : Finset LP).filter fun x => (Q x).Nonempty ∧
    θ ≤ ((Viol Fd (Q x) (p x)).card : ℝ) with hBad
  have hcover : (univ : Finset (Fin d → Fin 2)) ⊆ Bad.biUnion U := by
    intro ρ _
    obtain ⟨x, hx, hθx⟩ := hcon ρ
    have hne : (Q x).Nonempty := by obtain ⟨π, hπ, _⟩ := hx; exact ⟨π, hπ⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hBad, hU]
    exact ⟨x, ⟨hne, hθx⟩, hx⟩
  have h1 : (2 : ℝ) ^ d ≤ ∑ x ∈ Bad, ((U x).card : ℝ) := by
    have := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
    exact_mod_cast this
  obtain ⟨ρ0⟩ : Nonempty (Fin d → Fin 2) := inferInstance
  obtain ⟨x0, hx0, hθx0⟩ := hcon ρ0
  have hLP : (0 : ℝ) < Fintype.card LP := by
    have : 0 < Fintype.card LP := Fintype.card_pos_iff.mpr ⟨x0⟩
    exact_mod_cast this
  have hle : ∀ x ∈ Bad, ((U x).card : ℝ) * Fintype.card LP ≤ 2 ^ d ∧
      (0 < (U x).card → ((U x).card : ℝ) * Fintype.card LP < 2 ^ d) := by
    intro x hx
    simp only [hBad, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hc := card_usable hP hB (hQT x) (hQp x) hx.1
    have hc' : ((U x).card : ℝ) * 2 ^ (Viol Fd (Q x) (p x)).card ≤ 2 ^ d := by
      simp only [hU]; exact_mod_cast hc
    have hlt := hθ _ hx.2
    have h0 : (0 : ℝ) ≤ (U x).card := by positivity
    constructor
    · calc ((U x).card : ℝ) * Fintype.card LP
          ≤ (U x).card * 2 ^ (Viol Fd (Q x) (p x)).card :=
            mul_le_mul_of_nonneg_left hlt.le h0
        _ ≤ 2 ^ d := hc'
    · intro hpos
      have hpos' : (0 : ℝ) < (U x).card := by exact_mod_cast hpos
      calc ((U x).card : ℝ) * Fintype.card LP
          < (U x).card * 2 ^ (Viol Fd (Q x) (p x)).card :=
            mul_lt_mul_of_pos_left hlt hpos'
        _ ≤ 2 ^ d := hc'
  have hx0Bad : x0 ∈ Bad := by
    have hne : (Q x0).Nonempty := by obtain ⟨π, hπ, _⟩ := hx0; exact ⟨π, hπ⟩
    simp only [hBad, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hne, hθx0⟩
  have hU0 : 0 < (U x0).card := by
    apply Finset.card_pos.mpr
    exact ⟨ρ0, by simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and]; exact hx0⟩
  have h2 : ∑ x ∈ Bad, ((U x).card : ℝ) < ∑ x ∈ Bad, (2 : ℝ) ^ d / Fintype.card LP := by
    apply Finset.sum_lt_sum
    · intro x hx
      rw [le_div_iff₀ hLP]; exact (hle x hx).1
    · exact ⟨x0, hx0Bad, by rw [lt_div_iff₀ hLP]; exact (hle x0 hx0Bad).2 hU0⟩
  have h3 : ∑ x ∈ Bad, (2 : ℝ) ^ d / Fintype.card LP ≤ 2 ^ d := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (Bad.card : ℝ) ≤ Fintype.card LP := by exact_mod_cast Finset.card_le_univ Bad
    calc (Bad.card : ℝ) * (2 ^ d / Fintype.card LP) ≤ Fintype.card LP * (2 ^ d / Fintype.card LP) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 ^ d := by field_simp
  linarith

end Residue

end Scholz.S9_12
