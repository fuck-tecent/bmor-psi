import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 as described in the file LICENSE.

Proves the existence in ZFC of a compact Hausdorff homogeneous space with
cellularity strictly greater than the continuum (resolving van Douwen's
cellularity problem, OPIT II Chapter 21, Problem 425).

Construction: an inductive hierarchy of per-entry DNF-gated mutually exclusive
rows of width kappa = succ(continuum) with 2^kappa copies per gate tuple.
Compactness and Hausdorffness follow from closedness inside a Boolean product,
large cellularity comes from a single tautology-gated root row, and
homogeneity is proved by a transfinite back-and-forth chain of restricted
formula-defined isomorphisms of length 2^kappa.

Statement adapted from The Formal Conjectures Authors, Apache-2.0,
Open Problems in Topology II, Chapter 21, Problem 425.
-/

namespace BookProblem425

open Set Topology Filter Cardinal Ordinal

section Formula

/-- Propositional formulas over a variable type `V`. -/
inductive Formula (V : Type) : Type where
  | top : Formula V
  | bot : Formula V
  | var : V → Formula V
  | not : Formula V → Formula V
  | and : Formula V → Formula V → Formula V
  | or : Formula V → Formula V → Formula V

namespace Formula

variable {V : Type}

def eval (z : V → Bool) : Formula V → Bool
  | top => true
  | bot => false
  | var v => z v
  | not φ => !(eval z φ)
  | and φ ψ => eval z φ && eval z ψ
  | or φ ψ => eval z φ || eval z ψ

def subst (σ : V → Formula V) : Formula V → Formula V
  | top => top
  | bot => bot
  | var v => σ v
  | not φ => not (subst σ φ)
  | and φ ψ => and (subst σ φ) (subst σ ψ)
  | or φ ψ => or (subst σ φ) (subst σ ψ)

def Uses (P : V → Prop) : Formula V → Prop
  | top => True
  | bot => True
  | var v => P v
  | not φ => Uses P φ
  | and φ ψ => Uses P φ ∧ Uses P ψ
  | or φ ψ => Uses P φ ∧ Uses P ψ

lemma eval_subst (σ : V → Formula V) (z : V → Bool) :
    ∀ φ : Formula V, (φ.subst σ).eval z = φ.eval (fun v => (σ v).eval z)
  | top => rfl
  | bot => rfl
  | var _ => rfl
  | not φ => by simp [subst, eval, eval_subst σ z φ]
  | and φ ψ => by simp [subst, eval, eval_subst σ z φ, eval_subst σ z ψ]
  | or φ ψ => by simp [subst, eval, eval_subst σ z φ, eval_subst σ z ψ]

lemma eval_eq_of_eq_on {P : V → Prop} {z₁ z₂ : V → Bool}
    (h : ∀ v, P v → z₁ v = z₂ v) :
    ∀ {φ : Formula V}, φ.Uses P → φ.eval z₁ = φ.eval z₂ := by
  intro φ
  induction φ with
  | top => intro _; rfl
  | bot => intro _; rfl
  | var v => exact h v
  | not φ ih => intro hφ; simp [eval, ih hφ]
  | and φ ψ ihφ ihψ => rintro ⟨hφ, hψ⟩; simp [eval, ihφ hφ, ihψ hψ]
  | or φ ψ ihφ ihψ => rintro ⟨hφ, hψ⟩; simp [eval, ihφ hφ, ihψ hψ]

lemma uses_mono {P Q : V → Prop} (hPQ : ∀ v, P v → Q v) :
    ∀ {φ : Formula V}, φ.Uses P → φ.Uses Q := by
  intro φ
  induction φ with
  | top => intro _; trivial
  | bot => intro _; trivial
  | var v => exact hPQ v
  | not φ ih => exact ih
  | and φ ψ ihφ ihψ => rintro ⟨hφ, hψ⟩; exact ⟨ihφ hφ, ihψ hψ⟩
  | or φ ψ ihφ ihψ => rintro ⟨hφ, hψ⟩; exact ⟨ihφ hφ, ihψ hψ⟩

lemma uses_subst {P Q : V → Prop} {σ : V → Formula V}
    (hσ : ∀ v, P v → (σ v).Uses Q) :
    ∀ {φ : Formula V}, φ.Uses P → (φ.subst σ).Uses Q := by
  intro φ
  induction φ with
  | top => intro _; trivial
  | bot => intro _; trivial
  | var v => exact hσ v
  | not φ ih => exact ih
  | and φ ψ ihφ ihψ => rintro ⟨hφ, hψ⟩; exact ⟨ihφ hφ, ihψ hψ⟩
  | or φ ψ ihφ ihψ => rintro ⟨hφ, hψ⟩; exact ⟨ihφ hφ, ihψ hψ⟩

lemma continuous_eval : ∀ φ : Formula V, Continuous (fun z : V → Bool => φ.eval z)
  | top => continuous_const
  | bot => continuous_const
  | var v => continuous_apply v
  | not φ => continuous_of_discreteTopology.comp (continuous_eval φ)
  | and φ ψ =>
      (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && p.2)).comp
        ((continuous_eval φ).prodMk (continuous_eval ψ))
  | or φ ψ =>
      (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 || p.2)).comp
        ((continuous_eval φ).prodMk (continuous_eval ψ))

def evalClause (z : V → Bool) (cl : List (V × Bool)) : Bool :=
  cl.all fun p => decide (z p.1 = p.2)

def evalDNF (z : V → Bool) (dnf : List (List (V × Bool))) : Bool :=
  dnf.any (evalClause z)

def dnfAnd (d₁ d₂ : List (List (V × Bool))) : List (List (V × Bool)) :=
  d₁.flatMap fun c₁ => d₂.map fun c₂ => c₁ ++ c₂

lemma evalClause_append (z : V → Bool) (c₁ c₂ : List (V × Bool)) :
    evalClause z (c₁ ++ c₂) = (evalClause z c₁ && evalClause z c₂) := by
  simp [evalClause, List.all_append]

lemma evalDNF_append (z : V → Bool) (d₁ d₂ : List (List (V × Bool))) :
    evalDNF z (d₁ ++ d₂) = (evalDNF z d₁ || evalDNF z d₂) := by
  simp [evalDNF, List.any_append]

lemma evalDNF_dnfAnd (z : V → Bool) (d₁ d₂ : List (List (V × Bool))) :
    evalDNF z (dnfAnd d₁ d₂) = (evalDNF z d₁ && evalDNF z d₂) := by
  have hmap : ∀ c₁ : List (V × Bool), (d₂.map fun c₂ => c₁ ++ c₂).any (evalClause z) =
      (evalClause z c₁ && d₂.any (evalClause z)) := by
    intro c₁
    induction d₂ with
    | nil => simp
    | cons c₂ rest₂ ih₂ =>
        simp only [List.map_cons, List.any_cons]
        rw [evalClause_append, ih₂]
        cases evalClause z c₁ <;> cases evalClause z c₂ <;> cases rest₂.any (evalClause z) <;> rfl
  unfold evalDNF dnfAnd
  induction d₁ with
  | nil => simp
  | cons c₁ rest ih =>
      simp only [List.flatMap_cons, List.any_append, List.any_cons, ih, hmap]
      cases evalClause z c₁ <;> cases d₂.any (evalClause z) <;> cases rest.any (evalClause z) <;> rfl

def toDNF : Bool → Formula V → List (List (V × Bool))
  | true, top => [[]]
  | false, top => []
  | true, bot => []
  | false, bot => [[]]
  | pol, var v => [[(v, pol)]]
  | pol, not φ => toDNF (!pol) φ
  | true, or φ ψ => toDNF true φ ++ toDNF true ψ
  | false, and φ ψ => toDNF false φ ++ toDNF false ψ
  | true, and φ ψ => dnfAnd (toDNF true φ) (toDNF true ψ)
  | false, or φ ψ => dnfAnd (toDNF false φ) (toDNF false ψ)

lemma evalDNF_toDNF (z : V → Bool) :
    ∀ (φ : Formula V) (pol : Bool),
      evalDNF z (toDNF pol φ) = (if pol then φ.eval z else !(φ.eval z))
  | top, true => by simp [toDNF, evalDNF, evalClause, eval]
  | top, false => by simp [toDNF, evalDNF, eval]
  | bot, true => by simp [toDNF, evalDNF, eval]
  | bot, false => by simp [toDNF, evalDNF, evalClause, eval]
  | var v, true => by simp [toDNF, evalDNF, evalClause, eval]
  | var v, false => by cases z v <;> simp [toDNF, evalDNF, evalClause, eval]
  | not φ, pol => by
      simp only [toDNF, evalDNF_toDNF z φ (!pol), eval]
      cases pol <;> cases φ.eval z <;> rfl
  | and φ ψ, true => by
      simp [toDNF, evalDNF_dnfAnd, evalDNF_toDNF z φ true, evalDNF_toDNF z ψ true, eval]
  | and φ ψ, false => by
      simp only [toDNF, evalDNF_append, evalDNF_toDNF z φ false, evalDNF_toDNF z ψ false, eval]
      cases φ.eval z <;> cases ψ.eval z <;> rfl
  | or φ ψ, true => by
      simp [toDNF, evalDNF_append, evalDNF_toDNF z φ true, evalDNF_toDNF z ψ true, eval]
  | or φ ψ, false => by
      simp only [toDNF, evalDNF_dnfAnd, evalDNF_toDNF z φ false, evalDNF_toDNF z ψ false, eval]
      cases φ.eval z <;> cases ψ.eval z <;> rfl

lemma usesDNF_dnfAnd {P : V → Prop} {d₁ d₂ : List (List (V × Bool))}
    (h₁ : ∀ cl ∈ d₁, ∀ p ∈ cl, P p.1)
    (h₂ : ∀ cl ∈ d₂, ∀ p ∈ cl, P p.1) :
    ∀ cl ∈ dnfAnd d₁ d₂, ∀ p ∈ cl, P p.1 := by
  intro cl hcl p hp
  simp only [dnfAnd, List.mem_flatMap, List.mem_map] at hcl
  rcases hcl with ⟨c₁, hc₁, c₂, hc₂, rfl⟩
  rcases List.mem_append.mp hp with hp₁ | hp₂
  · exact h₁ c₁ hc₁ p hp₁
  · exact h₂ c₂ hc₂ p hp₂

lemma usesDNF_toDNF {P : V → Prop} :
    ∀ {φ : Formula V} (pol : Bool), φ.Uses P →
      ∀ cl ∈ toDNF pol φ, ∀ p ∈ cl, P p.1 := by
  intro φ
  induction φ with
  | top =>
      intro pol _ cl hcl p hp
      cases pol <;> simp [toDNF] at hcl
      subst hcl; cases hp
  | bot =>
      intro pol _ cl hcl p hp
      cases pol <;> simp [toDNF] at hcl
      subst hcl; cases hp
  | var v =>
      intro pol hv cl hcl p hp
      simp [toDNF] at hcl; subst hcl; simp at hp; subst hp; exact hv
  | not φ ih =>
      intro pol hφ
      simpa [toDNF] using ih (!pol) hφ
  | and φ ψ ihφ ihψ =>
      rintro pol ⟨hφ, hψ⟩
      cases pol
      · intro cl hcl p hp
        simp only [toDNF, List.mem_append] at hcl
        rcases hcl with hcl | hcl
        · exact ihφ false hφ cl hcl p hp
        · exact ihψ false hψ cl hcl p hp
      · exact usesDNF_dnfAnd (ihφ true hφ) (ihψ true hψ)
  | or φ ψ ihφ ihψ =>
      rintro pol ⟨hφ, hψ⟩
      cases pol
      · exact usesDNF_dnfAnd (ihφ false hφ) (ihψ false hψ)
      · intro cl hcl p hp
        simp only [toDNF, List.mem_append] at hcl
        rcases hcl with hcl | hcl
        · exact ihφ true hφ cl hcl p hp
        · exact ihψ true hψ cl hcl p hp

end Formula

end Formula

section RowDef

variable {κ M : Type}

/-- Inductive hierarchy of per-entry DNF-gated mutually exclusive rows. -/
inductive Row (κ M : Type) : Type where
  | mk (gateLen : κ → ℕ)
       (clauseLen : (i : κ) → Fin (gateLen i) → ℕ)
       (litRow : (i : κ) → (c : Fin (gateLen i)) → Fin (clauseLen i c) → Row κ M)
       (litCol : (i : κ) → (c : Fin (gateLen i)) → Fin (clauseLen i c) → κ)
       (litVal : (i : κ) → (c : Fin (gateLen i)) → Fin (clauseLen i c) → Bool)
       (copy : M) : Row κ M

namespace Row

def copy : Row κ M → M
  | .mk _ _ _ _ _ m => m

def evalGate (r : Row κ M) (i : κ) (z : Row κ M × κ → Bool) : Bool :=
  match r with
  | .mk gateLen clauseLen litRow litCol litVal _ =>
      (List.finRange (gateLen i)).any fun c =>
        (List.finRange (clauseLen i c)).all fun l =>
          decide (z (litRow i c l, litCol i c l) = litVal i c l)

lemma evalGate_eq_true_iff (gateLen : κ → ℕ)
    (clauseLen : (i : κ) → Fin (gateLen i) → ℕ)
    (litRow : (i : κ) → (c : Fin (gateLen i)) → Fin (clauseLen i c) → Row κ M)
    (litCol : (i : κ) → (c : Fin (gateLen i)) → Fin (clauseLen i c) → κ)
    (litVal : (i : κ) → (c : Fin (gateLen i)) → Fin (clauseLen i c) → Bool)
    (m : M) (i : κ) (z : Row κ M × κ → Bool) :
    evalGate (.mk gateLen clauseLen litRow litCol litVal m) i z = true ↔
      ∃ c : Fin (gateLen i), ∀ l : Fin (clauseLen i c),
        z (litRow i c l, litCol i c l) = litVal i c l := by
  simp [evalGate, List.any_eq_true, List.all_eq_true]

def clauseToFormula (clauseLen : ℕ) (litRow : Fin clauseLen → Row κ M)
    (litCol : Fin clauseLen → κ) (litVal : Fin clauseLen → Bool) :
    Formula (Row κ M × κ) :=
  (List.finRange clauseLen).foldr
    (fun l acc =>
      let lit := if litVal l then Formula.var (litRow l, litCol l)
                 else Formula.not (Formula.var (litRow l, litCol l))
      Formula.and lit acc)
    Formula.top

lemma eval_clauseToFormula (clauseLen : ℕ) (litRow : Fin clauseLen → Row κ M)
    (litCol : Fin clauseLen → κ) (litVal : Fin clauseLen → Bool)
    (z : Row κ M × κ → Bool) :
    (clauseToFormula clauseLen litRow litCol litVal).eval z =
      (List.finRange clauseLen).all fun l => decide (z (litRow l, litCol l) = litVal l) := by
  unfold clauseToFormula
  generalize List.finRange clauseLen = ls
  induction ls with
  | nil => rfl
  | cons l rest ih =>
      simp only [List.foldr_cons, Formula.eval, List.all_cons, ih]
      cases hv : litVal l <;> cases hz : z (litRow l, litCol l) <;> simp [Formula.eval, hz]

lemma uses_clauseToFormula {S : Set (Row κ M)} (clauseLen : ℕ)
    (litRow : Fin clauseLen → Row κ M) (litCol : Fin clauseLen → κ)
    (litVal : Fin clauseLen → Bool) (h : ∀ l, litRow l ∈ S) :
    (clauseToFormula clauseLen litRow litCol litVal).Uses (fun v => v.1 ∈ S) := by
  unfold clauseToFormula
  have hmem : ∀ l ∈ List.finRange clauseLen, litRow l ∈ S := fun l _ => h l
  generalize List.finRange clauseLen = ls at hmem ⊢
  induction ls with
  | nil => trivial
  | cons l rest ih =>
      refine ⟨?_, ih fun l' hl' => hmem l' (List.mem_cons_of_mem l hl')⟩
      have hl := hmem l List.mem_cons_self
      cases litVal l <;> exact hl

def gateFormula (r : Row κ M) (i : κ) : Formula (Row κ M × κ) :=
  match r with
  | .mk gateLen clauseLen litRow litCol litVal _ =>
      (List.finRange (gateLen i)).foldr
        (fun c acc => Formula.or (clauseToFormula (clauseLen i c) (litRow i c) (litCol i c) (litVal i c)) acc)
        Formula.bot

lemma eval_gateFormula (r : Row κ M) (i : κ) (z : Row κ M × κ → Bool) :
    (r.gateFormula i).eval z = r.evalGate i z := by
  cases r with
  | mk gateLen clauseLen litRow litCol litVal m =>
      dsimp only [gateFormula, evalGate]
      generalize List.finRange (gateLen i) = cs
      induction cs with
      | nil => rfl
      | cons c rest ih =>
          simp only [List.foldr_cons, Formula.eval, List.any_cons, ih, eval_clauseToFormula]

def DirectParent (r p : Row κ M) : Prop :=
  match r with
  | .mk _ _ litRow _ _ _ => ∃ i c l, litRow i c l = p

lemma uses_gateFormula {S : Set (Row κ M)} {r : Row κ M}
    (h : ∀ p, r.DirectParent p → p ∈ S) (i : κ) :
    (r.gateFormula i).Uses (fun v => v.1 ∈ S) := by
  cases r with
  | mk gateLen clauseLen litRow litCol litVal m =>
      dsimp only [gateFormula]
      have hcl : ∀ c ∈ List.finRange (gateLen i),
          (clauseToFormula (clauseLen i c) (litRow i c) (litCol i c) (litVal i c)).Uses
            (fun v => v.1 ∈ S) := fun c _ =>
        uses_clauseToFormula _ _ _ _ fun l => h _ ⟨i, c, l, rfl⟩
      generalize List.finRange (gateLen i) = cs at hcl ⊢
      induction cs with
      | nil => trivial
      | cons c rest ih =>
          exact ⟨hcl c List.mem_cons_self, ih fun c' hc' => hcl c' (List.mem_cons_of_mem c hc')⟩

def ofFormulas (g : κ → Formula (Row κ M × κ)) (m : M) : Row κ M :=
  .mk
    (fun i => (Formula.toDNF true (g i)).length)
    (fun i c => ((Formula.toDNF true (g i)).get c).length)
    (fun i c l => (((Formula.toDNF true (g i)).get c).get l).1.1)
    (fun i c l => (((Formula.toDNF true (g i)).get c).get l).1.2)
    (fun i c l => (((Formula.toDNF true (g i)).get c).get l).2)
    m

lemma copy_ofFormulas (g : κ → Formula (Row κ M × κ)) (m : M) :
    (ofFormulas g m).copy = m := rfl

private lemma evalGate_dnf_aux (dnf : List (List ((Row κ M × κ) × Bool)))
    (z : Row κ M × κ → Bool) :
    ((List.finRange dnf.length).any fun c =>
      (List.finRange (dnf.get c).length).all fun l =>
        decide (z (((dnf.get c).get l).1.1, ((dnf.get c).get l).1.2) = ((dnf.get c).get l).2)) =
    Formula.evalDNF z dnf := by
  unfold Formula.evalDNF Formula.evalClause
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and, decide_eq_true_eq,
    forall_const]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨dnf.get c, List.get_mem dnf c, ?_⟩
    intro p hp
    rcases List.mem_iff_get.mp hp with ⟨l, rfl⟩
    exact hc l
  · rintro ⟨cl, hcl, hall⟩
    rcases List.mem_iff_get.mp hcl with ⟨c, rfl⟩
    refine ⟨c, fun l => hall _ (List.get_mem _ l)⟩

lemma evalGate_ofFormulas (g : κ → Formula (Row κ M × κ)) (m : M)
    (i : κ) (z : Row κ M × κ → Bool) :
    (ofFormulas g m).evalGate i z = (g i).eval z := by
  have h1 := Formula.evalDNF_toDNF z (g i) true
  simp only [ite_true] at h1
  rw [← h1]
  exact evalGate_dnf_aux (Formula.toDNF true (g i)) z

lemma directParent_ofFormulas {S : Set (Row κ M)} {g : κ → Formula (Row κ M × κ)}
    (hg : ∀ i, (g i).Uses (fun v => v.1 ∈ S)) (m : M) :
    ∀ p, (ofFormulas g m).DirectParent p → p ∈ S := by
  rintro p ⟨i, c, l, rfl⟩
  have hcl := List.get_mem (Formula.toDNF true (g i)) c
  have hp := List.get_mem ((Formula.toDNF true (g i)).get c) l
  exact Formula.usesDNF_toDNF true (hg i) _ hcl _ hp

lemma continuous_evalGate (r : Row κ M) (i : κ) :
    Continuous (fun z : Row κ M × κ → Bool => r.evalGate i z) := by
  have h : (fun z : Row κ M × κ → Bool => r.evalGate i z) =
      fun z => (r.gateFormula i).eval z := by
    funext z
    exact (eval_gateFormula r i z).symm
  rw [h]
  exact Formula.continuous_eval (r.gateFormula i)

end Row

def DownClosed (S : Set (Row κ M)) : Prop :=
  ∀ r ∈ S, ∀ p, r.DirectParent p → p ∈ S

def ValidOn (S : Set (Row κ M)) (z : Row κ M × κ → Bool) : Prop :=
  (∀ r ∈ S, ∀ i, z (r, i) = true → r.evalGate i z = true) ∧
  (∀ r ∈ S, ∀ i j, z (r, i) = true → z (r, j) = true → i = j)

def Valid (z : Row κ M × κ → Bool) : Prop :=
  ValidOn Set.univ z

abbrev RowSpace (κ M : Type) : Type :=
  { z : Row κ M × κ → Bool // Valid z }

lemma evalGate_eq_of_eq_on {S : Set (Row κ M)} {r : Row κ M}
    (hr : ∀ p, r.DirectParent p → p ∈ S) {z₁ z₂ : Row κ M × κ → Bool}
    (hz : ∀ p ∈ S, ∀ i, z₁ (p, i) = z₂ (p, i)) (i : κ) :
    r.evalGate i z₁ = r.evalGate i z₂ := by
  rw [← Row.eval_gateFormula, ← Row.eval_gateFormula]
  exact Formula.eval_eq_of_eq_on (fun v hv => hz v.1 hv v.2) (Row.uses_gateFormula hr i)

lemma validOn_mono {S T : Set (Row κ M)} (hST : S ⊆ T) {z : Row κ M × κ → Bool}
    (hz : ValidOn T z) : ValidOn S z :=
  ⟨fun r hr => hz.1 r (hST hr), fun r hr => hz.2 r (hST hr)⟩

lemma validOn_iff_of_eq_on {S : Set (Row κ M)} (hS : DownClosed S)
    {z₁ z₂ : Row κ M × κ → Bool} (hz : ∀ r ∈ S, ∀ i, z₁ (r, i) = z₂ (r, i)) :
    ValidOn S z₁ ↔ ValidOn S z₂ := by
  constructor <;> intro h
  · refine ⟨fun r hr i hi => ?_, fun r hr i j hi hj => ?_⟩
    · rw [← hz r hr i] at hi
      rw [← evalGate_eq_of_eq_on (hS r hr) hz i]
      exact h.1 r hr i hi
    · rw [← hz r hr i] at hi
      rw [← hz r hr j] at hj
      exact h.2 r hr i j hi hj
  · refine ⟨fun r hr i hi => ?_, fun r hr i j hi hj => ?_⟩
    · rw [hz r hr i] at hi
      rw [evalGate_eq_of_eq_on (hS r hr) hz i]
      exact h.1 r hr i hi
    · rw [hz r hr i] at hi
      rw [hz r hr j] at hj
      exact h.2 r hr i j hi hj

lemma isClosed_valid : IsClosed { z : Row κ M × κ → Bool | Valid z } := by
  classical
  have hEq : { z : Row κ M × κ → Bool | Valid z } =
      (⋂ r : Row κ M, ⋂ i : κ,
        ({ z | z (r, i) = false } ∪ { z | r.evalGate i z = true })) ∩
      (⋂ r : Row κ M, ⋂ i : κ, ⋂ j : κ,
        if i = j then Set.univ else ({ z | z (r, i) = false } ∪ { z | z (r, j) = false })) := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, Valid, ValidOn, mem_univ,
      true_imp_iff]
    constructor
    · rintro ⟨hg, hm⟩
      refine ⟨fun r i => ?_, fun r i j => ?_⟩
      · cases h : z (r, i)
        · exact Or.inl rfl
        · exact Or.inr (hg r i h)
      · by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte, mem_union, mem_ofPred_eq]
          cases hi : z (r, i)
          · exact Or.inl rfl
          · cases hj : z (r, j)
            · exact Or.inr rfl
            · exact absurd (hm r i j hi hj) hij
    · rintro ⟨hg, hm⟩
      refine ⟨fun r i hi => ?_, fun r i j hi hj => ?_⟩
      · rcases hg r i with h | h
        · rw [hi] at h; cases h
        · exact h
      · by_contra hij
        have h := hm r i j
        simp only [hij, ↓reduceIte, mem_union, mem_ofPred_eq] at h
        rcases h with h | h
        · rw [hi] at h; cases h
        · rw [hj] at h; cases h
  rw [hEq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun r => isClosed_iInter fun i => IsClosed.union ?_ ?_
    · exact isClosed_eq (continuous_apply (r, i)) continuous_const
    · exact isClosed_eq (Row.continuous_evalGate r i) continuous_const
  · refine isClosed_iInter fun r => isClosed_iInter fun i => isClosed_iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      exact IsClosed.union
        (isClosed_eq (continuous_apply (r, i)) continuous_const)
        (isClosed_eq (continuous_apply (r, j)) continuous_const)

lemma compactSpace_rowSpace : CompactSpace (RowSpace κ M) :=
  isCompact_iff_compactSpace.mp isClosed_valid.isCompact

def rootRow (m₀ : M) : Row κ M :=
  Row.ofFormulas (fun _ => Formula.top) m₀

lemma evalGate_rootRow (m₀ : M) (i : κ) (z : Row κ M × κ → Bool) :
    (rootRow m₀).evalGate i z = true := by
  simp [rootRow, Row.evalGate_ofFormulas, Formula.eval]

lemma exists_cellular_family (m₀ : M) :
    ∃ U : Set (Set (RowSpace κ M)),
      Cardinal.mk κ = Cardinal.mk U ∧
      U.PairwiseDisjoint id ∧
      ∀ u ∈ U, IsOpen u ∧ u.Nonempty := by
  let r₀ : Row κ M := rootRow m₀
  let f : κ → Set (RowSpace κ M) := fun i => { x | x.1 (r₀, i) = true }
  have hopen : ∀ i, IsOpen (f i) := fun i => by
    show IsOpen ((fun x : RowSpace κ M => x.1 (r₀, i)) ⁻¹' {true})
    exact (isOpen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply (r₀, i)).comp continuous_subtype_val)
  have hne : ∀ i, (f i).Nonempty := by
    classical
    intro i
    let z : Row κ M × κ → Bool := fun v => decide (v = (r₀, i))
    have hz : Valid z := by
      refine ⟨fun r _ k hk => ?_, fun r _ k l hk hl => ?_⟩
      · simp only [z, decide_eq_true_eq, Prod.mk.injEq] at hk
        rcases hk with ⟨rfl, rfl⟩
        exact evalGate_rootRow m₀ k z
      · simp only [z, decide_eq_true_eq, Prod.mk.injEq] at hk hl
        exact hk.2.trans hl.2.symm
    exact ⟨⟨z, hz⟩, by simp [f, z]⟩
  have hdisj : ∀ i j, i ≠ j → Disjoint (f i) (f j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hij (x.2.2 r₀ trivial i j hxi hxj)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne_ij
    rcases hne i with ⟨x, hxi⟩
    have hxj : x ∈ f j := hij ▸ hxi
    exact Set.disjoint_left.mp (hdisj i j hne_ij) hxi hxj
  refine ⟨Set.range f, ?_, ?_, ?_⟩
  · exact (Cardinal.mk_range_eq f hinj).symm
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne_f
    exact hdisj i j (fun h => hne_f (congrArg f h))
  · rintro _ ⟨i, rfl⟩
    exact ⟨hopen i, hne i⟩

end RowDef

section Cardinality

variable {κ : Type}

abbrev Mask (κ : Type) : Type := κ → Bool

lemma mk_mask_eq (κ : Type) : Cardinal.mk (Mask κ) = 2 ^ Cardinal.mk κ := by
  simp [Mask]

lemma aleph0_le_mk_mask (hκ : ℵ₀ ≤ Cardinal.mk κ) : ℵ₀ ≤ Cardinal.mk (Mask κ) := by
  rw [mk_mask_eq]
  exact hκ.trans (Cardinal.cantor (Cardinal.mk κ)).le

lemma mk_lt_mk_mask (κ : Type) : Cardinal.mk κ < Cardinal.mk (Mask κ) := by
  rw [mk_mask_eq]
  exact Cardinal.cantor (Cardinal.mk κ)

lemma mk_mask_pow_mk (hκ : ℵ₀ ≤ Cardinal.mk κ) :
    Cardinal.mk (Mask κ) ^ Cardinal.mk κ = Cardinal.mk (Mask κ) := by
  rw [mk_mask_eq, ← Cardinal.power_mul, Cardinal.mul_eq_self hκ]

lemma mk_mask_mul_mk_mask (hκ : ℵ₀ ≤ Cardinal.mk κ) :
    Cardinal.mk (Mask κ) * Cardinal.mk (Mask κ) = Cardinal.mk (Mask κ) :=
  Cardinal.mul_eq_self (aleph0_le_mk_mask hκ)

lemma mk_succ_le_mk_mask (κ : Type) :
    Order.succ (Cardinal.mk κ) ≤ Cardinal.mk (Mask κ) :=
  Order.succ_le_of_lt (mk_lt_mk_mask κ)

private abbrev StageIdx (κ : Type) : Type :=
  (Order.succ (Cardinal.mk κ)).ord.ToType

private noncomputable def stageSet (κ : Type) : StageIdx κ → Set (Row κ (Mask κ)) :=
  WellFounded.fix wellFounded_lt fun α rec =>
    { r : Row κ (Mask κ) | ∀ p, r.DirectParent p → ∃ β : StageIdx κ, ∃ h : β < α, p ∈ rec β h }

private lemma mem_stageSet_iff (κ : Type) (α : StageIdx κ) (r : Row κ (Mask κ)) :
    r ∈ stageSet κ α ↔ ∀ p, r.DirectParent p → ∃ β < α, p ∈ stageSet κ β := by
  unfold stageSet
  conv_lhs => rw [WellFounded.fix_eq]
  simp only [Set.mem_ofPred_eq, exists_prop]

private lemma exists_mem_stageSet (hκ : ℵ₀ ≤ Cardinal.mk κ) :
    ∀ r : Row κ (Mask κ), ∃ α : StageIdx κ, r ∈ stageSet κ α := by
  classical
  have hreg : Cardinal.IsRegular (Order.succ (Cardinal.mk κ)) := Cardinal.isRegular_succ hκ
  have hcof : ((Order.succ (Cardinal.mk κ)).ord).cof = Order.succ (Cardinal.mk κ) := hreg.cof_ord
  have hlim : Order.IsSuccLimit (Order.succ (Cardinal.mk κ)).ord :=
    Cardinal.isSuccLimit_ord (hκ.trans (Order.le_succ _))
  intro r
  induction r with
  | mk gateLen clauseLen litRow litCol litVal m ih =>
      let Idx : Type := Σ i : κ, Σ c : Fin (gateLen i), Fin (clauseLen i c)
      let f : Idx → Ordinal.{0} := fun t =>
        (Ordinal.ToType.mk.symm (ih t.1 t.2.1 t.2.2).choose).1
      have hIdx : Cardinal.mk Idx ≤ Cardinal.mk κ := by
        let e : Idx → κ × ℕ × ℕ := fun t => (t.1, t.2.1.1, t.2.2.1)
        have he : Function.Injective e := by
          rintro ⟨i₁, c₁, l₁⟩ ⟨i₂, c₂, l₂⟩ h
          simp only [e, Prod.mk.injEq] at h
          rcases h with ⟨rfl, hc, hl⟩
          have hc' : c₁ = c₂ := Fin.ext hc
          subst hc'
          have hl' : l₁ = l₂ := Fin.ext hl
          subst hl'
          rfl
        calc Cardinal.mk Idx
            ≤ Cardinal.mk (κ × ℕ × ℕ) := Cardinal.mk_le_of_injective he
          _ = Cardinal.mk κ * (ℵ₀ * ℵ₀) := by simp [Cardinal.mk_prod]
          _ = Cardinal.mk κ * ℵ₀ := by rw [Cardinal.mul_eq_self le_rfl]
          _ = Cardinal.mk κ := Cardinal.mul_eq_left hκ hκ Cardinal.aleph0_ne_zero
      have hlt_cof : Cardinal.mk Idx < ((Order.succ (Cardinal.mk κ)).ord).cof := by
        rw [hcof]
        exact hIdx.trans_lt (Order.lt_succ _)
      have hsup_lt : (⨆ t : Idx, f t) < (Order.succ (Cardinal.mk κ)).ord := by
        have hlt_each : ∀ t : Idx, f t < (Order.succ (Cardinal.mk κ)).ord :=
          fun t => (Ordinal.ToType.mk.symm (ih t.1 t.2.1 t.2.2).choose).2
        exact Ordinal.iSup_lt_of_lt_cof (by simpa using hlt_cof) hlt_each
      have hsucc_lt : (⨆ t : Idx, f t) + 1 < (Order.succ (Cardinal.mk κ)).ord :=
        hlim.add_one_lt hsup_lt
      let α : StageIdx κ := Ordinal.ToType.mk ⟨(⨆ t : Idx, f t) + 1, hsucc_lt⟩
      refine ⟨α, ?_⟩
      rw [mem_stageSet_iff]
      rintro p ⟨i, c, l, rfl⟩
      let β : StageIdx κ := (ih i c l).choose
      have hβ_mem : litRow i c l ∈ stageSet κ β := (ih i c l).choose_spec
      refine ⟨β, ?_, hβ_mem⟩
      rw [← Ordinal.ToType.mk.symm.lt_iff_lt]
      show (Ordinal.ToType.mk.symm β).1 < (Ordinal.ToType.mk.symm α).1
      simp only [α, OrderIso.symm_apply_apply]
      let t₀ : Idx := ⟨i, c, l⟩
      have hle : f t₀ ≤ ⨆ t : Idx, f t :=
        le_ciSup Ordinal.bddAbove_of_small t₀
      exact hle.trans_lt (Order.lt_succ (⨆ t : Idx, f t))

private lemma mk_stageSet_le (hκ : ℵ₀ ≤ Cardinal.mk κ) :
    ∀ α : StageIdx κ, Cardinal.mk (stageSet κ α) ≤ Cardinal.mk (Mask κ) := by
  classical
  have hM_inf : ℵ₀ ≤ Cardinal.mk (Mask κ) := aleph0_le_mk_mask hκ
  have hκ_prod : Cardinal.mk (κ × ℕ × ℕ) = Cardinal.mk κ := by
    calc Cardinal.mk (κ × ℕ × ℕ)
        = Cardinal.mk κ * (ℵ₀ * ℵ₀) := by simp [Cardinal.mk_prod]
      _ = Cardinal.mk κ * ℵ₀ := by rw [Cardinal.mul_eq_self le_rfl]
      _ = Cardinal.mk κ := Cardinal.mul_eq_left hκ hκ Cardinal.aleph0_ne_zero
  have hκ_prod2 : Cardinal.mk (κ × ℕ) = Cardinal.mk κ := by
    calc Cardinal.mk (κ × ℕ)
        = Cardinal.mk κ * ℵ₀ := by simp [Cardinal.mk_prod]
      _ = Cardinal.mk κ := Cardinal.mul_eq_left hκ hκ Cardinal.aleph0_ne_zero
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
      let Prev : Set (Row κ (Mask κ)) := ⋃ β : { b : StageIdx κ // b < α }, stageSet κ β.1
      have hPrev : Cardinal.mk Prev ≤ Cardinal.mk (Mask κ) := by
        have hidx : Cardinal.mk { b : StageIdx κ // b < α } ≤ Cardinal.mk (Mask κ) := by
          calc Cardinal.mk { b : StageIdx κ // b < α }
              ≤ Cardinal.mk (StageIdx κ) := Cardinal.mk_subtype_le _
            _ = Order.succ (Cardinal.mk κ) := Cardinal.mk_ord_toType _
            _ ≤ Cardinal.mk (Mask κ) := mk_succ_le_mk_mask κ
        calc Cardinal.mk Prev
            ≤ Cardinal.mk { b : StageIdx κ // b < α } *
                ⨆ β : { b : StageIdx κ // b < α }, Cardinal.mk (stageSet κ β.1) :=
              Cardinal.mk_iUnion_le _
          _ ≤ Cardinal.mk (Mask κ) * Cardinal.mk (Mask κ) := by
              refine mul_le_mul' hidx ?_
              exact ciSup_le' fun β => ih β.1 β.2
          _ = Cardinal.mk (Mask κ) := mk_mask_mul_mk_mask hκ
      let Code : Type :=
        (κ → ℕ) × (κ × ℕ → ℕ) × (κ × ℕ × ℕ → Option Prev) ×
          (κ × ℕ × ℕ → Option κ) × (κ × ℕ × ℕ → Bool) × Mask κ
      let enc : stageSet κ α → Code
        | ⟨.mk gateLen clauseLen litRow litCol litVal m, hr⟩ =>
            have hmem : ∀ i c l, litRow i c l ∈ Prev := fun i c l => by
              rcases (mem_stageSet_iff κ α _).mp hr _ ⟨i, c, l, rfl⟩ with ⟨β, hβα, hβ⟩
              exact Set.mem_iUnion.mpr ⟨⟨β, hβα⟩, hβ⟩
            ( gateLen,
              fun p => if hc : p.2 < gateLen p.1 then clauseLen p.1 ⟨p.2, hc⟩ else 0,
              fun p =>
                if hc : p.2.1 < gateLen p.1 then
                  if hl : p.2.2 < clauseLen p.1 ⟨p.2.1, hc⟩ then
                    some ⟨litRow p.1 ⟨p.2.1, hc⟩ ⟨p.2.2, hl⟩, hmem p.1 ⟨p.2.1, hc⟩ ⟨p.2.2, hl⟩⟩
                  else none
                else none,
              fun p =>
                if hc : p.2.1 < gateLen p.1 then
                  if hl : p.2.2 < clauseLen p.1 ⟨p.2.1, hc⟩ then
                    some (litCol p.1 ⟨p.2.1, hc⟩ ⟨p.2.2, hl⟩)
                  else none
                else none,
              fun p =>
                if hc : p.2.1 < gateLen p.1 then
                  if hl : p.2.2 < clauseLen p.1 ⟨p.2.1, hc⟩ then
                    litVal p.1 ⟨p.2.1, hc⟩ ⟨p.2.2, hl⟩
                  else false
                else false,
              m )
      have henc : Function.Injective enc := by
        rintro ⟨⟨gl₁, cl₁, lr₁, lc₁, lv₁, m₁⟩, hr₁⟩ ⟨⟨gl₂, cl₂, lr₂, lc₂, lv₂, m₂⟩, hr₂⟩ heq
        apply Subtype.ext
        dsimp only [enc] at heq
        have hgl : gl₁ = gl₂ := congrArg Prod.fst heq
        have hcl := congrArg (fun x => x.2.1) heq
        have hlr := congrArg (fun x => x.2.2.1) heq
        have hlc := congrArg (fun x => x.2.2.2.1) heq
        have hlv := congrArg (fun x => x.2.2.2.2.1) heq
        have hm : m₁ = m₂ := congrArg (fun x => x.2.2.2.2.2) heq
        clear heq
        subst hgl
        subst hm
        have hcl' : cl₁ = cl₂ := by
          funext i c
          have := congrFun hcl (i, c.1)
          simpa [c.2] using this
        clear hcl
        subst hcl'
        have hlr' : lr₁ = lr₂ := by
          funext i c l
          have := congrFun hlr (i, c.1, l.1)
          simpa [c.2, l.2] using this
        have hlc' : lc₁ = lc₂ := by
          funext i c l
          have := congrFun hlc (i, c.1, l.1)
          simpa [c.2, l.2] using this
        have hlv' : lv₁ = lv₂ := by
          funext i c l
          have := congrFun hlv (i, c.1, l.1)
          simpa [c.2, l.2] using this
        subst hlr'
        subst hlc'
        subst hlv'
        rfl
      have hCode : Cardinal.mk Code ≤ Cardinal.mk (Mask κ) := by
        have h1 : Cardinal.mk (κ → ℕ) ≤ Cardinal.mk (Mask κ) := by
          simp only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_nat]
          calc ℵ₀ ^ Cardinal.mk κ
              ≤ Cardinal.mk (Mask κ) ^ Cardinal.mk κ :=
                Cardinal.power_le_power_right hM_inf
            _ = Cardinal.mk (Mask κ) := mk_mask_pow_mk hκ
        have h2 : Cardinal.mk (κ × ℕ → ℕ) ≤ Cardinal.mk (Mask κ) := by
          simp only [Cardinal.mk_arrow, Cardinal.lift_id, hκ_prod2, Cardinal.mk_nat]
          calc ℵ₀ ^ Cardinal.mk κ
              ≤ Cardinal.mk (Mask κ) ^ Cardinal.mk κ :=
                Cardinal.power_le_power_right hM_inf
            _ = Cardinal.mk (Mask κ) := mk_mask_pow_mk hκ
        have h3 : Cardinal.mk (κ × ℕ × ℕ → Option Prev) ≤ Cardinal.mk (Mask κ) := by
          simp only [Cardinal.mk_arrow, Cardinal.lift_id, hκ_prod, Cardinal.mk_option]
          have hopt : Cardinal.mk Prev + 1 ≤ Cardinal.mk (Mask κ) := by
            calc Cardinal.mk Prev + 1
                ≤ Cardinal.mk (Mask κ) + 1 := add_le_add hPrev le_rfl
              _ = Cardinal.mk (Mask κ) := Cardinal.add_one_eq hM_inf
          calc (Cardinal.mk Prev + 1) ^ Cardinal.mk κ
              ≤ Cardinal.mk (Mask κ) ^ Cardinal.mk κ :=
                Cardinal.power_le_power_right hopt
            _ = Cardinal.mk (Mask κ) := mk_mask_pow_mk hκ
        have h4 : Cardinal.mk (κ × ℕ × ℕ → Option κ) ≤ Cardinal.mk (Mask κ) := by
          simp only [Cardinal.mk_arrow, Cardinal.lift_id, hκ_prod, Cardinal.mk_option]
          have hopt : Cardinal.mk κ + 1 ≤ Cardinal.mk (Mask κ) := by
            rw [Cardinal.add_one_eq hκ]
            exact (mk_lt_mk_mask κ).le
          calc (Cardinal.mk κ + 1) ^ Cardinal.mk κ
              ≤ Cardinal.mk (Mask κ) ^ Cardinal.mk κ :=
                Cardinal.power_le_power_right hopt
            _ = Cardinal.mk (Mask κ) := mk_mask_pow_mk hκ
        have h5 : Cardinal.mk (κ × ℕ × ℕ → Bool) ≤ Cardinal.mk (Mask κ) := by
          simp only [Cardinal.mk_arrow, Cardinal.lift_id, hκ_prod, Cardinal.mk_bool]
          exact le_rfl
        have hmul : ∀ a b : Cardinal.{0},
            a ≤ Cardinal.mk (Mask κ) → b ≤ Cardinal.mk (Mask κ) →
            a * b ≤ Cardinal.mk (Mask κ) := fun a b ha hb =>
          (mul_le_mul' ha hb).trans (mk_mask_mul_mk_mask hκ).le
        simp only [Code, Cardinal.mk_prod, Cardinal.lift_id]
        exact hmul _ _ h1 (hmul _ _ h2 (hmul _ _ h3 (hmul _ _ h4 (hmul _ _ h5 le_rfl))))
      exact (Cardinal.mk_le_of_injective henc).trans hCode

lemma mk_row_le_mk_mask (hκ : ℵ₀ ≤ Cardinal.mk κ) :
    Cardinal.mk (Row κ (Mask κ)) ≤ Cardinal.mk (Mask κ) := by
  have huniv : (Set.univ : Set (Row κ (Mask κ))) = ⋃ α : StageIdx κ, stageSet κ α := by
    ext r
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    exact exists_mem_stageSet hκ r
  have h1 : Cardinal.mk (Row κ (Mask κ)) = Cardinal.mk (⋃ α : StageIdx κ, stageSet κ α) := by
    rw [← huniv, Cardinal.mk_univ]
  rw [h1]
  calc Cardinal.mk (⋃ α : StageIdx κ, stageSet κ α)
      ≤ Cardinal.mk (StageIdx κ) * ⨆ α : StageIdx κ, Cardinal.mk (stageSet κ α) :=
        Cardinal.mk_iUnion_le _
    _ ≤ Cardinal.mk (Mask κ) * Cardinal.mk (Mask κ) := by
        refine mul_le_mul' ?_ (ciSup_le' (mk_stageSet_le hκ))
        rw [Cardinal.mk_ord_toType]
        exact mk_succ_le_mk_mask κ
    _ = Cardinal.mk (Mask κ) := mk_mask_mul_mk_mask hκ

end Cardinality

section BackAndForth

variable {κ : Type}

abbrev Var (κ : Type) : Type := Row κ (Mask κ) × κ

def evalMap (F : Var κ → Formula (Var κ)) (z : Var κ → Bool) : Var κ → Bool :=
  fun v => (F v).eval z

structure PartialIso (x y : RowSpace κ (Mask κ)) where
  S : Set (Row κ (Mask κ))
  S' : Set (Row κ (Mask κ))
  downS : DownClosed S
  downS' : DownClosed S'
  fwd : Var κ → Formula (Var κ)
  bwd : Var κ → Formula (Var κ)
  fwd_uses : ∀ r ∈ S', ∀ i, (fwd (r, i)).Uses (fun v => v.1 ∈ S)
  bwd_uses : ∀ r ∈ S, ∀ i, (bwd (r, i)).Uses (fun v => v.1 ∈ S')
  fwd_valid : ∀ z, ValidOn S z → ValidOn S' (evalMap fwd z)
  bwd_valid : ∀ z', ValidOn S' z' → ValidOn S (evalMap bwd z')
  bwd_fwd : ∀ z, ValidOn S z → ∀ r ∈ S, ∀ i, evalMap bwd (evalMap fwd z) (r, i) = z (r, i)
  fwd_bwd : ∀ z', ValidOn S' z' → ∀ r ∈ S', ∀ i, evalMap fwd (evalMap bwd z') (r, i) = z' (r, i)
  fwd_xy : ∀ r ∈ S', ∀ i, evalMap fwd x.1 (r, i) = y.1 (r, i)

namespace PartialIso

variable {x y : RowSpace κ (Mask κ)}

def LE (P Q : PartialIso x y) : Prop :=
  P.S ⊆ Q.S ∧ P.S' ⊆ Q.S' ∧
  (∀ r ∈ P.S', ∀ i, Q.fwd (r, i) = P.fwd (r, i)) ∧
  (∀ r ∈ P.S, ∀ i, Q.bwd (r, i) = P.bwd (r, i))

lemma le_refl (P : PartialIso x y) : LE P P :=
  ⟨Subset.rfl, Subset.rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

lemma le_trans {P Q R : PartialIso x y} (hPQ : LE P Q) (hQR : LE Q R) : LE P R :=
  ⟨hPQ.1.trans hQR.1, hPQ.2.1.trans hQR.2.1,
   fun r hr i => (hQR.2.2.1 r (hPQ.2.1 hr) i).trans (hPQ.2.2.1 r hr i),
   fun r hr i => (hQR.2.2.2 r (hPQ.1 hr) i).trans (hPQ.2.2.2 r hr i)⟩

def empty (x y : RowSpace κ (Mask κ)) : PartialIso x y where
  S := ∅
  S' := ∅
  downS := fun _ h => False.elim h
  downS' := fun _ h => False.elim h
  fwd := fun _ => Formula.bot
  bwd := fun _ => Formula.bot
  fwd_uses := fun _ h => False.elim h
  bwd_uses := fun _ h => False.elim h
  fwd_valid := fun _ _ => ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩
  bwd_valid := fun _ _ => ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩
  bwd_fwd := fun _ _ _ h => False.elim h
  fwd_bwd := fun _ _ _ h => False.elim h
  fwd_xy := fun _ h => False.elim h

lemma bwd_yx (P : PartialIso x y) :
    ∀ r ∈ P.S, ∀ i, evalMap P.bwd y.1 (r, i) = x.1 (r, i) := by
  intro r hr i
  have h1 : evalMap P.bwd y.1 (r, i) = evalMap P.bwd (evalMap P.fwd x.1) (r, i) := by
    unfold evalMap
    exact Formula.eval_eq_of_eq_on (fun v hv => (P.fwd_xy v.1 hv v.2).symm) (P.bwd_uses r hr i)
  rw [h1]
  exact P.bwd_fwd x.1 (validOn_mono (subset_univ P.S) x.2) r hr i

def symm (P : PartialIso x y) : PartialIso y x where
  S := P.S'
  S' := P.S
  downS := P.downS'
  downS' := P.downS
  fwd := P.bwd
  bwd := P.fwd
  fwd_uses := P.bwd_uses
  bwd_uses := P.fwd_uses
  fwd_valid := P.bwd_valid
  bwd_valid := P.fwd_valid
  bwd_fwd := P.fwd_bwd
  fwd_bwd := P.bwd_fwd
  fwd_xy := P.bwd_yx

lemma le_symm {P Q : PartialIso x y} (h : LE P Q) : LE P.symm Q.symm :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

noncomputable def chainUnion {ι : Type} [LinearOrder ι] (P : ι → PartialIso x y)
    (hmono : ∀ a b, a ≤ b → LE (P a) (P b)) : PartialIso x y := by
  classical
  let S_u : Set (Row κ (Mask κ)) := ⋃ a : ι, (P a).S
  let S'_u : Set (Row κ (Mask κ)) := ⋃ a : ι, (P a).S'
  let fwd_u : Var κ → Formula (Var κ) := fun v =>
    if h : ∃ a : ι, v.1 ∈ (P a).S' then (P h.choose).fwd v else Formula.bot
  let bwd_u : Var κ → Formula (Var κ) := fun v =>
    if h : ∃ a : ι, v.1 ∈ (P a).S then (P h.choose).bwd v else Formula.bot
  have hfwd_eq : ∀ a, ∀ r ∈ (P a).S', ∀ i, fwd_u (r, i) = (P a).fwd (r, i) := by
    intro a r hr i
    have hex : ∃ b : ι, r ∈ (P b).S' := ⟨a, hr⟩
    simp only [fwd_u, dite_eq_left_of_eq_true (eq_true hex)]
    rcases le_total hex.choose a with hle | hle
    · exact ((hmono _ _ hle).2.2.1 r hex.choose_spec i).symm
    · exact (hmono _ _ hle).2.2.1 r hr i
  have hbwd_eq : ∀ a, ∀ r ∈ (P a).S, ∀ i, bwd_u (r, i) = (P a).bwd (r, i) := by
    intro a r hr i
    have hex : ∃ b : ι, r ∈ (P b).S := ⟨a, hr⟩
    simp only [bwd_u, dite_eq_left_of_eq_true (eq_true hex)]
    rcases le_total hex.choose a with hle | hle
    · exact ((hmono _ _ hle).2.2.2 r hex.choose_spec i).symm
    · exact (hmono _ _ hle).2.2.2 r hr i
  refine
    { S := S_u
      S' := S'_u
      downS := fun r hr p hp => by
        rcases Set.mem_iUnion.mp hr with ⟨a, ha⟩
        exact Set.mem_iUnion.mpr ⟨a, (P a).downS r ha p hp⟩
      downS' := fun r hr p hp => by
        rcases Set.mem_iUnion.mp hr with ⟨a, ha⟩
        exact Set.mem_iUnion.mpr ⟨a, (P a).downS' r ha p hp⟩
      fwd := fwd_u
      bwd := bwd_u
      fwd_uses := fun r hr i => by
        rcases Set.mem_iUnion.mp hr with ⟨a, ha⟩
        rw [hfwd_eq a r ha i]
        exact Formula.uses_mono (fun v hv => Set.mem_iUnion.mpr ⟨a, hv⟩) ((P a).fwd_uses r ha i)
      bwd_uses := fun r hr i => by
        rcases Set.mem_iUnion.mp hr with ⟨a, ha⟩
        rw [hbwd_eq a r ha i]
        exact Formula.uses_mono (fun v hv => Set.mem_iUnion.mpr ⟨a, hv⟩) ((P a).bwd_uses r ha i)
      fwd_valid := fun z hz => by
        refine ⟨fun r hr i hi => ?_, fun r hr i j hi hj => ?_⟩
        · rcases Set.mem_iUnion.mp hr with ⟨a, ha⟩
          have hza : ValidOn (P a).S z := validOn_mono (Set.subset_iUnion _ a) hz
          have heq : ∀ p ∈ (P a).S', ∀ k, evalMap fwd_u z (p, k) = evalMap (P a).fwd z (p, k) :=
            fun p hp k => by simp [evalMap, hfwd_eq a p hp k]
          rw [heq r ha i] at hi
          rw [evalGate_eq_of_eq_on ((P a).downS' r ha) heq i]
          exact ((P a).fwd_valid z hza).1 r ha i hi
        · rcases Set.mem_iUnion.mp hr with ⟨a, ha⟩
          have hza : ValidOn (P a).S z := validOn_mono (Set.subset_iUnion _ a) hz
          rw [show evalMap fwd_u z (r, i) = evalMap (P a).fwd z (r, i) by
                simp [evalMap, hfwd_eq a r ha i]] at hi
          rw [show evalMap fwd_u z (r, j) = evalMap (P a).fwd z (r, j) by
                simp [evalMap, hfwd_eq a r ha j]] at hj
          exact ((P a).fwd_valid z hza).2 r ha i j hi hj
      bwd_valid := fun z' hz' => by
        refine ⟨fun r hr i hi => ?_, fun r hr i j hi hj => ?_⟩
        · rcases Set.mem_iUnion.mp hr with ⟨a, ha⟩
          have hza : ValidOn (P a).S' z' := validOn_mono (Set.subset_iUnion _ a) hz'
          have heq : ∀ p ∈ (P a).S, ∀ k, evalMap bwd_u z' (p, k) = evalMap (P a).bwd z' (p, k) :=
            fun p hp k => by simp [evalMap, hbwd_eq a p hp k]
          rw [heq r ha i] at hi
          rw [evalGate_eq_of_eq_on ((P a).downS r ha) heq i]
          exact ((P a).bwd_valid z' hza).1 r ha i hi
        · rcases Set.mem_iUnion.mp hr with ⟨a, ha⟩
          have hza : ValidOn (P a).S' z' := validOn_mono (Set.subset_iUnion _ a) hz'
          rw [show evalMap bwd_u z' (r, i) = evalMap (P a).bwd z' (r, i) by
                simp [evalMap, hbwd_eq a r ha i]] at hi
          rw [show evalMap bwd_u z' (r, j) = evalMap (P a).bwd z' (r, j) by
                simp [evalMap, hbwd_eq a r ha j]] at hj
          exact ((P a).bwd_valid z' hza).2 r ha i j hi hj
      bwd_fwd := fun z hz r hr i => by
        rcases Set.mem_iUnion.mp hr with ⟨a, ha⟩
        have hza : ValidOn (P a).S z := validOn_mono (Set.subset_iUnion _ a) hz
        change (bwd_u (r, i)).eval (evalMap fwd_u z) = z (r, i)
        rw [hbwd_eq a r ha i]
        have harg : ((P a).bwd (r, i)).eval (evalMap fwd_u z) =
            ((P a).bwd (r, i)).eval (evalMap (P a).fwd z) :=
          Formula.eval_eq_of_eq_on
            (fun v hv => by simp [evalMap, hfwd_eq a v.1 hv v.2])
            ((P a).bwd_uses r ha i)
        rw [harg]
        exact (P a).bwd_fwd z hza r ha i
      fwd_bwd := fun z' hz' r hr i => by
        rcases Set.mem_iUnion.mp hr with ⟨a, ha⟩
        have hza : ValidOn (P a).S' z' := validOn_mono (Set.subset_iUnion _ a) hz'
        change (fwd_u (r, i)).eval (evalMap bwd_u z') = z' (r, i)
        rw [hfwd_eq a r ha i]
        have harg : ((P a).fwd (r, i)).eval (evalMap bwd_u z') =
            ((P a).fwd (r, i)).eval (evalMap (P a).bwd z') :=
          Formula.eval_eq_of_eq_on
            (fun v hv => by simp [evalMap, hbwd_eq a v.1 hv v.2])
            ((P a).fwd_uses r ha i)
        rw [harg]
        exact (P a).fwd_bwd z' hza r ha i
      fwd_xy := fun r hr i => by
        rcases Set.mem_iUnion.mp hr with ⟨a, ha⟩
        simp only [evalMap, hfwd_eq a r ha i]
        exact (P a).fwd_xy r ha i }

lemma le_chainUnion {ι : Type} [LinearOrder ι] (P : ι → PartialIso x y)
    (hmono : ∀ a b, a ≤ b → LE (P a) (P b)) (a : ι) :
    LE (P a) (chainUnion P hmono) := by
  classical
  refine ⟨Set.subset_iUnion (fun b => (P b).S) a, Set.subset_iUnion (fun b => (P b).S') a,
    fun r hr i => ?_, fun r hr i => ?_⟩
  · change (if h : ∃ b : ι, r ∈ (P b).S' then (P h.choose).fwd (r, i) else Formula.bot) =
      (P a).fwd (r, i)
    have hex : ∃ b : ι, r ∈ (P b).S' := ⟨a, hr⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    rcases le_total hex.choose a with hle | hle
    · exact ((hmono _ _ hle).2.2.1 r hex.choose_spec i).symm
    · exact (hmono _ _ hle).2.2.1 r hr i
  · change (if h : ∃ b : ι, r ∈ (P b).S then (P h.choose).bwd (r, i) else Formula.bot) =
      (P a).bwd (r, i)
    have hex : ∃ b : ι, r ∈ (P b).S := ⟨a, hr⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    rcases le_total hex.choose a with hle | hle
    · exact ((hmono _ _ hle).2.2.2 r hex.choose_spec i).symm
    · exact (hmono _ _ hle).2.2.2 r hr i

lemma chainUnion_S {ι : Type} [LinearOrder ι] (P : ι → PartialIso x y)
    (hmono : ∀ a b, a ≤ b → LE (P a) (P b)) :
    (chainUnion P hmono).S = ⋃ a : ι, (P a).S := rfl

lemma chainUnion_S' {ι : Type} [LinearOrder ι] (P : ι → PartialIso x y)
    (hmono : ∀ a b, a ≤ b → LE (P a) (P b)) :
    (chainUnion P hmono).S' = ⋃ a : ι, (P a).S' := rfl

lemma exists_fresh_copy {S : Set (Row κ (Mask κ))}
    (hS : Cardinal.mk S < Cardinal.mk (Mask κ)) :
    ∃ m : Mask κ, ∀ r ∈ S, r.copy ≠ m := by
  by_contra h
  push Not at h
  have hsurj : Function.Surjective (fun r : S => r.1.copy) := fun m => by
    rcases h m with ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩
  exact hS.not_ge (Cardinal.mk_le_of_surjective hsurj)

lemma exists_fresh_copies (hκ : ℵ₀ ≤ Cardinal.mk κ) {S : Set (Row κ (Mask κ))}
    (hS : Cardinal.mk S < Cardinal.mk (Mask κ)) :
    ∃ m : κ → Mask κ, Function.Injective m ∧ ∀ i, ∀ r ∈ S, r.copy ≠ m i := by
  let used : Set (Mask κ) := Row.copy '' S
  have hused : Cardinal.mk used < Cardinal.mk (Mask κ) :=
    (Cardinal.mk_image_le).trans_lt hS
  have hcomp : Cardinal.mk (usedᶜ : Set (Mask κ)) = Cardinal.mk (Mask κ) := by
    have hsum : Cardinal.mk used + Cardinal.mk (usedᶜ : Set (Mask κ)) = Cardinal.mk (Mask κ) := by
      have h1 := (Cardinal.mk_union_add_mk_inter (S := used) (T := usedᶜ)).symm
      simpa [Set.union_compl_self, Set.inter_compl_self] using h1
    by_contra hne
    have hlt : Cardinal.mk (usedᶜ : Set (Mask κ)) < Cardinal.mk (Mask κ) :=
      lt_of_le_of_ne (Cardinal.mk_subtype_le _) hne
    have hlt_sum := Cardinal.add_lt_of_lt (aleph0_le_mk_mask hκ) hused hlt
    exact hlt_sum.ne hsum
  have hle : Cardinal.mk κ ≤ Cardinal.mk (usedᶜ : Set (Mask κ)) := by
    rw [hcomp]
    exact (mk_lt_mk_mask κ).le
  rcases (Cardinal.le_def _ _).mp hle with ⟨e⟩
  refine ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij), fun i r hr heq => ?_⟩
  exact (e i).2 ⟨r, hr, heq⟩

noncomputable def bitRow (i₀ : κ) (g : Formula (Var κ)) (m : Mask κ) : Row κ (Mask κ) := by
  classical
  exact Row.ofFormulas (fun j => if j = i₀ then g else Formula.bot) m

lemma copy_bitRow (i₀ : κ) (g : Formula (Var κ)) (m : Mask κ) :
    (bitRow i₀ g m).copy = m := by
  classical
  exact Row.copy_ofFormulas _ m

lemma evalGate_bitRow_self (i₀ : κ) (g : Formula (Var κ)) (m : Mask κ) (z : Var κ → Bool) :
    (bitRow i₀ g m).evalGate i₀ z = g.eval z := by
  classical
  simp [bitRow, Row.evalGate_ofFormulas]

lemma evalGate_bitRow_ne (i₀ : κ) (g : Formula (Var κ)) (m : Mask κ) {j : κ} (hj : j ≠ i₀)
    (z : Var κ → Bool) :
    (bitRow i₀ g m).evalGate j z = false := by
  classical
  simp [bitRow, Row.evalGate_ofFormulas, hj, Formula.eval]

lemma directParent_bitRow {S : Set (Row κ (Mask κ))} (i₀ : κ) {g : Formula (Var κ)}
    (hg : g.Uses (fun v => v.1 ∈ S)) (m : Mask κ) :
    ∀ p, (bitRow i₀ g m).DirectParent p → p ∈ S := by
  classical
  apply Row.directParent_ofFormulas
  intro j
  by_cases hj : j = i₀
  · simpa [hj] using hg
  · simp [hj, Formula.Uses]

/-- Helper for bounding unions of well-founded chain increments. -/
private lemma wf_union_diff_subset {α β : Type} [LinearOrder α] [WellFoundedLT α]
    {S₀ : Set β} {A B : α → Set β}
    (hstep : ∀ a, A a ⊆ S₀ ∪ ⋃ b : { b : α // b < a }, (B b.1 \ A b.1)) :
    (⋃ a, B a) \ S₀ ⊆ ⋃ a, (B a \ A a) := by
  rintro r ⟨hr, hr0⟩
  rcases Set.mem_iUnion.mp hr with ⟨b, hmem⟩
  let T : Set α := { c : α | r ∈ B c }
  have hTne : T.Nonempty := ⟨b, hmem⟩
  let c := WellFounded.min (wellFounded_lt (α := α)) T hTne
  have hrc : r ∈ B c := WellFounded.min_mem _ T hTne
  have hrnot : r ∉ A c := by
    intro hra
    rcases hstep c hra with h0 | hu
    · exact hr0 h0
    · rcases Set.mem_iUnion.mp hu with ⟨⟨d, hdc⟩, hrd⟩
      exact WellFounded.not_lt_min (wellFounded_lt (α := α)) T hrd.1 hdc
  exact Set.mem_iUnion.mpr ⟨c, hrc, hrnot⟩

private lemma mk_union_singleton_lt (hκ : ℵ₀ ≤ Cardinal.mk κ) {S : Set (Row κ (Mask κ))}
    (hS : Cardinal.mk S < Cardinal.mk (Mask κ)) (r : Row κ (Mask κ)) :
    Cardinal.mk (S ∪ {r} : Set (Row κ (Mask κ))) < Cardinal.mk (Mask κ) := by
  have h1 : Cardinal.mk (S ∪ {r} : Set (Row κ (Mask κ))) ≤ Cardinal.mk S + 1 := by
    simpa [Cardinal.mk_singleton] using Cardinal.mk_union_le S ({r} : Set (Row κ (Mask κ)))
  exact h1.trans_lt (Cardinal.add_lt_of_lt (aleph0_le_mk_mask hκ) hS
    (Cardinal.one_lt_aleph0.trans_le (aleph0_le_mk_mask hκ)))

private lemma mk_lt_of_diff_le (hκ : ℵ₀ ≤ Cardinal.mk κ) {S T : Set (Row κ (Mask κ))}
    (hS : Cardinal.mk S < Cardinal.mk (Mask κ))
    (hd : Cardinal.mk (T \ S : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ) :
    Cardinal.mk T < Cardinal.mk (Mask κ) := by
  classical
  have hsub : T ⊆ S ∪ (T \ S) := fun q hq => if h : q ∈ S then Or.inl h else Or.inr ⟨hq, h⟩
  exact ((Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_union_le _ _)).trans_lt
    (Cardinal.add_lt_of_lt (aleph0_le_mk_mask hκ) hS (hd.trans_lt (mk_lt_mk_mask κ)))

private lemma mk_diff_trans_le (hκ : ℵ₀ ≤ Cardinal.mk κ) {A B C : Set (Row κ (Mask κ))}
    (h1 : Cardinal.mk (C \ B : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ)
    (h2 : Cardinal.mk (B \ A : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ) :
    Cardinal.mk (C \ A : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ := by
  classical
  have hsub : (C \ A : Set (Row κ (Mask κ))) ⊆ (C \ B) ∪ (B \ A) := fun q ⟨hq, hna⟩ =>
    if hb : q ∈ B then Or.inr ⟨hb, hna⟩ else Or.inl ⟨hq, hb⟩
  calc Cardinal.mk (C \ A : Set (Row κ (Mask κ)))
      ≤ Cardinal.mk (C \ B : Set _) + Cardinal.mk (B \ A : Set _) :=
        (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_union_le _ _)
    _ ≤ Cardinal.mk κ + Cardinal.mk κ := add_le_add h1 h2
    _ = Cardinal.mk κ := Cardinal.add_eq_self hκ

/-- Case 1 of single-row extension: `x` misses every entry of `r`. -/
lemma extendOneRow_miss (hκ : ℵ₀ ≤ Cardinal.mk κ) (i₀ : κ)
    (P : PartialIso x y)
    (hS : Cardinal.mk P.S < Cardinal.mk (Mask κ))
    (hS' : Cardinal.mk P.S' < Cardinal.mk (Mask κ))
    {r : Row κ (Mask κ)} (hr_not : r ∉ P.S)
    (hr_par : ∀ p, r.DirectParent p → p ∈ P.S)
    (hx_miss : ∀ i, x.1 (r, i) = false) :
    ∃ Q : PartialIso x y,
      LE P Q ∧ r ∈ Q.S ∧
      Cardinal.mk (Q.S \ P.S : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ ∧
      Cardinal.mk (Q.S' \ P.S' : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ := by
  classical
  let G : κ → Formula (Var κ) := fun i => r.gateFormula i
  let G' : κ → Formula (Var κ) := fun i => (G i).subst P.bwd
  have hG_uses : ∀ i, (G i).Uses (fun v => v.1 ∈ P.S) := fun i => Row.uses_gateFormula hr_par i
  have hG'_uses : ∀ i, (G' i).Uses (fun v => v.1 ∈ P.S') := fun i =>
    Formula.uses_subst (fun v hv => P.bwd_uses v.1 hv v.2) (hG_uses i)
  have hG'_eval_fwd : ∀ z, ValidOn P.S z → ∀ i, (G' i).eval (evalMap P.fwd z) = (G i).eval z := by
    intro z hz i; rw [Formula.eval_subst]
    exact Formula.eval_eq_of_eq_on (fun v hv => P.bwd_fwd z hz v.1 hv v.2) (hG_uses i)
  have hG_eval_bwd : ∀ z', ValidOn P.S' z' → ∀ i, (G i).eval (evalMap P.bwd z') = (G' i).eval z' :=
    fun z' _ i => (Formula.eval_subst P.bwd z' (G i)).symm
  rcases exists_fresh_copies hκ hS' with ⟨m', hm'_inj, hm'_fresh⟩
  let D' : κ → Row κ (Mask κ) := fun i => bitRow i₀ (G' i) (m' i)
  have hD'_not : ∀ i, D' i ∉ P.S' := fun i hmem => hm'_fresh i (D' i) hmem (copy_bitRow _ _ _)
  have hD'_inj : Function.Injective D' := fun i j hij =>
    hm'_inj (by simpa [D', copy_bitRow] using congrArg Row.copy hij)
  let S'₁ : Set (Row κ (Mask κ)) := P.S' ∪ Set.range D'
  have hS'₁_lt : Cardinal.mk S'₁ < Cardinal.mk (Mask κ) :=
    (Cardinal.mk_union_le P.S' (Set.range D')).trans_lt
      (Cardinal.add_lt_of_lt (aleph0_le_mk_mask hκ) hS' (Cardinal.mk_range_le.trans_lt (mk_lt_mk_mask κ)))
  let d' : κ → Formula (Var κ) := fun i =>
    if y.1 (D' i, i₀) = false then Formula.var (D' i, i₀)
    else Formula.and (G' i) (Formula.not (Formula.var (D' i, i₀)))
  have hd'_uses : ∀ i, (d' i).Uses (fun v => v.1 ∈ S'₁) := by
    intro i; cases hy : y.1 (D' i, i₀)
    · simp only [d', hy, ↓reduceIte, Formula.Uses]; exact Or.inr ⟨i, rfl⟩
    · simp only [d', hy, Bool.true_eq_false, ↓reduceIte, Formula.Uses]
      exact ⟨Formula.uses_mono (fun v hv => Or.inl hv) (hG'_uses i), Or.inr ⟨i, rfl⟩⟩
  rcases exists_fresh_copy hS'₁_lt with ⟨m'', hm''_fresh⟩
  let r'' : Row κ (Mask κ) := Row.ofFormulas d' m''
  have hr''_not : r'' ∉ S'₁ := fun hmem => hm''_fresh r'' hmem (Row.copy_ofFormulas _ _)
  have hr''_not_S' : r'' ∉ P.S' := fun h => hr''_not (Or.inl h)
  have hr''_ne_D' : ∀ i, r'' ≠ D' i := fun i h => hr''_not (Or.inr ⟨i, h.symm⟩)
  let S'_new : Set (Row κ (Mask κ)) := S'₁ ∪ {r''}
  let S₁ : Set (Row κ (Mask κ)) := P.S ∪ {r}
  have hS₁_lt : Cardinal.mk S₁ < Cardinal.mk (Mask κ) := mk_union_singleton_lt hκ hS r
  rcases exists_fresh_copies hκ hS₁_lt with ⟨m, hm_inj, hm_fresh⟩
  let D : κ → Row κ (Mask κ) := fun i =>
    bitRow i₀ (Formula.and (G i) (Formula.not (Formula.var (r, i)))) (m i)
  have hD_not : ∀ i, D i ∉ S₁ := fun i hmem => hm_fresh i (D i) hmem (copy_bitRow _ _ _)
  have hD_not_S : ∀ i, D i ∉ P.S := fun i h => hD_not i (Or.inl h)
  have hD_ne_r : ∀ i, D i ≠ r := fun i h => hD_not i (Or.inr h)
  have hD_inj : Function.Injective D := fun i j hij =>
    hm_inj (by simpa [D, copy_bitRow] using congrArg Row.copy hij)
  let S_new : Set (Row κ (Mask κ)) := S₁ ∪ Set.range D
  let d : κ → Formula (Var κ) := fun i =>
    if x.1 (D i, i₀) = false then Formula.var (D i, i₀)
    else Formula.and (Formula.and (G i) (Formula.not (Formula.var (r, i))))
      (Formula.not (Formula.var (D i, i₀)))
  let c : κ → Formula (Var κ) := fun i => Formula.or (Formula.var (r, i)) (d i)
  have hd_uses : ∀ i, (d i).Uses (fun v => v.1 ∈ S_new) := by
    intro i; cases hx : x.1 (D i, i₀)
    · simp only [d, hx, ↓reduceIte, Formula.Uses]; exact Or.inr ⟨i, rfl⟩
    · simp only [d, hx, Bool.true_eq_false, ↓reduceIte, Formula.Uses]
      exact ⟨⟨Formula.uses_mono (fun v hv => Or.inl (Or.inl hv)) (hG_uses i), Or.inl (Or.inr rfl)⟩,
        Or.inr ⟨i, rfl⟩⟩
  have hc_uses : ∀ i, (c i).Uses (fun v => v.1 ∈ S_new) := fun i =>
    ⟨Or.inl (Or.inr rfl), hd_uses i⟩
  let fwd_new : Var κ → Formula (Var κ) := fun v =>
    if v.1 ∈ P.S' then P.fwd v
    else if h : ∃ i, v.1 = D' i then
      if v.2 = i₀ then
        if y.1 (D' h.choose, i₀) = false then c h.choose
        else Formula.and (G h.choose) (Formula.not (c h.choose))
      else Formula.bot
    else if v.1 = r'' then Formula.var (r, v.2)
    else Formula.bot
  let d_img : κ → Formula (Var κ) := fun i => Formula.and (d' i) (Formula.not (Formula.var (r'', i)))
  let bwd_new : Var κ → Formula (Var κ) := fun v =>
    if v.1 ∈ P.S then P.bwd v
    else if v.1 = r then Formula.var (r'', v.2)
    else if h : ∃ i, v.1 = D i then
      if v.2 = i₀ then
        if x.1 (D h.choose, i₀) = false then d_img h.choose
        else Formula.and (Formula.and (G' h.choose) (Formula.not (Formula.var (r'', h.choose))))
          (Formula.not (d_img h.choose))
      else Formula.bot
    else Formula.bot
  have hfwd_S' : ∀ p ∈ P.S', ∀ j, fwd_new (p, j) = P.fwd (p, j) := fun p hp j => by
    simp [fwd_new, hp]
  have hfwd_D' : ∀ i j, fwd_new (D' i, j) =
      if j = i₀ then
        if y.1 (D' i, i₀) = false then c i else Formula.and (G i) (Formula.not (c i))
      else Formula.bot := by
    intro i j
    have hex : ∃ k, D' i = D' k := ⟨i, rfl⟩
    have hch : hex.choose = i := (hD'_inj hex.choose_spec).symm
    simp only [fwd_new, hD'_not i, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hex), hch]
  have hfwd_r'' : ∀ j, fwd_new (r'', j) = Formula.var (r, j) := fun j => by
    have hnex : ¬ ∃ i, r'' = D' i := fun ⟨i, hi⟩ => hr''_ne_D' i hi
    simp only [fwd_new, hr''_not_S', ↓reduceIte, dite_eq_right_of_eq_false (eq_false hnex)]
  have hbwd_S : ∀ p ∈ P.S, ∀ j, bwd_new (p, j) = P.bwd (p, j) := fun p hp j => by
    simp [bwd_new, hp]
  have hbwd_r : ∀ j, bwd_new (r, j) = Formula.var (r'', j) := fun j => by
    simp [bwd_new, hr_not]
  have hbwd_D : ∀ i j, bwd_new (D i, j) =
      if j = i₀ then
        if x.1 (D i, i₀) = false then d_img i
        else Formula.and (Formula.and (G' i) (Formula.not (Formula.var (r'', i)))) (Formula.not (d_img i))
      else Formula.bot := by
    intro i j
    have hex : ∃ k, D i = D k := ⟨i, rfl⟩
    have hch : hex.choose = i := (hD_inj hex.choose_spec).symm
    simp only [bwd_new, hD_not_S i, hD_ne_r i, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hex), hch]
  have hd_imp_left : ∀ z, ValidOn S_new z → ∀ i,
      (d i).eval z = true → (G i).eval z = true ∧ z (r, i) = false := by
    intro z hz i hdi; cases hx : x.1 (D i, i₀)
    · simp only [d, hx, ↓reduceIte, Formula.eval] at hdi
      have hgate := hz.1 (D i) (Or.inr ⟨i, rfl⟩) i₀ hdi
      rw [evalGate_bitRow_self] at hgate
      simpa [Formula.eval, Bool.and_eq_true, Bool.not_eq_true'] using hgate
    · simp only [d, hx, Bool.true_eq_false, ↓reduceIte, Formula.eval, Bool.and_eq_true,
        Bool.not_eq_true'] at hdi
      exact hdi.1
  have hc_imp_G : ∀ z, ValidOn S_new z → ∀ i, (c i).eval z = true → (G i).eval z = true := by
    intro z hz i hci
    simp only [c, Formula.eval, Bool.or_eq_true] at hci
    rcases hci with hri | hdi
    · have hgate := hz.1 r (Or.inl (Or.inr rfl)) i hri
      simpa [G, Row.eval_gateFormula] using hgate
    · exact (hd_imp_left z hz i hdi).1
  have hd'_imp_G' : ∀ z', ValidOn S'_new z' → ∀ i,
      (d' i).eval z' = true → (G' i).eval z' = true := by
    intro z' hz' i hdi; cases hy : y.1 (D' i, i₀)
    · simp only [d', hy, ↓reduceIte, Formula.eval] at hdi
      have hgate := hz'.1 (D' i) (Or.inl (Or.inr ⟨i, rfl⟩)) i₀ hdi
      rwa [evalGate_bitRow_self] at hgate
    · simp only [d', hy, Bool.true_eq_false, ↓reduceIte, Formula.eval, Bool.and_eq_true] at hdi
      exact hdi.1
  have hG'_fwd_new : ∀ z, ValidOn S_new z → ∀ i, (G' i).eval (evalMap fwd_new z) = (G i).eval z := by
    intro z hz i
    have heq : (G' i).eval (evalMap fwd_new z) = (G' i).eval (evalMap P.fwd z) :=
      Formula.eval_eq_of_eq_on (fun v hv => by simp [evalMap, hfwd_S' v.1 hv v.2]) (hG'_uses i)
    rw [heq]
    exact hG'_eval_fwd z (validOn_mono (fun p hp => Or.inl (Or.inl hp)) hz) i
  have hG_bwd_new : ∀ z', ValidOn S'_new z' → ∀ i, (G i).eval (evalMap bwd_new z') = (G' i).eval z' := by
    intro z' hz' i
    have heq : (G i).eval (evalMap bwd_new z') = (G i).eval (evalMap P.bwd z') :=
      Formula.eval_eq_of_eq_on (fun v hv => by simp [evalMap, hbwd_S v.1 hv v.2]) (hG_uses i)
    rw [heq]
    exact hG_eval_bwd z' (validOn_mono (fun p hp => Or.inl (Or.inl hp)) hz') i
  have hd'_eval_fwd_new : ∀ z, ValidOn S_new z → ∀ i, (d' i).eval (evalMap fwd_new z) = (c i).eval z := by
    intro z hz i; cases hy : y.1 (D' i, i₀)
    · simp only [d', hy, ↓reduceIte, Formula.eval, evalMap, hfwd_D']
    · simp only [d', hy, Bool.true_eq_false, ↓reduceIte, Formula.eval, hG'_fwd_new z hz i,
        evalMap, hfwd_D']
      have himp := hc_imp_G z hz i
      cases hc : (c i).eval z <;> cases hg : (G i).eval z
      · rfl
      · rfl
      · exact absurd (himp hc) (by simp [hg])
      · rfl
  have hd_eval_bwd_new : ∀ z', ValidOn S'_new z' → ∀ i,
      (d i).eval (evalMap bwd_new z') = (d_img i).eval z' := by
    intro z' hz' i; cases hx : x.1 (D i, i₀)
    · simp only [d, hx, ↓reduceIte, Formula.eval, evalMap, hbwd_D]
    · simp only [d, hx, Bool.true_eq_false, ↓reduceIte, Formula.eval, hG_bwd_new z' hz' i,
        evalMap, hbwd_r, hbwd_D]
      have himp : (d_img i).eval z' = true → (G' i).eval z' = true ∧ z' (r'', i) = false := fun h => by
        simp only [d_img, Formula.eval, Bool.and_eq_true, Bool.not_eq_true'] at h
        exact ⟨hd'_imp_G' z' hz' i h.1, h.2⟩
      cases hdi : (d_img i).eval z' <;> cases hg : (G' i).eval z' <;> cases hr'' : z' (r'', i)
      · rfl
      · rfl
      · rfl
      · rfl
      · exact absurd (himp hdi).1 (by simp [hg])
      · exact absurd (himp hdi).1 (by simp [hg])
      · rfl
      · exact absurd (himp hdi).2 (by simp [hr''])
  let Q : PartialIso x y :=
    { S := S_new
      S' := S'_new
      downS := fun q hq p hp => by
        rcases hq with (hq | rfl) | ⟨i, rfl⟩
        · exact Or.inl (Or.inl (P.downS q hq p hp))
        · exact Or.inl (Or.inl (hr_par p hp))
        · exact Or.inl (directParent_bitRow (S := S₁) i₀
            (g := Formula.and (G i) (Formula.not (Formula.var (r, i))))
            ⟨Formula.uses_mono (fun v hv => Or.inl hv) (hG_uses i), Or.inr rfl⟩ _ p hp)
      downS' := fun q hq p hp => by
        rcases hq with (hq | ⟨i, rfl⟩) | rfl
        · exact Or.inl (Or.inl (P.downS' q hq p hp))
        · exact Or.inl (Or.inl (directParent_bitRow i₀ (hG'_uses i) _ p hp))
        · exact Or.inl (Row.directParent_ofFormulas hd'_uses _ p hp)
      fwd := fwd_new
      bwd := bwd_new
      fwd_uses := fun q hq j => by
        rcases hq with (hq | ⟨i, rfl⟩) | rfl
        · rw [hfwd_S' q hq j]
          exact Formula.uses_mono (fun v hv => Or.inl (Or.inl hv)) (P.fwd_uses q hq j)
        · rw [hfwd_D' i j]
          by_cases hj : j = i₀
          · simp only [hj, ↓reduceIte]
            cases hy : y.1 (D' i, i₀)
            · simp only [↓reduceIte]; exact hc_uses i
            · simp only [Bool.true_eq_false, ↓reduceIte, Formula.Uses]
              exact ⟨Formula.uses_mono (fun v hv => Or.inl (Or.inl hv)) (hG_uses i), hc_uses i⟩
          · simp [hj, Formula.Uses]
        · rw [hfwd_r'' j]; exact Or.inl (Or.inr rfl)
      bwd_uses := fun q hq j => by
        rcases hq with (hq | rfl) | ⟨i, rfl⟩
        · rw [hbwd_S q hq j]
          exact Formula.uses_mono (fun v hv => Or.inl (Or.inl hv)) (P.bwd_uses q hq j)
        · rw [hbwd_r j]; exact Or.inr rfl
        · rw [hbwd_D i j]
          by_cases hj : j = i₀
          · simp only [hj, ↓reduceIte]
            have hdi_u : (d_img i).Uses (fun v => v.1 ∈ S'_new) :=
              ⟨Formula.uses_mono (fun v hv => Or.inl hv) (hd'_uses i), Or.inr rfl⟩
            cases hx : x.1 (D i, i₀)
            · simp only [↓reduceIte]; exact hdi_u
            · simp only [Bool.true_eq_false, ↓reduceIte, Formula.Uses]
              exact ⟨⟨Formula.uses_mono (fun v hv => Or.inl (Or.inl hv)) (hG'_uses i),
                Or.inr rfl⟩, hdi_u⟩
          · simp [hj, Formula.Uses]
      fwd_valid := fun z hz => by
        have hzP : ValidOn P.S z := validOn_mono (fun p hp => Or.inl (Or.inl hp)) hz
        refine ⟨fun q hq j hj => ?_, fun q hq j₁ j₂ hj₁ hj₂ => ?_⟩
        · rcases hq with (hq | ⟨i, rfl⟩) | rfl
          · have heq : ∀ p ∈ P.S', ∀ k, evalMap fwd_new z (p, k) = evalMap P.fwd z (p, k) :=
              fun p hp k => by simp [evalMap, hfwd_S' p hp k]
            rw [heq q hq j] at hj
            rw [evalGate_eq_of_eq_on (P.downS' q hq) heq j]
            exact (P.fwd_valid z hzP).1 q hq j hj
          · by_cases hj0 : j = i₀
            · rcases hj0.symm with rfl
              rw [evalGate_bitRow_self, hG'_fwd_new z hz i]
              simp only [evalMap, hfwd_D', ↓reduceIte] at hj
              cases hy : y.1 (D' i, i₀)
              · simp only [hy, ↓reduceIte] at hj; exact hc_imp_G z hz i hj
              · simp only [hy, Bool.true_eq_false, ↓reduceIte, Formula.eval, Bool.and_eq_true] at hj
                exact hj.1
            · simp only [evalMap, hfwd_D', hj0, ↓reduceIte, Formula.eval] at hj; cases hj
          · rw [Row.evalGate_ofFormulas, hd'_eval_fwd_new z hz j]
            simp only [evalMap, hfwd_r'', Formula.eval] at hj
            simp [c, Formula.eval, hj]
        · rcases hq with (hq | ⟨i, rfl⟩) | rfl
          · have h1 : evalMap P.fwd z (q, j₁) = true := by simpa [evalMap, hfwd_S' q hq] using hj₁
            have h2 : evalMap P.fwd z (q, j₂) = true := by simpa [evalMap, hfwd_S' q hq] using hj₂
            exact (P.fwd_valid z hzP).2 q hq j₁ j₂ h1 h2
          · by_cases h1 : j₁ = i₀
            · by_cases h2 : j₂ = i₀
              · exact h1.trans h2.symm
              · simp only [evalMap, hfwd_D', h2, ↓reduceIte, Formula.eval] at hj₂; cases hj₂
            · simp only [evalMap, hfwd_D', h1, ↓reduceIte, Formula.eval] at hj₁; cases hj₁
          · simp only [evalMap, hfwd_r'', Formula.eval] at hj₁ hj₂
            exact hz.2 r (Or.inl (Or.inr rfl)) j₁ j₂ hj₁ hj₂
      bwd_valid := fun z' hz' => by
        have hz'P : ValidOn P.S' z' := validOn_mono (fun p hp => Or.inl (Or.inl hp)) hz'
        refine ⟨fun q hq j hj => ?_, fun q hq j₁ j₂ hj₁ hj₂ => ?_⟩
        · rcases hq with (hq | hqr) | ⟨i, rfl⟩
          · have heq : ∀ p ∈ P.S, ∀ k, evalMap bwd_new z' (p, k) = evalMap P.bwd z' (p, k) :=
              fun p hp k => by simp [evalMap, hbwd_S p hp k]
            rw [heq q hq j] at hj
            rw [evalGate_eq_of_eq_on (P.downS q hq) heq j]
            exact (P.bwd_valid z' hz'P).1 q hq j hj
          · rcases hqr.symm with rfl
            rw [← Row.eval_gateFormula, show r.gateFormula j = G j from rfl, hG_bwd_new z' hz' j]
            simp only [evalMap, hbwd_r, Formula.eval] at hj
            have hgate := hz'.1 r'' (Or.inr rfl) j hj
            rw [Row.evalGate_ofFormulas] at hgate
            exact hd'_imp_G' z' hz' j hgate
          · by_cases hj0 : j = i₀
            · rcases hj0.symm with rfl
              rw [evalGate_bitRow_self]
              simp only [Formula.eval, hG_bwd_new z' hz' i, evalMap, hbwd_r, Bool.and_eq_true,
                Bool.not_eq_true']
              simp only [evalMap, hbwd_D, ↓reduceIte] at hj
              cases hx : x.1 (D i, i₀)
              · simp only [hx, ↓reduceIte, d_img, Formula.eval, Bool.and_eq_true,
                  Bool.not_eq_true'] at hj
                exact ⟨hd'_imp_G' z' hz' i hj.1, hj.2⟩
              · simp only [hx, Bool.true_eq_false, ↓reduceIte, Formula.eval, Bool.and_eq_true,
                  Bool.not_eq_true'] at hj
                exact hj.1
            · simp only [evalMap, hbwd_D, hj0, ↓reduceIte, Formula.eval] at hj; cases hj
        · rcases hq with (hq | hqr) | ⟨i, rfl⟩
          · have h1 : evalMap P.bwd z' (q, j₁) = true := by simpa [evalMap, hbwd_S q hq] using hj₁
            have h2 : evalMap P.bwd z' (q, j₂) = true := by simpa [evalMap, hbwd_S q hq] using hj₂
            exact (P.bwd_valid z' hz'P).2 q hq j₁ j₂ h1 h2
          · rcases hqr.symm with rfl
            simp only [evalMap, hbwd_r, Formula.eval] at hj₁ hj₂
            exact hz'.2 r'' (Or.inr rfl) j₁ j₂ hj₁ hj₂
          · by_cases h1 : j₁ = i₀
            · by_cases h2 : j₂ = i₀
              · exact h1.trans h2.symm
              · simp only [evalMap, hbwd_D, h2, ↓reduceIte, Formula.eval] at hj₂; cases hj₂
            · simp only [evalMap, hbwd_D, h1, ↓reduceIte, Formula.eval] at hj₁; cases hj₁
      bwd_fwd := fun z hz q hq j => by
        have hzP : ValidOn P.S z := validOn_mono (fun p hp => Or.inl (Or.inl hp)) hz
        rcases hq with (hq | hqr) | ⟨i, rfl⟩
        · change (bwd_new (q, j)).eval (evalMap fwd_new z) = z (q, j)
          rw [hbwd_S q hq j]
          have heq : (P.bwd (q, j)).eval (evalMap fwd_new z) = (P.bwd (q, j)).eval (evalMap P.fwd z) :=
            Formula.eval_eq_of_eq_on (fun v hv => by simp [evalMap, hfwd_S' v.1 hv v.2])
              (P.bwd_uses q hq j)
          rw [heq]
          exact P.bwd_fwd z hzP q hq j
        · rcases hqr.symm with rfl
          simp [evalMap, hbwd_r, hfwd_r'', Formula.eval]
        · by_cases hj0 : j = i₀
          · rcases hj0.symm with rfl
            have hdimg : (d_img i).eval (evalMap fwd_new z) = (d i).eval z := by
              simp only [d_img, Formula.eval, hd'_eval_fwd_new z hz i, evalMap, hfwd_r'']
              simp only [c, Formula.eval]
              have himp := hd_imp_left z hz i
              cases hri : z (r, i) <;> cases hdi : (d i).eval z
              · rfl
              · rfl
              · rfl
              · exact absurd (himp hdi).2 (by simp [hri])
            change (bwd_new (D i, i₀)).eval (evalMap fwd_new z) = z (D i, i₀)
            rw [hbwd_D i i₀]
            simp only [↓reduceIte]
            cases hx : x.1 (D i, i₀)
            · simp only [↓reduceIte, hdimg, d, hx, Formula.eval]
            · simp only [Bool.true_eq_false, ↓reduceIte, Formula.eval, hG'_fwd_new z hz i,
                show evalMap fwd_new z (r'', i) = z (r, i) by simp [evalMap, hfwd_r'', Formula.eval],
                hdimg, d, hx]
              have hgate : z (D i, i₀) = true → (G i).eval z = true ∧ z (r, i) = false := fun h => by
                have hg := hz.1 (D i) (Or.inr ⟨i, rfl⟩) i₀ h
                rw [evalGate_bitRow_self] at hg
                simpa [Formula.eval, Bool.and_eq_true, Bool.not_eq_true'] using hg
              cases hzD : z (D i, i₀) <;> cases hG : (G i).eval z <;> cases hr : z (r, i)
              · rfl
              · rfl
              · rfl
              · rfl
              · exact absurd (hgate hzD).1 (by simp [hG])
              · exact absurd (hgate hzD).1 (by simp [hG])
              · rfl
              · exact absurd (hgate hzD).2 (by simp [hr])
          · simp only [evalMap, hbwd_D, hj0, ↓reduceIte, Formula.eval]
            cases h : z (D i, j)
            · rfl
            · have hg := hz.1 (D i) (Or.inr ⟨i, rfl⟩) j h
              rw [evalGate_bitRow_ne i₀ _ _ hj0] at hg; cases hg
      fwd_bwd := fun z' hz' q hq j => by
        have hz'P : ValidOn P.S' z' := validOn_mono (fun p hp => Or.inl (Or.inl hp)) hz'
        rcases hq with (hq | ⟨i, rfl⟩) | hqr
        · change (fwd_new (q, j)).eval (evalMap bwd_new z') = z' (q, j)
          rw [hfwd_S' q hq j]
          have heq : (P.fwd (q, j)).eval (evalMap bwd_new z') = (P.fwd (q, j)).eval (evalMap P.bwd z') :=
            Formula.eval_eq_of_eq_on (fun v hv => by simp [evalMap, hbwd_S v.1 hv v.2])
              (P.fwd_uses q hq j)
          rw [heq]
          exact P.fwd_bwd z' hz'P q hq j
        · by_cases hj0 : j = i₀
          · rcases hj0.symm with rfl
            have hc_eval : (c i).eval (evalMap bwd_new z') = (d' i).eval z' := by
              simp only [c, Formula.eval, evalMap, hbwd_r, hd_eval_bwd_new z' hz' i, d_img]
              have himp : z' (r'', i) = true → (d' i).eval z' = true := fun h => by
                have hg := hz'.1 r'' (Or.inr rfl) i h
                rwa [Row.evalGate_ofFormulas] at hg
              cases hr'' : z' (r'', i) <;> cases hdi : (d' i).eval z'
              · rfl
              · rfl
              · exact absurd (himp hr'') (by simp [hdi])
              · rfl
            change (fwd_new (D' i, i₀)).eval (evalMap bwd_new z') = z' (D' i, i₀)
            rw [hfwd_D' i i₀]
            simp only [↓reduceIte]
            cases hy : y.1 (D' i, i₀)
            · simp only [↓reduceIte, hc_eval, d', hy, Formula.eval]
            · simp only [Bool.true_eq_false, ↓reduceIte, Formula.eval, hG_bwd_new z' hz' i,
                hc_eval, d', hy]
              have hgate : z' (D' i, i₀) = true → (G' i).eval z' = true := fun h => by
                have hg := hz'.1 (D' i) (Or.inl (Or.inr ⟨i, rfl⟩)) i₀ h
                rwa [evalGate_bitRow_self] at hg
              cases hzD : z' (D' i, i₀) <;> cases hG : (G' i).eval z'
              · rfl
              · rfl
              · exact absurd (hgate hzD) (by simp [hG])
              · rfl
          · simp only [evalMap, hfwd_D', hj0, ↓reduceIte, Formula.eval]
            cases h : z' (D' i, j)
            · rfl
            · have hg := hz'.1 (D' i) (Or.inl (Or.inr ⟨i, rfl⟩)) j h
              rw [evalGate_bitRow_ne i₀ _ _ hj0] at hg; cases hg
        · rcases hqr.symm with rfl
          simp [evalMap, hfwd_r'', hbwd_r, Formula.eval]
      fwd_xy := fun q hq j => by
        rcases hq with (hq | ⟨i, rfl⟩) | hqr
        · simp only [evalMap, hfwd_S' q hq j]; exact P.fwd_xy q hq j
        · by_cases hj0 : j = i₀
          · rcases hj0.symm with rfl
            have hcx : (c i).eval x.1 = false := by
              simp only [c, Formula.eval, hx_miss i, Bool.false_or]
              cases hx : x.1 (D i, i₀) <;> simp [d, hx, Formula.eval]
            change (fwd_new (D' i, i₀)).eval x.1 = y.1 (D' i, i₀)
            rw [hfwd_D' i i₀]; simp only [↓reduceIte]
            cases hy : y.1 (D' i, i₀)
            · simp [hcx]
            · have hG'y : (G' i).eval y.1 = true := by
                have hg := y.2.1 (D' i) trivial i₀ hy
                rwa [evalGate_bitRow_self] at hg
              have hGx : (G i).eval x.1 = true := by
                have h1 := hG'_eval_fwd x.1 (validOn_mono (subset_univ P.S) x.2) i
                have h2 : (G' i).eval (evalMap P.fwd x.1) = (G' i).eval y.1 :=
                  Formula.eval_eq_of_eq_on (fun v hv => P.fwd_xy v.1 hv v.2) (hG'_uses i)
                rw [← h1, h2, hG'y]
              simp [Formula.eval, hGx, hcx]
          · simp only [evalMap, hfwd_D', hj0, ↓reduceIte, Formula.eval]
            cases hy : y.1 (D' i, j)
            · rfl
            · have hg := y.2.1 (D' i) trivial j hy
              rw [evalGate_bitRow_ne i₀ _ _ hj0] at hg; cases hg
        · rcases hqr.symm with rfl
          simp only [evalMap, hfwd_r'', Formula.eval, hx_miss j]
          cases hy : y.1 (r'', j)
          · rfl
          · have hg := y.2.1 r'' trivial j hy
            rw [Row.evalGate_ofFormulas] at hg
            cases hyD : y.1 (D' j, i₀) <;> simp [d', hyD, Formula.eval] at hg }
  refine ⟨Q, ⟨fun p hp => Or.inl (Or.inl hp), fun p hp => Or.inl (Or.inl hp),
      fun p hp j => hfwd_S' p hp j, fun p hp j => hbwd_S p hp j⟩, Or.inl (Or.inr rfl), ?_, ?_⟩
  · have hsub : (Q.S \ P.S : Set (Row κ (Mask κ))) ⊆ {r} ∪ Set.range D := by
      rintro q ⟨(hq | rfl) | hq, hnot⟩
      · exact absurd hq hnot
      · exact Or.inl rfl
      · exact Or.inr hq
    calc Cardinal.mk (Q.S \ P.S : Set (Row κ (Mask κ)))
        ≤ Cardinal.mk ({r} ∪ Set.range D : Set (Row κ (Mask κ))) := Cardinal.mk_le_mk_of_subset hsub
      _ ≤ 1 + Cardinal.mk (Set.range D) := by simpa using Cardinal.mk_union_le {r} (Set.range D)
      _ ≤ 1 + Cardinal.mk κ := add_le_add le_rfl Cardinal.mk_range_le
      _ = Cardinal.mk κ := by rw [add_comm, Cardinal.add_one_eq hκ]
  · have hsub : (Q.S' \ P.S' : Set (Row κ (Mask κ))) ⊆ Set.range D' ∪ {r''} := by
      rintro q ⟨(hq | hq) | rfl, hnot⟩
      · exact absurd hq hnot
      · exact Or.inl hq
      · exact Or.inr rfl
    calc Cardinal.mk (Q.S' \ P.S' : Set (Row κ (Mask κ)))
        ≤ Cardinal.mk (Set.range D' ∪ {r''} : Set (Row κ (Mask κ))) := Cardinal.mk_le_mk_of_subset hsub
      _ ≤ Cardinal.mk (Set.range D') + 1 := by simpa using Cardinal.mk_union_le (Set.range D') {r''}
      _ ≤ Cardinal.mk κ + 1 := add_le_add Cardinal.mk_range_le le_rfl
      _ = Cardinal.mk κ := Cardinal.add_one_eq hκ

/-- Case 2 of single-row extension: `x` hits `r` at some column `i₁`. -/
lemma extendOneRow_hit (hκ : ℵ₀ ≤ Cardinal.mk κ) (i₀ : κ)
    (P : PartialIso x y)
    (hS' : Cardinal.mk P.S' < Cardinal.mk (Mask κ))
    {r : Row κ (Mask κ)} (hr_not : r ∉ P.S)
    (hr_par : ∀ p, r.DirectParent p → p ∈ P.S)
    {i₁ : κ} (hx_hit : x.1 (r, i₁) = true) :
    ∃ Q : PartialIso x y,
      LE P Q ∧ r ∈ Q.S ∧
      Cardinal.mk (Q.S \ P.S : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ ∧
      Cardinal.mk (Q.S' \ P.S' : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ := by
  classical
  have hx_ne : ∀ i, i ≠ i₁ → x.1 (r, i) = false := fun i hi => by
    cases h : x.1 (r, i)
    · rfl
    · exact absurd (x.2.2 r trivial i i₁ h hx_hit) hi
  let G : κ → Formula (Var κ) := fun i => r.gateFormula i
  let G' : κ → Formula (Var κ) := fun i => (G i).subst P.bwd
  have hG_uses : ∀ i, (G i).Uses (fun v => v.1 ∈ P.S) := fun i => Row.uses_gateFormula hr_par i
  have hG'_uses : ∀ i, (G' i).Uses (fun v => v.1 ∈ P.S') := fun i =>
    Formula.uses_subst (fun v hv => P.bwd_uses v.1 hv v.2) (hG_uses i)
  have hG'_eval_fwd : ∀ z, ValidOn P.S z → ∀ i, (G' i).eval (evalMap P.fwd z) = (G i).eval z := by
    intro z hz i; rw [Formula.eval_subst]
    exact Formula.eval_eq_of_eq_on (fun v hv => P.bwd_fwd z hz v.1 hv v.2) (hG_uses i)
  have hG_eval_bwd : ∀ z', ValidOn P.S' z' → ∀ i, (G i).eval (evalMap P.bwd z') = (G' i).eval z' :=
    fun z' _ i => (Formula.eval_subst P.bwd z' (G i)).symm
  rcases exists_fresh_copy hS' with ⟨m₁, hm₁_fresh⟩
  let B' : Row κ (Mask κ) := bitRow i₀ (G' i₁) m₁
  have hB'_not : B' ∉ P.S' := fun hmem => hm₁_fresh B' hmem (copy_bitRow _ _ _)
  let S'₁ : Set (Row κ (Mask κ)) := P.S' ∪ {B'}
  have hS'₁_lt : Cardinal.mk S'₁ < Cardinal.mk (Mask κ) := mk_union_singleton_lt hκ hS' B'
  let e' : Formula (Var κ) :=
    if y.1 (B', i₀) = false then Formula.var (B', i₀)
    else Formula.and (G' i₁) (Formula.not (Formula.var (B', i₀)))
  let c' : Formula (Var κ) := Formula.and (G' i₁) (Formula.not e')
  have he'_uses : e'.Uses (fun v => v.1 ∈ S'₁) := by
    cases hy : y.1 (B', i₀)
    · simp only [e', hy, ↓reduceIte, Formula.Uses]; exact Or.inr rfl
    · simp only [e', hy, Bool.true_eq_false, ↓reduceIte, Formula.Uses]
      exact ⟨Formula.uses_mono (fun v hv => Or.inl hv) (hG'_uses i₁), Or.inr rfl⟩
  have hc'_uses : c'.Uses (fun v => v.1 ∈ S'₁) :=
    ⟨Formula.uses_mono (fun v hv => Or.inl hv) (hG'_uses i₁), he'_uses⟩
  rcases exists_fresh_copy hS'₁_lt with ⟨m₂, hm₂_fresh⟩
  let H' : κ → Formula (Var κ) := fun i =>
    if i = i₁ then Formula.bot else Formula.and (G' i) (Formula.not c')
  have hH'_uses : ∀ i, (H' i).Uses (fun v => v.1 ∈ S'₁) := fun i => by
    by_cases hi : i = i₁
    · simp [H', hi, Formula.Uses]
    · simp only [H', hi, ↓reduceIte, Formula.Uses]
      exact ⟨Formula.uses_mono (fun v hv => Or.inl hv) (hG'_uses i), hc'_uses⟩
  let r'' : Row κ (Mask κ) := Row.ofFormulas H' m₂
  have hr''_not : r'' ∉ S'₁ := fun hmem => hm₂_fresh r'' hmem (Row.copy_ofFormulas _ _)
  have hr''_not_S' : r'' ∉ P.S' := fun h => hr''_not (Or.inl h)
  have hr''_ne_B' : r'' ≠ B' := fun h => hr''_not (Or.inr h)
  let S'_new : Set (Row κ (Mask κ)) := S'₁ ∪ {r''}
  let S_new : Set (Row κ (Mask κ)) := P.S ∪ {r}
  let fwd_new : Var κ → Formula (Var κ) := fun v =>
    if v.1 ∈ P.S' then P.fwd v
    else if v.1 = B' then
      if v.2 = i₀ then
        if y.1 (B', i₀) = false then Formula.and (G i₁) (Formula.not (Formula.var (r, i₁)))
        else Formula.var (r, i₁)
      else Formula.bot
    else if v.1 = r'' then
      if v.2 = i₁ then Formula.bot else Formula.var (r, v.2)
    else Formula.bot
  let bwd_new : Var κ → Formula (Var κ) := fun v =>
    if v.1 ∈ P.S then P.bwd v
    else if v.1 = r then
      if v.2 = i₁ then c' else Formula.var (r'', v.2)
    else Formula.bot
  have hfwd_S' : ∀ p ∈ P.S', ∀ j, fwd_new (p, j) = P.fwd (p, j) := fun p hp j => by
    simp [fwd_new, hp]
  have hfwd_B' : ∀ j, fwd_new (B', j) =
      if j = i₀ then
        if y.1 (B', i₀) = false then Formula.and (G i₁) (Formula.not (Formula.var (r, i₁)))
        else Formula.var (r, i₁)
      else Formula.bot := fun j => by simp [fwd_new, hB'_not]
  have hfwd_r'' : ∀ j, fwd_new (r'', j) = if j = i₁ then Formula.bot else Formula.var (r, j) :=
    fun j => by simp [fwd_new, hr''_not_S', hr''_ne_B']
  have hbwd_S : ∀ p ∈ P.S, ∀ j, bwd_new (p, j) = P.bwd (p, j) := fun p hp j => by
    simp [bwd_new, hp]
  have hbwd_r : ∀ j, bwd_new (r, j) = if j = i₁ then c' else Formula.var (r'', j) := fun j => by
    simp [bwd_new, hr_not]
  have hG'_fwd_new : ∀ z, ValidOn S_new z → ∀ i, (G' i).eval (evalMap fwd_new z) = (G i).eval z := by
    intro z hz i
    have heq : (G' i).eval (evalMap fwd_new z) = (G' i).eval (evalMap P.fwd z) :=
      Formula.eval_eq_of_eq_on (fun v hv => by simp [evalMap, hfwd_S' v.1 hv v.2]) (hG'_uses i)
    rw [heq]
    exact hG'_eval_fwd z (validOn_mono (fun p hp => Or.inl hp) hz) i
  have hG_bwd_new : ∀ z', ValidOn S'_new z' → ∀ i, (G i).eval (evalMap bwd_new z') = (G' i).eval z' := by
    intro z' hz' i
    have heq : (G i).eval (evalMap bwd_new z') = (G i).eval (evalMap P.bwd z') :=
      Formula.eval_eq_of_eq_on (fun v hv => by simp [evalMap, hbwd_S v.1 hv v.2]) (hG_uses i)
    rw [heq]
    exact hG_eval_bwd z' (validOn_mono (fun p hp => Or.inl (Or.inl hp)) hz') i
  have hc'_eval_fwd_new : ∀ z, ValidOn S_new z → c'.eval (evalMap fwd_new z) = z (r, i₁) := by
    intro z hz
    have hgate : z (r, i₁) = true → (G i₁).eval z = true := fun h => by
      have hg := hz.1 r (Or.inr rfl) i₁ h
      simpa [G, Row.eval_gateFormula] using hg
    cases hy : y.1 (B', i₀)
    · simp only [c', e', hy, ↓reduceIte, Formula.eval, hG'_fwd_new z hz i₁, evalMap, hfwd_B']
      cases hr1 : z (r, i₁) <;> cases hG : (G i₁).eval z
      · rfl
      · rfl
      · exact absurd (hgate hr1) (by simp [hG])
      · rfl
    · simp only [c', e', hy, Bool.true_eq_false, ↓reduceIte, Formula.eval, hG'_fwd_new z hz i₁,
        evalMap, hfwd_B']
      cases hr1 : z (r, i₁) <;> cases hG : (G i₁).eval z
      · rfl
      · rfl
      · exact absurd (hgate hr1) (by simp [hG])
      · rfl
  let Q : PartialIso x y :=
    { S := S_new
      S' := S'_new
      downS := fun q hq p hp => by
        rcases hq with hq | rfl
        · exact Or.inl (P.downS q hq p hp)
        · exact Or.inl (hr_par p hp)
      downS' := fun q hq p hp => by
        rcases hq with (hq | rfl) | rfl
        · exact Or.inl (Or.inl (P.downS' q hq p hp))
        · exact Or.inl (Or.inl (directParent_bitRow i₀ (hG'_uses i₁) _ p hp))
        · exact Or.inl (Row.directParent_ofFormulas hH'_uses _ p hp)
      fwd := fwd_new
      bwd := bwd_new
      fwd_uses := fun q hq j => by
        rcases hq with (hq | rfl) | rfl
        · rw [hfwd_S' q hq j]; exact Formula.uses_mono (fun v hv => Or.inl hv) (P.fwd_uses q hq j)
        · rw [hfwd_B' j]
          by_cases hj : j = i₀
          · simp only [hj, ↓reduceIte]
            cases hy : y.1 (B', i₀)
            · simp only [↓reduceIte, Formula.Uses]
              exact ⟨Formula.uses_mono (fun v hv => Or.inl hv) (hG_uses i₁), Or.inr rfl⟩
            · simp only [Bool.true_eq_false, ↓reduceIte, Formula.Uses]; exact Or.inr rfl
          · simp [hj, Formula.Uses]
        · rw [hfwd_r'' j]
          by_cases hj : j = i₁
          · simp [hj, Formula.Uses]
          · simp only [hj, ↓reduceIte, Formula.Uses]; exact Or.inr rfl
      bwd_uses := fun q hq j => by
        rcases hq with hq | rfl
        · rw [hbwd_S q hq j]
          exact Formula.uses_mono (fun v hv => Or.inl (Or.inl hv)) (P.bwd_uses q hq j)
        · rw [hbwd_r j]
          by_cases hj : j = i₁
          · simp only [hj, ↓reduceIte]; exact Formula.uses_mono (fun v hv => Or.inl hv) hc'_uses
          · simp only [hj, ↓reduceIte, Formula.Uses]; exact Or.inr rfl
      fwd_valid := fun z hz => by
        have hzP : ValidOn P.S z := validOn_mono (fun p hp => Or.inl hp) hz
        refine ⟨fun q hq j hj => ?_, fun q hq j₁ j₂ hj₁ hj₂ => ?_⟩
        · rcases hq with (hq | rfl) | rfl
          · have heq : ∀ p ∈ P.S', ∀ k, evalMap fwd_new z (p, k) = evalMap P.fwd z (p, k) :=
              fun p hp k => by simp [evalMap, hfwd_S' p hp k]
            rw [heq q hq j] at hj
            rw [evalGate_eq_of_eq_on (P.downS' q hq) heq j]
            exact (P.fwd_valid z hzP).1 q hq j hj
          · by_cases hj0 : j = i₀
            · rcases hj0.symm with rfl
              rw [evalGate_bitRow_self, hG'_fwd_new z hz i₁]
              simp only [evalMap, hfwd_B', ↓reduceIte] at hj
              cases hy : y.1 (B', i₀)
              · simp only [hy, ↓reduceIte, Formula.eval, Bool.and_eq_true] at hj; exact hj.1
              · simp only [hy, Bool.true_eq_false, ↓reduceIte, Formula.eval] at hj
                have hg := hz.1 r (Or.inr rfl) i₁ hj
                simpa [G, Row.eval_gateFormula] using hg
            · simp only [evalMap, hfwd_B', hj0, ↓reduceIte, Formula.eval] at hj; cases hj
          · rw [Row.evalGate_ofFormulas]
            by_cases hj1 : j = i₁
            · simp only [evalMap, hfwd_r'', hj1, ↓reduceIte, Formula.eval] at hj; cases hj
            · simp only [evalMap, hfwd_r'', hj1, ↓reduceIte, Formula.eval] at hj
              have hg := hz.1 r (Or.inr rfl) j hj
              have hr1 : z (r, i₁) = false := by
                cases h1 : z (r, i₁)
                · rfl
                · exact absurd (hz.2 r (Or.inr rfl) j i₁ hj h1) hj1
              simp only [H', hj1, ↓reduceIte, Formula.eval, hG'_fwd_new z hz j,
                hc'_eval_fwd_new z hz, hr1, Bool.not_false, Bool.and_true]
              simpa [G, Row.eval_gateFormula] using hg
        · rcases hq with (hq | rfl) | rfl
          · have h1 : evalMap P.fwd z (q, j₁) = true := by simpa [evalMap, hfwd_S' q hq] using hj₁
            have h2 : evalMap P.fwd z (q, j₂) = true := by simpa [evalMap, hfwd_S' q hq] using hj₂
            exact (P.fwd_valid z hzP).2 q hq j₁ j₂ h1 h2
          · by_cases h1 : j₁ = i₀
            · by_cases h2 : j₂ = i₀
              · exact h1.trans h2.symm
              · simp only [evalMap, hfwd_B', h2, ↓reduceIte, Formula.eval] at hj₂; cases hj₂
            · simp only [evalMap, hfwd_B', h1, ↓reduceIte, Formula.eval] at hj₁; cases hj₁
          · by_cases h1 : j₁ = i₁
            · simp only [evalMap, hfwd_r'', h1, ↓reduceIte, Formula.eval] at hj₁; cases hj₁
            · by_cases h2 : j₂ = i₁
              · simp only [evalMap, hfwd_r'', h2, ↓reduceIte, Formula.eval] at hj₂; cases hj₂
              · simp only [evalMap, hfwd_r'', h1, h2, ↓reduceIte, Formula.eval] at hj₁ hj₂
                exact hz.2 r (Or.inr rfl) j₁ j₂ hj₁ hj₂
      bwd_valid := fun z' hz' => by
        have hz'P : ValidOn P.S' z' := validOn_mono (fun p hp => Or.inl (Or.inl hp)) hz'
        refine ⟨fun q hq j hj => ?_, fun q hq j₁ j₂ hj₁ hj₂ => ?_⟩
        · rcases hq with hq | hqr
          · have heq : ∀ p ∈ P.S, ∀ k, evalMap bwd_new z' (p, k) = evalMap P.bwd z' (p, k) :=
              fun p hp k => by simp [evalMap, hbwd_S p hp k]
            rw [heq q hq j] at hj
            rw [evalGate_eq_of_eq_on (P.downS q hq) heq j]
            exact (P.bwd_valid z' hz'P).1 q hq j hj
          · rcases hqr.symm with rfl
            rw [← Row.eval_gateFormula, show r.gateFormula j = G j from rfl, hG_bwd_new z' hz' j]
            by_cases hj1 : j = i₁
            · rcases hj1.symm with rfl
              simp only [evalMap, hbwd_r, ↓reduceIte, c', Formula.eval, Bool.and_eq_true] at hj
              exact hj.1
            · simp only [evalMap, hbwd_r, hj1, ↓reduceIte, Formula.eval] at hj
              have hg := hz'.1 r'' (Or.inr rfl) j hj
              rw [Row.evalGate_ofFormulas] at hg
              simp only [H', hj1, ↓reduceIte, Formula.eval, Bool.and_eq_true] at hg
              exact hg.1
        · rcases hq with hq | hqr
          · have h1 : evalMap P.bwd z' (q, j₁) = true := by simpa [evalMap, hbwd_S q hq] using hj₁
            have h2 : evalMap P.bwd z' (q, j₂) = true := by simpa [evalMap, hbwd_S q hq] using hj₂
            exact (P.bwd_valid z' hz'P).2 q hq j₁ j₂ h1 h2
          · rcases hqr.symm with rfl
            by_cases h1 : j₁ = i₁
            · by_cases h2 : j₂ = i₁
              · exact h1.trans h2.symm
              · rcases h1.symm with rfl
                simp only [evalMap, hbwd_r, ↓reduceIte, h2, Formula.eval] at hj₁ hj₂
                have hg := hz'.1 r'' (Or.inr rfl) j₂ hj₂
                rw [Row.evalGate_ofFormulas] at hg
                simp only [H', h2, ↓reduceIte, Formula.eval, hj₁, Bool.not_true, Bool.and_false] at hg
                cases hg
            · by_cases h2 : j₂ = i₁
              · rcases h2.symm with rfl
                simp only [evalMap, hbwd_r, ↓reduceIte, h1, Formula.eval] at hj₁ hj₂
                have hg := hz'.1 r'' (Or.inr rfl) j₁ hj₁
                rw [Row.evalGate_ofFormulas] at hg
                simp only [H', h1, ↓reduceIte, Formula.eval, hj₂, Bool.not_true, Bool.and_false] at hg
                cases hg
              · simp only [evalMap, hbwd_r, h1, h2, ↓reduceIte, Formula.eval] at hj₁ hj₂
                exact hz'.2 r'' (Or.inr rfl) j₁ j₂ hj₁ hj₂
      bwd_fwd := fun z hz q hq j => by
        have hzP : ValidOn P.S z := validOn_mono (fun p hp => Or.inl hp) hz
        rcases hq with hq | hqr
        · change (bwd_new (q, j)).eval (evalMap fwd_new z) = z (q, j)
          rw [hbwd_S q hq j]
          have heq : (P.bwd (q, j)).eval (evalMap fwd_new z) = (P.bwd (q, j)).eval (evalMap P.fwd z) :=
            Formula.eval_eq_of_eq_on (fun v hv => by simp [evalMap, hfwd_S' v.1 hv v.2])
              (P.bwd_uses q hq j)
          rw [heq]
          exact P.bwd_fwd z hzP q hq j
        · rcases hqr.symm with rfl
          change (bwd_new (r, j)).eval (evalMap fwd_new z) = z (r, j)
          rw [hbwd_r j]
          by_cases hj1 : j = i₁
          · rcases hj1.symm with rfl; simp only [↓reduceIte]; exact hc'_eval_fwd_new z hz
          · simp [hj1, Formula.eval, evalMap, hfwd_r'']
      fwd_bwd := fun z' hz' q hq j => by
        have hz'P : ValidOn P.S' z' := validOn_mono (fun p hp => Or.inl (Or.inl hp)) hz'
        rcases hq with (hq | hqB) | hqr
        · change (fwd_new (q, j)).eval (evalMap bwd_new z') = z' (q, j)
          rw [hfwd_S' q hq j]
          have heq : (P.fwd (q, j)).eval (evalMap bwd_new z') = (P.fwd (q, j)).eval (evalMap P.bwd z') :=
            Formula.eval_eq_of_eq_on (fun v hv => by simp [evalMap, hbwd_S v.1 hv v.2])
              (P.fwd_uses q hq j)
          rw [heq]
          exact P.fwd_bwd z' hz'P q hq j
        · rcases hqB.symm with rfl
          by_cases hj0 : j = i₀
          · rcases hj0.symm with rfl
            have hgate : z' (B', i₀) = true → (G' i₁).eval z' = true := fun h => by
              have hg := hz'.1 B' (Or.inl (Or.inr rfl)) i₀ h
              rwa [evalGate_bitRow_self] at hg
            change (fwd_new (B', i₀)).eval (evalMap bwd_new z') = z' (B', i₀)
            rw [hfwd_B' i₀]; simp only [↓reduceIte]
            cases hy : y.1 (B', i₀)
            · simp only [↓reduceIte, Formula.eval, hG_bwd_new z' hz' i₁,
                show evalMap bwd_new z' (r, i₁) = c'.eval z' by simp [evalMap, hbwd_r],
                c', e', hy]
              cases hB : z' (B', i₀) <;> cases hG : (G' i₁).eval z'
              · rfl
              · rfl
              · exact absurd (hgate hB) (by simp [hG])
              · rfl
            · simp only [Bool.true_eq_false, ↓reduceIte, Formula.eval,
                show evalMap bwd_new z' (r, i₁) = c'.eval z' by simp [evalMap, hbwd_r],
                c', e', hy]
              cases hB : z' (B', i₀) <;> cases hG : (G' i₁).eval z'
              · rfl
              · rfl
              · exact absurd (hgate hB) (by simp [hG])
              · rfl
          · simp only [evalMap, hfwd_B', hj0, ↓reduceIte, Formula.eval]
            cases h : z' (B', j)
            · rfl
            · have hg := hz'.1 B' (Or.inl (Or.inr rfl)) j h
              rw [evalGate_bitRow_ne i₀ _ _ hj0] at hg; cases hg
        · rcases hqr.symm with rfl
          by_cases hj1 : j = i₁
          · rcases hj1.symm with rfl
            simp only [evalMap, hfwd_r'', ↓reduceIte, Formula.eval]
            cases h : z' (r'', i₁)
            · rfl
            · have hg := hz'.1 r'' (Or.inr rfl) i₁ h
              rw [Row.evalGate_ofFormulas] at hg
              simp [H', Formula.eval] at hg
          · simp [evalMap, hfwd_r'', hbwd_r, hj1, Formula.eval]
      fwd_xy := fun q hq j => by
        rcases hq with (hq | hqB) | hqr
        · simp only [evalMap, hfwd_S' q hq j]; exact P.fwd_xy q hq j
        · rcases hqB.symm with rfl
          by_cases hj0 : j = i₀
          · rcases hj0.symm with rfl
            change (fwd_new (B', i₀)).eval x.1 = y.1 (B', i₀)
            rw [hfwd_B' i₀]; simp only [↓reduceIte]
            cases hy : y.1 (B', i₀) <;> simp [Formula.eval, hx_hit]
          · simp only [evalMap, hfwd_B', hj0, ↓reduceIte, Formula.eval]
            cases hy : y.1 (B', j)
            · rfl
            · have hg := y.2.1 B' trivial j hy
              rw [evalGate_bitRow_ne i₀ _ _ hj0] at hg; cases hg
        · rcases hqr.symm with rfl
          by_cases hj1 : j = i₁
          · rcases hj1.symm with rfl
            simp only [evalMap, hfwd_r'', ↓reduceIte, Formula.eval]
            cases hy : y.1 (r'', i₁)
            · rfl
            · have hg := y.2.1 r'' trivial i₁ hy
              rw [Row.evalGate_ofFormulas] at hg
              simp [H', Formula.eval] at hg
          · simp only [evalMap, hfwd_r'', hj1, ↓reduceIte, Formula.eval, hx_ne j hj1]
            cases hy : y.1 (r'', j)
            · rfl
            · have hg := y.2.1 r'' trivial j hy
              rw [Row.evalGate_ofFormulas] at hg
              have hG'y : (G' i₁).eval y.1 = true := by
                have hGx : (G i₁).eval x.1 = true := by
                  have hgx := x.2.1 r trivial i₁ hx_hit
                  simpa [G, Row.eval_gateFormula] using hgx
                have h1 := hG'_eval_fwd x.1 (validOn_mono (subset_univ P.S) x.2) i₁
                have h2 : (G' i₁).eval (evalMap P.fwd x.1) = (G' i₁).eval y.1 :=
                  Formula.eval_eq_of_eq_on (fun v hv => P.fwd_xy v.1 hv v.2) (hG'_uses i₁)
                rw [← h2, h1, hGx]
              have hc'y : c'.eval y.1 = true := by
                cases hyB : y.1 (B', i₀) <;> simp [c', e', hyB, Formula.eval, hG'y]
              simp [H', hj1, Formula.eval, hc'y] at hg }
  refine ⟨Q, ⟨fun p hp => Or.inl hp, fun p hp => Or.inl (Or.inl hp),
      fun p hp j => hfwd_S' p hp j, fun p hp j => hbwd_S p hp j⟩, Or.inr rfl, ?_, ?_⟩
  · have hsub : (Q.S \ P.S : Set (Row κ (Mask κ))) ⊆ {r} := by
      rintro q ⟨hq | rfl, hnot⟩
      · exact absurd hq hnot
      · rfl
    exact ((Cardinal.mk_le_mk_of_subset hsub).trans (by simp)).trans (Cardinal.one_le_aleph0.trans hκ)
  · have hsub : (Q.S' \ P.S' : Set (Row κ (Mask κ))) ⊆ {B'} ∪ {r''} := by
      rintro q ⟨(hq | rfl) | rfl, hnot⟩
      · exact absurd hq hnot
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h2 : (1 : Cardinal.{0}) + 1 ≤ ℵ₀ := by
      rw [one_add_one_eq_two]
      exact (Cardinal.natCast_lt_aleph0 (n := 2)).le
    exact ((Cardinal.mk_le_mk_of_subset hsub).trans (by simpa using Cardinal.mk_union_le {B'} {r''})).trans
      (h2.trans hκ)

lemma extendOneRow (hκ : ℵ₀ ≤ Cardinal.mk κ) (i₀ : κ)
    (P : PartialIso x y)
    (hS : Cardinal.mk P.S < Cardinal.mk (Mask κ))
    (hS' : Cardinal.mk P.S' < Cardinal.mk (Mask κ))
    {r : Row κ (Mask κ)} (hr_par : ∀ p, r.DirectParent p → p ∈ P.S) :
    ∃ Q : PartialIso x y,
      LE P Q ∧ r ∈ Q.S ∧
      Cardinal.mk (Q.S \ P.S : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ ∧
      Cardinal.mk (Q.S' \ P.S' : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ := by
  by_cases hmem : r ∈ P.S
  · exact ⟨P, le_refl P, hmem, by simp, by simp⟩
  · by_cases hhit : ∃ i₁, x.1 (r, i₁) = true
    · rcases hhit with ⟨i₁, hi₁⟩
      exact extendOneRow_hit hκ i₀ P hS' hmem hr_par hi₁
    · push Not at hhit
      exact extendOneRow_miss hκ i₀ P hS hS' hmem hr_par (fun i => Bool.eq_false_iff.mpr (hhit i))

/-- Generic well-founded chain builder for `PartialIso` with uniform increment bound `≤ |κ|`. -/
lemma chainRec (hκ : ℵ₀ ≤ Cardinal.mk κ) {α : Type} [LinearOrder α] [WellFoundedLT α]
    (hα : ∀ a : α, Cardinal.mk { b : α | b < a } < Cardinal.mk (Mask κ))
    (P₀ : PartialIso x y)
    (hS₀ : Cardinal.mk P₀.S < Cardinal.mk (Mask κ))
    (hS'₀ : Cardinal.mk P₀.S' < Cardinal.mk (Mask κ))
    (PropAt : α → PartialIso x y → Prop)
    (step : ∀ (a : α) (P : PartialIso x y),
      Cardinal.mk P.S < Cardinal.mk (Mask κ) →
      Cardinal.mk P.S' < Cardinal.mk (Mask κ) →
      ∃ Q : PartialIso x y,
        LE P Q ∧ PropAt a Q ∧
        Cardinal.mk (Q.S \ P.S : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ ∧
        Cardinal.mk (Q.S' \ P.S' : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ) :
    ∃ (P : α → PartialIso x y) (hmono : ∀ a b, a ≤ b → LE (P a) (P b)),
      (∀ a, LE P₀ (P a)) ∧
      (∀ a, PropAt a (P a)) ∧
      Cardinal.mk ((chainUnion P hmono).S \ P₀.S : Set (Row κ (Mask κ))) ≤
        Cardinal.mk α * Cardinal.mk κ ∧
      Cardinal.mk ((chainUnion P hmono).S' \ P₀.S' : Set (Row κ (Mask κ))) ≤
        Cardinal.mk α * Cardinal.mk κ := by
  classical
  let nextPair (a : α) (prev : (b : α) → b < a → PartialIso x y × PartialIso x y) :
      PartialIso x y × PartialIso x y :=
    if hmono_prev :
        (∀ b hb, LE P₀ (prev b hb).1 ∧ LE (prev b hb).1 (prev b hb).2) ∧
        (∀ b hb c hc, b < c → LE (prev b hb).2 (prev c hc).1) ∧
        (∀ b hb,
          Cardinal.mk ((prev b hb).2.S \ (prev b hb).1.S : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ ∧
          Cardinal.mk ((prev b hb).2.S' \ (prev b hb).1.S' : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ) ∧
        (∀ b hb, (prev b hb).1.S ⊆ P₀.S ∪ ⋃ c : { c : α // c < b },
            ((prev c.1 (c.2.trans hb)).2.S \ (prev c.1 (c.2.trans hb)).1.S)) ∧
        (∀ b hb, (prev b hb).1.S' ⊆ P₀.S' ∪ ⋃ c : { c : α // c < b },
            ((prev c.1 (c.2.trans hb)).2.S' \ (prev c.1 (c.2.trans hb)).1.S')) then
      let chain : WithBot { b : α // b < a } → PartialIso x y
        | ⊥ => P₀
        | (b : { b : α // b < a }) => (prev b.1 b.2).2
      have hchain_mono : ∀ u v : WithBot { b : α // b < a }, u ≤ v → LE (chain u) (chain v) := by
        intro u v huv
        cases u with
        | bot =>
            cases v with
            | bot => exact le_refl P₀
            | coe c => exact le_trans (hmono_prev.1 c.1 c.2).1 (hmono_prev.1 c.1 c.2).2
        | coe b =>
            cases v with
            | bot => exact absurd huv (by simp)
            | coe c =>
                have hbc : b ≤ c := WithBot.coe_le_coe.mp huv
                rcases lt_or_eq_of_le (show b.1 ≤ c.1 from hbc) with hlt | heq
                · exact le_trans (hmono_prev.2.1 b.1 b.2 c.1 c.2 hlt) (hmono_prev.1 c.1 c.2).2
                · have : b = c := Subtype.ext heq; subst this; exact le_refl _
      let Q : PartialIso x y := chainUnion chain hchain_mono
      have hQS_sub : Q.S ⊆ P₀.S ∪ ⋃ b : { b : α // b < a },
          ((prev b.1 b.2).2.S \ (prev b.1 b.2).1.S) := by
        intro r hr
        by_cases hr0 : r ∈ P₀.S
        · exact Or.inl hr0
        · refine Or.inr ?_
          have hr' : r ∈ (⋃ b : { b : α // b < a }, (prev b.1 b.2).2.S) \ P₀.S := by
            refine ⟨?_, hr0⟩
            rcases Set.mem_iUnion.mp hr with ⟨u, hu⟩
            cases u with
            | bot => exact absurd hu hr0
            | coe b => exact Set.mem_iUnion.mpr ⟨b, hu⟩
          exact wf_union_diff_subset (A := fun b : { b : α // b < a } => (prev b.1 b.2).1.S)
            (B := fun b : { b : α // b < a } => (prev b.1 b.2).2.S)
            (fun b x hx => by
              rcases hmono_prev.2.2.2.1 b.1 b.2 hx with h0 | hu
              · exact Or.inl h0
              · rcases Set.mem_iUnion.mp hu with ⟨⟨d, hdb⟩, hd⟩
                exact Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨d, hdb.trans b.2⟩, hdb⟩, hd⟩)) hr'
      have hQS'_sub : Q.S' ⊆ P₀.S' ∪ ⋃ b : { b : α // b < a },
          ((prev b.1 b.2).2.S' \ (prev b.1 b.2).1.S') := by
        intro r hr
        by_cases hr0 : r ∈ P₀.S'
        · exact Or.inl hr0
        · refine Or.inr ?_
          have hr' : r ∈ (⋃ b : { b : α // b < a }, (prev b.1 b.2).2.S') \ P₀.S' := by
            refine ⟨?_, hr0⟩
            rcases Set.mem_iUnion.mp hr with ⟨u, hu⟩
            cases u with
            | bot => exact absurd hu hr0
            | coe b => exact Set.mem_iUnion.mpr ⟨b, hu⟩
          exact wf_union_diff_subset (A := fun b : { b : α // b < a } => (prev b.1 b.2).1.S')
            (B := fun b : { b : α // b < a } => (prev b.1 b.2).2.S')
            (fun b x hx => by
              rcases hmono_prev.2.2.2.2 b.1 b.2 hx with h0 | hu
              · exact Or.inl h0
              · rcases Set.mem_iUnion.mp hu with ⟨⟨d, hdb⟩, hd⟩
                exact Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨d, hdb.trans b.2⟩, hdb⟩, hd⟩)) hr'
      have hQS_lt : Cardinal.mk Q.S < Cardinal.mk (Mask κ) := by
        have h1 := (Cardinal.mk_le_mk_of_subset hQS_sub).trans (Cardinal.mk_union_le _ _)
        have h2 : Cardinal.mk (⋃ b : { b : α // b < a },
            ((prev b.1 b.2).2.S \ (prev b.1 b.2).1.S)) ≤
            Cardinal.mk { b : α | b < a } * Cardinal.mk κ :=
          (Cardinal.mk_iUnion_le _).trans
            (mul_le_mul' le_rfl (ciSup_le' fun b => (hmono_prev.2.2.1 b.1 b.2).1))
        exact h1.trans_lt (Cardinal.add_lt_of_lt (aleph0_le_mk_mask hκ) hS₀
          (h2.trans_lt (Cardinal.mul_lt_of_lt (aleph0_le_mk_mask hκ) (hα a) (mk_lt_mk_mask κ))))
      have hQS'_lt : Cardinal.mk Q.S' < Cardinal.mk (Mask κ) := by
        have h1 := (Cardinal.mk_le_mk_of_subset hQS'_sub).trans (Cardinal.mk_union_le _ _)
        have h2 : Cardinal.mk (⋃ b : { b : α // b < a },
            ((prev b.1 b.2).2.S' \ (prev b.1 b.2).1.S')) ≤
            Cardinal.mk { b : α | b < a } * Cardinal.mk κ :=
          (Cardinal.mk_iUnion_le _).trans
            (mul_le_mul' le_rfl (ciSup_le' fun b => (hmono_prev.2.2.1 b.1 b.2).2))
        exact h1.trans_lt (Cardinal.add_lt_of_lt (aleph0_le_mk_mask hκ) hS'₀
          (h2.trans_lt (Cardinal.mul_lt_of_lt (aleph0_le_mk_mask hκ) (hα a) (mk_lt_mk_mask κ))))
      (Q, (step a Q hQS_lt hQS'_lt).choose)
    else (P₀, P₀)
  let recPair : α → PartialIso x y × PartialIso x y :=
    WellFounded.fix wellFounded_lt nextPair
  have hInv : ∀ a : α,
      (LE P₀ (recPair a).1 ∧ LE (recPair a).1 (recPair a).2) ∧
      (∀ b < a, LE (recPair b).2 (recPair a).1) ∧
      (Cardinal.mk ((recPair a).2.S \ (recPair a).1.S : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ ∧
       Cardinal.mk ((recPair a).2.S' \ (recPair a).1.S' : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ) ∧
      ((recPair a).1.S ⊆ P₀.S ∪ ⋃ b : { b : α // b < a },
          ((recPair b.1).2.S \ (recPair b.1).1.S)) ∧
      ((recPair a).1.S' ⊆ P₀.S' ∪ ⋃ b : { b : α // b < a },
          ((recPair b.1).2.S' \ (recPair b.1).1.S')) ∧
      PropAt a (recPair a).2 := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
        have hcond :
            (∀ b (hb : b < a), LE P₀ (recPair b).1 ∧ LE (recPair b).1 (recPair b).2) ∧
            (∀ b (_ : b < a) c (hc : c < a), b < c → LE (recPair b).2 (recPair c).1) ∧
            (∀ b (hb : b < a),
              Cardinal.mk ((recPair b).2.S \ (recPair b).1.S : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ ∧
              Cardinal.mk ((recPair b).2.S' \ (recPair b).1.S' : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ) ∧
            (∀ b (hb : b < a), (recPair b).1.S ⊆ P₀.S ∪ ⋃ c : { c : α // c < b },
                ((recPair c.1).2.S \ (recPair c.1).1.S)) ∧
            (∀ b (hb : b < a), (recPair b).1.S' ⊆ P₀.S' ∪ ⋃ c : { c : α // c < b },
                ((recPair c.1).2.S' \ (recPair c.1).1.S')) :=
          ⟨fun b hb => (ih b hb).1, fun b _ c hc hbc => (ih c hc).2.1 b hbc,
           fun b hb => (ih b hb).2.2.1, fun b hb => (ih b hb).2.2.2.1,
           fun b hb => (ih b hb).2.2.2.2.1⟩
        have hdef : recPair a = nextPair a (fun b _ => recPair b) :=
          WellFounded.fix_eq _ nextPair a
        rw [hdef]
        simp only [nextPair, dite_eq_left_of_eq_true (eq_true hcond)]
        let chain : WithBot { b : α // b < a } → PartialIso x y
          | ⊥ => P₀
          | (b : { b : α // b < a }) => (recPair b.1).2
        have hchain_mono : ∀ u v : WithBot { b : α // b < a }, u ≤ v → LE (chain u) (chain v) := by
          intro u v huv
          cases u with
          | bot =>
              cases v with
              | bot => exact le_refl P₀
              | coe c => exact le_trans (hcond.1 c.1 c.2).1 (hcond.1 c.1 c.2).2
          | coe b =>
              cases v with
              | bot => exact absurd huv (by simp)
              | coe c =>
                  have hbc : b ≤ c := WithBot.coe_le_coe.mp huv
                  rcases lt_or_eq_of_le (show b.1 ≤ c.1 from hbc) with hlt | heq
                  · exact le_trans (hcond.2.1 b.1 b.2 c.1 c.2 hlt) (hcond.1 c.1 c.2).2
                  · have : b = c := Subtype.ext heq; subst this; exact le_refl _
        let Q : PartialIso x y := chainUnion chain hchain_mono
        have hQS_sub : Q.S ⊆ P₀.S ∪ ⋃ b : { b : α // b < a },
            ((recPair b.1).2.S \ (recPair b.1).1.S) := by
          intro r hr
          by_cases hr0 : r ∈ P₀.S
          · exact Or.inl hr0
          · refine Or.inr ?_
            have hr' : r ∈ (⋃ b : { b : α // b < a }, (recPair b.1).2.S) \ P₀.S := by
              refine ⟨?_, hr0⟩
              rcases Set.mem_iUnion.mp hr with ⟨u, hu⟩
              cases u with
              | bot => exact absurd hu hr0
              | coe b => exact Set.mem_iUnion.mpr ⟨b, hu⟩
            exact wf_union_diff_subset (A := fun b : { b : α // b < a } => (recPair b.1).1.S)
              (B := fun b : { b : α // b < a } => (recPair b.1).2.S)
              (fun b x hx => by
                rcases hcond.2.2.2.1 b.1 b.2 hx with h0 | hu
                · exact Or.inl h0
                · rcases Set.mem_iUnion.mp hu with ⟨⟨d, hdb⟩, hd⟩
                  exact Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨d, hdb.trans b.2⟩, hdb⟩, hd⟩)) hr'
        have hQS'_sub : Q.S' ⊆ P₀.S' ∪ ⋃ b : { b : α // b < a },
            ((recPair b.1).2.S' \ (recPair b.1).1.S') := by
          intro r hr
          by_cases hr0 : r ∈ P₀.S'
          · exact Or.inl hr0
          · refine Or.inr ?_
            have hr' : r ∈ (⋃ b : { b : α // b < a }, (recPair b.1).2.S') \ P₀.S' := by
              refine ⟨?_, hr0⟩
              rcases Set.mem_iUnion.mp hr with ⟨u, hu⟩
              cases u with
              | bot => exact absurd hu hr0
              | coe b => exact Set.mem_iUnion.mpr ⟨b, hu⟩
            exact wf_union_diff_subset (A := fun b : { b : α // b < a } => (recPair b.1).1.S')
              (B := fun b : { b : α // b < a } => (recPair b.1).2.S')
              (fun b x hx => by
                rcases hcond.2.2.2.2 b.1 b.2 hx with h0 | hu
                · exact Or.inl h0
                · rcases Set.mem_iUnion.mp hu with ⟨⟨d, hdb⟩, hd⟩
                  exact Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨d, hdb.trans b.2⟩, hdb⟩, hd⟩)) hr'
        have hQS_lt : Cardinal.mk Q.S < Cardinal.mk (Mask κ) := by
          have h1 := (Cardinal.mk_le_mk_of_subset hQS_sub).trans (Cardinal.mk_union_le _ _)
          have h2 : Cardinal.mk (⋃ b : { b : α // b < a },
              ((recPair b.1).2.S \ (recPair b.1).1.S)) ≤
              Cardinal.mk { b : α | b < a } * Cardinal.mk κ :=
            (Cardinal.mk_iUnion_le _).trans
              (mul_le_mul' le_rfl (ciSup_le' fun b => (hcond.2.2.1 b.1 b.2).1))
          exact h1.trans_lt (Cardinal.add_lt_of_lt (aleph0_le_mk_mask hκ) hS₀
            (h2.trans_lt (Cardinal.mul_lt_of_lt (aleph0_le_mk_mask hκ) (hα a) (mk_lt_mk_mask κ))))
        have hQS'_lt : Cardinal.mk Q.S' < Cardinal.mk (Mask κ) := by
          have h1 := (Cardinal.mk_le_mk_of_subset hQS'_sub).trans (Cardinal.mk_union_le _ _)
          have h2 : Cardinal.mk (⋃ b : { b : α // b < a },
              ((recPair b.1).2.S' \ (recPair b.1).1.S')) ≤
              Cardinal.mk { b : α | b < a } * Cardinal.mk κ :=
            (Cardinal.mk_iUnion_le _).trans
              (mul_le_mul' le_rfl (ciSup_le' fun b => (hcond.2.2.1 b.1 b.2).2))
          exact h1.trans_lt (Cardinal.add_lt_of_lt (aleph0_le_mk_mask hκ) hS'₀
            (h2.trans_lt (Cardinal.mul_lt_of_lt (aleph0_le_mk_mask hκ) (hα a) (mk_lt_mk_mask κ))))
        have hspec := (step a Q hQS_lt hQS'_lt).choose_spec
        exact ⟨⟨le_chainUnion chain hchain_mono ⊥, hspec.1⟩,
          fun b hb => le_chainUnion chain hchain_mono (↑(⟨b, hb⟩ : { b : α // b < a })),
          ⟨hspec.2.2.1, hspec.2.2.2⟩, hQS_sub, hQS'_sub, hspec.2.1⟩
  let P : α → PartialIso x y := fun a => (recPair a).2
  have hmono : ∀ a b, a ≤ b → LE (P a) (P b) := fun a b hab => by
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact le_trans ((hInv b).2.1 a hlt) (hInv b).1.2
    · exact le_refl _
  refine ⟨P, hmono, fun a => le_trans (hInv a).1.1 (hInv a).1.2,
    fun a => (hInv a).2.2.2.2.2, ?_, ?_⟩
  · have hsub := wf_union_diff_subset (S₀ := P₀.S)
      (A := fun a => (recPair a).1.S) (B := fun a => (recPair a).2.S)
      (fun a => (hInv a).2.2.2.1)
    exact ((Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_iUnion_le _)).trans
      (mul_le_mul' le_rfl (ciSup_le' fun a => (hInv a).2.2.1.1))
  · have hsub := wf_union_diff_subset (S₀ := P₀.S')
      (A := fun a => (recPair a).1.S') (B := fun a => (recPair a).2.S')
      (fun a => (hInv a).2.2.2.2.1)
    exact ((Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_iUnion_le _)).trans
      (mul_le_mul' le_rfl (ciSup_le' fun a => (hInv a).2.2.1.2))

/-- Absorb any row `r` (together with all its transitive gate-parents) into `P.S`. -/
lemma absorbRow (hκ : ℵ₀ ≤ Cardinal.mk κ) (i₀ : κ) :
    ∀ (r : Row κ (Mask κ)) (P : PartialIso x y),
      Cardinal.mk P.S < Cardinal.mk (Mask κ) →
      Cardinal.mk P.S' < Cardinal.mk (Mask κ) →
      ∃ Q : PartialIso x y,
        LE P Q ∧ r ∈ Q.S ∧
        Cardinal.mk (Q.S \ P.S : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ ∧
        Cardinal.mk (Q.S' \ P.S' : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ := by
  classical
  intro r
  induction r with
  | mk gateLen clauseLen litRow litCol litVal m ih =>
      intro P hS hS'
      let Idx : Type := Σ i : κ, Σ c : Fin (gateLen i), Fin (clauseLen i c)
      have hIdx : Cardinal.mk Idx ≤ Cardinal.mk κ := by
        let e : Idx → κ × ℕ × ℕ := fun t => (t.1, t.2.1.1, t.2.2.1)
        have he : Function.Injective e := by
          rintro ⟨i₁, c₁, l₁⟩ ⟨i₂, c₂, l₂⟩ h
          simp only [e, Prod.mk.injEq] at h
          rcases h with ⟨rfl, hc, hl⟩
          have hc' : c₁ = c₂ := Fin.ext hc; subst hc'
          have hl' : l₁ = l₂ := Fin.ext hl; subst hl'
          rfl
        calc Cardinal.mk Idx
            ≤ Cardinal.mk (κ × ℕ × ℕ) := Cardinal.mk_le_of_injective he
          _ = Cardinal.mk κ * (ℵ₀ * ℵ₀) := by simp [Cardinal.mk_prod]
          _ = Cardinal.mk κ * ℵ₀ := by rw [Cardinal.mul_eq_self le_rfl]
          _ = Cardinal.mk κ := Cardinal.mul_eq_left hκ hκ Cardinal.aleph0_ne_zero
      let α : Type := (Cardinal.mk Idx).ord.ToType
      have hα_mk : Cardinal.mk α = Cardinal.mk Idx := Cardinal.mk_ord_toType _
      let eα : α ≃ Idx := (Cardinal.eq.mp hα_mk).some
      have hα_lt : ∀ a : α, Cardinal.mk { b : α | b < a } < Cardinal.mk (Mask κ) := fun a =>
        ((Cardinal.mk_subtype_le _).trans (hα_mk.le.trans hIdx)).trans_lt (mk_lt_mk_mask κ)
      rcases chainRec hκ hα_lt P hS hS'
          (fun a Q => litRow (eα a).1 (eα a).2.1 (eα a).2.2 ∈ Q.S)
          (fun a Q h1 h2 => ih (eα a).1 (eα a).2.1 (eα a).2.2 Q h1 h2) with
        ⟨Pf, hmono, hP_le, hProp, hdiffS, hdiffS'⟩
      let chainK : WithBot α → PartialIso x y
        | ⊥ => P
        | (a : α) => Pf a
      have hchainK_mono : ∀ u v : WithBot α, u ≤ v → LE (chainK u) (chainK v) := by
        intro u v huv
        cases u with
        | bot =>
            cases v with
            | bot => exact le_refl P
            | coe b => exact hP_le b
        | coe a =>
            cases v with
            | bot => exact absurd huv (by simp)
            | coe b => exact hmono a b (WithBot.coe_le_coe.mp huv)
      let P_kids : PartialIso x y := chainUnion chainK hchainK_mono
      have hP_le_kids : LE P P_kids := le_chainUnion chainK hchainK_mono ⊥
      have hkids_diffS : Cardinal.mk (P_kids.S \ P.S : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ := by
        have hsub : (P_kids.S \ P.S : Set (Row κ (Mask κ))) ⊆ (chainUnion Pf hmono).S \ P.S := by
          rintro q ⟨hq, hnot⟩
          rcases Set.mem_iUnion.mp hq with ⟨u, hu⟩
          cases u with
          | bot => exact absurd hu hnot
          | coe a => exact ⟨Set.mem_iUnion.mpr ⟨a, hu⟩, hnot⟩
        exact ((Cardinal.mk_le_mk_of_subset hsub).trans hdiffS).trans
          ((mul_le_mul' (hα_mk.le.trans hIdx) le_rfl).trans (Cardinal.mul_eq_self hκ).le)
      have hkids_diffS' : Cardinal.mk (P_kids.S' \ P.S' : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ := by
        have hsub : (P_kids.S' \ P.S' : Set (Row κ (Mask κ))) ⊆ (chainUnion Pf hmono).S' \ P.S' := by
          rintro q ⟨hq, hnot⟩
          rcases Set.mem_iUnion.mp hq with ⟨u, hu⟩
          cases u with
          | bot => exact absurd hu hnot
          | coe a => exact ⟨Set.mem_iUnion.mpr ⟨a, hu⟩, hnot⟩
        exact ((Cardinal.mk_le_mk_of_subset hsub).trans hdiffS').trans
          ((mul_le_mul' (hα_mk.le.trans hIdx) le_rfl).trans (Cardinal.mul_eq_self hκ).le)
      have hpar : ∀ p, (Row.mk gateLen clauseLen litRow litCol litVal m).DirectParent p →
          p ∈ P_kids.S := by
        rintro p ⟨i, c, l, rfl⟩
        let a : α := eα.symm ⟨i, c, l⟩
        have ha : (fun t : Idx => litRow t.1 t.2.1 t.2.2) (eα a) ∈ (Pf a).S := hProp a
        rw [eα.apply_symm_apply] at ha
        exact (le_chainUnion chainK hchainK_mono (↑a : WithBot α)).1 ha
      rcases extendOneRow hκ i₀ P_kids (mk_lt_of_diff_le hκ hS hkids_diffS)
          (mk_lt_of_diff_le hκ hS' hkids_diffS') hpar with
        ⟨Q, hkids_le_Q, hr_Q, hQdiffS, hQdiffS'⟩
      exact ⟨Q, le_trans hP_le_kids hkids_le_Q, hr_Q,
        mk_diff_trans_le hκ hQdiffS hkids_diffS, mk_diff_trans_le hκ hQdiffS' hkids_diffS'⟩

/-- Back-and-forth step absorbing `r` into both `S` and `S'`. -/
lemma absorbBoth (hκ : ℵ₀ ≤ Cardinal.mk κ) (i₀ : κ) (r : Row κ (Mask κ))
    (P : PartialIso x y)
    (hS : Cardinal.mk P.S < Cardinal.mk (Mask κ))
    (hS' : Cardinal.mk P.S' < Cardinal.mk (Mask κ)) :
    ∃ Q : PartialIso x y,
      LE P Q ∧ (r ∈ Q.S ∧ r ∈ Q.S') ∧
      Cardinal.mk (Q.S \ P.S : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ ∧
      Cardinal.mk (Q.S' \ P.S' : Set (Row κ (Mask κ))) ≤ Cardinal.mk κ := by
  rcases absorbRow hκ i₀ r P hS hS' with ⟨P₁, hP_P₁, hr₁, hd1S, hd1S'⟩
  rcases absorbRow hκ i₀ r P₁.symm (mk_lt_of_diff_le hκ hS' hd1S') (mk_lt_of_diff_le hκ hS hd1S) with
    ⟨P₂s, hP₁s_P₂s, hr₂, hd2S', hd2S⟩
  let Q : PartialIso x y := P₂s.symm
  have hP₁_Q : LE P₁ Q := le_symm hP₁s_P₂s
  exact ⟨Q, le_trans hP_P₁ hP₁_Q, ⟨hP₁_Q.1 hr₁, hr₂⟩,
    mk_diff_trans_le hκ hd2S hd1S, mk_diff_trans_le hκ hd2S' hd1S'⟩

/-- `RowSpace κ (Mask κ)` is homogeneous for every infinite `κ`. -/
lemma homogeneous_rowSpace (hκ : ℵ₀ ≤ Cardinal.mk κ) (i₀ : κ)
    (x y : RowSpace κ (Mask κ)) :
    ∃ f : Homeomorph (RowSpace κ (Mask κ)) (RowSpace κ (Mask κ)), f x = y := by
  classical
  let α : Type := (Cardinal.mk (Mask κ)).ord.ToType
  have hα_mk : Cardinal.mk α = Cardinal.mk (Mask κ) := Cardinal.mk_ord_toType _
  have hα_lt : ∀ a : α, Cardinal.mk { b : α | b < a } < Cardinal.mk (Mask κ) := by
    intro a
    let o : Ordinal.{0} := (Ordinal.ToType.mk.symm a).1
    have ho_lt : o < (Cardinal.mk (Mask κ)).ord := (Ordinal.ToType.mk.symm a).2
    let e : { b : α | b < a } ≃ o.ToType :=
      { toFun := fun b => Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm b.1).1,
          (Ordinal.ToType.mk.symm.lt_iff_lt).mpr b.2⟩
        invFun := fun t => ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm t).1,
          (Ordinal.ToType.mk.symm t).2.trans ho_lt⟩, by
          show Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm t).1, _⟩ < a
          rw [← Ordinal.ToType.mk.symm.lt_iff_lt]
          simp only [OrderIso.symm_apply_apply]
          exact (Ordinal.ToType.mk.symm t).2⟩
        left_inv := fun b => by apply Subtype.ext; simp
        right_inv := fun t => by simp }
    rw [Cardinal.mk_congr e, Cardinal.mk_toType]
    exact Cardinal.lt_ord.mp ho_lt
  have hrow_le : Cardinal.mk (Row κ (Mask κ)) ≤ Cardinal.mk α := by
    rw [hα_mk]; exact mk_row_le_mk_mask hκ
  have hrow_ne : Nonempty (Row κ (Mask κ)) := ⟨rootRow (fun _ => false)⟩
  rcases (Cardinal.le_def _ _).mp hrow_le with ⟨emb⟩
  let enum : α → Row κ (Mask κ) := Function.invFun emb
  have henum_surj : Function.Surjective enum := Function.invFun_surjective emb.injective
  have hM_pos : 0 < Cardinal.mk (Mask κ) := Cardinal.aleph0_pos.trans_le (aleph0_le_mk_mask hκ)
  have hS₀ : Cardinal.mk (empty x y).S < Cardinal.mk (Mask κ) := by simpa [empty] using hM_pos
  have hS'₀ : Cardinal.mk (empty x y).S' < Cardinal.mk (Mask κ) := by simpa [empty] using hM_pos
  rcases chainRec hκ hα_lt (empty x y) hS₀ hS'₀
      (fun a Q => enum a ∈ Q.S ∧ enum a ∈ Q.S')
      (fun a Q h1 h2 => absorbBoth hκ i₀ (enum a) Q h1 h2) with
    ⟨Pf, hmono, _, hProp, _, _⟩
  let Full : PartialIso x y := chainUnion Pf hmono
  have hFull_S : Full.S = Set.univ := by
    ext r; simp only [Set.mem_univ, iff_true]
    rcases henum_surj r with ⟨a, rfl⟩
    exact (le_chainUnion Pf hmono a).1 (hProp a).1
  have hFull_S' : Full.S' = Set.univ := by
    ext r; simp only [Set.mem_univ, iff_true]
    rcases henum_surj r with ⟨a, rfl⟩
    exact (le_chainUnion Pf hmono a).2.1 (hProp a).2
  have hcont_eval : ∀ F : Var κ → Formula (Var κ),
      Continuous (fun z : Var κ → Bool => evalMap F z) := fun F =>
    continuous_pi fun v => Formula.continuous_eval (F v)
  let toF : RowSpace κ (Mask κ) → RowSpace κ (Mask κ) := fun z =>
    ⟨evalMap Full.fwd z.1, by
      have hz : ValidOn Full.S z.1 := by rw [hFull_S]; exact z.2
      have := Full.fwd_valid z.1 hz; rwa [hFull_S'] at this⟩
  let invF : RowSpace κ (Mask κ) → RowSpace κ (Mask κ) := fun z' =>
    ⟨evalMap Full.bwd z'.1, by
      have hz' : ValidOn Full.S' z'.1 := by rw [hFull_S']; exact z'.2
      have := Full.bwd_valid z'.1 hz'; rwa [hFull_S] at this⟩
  refine ⟨{ toFun := toF
            invFun := invF
            left_inv := fun z => by
              apply Subtype.ext; funext ⟨r, i⟩
              have hz : ValidOn Full.S z.1 := by rw [hFull_S]; exact z.2
              have hr : r ∈ Full.S := by rw [hFull_S]; trivial
              exact Full.bwd_fwd z.1 hz r hr i
            right_inv := fun z' => by
              apply Subtype.ext; funext ⟨r, i⟩
              have hz' : ValidOn Full.S' z'.1 := by rw [hFull_S']; exact z'.2
              have hr : r ∈ Full.S' := by rw [hFull_S']; trivial
              exact Full.fwd_bwd z'.1 hz' r hr i
            continuous_toFun := ((hcont_eval Full.fwd).comp continuous_subtype_val).subtype_mk _
            continuous_invFun := ((hcont_eval Full.bwd).comp continuous_subtype_val).subtype_mk _ }, ?_⟩
  apply Subtype.ext; funext ⟨r, i⟩
  have hr : r ∈ Full.S' := by rw [hFull_S']; trivial
  exact Full.fwd_xy r hr i

end PartialIso

end BackAndForth

end BookProblem425

theorem Conjectures.BookProblems.BookProblem425 : (by
  classical
  exact
    ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ CompactSpace X ∧ (∀ x y : X, ∃ f : Homeomorph X X, f x = y) ∧
          ∃ U : Set (Set X), Cardinal.continuum < (Cardinal.mk U) ∧ U.PairwiseDisjoint id ∧ ∀ u ∈ U, IsOpen u ∧ u.Nonempty) := by
  let κ : Type := (Order.succ Cardinal.continuum).out
  have hκ_eq : Cardinal.mk κ = Order.succ Cardinal.continuum := Cardinal.mk_out _
  have hκ_gt : Cardinal.continuum < Cardinal.mk κ := by
    rw [hκ_eq]
    exact Order.lt_succ Cardinal.continuum
  have hκ_inf : Cardinal.aleph0 ≤ Cardinal.mk κ :=
    Cardinal.aleph0_le_continuum.trans hκ_gt.le
  have hκ_ne : Nonempty κ := by
    rw [← Cardinal.mk_ne_zero_iff]
    exact (Cardinal.aleph0_pos.trans_le hκ_inf).ne'
  let i₀ : κ := Classical.choice hκ_ne
  refine ⟨BookProblem425.RowSpace κ (BookProblem425.Mask κ), inferInstance,
    inferInstance, BookProblem425.compactSpace_rowSpace,
    BookProblem425.PartialIso.homogeneous_rowSpace hκ_inf i₀, ?_⟩
  rcases BookProblem425.exists_cellular_family (κ := κ) (M := BookProblem425.Mask κ)
      (fun _ => false) with ⟨U, hU_mk, hU_disj, hU_open⟩
  exact ⟨U, hU_mk ▸ hκ_gt, hU_disj, hU_open⟩

