import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Product-state closure certificates for the finite automata in the carryless arithmetic notes.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026b/carryless_automata.md
-/

namespace Conjectures.EmberEdisonNumberTheory.OeisDfaInclusion

universe u v w

/-- A closed product-state certificate for the inclusion of the language of `M` in the
language of `N`: a finite set of product states that contains the pair of start states, is
closed under the synchronized transition for every letter, and whose elements never accept
on the left while rejecting on the right. -/
def IsClosedCertificate {α : Type u} {σ : Type v} {τ : Type w} (M : DFA α σ) (N : DFA α τ)
    (S : Finset (σ × τ)) : Prop :=
  (M.start, N.start) ∈ S ∧
    (∀ p ∈ S, ∀ a : α, (M.step p.1 a, N.step p.2 a) ∈ S) ∧
    (∀ p ∈ S, p.1 ∈ M.accept → p.2 ∈ N.accept)

/-- Membership in the language of `M`, read as a set of lists. -/
theorem mem_accepts_set {α : Type u} {σ : Type v} (M : DFA α σ) (x : List α) :
    x ∈ (M.accepts : Set (List α)) ↔ M.eval x ∈ M.accept :=
  Iff.rfl

/-- The product states reached from the pair of start states by reading some word. -/
def reachable {α : Type u} {σ : Type v} {τ : Type w} (M : DFA α σ) (N : DFA α τ) :
    Set (σ × τ) :=
  {p | ∃ x : List α, M.evalFrom M.start x = p.1 ∧ N.evalFrom N.start x = p.2}

/-- Characterization of membership in `reachable M N`. -/
theorem mem_reachable {α : Type u} {σ : Type v} {τ : Type w} {M : DFA α σ} {N : DFA α τ}
    {p : σ × τ} :
    p ∈ reachable M N ↔
      ∃ x : List α, M.evalFrom M.start x = p.1 ∧ N.evalFrom N.start x = p.2 :=
  Iff.rfl

/-- The pair of start states is reachable. -/
theorem reachable_start {α : Type u} {σ : Type v} {τ : Type w} (M : DFA α σ) (N : DFA α τ) :
    (M.start, N.start) ∈ reachable M N := by
  rw [mem_reachable]
  exact ⟨[], rfl, rfl⟩

/-- Reachable product states are closed under the synchronized transition. -/
theorem reachable_step {α : Type u} {σ : Type v} {τ : Type w} {M : DFA α σ} {N : DFA α τ}
    {p : σ × τ} (hp : p ∈ reachable M N) (a : α) :
    (M.step p.1 a, N.step p.2 a) ∈ reachable M N := by
  rw [mem_reachable] at hp ⊢
  rcases hp with ⟨x, hx, hy⟩
  refine ⟨x ++ [a], ?_, ?_⟩
  · rw [DFA.evalFrom_append_singleton, hx]
  · rw [DFA.evalFrom_append_singleton, hy]

/-- If the language of `M` is contained in the language of `N`, then no reachable product
state accepts on the left and rejects on the right. -/
theorem reachable_accept {α : Type u} {σ : Type v} {τ : Type w} {M : DFA α σ} {N : DFA α τ}
    {p : σ × τ} (hp : p ∈ reachable M N)
    (h : (∀ x : List α, x ∈ M.accepts → x ∈ N.accepts)) (ha : p.1 ∈ M.accept) :
    p.2 ∈ N.accept := by
  rw [mem_reachable] at hp
  rcases hp with ⟨x, hx, hy⟩
  rw [← hx] at ha
  rw [← hy]
  have ha' : M.eval x ∈ M.accept := ha
  exact (mem_accepts_set N x).mp (h x ((mem_accepts_set M x).mpr ha'))

/-- A closed certificate stays inside itself while a word is read: from a state of the
certificate, every word leads to a state of the certificate. -/
theorem eval_mem_of_closed {α : Type u} {σ : Type v} {τ : Type w} {M : DFA α σ} {N : DFA α τ}
    {S : Finset (σ × τ)} {p : σ × τ} (hp : p ∈ S)
    (hclosed : ∀ q ∈ S, ∀ a : α, (M.step q.1 a, N.step q.2 a) ∈ S) (x : List α) :
    (M.evalFrom p.1 x, N.evalFrom p.2 x) ∈ S := by
  induction x generalizing p with
  | nil =>
    rw [DFA.evalFrom_nil, DFA.evalFrom_nil]
    exact hp
  | cons a x ih =>
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
    exact ih (p := (M.step p.1 a, N.step p.2 a)) (hclosed p hp a)

/-- Soundness of closed certificates: a closed certificate implies the language inclusion.
-/
theorem accepts_subset_of_certificate {α : Type u} {σ : Type v} {τ : Type w}
    {M : DFA α σ} {N : DFA α τ} {S : Finset (σ × τ)} (hS : IsClosedCertificate M N S) :
    (∀ x : List α, x ∈ M.accepts → x ∈ N.accepts) := by
  rcases hS with ⟨hstart, hclosed, hgood⟩
  intro x hx
  have hpair : (M.eval x, N.eval x) ∈ S := eval_mem_of_closed hstart hclosed x
  have hx' : M.eval x ∈ M.accept := (mem_accepts_set M x).mp hx
  exact (mem_accepts_set N x).mpr (hgood (M.eval x, N.eval x) hpair hx')

/-- All product states that are reachable by reading a word. -/
noncomputable def reachableStates {α : Type u} {σ : Type v} {τ : Type w}
    [Fintype σ] [Fintype τ] (M : DFA α σ) (N : DFA α τ) : Finset (σ × τ) :=
  (Set.toFinite (reachable M N)).toFinset

/-- For finite state types, the reachable product states form a closed certificate whenever
the language inclusion holds. -/
theorem reachable_toFinset_isClosedCertificate {α : Type u} {σ : Type v} {τ : Type w}
    [Fintype σ] [Fintype τ] (M : DFA α σ) (N : DFA α τ)
    (h : (∀ x : List α, x ∈ M.accepts → x ∈ N.accepts)) :
    IsClosedCertificate M N (reachableStates M N) := by
  unfold IsClosedCertificate
  refine ⟨?_, ?_, ?_⟩
  · rw [reachableStates, Set.Finite.mem_toFinset]
    exact reachable_start M N
  · intro p hp a
    rw [reachableStates, Set.Finite.mem_toFinset] at hp ⊢
    exact reachable_step hp a
  · intro p hp ha
    rw [reachableStates, Set.Finite.mem_toFinset] at hp
    exact reachable_accept hp h ha

/-- The language of `M` is contained in the language of `N` exactly when a closed
product-state certificate exists. -/
theorem accepts_subset_iff_exists_finset {α : Type u} {σ : Type v} {τ : Type w}
    [Fintype σ] [Fintype τ] (M : DFA α σ) (N : DFA α τ) :
    (∀ x : List α, x ∈ M.accepts → x ∈ N.accepts) ↔
      ∃ S : Finset (σ × τ), IsClosedCertificate M N S := by
  constructor
  · intro h
    exact ⟨(reachableStates M N), reachable_toFinset_isClosedCertificate M N h⟩
  · rintro ⟨S, hS⟩
    exact accepts_subset_of_certificate hS

/-- The certificate condition is decidable when the alphabet is finite, the state types have
decidable equality, and both acceptance predicates are decidable. -/
instance instDecidableIsClosedCertificate {α : Type u} {σ : Type v} {τ : Type w}
    [Fintype α] [DecidableEq σ] [DecidableEq τ] (M : DFA α σ) (N : DFA α τ)
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ N.accept)] (S : Finset (σ × τ)) :
    Decidable (IsClosedCertificate M N S) := by
  unfold IsClosedCertificate
  infer_instance

/-- Executable check of the certificate condition. -/
def checkClosed {α : Type u} {σ : Type v} {τ : Type w} [Fintype α] [DecidableEq σ]
    [DecidableEq τ] (M : DFA α σ) (N : DFA α τ)
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ N.accept)] (S : Finset (σ × τ)) : Bool :=
  decide (IsClosedCertificate M N S)

/-- The check decides the certificate condition. -/
theorem checkClosed_eq_true_iff {α : Type u} {σ : Type v} {τ : Type w} [Fintype α]
    [DecidableEq σ] [DecidableEq τ] (M : DFA α σ) (N : DFA α τ)
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ N.accept)] (S : Finset (σ × τ)) :
    checkClosed M N S = true ↔ IsClosedCertificate M N S := by
  constructor
  · intro h
    exact of_decide_eq_true h
  · intro h
    change decide (IsClosedCertificate M N S) = true
    rw [decide_eq_true_eq]
    exact h

/-- Soundness of the check: a certificate that passes the check implies the language
inclusion. -/
theorem checkClosed_sound {α : Type u} {σ : Type v} {τ : Type w} [Fintype α] [DecidableEq σ]
    [DecidableEq τ] (M : DFA α σ) (N : DFA α τ)
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ N.accept)] (S : Finset (σ × τ))
    (h : checkClosed M N S = true) :
    (∀ x : List α, x ∈ M.accepts → x ∈ N.accepts) :=
  accepts_subset_of_certificate (of_decide_eq_true h)

/-- Completeness of the check: for finite state types, the language inclusion holds exactly
when some certificate passes the check. -/
theorem exists_checkClosed_eq_true {α : Type u} {σ : Type v} {τ : Type w} [Fintype α]
    [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ] (M : DFA α σ) (N : DFA α τ)
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ N.accept)]
    (h : (∀ x : List α, x ∈ M.accepts → x ∈ N.accepts)) :
    ∃ S : Finset (σ × τ), checkClosed M N S = true := by
  rcases (accepts_subset_iff_exists_finset M N).mp h with ⟨S, hS⟩
  refine ⟨S, ?_⟩
  change decide (IsClosedCertificate M N S) = true
  rw [decide_eq_true_eq]
  exact hS

end Conjectures.EmberEdisonNumberTheory.OeisDfaInclusion
