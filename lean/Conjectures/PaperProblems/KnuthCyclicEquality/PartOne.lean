import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Real

/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Han Wu.

The preference and algorithm definitions are adapted from Formal Conjectures.
Source: https://github.com/mimaowang/knuth-maximum-proposals
Revision: 3756778f27b5d6ea26c6224b1bcd31f0ccfbdd3d.
Adaptation: enclosed source declarations in AimeKnuthMaxEq; added pair-state bridge.
The original algorithm is from google-deepmind/formal-conjectures revision
a370ac7b70407eff0cef2472ba36997aeba5a45f.
This file retains the Apache-2.0 license and original copyright notices.

Licensed under the Apache License, Version 2.0 (the 'License');
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an 'AS IS' BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/



/-!
# The maximum expected proposal count and its equality cases

KnuthDA develops the finite algorithm and the menu identities. KnuthMax
treats singleton menus, the rooted assignments and the comparison on a grid.
The final section combines the comparisons. See PROOF.md for the argument.
-/



namespace AimeKnuthMaxEq

namespace StableMarriage

/-- Each permutation sends a candidate to a rank, with zero the best rank. -/
structure Profile (n : ℕ) where
  /-- The rank that each man assigns to each woman. -/
  manRank : Fin n → Equiv.Perm (Fin n)
  /-- The rank that each woman assigns to each man. -/
  womanRank : Fin n → Equiv.Perm (Fin n)
  deriving Inhabited

/-- Counts by proposer and the tentative partner held by each receiver. -/
structure ProposalState (n : ℕ) where
  /-- Number of proposals already made by each man. -/
  next : Fin n → ℕ
  /-- Man whose proposal each woman currently holds. -/
  held : Fin n → Option (Fin n)

/-- One proposal, or no change if every man is matched or has exhausted his list. -/
def proposalStep {n : ℕ} (p : Profile n) (s : ProposalState n) : ProposalState n :=
  match (List.finRange n).find? (fun m ↦ s.next m < n ∧ ∀ w, s.held w ≠ some m) with
  | none => s
  | some m =>
    if h : s.next m < n then
      let w := (p.manRank m).symm ⟨s.next m, h⟩
      let accept := match s.held w with
        | none => true
        | some old => decide (p.womanRank w m < p.womanRank w old)
      ⟨Function.update s.next m (s.next m + 1),
        if accept then Function.update s.held w (some m) else s.held⟩
    else s

/-- The terminal state of men-proposing deferred acceptance, after $n^2$ possible proposals. -/
def deferredAcceptance {n : ℕ} (p : Profile n) : ProposalState n :=
  (proposalStep p)^[n * n] ⟨fun _ ↦ 0, fun _ ↦ none⟩

/-- The total number of proposals in men-proposing deferred acceptance. -/
def numProposals {n : ℕ} (p : Profile n) : ℕ :=
  ∑ m, (deferredAcceptance p).next m

end StableMarriage

namespace KnuthStableMarriage

/-- A fixed profile of women's rankings of men. -/
abbrev Priorities (n : ℕ) := Fin n → Equiv.Perm (Fin n)

/-- Expected number of proposals, averaging over the independent uniform rankings of all men. -/
noncomputable def expectedProposals {n : ℕ} (Q : Priorities n) : ℝ :=
  (∑ P : Priorities n, (StableMarriage.numProposals ⟨P, Q⟩ : ℝ)) /
    Fintype.card (Priorities n)

/-- Woman $j$ ranks men in the order $j,j+1,\ldots,j+n-1$ modulo $n$. -/
def cyclicPriorities (n : ℕ) : Priorities n :=
  fun j ↦ (finCycle j).symm

/-- A profile is cyclic if relabeling both sides gives the cyclic preference lists. -/
def IsCyclic {n : ℕ} (Q : Priorities n) : Prop :=
  ∃ men women : Equiv.Perm (Fin n), ∀ j k, Q (women j) (men (finCycle j k)) = k

end KnuthStableMarriage

section KnuthStateSource

/- Pathwise facts for the unmodified Formal Conjectures transition. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ}

abbrev Lists (n : ℕ) := Fin n → Equiv.Perm (Fin n)
abbrev State (n : ℕ) := ProposalState n

def pick (s : State n) : Option (Fin n) :=
  (List.finRange n).find? (fun m ↦ s.next m < n ∧ ∀ w, s.held w ≠ some m)

def vacant (s : State n) : Finset (Fin n) := univ.filter (fun w => s.held w = none)
def total (s : State n) : ℕ := ∑ i, s.next i
def init (n : ℕ) : State n := ⟨fun _ => 0, fun _ => none⟩
def run (p : Profile n) (t : ℕ) : State n := (proposalStep p)^[t] (init n)

theorem run_succ (p : Profile n) (t) :
    run p (t+1) = proposalStep p (run p t) := iterate_succ_apply' ..

theorem mem_vacant (s : State n) (w : Fin n) :
    w ∈ vacant s ↔ s.held w = none := by simp [vacant]

theorem picked {s : State n} {i : Fin n} (e : pick s = some i) :
    s.next i < n ∧ ∀ w, s.held w ≠ some i := by
  unfold pick at e
  simpa using List.find?_some e

theorem idle (p : Profile n) {s : State n} (e : pick s = none) :
    proposalStep p s = s := by
  unfold pick at e
  unfold proposalStep
  rw [e]

theorem next_step (p : Profile n) {s : State n} {i : Fin n} (e : pick s = some i) :
    (proposalStep p s).next = update s.next i (s.next i+1) := by
  have h := (picked e).1
  unfold pick at e
  unfold proposalStep
  rw [e]
  simp [h]

theorem next_ge (p : Profile n) (s : State n) (j : Fin n) :
    s.next j ≤ (proposalStep p s).next j := by
  cases e : pick s with
  | none => rw [idle p e]
  | some i =>
    rw [next_step p e]
    by_cases h : j = i <;> simp [h]

theorem total_step (p : Profile n) {s : State n} {i : Fin n} (e : pick s = some i) :
    total (proposalStep p s) = total s + 1 := by
  unfold total
  rw [next_step p e, sum_update_of_mem (mem_univ i)]
  have h := sum_update_of_mem (mem_univ i) s.next (s.next i)
  rw [Function.update_eq_self] at h
  omega

theorem vacant_step (p : Profile n) {s : State n} {i : Fin n}
    (e : pick s = some i) :
    vacant (proposalStep p s) = (vacant s).erase
      ((p.manRank i).symm ⟨s.next i, (picked e).1⟩) := by
  have h := (picked e).1
  let a := (p.manRank i).symm ⟨s.next i,h⟩
  change _ = (vacant s).erase a
  ext w
  rw [mem_vacant, mem_erase, mem_vacant]
  unfold pick at e
  unfold proposalStep
  rw [e]
  by_cases hw : w = a
  · subst w
    cases h0 : s.held a with
    | none => simp [h, a, show s.held ((p.manRank i).symm ⟨s.next i,h⟩) = none from h0]
    | some j =>
      by_cases hp : p.womanRank a i < p.womanRank a j
      · simp [h, a, show s.held ((p.manRank i).symm ⟨s.next i,h⟩) = some j from h0,
          show p.womanRank ((p.manRank i).symm ⟨s.next i,h⟩) i <
            p.womanRank ((p.manRank i).symm ⟨s.next i,h⟩) j from hp]
      · simp [h, a, show s.held ((p.manRank i).symm ⟨s.next i,h⟩) = some j from h0,
          show ¬ p.womanRank ((p.manRank i).symm ⟨s.next i,h⟩) i <
            p.womanRank ((p.manRank i).symm ⟨s.next i,h⟩) j from hp]
  · have hw' : w ≠ (p.manRank i).symm ⟨s.next i,h⟩ := hw
    simp only [hw, ne_eq, not_false_eq_true, true_and, dite_eq_left h]
    split <;> split_ifs <;> simp [hw']

def Valid (p : Profile n) (s : State n) : Prop :=
  ∀ w ∈ vacant s, ∀ i, s.next i ≤ (p.manRank i w).val

theorem valid (p : Profile n) (t : ℕ) : Valid p (run p t) := by
  induction t with
  | zero => intro w _ i; exact Nat.zero_le _
  | succ t ih =>
    rw [run_succ]
    cases e : pick (run p t) with
    | none => rw [idle p e]; exact ih
    | some i =>
      intro w hw j
      rw [vacant_step p e, mem_erase] at hw
      have h0 := ih w hw.2 j
      rw [next_step p e]
      by_cases hj : j = i
      · subst j
        rw [update_self]
        exact Nat.lt_of_le_of_ne h0 (fun he => hw.1
          ((p.manRank i).eq_symm_apply.mpr (Fin.ext he.symm)))
      · rw [update_of_ne hj]; exact h0

theorem full_of_idle {p : Profile n} {s : State n} (v : Valid p s) (e : pick s = none) :
    vacant s = ∅ := by
  apply eq_empty_of_forall_notMem
  intro w hw
  have h : ∀ i : Fin n, ∃ a, s.held a = some i := by
    intro i
    by_contra! hn
    have hi : s.next i < n := lt_of_le_of_lt (v w hw i) (Fin.isLt _)
    have h0 := List.find?_eq_none.mp e i (List.mem_finRange i)
    simp [hi, hn] at h0
  choose g hg using h
  have inj : Injective g := by
    intro i j hij
    exact Option.some.inj ((hg i).symm.trans ((congrArg s.held hij).trans (hg j)))
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj w
  have hw' := (mem_vacant s w).mp hw
  rw [← hi, hg] at hw'
  contradiction

theorem progress (p : Profile n) (t : ℕ) :
    vacant (run p t) = ∅ ∨ total (run p t) = t := by
  induction t with
  | zero => right; simp [total,run,init]
  | succ t ih =>
    rw [run_succ]
    cases e : pick (run p t) with
    | none => rw [idle p e]; exact Or.inl (full_of_idle (valid p t) e)
    | some i =>
      rcases ih with h | h
      · left; rw [vacant_step p e, h]; simp
      · right; rw [total_step p e, h]

theorem terminal (p : Profile n) : vacant (run p (n*n)) = ∅ := by
  rcases progress p (n*n) with h | h
  · exact h
  apply eq_empty_of_forall_notMem
  intro w hw
  have hn := w.isLt
  have hlt : total (run p (n*n)) < ∑ _ : Fin n, n := by
    have : Nonempty (Fin n) := ⟨w⟩
    exact Finset.sum_lt_sum_of_nonempty univ_nonempty
      (fun j _ => lt_of_le_of_lt (valid p _ w hw j) (Fin.isLt _))
  simp [h] at hlt

theorem same_prefix {p p' : Profile n} (hq : p'.womanRank = p.womanRank)
    (t : ℕ) (hm : ∀ i (k : Fin n), k.val < (run p t).next i →
      (p'.manRank i).symm k = (p.manRank i).symm k) :
    run p' t = run p t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ] at hm
    have hs := ih (fun i k h => hm i k (lt_of_lt_of_le h (next_ge p _ i)))
    rw [run_succ, run_succ, hs]
    cases e : pick (run p t) with
    | none => rw [idle p e, idle p' e]
    | some i =>
      have h := (picked e).1
      have he := hm i ⟨_,h⟩ (by rw [next_step p e, update_self]; exact Nat.lt_succ_self _)
      unfold pick at e
      unfold proposalStep
      rw [e]
      simp only [dite_eq_left h, hq, he]
end KnuthDA

end KnuthStateSource

section KnuthUniformSource

/- Deferred decisions as identities of finite sums, using a rank transposition. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ}

noncomputable section
def swapTail (i k l : Fin n) (P : Lists n) : Lists n :=
  update P i ((P i).trans (Equiv.swap k l))

lemma swap_twice (i k l : Fin n) (P : Lists n) :
    swapTail i k l (swapTail i k l P) = P := by
  funext j
  ext a
  by_cases he : j = i
  · subst j; simp [swapTail]
  · simp [swapTail, he]

lemma swap_keeps_state (Q P : Lists n) (t : ℕ) (i k l : Fin n)
    (hb : (run ⟨P,Q⟩ t).next i ≤ k.val) (hl : k ≤ l) :
    run ⟨swapTail i k l P, Q⟩ t = run ⟨P,Q⟩ t := by
  refine same_prefix (p := ⟨P,Q⟩) (p' := ⟨swapTail i k l P,Q⟩) rfl t ?_
  intro j a ha
  by_cases he : j = i
  · subst j
    have hk : a < k := Nat.lt_of_lt_of_le ha hb
    have hal := lt_of_lt_of_le hk hl
    simp [swapTail, Equiv.swap_apply_of_ne_of_ne hk.ne hal.ne]
  · simp [swapTail, he]

def hit (s : State n) (P : Lists n) (i k : Fin n) : ℝ :=
  if s.held ((P i).symm k) = none then 1 else 0

def reach (Q : Lists n) (t : ℕ) (s : State n) : Finset (Lists n) := by
  classical
  exact univ.filter fun P => run ⟨P,Q⟩ t = s

lemma mem_reach {Q P : Lists n} {t : ℕ} {s : State n} :
    P ∈ reach Q t s ↔ run ⟨P,Q⟩ t = s := by
  classical
  simp [reach]

lemma exchange (Q : Lists n) (t : ℕ) (s : State n) (i k l : Fin n)
    (hb : s.next i ≤ k.val) (hl : k ≤ l) :
    ∑ P ∈ reach Q t s, hit s P i k = ∑ P ∈ reach Q t s, hit s P i l := by
  have closed : ∀ P ∈ reach Q t s, swapTail i k l P ∈ reach Q t s := by
    intro P hp
    rw [mem_reach] at hp ⊢
    rw [swap_keeps_state Q P t i k l (by rw [hp]; exact hb) hl, hp]
  refine sum_nbij' (swapTail i k l) (swapTail i k l) closed closed
    (fun P _ => swap_twice ..) (fun P _ => swap_twice ..) ?_
  intro P _
  simp [hit, swapTail]

lemma all_slots (p : Profile n) (s : State n) (i k : Fin n)
    (hv : Valid p s) (hs : k.val = s.next i) :
    ∑ l ∈ Ici k, hit s p.manRank i l = ((vacant s).card : ℝ) := by
  have full : ∑ l : Fin n, hit s p.manRank i l = ((vacant s).card : ℝ) := by
    let f : Fin n → ℝ := fun w => if s.held w = none then 1 else 0
    change ∑ l : Fin n, f ((p.manRank i).symm l) = _
    rw [Equiv.sum_comp]
    simp [f, vacant]
  rw [← full]
  refine sum_subset (subset_univ _) ?_
  intro l _ hl
  rw [mem_Ici] at hl
  have he : s.held ((p.manRank i).symm l) ≠ none := by
    intro he
    have hm := hv _ ((mem_vacant ..).mpr he) i
    rw [Equiv.apply_symm_apply, ← hs] at hm
    exact hl hm
  simp [hit, he]

lemma hits_sum (Q : Lists n) (t : ℕ) (s : State n) (i k : Fin n)
    (hs : k.val = s.next i) :
    ((n - s.next i : ℕ) : ℝ) * (∑ P ∈ reach Q t s, hit s P i k) =
      ((reach Q t s).card : ℝ) * ((vacant s).card : ℝ) := by
  calc
    _ = ∑ _ ∈ Ici k, ∑ P ∈ reach Q t s, hit s P i k := by
      rw [sum_const, nsmul_eq_mul, Fin.card_Ici, hs]
    _ = ∑ l ∈ Ici k, ∑ P ∈ reach Q t s, hit s P i l :=
      sum_congr rfl (fun l hl => exchange Q t s i k l hs.ge (mem_Ici.mp hl))
    _ = ∑ _ ∈ reach Q t s, ((vacant s).card : ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro P hp
      exact all_slots ⟨P,Q⟩ s i k (by rw [← mem_reach.mp hp]; exact valid _ _) hs
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem by_state (Q : Lists n) (t : ℕ) (f g : Lists n → ℝ)
    (h : ∀ s : State n, (∑ P ∈ reach Q t s, f P) = ∑ P ∈ reach Q t s, g P) :
    (∑ P, f P) = ∑ P, g P := by
  classical
  let F : Lists n → State n := fun P => run ⟨P,Q⟩ t
  have hm : ∀ P ∈ (univ : Finset (Lists n)), F P ∈ univ.image F :=
    fun _ hp => mem_image_of_mem F hp
  rw [← sum_fiberwise_of_maps_to hm f, ← sum_fiberwise_of_maps_to hm g]
  exact sum_congr rfl (fun s _ => h s)

end
end KnuthDA

end KnuthUniformSource

section KnuthQueueSource

/- Who can be active after a proposal in the least-index scheduler. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ}

def Free (s : State n) (i : Fin n) : Prop := ∀ w, s.held w ≠ some i

structure Good (s : State n) : Prop where
  uniq : ∀ a b i, s.held a = some i → s.held b = some i → a = b
  used : ∀ a i, s.held a = some i → 0 < s.next i
  earlier : ∀ i j, i < j → 0 < s.next j → 0 < s.next i
  only : ∀ i j, Free s i → Free s j → 0 < s.next i → 0 < s.next j → i = j

lemma seat_exists {s : State n} (g : Good s) {i} (f : Free s i) :
    ∃ w, w ∈ vacant s := by
  by_contra! he
  have h : ∀ w, ∃ j, s.held w = some j := by
    intro w
    cases e : s.held w with
    | none => exact False.elim (he w ((mem_vacant ..).mpr e))
    | some j => exact ⟨j,rfl⟩
  choose b hb using h
  have hinj : Injective b := fun a c heq =>
    g.uniq a c (b c) ((hb a).trans (congrArg some heq)) (hb c)
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hinj i
  exact f a ((hb a).trans (congrArg some ha))

lemma pick_min {s : State n} {i j} (e : pick s = some i)
    (fj : Free s j) (hj : s.next j < n) : i ≤ j := by
  let test := fun a => decide (s.next a < n ∧ ∀ w, s.held w ≠ some a)
  have et : test j = true := by simp [test,show ∀ w, s.held w ≠ some j from fj,hj]
  change (List.finRange n).find? test = some i at e
  obtain ⟨_,as,bs,he,ha⟩ := List.find?_eq_some_iff_append.mp e
  have hm := List.mem_finRange j
  have hp := List.pairwise_le_finRange n
  rw [he,List.mem_append,List.mem_cons] at hm
  rw [he,List.pairwise_append] at hp
  rcases hm with hm|hm|hm
  · have hz := ha j hm
    simp [et] at hz
  · exact le_of_eq hm.symm
  · exact (List.pairwise_cons.mp hp.2.1).1 j hm

lemma least {s : State n} {p : Profile n} (g : Good s) (v : Valid p s)
    {i j} (e : pick s = some i) (fj : Free s j) : i ≤ j := by
  obtain ⟨a,ha⟩ := seat_exists g fj
  exact pick_min e fj (lt_of_le_of_lt (v a ha j) (Fin.isLt _))

lemma others_zero {s : State n} {p : Profile n} (g : Good s) (v : Valid p s)
    {i j} (e : pick s = some i) (fj : Free s j) (hn : j ≠ i) : s.next j = 0 := by
  have hlt := lt_of_le_of_ne (least g v e fj) (Ne.symm hn)
  by_contra! h
  have hp := Nat.pos_of_ne_zero h
  exact hn (g.only j i fj (picked e).2 hp (g.earlier i j hlt hp))

def accept (p : Profile n) (s : State n) (i a : Fin n) : Bool :=
  match s.held a with
  | none => true
  | some j => decide (p.womanRank a i < p.womanRank a j)

lemma holds_step (p : Profile n) {s : State n} {i} (e : pick s = some i)
    {a} (ha : (p.manRank i).symm ⟨_,(picked e).1⟩ = a) :
    (proposalStep p s).held =
      if accept p s i a then update s.held a (some i) else s.held := by
  have hi := (picked e).1
  unfold pick at e
  unfold proposalStep
  rw [e]
  simp only [dite_eq_left hi,ha]
  rfl

lemma good_step {s : State n} {p : Profile n} (g : Good s) (v : Valid p s) :
    Good (proposalStep p s) := by
  cases e : pick s with
  | none => rw [idle p e]; exact g
  | some i =>
    let a := (p.manRank i).symm ⟨_,(picked e).1⟩
    have ha := holds_step p e (a := a) rfl
    have hi := (picked e).2
    have ne := next_step p e
    have current : 0 < (proposalStep p s).next i := by simp [ne]
    have oldOrCur : ∀ j, 0 < (proposalStep p s).next j → 0 < s.next j ∨ j = i := by
      intro j hj
      by_cases h : j = i
      · exact Or.inr h
      · exact Or.inl (by simpa [ne,h] using hj)
    have onlyNew : ∀ j, Free (proposalStep p s) j → 0 < (proposalStep p s).next j →
        if accept p s i a then s.held a = some j else j = i := by
      intro j fj hj
      unfold Free at fj
      simp only [ha] at fj
      by_cases h : accept p s i a = true
      · rw [ite_eq_left h]
        simp only [ite_eq_left h] at fj
        have hji : j ≠ i := by
          rintro rfl
          exact fj a (by simp)
        by_contra hn
        have f : Free s j := by
          intro b
          by_cases he : b = a
          · exact he.symm ▸ hn
          · simpa [he] using fj b
        have hz := others_zero g v e f hji
        simp [ne,hji,hz] at hj
      · rw [ite_eq_right h]
        simp only [ite_eq_right h] at fj
        by_contra hn
        have hz := others_zero g v e fj hn
        simp [ne,hn,hz] at hj
    constructor
    · intro b c j hb hc
      rw [ha] at hb hc
      by_cases h : accept p s i a = true
      · rw [ite_eq_left h] at hb hc
        by_cases hb' : b = a <;> by_cases hc' : c = a
        · exact hb'.trans hc'.symm
        · simp [hb'] at hb
          subst j
          exact False.elim (hi c (by simpa [hc'] using hc))
        · simp [hc'] at hc
          subst j
          exact False.elim (hi b (by simpa [hb'] using hb))
        · exact g.uniq b c j (by simpa [hb'] using hb) (by simpa [hc'] using hc)
      · rw [ite_eq_right h] at hb hc
        exact g.uniq b c j hb hc
    · intro b j hb
      have aux : s.held b = some j → 0 < (proposalStep p s).next j :=
        fun hh => lt_of_lt_of_le (g.used b j hh) (next_ge p s j)
      rw [ha] at hb
      split at hb
      · by_cases he : b = a
        · simp [he] at hb
          exact hb ▸ current
        · exact aux (by simpa [he] using hb)
      · exact aux hb
    · intro b c hbc hc
      rcases oldOrCur c hc with h | rfl
      · exact lt_of_lt_of_le (g.earlier b c hbc h) (next_ge p s b)
      · have hbf : ¬ Free s b := fun f => (not_le.mpr hbc) (least g v e f)
        unfold Free at hbf
        push Not at hbf
        obtain ⟨w,hw⟩ := hbf
        exact lt_of_lt_of_le (g.used w b hw) (next_ge p s b)
    · intro b c fb fc hb hc
      have eb := onlyNew b fb hb
      have ec := onlyNew c fc hc
      split_ifs at eb ec
      · exact Option.some.inj (eb.symm.trans ec)
      · exact eb.trans ec.symm

theorem good (p : Profile n) (t : ℕ) : Good (run p t) := by
  induction t with
  | zero =>
    change Good (init n)
    constructor <;> simp [init]
  | succ t ih =>
    rw [run_succ]
    exact good_step ih (valid p t)

lemma picked_of_busy {s : State n} {p : Profile n} (g : Good s) (v : Valid p s)
    {i} (f : Free s i) (h : 0 < s.next i) : pick s = some i := by
  cases e : pick s with
  | none =>
    obtain ⟨w,hw⟩ := seat_exists g f
    rw [full_of_idle v e] at hw
    contradiction
  | some j =>
    by_cases he : i = j
    · rw [he]
    · have := others_zero g v e f he
      omega

end KnuthDA

end KnuthQueueSource

section KnuthClockSource

/- Total expected cost in harmonic time, without an extra school. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ}
noncomputable section

def elapsed (n r : ℕ) : ℝ := ∑ t ∈ range r, 1 / ((n-t : ℕ) : ℝ)
def clock (s : State n) : ℝ := (∑ i, elapsed n (s.next i)) + harmonic (vacant s).card

lemma clock_step (p : Profile n) {s : State n} {i} (e : pick s = some i)
    (hu : 0 < (vacant s).card) :
    clock (proposalStep p s) - clock s =
      1 / ((n-s.next i : ℕ) : ℝ) - hit s p.manRank i ⟨_,(picked e).1⟩ / (vacant s).card := by
  let f := fun j => elapsed n (s.next j)
  have aux : (fun j => elapsed n ((proposalStep p s).next j)) =
      update f i (elapsed n (s.next i+1)) := by
    funext j
    by_cases hh : j = i <;> simp [next_step _ e,hh,f]
  let w := (p.manRank i).symm ⟨_,(picked e).1⟩
  have hs : elapsed n (s.next i+1) = elapsed n (s.next i) + 1 / ((n-s.next i : ℕ) : ℝ) :=
    sum_range_succ ..
  unfold clock
  rw [aux,sum_update_of_mem (mem_univ i),hs,vacant_step _ e]
  have hf : (∑ j, elapsed n (s.next j)) = elapsed n (s.next i) + ∑ j ∈ univ.erase i, f j :=
    (add_sum_erase _ f (mem_univ i)).symm
  rw [hf,sdiff_singleton_eq_erase]
  unfold hit
  by_cases hw : w ∈ vacant s
  · have hu' : (harmonic (vacant s).card : ℝ) =
        (harmonic ((vacant s).card - 1) : ℝ) + 1 / ((vacant s).card : ℝ) := by
      have h := harmonic_succ ((vacant s).card-1)
      rw [Nat.sub_add_cancel hu] at h
      rw [h]
      push_cast
      ring
    rw [card_erase_of_mem hw, ite_eq_left ((mem_vacant ..).mp hw),hu']
    ring
  · rw [erase_eq_of_notMem hw,ite_eq_right (mt (mem_vacant ..).mpr hw)]
    ring

lemma clock_same (Q : Lists n) (t : ℕ) :
    (∑ P : Lists n, clock (run ⟨P,Q⟩ (t+1))) = ∑ P : Lists n, clock (run ⟨P,Q⟩ t) := by
  apply by_state Q t
  intro s
  by_cases hz : (reach Q t s).Nonempty
  · obtain ⟨P,hP⟩ := hz
    have hs := mem_reach.mp hP
    rw [← sub_eq_zero, ← sum_sub_distrib]
    have aux : ∀ R ∈ reach Q t s,
        clock (run ⟨R,Q⟩ (t+1)) - clock (run ⟨R,Q⟩ t) =
        clock (proposalStep ⟨R,Q⟩ s) - clock s :=
      fun R hR => by rw [run_succ,mem_reach.mp hR]
    rw [sum_congr rfl aux]
    cases e : pick s with
    | none => simp [idle _ e]
    | some i =>
      have hg : Good s := hs ▸ good ⟨P,Q⟩ t
      have hu := card_pos.mpr (seat_exists hg (picked e).2)
      have a : 0 < ((vacant s).card : ℝ) := by exact_mod_cast hu
      have b : 0 < ((n-s.next i : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt (picked e).1
      have h := hits_sum Q t s i ⟨_,(picked e).1⟩ rfl
      simp_rw [clock_step _ e hu]
      rw [sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,sub_eq_zero]
      rw [mul_one, ← sum_div, div_eq_div_iff b.ne' a.ne']
      linarith only [h]
  · rw [not_nonempty_iff_eq_empty.mp hz]; simp

theorem clock_total (Q : Lists n) :
    (∑ P : Lists n, ∑ i, elapsed n ((run ⟨P,Q⟩ (n*n)).next i)) =
      (Fintype.card (Lists n) : ℝ) * harmonic n := by
  have aux : ∀ t, (∑ P : Lists n, clock (run ⟨P,Q⟩ t)) =
      (Fintype.card (Lists n) : ℝ) * harmonic n := by
    intro t
    induction t with
    | zero =>
      have hv : vacant (init n) = univ := by ext w; simp [mem_vacant,init]
      change (∑ _P : Lists n, clock (init n)) = _
      unfold clock
      rw [hv]
      simp [init,elapsed]
    | succ t ih => rw [clock_same,ih]
  simpa [clock,terminal] using aux (n*n)

end
end KnuthDA

end KnuthClockSource

section KnuthCertificateSource

/- A characterization of the output independent of the order of proposals. -/
open Finset Function StableMarriage

namespace KnuthDA
variable {n : ℕ}

structure Faithful (p : Profile n) (s : State n) : Prop where
  last : ∀ w i, s.held w = some i → (p.manRank i w).val + 1 = s.next i
  best : ∀ w i, (p.manRank i w).val < s.next i →
    ∃ j, s.held w = some j ∧ p.womanRank w j ≤ p.womanRank w i

lemma faithful_step {p : Profile n} {s : State n} (f : Faithful p s) :
    Faithful p (proposalStep p s) := by
  cases e : pick s with
  | none => rw [idle p e]; exact f
  | some i =>
    let a := (p.manRank i).symm ⟨_,(picked e).1⟩
    have ha : (p.manRank i a).val = s.next i := by simp [a]
    have hh := holds_step p e (a := a) rfl
    have ne := next_step p e
    have keep : ∀ w j, s.held w = some j →
        ∃ k, (proposalStep p s).held w = some k ∧ p.womanRank w k ≤ p.womanRank w j := by
      intro w j h
      rw [hh]
      by_cases hw : w = a
      · subst w
        by_cases hlt : p.womanRank a i < p.womanRank a j
        · exact ⟨i,by simp [accept,h,hlt], hlt.le⟩
        · exact ⟨j,by simp [accept,h,hlt], le_rfl⟩
      · exact ⟨j,by split <;> simp [hw,h], le_rfl⟩
    constructor
    · intro w j hj
      have old : s.held w = some j → (p.manRank j w).val + 1 = (proposalStep p s).next j := by
        intro hj'
        have hji : j ≠ i := by rintro rfl; exact (picked e).2 w hj'
        rw [ne,update_of_ne hji,f.last w j hj']
      rw [hh] at hj
      split at hj
      · by_cases hw : w = a
        · subst w
          simp at hj
          subst j
          rw [ne,update_self,ha]
        · exact old (by simpa [hw] using hj)
      · exact old hj
    · intro w j hj
      by_cases he : (p.manRank j w).val < s.next j
      · obtain ⟨b,hb,hb'⟩ := f.best w j he
        obtain ⟨k,hk,hk'⟩ := keep w b hb
        exact ⟨k,hk,hk'.trans hb'⟩
      have hji : j = i := by
        by_contra hn
        rw [ne,update_of_ne hn] at hj
        exact he hj
      subst j
      rw [ne,update_self] at hj
      have hw : w = a := (p.manRank i).injective (Fin.ext (by omega))
      subst w
      rw [hh]
      cases ho : s.held a with
      | none => exact ⟨i,by simp [accept,ho],le_rfl⟩
      | some j =>
        by_cases hlt : p.womanRank a i < p.womanRank a j
        · exact ⟨i,by simp [accept,ho,hlt],le_rfl⟩
        · exact ⟨j,by simp [accept,ho,hlt],le_of_not_gt hlt⟩

lemma faithful (p : Profile n) (t : ℕ) : Faithful p (run p t) := by
  induction t with
  | zero => change Faithful p (init n); constructor <;> simp [init]
  | succ t ih => rw [run_succ]; exact faithful_step ih

def Certificate (p : Profile n) (r : Fin n → ℕ) : Prop :=
  ∀ i, ∃ w, (p.manRank i w).val + 1 = r i ∧
    ∀ j, (p.manRank j w).val < r j → p.womanRank w i ≤ p.womanRank w j

abbrev result (p : Profile n) := (deferredAcceptance p).next

lemma certificate (p : Profile n) : Certificate p (result p) := by
  intro i
  let s := run p (n*n)
  have h : ¬Free s i := by
    intro hf
    obtain ⟨a,ha⟩ := seat_exists (good p _) hf
    rw [terminal] at ha
    contradiction
  unfold Free at h
  push Not at h
  obtain ⟨w,hw⟩ := h
  have H := faithful p (n*n)
  refine ⟨w,H.last w i hw,?_⟩
  intro j hj
  obtain ⟨k,hk,hk'⟩ := H.best w j hj
  have : k = i := Option.some.inj (hk.symm.trans hw)
  exact this ▸ hk'

lemma least_prefix {p : Profile n} {r : Fin n → ℕ} (h : Certificate p r) (t : ℕ) :
    ∀ i, (run p t).next i ≤ r i := by
  induction t with
  | zero => exact fun _ => Nat.zero_le _
  | succ t ih =>
    rw [run_succ]
    cases e : pick (run p t) with
    | none => rw [idle p e]; exact ih
    | some i =>
      rw [next_step p e]
      intro j
      by_cases he : j = i
      · subst j
        rw [update_self]
        by_contra! hx
        obtain ⟨w,hw,hbest⟩ := h i
        obtain ⟨k,hk,hk'⟩ := (faithful p t).best w i (by omega)
        have hj := (faithful p t).last w k hk
        have hk'' := hbest k (by have := ih k; omega)
        have hki := (p.womanRank w).injective (le_antisymm hk' hk'')
        exact (picked e).2 w (hki ▸ hk)
      · rw [update_of_ne he]; exact ih j

theorem least_result {p : Profile n} {r : Fin n → ℕ} (h : Certificate p r) :
    result p ≤ r := least_prefix h (n*n)

def renamed (p : Profile n) (σ : Equiv.Perm (Fin n)) : Profile n :=
  ⟨fun i => p.manRank (σ i), fun w => σ.trans (p.womanRank w)⟩

lemma certificate_rename (p : Profile n) (σ : Equiv.Perm (Fin n)) (r : Fin n → ℕ) :
    Certificate (renamed p σ) (r ∘ σ) ↔ Certificate p r := by
  constructor
  · intro h i
    obtain ⟨a,rfl⟩ := σ.surjective i
    obtain ⟨w,hw,hk⟩ := h a
    refine ⟨w,hw,?_⟩
    intro j
    obtain ⟨b,rfl⟩ := σ.surjective j
    exact hk b
  · intro h i
    obtain ⟨w,hw,hk⟩ := h (σ i)
    exact ⟨w,hw,fun j => hk (σ j)⟩

theorem result_rename (p : Profile n) (σ : Equiv.Perm (Fin n)) :
    result (renamed p σ) = result p ∘ σ := by
  apply le_antisymm (least_result ((certificate_rename ..).mpr (certificate p)))
  let r := result (renamed p σ) ∘ σ.symm
  have hc : Certificate p r := by
    apply (certificate_rename p σ r).mp
    simpa [r, Function.comp_def] using certificate (renamed p σ)
  intro i
  simpa [r] using least_result hc (σ i)

theorem num_rename (p : Profile n) (σ : Equiv.Perm (Fin n)) :
    numProposals (renamed p σ) = numProposals p := by
  change ∑ i, result (renamed p σ) i = ∑ i, result p i
  rw [result_rename]
  exact Equiv.sum_comp σ (result p)

end KnuthDA

end KnuthCertificateSource

section KnuthBlockSource

/- The assigned school is where the applicant stopped proposing. -/
open Finset Function StableMarriage

namespace KnuthDA
variable {n : ℕ} {a b : Fin n} {P Q R : Lists n} {H : Fin n → Prop}

abbrev ranks (P Q : Lists n) := result ⟨P,Q⟩

def Seat (P Q : Lists n) (i w : Fin n) : Prop :=
  (P i w).val + 1 = ranks P Q i ∧
  ∀ j, (P j w).val < ranks P Q j → Q w i ≤ Q w j

lemma seat (P Q : Lists n) (i) : ∃ w, Seat P Q i w := certificate ⟨P,Q⟩ i

end KnuthDA

end KnuthBlockSource

section KnuthMenuSource

/- The menu property for the upstream finite algorithm. The last member of
an improving coalition to pass their other school cannot be free. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ} {P Q R : Lists n}

lemma run_le_end (P Q : Lists n) (t : ℕ) (i) :
    (run ⟨P,Q⟩ t).next i ≤ ranks P Q i :=
  least_prefix (certificate ⟨P,Q⟩) t i

lemma seat_unique {i j w} (hi : Seat P Q i w) (hj : Seat P Q j w) : i = j := by
  have ha := hi.1
  have hb := hj.1
  exact (Q w).injective (le_antisymm (hi.2 j (by omega)) (hj.2 i (by omega)))

lemma seat_injective {x : Fin n → Fin n} (h : ∀ i, Seat P Q i (x i)) : Injective x := by
  intro i j he
  exact seat_unique (h i) (he.symm ▸ h j : Seat P Q j (x i))

theorem closed_full {s : State n} (g : Good s) (G : Fin n → Prop) (x : Fin n → Fin n)
    (hx : Injective x) (hh : ∀ i, G i → ∃ j, G j ∧ s.held (x i) = some j)
    (j : Fin n) (hj : G j) : ¬ Free s j := by
  classical
  have exists_map : ∀ i : {i // G i}, ∃ u : {i // G i}, s.held (x i) = some u.val := by
    intro i
    obtain ⟨v,hv,he⟩ := hh i i.property
    exact ⟨⟨v,hv⟩,he⟩
  choose f hf using exists_map
  have fi : Injective f := by
    intro a b he
    have eq := hf a
    rw [he] at eq
    exact Subtype.ext (hx (g.uniq _ _ _ eq (hf b)))
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective fi ⟨j,hj⟩
  have he := hf i
  rw [hi] at he
  exact fun fr => fr _ he

theorem cannot_pass (P Q : Lists n) (G : Fin n → Prop) (x : Fin n → Fin n)
    (hne : ∃ i, G i) (hx : Injective x)
    (protect : ∀ i, G i → ∀ j, (P j (x i)).val < ranks P Q j →
       Q (x i) j ≤ Q (x i) i → G j) (t : ℕ) :
    ¬ ∀ i, G i → (P i (x i)).val + 1 < (run ⟨P,Q⟩ t).next i := by
  induction t with
  | zero =>
    intro h
    obtain ⟨i,hi⟩ := hne
    exact Nat.not_lt_zero _ (h i hi)
  | succ t ih =>
    intro h
    rw [run_succ] at h
    cases e : pick (run ⟨P,Q⟩ t) with
    | none => rw [idle _ e] at h; exact ih h
    | some a =>
      simp only [next_step _ e] at h
      have all : ∀ i, G i → (P i (x i)).val < (run ⟨P,Q⟩ t).next i := by
        intro i hi
        have he := h i hi
        by_cases hh : i = a
        · subst i
          rw [update_self] at he
          omega
        · rw [update_of_ne hh] at he
          omega
      have ga : G a := by
        by_contra hn
        apply ih
        intro i hi
        have he := h i hi
        rw [update_of_ne (show i ≠ a from fun hia => hn (hia ▸ hi))] at he
        exact he
      apply closed_full (good ⟨P,Q⟩ t) G x hx _ a ga (picked e).2
      intro i hi
      obtain ⟨j,hj,hq⟩ := (faithful ⟨P,Q⟩ t).best (x i) i (all i hi)
      have he : (P j (x i)).val + 1 = _ := (faithful ⟨P,Q⟩ t).last _ j hj
      have hl : (P j (x i)).val < ranks P Q j :=
        lt_of_lt_of_le (by omega) (run_le_end P Q t j)
      exact ⟨j,protect i hi j hl hq,hj⟩

def SameOthers (P R : Lists n) (a : Fin n) : Prop := ∀ j, j ≠ a → R j = P j

theorem truthful {a w : Fin n} (hr : SameOthers P R a) (hw : Seat R Q a w) :
    ranks P Q a ≤ (P a w).val + 1 := by
  by_contra! hn
  choose x hx using seat R Q
  have hwa : x a = w := (R a).injective (Fin.ext (by
    have := (hx a).1; have := hw.1; omega))
  let G := fun i => (P i (x i)).val + 1 < ranks P Q i
  have ga : G a := by unfold G; rw [hwa]; exact hn
  have protect : ∀ i, G i → ∀ j, (P j (x i)).val < ranks P Q j →
      Q (x i) j ≤ Q (x i) i → G j := by
    intro i hi j hp hq
    by_contra hj
    have hne : j ≠ a := fun h => hj (h.symm ▸ ga)
    have he := hr j hne
    have he' := (hx j).1
    rw [he] at he'
    unfold G at hj
    have hlt : (R j (x i)).val < ranks R Q j := by rw [he]; omega
    have hij := (Q (x i)).injective (le_antisymm hq ((hx i).2 j hlt))
    subst j
    exact hj hi
  exact cannot_pass P Q G x ⟨a,ga⟩ (seat_injective hx) protect (n*n) (fun _ hi => hi)

noncomputable def menu (P Q : Lists n) (a : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun w => ∃ R, SameOthers P R a ∧ Seat R Q a w

lemma mem_menu {a w} : w ∈ menu P Q a ↔ ∃ R, SameOthers P R a ∧ Seat R Q a w := by
  classical
  simp [menu]

theorem menu_independent {a} (h : SameOthers P R a) : menu P Q a = menu R Q a := by
  ext w
  simp only [mem_menu]
  constructor
  · rintro ⟨T,ht,hs⟩
    exact ⟨T,fun j hj => (ht j hj).trans (h j hj).symm,hs⟩
  · rintro ⟨T,ht,hs⟩
    exact ⟨T,fun j hj => (ht j hj).trans (h j hj),hs⟩

theorem menu_minimum (P Q : Lists n) (a) :
    (∃ w ∈ menu P Q a, (P a w).val + 1 = ranks P Q a) ∧
       ∀ v ∈ menu P Q a, ranks P Q a ≤ (P a v).val + 1 := by
  obtain ⟨w,hw⟩ := seat P Q a
  refine ⟨⟨w,mem_menu.mpr ⟨P,fun _ _ => rfl,hw⟩,hw.1⟩,?_⟩
  intro v hv
  obtain ⟨R,hr,hs⟩ := mem_menu.mp hv
  exact truthful hr hs

end KnuthDA

end KnuthMenuSource

section KnuthMenuSumSource

/- Exact counting of the first position of a feasible school. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ} {P Q : Lists n}
noncomputable section

def size (P Q : Lists n) (a : Fin n) : ℝ := (menu P Q a).card
lemma size_pos (P Q : Lists n) (a : Fin n) : 0 < size P Q a := by
  obtain ⟨w,hw,_⟩ := (menu_minimum P Q a).1
  unfold size
  exact_mod_cast (card_pos.mpr ⟨w,hw⟩ : 0 < (menu P Q a).card)

lemma through (P Q : Lists n) (a k : Fin n) :
    k.val < ranks P Q a ↔ ∀ w ∈ menu P Q a, k ≤ P a w := by
  obtain ⟨⟨w,hw,he⟩,h⟩ := menu_minimum P Q a
  constructor
  · intro hn z hz
    have := h z hz
    omega
  · intro hn
    have := hn w hw
    omega

lemma first_hit (P Q : Lists n) (a k : Fin n) (hh : k.val < ranks P Q a) :
    (P a).symm k ∈ menu P Q a ↔ k.val+1 = ranks P Q a := by
  constructor
  · intro h
    have he := (menu_minimum P Q a).2 _ h
    rw [Equiv.apply_symm_apply] at he
    omega
  · intro h
    obtain ⟨w,hw,he⟩ := (menu_minimum P Q a).1
    have hk : (P a).symm k = w := (P a).symm_apply_eq.mpr (Fin.ext (by omega))
    rwa [hk]

def live (Q : Lists n) (a k : Fin n) : Finset (Lists n) :=
  univ.filter fun P => k.val < ranks P Q a

lemma live_iff {a k} : P ∈ live Q a k ↔ k.val < ranks P Q a := by simp [live]

lemma swap_menu (P Q : Lists n) (a k l : Fin n) :
    menu (swapTail a k l P) Q a = menu P Q a :=
  (menu_independent (P := P) (R := swapTail a k l P)
    (fun j h => by simp [swapTail,h])).symm

lemma live_swap (Q : Lists n) (a k l : Fin n) (hl : k ≤ l) :
    ∀ P ∈ live Q a k, swapTail a k l P ∈ live Q a k := by
  intro P hp
  rw [live_iff,through,swap_menu]
  intro w hw
  have h := (through P Q a k).mp (live_iff.mp hp) w hw
  simp only [swapTail,update_self,Equiv.trans_apply]
  by_cases he : P a w = k
  · simpa [he] using hl
  by_cases he' : P a w = l
  · simp [he']
  rw [Equiv.swap_apply_of_ne_of_ne he he']
  exact h

def goodSlot (P Q : Lists n) (a l : Fin n) : ℝ :=
  if (P a).symm l ∈ menu P Q a then 1 else 0

lemma swap_slots (Q : Lists n) (a k l : Fin n) (hl : k ≤ l) (c : ℝ → ℝ) :
    ∑ P ∈ live Q a k, c (size P Q a) * goodSlot P Q a k =
    ∑ P ∈ live Q a k, c (size P Q a) * goodSlot P Q a l := by
  have cl := live_swap Q a k l hl
  refine sum_nbij' (swapTail a k l) (swapTail a k l) cl cl
    (fun P _ => swap_twice ..) (fun P _ => swap_twice ..) ?_
  intro P _
  unfold size goodSlot
  rw [swap_menu]
  simp [swapTail]

lemma count_slots (a k : Fin n) (h : P ∈ live Q a k) :
    ∑ l ∈ Ici k, goodSlot P Q a l = size P Q a := by
  have all : ∑ l, goodSlot P Q a l = size P Q a := by
    let f := fun w => if w ∈ menu P Q a then (1:ℝ) else 0
    change ∑ l, f ((P a).symm l) = _
    rw [Equiv.sum_comp]
    simp [f,size]
  rw [← all]
  refine sum_subset (subset_univ _) ?_
  intro l _ hn
  have hh : (P a).symm l ∉ menu P Q a := by
    intro hm
    have hk := (through P Q a k).mp (live_iff.mp h) _ hm
    rw [Equiv.apply_symm_apply] at hk
    exact hn (mem_Ici.mpr hk)
  simp [goodSlot,hh]

lemma menu_slots (Q : Lists n) (a k : Fin n) (c : ℝ → ℝ) :
    (∑ P : Lists n, if k.val < ranks P Q a then c (size P Q a) * size P Q a else 0) =
    ∑ P : Lists n, if k.val+1 = ranks P Q a then
      ((n-k.val : ℕ) : ℝ) * c (size P Q a) else 0 := by
  calc
    _ = ∑ P ∈ live Q a k, c (size P Q a) * size P Q a := (sum_filter ..).symm
    _ = ∑ P ∈ live Q a k, ∑ l ∈ Ici k, c (size P Q a) * goodSlot P Q a l := by
      refine sum_congr rfl (fun P hp => ?_)
      rw [← mul_sum,count_slots _ _ hp]
    _ = ∑ l ∈ Ici k, ∑ P ∈ live Q a k, c (size P Q a) * goodSlot P Q a k := by
      rw [sum_comm]
      exact sum_congr rfl (fun l hl => (swap_slots Q a k l (mem_Ici.mp hl) c).symm)
    _ = _ := by
      rw [sum_const,Fin.card_Ici,nsmul_eq_mul,live,sum_filter,mul_sum]
      apply sum_congr rfl
      intro P _
      by_cases hk : k.val < ranks P Q a
      · simp [hk,goodSlot,first_hit P Q a k hk]
      · have he : k.val+1 ≠ ranks P Q a := by omega
        simp [hk,he]

lemma slot_integral (Q : Lists n) (a : Fin n) (f : ℝ → Fin n → ℝ) :
    (∑ P : Lists n, ∑ k : Fin n,
      if k.val < ranks P Q a then f (size P Q a) k * size P Q a else 0) =
    ∑ P : Lists n, ∑ k : Fin n, if k.val+1 = ranks P Q a then
      ((n-k.val : ℕ) : ℝ) * f (size P Q a) k else 0 := by
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun k _ => menu_slots Q a k (fun m => f m k)

end
end KnuthDA

end KnuthMenuSumSource

section KnuthMomentsSource

/- Two menu identities, expressed as finite sums over the upstream type. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ}
noncomputable section

lemma rank_pos_le (P Q : Lists n) (a) : 0 < ranks P Q a ∧ ranks P Q a ≤ n := by
  obtain ⟨w,hw,_⟩ := seat P Q a
  omega

lemma prefix_range {r : ℕ} (hr : r ≤ n) (f : ℕ → ℝ) :
    (∑ t : Fin n, if t.val < r then f t.val else 0) = ∑ t ∈ range r, f t := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if t < r then f t else 0) n, ← sum_filter]
  have he : (range n).filter (fun t => t < r) = range r := by
    ext t
    simp only [mem_filter,mem_range]
    omega
  rw [he]

lemma at_end {r : ℕ} (hr : 0 < r ∧ r ≤ n) (f : ℕ → ℝ) :
    (∑ t : Fin n, if t.val+1 = r then f t.val else 0) = f (r-1) := by
  let l : Fin n := ⟨r-1,by omega⟩
  have he : ∀ t : Fin n, t.val+1 = r ↔ t = l := by
    intro t
    rw [Fin.ext_iff]
    change _ ↔ t.val = r-1
    omega
  simp_rw [he]
  rw [sum_ite_eq' _ l]
  simp [l]

lemma menu_rank (Q : Lists n) (a : Fin n) :
    (∑ P : Lists n, (ranks P Q a : ℝ)) =
       ∑ P : Lists n, ((n:ℝ)+1) * (1/(size P Q a + 1)) := by
  let f := fun m : ℝ => fun _ : Fin n => 1/(m+1)
  have h := slot_integral Q a f
  rw [← sub_eq_zero,← sum_sub_distrib] at h ⊢
  refine Eq.trans (sum_congr rfl ?_) h
  intro P _
  let k := size P Q a
  have hr := rank_pos_le P Q a
  rw [prefix_range hr.2 (fun _ => 1/(k+1)*k),
      at_end hr (fun t => ((n-t : ℕ) : ℝ) * (1/(k+1))),sum_const,card_range,nsmul_eq_mul]
  have hnat : n-(ranks P Q a - 1) = n+1-ranks P Q a := by omega
  rw [hnat,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have hk : 0 < k := size_pos P Q a
  change _ - ((n:ℝ)+1) * (1/(k+1)) = _
  field_simp
  ring

lemma menu_elapsed (Q : Lists n) (a : Fin n) :
    (∑ P : Lists n, elapsed n (ranks P Q a)) =
      ∑ P : Lists n, 1 / size P Q a := by
  let f := fun m : ℝ => fun t : Fin n => 1 / ((n - t.val : ℕ) : ℝ) / m
  have h := slot_integral Q a f
  refine Eq.trans (sum_congr rfl ?_) (Eq.trans h (sum_congr rfl ?_))
  · intro P _
    have hk := size_pos P Q a
    unfold f
    simp_rw [div_mul_cancel₀ _ hk.ne']
    exact (prefix_range (rank_pos_le P Q a).2 (fun t => 1 / ((n-t : ℕ) : ℝ))).symm
  · intro P _
    have hr := rank_pos_le P Q a
    rw [at_end hr (fun t => ((n-t : ℕ) : ℝ) * (1 / ((n-t : ℕ) : ℝ) / size P Q a))]
    have hp : 0 < ((n-(ranks P Q a - 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n-(ranks P Q a - 1) by omega)
    rw [← mul_div_assoc, mul_one_div_cancel hp.ne']

theorem inverse_total (Q : Lists n) :
    (∑ a, ∑ P : Lists n, 1 / size P Q a) = (Fintype.card (Lists n) : ℝ) * harmonic n := by
  simp_rw [← menu_elapsed]
  rw [sum_comm]
  exact clock_total Q

theorem costs_total (Q : Lists n) :
    (∑ P : Lists n, (numProposals ⟨P,Q⟩ : ℝ)) =
      ((n:ℝ)+1) * (∑ a, ∑ P : Lists n, 1 / (size P Q a + 1)) := by
  unfold numProposals
  simp_rw [Nat.cast_sum]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl (fun a _ => by rw [mul_sum]; exact menu_rank Q a)

end
end KnuthDA

end KnuthMomentsSource

section KnuthHingesSource

/- A positive linear combination of menu comparisons suffices for Knuth's upper bound.
The strict comparison uses the threshold two. -/
open Finset KnuthDA KnuthStableMarriage
namespace KnuthMax
noncomputable section

def weight (k : ℕ) : ℝ := 2 / ((k:ℝ) * (k+1) * (k+2))
def hinge (k : ℕ) (x : ℝ) : ℝ := max ((k:ℝ) / x - 1) 0

theorem decompose {x n : ℕ} (hx : 0 < x) (hxn : x ≤ n) :
    (∑ k ∈ range (n+1), weight k * hinge k x) =
      (n:ℝ)/(n+2) * (1/(x:ℝ)) + 1 / ((n+1:ℝ)*(n+2)) - 1 / ((x:ℝ)+1) := by
  have xp : (0:ℝ) < x := by exact_mod_cast hx
  induction n, hxn using Nat.le_induction with
  | base =>
    rw [sum_eq_zero]
    · field_simp
      ring
    intro k hk
    have h : (k:ℝ) ≤ x := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
    unfold hinge
    rw [max_eq_right (sub_nonpos.mpr ((div_le_one xp).mpr h)),mul_zero]
  | succ n hn ih =>
    have h : (x:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ_of_le hn
    rw [sum_range_succ,ih,hinge,max_eq_left (sub_nonneg.mpr ((one_le_div xp).mpr h)),weight]
    push_cast
    field_simp
    ring

variable {n : ℕ}
def menuHinge (Q : Priorities n) (k : ℕ) : ℝ :=
  ∑ i, ∑ P : Priorities n, hinge k (size P Q i)

def weighted (Q : Priorities n) : ℝ :=
  ∑ k ∈ range (n+1), weight k * menuHinge Q k

theorem weighted_exact (Q : Priorities n) :
    weighted Q = (n:ℝ)/(n+2) * ((Fintype.card (Priorities n):ℝ) * harmonic n) +
      (n:ℝ) * ((Fintype.card (Priorities n):ℝ) * (1 / ((n+1:ℝ)*(n+2)))) -
        ∑ i, ∑ P : Priorities n, 1 / (size P Q i + 1) := by
  unfold weighted menuHinge
  simp_rw [mul_sum]
  rw [sum_comm]
  have point (i : Fin n) (P : Priorities n) :
      (∑ k ∈ range (n+1), weight k * hinge k (size P Q i)) =
       (n:ℝ)/(n+2) * (1/size P Q i) + 1 / ((n+1:ℝ)*(n+2)) - 1 / (size P Q i +1) := by
    apply decompose
    · exact_mod_cast (show (0:ℝ) < (menu P Q i).card from size_pos P Q i)
    · simpa using (card_le_univ (menu P Q i))
  have swap (i : Fin n) :
      (∑ k ∈ range (n+1), ∑ P : Priorities n, weight k * hinge k (size P Q i)) =
        ∑ P : Priorities n, ∑ k ∈ range (n+1), weight k * hinge k (size P Q i) :=
    sum_comm
  simp_rw [swap, point, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [inverse_total]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem gap (Q R : Priorities n) :
    expectedProposals R - expectedProposals Q =
     ((n:ℝ)+1) * (weighted Q - weighted R) / Fintype.card (Priorities n) := by
  unfold expectedProposals
  rw [costs_total, costs_total, weighted_exact, weighted_exact, ← sub_div]
  ring

theorem upper_iff (Q R : Priorities n) :
    expectedProposals Q ≤ expectedProposals R ↔ weighted R ≤ weighted Q := by
  have hp : (0:ℝ) < Fintype.card (Priorities n) := by exact_mod_cast Fintype.card_pos
  rw [← sub_nonneg, gap, le_div_iff₀ hp, zero_mul]
  have hn : 0 < (n:ℝ)+1 := by positivity
  rw [← mul_zero ((n:ℝ)+1), mul_le_mul_iff_right₀ hn, sub_nonneg]

theorem upper_of_hinges (Q R : Priorities n)
    (h : ∀ k ≤ n, menuHinge R k ≤ menuHinge Q k) :
    expectedProposals Q ≤ expectedProposals R := by
  rw [upper_iff]
  exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h k
    (Nat.le_of_lt_succ (mem_range.mp hk))) (by unfold weight; positivity)

theorem strict_of_hinges (Q R : Priorities n)
    (h : ∀ k ≤ n, menuHinge R k ≤ menuHinge Q k)
    (hs : ∃ k, 0 < k ∧ k ≤ n ∧ menuHinge R k < menuHinge Q k) :
    expectedProposals Q < expectedProposals R := by
  rw [← not_le, upper_iff, not_le]
  obtain ⟨j,hj,hjn,hsj⟩ := hs
  apply sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left (h k
    (Nat.le_of_lt_succ (mem_range.mp hk))) (by unfold weight; positivity))
  exact ⟨j,mem_range.mpr (by omega),mul_lt_mul_of_pos_left hsj (by unfold weight; positivity)⟩

end
end KnuthMax

end KnuthHingesSource

section KnuthVacantSource

/- Withhold one school. The others invite students who are unassigned or who
prefer the inviting school to their current school. A new recipient must prefer the first offer
to the withheld school. -/

open Finset Function KnuthDA KnuthStableMarriage
namespace KnuthMax.Vacant
variable {n : ℕ}
abbrev MapN (n : ℕ) := Fin n → Fin n
variable {P Q : Priorities n} {w u j : Fin n} {g : MapN n}

def Pending (g : MapN n) (w : Fin n) := univ.filter fun a => g a = w

def Wants (g : MapN n) (w : Fin n) (P : Priorities n) (a u : Fin n) : Prop :=
  g a = w ∨ P a u < P a (g a)

structure Holds (Q : Priorities n) (w : Fin n) (g : MapN n) (P : Priorities n) : Prop where
  unique : ∀ i j, g i ≠ w → g i = g j → i = j
  accepts : ∀ i, g i ≠ w → P i (g i) < P i w
  priority : ∀ i, g i ≠ w → ∀ a, Wants g w P a (g i) → Q (g i) i ≤ Q (g i) a

def FreeSchool (g : MapN n) (u : Fin n) : Prop := ∀ i, g i ≠ u

def Forced (Q : Priorities n) (w : Fin n) (P : Priorities n) : Prop :=
  ∃ a, menu P Q a = {w}

theorem unseen (h : Holds Q w g P) : ∃ i, g i = w := by
  by_contra! hn
  have inj : Injective g := fun i j he => h.unique i j (hn i) he
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj w
  exact hn i hi

theorem finish (h : Holds Q w g P) (hall : ∀ u, u ≠ w → ¬ FreeSchool g u) :
    Forced Q w P ∧ (Pending g w).card = 1 := by
  obtain ⟨a,ha⟩ := unseen h
  have sur : Surjective g := by
    intro v
    by_cases hv : v = w
    · exact ⟨a,ha.trans hv.symm⟩
    exact not_forall_not.mp (hall v hv)
  have inj := (Finite.surjective_iff_bijective.mp sur).1
  have hn (i : Fin n) (hi : i ≠ a) : g i ≠ w := fun he => hi (inj (he.trans ha.symm))
  have hp : Pending g w = {a} := by
    ext i
    simp only [Pending,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun he => inj (he.trans ha.symm),fun he => he.symm ▸ ha⟩
  refine ⟨⟨a,?_⟩,by simp [hp]⟩
  have only (v : Fin n) (hv : v ∈ menu P Q a) : v = w := by
    obtain ⟨R,hr,hs⟩ := mem_menu.mp hv
    let r := fun i => (R i (g i)).val+1
    have cert : Certificate ⟨R,Q⟩ r := by
      refine fun i => ⟨g i,rfl,fun j hj => ?_⟩
      change Q (g i) i ≤ Q (g i) j
      change (R j (g i)).val < (R j (g j)).val+1 at hj
      by_cases hij : i = j
      · rw [hij]
      by_cases hi : i = a
      · subst i
        rw [hr j (Ne.symm hij),ha] at hj
        have hx := h.accepts j (hn j (Ne.symm hij))
        omega
      apply h.priority i (hn i hi)
      by_cases hj' : j = a
      · exact Or.inl (hj'.symm ▸ ha)
      rw [hr j hj'] at hj
      have hne := (P j).injective.ne (inj.ne hij)
      exact Or.inr (by omega)
    choose x hx using seat R Q
    obtain ⟨i,hi⟩ := Finite.surjective_of_injective (seat_injective hx) w
    have hia : i = a := by
      by_contra hin
      have hl : ranks R Q i ≤ (R i (g i)).val+1 := least_result cert i
      have he := (hx i).1
      rw [hi] at he
      have hh : R i (g i) < R i w := by rw [hr i hin]; exact h.accepts i (hn i hin)
      omega
    subst i
    have h1 := (hx a).1
    have h2 := hs.1
    rw [hi] at h1
    exact (R a).injective (Fin.ext (by omega))
  obtain ⟨v,hv,_⟩ := (menu_minimum P Q a).1
  exact eq_singleton_iff_unique_mem.mpr ⟨only v hv ▸ hv,only⟩

theorem extend (h : Holds Q w g P) (hu : u ≠ w) (free : FreeSchool g u)
    (hj : Wants g w P j u) (top : ∀ a, Wants g w P a u → Q u j ≤ Q u a)
    (better : P j u < P j w) : Holds Q w (update g j u) P := by
  have weak : P j u ≤ P j (g j) := by
    rcases hj with he | he
    · rw [he]; exact better.le
    exact he.le
  have sub (a v) (ha : Wants (update g j u) w P a v) : Wants g w P a v := by
    by_cases he : a = j
    · subst a
      simp only [Wants,update_self,hu,false_or] at ha
      exact Or.inr (lt_of_lt_of_le ha weak)
    simpa only [Wants,update_of_ne he] using ha
  constructor
  · intro i b hi he
    by_cases e : i = j
    · subst i; by_contra hn
      rw [update_self,update_of_ne (Ne.symm hn)] at he
      exact free b he.symm
    rw [update_of_ne e] at he hi
    by_cases f : b = j
    · subst b; rw [update_self] at he; exact False.elim (free i he)
    rw [update_of_ne f] at he
    exact h.unique i b hi he
  · intro i hi
    by_cases e : i = j
    · subst i; rw [update_self]; exact better
    rw [update_of_ne e] at hi ⊢
    exact h.accepts i hi
  · intro i hi a ha
    have orig := sub _ _ ha
    by_cases e : i = j
    · subst i; rw [update_self] at orig ⊢; exact top a orig
    rw [update_of_ne e] at orig hi ⊢
    exact h.priority i hi a orig

def fuel (g : MapN n) (w : Fin n) (P : Priorities n) : ℕ :=
  ∑ i, if g i = w then n else (P i (g i)).val

lemma progress (hu : u ≠ w) (hj : Wants g w P j u) :
    fuel (update g j u) w P < fuel g w P := by
  unfold fuel
  apply sum_lt_sum
  · intro i _
    by_cases h : i = j
    · subst i
      rw [update_self,ite_eq_right hu]
      split
      · exact (P j u).isLt.le
      next hn => exact (hj.resolve_left hn).le
    rw [update_of_ne h]
  · refine ⟨j,mem_univ j,?_⟩
    rw [update_self,ite_eq_right hu]
    split
    · exact (P j u).isLt
    next hn => exact hj.resolve_left hn

end KnuthMax.Vacant

end KnuthVacantSource

section KnuthVacantCountSource

/- Each new recipient costs one half of the remaining profiles. Later
invitations to a previous recipient do not cost any profiles. -/
open Finset Function KnuthDA KnuthStableMarriage
namespace KnuthMax.Vacant
noncomputable section
variable {n : ℕ} {P Q : Priorities n} {w u j : Fin n} {g : MapN n}
variable {S : Finset (Priorities n)}
open Classical

def weight (Q : Priorities n) (w : Fin n) (P : Priorities n) : ℝ :=
  if Forced Q w P then 1 else 0

def Closed (g : MapN n) (w : Fin n) (S : Finset (Priorities n)) : Prop :=
  ∀ P ∈ S, ∀ i, g i = w → ∀ σ, update P i σ ∈ S

def views (g : MapN n) (w : Fin n) (P : Priorities n) : Priorities n :=
  fun i => if g i = w then Equiv.refl _ else P i

def flip (a u w : Fin n) (P : Priorities n) : Priorities n :=
  update P a ((Equiv.swap u w).trans (P a))

lemma half (h : ∀ P ∈ S, ∀ σ, update P j σ ∈ S) (hu : u ≠ w) :
    (S.filter (fun P => P j u < P j w)).card * 2 = S.card := by
  have inv (R : Priorities n) : flip j u w (flip j u w R) = R := by
    funext i
    by_cases e : i = j
    · subst i; ext; simp [flip]
    simp [flip,e]
  have eq : (S.filter (fun R => R j u < R j w)).card =
      (S.filter (fun R => ¬ R j u < R j w)).card := by
    apply card_bij (fun R _ => flip j u w R)
    · intro R hr
      obtain ⟨hs,hp⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨h R hs _,by simpa [flip] using hp.le⟩
    · intro R _ T _ he
      exact (inv R).symm.trans ((congrArg (flip j u w) he).trans (inv T))
    · intro T hT
      obtain ⟨hs,hp⟩ := mem_filter.mp hT
      have hel := lt_of_le_of_ne (le_of_not_gt hp) ((T j).injective.ne hu.symm)
      exact ⟨flip j u w T,mem_filter.mpr ⟨h T hs _, by simpa [flip] using hel⟩,inv T⟩
  rw [mul_two]
  exact (congrArg ((S.filter (fun R => R j u < R j w)).card + ·) eq).trans (card_filter_add_card_filter_not _)

lemma same_view {R : Priorities n} (hv : views g w R = views g w P) (i v : Fin n) :
    Wants g w R i v ↔ Wants g w P i v := by
  by_cases e : g i = w
  · simp [Wants,e]
  have eq : R i = P i := by simpa [views,e] using congrFun hv i
  rw [Wants,Wants,eq]

lemma next_closed (hc : Closed g w S) (hu : u ≠ w) :
    Closed (update g j u) w (S.filter (fun R => R j u < R j w)) := by
  intro R h i hi σ
  obtain ⟨hs,ht⟩ := mem_filter.mp h
  have ne : i ≠ j := fun e => hu (by subst i; simpa using hi)
  rw [update_of_ne ne] at hi
  exact mem_filter.mpr ⟨hc R hs i hi σ,by rw [update_of_ne ne.symm]; exact ht⟩

lemma price (hc : Closed g w S) (hu : u ≠ w) (h : ∀ R ∈ S, Holds Q w g R)
    (hj : ∀ R ∈ S, Wants g w R j u) :
    (S.filter (fun R => R j u < R j w)).card * 2 ^ (Pending g w).card =
      S.card * 2 ^ (Pending (update g j u) w).card := by
  by_cases he : g j = w
  · have eq : Pending (update g j u) w = (Pending g w).erase j := by
      ext i
      by_cases hi : i = j
      · subst i; simp [Pending,hu]
      simp [Pending,hi]
    have hp : j ∈ Pending g w := by simp [Pending,he]
    have ce := card_erase_add_one hp
    rw [eq,← ce,pow_succ,← half (j := j) (fun R hr => hc R hr j he) hu]
    ring
  · have eq : Pending (update g j u) w = Pending g w := by
      ext i
      by_cases hi : i = j
      · subst i; simp [Pending,hu,he]
      simp [Pending,hi]
    have ht : ∀ R ∈ S, R j u < R j w := fun R hr =>
      lt_trans ((hj R hr).resolve_left he) ((h R hr).accepts j he)
    rw [eq,filter_true_of_mem ht]

theorem count_aux (Q : Priorities n) (w : Fin n) (t : ℕ) (g : MapN n)
    (S : Finset (Priorities n)) (hc : Closed g w S)
    (h : ∀ R ∈ S, Holds Q w g R) (hf : ∀ R ∈ S, fuel g w R < t) :
    2 * (S.card : ℝ) ≤ 2 ^ (Pending g w).card * ∑ R ∈ S, weight Q w R := by
  induction t generalizing g S with
  | zero =>
    have he : S = ∅ := eq_empty_of_forall_notMem (fun R hr => Nat.not_lt_zero _ (hf R hr))
    simp [he]
  | succ t ih =>
    let key := views g w
    have hm : ∀ R ∈ S, key R ∈ S.image key := fun R hr => mem_image_of_mem _ hr
    rw [show 2 * (S.card:ℝ) = ∑ _R ∈ S, (2:ℝ) by simp [mul_comm],
        ← sum_fiberwise_of_maps_to hm (fun _ => (2:ℝ)),
        ← sum_fiberwise_of_maps_to hm (weight Q w),mul_sum]
    apply sum_le_sum
    intro π hπ
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hπ
    let T := S.filter fun R => key R = key P
    have sub : T ⊆ S := filter_subset _ _
    have ct : Closed g w T := by
      intro R hr i hi σ
      obtain ⟨hs,hv⟩ := mem_filter.mp hr
      refine mem_filter.mpr ⟨hc R hs i hi σ,Eq.trans ?_ hv⟩
      funext b
      by_cases e : b = i
      · subst b; simp [key,views,hi]
      simp [key,views,e]
    change (∑ _R ∈ T, (2:ℝ)) ≤ _ * ∑ R ∈ T, weight Q w R
    by_cases ha : ∀ u, u ≠ w → ¬ FreeSchool g u
    · have hh := (finish (h P hP) ha).2
      rw [hh,pow_one,mul_sum]
      exact sum_le_sum fun R hr => by rw [weight,ite_eq_left (finish (h R (sub hr)) ha).1,mul_one]
    push Not at ha
    obtain ⟨u,hu,free⟩ := ha
    let A := univ.filter fun i => Wants g w P i u
    obtain ⟨a,ha⟩ := unseen (h P hP)
    have ha' : a ∈ A := mem_filter.mpr ⟨mem_univ _,Or.inl ha⟩
    obtain ⟨j,hj,top⟩ := exists_min_image A (Q u) ⟨a,ha'⟩
    have hs (R) (hr : R ∈ T) (i) := same_view (mem_filter.mp hr).2 i u
    have want (R) (hr : R ∈ T) : Wants g w R j u :=
      (hs R hr j).mpr (mem_filter.mp hj).2
    let V := T.filter fun R => R j u < R j w
    have sub' : V ⊆ T := filter_subset _ _
    have hv (R) (hr : R ∈ V) : Holds Q w (update g j u) R := by
      obtain ⟨ht,better⟩ := mem_filter.mp hr
      exact extend (h R (sub ht)) hu free (want R ht)
        (fun i hi => top i (mem_filter.mpr ⟨mem_univ _,(hs R ht i).mp hi⟩)) better
    have ht (R) (hr : R ∈ V) : fuel (update g j u) w R < t :=
      lt_of_lt_of_le (progress hu (want R (sub' hr))) (Nat.le_of_lt_succ (hf R (sub (sub' hr))))
    have ihv := ih _ V (next_closed ct hu) hv ht
    have hp : (V.card : ℝ) * 2 ^ (Pending g w).card =
        (T.card : ℝ) * 2 ^ (Pending (update g j u) w).card := by
      exact_mod_cast (price ct hu (fun R hr => h R (sub hr)) want)
    have le : (∑ R ∈ V, weight Q w R) ≤ ∑ R ∈ T, weight Q w R :=
      sum_le_sum_of_subset_of_nonneg sub' (fun R _ _ => by unfold weight; split <;> norm_num)
    rw [sum_const,nsmul_eq_mul,mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left le (by positivity))
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2 ^ (Pending (update g j u) w).card by positivity)
    calc
      _ = 2 ^ (Pending g w).card * (2 * (V.card:ℝ)) := by
        rw [mul_assoc,← hp]; ring
      _ ≤ 2 ^ (Pending g w).card * (2 ^ (Pending (update g j u) w).card * ∑ R ∈ V, weight Q w R) :=
        mul_le_mul_of_nonneg_left ihv (by positivity)
      _ = _ := by ring

end
end KnuthMax.Vacant

end KnuthVacantCountSource

section KnuthFlatSource

/- Rigidity of the circular priority order. Each assignment is written from schools to students. -/
open Finset
namespace KnuthFlat
variable {n : ℕ}
abbrev ListQ (n : ℕ) := Fin n → Equiv.Perm (Fin n)

def before (q : Equiv.Perm (Fin n)) (i j : Fin n) : ℤ :=
  if q i < q j then 1 else 0

def seats (Q : ListQ n) (μ : Equiv.Perm (Fin n)) (i : Fin n) : ℤ :=
  ∑ w, before (Q w) i (μ w)

def Flat (Q : ListQ n) : Prop :=
  ∀ μ i j, seats Q μ i = seats Q μ j

def CommonCircle (Q : ListQ n) : Prop :=
  ∀ v w i j, Q v i - Q v j = Q w i - Q w j

def EqualRanks (Q : ListQ n) : Prop :=
  ∀ i j, (∑ w, ((Q w i).val : ℤ)) = ∑ w, ((Q w j).val : ℤ)

lemma before_sum (q : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ i, before q i j = ((q j).val : ℤ) := by
  unfold before
  rw [Equiv.sum_comp q (fun i => if i < q j then (1:ℤ) else 0)]
  rw [← sum_filter]
  have eq : univ.filter (fun i => i < q j) = Iio (q j) := by ext; simp
  simp [eq]

lemma distance (q : Equiv.Perm (Fin n)) (i j : Fin n) :
    ((q i - q j).val : ℤ) =
      (q i).val - (q j).val + (n:ℤ) * before q i j := by
  rw [Fin.intCast_val_sub_eq_sub_add_ite,before]
  by_cases h : q i < q j
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h]

lemma prescribed {u v a b : Fin n} (hu : u ≠ v) (ha : a ≠ b) :
    ∃ μ : Equiv.Perm (Fin n), μ u = a ∧ μ v = b := by
  let τ := Equiv.swap u a
  have hx : τ u = a := by simp [τ]
  have hv : a ≠ τ v := hx ▸ τ.injective.ne hu
  refine ⟨τ.trans (Equiv.swap (τ v) b),?_,?_⟩
  · simp only [Equiv.trans_apply,hx,Equiv.swap_apply_of_ne_of_ne hv ha]
  · simp

lemma rectangle (f : Fin n → Fin n → ℤ)
    (h : ∀ μ : Equiv.Perm (Fin n), ∑ w, f w (μ w) = 0) (u v a b : Fin n) :
    f u a - f u b = f v a - f v b := by
  by_cases huv : u = v
  · rw [huv]
  by_cases hab : a = b
  · rw [hab]; simp
  obtain ⟨μ,hu,hv⟩ := prescribed huv hab
  let τ := (Equiv.swap u v).trans μ
  have hs : (∑ w, (f w (μ w) - f w (τ w))) =
      ∑ w : Fin n, ((if w = u then f u a - f u b else 0) +
                      (if w = v then f v b - f v a else 0)) := by
    apply sum_congr rfl
    intro w _
    by_cases hwu : w = u
    · subst w; simp [τ,hu,hv,huv]
    by_cases hwv : w = v
    · subst w; simp [τ,hu,hv,hwu]
    simp [τ,hwu,hwv,Equiv.swap_apply_of_ne_of_ne hwu hwv]
  rw [sum_sub_distrib,h,h,sum_add_distrib] at hs
  simp at hs
  omega

theorem circle_of_flat {Q : ListQ n} (h : Flat Q) : CommonCircle Q := by
  intro v w a b
  have hstep (x : Fin n) :
      before (Q v) x a - before (Q v) x b - (before (Q v) a a - before (Q v) a b) =
      before (Q w) x a - before (Q w) x b - (before (Q w) a a - before (Q w) a b) := by
    have H := rectangle (fun u i => before (Q u) x i - before (Q u) a i)
      (fun μ => by rw [sum_sub_distrib]; exact sub_eq_zero.mpr (h μ x a)) v w a b
    omega
  have hs := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun x _ => hstep x)
  simp only [sum_sub_distrib,before_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have ha (q : Equiv.Perm (Fin n)) : before q a a = 0 := by simp [before]
  simp only [ha,mul_zero,zero_sub,sub_neg_eq_add] at hs
  apply Fin.ext
  suffices ((Q v a - Q v b).val : ℤ) = ((Q w a - Q w b).val : ℤ) by omega
  rw [distance,distance]
  exact hs

lemma distance_sum (Q : ListQ n) (h : CommonCircle Q) (μ : Equiv.Perm (Fin n)) (i : Fin n) :
    (∑ w, ((Q w i).val : ℤ)) - (∑ w, ((Q w (μ w)).val : ℤ)) +
      (n:ℤ) * seats Q μ i = ∑ k : Fin n, (k.val : ℤ) := by
  have := NeZero.of_pos i.pos
  let e := μ.trans ((Q i).trans ((Equiv.neg (Fin n)).trans (finCycle (Q i i))))
  calc
    _ = ∑ w, ((Q w i - Q w (μ w)).val : ℤ) := by
      simp_rw [distance,sum_add_distrib,sum_sub_distrib,← mul_sum]; rfl
    _ = ∑ w, ((e w).val : ℤ) := by
      refine sum_congr rfl fun w _ => ?_
      rw [h w i]
      simp [e,sub_eq_neg_add]
    _ = _ := Equiv.sum_comp e (fun k => (k.val:ℤ))

theorem flat_iff (Q : ListQ n) : Flat Q ↔ CommonCircle Q ∧ EqualRanks Q := by
  constructor
  · intro hf
    have hc := circle_of_flat hf
    refine ⟨hc,fun i j => ?_⟩
    have hi := distance_sum Q hc (Equiv.refl _) i
    rw [hf _ i j] at hi
    exact sub_left_inj.mp (add_right_cancel (hi.trans (distance_sum Q hc _ j).symm))
  · rintro ⟨hc,hr⟩ μ i j
    have hi := distance_sum Q hc μ i
    rw [hr i j] at hi
    have he := add_left_cancel (hi.trans (distance_sum Q hc μ j).symm)
    exact mul_left_cancel₀ (show (n:ℤ) ≠ 0 by have h := i.pos; omega) he

def Circular (Q : ListQ n) : Prop :=
  ∃ men women : Equiv.Perm (Fin n), ∀ j k, Q (women j) (men (finCycle j k)) = k

theorem circular_flat [NeZero n] {Q : ListQ n} (h : Circular Q) : Flat Q := by
  obtain ⟨m,w,H⟩ := h
  have rank (j i : Fin n) : Q (w j) (m i) = i-j := by
    simpa [finCycle_apply] using H j (i-j)
  rw [flat_iff]
  constructor
  · intro u v a b
    obtain ⟨i,rfl⟩ := w.surjective u
    obtain ⟨j,rfl⟩ := w.surjective v
    obtain ⟨x,rfl⟩ := m.surjective a
    obtain ⟨y,rfl⟩ := m.surjective b
    simp only [rank,sub_sub_sub_cancel_right]
  · have hs (a : Fin n) : (∑ u, ((Q u a).val : ℤ)) = ∑ k : Fin n, (k.val : ℤ) := by
      obtain ⟨i,rfl⟩ := m.surjective a
      rw [← Equiv.sum_comp w (fun u => ((Q u (m i)).val:ℤ))]
      simp_rw [rank]
      simpa [sub_eq_neg_add] using
        (Equiv.sum_comp ((Equiv.neg (Fin n)).trans (finCycle i)) (fun k => (k.val:ℤ)))
    exact fun i j => (hs i).trans (hs j).symm

theorem flat_circular [NeZero n] {Q : ListQ n} (h : Flat Q) : Circular Q := by
  obtain ⟨hc,hr⟩ := (flat_iff Q).mp h
  let top : Fin n → Fin n := fun w => (Q w).symm 0
  have surj : Function.Surjective top := by
    intro a
    by_contra! hn
    let b := (Q 0).symm (Q 0 a - 1)
    have ha (w : Fin n) : Q w a ≠ 0 := by
      intro hz
      apply hn w
      simp [top,← hz]
    have hb (w : Fin n) : ((Q w b).val:ℤ) < (Q w a).val := by
      have hw := hc w 0 b a
      simp [b] at hw
      have he : Q w b = Q w a - 1 := by
        rw [← sub_add_cancel (Q w b) (Q w a), hw, sub_eq_neg_add]
      rw [he]
      have h0 : (Q w a).val ≠ 0 := fun he => ha w (Fin.ext he)
      have hn' := (Q w a).isLt
      have h1 : (1:Fin n).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
      have hle : (1:Fin n) ≤ Q w a := by omega
      rw [Fin.intCast_val_sub_eq_sub_add_ite, ite_eq_left hle,h1]
      omega
    exact (ne_of_lt (sum_lt_sum (fun w _ => (hb w).le) ⟨a,mem_univ a,hb a⟩)) (hr b a)
  let t := Equiv.ofBijective top (Finite.surjective_iff_bijective.mp surj)
  let m := (Q 0).symm
  refine ⟨m,m.trans t.symm,?_⟩
  intro j k
  let w := t.symm (m j)
  have ht : Q w (m j) = 0 := by
    have htw : (Q w).symm 0 = m j := t.apply_symm_apply (m j)
    rw [← htw, Equiv.apply_symm_apply]
  have he := hc w 0 (m (finCycle j k)) (m j)
  rw [ht,sub_zero] at he
  simpa [m] using he

theorem characterization [NeZero n] (Q : ListQ n) : Flat Q ↔ Circular Q :=
  ⟨flat_circular,circular_flat⟩

end KnuthFlat

end KnuthFlatSource

section KnuthOneSource

/- Singleton menus. Schools with distinct first choices can be
numbered so that school i puts student i first. -/
open Finset KnuthDA KnuthStableMarriage StableMarriage Function
namespace KnuthMax
variable {n : ℕ} {Q P : Priorities n}

def Aligned (Q : Priorities n) : Prop := ∀ i j, Q i i ≤ Q i j
def Home (P : Priorities n) (a : Fin n) : Prop := ∀ j, j ≠ a → P j j < P j a

lemma aligned_cyclic : Aligned (cyclicPriorities n) := by
  intro i j
  have := NeZero.of_pos i.pos
  simp [cyclicPriorities]

lemma owns (hq : Aligned Q) (P : Priorities n) (a : Fin n) :
    ranks P Q a ≤ (P a a).val + 1 := by
  by_contra! h
  choose g hg using seat P Q
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective (seat_injective hg) a
  have hs : Seat P Q i a := hi ▸ hg i
  have he := (Q a).injective (le_antisymm (hs.2 a (by omega)) (hq a i))
  subst i
  have := hs.1
  omega

lemma home_only (hq : Aligned Q) {a : Fin n} (hh : Home P a) :
    menu P Q a = {a} := by
  have key (w : Fin n) (hw : w ∈ menu P Q a) : w = a := by
    obtain ⟨R,hr,hs⟩ := mem_menu.mp hw
    choose g hg using seat R Q
    obtain ⟨i,hi⟩ := Finite.surjective_of_injective (seat_injective hg) a
    have hs' : Seat R Q i a := hi ▸ hg i
    by_cases ha : i = a
    · subst i
      have h1 := hs.1
      have h2 := hs'.1
      exact (R a).injective (Fin.ext (by omega))
    have hp := owns hq R i
    have ht : R i i < R i a := by rw [hr i ha]; exact hh i ha
    have := hs'.1
    omega
  obtain ⟨w,hw,_⟩ := (menu_minimum P Q a).1
  exact eq_singleton_iff_unique_mem.mpr ⟨key w hw ▸ hw,key⟩

lemma proposal_time (p : Profile n) (a : Fin n) (t k : ℕ) (h : k < (run p t).next a) :
    ∃ u, pick (run p u) = some a ∧ (run p u).next a = k := by
  induction t with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ t ih =>
    by_cases hp : k < (run p t).next a
    · exact ih hp
    rw [run_succ] at h
    cases e : pick (run p t) with
    | none => rw [idle p e] at h; contradiction
    | some b =>
      rw [next_step p e] at h
      by_cases hab : a = b
      · subst b
        rw [update_self] at h
        exact ⟨t,e,by omega⟩
      · rw [update_of_ne hab] at h; contradiction

def Forward (Q : Priorities n) (a : Fin n) (r : Equiv.Perm (Fin n)) : Prop :=
  ∀ w j, w ≠ a → Q w j < Q w a → r w ≤ r j

lemma forced_home {a : Fin n} {r : Equiv.Perm (Fin n)} (hf : Forward Q a r)
    (hs : menu P Q a = {a}) : Home P a := by
  let l : Fin n := ⟨n-1,by have := a.pos; omega⟩
  let R : Priorities n := update P a (Equiv.swap a l)
  have hR : SameOthers P R a := fun j hj => update_of_ne hj _ _
  have he : (R a a).val = n-1 := by simp [R,l]
  obtain ⟨w,hw,hh⟩ := (menu_minimum R Q a).1
  rw [← menu_independent hR,hs,mem_singleton] at hw
  subst w
  obtain ⟨t,ht,hnext⟩ := proposal_time ⟨R,Q⟩ a (n*n) (n-1)
    (show n-1 < ranks R Q a by omega)
  let s := run ⟨R,Q⟩ t
  have ha := (picked ht).2
  have g := good ⟨R,Q⟩ t
  have f := faithful ⟨R,Q⟩ t
  have fill (u : Fin n) (hu : u ≠ a) :
      ∃ b, s.held u = some b ∧ b ≠ a ∧ r u ≤ r b := by
    have hne := (R a).injective.ne hu
    have hb : (R a u).val < s.next a := by change _ < (run ⟨R,Q⟩ t).next a; omega
    obtain ⟨b,hb',hle⟩ := f.best u a hb
    have hn : b ≠ a := fun eq => ha u (eq ▸ hb')
    exact ⟨b,hb',hn,hf u b hu (lt_of_le_of_ne hle ((Q u).injective.ne hn))⟩
  have exists_map (u : Fin n) :
      ∃ b, (u = a → b = a) ∧ (u ≠ a → s.held u = some b ∧ b ≠ a) ∧ r u ≤ r b := by
    by_cases hu : u = a
    · exact ⟨u,fun _ => hu,fun h => False.elim (h hu),le_rfl⟩
    obtain ⟨b,hb,hba,hle⟩ := fill u hu
    exact ⟨b,fun h => False.elim (hu h),fun _ => ⟨hb,hba⟩,hle⟩
  choose x hx hx' hle using exists_map
  have inj : Injective x := by
    intro u v huv
    by_cases hu : u = a
    · by_contra h
      exact (hx' v (by omega)).2 (huv ▸ hx u hu)
    by_cases hv : v = a
    · exact False.elim ((hx' u hu).2 (huv.symm ▸ hx v hv))
    exact g.uniq u v (x v) (huv ▸ (hx' u hu).1) (hx' v hv).1
  let e := Equiv.ofBijective x ⟨inj,Finite.surjective_of_injective inj⟩
  have ident (u : Fin n) : x u = u := by
    by_contra hn
    have bad : (∑ j, (r j).val) < ∑ j, (r (e j)).val :=
      sum_lt_sum (fun j _ => hle j) ⟨u,mem_univ u,
        show r u < r (x u) from lt_of_le_of_ne (hle u) (r.injective.ne (Ne.symm hn))⟩
    exact bad.ne (Equiv.sum_comp e (fun j => (r j).val)).symm
  obtain ⟨v,hv⟩ := seat_exists g ha
  have hva : v = a := by
    by_contra hn
    obtain ⟨b,hb,_⟩ := fill v hn
    exact Option.some_ne_none b (hb.symm.trans ((mem_vacant _ _).mp hv))
  subst v
  intro j hj
  have hs' := (hx' j hj).1
  rw [ident] at hs'
  have h1 : (R j j).val + 1 = s.next j := f.last j j hs'
  have h2 : s.next j ≤ (R j a).val := valid ⟨R,Q⟩ t a hv j
  rw [hR j hj] at h1 h2
  omega

lemma forward_cyclic (a : Fin n) : Forward (cyclicPriorities n) a (finCycle a).symm := by
  intro w j hw h
  have := NeZero.of_pos a.pos
  change j - w < a - w at h
  change w - a ≤ j - a
  have h1 := Fin.intCast_val_sub_eq_sub_add_ite j w
  have h2 := Fin.intCast_val_sub_eq_sub_add_ite a w
  have h3 := Fin.intCast_val_sub_eq_sub_add_ite w a
  have h4 := Fin.intCast_val_sub_eq_sub_add_ite j a
  split_ifs at * <;> omega

theorem cyclic_singleton (P : Priorities n) (a : Fin n) :
    menu P (cyclicPriorities n) a = {a} ↔ Home P a :=
  ⟨forced_home (forward_cyclic a),home_only aligned_cyclic⟩

lemma own_mem (hq : Aligned Q) (P : Priorities n) (a : Fin n) : a ∈ menu P Q a := by
  have := NeZero.of_pos a.pos
  let R : Priorities n := update P a (Equiv.swap a 0)
  have hR : SameOthers P R a := fun j hj => update_of_ne hj _ _
  have he : R a a = 0 := by simp [R]
  obtain ⟨w,hw⟩ := seat R Q a
  have h1 := hw.1
  have h2 := owns hq R a
  simp only [he,Fin.val_zero] at h2
  have ha : w = a := (R a).injective (by rw [he]; apply Fin.ext; simp only [Fin.val_zero]; omega)
  subst w
  exact mem_menu.mpr ⟨R,hR,hw⟩

lemma hinge_two (hq : Aligned Q) (P : Priorities n) (a : Fin n) :
    hinge 2 (size P Q a) = if menu P Q a = {a} then 1 else 0 := by
  have h1 := own_mem hq P a
  unfold size hinge
  by_cases he : menu P Q a = {a}
  · norm_num [he]
  have h2 : 2 ≤ (menu P Q a).card := by
    by_contra! hn
    apply he
    have hu : (menu P Q a).card = 1 := by have := card_pos.mpr ⟨a,h1⟩; omega
    obtain ⟨b,hb⟩ := card_eq_one.mp hu
    rw [hb] at h1 ⊢
    rw [mem_singleton.mp h1]
  rw [ite_eq_right he, max_eq_right]
  apply sub_nonpos.mpr
  apply (div_le_one (by have := card_pos.mpr ⟨a,h1⟩; positivity)).mpr
  exact_mod_cast h2

lemma two_point (hq : Aligned Q) (P : Priorities n) (a : Fin n) :
    hinge 2 (size P (cyclicPriorities n) a) ≤ hinge 2 (size P Q a) := by
  rw [hinge_two aligned_cyclic,hinge_two hq]
  split
  next he => rw [ite_eq_left (home_only hq ((cyclic_singleton P a).mp he))]
  next => split <;> norm_num

theorem two_min (hq : Aligned Q) :
    menuHinge (cyclicPriorities n) 2 ≤ menuHinge Q 2 :=
  sum_le_sum fun i _ => sum_le_sum fun P _ => two_point hq P i

theorem flat_upstream (hn : 1 ≤ n) (R : Priorities n) :
    KnuthFlat.Flat R ↔ IsCyclic R := by
  have := NeZero.of_pos (show 0 < n from hn)
  exact KnuthFlat.characterization R

end KnuthMax

end KnuthOneSource

section KnuthTurnsSource

/- Triple orientations force a common circular order. -/
open KnuthDA KnuthStableMarriage Finset
namespace KnuthMax
variable {n : ℕ} {Q : Priorities n}

/-- No pair of schools ranks each other's first choice above the same third student. -/
def Turns (Q : Priorities n) : Prop :=
  ∀ a b c, a ≠ b → Q a b < Q a c → Q b c < Q b a

lemma first_lt (hq : Aligned Q) {a b : Fin n} (h : a ≠ b) : Q a a < Q a b :=
  lt_of_le_of_ne (hq a b) ((Q a).injective.ne h)

lemma turn_twice (_hq : Aligned Q) (ht : Turns Q) {a b c : Fin n}
    (hab : a ≠ b) (hbc : Q a b < Q a c) : Q c a < Q c b :=
  ht b c a (fun h => by rw [h] at hbc; exact lt_irrefl _ hbc) (ht a b c hab hbc)

lemma cut_order (hq : Aligned Q) (ht : Turns Q) (v a x y : Fin n)
    (h : Q v x - Q v a < Q v y - Q v a) : Q a x < Q a y := by
  have := NeZero.of_pos x.pos
  by_cases va : v = a
  · subst v
    have hz : Q a a = 0 := le_antisymm (by simpa using hq a ((Q a).symm 0)) (Fin.zero_le _)
    simpa [hz] using h
  have hxy : x ≠ y := fun e => by rw [e] at h; exact lt_irrefl _ h
  by_cases xa : x = a
  · subst x; exact first_lt hq hxy
  have hxa := (Q v).injective.ne xa
  have h1 := Fin.intCast_val_sub_eq_sub_add_ite (Q v x) (Q v a)
  have h2 := Fin.intCast_val_sub_eq_sub_add_ite (Q v y) (Q v a)
  have case3 : (Q v a < Q v x ∧ Q v x < Q v y) ∨
      (Q v x < Q v y ∧ Q v y < Q v a) ∨ (Q v y < Q v a ∧ Q v a < Q v x) := by
    split_ifs at h1 h2 <;> omega
  rcases case3 with ⟨hax,hxy'⟩ | ⟨hxy',hya⟩ | ⟨hya,hax⟩
  · have vx : v ≠ x := fun he => by rw [← he] at hax; exact hax.not_ge (hq v a)
    exact turn_twice hq ht hxy (lt_trans (ht v x y vx hxy') (turn_twice hq ht va hax))
  · have vy : v ≠ y := fun he => by rw [← he] at hxy'; exact hxy'.not_ge (hq v x)
    have hya' := ht v y a vy hya
    have ya : y ≠ a := fun he => by rw [he] at hya; exact lt_irrefl _ hya
    by_cases vx : v = x
    · subst x; exact ht y a v ya hya'
    exact ht y a x ya (lt_trans hya' (turn_twice hq ht vx hxy'))
  · have hx := ht v a x va hax
    by_cases vy : v = y
    · subst y; exact hx
    exact lt_trans hx (turn_twice hq ht vy hya)

lemma rank_identity (hq : Aligned Q) (ht : Turns Q) (v a b : Fin n) :
    Q v b - Q v a = Q a b := by
  let e := (Q v).trans (finCycle (Q v a)).symm
  have same (x : Fin n) : e x < e b ↔ Q a x < Q a b := by
    refine ⟨cut_order hq ht v a x b,fun h => ?_⟩
    rcases lt_trichotomy (e x) (e b) with hlt | he | hgt
    · exact hlt
    · exact False.elim (h.ne (congrArg (Q a) (e.injective he)))
    · exact False.elim (h.not_ge (cut_order hq ht v a b x hgt).le)
  have eq : ((e b).val:ℤ) = ((Q a b).val:ℤ) := by
    rw [← KnuthFlat.before_sum e b,← KnuthFlat.before_sum (Q a) b]
    apply sum_congr rfl
    intro x _
    simp [KnuthFlat.before,same]
  change e b = Q a b
  exact Fin.ext (by omega)

theorem turns_cyclic (hq : Aligned Q) (ht : Turns Q) (hn : 1 ≤ n) : IsCyclic Q := by
  have := NeZero.of_pos (show 0 < n from hn)
  let m := (Q 0).symm
  refine ⟨m,m,fun j k => ?_⟩
  rw [← rank_identity hq ht 0]
  simp [m]

lemma forward_of_turns (hq : Aligned Q) (ht : Turns Q) (a : Fin n) : Forward Q a (Q a) := by
  intro w j hw hj
  by_cases he : w = j
  · rw [he]
  exact (turn_twice hq ht he hj).le

theorem two_eq_of_turns (hq : Aligned Q) (ht : Turns Q) :
    menuHinge (cyclicPriorities n) 2 = menuHinge Q 2 := by
  refine sum_congr rfl fun a _ => sum_congr rfl fun P _ => ?_
  have eq : menu P Q a = {a} ↔ Home P a :=
    ⟨forced_home (forward_of_turns hq ht a),home_only hq⟩
  rw [hinge_two aligned_cyclic,hinge_two hq,if_congr ((cyclic_singleton P a).trans eq.symm) rfl rfl]

end KnuthMax

end KnuthTurnsSource

section KnuthTwoStrictSource

/- An exchange of two school owners strictly increases the second hinge for a suitable preference profile. -/
open Finset KnuthDA KnuthStableMarriage
namespace KnuthMax
variable {n : ℕ} {Q P : Priorities n}

lemma block_menu (hq : Aligned Q) (c : Fin n) (g : Equiv.Perm (Fin n))
    (hc : g c = c)
    (hqg : ∀ i, i ≠ c → Q (g i) i ≤ Q (g i) c)
    (hp : ∀ i, i ≠ c → (P i (g i)).val = 0) :
    menu P Q c = {c} := by
  refine eq_singleton_iff_unique_mem.mpr ⟨own_mem hq P c,?_⟩
  intro w hw
  obtain ⟨R,hr,hs⟩ := mem_menu.mp hw
  let r := fun i => (R i (g i)).val + 1
  have h0 (i) (hi : i ≠ c) : (R i (g i)).val = 0 := by rw [hr i hi]; exact hp i hi
  have cert : Certificate ⟨R,Q⟩ r := by
    refine fun i => ⟨g i,rfl,fun j hj => ?_⟩
    change Q (g i) i ≤ Q (g i) j
    by_cases hi : i = c
    · subst i; rw [hc]; exact hq _ _
    by_cases h : j = c
    · subst j; exact hqg i hi
    change (R j (g i)).val < (R j (g j)).val + 1 at hj
    have hh := h0 j h
    have e : i = j := g.injective ((R j).injective (Fin.ext (by omega)))
    rw [e]
  obtain ⟨i,hi⟩ := g.surjective w
  subst w
  by_cases h : i = c
  · rw [h,hc]
  obtain ⟨v,hv⟩ := seat R Q i
  have hle : ranks R Q i ≤ (R i (g i)).val + 1 := least_result cert i
  have hv' := hv.1
  have hzero := h0 i h
  have e : v = g i := (R i).injective (Fin.ext (by omega))
  subst v
  exact False.elim (h (seat_unique hv hs))

lemma exchange_witness (hq : Aligned Q) (hn : 3 ≤ n) (ht : ¬ Turns Q) :
    ∃ (c : Fin n) (P : Priorities n), menu P Q c = {c} ∧ ¬ Home P c := by
  unfold Turns at ht
  push Not at ht
  obtain ⟨a,b,c,hab,hac,hbc⟩ := ht
  have ac : a ≠ c := fun h => by rw [← h] at hac; exact hac.not_ge (hq a b)
  have bc : b ≠ c := fun h => by rw [← h] at hac; exact lt_irrefl _ hac
  let g := Equiv.swap a b
  have hg : g c = c := Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm
  let z : Fin n := ⟨0,by omega⟩
  let o : Fin n := ⟨1,by omega⟩
  obtain ⟨p,hp,hc⟩ := KnuthFlat.prescribed bc (show z ≠ o by simp [z,o])
  let P : Priorities n := fun i => if i = a then p else Equiv.swap (g i) z
  refine ⟨c,P,block_menu hq c g hg ?_ ?_,?_⟩
  · intro i _
    by_cases h : i = a
    · subst i; simpa [g] using hbc
    by_cases h' : i = b
    · subst i; simpa [g] using hac.le
    rw [show g i = i from Equiv.swap_apply_of_ne_of_ne h h']
    exact hq _ _
  · intro i _
    by_cases h : i = a
    · subst i; simp [P,g,hp,z]
    simp [P,h,z]
  · intro h
    have hp' : p a < o := by simpa [P,hc] using h a ac
    have he : p a = z := by
      apply Fin.ext
      change _ = 0
      change (p a).val < 1 at hp'
      omega
    exact hab (p.injective (he.trans hp.symm))

theorem two_strict (hq : Aligned Q) (hn : 3 ≤ n) (h : ¬ IsCyclic Q) :
    menuHinge (cyclicPriorities n) 2 < menuHinge Q 2 := by
  obtain ⟨a,P,hs,nh⟩ := exchange_witness hq hn
    (fun ht => h (turns_cyclic hq ht (by omega)))
  refine sum_lt_sum (fun i _ => sum_le_sum fun R _ => two_point hq R i) ?_
  refine ⟨a,mem_univ _,sum_lt_sum (fun R _ => two_point hq R a) ?_⟩
  refine ⟨P,mem_univ _,?_⟩
  rw [hinge_two aligned_cyclic,hinge_two hq,ite_eq_right (mt (cyclic_singleton P a).mp nh),ite_eq_left hs]
  exact zero_lt_one

end KnuthMax

end KnuthTwoStrictSource

section KnuthVacantTotalSource

/- Summing over withheld schools turns the invitation count into the second hinge. -/
open Finset Function KnuthDA KnuthStableMarriage
namespace KnuthMax.Vacant
open Classical
noncomputable section

variable {n : ℕ} {P Q : Priorities n} {w u j : Fin n}

lemma all_closed (w : Fin n) : Closed (fun _ => w) w (univ : Finset (Priorities n)) :=
  fun _ _ _ _ _ => mem_univ _

lemma empty_holds (Q : Priorities n) (w : Fin n) (R : Priorities n) :
    Holds Q w (fun _ => w) R :=
  ⟨fun _ _ h => False.elim (h rfl), fun _ h => False.elim (h rfl),
    fun _ h => False.elim (h rfl)⟩

lemma fuel_bound (w : Fin n) (g : MapN n) (R : Priorities n) : fuel g w R < n*n+1 := by
  apply Nat.lt_succ_of_le
  calc
    _ ≤ ∑ _ : Fin n, n := sum_le_sum fun a _ => by split; exact le_rfl; exact (R a (g a)).isLt.le
    _ = _ := by simp

theorem count_school (Q : Priorities n) (w : Fin n) :
    2 * (Fintype.card (Priorities n) : ℝ) ≤ 2 ^ n * ∑ R, weight Q w R := by
  simpa [Pending] using count_aux Q w (n*n+1) (fun _ => w) univ (all_closed w)
    (fun R _ => empty_holds Q w R) (fun R _ => fuel_bound w _ R)

lemma individual (Q : Priorities n) (P : Priorities n) (i : Fin n) :
    hinge 2 (size P Q i) = ∑ w, (if menu P Q i = {w} then (1:ℝ) else 0) := by
  by_cases he : (menu P Q i).card = 1
  · obtain ⟨w,hw⟩ := card_eq_one.mp he
    norm_num [hinge,size,hw]
  have hp : 0 < (menu P Q i).card := by exact_mod_cast (show (0:ℝ) < (menu P Q i).card from size_pos P Q i)
  have ht : 2 ≤ (menu P Q i).card := by omega
  have hne (w : Fin n) : menu P Q i ≠ {w} := fun h => he (by simp [h])
  simp only [hne,ite_false,sum_const_zero,hinge,size]
  exact max_eq_right (sub_nonpos.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast ht)))

lemma weight_le (Q : Priorities n) (P : Priorities n) (w : Fin n) :
    weight Q w P ≤ ∑ i, if menu P Q i = {w} then (1:ℝ) else 0 := by
  rw [weight]
  split
  next he =>
    obtain ⟨i,hi⟩ := he
    have h := single_le_sum (s := univ)
      (f := fun j => if menu P Q j = {w} then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) (mem_univ i)
    simpa [hi] using h
  next => exact sum_nonneg fun _ _ => by split <;> norm_num

theorem total_le (Q : Priorities n) :
    ∑ w, ∑ P, weight Q w P ≤ menuHinge Q 2 := by
  unfold menuHinge
  simp_rw [individual]
  rw [sum_comm,sum_comm (f := fun i P => ∑ w, if menu P Q i = {w} then (1:ℝ) else 0)]
  apply sum_le_sum
  intro P _
  rw [sum_comm (f := fun i w => if menu P Q i = {w} then (1:ℝ) else 0)]
  exact sum_le_sum fun w _ => weight_le Q P w

def prefers (a : Fin n) (I : Finset (Fin n)) :=
  (univ : Finset (Priorities n)).filter (fun P => ∀ j ∈ I, P j j < P j a)

lemma home_card (a : Fin n) (I : Finset (Fin n)) (ha : a ∉ I) :
    (prefers a I).card * 2^I.card = Fintype.card (Priorities n) := by
  induction I using Finset.induction_on with
  | empty => simp [prefers]
  | @insert j I hi ih =>
    obtain ⟨haj,hna⟩ := not_or.mp (mt mem_insert.mpr ha)
    have hin : ∀ R ∈ prefers a I, ∀ σ, update R j σ ∈ prefers a I := by
      intro R hr σ
      refine mem_filter.mpr ⟨mem_univ _,fun b hb => ?_⟩
      have hbj : b ≠ j := fun e => hi (e ▸ hb)
      rw [update_of_ne hbj]
      exact (mem_filter.mp hr).2 b hb
    have he : prefers a (insert j I) = (prefers a I).filter (fun P => P j j < P j a) := by
      ext P; simp [prefers,and_comm]
    rw [he,card_insert_of_notMem hi,pow_succ,← ih hna,← half (j := j) hin (Ne.symm haj)]
    ring

lemma home_total (a : Fin n) :
    2^n * (∑ P, hinge 2 (size P (cyclicPriorities n) a)) =
      2 * (Fintype.card (Priorities n):ℝ) := by
  have h (P : Priorities n) : menu P (cyclicPriorities n) a = {a} ↔
      ∀ j ∈ univ.erase a, P j j < P j a := by simp [cyclic_singleton,Home]
  have he : ∑ P, hinge 2 (size P (cyclicPriorities n) a) =
      ((prefers a (univ.erase a)).card:ℝ) := by
    unfold prefers
    simp_rw [hinge_two aligned_cyclic,h]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  have hp := home_card a (univ.erase a) (notMem_erase _ _)
  have hn : (univ.erase a).card + 1 = n := by simp; have := a.pos; omega
  have ht : (2:ℝ)^n = 2^(univ.erase a).card * 2 := by rw [← pow_succ,hn]
  rw [ht,← hp,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem two_all (Q : Priorities n) :
    menuHinge (cyclicPriorities n) 2 ≤ menuHinge Q 2 := by
  refine le_trans ?_ (total_le Q)
  apply sum_le_sum
  intro a _
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n by positivity)
  rw [home_total]
  exact count_school Q a

end
end KnuthMax.Vacant

end KnuthVacantTotalSource

section KnuthCollisionSource

/- Starting at either school in a collision increases the probability of
withholding a seat. This proves strictness even with repeated first choices. -/
open Finset Function KnuthDA KnuthStableMarriage
namespace KnuthMax.Vacant
open Classical
noncomputable section
variable {n : ℕ} {Q : Priorities n} {w u v j : Fin n} {S : Finset (Priorities n)}

lemma start (hu : u ≠ w) (ht : ∀ a, Q u j ≤ Q u a)
    (hc : ∀ P ∈ S, ∀ i, i ≠ j → ∀ σ, update P i σ ∈ S)
    (ha : ∀ P ∈ S, P j u < P j w) :
    2 * (S.card:ℝ) ≤ 2 ^ (n-1) * ∑ P ∈ S, weight Q w P := by
  let g : MapN n := update (fun _ => w) j u
  have h (P) (hP : P ∈ S) : Holds Q w g P :=
    extend (empty_holds Q w P) hu (fun _ => hu.symm) (Or.inl rfl) (fun a _ => ht a) (ha P hP)
  have closed : Closed g w S := fun P hp i hi =>
    hc P hp i (fun e => hu (by subst i; simpa [g] using hi))
  have he : Pending g w = univ.erase j := by
    ext i
    by_cases e : i = j
    · subst i; simp [Pending,g,hu]
    simp [Pending,g,e]
  have hn : (Pending g w).card = n-1 := by rw [he]; simp
  rw [← hn]
  exact count_aux Q w (n*n+1) g S closed h (fun R _ => fuel_bound w g R)

lemma collision (hn : 3 ≤ n) (hu : u ≠ w) (hv : v ≠ w) (huv : u ≠ v)
    (hu' : ∀ a, Q u j ≤ Q u a) (hv' : ∀ a, Q v j ≤ Q v a) :
    2 * (Fintype.card (Priorities n) : ℝ) < 2 ^ n * ∑ P, weight Q w P := by
  let S := (univ : Finset (Priorities n)).filter (fun P => P j u < P j w)
  let T := (univ : Finset (Priorities n)).filter (fun P => P j v < P j w ∧ P j w < P j u)
  have cS : ∀ P ∈ S, ∀ i, i ≠ j → ∀ σ, update P i σ ∈ S := by
    intro P hp i hi σ
    simpa [S,Ne.symm hi] using hp
  have cT : ∀ P ∈ T, ∀ i, i ≠ j → ∀ σ, update P i σ ∈ T := by
    intro P hp i hi σ
    simpa [T,Ne.symm hi] using hp
  have hp := start hu hu' cS (fun P hP => (mem_filter.mp hP).2)
  have ht := start hv hv' cT (fun P hP => (mem_filter.mp hP).2.1)
  let z : Fin n := ⟨0,by omega⟩
  let o : Fin n := ⟨1,by omega⟩
  obtain ⟨p,hv0,hw1⟩ := KnuthFlat.prescribed hv (show z ≠ o by simp [z,o])
  have ne0 : p u ≠ z := hv0 ▸ p.injective.ne huv
  have ne1 : p u ≠ o := hw1 ▸ p.injective.ne hu
  have pT : (0:ℝ) < T.card := by
    have he : p v < p w ∧ p w < p u := by
      rw [hv0,hw1]
      have hz : z.val = 0 := rfl
      have ho : o.val = 1 := rfl
      constructor <;> omega
    exact_mod_cast (card_pos.mpr ⟨fun _ => p,mem_filter.mpr ⟨mem_univ _,he⟩⟩ : 0 < T.card)
  have dis : Disjoint S T := by
    apply disjoint_left.mpr
    intro P hs hT
    exact ((mem_filter.mp hs).2).not_ge ((mem_filter.mp hT).2.2.le)
  have lens : (S.card:ℝ) * 2 = Fintype.card (Priorities n) := by
    have h := half (j := j) (S := univ) (fun _ _ _ => mem_univ _) hu
    rw [card_univ] at h
    exact_mod_cast h
  have le : (∑ P ∈ S, weight Q w P) + ∑ P ∈ T, weight Q w P ≤ ∑ P, weight Q w P := by
    rw [← sum_union dis]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun P _ _ => by unfold weight; split <;> norm_num)
  have ep : (2:ℝ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hc := mul_le_mul_of_nonneg_left le (show 0 ≤ (2:ℝ)^(n-1) by positivity)
  rw [ep]
  linarith

def top (Q : Priorities n) (i : Fin n) : Fin n :=
  letI := NeZero.of_pos i.pos
  (Q i).symm 0

lemma top_le (Q : Priorities n) (i a : Fin n) : Q i (top Q i) ≤ Q i a := by
  have := NeZero.of_pos i.pos
  simp [top]

theorem strict_repeated (hn : 3 ≤ n) (h : ¬Injective (top Q)) :
    menuHinge (cyclicPriorities n) 2 < menuHinge Q 2 := by
  unfold Injective at h
  push Not at h
  obtain ⟨u,v,he,huv⟩ := h
  have hw : ∃ w, u ≠ w ∧ v ≠ w := by
    have hp : 0 < ((univ.erase u).erase v).card := by
      rw [card_erase_of_mem (by simp [huv.symm]),card_erase_of_mem (mem_univ _),
        card_univ,Fintype.card_fin]
      omega
    obtain ⟨w,hwa⟩ := card_pos.mp hp
    simp at hwa
    exact ⟨w,Ne.symm hwa.2,Ne.symm hwa.1⟩
  obtain ⟨w,hu,hv⟩ := hw
  have lt := collision hn hu hv huv (top_le Q u) (by rw [he]; exact top_le Q v)
  apply lt_of_lt_of_le _ (total_le Q)
  apply sum_lt_sum
  · intro a _
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n by positivity)
    rw [home_total]
    exact count_school Q a
  · refine ⟨w,mem_univ _,?_⟩
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℝ)^n by positivity)
    rw [home_total]
    exact lt

end
end KnuthMax.Vacant

end KnuthCollisionSource


end AimeKnuthMaxEq
