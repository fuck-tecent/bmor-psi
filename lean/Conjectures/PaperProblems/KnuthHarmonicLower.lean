import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.SchurComplement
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
import Conjectures.PaperProblems.KnuthHarmonicLower.Part1

/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Han Wu.

The preference and algorithm definitions are adapted from Formal Conjectures.
Ported to the GoldBach task from the public Apache-2.0 repository
mimaowang/knuth-minimum-proposals commit f00b3fb59b8e13d7e2c57041714ca1a9ec58d154
(Palomar entry PALOMAR-2026-12-14-000077-v1), with the task statement bridge added.
-/


/- KnuthEntries -/
section KnuthEntriesSource

/- Demoting a designated applicant below an initial segment of classmates.
All higher contestants retain or expand their menus. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ} {Q R P : Lists n} {a : Fin n}

def Tail (Q : Lists n) (q : ℕ) : Prop :=
  ∀ w i j, q ≤ j.val → i < j → Q w i < Q w j

def Consistent (Q R : Lists n) (q : ℕ) : Prop :=
  ∀ w i j, i.val < q → j.val < q → (Q w i < Q w j ↔ R w i < R w j)

def Narrow (Q : Lists n) (a : Fin n) : Prop :=
  ∀ w v i j, i < a → j < a → Q w a < Q w i → Q v a < Q v j → w = v ∨ i = j

lemma demote (Q : Lists n) (a : Fin n) :
    ∃ R, Tail R a.val ∧ Consistent R Q a.val := by
  let key : Fin n → Fin n → ℕ := fun w i => if i < a then (Q w i).val else n + i.val
  have inj : ∀ w, Injective (key w) := by
    intro w i j he
    unfold key at he
    split_ifs at he
    · exact (Q w).injective (Fin.ext he)
    all_goals omega
  choose R hr using fun w => order_by_key (key w) (inj w)
  refine ⟨R,?_,?_⟩
  · intro w i j hj hi
    rw [hr]
    unfold key
    split_ifs <;> omega
  · intro w i j hi hj
    rw [hr]
    simp only [key,ite_eq_left (show i < a from hi),ite_eq_left (show j < a from hj)]
    rfl

lemma earlier_le {q : ℕ} (ht : Tail R q) (hc : Consistent R Q q) {P T : Lists n}
    (hp : ∀ j : Fin n, j.val < q → P j = T j) :
    ∀ i : Fin n, i.val < q → ranks P R i ≤ ranks T Q i := by
  suffices h : ∀ t i, i.val < q → (run ⟨P,R⟩ t).next i ≤ ranks T Q i from h (n*n)
  intro t
  induction t with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ t ih =>
    rw [run_succ]
    cases e : pick (run ⟨P,R⟩ t) with
    | none => rw [idle _ e]; exact ih
    | some i =>
      rw [next_step _ e]
      intro j hj
      by_cases he : j = i
      · subst j
        rw [update_self]
        by_contra! hx
        obtain ⟨w,hw,hbest⟩ := seat T Q i
        rw [← hp i hj] at hw
        obtain ⟨k,hk,hk'⟩ := (faithful ⟨P,R⟩ t).best w i
          (show (P i w).val < _ from by omega)
        have hn : k ≠ i := by rintro rfl; exact (picked e).2 w hk
        have hlt : R w k < R w i := lt_of_le_of_ne hk' ((R w).injective.ne hn)
        have hq : k.val < q := by
          by_contra! hf
          exact hlt.not_ge (ht w i k hf (by omega)).le
        have ha : (P k w).val + 1 = _ := (faithful ⟨P,R⟩ t).last w k hk
        have hz : (T k w).val < ranks T Q k := by rw [← hp k hq]; have := ih k hq; omega
        exact ((hc w k i hq hj).mp hlt).not_ge (hbest k hz)
      · rw [update_of_ne he]; exact ih j hj

lemma menu_top {i w : Fin n} [NeZero n] (h : w ∈ menu P Q i) (hz : P i w = 0) : Seat P Q i w := by
  obtain ⟨z,hs⟩ := seat P Q i
  have he := (menu_minimum P Q i).2 w h
  have hl := hs.1
  have h0 : (P i w).val = 0 := by simp [hz]
  have hzw := (P i).injective (show P i z = P i w by omega)
  rwa [hzw] at hs

lemma first_report (P : Lists n) (i w : Fin n) [NeZero n] :
    ∃ T, SameOthers P T i ∧ T i w = 0 := by
  refine ⟨update P i (Equiv.swap w 0),fun j hj => update_of_ne hj ..,?_⟩
  simp

lemma menu_inclusion {q : ℕ} (ht : Tail R q) (hc : Consistent R Q q)
    (P : Lists n) (i : Fin n) (hi : i.val < q) : menu P Q i ⊆ menu P R i := by
  have : NeZero n := ⟨by omega⟩
  intro w hw
  obtain ⟨T,hp,hz⟩ := first_report P i w
  rw [menu_independent hp] at hw
  have hs := menu_top hw hz
  have hm := earlier_le ht hc (P := T) (T := T) (fun _ _ => rfl) i hi
  obtain ⟨z,hz'⟩ := seat T R i
  have hh := hs.1
  have hv := hz'.1
  have h0 : (T i w).val = 0 := by simp [hz]
  have hzw : z = w := (T i).injective (by omega)
  subst z
  exact mem_menu.mpr ⟨T,hp,hz'⟩

lemma extra_bound (ht : Tail R a.val) (hc : Consistent R Q a.val)
    (P : Lists n) (f : Equiv.Perm (Fin n)) (hf : ∀ w, Seat P R (f w) w)
    {w : Fin n} (hw : w ∈ menu P Q a) (hi : f w < a) : Q w a < Q w (f w) := by
  obtain ⟨T,hp,hs⟩ := mem_menu.mp hw
  have h' := earlier_le ht hc (P := P) (T := T)
    (fun j hj => (hp j (by omega)).symm) (f w) hi
  have he := (hf w).1
  have hb : (T (f w) w).val < ranks T Q (f w) := by
    rw [hp _ hi.ne]
    omega
  exact lt_of_le_of_ne (hs.2 _ hb) ((Q w).injective.ne hi.ne')

lemma size_upper (ht : Tail R a.val) (hc : Consistent R Q a.val) (P : Lists n)
    (hn : Narrow Q a) : (menu P Q a).card ≤ n - a.val + 1 := by
  obtain ⟨f,hf⟩ := owners P R
  let s := menu P Q a
  have hle : (s.filter (fun w => f w < a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw v hv
    obtain ⟨hw',hw''⟩ := mem_filter.mp hw
    obtain ⟨hv',hv''⟩ := mem_filter.mp hv
    exact (hn w v _ _ hw'' hv'' (extra_bound ht hc P f hf hw' hw'')
      (extra_bound ht hc P f hf hv' hv'')).elim id (fun he => f.injective he)
  have hsub : s.filter (fun w => ¬ f w < a) ⊆ (Ici a).image f.symm := by
    intro w hw
    exact mem_image.mpr ⟨f w,mem_Ici.mpr (le_of_not_gt (mem_filter.mp hw).2),by simp⟩
  have hb := (card_le_card hsub).trans card_image_le
  rw [Fin.card_Ici] at hb
  have hsum := card_filter_add_card_filter_not (s := s) (fun w => f w < a)
  change s.card ≤ _
  omega

end KnuthDA

end KnuthEntriesSource

/- KnuthMenuStep -/
section KnuthMenuStepSource

/- Scalar and finite-sum part of the entry argument. This module does not
identify the menus of deferred acceptance in the proof assistant. See the mathematical proof
for the hypotheses connecting these arrays to the matching problem. -/

open Finset
namespace KnuthDA.Menu

noncomputable section

def slack (u a b : ℝ) :=
  1 / (b+1) - 1 / (a+1) - u / (u+2) * (1 / b - 1 / a)

lemma slack_eq {u a b : ℝ} (hu : 0 < u) (ha : u+1 ≤ a) (hb : u ≤ b) :
    slack u a b =
      (a-b) * ((a-u-1)*(2*b-u) + (u+2)*(b-u)) /
        (a*b*(a+1)*(b+1)*(u+2)) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  unfold slack
  field_simp
  ring

theorem old_nonneg {u a b : ℝ} (hu : 0 < u) (ha : u+1 ≤ a) (hb : u ≤ b)
    (hba : b ≤ a) : 0 ≤ slack u a b := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  rw [slack_eq hu ha hb]
  have h1 : 0 ≤ a-u-1 := by linarith
  have h2 : 0 < 2*b-u := by linarith
  have h3 : 0 ≤ b-u := by linarith
  have h4 : 0 ≤ a-b := by linarith
  positivity

theorem old_pos {u a b : ℝ} (hu : 0 < u) (ha : u+1 < a) (hb : u ≤ b)
    (hba : b < a) : 0 < slack u a b := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  rw [slack_eq hu ha.le hb]
  have h1 : 0 < a-u-1 := by linarith
  have h2 : 0 < 2*b-u := by linarith
  have h3 : 0 ≤ b-u := by linarith
  have h4 : 0 < a-b := by linarith
  positivity

lemma short_zero {u k : ℝ} (hu : 0 < u) (hk : k = u ∨ k = u+1) :
    slack u k u = 0 := by
  rcases hk with rfl | rfl
  · simp [slack]
  · rw [slack_eq hu le_rfl le_rfl]
    ring

variable {I J : Type} [Fintype I] [Fintype J]

theorem increment_identity (u : ℝ) (A B : I → ℝ) (K : J → ℝ)
    (balance : (∑ i, (1/B i - 1/A i)) = ∑ j, (1/u - 1/K j)) :
    (∑ i, (1/(B i+1) - 1/(A i+1))) - (∑ j, (1/(u+1) - 1/(K j+1))) =
      ∑ i, slack u (A i) (B i) - ∑ j, slack u (K j) u := by
  unfold slack
  rw [sum_sub_distrib (f := fun i => 1/(B i+1) - 1/(A i+1))
        (g := fun i => u / (u+2) * (1/B i - 1/A i)),
    sum_sub_distrib (f := fun j => 1/(u+1) - 1/(K j+1))
        (g := fun j => u / (u+2) * (1/u - 1/K j)), ← mul_sum, ← mul_sum, balance]
  ring

theorem increment (u : ℝ) (A B : I → ℝ) (K : J → ℝ) (hu : 0 < u)
    (ha : ∀ i, u+1 ≤ A i) (hb : ∀ i, u ≤ B i) (hba : ∀ i, B i ≤ A i)
    (hk : ∀ j, K j = u ∨ K j = u+1)
    (balance : (∑ i, (1/B i - 1/A i)) = ∑ j, (1/u - 1/K j)) :
    (∑ j, (1/(u+1) - 1/(K j+1))) ≤ ∑ i, (1/(B i+1) - 1/(A i+1)) := by
  rw [← sub_nonneg,increment_identity u A B K balance]
  simp_rw [fun j => short_zero hu (hk j), sum_const_zero, sub_zero]
  exact sum_nonneg fun i _ => old_nonneg hu (ha i) (hb i) (hba i)

theorem increment_strict (u : ℝ) (A B : I → ℝ) (K : J → ℝ) (hu : 0 < u)
    (ha : ∀ i, u+1 ≤ A i) (hb : ∀ i, u ≤ B i) (hba : ∀ i, B i ≤ A i)
    (hk : ∀ j, K j = u ∨ K j = u+1)
    (balance : (∑ i, (1/B i - 1/A i)) = ∑ j, (1/u - 1/K j))
    (witness : ∃ i, u+1 < A i ∧ B i < A i) :
    (∑ j, (1/(u+1) - 1/(K j+1))) < ∑ i, (1/(B i+1) - 1/(A i+1)) := by
  rw [← sub_pos,increment_identity u A B K balance]
  simp_rw [fun j => short_zero hu (hk j), sum_const_zero, sub_zero]
  obtain ⟨i,hi,hi'⟩ := witness
  exact sum_pos' (fun j _ => old_nonneg hu (ha j) (hb j) (hba j))
    ⟨i,mem_univ _,old_pos hu hi (hb i) hi'⟩

end
end KnuthDA.Menu

end KnuthMenuStepSource

/- KnuthTurnover -/
section KnuthTurnoverSource

/- Reduction to the changes in rank when a school displaces its incumbent. -/

open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ}

noncomputable section

def pending (s : State n) : ℝ :=
  match pick s with
  | none => 0
  | some i => (s.next i : ℝ) / ((vacant s).card + 1 : ℝ)

def displacement (p : Profile n) (s : State n) : ℝ :=
  if h : ∃ i, pick s = some i then
    let i := h.choose
    let a := (p.manRank i).symm ⟨_, (picked h.choose_spec).1⟩
    match s.held a with
    | none => 0
    | some j =>
        if p.womanRank a i < p.womanRank a j then
          ((s.next i : ℝ) + 1 - s.next j) / ((vacant s).card + 1 : ℝ)
        else 0
  else 0

lemma displ_some (p : Profile n) {s : State n} {i a}
    (e : pick s = some i) (ha : (p.manRank i).symm ⟨_,(picked e).1⟩ = a) :
    displacement p s = (match s.held a with
    | none => 0
    | some j =>
        if p.womanRank a i < p.womanRank a j then
          ((s.next i : ℝ) + 1 - s.next j) / ((vacant s).card + 1 : ℝ)
        else 0) := by
  have h : ∃ j, pick s = some j := ⟨i,e⟩
  have he : h.choose = i := Option.some.inj (h.choose_spec.symm.trans e)
  unfold displacement
  rw [dite_eq_left h]
  simp only [he,ha]

lemma displacement_step (p : Profile n) (s : State n) (g : Good s) (v : Valid p s)
    (v' : Valid p (proposalStep p s)) :
    payment p.manRank s = displacement p s + (pending (proposalStep p s) - pending s) := by
  cases e : pick s with
  | none =>
    rw [payment_none _ _ e,idle p e]
    simp [displacement,e]
  | some i =>
    let a := (p.manRank i).symm ⟨_,(picked e).1⟩
    have ha : (p.manRank i).symm ⟨_,(picked e).1⟩ = a := rfl
    have hs := holds_step p e ha
    have hn := next_step p e
    have hv := vacant_step p e
    have g' := good_step g v
    have hi : Free s i := (picked e).2
    rw [payment_some _ _ e,displ_some p e ha]
    cases h : s.held a with
    | none =>
      have ht : hit s p.manRank i ⟨_,(picked e).1⟩ = 1 := ite_eq_left h
      have ha' : accept p s i a = true := by simp [accept,h]
      rw [ite_eq_left ha'] at hs
      have hzero : pending (proposalStep p s) = 0 := by
        unfold pending
        cases e' : pick (proposalStep p s) with
        | none => rfl
        | some j =>
          have fj : Free (proposalStep p s) j := (picked e').2
          have ne : j ≠ i := by
            rintro rfl
            exact fj a (by simp [hs])
          have fj' : Free s j := by
            intro w hw
            by_cases he : w = a
            · subst w; simp [h] at hw
            · exact fj w (by simp [hs,he,hw])
          simp [hn, ne, others_zero g v e fj' ne]
      rw [hzero,ht]
      simp only [pending,e]
      ring
    | some j =>
      have ht : hit s p.manRank i ⟨_,(picked e).1⟩ = 0 := ite_eq_right (by rw [ha,h]; simp)
      have hnv : a ∉ vacant s := by simp [mem_vacant,h]
      rw [erase_eq_of_notMem hnv] at hv
      rw [ht]
      by_cases hp : p.womanRank a i < p.womanRank a j
      · have ha' : accept p s i a = true := by simp [accept,h,hp]
        rw [ite_eq_left ha'] at hs
        have ne : j ≠ i := by rintro rfl; exact hi a h
        have fj : Free (proposalStep p s) j := by
          intro w hw
          rw [hs] at hw
          by_cases he : w = a
          · simp [he,Ne.symm ne] at hw
          · rw [update_of_ne he] at hw
            exact he (g.uniq w a j hw h)
        have pj := picked_of_busy g' v' fj
          (lt_of_lt_of_le (g.used _ _ h) (next_ge p s j))
        simp only [hp, ite_true, pending, e, pj, hv, hn, update_of_ne ne]
        ring
      · have ha' : ¬accept p s i a = true := by simp [accept,h,hp]
        rw [ite_eq_right ha'] at hs
        have fi : Free (proposalStep p s) i := by rw [Free,hs]; exact hi
        have pi := picked_of_busy g' v' fi (by simp [hn])
        simp only [hp, ite_false, pending, e, pi, hv, hn, update_self, Nat.cast_add, Nat.cast_one]
        ring

lemma pending_initial (n) : pending (init n) = 0 := by
  unfold pending
  cases pick (init n) <;> simp [init]

lemma pending_end (p : Profile n) : pending (run p (n*n)) = 0 := by
  unfold pending
  cases e : pick (run p (n*n)) with
  | none => rfl
  | some i =>
    obtain ⟨a,ha⟩ := seat_exists (good p _) (i := i) (picked e).2
    rw [terminal] at ha
    contradiction

def turnover (Q : Lists n) : ℝ := ∑ P : Lists n, ∑ t ∈ range (n*n),
    displacement ⟨P,Q⟩ (run ⟨P,Q⟩ t)

theorem exact_turnover (Q : Lists n) : excess Q = turnover Q := by
  unfold excess turnover
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro P _
  let p : Profile n := ⟨P,Q⟩
  have hb (t : ℕ) : payment P (run p t) =
      displacement p (run p t) + (pending (run p (t+1)) - pending (run p t)) := by
    rw [run_succ]
    exact displacement_step p _ (good p t) (valid p t) (by rw [← run_succ]; exact valid _ _)
  change ∑ t ∈ range (n*n), payment P (run p t) = ∑ t ∈ range (n*n), displacement p (run p t)
  simp_rw [hb]
  rw [sum_add_distrib, sum_range_sub (fun t => pending (run p t)), pending_end]
  change _ + (0 - pending (init n)) = _
  rw [pending_initial, sub_self, add_zero]

end
end KnuthDA

end KnuthTurnoverSource

/- KnuthOrder -/
section KnuthOrderSource

/- An infinite family attaining the exact bound, in the given scheduler order. -/
open Finset Function StableMarriage
namespace KnuthDA
variable {n : ℕ}

def InOrder (Q : Lists n) : Prop :=
  ∀ (a i j : Fin n), i < j → Q a i < Q a j

lemma before_new {Q : Lists n} (hq : InOrder Q) (P : Lists n) (t : ℕ)
    {i : Fin n} (e : pick (run ⟨P,Q⟩ t) = some i) :
    ∀ w j, (run ⟨P,Q⟩ t).held w = some j → j < i := by
  let p : Profile n := ⟨P,Q⟩
  induction t generalizing i with
  | zero => intro w j hj; simp [init,run] at hj
  | succ t ih =>
    rw [run_succ] at e ⊢
    let s := run p t
    change pick (proposalStep p s) = some i at e
    cases h : pick s with
    | none =>
      rw [idle p h,h] at e
      contradiction
    | some k =>
      let a := (p.manRank k).symm ⟨_,(picked h).1⟩
      have hh := holds_step p h (a := a) rfl
      have hi : Free (proposalStep p s) i := (picked e).2
      have prev : Free s i := by
        intro b hb
        by_cases he : b = a
        · subst b
          have hlt := hq a i k (ih h a i hb)
          have hr : accept p s k a = false := by
            simp [accept,hb, show ¬ p.womanRank a k < p.womanRank a i from not_lt.mpr hlt.le]
          exact hi a (by rw [hh,hr]; exact hb)
        · apply hi b
          rw [hh]
          split <;> simp [he,hb]
      have hki := least (good p t) (valid p t) h prev
      intro w j hj
      change (proposalStep p s).held w = some j at hj
      have ne : j ≠ i := by rintro rfl; exact hi w hj
      rw [hh] at hj
      apply lt_of_le_of_ne _ ne
      split at hj
      · by_cases he : w = a
        · simp [he] at hj
          exact hj ▸ hki
        · exact le_trans (ih h w j (by simpa [he] using hj)).le hki
      · exact le_trans (ih h w j hj).le hki

theorem ordered_turnover {Q : Lists n} (hq : InOrder Q) : turnover Q = 0 := by
  unfold turnover
  refine sum_eq_zero (fun P _ => sum_eq_zero (fun t _ => ?_))
  cases e : pick (run ⟨P,Q⟩ t) with
  | none => simp [displacement,e]
  | some i =>
    let a := (P i).symm ⟨_,(picked e).1⟩
    rw [displ_some _ e (a := a) rfl]
    cases h : (run ⟨P,Q⟩ t).held a with
    | none => rfl
    | some j =>
      have hlt := hq a j i (before_new hq P t e a j h)
      simp [not_lt.mpr hlt.le]

end KnuthDA

end KnuthOrderSource

/- KnuthTarget -/
section KnuthTargetSource

/- Exact identities using the upstream conjecture's own expectation. -/

open KnuthStableMarriage

namespace KnuthDA

theorem problem_iff (n : ℕ) (Q : Priorities n) :
    ((n+1 : ℝ) * (harmonic n : ℝ) - n ≤ expectedProposals Q) ↔ 0 ≤ excess Q :=
  equivalent Q

theorem exact_expected (n : ℕ) (Q : Priorities n) :
    expectedProposals Q = (n+1 : ℝ) * (harmonic n : ℝ) - n +
      excess Q / Fintype.card (Priorities n) := by
  have h : 0 < (Fintype.card (Priorities n) : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold expectedProposals
  rw [← exact_sum]
  change _ = _ + (_ - (Fintype.card (Priorities n) : ℝ) * _) / _
  rw [sub_div, mul_div_cancel_left₀ _ h.ne']
  ring

theorem expected_turnover (n : ℕ) (Q : Priorities n) :
    expectedProposals Q = (n+1 : ℝ) * (harmonic n : ℝ) - n +
      turnover Q / Fintype.card (Priorities n) := by
  rw [exact_expected, exact_turnover]

theorem minimum_proposals_iff (n : ℕ) (Q : Priorities n) :
    ((n+1 : ℝ) * (harmonic n : ℝ) - n ≤ expectedProposals Q) ↔ 0 ≤ turnover Q := by
  rw [problem_iff, exact_turnover]

theorem common_natural_order (n : ℕ) :
    expectedProposals (fun _ : Fin n => Equiv.refl (Fin n)) =
      (n+1 : ℝ) * (harmonic n : ℝ) - n := by
  rw [expected_turnover, ordered_turnover (by intro _ _ _ h; exact h),zero_div,add_zero]

theorem minimum_of_nonnegative_turnover (n : ℕ) (Q : Priorities n)
    (h : 0 ≤ turnover Q) :
    (n+1 : ℝ) * (harmonic n : ℝ) - n ≤ expectedProposals Q :=
  (minimum_proposals_iff n Q).mpr h

end KnuthDA

end KnuthTargetSource

/- KnuthRelabel -/
section KnuthRelabelSource

/- Renaming applicants does not alter the expected number of proposals. -/

open Finset Function StableMarriage KnuthStableMarriage
namespace KnuthDA

variable {n : ℕ}

def renameLists (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Lists n) where
  toFun P := P ∘ σ
  invFun P := P ∘ σ.symm
  left_inv P := by funext i; simp
  right_inv P := by funext i; simp

theorem expected_rename (Q : Priorities n) (σ : Equiv.Perm (Fin n)) :
    expectedProposals (fun w => σ.trans (Q w)) = expectedProposals Q := by
  unfold expectedProposals
  congr 1
  rw [← Equiv.sum_comp (renameLists σ)]
  exact Finset.sum_congr rfl (fun P _ =>
    congrArg Nat.cast (num_rename ⟨P,Q⟩ σ))

theorem common_priorities (σ : Equiv.Perm (Fin n)) :
    expectedProposals (fun _ : Fin n => σ) =
      (n+1 : ℝ) * (harmonic n : ℝ) - n := by
  rw [← common_natural_order]
  exact expected_rename (fun _ => Equiv.refl _) σ

end KnuthDA

end KnuthRelabelSource

/- KnuthNarrow -/
section KnuthNarrowSource

/- The original lower bound for any market admitting a suitable entry order.
At each entry, two different earlier applicants cannot be outranked at two
different schools. The condition includes an arbitrary exceptional school. -/
open Finset Function StableMarriage KnuthStableMarriage
namespace KnuthDA
variable {n : ℕ} {Q R : Lists n} {a : Fin n}

lemma bound_tail (ht : Tail Q (a.val+1)) (P : Lists n) (i : Fin n) (hi : i ≤ a) :
    n - a.val ≤ (menu P Q i).card := by
  apply lower_bound Q i a hi
  intro w j hj
  have hne : j ≠ i := fun h => hj.ne (congrArg (Q w) h)
  by_cases hh : j ≤ a
  · omega
  exact False.elim (hj.not_ge (ht w i j (by omega) (by omega)).le)

lemma exact_tail {q : ℕ} (ht : Tail Q q) (P : Lists n) (i : Fin n) (hi : q ≤ i.val) :
    (menu P Q i).card = n-i.val := by
  have h1 : Tail Q i.val := fun w j k h hj => ht w j k (hi.trans h) hj
  have h2 : Tail Q (i.val+1) := fun w j k h hj => h1 w j k (by omega) hj
  apply le_antisymm _ (bound_tail h2 P i le_rfl)
  obtain ⟨f,hf⟩ := owners P Q
  have hsub : menu P Q i ⊆ (Ici i).image f.symm := by
    intro w hw
    have hle : i ≤ f w := by
      by_contra! h
      have hc : Consistent Q Q i.val := fun _ _ _ _ _ => Iff.rfl
      exact (extra_bound h1 hc P f hf hw h).not_ge (h1 w (f w) i le_rfl h).le
    exact mem_image.mpr ⟨f w,mem_Ici.mpr hle,by simp⟩
  simpa only [Fin.card_Ici] using (card_le_card hsub).trans card_image_le

lemma entry_slack (ht : Tail Q (a.val+1)) (hr : Tail R a.val)
    (hc : Consistent R Q a.val) (P : Lists n) (i : Fin n) (hn : i = a → Narrow Q a) :
    0 ≤ Menu.slack ((n-a.val : ℕ) : ℝ) (size P R i) (size P Q i) := by
  have hu : 0 < ((n-a.val : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt a.isLt
  rcases lt_trichotomy i a with hi|hi|hi
  · have hh : n - a.val + 1 ≤ (menu P R i).card := by
      let b : Fin n := ⟨a.val-1,by omega⟩
      have hb : b.val + 1 = a.val := by unfold b; simp; omega
      have he : Tail R (b.val+1) := by rw [hb]; exact hr
      have hm := bound_tail he P i (by omega)
      omega
    apply Menu.old_nonneg hu
    · unfold size
      exact_mod_cast hh
    · unfold size
      exact_mod_cast bound_tail ht P i hi.le
    · unfold size
      exact_mod_cast card_le_card (menu_inclusion hr hc P i hi)
  · subst i
    have hle := size_upper hr hc P (hn rfl)
    have hge := bound_tail ht P a le_rfl
    have hs : (menu P Q a).card = n-a.val ∨ (menu P Q a).card = n-a.val+1 := by omega
    have hk : size P Q a = ((n-a.val : ℕ) : ℝ) ∨
        size P Q a = ((n-a.val : ℕ) : ℝ)+1 := by
      unfold size
      exact_mod_cast hs
    have hz : size P R a = ((n-a.val : ℕ) : ℝ) := by
      unfold size
      rw [exact_tail hr P a le_rfl]
    rw [hz]
    have he := Menu.short_zero hu hk
    unfold Menu.slack at he ⊢
    linarith
  · unfold size
    rw [exact_tail hr P i hi.le,exact_tail ht P i hi]
    simp [Menu.slack]

theorem entry_costs (ht : Tail Q (a.val+1)) (hr : Tail R a.val)
    (hc : Consistent R Q a.val) (hn : Narrow Q a) :
    expectedProposals R ≤ expectedProposals Q := by
  let u := ((n-a.val : ℕ) : ℝ)
  have hs : 0 ≤ ∑ i, ∑ P : Lists n, Menu.slack u (size P R i) (size P Q i) :=
    sum_nonneg fun i _ => sum_nonneg fun P _ => entry_slack ht hr hc P i (fun _ => hn)
  simp only [Menu.slack,sum_sub_distrib,← mul_sum,inverse_total,sub_self,mul_zero,sub_zero] at hs
  unfold expectedProposals
  rw [costs_total,costs_total]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_nonneg.mp hs)
    (by positivity)) (by positivity)

theorem entry_sequence (q : ℕ) (hq : q ≤ n) (Q : Lists n) (ht : Tail Q q)
    (h : ∀ i : Fin n, i.val < q → Narrow Q i) :
    (n+1 : ℝ) * (harmonic n : ℝ) - n ≤ expectedProposals Q := by
  induction q generalizing Q with
  | zero =>
    have he : InOrder Q := fun w i j hij => ht w i j (Nat.zero_le _) hij
    rw [expected_turnover,ordered_turnover he,zero_div,add_zero]
  | succ q ih =>
    let a : Fin n := ⟨q,hq⟩
    obtain ⟨R,hr,hc⟩ := demote Q a
    refine le_trans (ih (by omega) R hr ?_) (entry_costs ht hr hc (h a (by exact Nat.lt_succ_self q)))
    intro b hb w v i j hi hj hw hv
    apply h b (by omega) w v i j hi hj
    · exact (hc w b i hb (Nat.lt_trans hi hb)).mp hw
    · exact (hc v b j hb (Nat.lt_trans hj hb)).mp hv

theorem minimum_narrow (Q : Priorities n) (h : ∀ a, Narrow Q a) :
    (n+1 : ℝ) * (harmonic n : ℝ) - n ≤ expectedProposals Q :=
  entry_sequence n le_rfl Q (fun _ _ j hj _ => False.elim (j.isLt.not_ge hj))
    (fun i _ => h i)

theorem minimum_entry_order (Q : Priorities n) (σ : Equiv.Perm (Fin n))
    (h : ∀ a, Narrow (fun w => σ.trans (Q w)) a) :
    (n+1 : ℝ) * (harmonic n : ℝ) - n ≤ expectedProposals Q := by
  rw [← expected_rename Q σ]
  exact minimum_narrow _ h

theorem minimum_one_exceptional_school (Q : Priorities n) (e : Fin n)
    (r : Equiv.Perm (Fin n)) (h : ∀ w, w ≠ e → Q w = r) :
    (n+1 : ℝ) * (harmonic n : ℝ) - n ≤ expectedProposals Q := by
  apply minimum_entry_order Q r.symm
  intro a w v i j hi hj hw hv
  have hw' : w = e := by
    by_contra he
    have : a < i := by simpa [h w he] using hw
    exact this.not_ge hi.le
  have hv' : v = e := by
    by_contra he
    have : a < j := by simpa [h v he] using hv
    exact this.not_ge hj.le
  exact Or.inl (hw'.trans hv'.symm)

theorem minimum_one_exceptional_applicant (Q : Priorities n) (e : Fin n)
    (r : Equiv.Perm (Fin n))
    (h : ∀ w i j, i ≠ e → j ≠ e → (Q w i < Q w j ↔ r i < r j)) :
    (n+1 : ℝ) * (harmonic n : ℝ) - n ≤ expectedProposals Q := by
  let key := fun i : Fin n => if i = e then 0 else (r i).val + 1
  have hi : Injective key := by
    intro i j hj
    unfold key at hj
    by_cases hi' : i = e
    · by_cases hj' : j = e
      · exact hi'.trans hj'.symm
      · simp [hi',hj'] at hj
    · by_cases hj' : j = e
      · simp [hi',hj'] at hj
      · simp only [ite_eq_right hi',ite_eq_right hj'] at hj
        exact r.injective (Fin.ext (by omega))
  obtain ⟨p,hp⟩ := order_by_key key hi
  apply minimum_entry_order Q p.symm
  have aux : ∀ w i a, i < a → (p.symm.trans (Q w)) a < (p.symm.trans (Q w)) i →
      p.symm i = e := by
    intro w i a hia hw
    have hl := (hp (p.symm i) (p.symm a)).mp (by simpa)
    by_contra hne
    have hn : p.symm a ≠ e := by
      intro he
      simp [key,he] at hl
    simp only [key,ite_eq_right hn,ite_eq_right hne] at hl
    have hv := (h w (p.symm a) (p.symm i) hn hne).mp hw
    omega
  intro a w v i j hi' hj' hw hv
  exact Or.inr (p.symm.injective ((aux w i a hi' hw).trans (aux v j a hj' hv).symm))

end KnuthDA

end KnuthNarrowSource

/- KnuthFirst -/
section KnuthFirstSource

/-
A pairwise bound on the sum of menu sizes. Demote one applicant to
the bottom of every priority list, and charge every school in that
applicant's original menu to its holder in this modified market.
For an unordered pair, couple the two possible demotions by swapping
their submitted lists. They cannot each charge the other.
-/

open Finset Function StableMarriage
namespace KnuthDA.First
variable {n : ℕ} {Q R P : Lists n} {a b w z : Fin n}
noncomputable section

def Last (Q R : Lists n) (a : Fin n) : Prop :=
  ∀ w i j, i ≠ a → R w j < R w i → j ≠ a ∧ Q w j < Q w i

lemma last_exists (Q : Lists n) (a : Fin n) : ∃ R, Last Q R a := by
  let key := fun (w i : Fin n) => if i = a then n else (Q w i).val
  have hin : ∀ w, Injective (key w) := by
    intro w i j h
    unfold key at h
    split_ifs at h
    all_goals first | omega | exact (Q w).injective (Fin.ext h)
  choose R hr using fun w => order_by_key (key w) (hin w)
  refine ⟨R,fun w i j hi h => ?_⟩
  rw [hr] at h
  simp only [key,ite_eq_right hi] at h
  by_cases hj : j = a
  · rw [ite_eq_left hj] at h; omega
  · rw [ite_eq_right hj] at h; exact ⟨hj,h⟩

lemma rank_le (ht : Last Q R a) {T : Lists n} (hp : SameOthers T P a) :
    ∀ i : Fin n, i ≠ a → ranks P R i ≤ ranks T Q i := by
  suffices h : ∀ t i, i ≠ a → (run ⟨P,R⟩ t).next i ≤ ranks T Q i from h (n*n)
  intro t
  induction t with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ t ih =>
    rw [run_succ]
    cases e : pick (run ⟨P,R⟩ t) with
    | none => rw [idle _ e]; exact ih
    | some i =>
      rw [next_step _ e]
      intro j hj
      by_cases he : j = i
      · subst j
        rw [update_self]
        by_contra! hx
        obtain ⟨w,hw,hbest⟩ := seat T Q i
        rw [← hp i hj] at hw
        obtain ⟨k,hk,hk'⟩ := (faithful ⟨P,R⟩ t).best w i
          (show (P i w).val < _ from by omega)
        have hn : k ≠ i := by rintro rfl; exact (picked e).2 w hk
        obtain ⟨hkne,hlt⟩ := ht w i k hj (lt_of_le_of_ne hk' ((R w).injective.ne hn))
        have ha : (P k w).val + 1 = _ := (faithful ⟨P,R⟩ t).last w k hk
        have hz : (T k w).val < ranks T Q k := by rw [← hp k hkne]; have := ih k hkne; omega
        exact hlt.not_ge (hbest k hz)
      · rw [update_of_ne he]; exact ih j hj

lemma charged (ht : Last Q R a) (hb : b ≠ a)
    (hs : Seat P R b w) (hw : w ∈ menu P Q a) : Q w a < Q w b := by
  obtain ⟨T,hp,h⟩ := mem_menu.mp hw
  have he : SameOthers T P a := fun j hj => (hp j hj).symm
  have hle := rank_le ht he b hb
  have ha := hs.1
  have hz : (T b w).val < ranks T Q b := by rw [hp b hb]; omega
  exact lt_of_le_of_ne (h.2 _ hz) ((Q w).injective.ne hb.symm)

lemma available {U : Lists n} (ht : Last Q R b) (ha : a ≠ b)
    (hp : ∀ i, i ≠ a → i ≠ b → U i = P i)
    (hw : w ∈ menu P Q a) : ranks U R a ≤ (U a w).val + 1 := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨T,hp',hz⟩ := first_report P a w
  rw [menu_independent hp'] at hw
  have hs := menu_top hw hz
  let V := update U a (T a)
  have hv : SameOthers T V b := by
    intro i hi
    by_cases he : i = a
    · rw [he]; exact update_self ..
    · unfold V; rw [update_of_ne he,hp i he hi,hp' i he]
  have hle := rank_le ht hv a ha
  obtain ⟨x,hx⟩ := seat V R a
  have h1 := hs.1
  have h2 := hx.1
  have h3 : (T a w).val = 0 := by simp [hz]
  have h4 : V a = T a := update_self ..
  rw [h4] at h2
  have he : x = w := (T a).injective (by omega)
  subst x
  exact truthful (P := U) (R := V) (fun i hi => update_of_ne hi ..) hx

def low (Q : Lists n) (a : Fin n) := (last_exists Q a).choose
def place (P Q : Lists n) (a : Fin n) := (owners P (low Q a)).choose.symm

lemma held (P Q : Lists n) (a b : Fin n) :
    Seat P (low Q a) b (place P Q a b) := by
  have h := (owners P (low Q a)).choose_spec (place P Q a b)
  unfold place at h ⊢
  rwa [Equiv.apply_symm_apply] at h

def credit (P Q : Lists n) (a b : Fin n) : ℕ :=
  if place P Q a b ∈ menu P Q a then 1 else 0

lemma credit_total (P Q : Lists n) (a : Fin n) :
    (∑ b, credit P Q a b) = (menu P Q a).card := by
  unfold credit
  rw [Equiv.sum_comp (place P Q a) (fun w => if w ∈ menu P Q a then (1:ℕ) else 0)]
  simp

lemma exclusive {U : Lists n} (hab : a ≠ b)
    (he : U a = P b) (hp : ∀ i, i ≠ a → i ≠ b → U i = P i)
    (hw : place P Q a b ∈ menu P Q a) (hz : place U Q b a ∈ menu U Q b) : False := by
  have ha : Last Q (low Q a) a := (last_exists ..).choose_spec
  have hb : Last Q (low Q b) b := (last_exists ..).choose_spec
  have hw' := held P Q a b
  have hz' := held U Q b a
  have h1 := charged ha hab.symm hw' hw
  have h2 := charged hb hab hz' hz
  have h3 := available hb hab hp hw
  have h4 := available ha hab.symm (fun i hi hi' => (hp i hi' hi).symm) hz
  rw [← hw'.1] at h4
  rw [← hz'.1,he] at h3
  have eq : place P Q a b = place U Q b a := (P b).injective (by omega)
  rw [eq] at h1
  exact h1.not_ge h2.le

lemma pair_count (Q : Lists n) (a b : Fin n) :
    (∑ P, credit P Q a b) + (∑ P, credit P Q b a) ≤
      (if a = b then 2 else 1 : ℕ) * Fintype.card (Lists n) := by
  let e := renameLists (Equiv.swap a b)
  rw [← Equiv.sum_comp e (fun P => credit P Q b a),← sum_add_distrib]
  have h : ∀ P, credit P Q a b + credit (e P) Q b a ≤ if a = b then 2 else 1 := by
    intro P
    by_cases he : a = b
    · rw [ite_eq_left he]; unfold credit; split_ifs <;> omega
    rw [ite_eq_right he]
    have hx : e P a = P b := by simp [e,renameLists]
    have hp : ∀ i, i ≠ a → i ≠ b → e P i = P i := by
      intro i hi hj
      simp [e,renameLists,Equiv.swap_apply_of_ne_of_ne hi hj]
    unfold credit
    split_ifs with hw hz
    · exact False.elim (exclusive he hx hp hw hz)
    all_goals omega
  exact (sum_le_sum (s := univ) (fun P _ => h P)).trans (by
    rw [sum_const,card_univ,smul_eq_mul,mul_comm])

lemma menu_sum_upper (Q : Lists n) :
    2 * (∑ a : Fin n, ∑ P : Lists n, (menu P Q a).card) ≤
      n * (n+1) * Fintype.card (Lists n) := by
  let S := fun a b : Fin n => ∑ P, credit P Q a b
  have hi : (∑ a, ∑ b, (S a b + S b a)) ≤
      ∑ a : Fin n, ∑ b : Fin n, (if a = b then 2 else 1 : ℕ) * Fintype.card (Lists n) :=
    sum_le_sum fun a _ => sum_le_sum fun b _ => pair_count Q a b
  have hsum : (∑ a, ∑ b, S a b) = ∑ a : Fin n, ∑ P : Lists n, (menu P Q a).card := by
    apply sum_congr rfl
    intro a _
    unfold S
    rw [sum_comm]
    exact sum_congr rfl (fun P _ => credit_total P Q a)
  have he (a : Fin n) : (∑ b : Fin n, if a = b then 2 else 1 : ℕ) = n + 1 := by
    have hh (b : Fin n) : (if a = b then 2 else 1 : ℕ) = 1 + if a = b then 1 else 0 := by
      split <;> norm_num
    simp_rw [hh]
    rw [sum_add_distrib]
    simp
  simp_rw [sum_add_distrib,← sum_mul,he] at hi
  rw [sum_comm (f := fun a b => S b a),hsum,← two_mul, sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul] at hi
  exact hi

lemma first_slots [NeZero n] (Q : Lists n) (a : Fin n) :
    (∑ P : Lists n, (menu P Q a).card) =
    n * ∑ P : Lists n, if ranks P Q a = 1 then (1:ℕ) else 0 := by
  have h := menu_slots Q a 0 (fun _ => 1)
  have hr (P : Lists n) : 0 < ranks P Q a := (rank_pos_le P Q a).1
  simp only [Fin.val_zero,hr,ite_true,one_mul,Nat.sub_zero,zero_add,mul_one,
    size,eq_comm (a := (1:ℕ))] at h
  rw [mul_sum]
  have h' : (∑ P : Lists n, (menu P Q a).card) =
      ∑ P : Lists n, if ranks P Q a = 1 then n else 0 := by exact_mod_cast h
  rw [h']
  apply sum_congr rfl
  intro P _
  split <;> simp

theorem first_choice_bound (Q : Lists n) :
    2 * (∑ a : Fin n, ∑ P : Lists n, if ranks P Q a = 1 then (1:ℕ) else 0) ≤
      (n+1) * Fintype.card (Lists n) := by
  by_cases hn : n = 0
  · subst n; simp
  let _ : NeZero n := ⟨hn⟩
  have h := menu_sum_upper Q
  simp_rw [first_slots, ← mul_sum] at h
  rw [mul_left_comm, mul_assoc n] at h
  exact le_of_mul_le_mul_left h (Nat.pos_of_ne_zero hn)

end
end KnuthDA.First

end KnuthFirstSource

/- KnuthSingle -/
section KnuthSingleSource

/- A school is the only remaining vacancy after demoting its holder
if and only if it received a single application. -/
open Finset Function StableMarriage
namespace KnuthDA.First
variable {n : ℕ} {Q P T : Lists n} {a : Fin n}
noncomputable section
def hole (P Q : Lists n) (a : Fin n) := place P Q a a
def base (P Q : Lists n) (a i : Fin n) := if i = a then 0 else ranks P (low Q a) i

lemma low_last (Q : Lists n) (a : Fin n) : Last Q (low Q a) a :=
  (last_exists ..).choose_spec

lemma hole_free (P Q : Lists n) (a i : Fin n) :
    base P Q a i ≤ (P i (hole P Q a)).val := by
  by_cases h : i = a
  · simp [base,h]
  rw [base,ite_eq_right h]
  by_contra! hh
  have hle := (held P Q a a).2 i hh
  have hl := lt_of_le_of_ne hle ((low Q a _).injective.ne (Ne.symm h))
  exact (low_last Q a _ _ _ h hl).1 rfl

lemma hole_unique (P Q : Lists n) (a w : Fin n)
    (hf : ∀ i, base P Q a i ≤ (P i w).val) : w = hole P Q a := by
  obtain ⟨j,rfl⟩ := (place P Q a).surjective w
  by_cases h : j = a
  · subst j; rfl
  have hh := hf j
  rw [base,ite_eq_right h,← (held P Q a j).1] at hh
  omega

lemma base_indep (h : SameOthers P T a) (Q : Lists n) :
    base P Q a = base T Q a := by
  have hh : Last (low Q a) (low Q a) a :=
    fun w i j hi hl => ⟨(low_last Q a w i j hi hl).1,hl⟩
  funext i
  by_cases hi : i = a
  · simp [base,hi]
  have hu : SameOthers T P a := fun j hj => (h j hj).symm
  simp only [base,ite_eq_right hi]
  exact le_antisymm (rank_le hh hu _ hi) (rank_le hh h _ hi)

lemma hole_indep (h : SameOthers P T a) (Q : Lists n) :
    hole P Q a = hole T Q a := by
  apply hole_unique
  intro i
  by_cases hi : i = a
  · simp [base,hi]
  rw [← base_indep h, h _ hi]
  exact hole_free ..

lemma base_winner (P Q : Lists n) (a w i : Fin n)
    (hi : (P i w).val < base P Q a i) :
    ∃ j, (P j w).val+1 = base P Q a j ∧ Q w j ≤ Q w i := by
  obtain ⟨j,hj⟩ := (place P Q a).surjective w
  subst w
  have hn : j ≠ a := by
    rintro rfl
    exact hi.not_ge (hole_free ..)
  have hia : i ≠ a := by rintro rfl; simp [base] at hi
  rw [base,ite_eq_right hia] at hi
  have h := held P Q a j
  refine ⟨j,by rw [base,ite_eq_right hn,h.1],?_⟩
  rcases (h.2 i hi).eq_or_lt with he|hl
  · rw [(low Q a _).injective he]
  · exact (low_last Q a _ _ _ hia hl).2.le

lemma covered_certificate (P Q : Lists n) (r : Fin n → ℕ)
    (hc : ∀ w, ∃ i, (P i w).val < r i)
    (hp : ∀ w i, (P i w).val < r i → ∃ j, (P j w).val+1 = r j ∧ Q w j ≤ Q w i) :
    Certificate ⟨P,Q⟩ r := by
  classical
  have hx : ∀ w, ∃ j, (P j w).val+1 = r j ∧
      ∀ i, (P i w).val < r i → Q w j ≤ Q w i := by
    intro w
    obtain ⟨i,hi⟩ := hc w
    obtain ⟨k,hk,hmin⟩ := exists_min_image (univ.filter fun i => (P i w).val < r i)
      (Q w) ⟨i,by simp [hi]⟩
    obtain ⟨j,hj,h⟩ := hp w k (mem_filter.mp hk).2
    exact ⟨j,hj, fun l hl => h.trans (hmin l (mem_filter.mpr ⟨mem_univ _,hl⟩))⟩
  choose f hf using hx
  have hin : Injective f := by
    intro w z hw
    have h := (hf w).1
    rw [hw] at h
    exact (P (f z)).injective (Fin.ext (Nat.add_right_cancel (h.trans (hf z).1.symm)))
  intro i
  obtain ⟨w,rfl⟩ := Finite.surjective_of_injective hin i
  exact ⟨w,hf w⟩

lemma hole_mem (P Q : Lists n) (a : Fin n) : hole P Q a ∈ menu P Q a := by
  let _ : NeZero n := ⟨(lt_of_le_of_lt (Nat.zero_le _) a.isLt).ne'⟩
  obtain ⟨T,hp,ht⟩ := first_report P a (hole P Q a)
  rw [hole_indep hp] at ht
  let r := fun i => if i = a then 1 else base T Q a i
  have hc : Certificate ⟨T,Q⟩ r := by
    apply covered_certificate
    · intro w
      obtain ⟨j,rfl⟩ := (place T Q a).surjective w
      refine ⟨j,?_⟩
      by_cases h : j = a
      · subst j
        unfold hole at ht
        simp [r,ht]
      · simp [r,base,h,← (held T Q a j).1]
    · intro w i hi
      by_cases h : i = a
      · subst i
        simp only [r,ite_eq_left rfl] at hi
        exact ⟨a,by simp [r,Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)],le_rfl⟩
      simp only [r,ite_eq_right h] at hi
      obtain ⟨j,hj,he⟩ := base_winner T Q a w i hi
      have hn : j ≠ a := by rintro rfl; simp [base] at hj
      exact ⟨j, by simpa [r,hn] using hj,he⟩
  have hle : ranks T Q a ≤ 1 := by simpa [r] using least_result hc a
  obtain ⟨w,hw⟩ := seat T Q a
  have hw' : w = hole T Q a := (T a).injective (by
    rw [ht]; apply Fin.ext; rw [Fin.val_zero]; have := hw.1; omega)
  subst w
  rw [hole_indep hp]
  exact mem_menu.mpr ⟨T,hp,hw⟩

lemma reached_hole (P Q : Lists n) (a : Fin n) (t : ℕ) (j : Fin n)
    (hi : (P j (hole P Q a)).val < (run ⟨P,Q⟩ t).next j) :
    ∀ i, ranks P Q i ≤ max (base P Q a i) ((run ⟨P,Q⟩ t).next i) := by
  let r := fun i => max (base P Q a i) ((run ⟨P,Q⟩ t).next i)
  have hc : Certificate ⟨P,Q⟩ r := by
    apply covered_certificate
    · intro w
      by_cases he : w = hole P Q a
      · subst w; exact ⟨j,lt_of_lt_of_le hi (le_max_right ..)⟩
      have hh : ¬∀ l, base P Q a l ≤ (P l w).val := fun hb => he (hole_unique P Q a w hb)
      push Not at hh
      obtain ⟨l,hl⟩ := hh
      exact ⟨l,lt_of_lt_of_le hl (le_max_left ..)⟩
    · intro w i h
      obtain ⟨l,hl,hmin⟩ := exists_min_image (univ.filter fun i => (P i w).val < r i)
        (Q w) ⟨i,by simp [h]⟩
      have hlt := (mem_filter.mp hl).2
      refine ⟨l,?_,hmin _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
      apply le_antisymm (Nat.succ_le_of_lt hlt)
      apply max_le
      · by_contra! hx
        obtain ⟨j,hj,hq⟩ := base_winner P Q a w l (by omega)
        have hj' : (P j w).val < r j := lt_of_lt_of_le
          (show (P j w).val < base P Q a j by omega) (le_max_left ..)
        have he := (Q w).injective (le_antisymm hq (hmin j (mem_filter.mpr ⟨mem_univ _,hj'⟩)))
        subst j; omega
      · by_contra! hx
        obtain ⟨j,hj,hq⟩ := (faithful ⟨P,Q⟩ t).best w l (by change (P l w).val < _; omega)
        have hz : (P j w).val+1 = _ := (faithful ⟨P,Q⟩ t).last w j hj
        have hj' : (P j w).val < r j := lt_of_lt_of_le
          (show (P j w).val < (run ⟨P,Q⟩ t).next j by omega) (le_max_right ..)
        have he := (Q w).injective (le_antisymm hq (hmin j (mem_filter.mpr ⟨mem_univ _,hj'⟩)))
        subst j; omega
  exact least_result hc

lemma unique_hole (P Q : Lists n) (a : Fin n) (t : ℕ) (i j : Fin n)
    (hi : (P i (hole P Q a)).val < (run ⟨P,Q⟩ t).next i)
    (hj : (P j (hole P Q a)).val < (run ⟨P,Q⟩ t).next j) : i = j := by
  induction t with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ t ih =>
    rw [run_succ] at hi hj
    cases e : pick (run ⟨P,Q⟩ t) with
    | none => rw [idle _ e] at hi hj; exact ih hi hj
    | some b =>
      by_contra he
      have hold : ∃ l, (P l (hole P Q a)).val < (run ⟨P,Q⟩ t).next l := by
        rw [next_step _ e] at hi hj
        by_cases h : i = b
        · rw [update_of_ne (show j ≠ b by exact fun hh => he (h.trans hh.symm))] at hj
          exact ⟨j,hj⟩
        rw [update_of_ne h] at hi
        exact ⟨i,hi⟩
      obtain ⟨l,hl⟩ := hold
      have bound (v : Fin n) (hv : (P v (hole P Q a)).val < (proposalStep ⟨P,Q⟩ (run ⟨P,Q⟩ t)).next v) :
          (P v (hole P Q a)).val < (run ⟨P,Q⟩ t).next v := by
        have lo := hole_free P Q a v
        have up := reached_hole P Q a t l hl v
        have h := run_le_end P Q (t+1) v
        rw [run_succ] at h
        omega
      exact he (ih (bound i hi) (bound j hj))

def Single (P Q : Lists n) (a : Fin n) : Prop :=
  ∃ w, Seat P Q a w ∧ ∀ i, i ≠ a → ranks P Q i ≤ (P i w).val

lemma single_iff (P Q : Lists n) (a : Fin n) :
    Single P Q a ↔ (P a (hole P Q a)).val + 1 = ranks P Q a := by
  constructor
  · rintro ⟨w,hs,h⟩
    have he := hole_unique P Q a w (fun i => by
      by_cases hi : i = a
      · simp [base,hi]
      rw [base,ite_eq_right hi]
      exact (rank_le (low_last Q a) (P := P) (T := P) (fun _ _ => rfl) i hi).trans (h i hi))
    rw [← he]; exact hs.1
  · intro h
    obtain ⟨w,hs⟩ := seat P Q a
    have he := (P a).injective (Fin.ext (Nat.add_right_cancel (hs.1.trans h.symm)))
    subst w
    refine ⟨_,hs,?_⟩
    intro i hi
    by_contra! hx
    exact hi (unique_hole P Q a (n*n) i a hx (show (P a (hole P Q a)).val < ranks P Q a by omega))

end
end KnuthDA.First

end KnuthSingleSource

/- KnuthSingletonScore -/
section KnuthSingletonScoreSource

/- Counting ranks at schools with a single applicant, over the original
finite preference space. A swap is made only in the unexamined suffix. -/
open Finset Function StableMarriage KnuthStableMarriage
namespace KnuthDA.First
variable {n : ℕ}
noncomputable section

def lone (P Q : Lists n) (a : Fin n) : ℝ :=
  if (P a (hole P Q a)).val + 1 = ranks P Q a then 1 else 0

lemma lone_iff (P Q : Lists n) (a) : lone P Q a = 1 ↔ Single P Q a := by
  simp [lone,single_iff]

lemma hole_slots (Q : Lists n) (a k : Fin n) (c : ℝ) :
    (∑ P : Lists n, if k.val < ranks P Q a then c else 0) =
    ∑ P : Lists n, if k.val+1 = ranks P Q a then
      ((n-k.val : ℕ) : ℝ) * c * lone P Q a else 0 := by
  let hit := fun (P : Lists n) (l : Fin n) => if P a (hole P Q a) = l then c else 0
  have swap (l : Fin n) (hl : k ≤ l) :
      (∑ P ∈ live Q a k, hit P l) = ∑ P ∈ live Q a k, hit P k := by
    have cl := live_swap Q a k l hl
    refine sum_nbij' (swapTail a k l) (swapTail a k l) cl cl
      (fun P _ => swap_twice ..) (fun P _ => swap_twice ..) ?_
    intro P _
    have hp : SameOthers P (swapTail a k l P) a := fun j h => by simp [swapTail,h]
    unfold hit
    rw [← hole_indep hp]
    simp only [swapTail,update_self,Equiv.trans_apply]
    have he (x : Fin n) : Equiv.swap k l x = k ↔ x = l := by
      exact ⟨fun h => (Equiv.swap k l).injective (h.trans (Equiv.swap_apply_right k l).symm), fun h => by rw [h,Equiv.swap_apply_right]⟩
    simp only [he]
  calc
    _ = ∑ _ ∈ live Q a k, c := (sum_filter ..).symm
    _ = ∑ P ∈ live Q a k, ∑ l ∈ Ici k, hit P l := by
      refine sum_congr rfl (fun P hp => ?_)
      have h := (through P Q a k).mp (live_iff.mp hp) _ (hole_mem P Q a)
      simp [hit,h]
    _ = ∑ l ∈ Ici k, ∑ P ∈ live Q a k, hit P k := by
      rw [sum_comm]
      exact sum_congr rfl fun l hl => swap l (mem_Ici.mp hl)
    _ = _ := by
      rw [sum_const,Fin.card_Ici,nsmul_eq_mul,live,sum_filter,mul_sum]
      refine sum_congr rfl (fun P _ => ?_)
      have h := (menu_minimum P Q a).2 _ (hole_mem P Q a)
      by_cases hl : k.val < ranks P Q a
      · by_cases hk : k.val+1 = ranks P Q a
        · have he : P a (hole P Q a) = k ↔ (P a (hole P Q a)).val+1 = ranks P Q a := by
            rw [Fin.ext_iff]; omega
          simp only [hl, hk, hit,he,lone,ite_true]
          split <;> simp
        · have he : P a (hole P Q a) ≠ k := by rw [Ne,Fin.ext_iff];omega
          simp [hit,he,hk]
      · have hk : k.val+1 ≠ ranks P Q a := by omega
        simp [hl,hk]

lemma hole_integral (Q : Lists n) (a : Fin n) (c : ℕ → ℝ) :
    (∑ P : Lists n, ∑ k ∈ range (ranks P Q a), c k) =
    ∑ P : Lists n, ((n-(ranks P Q a - 1) : ℕ) : ℝ) *
      c (ranks P Q a - 1) * lone P Q a := by
  calc
    _ = ∑ P : Lists n, ∑ k : Fin n, if k.val < ranks P Q a then c k.val else 0 :=
      sum_congr rfl fun P _ => (prefix_range (rank_pos_le P Q a).2 c).symm
    _ = ∑ P : Lists n, ∑ k : Fin n, if k.val+1 = ranks P Q a then
        ((n-k.val : ℕ) : ℝ) * c k.val * lone P Q a else 0 := by
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun k _ => hole_slots Q a k (c k.val)
    _ = _ := sum_congr rfl fun P _ => at_end (rank_pos_le P Q a)
      (fun k => ((n-k : ℕ) : ℝ) * c k * lone P Q a)

theorem singleton_count (Q : Lists n) :
    (∑ a, ∑ P : Lists n, lone P Q a) = (Fintype.card (Lists n) : ℝ) * harmonic n := by
  rw [← clock_total]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have he := hole_integral Q a (fun k => 1/((n-k : ℕ) : ℝ))
  refine Eq.trans ?_ he.symm
  apply sum_congr rfl
  intro P _
  have hm := rank_pos_le P Q a
  have hp : (0:ℝ) < (↑(n-(ranks P Q a - 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n-(ranks P Q a - 1) by omega)
  rw [mul_one_div_cancel hp.ne',one_mul]

def singletonLoad (P Q : Lists n) : ℝ :=
    ∑ a, (ranks P Q a : ℝ) * lone P Q a

theorem singleton_identity (Q : Lists n) :
    expectedProposals Q + (∑ P : Lists n, singletonLoad P Q) / (Fintype.card (Lists n) : ℝ) =
    ((n:ℝ)+1) * harmonic n := by
  have cost (a : Fin n) : (∑ P : Lists n, (ranks P Q a : ℝ)) +
      (∑ P : Lists n, (ranks P Q a : ℝ) * lone P Q a) =
      ((n:ℝ)+1) * ∑ P : Lists n, lone P Q a := by
    have he := hole_integral Q a (fun _ => 1)
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at he
    rw [he,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro P _
    have hm := rank_pos_le P Q a
    have hr : n-(ranks P Q a - 1) = n + 1 - ranks P Q a := by omega
    rw [hr,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    ring
  have ht := sum_congr (rfl : (univ : Finset (Fin n)) = univ) (fun a _ => cost a)
  rw [sum_add_distrib,← mul_sum,singleton_count,sum_comm] at ht
  conv_lhs at ht => rhs; rw [sum_comm]
  have hc : 0 < (Fintype.card (Lists n) : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold expectedProposals singletonLoad numProposals
  simp_rw [Nat.cast_sum]
  rw [← add_div, div_eq_iff hc.ne']
  exact ht.trans (by ring)

theorem minimum_iff_singletons (Q : Priorities n) :
    (((n:ℝ)+1) * (harmonic n : ℝ) - n ≤ expectedProposals Q) ↔
    ((∑ P : Lists n, singletonLoad P Q) / (Fintype.card (Lists n) : ℝ) ≤ n) := by
  constructor <;> intro h <;> linarith only [h, singleton_identity Q]

end
end KnuthDA.First

end KnuthSingletonScoreSource

/- KnuthTilt -/
section KnuthTiltSource

/- A second decomposition. The product is the probability that an extra
school inserted independently in each list has not yet been reached. -/
open Finset Function StableMarriage KnuthStableMarriage
namespace KnuthDA
variable {n : ℕ}
noncomputable section

def tailFactor (n k : ℕ) : ℝ := ((n-k : ℕ) + 1 : ℝ) / (n+1 : ℝ)
def spent (n k : ℕ) : ℝ := (harmonic (n+1) : ℝ) - harmonic (n-k+1)
def survival (s : State n) : ℝ := ∏ i, tailFactor n (s.next i)
def duration (s : State n) : ℝ :=
  (∑ i, spent n (s.next i)) + (harmonic ((vacant s).card+1) : ℝ) - 1
def mart (s : State n) : ℝ :=
  survival s / ((vacant s).card + 1 : ℝ) * duration s
def coef (s : State n) (i : Fin n) : ℝ :=
  let u := ((vacant s).card : ℝ)
  let a := ((n-s.next i : ℕ) : ℝ)
  survival s / (a+1) * (duration s + 1/(a+1) - 1) / (u*(u+1))

lemma spent_succ {k : ℕ} (h : k < n) :
    spent n (k+1) = spent n k + 1 / (((n-k : ℕ) : ℝ)+1) := by
  unfold spent
  rw [show n-(k+1)+1 = n-k by omega,harmonic_succ (n-k)]
  push_cast
  ring

lemma tail_succ {k : ℕ} (h : k < n) :
    tailFactor n (k+1) = tailFactor n k / (((n-k : ℕ) : ℝ)+1) * ((n-k : ℕ) : ℝ) := by
  unfold tailFactor
  have he : ((n-(k+1) : ℕ) : ℝ) + 1 = ((n-k : ℕ) : ℝ) := by
    exact_mod_cast (show n-(k+1)+1=n-k by omega)
  rw [he]
  field_simp

lemma survival_step (p : Profile n) {s : State n} {i} (e : pick s = some i) :
    survival (proposalStep p s) =
      survival s / (((n - s.next i : ℕ) : ℝ)+1) * ((n - s.next i : ℕ) : ℝ) := by
  let f := fun j => tailFactor n (s.next j)
  have aux : (fun j => tailFactor n ((proposalStep p s).next j)) =
      update f i (tailFactor n (s.next i+1)) := by
    funext j
    by_cases hh : j = i <;> simp [next_step _ e,hh,f]
  unfold survival
  rw [aux,prod_update_of_mem (mem_univ i), tail_succ (picked e).1]
  change _ = (∏ j, f j) / _ * _
  rw [← mul_prod_erase _ f (mem_univ i),sdiff_singleton_eq_erase]
  unfold f
  ring

lemma duration_step (p : Profile n) {s : State n} {i} (e : pick s = some i) :
    duration (proposalStep p s) = duration s + 1 / (((n - s.next i : ℕ) : ℝ)+1)
       - hit s p.manRank i ⟨_,(picked e).1⟩ / ((vacant s).card + 1 : ℝ) := by
  let f := fun j => spent n (s.next j)
  have aux : (fun j => spent n ((proposalStep p s).next j)) =
      update f i (spent n (s.next i+1)) := by
    funext j
    by_cases hh : j = i <;> simp [next_step _ e,hh,f]
  let w := (p.manRank i).symm ⟨_,(picked e).1⟩
  unfold duration
  rw [aux,sum_update_of_mem (mem_univ i), spent_succ (picked e).1,vacant_step _ e]
  have hf : (∑ j, spent n (s.next j)) = spent n (s.next i) + ∑ j ∈ univ.erase i, f j :=
    (add_sum_erase _ f (mem_univ i)).symm
  rw [hf,sdiff_singleton_eq_erase]
  unfold hit
  by_cases hw : w ∈ vacant s
  · have hu : 0 < (vacant s).card := card_pos.mpr ⟨w,hw⟩
    rw [card_erase_of_mem hw, Nat.sub_add_cancel hu,
      ite_eq_left ((mem_vacant ..).mp hw), harmonic_succ (vacant s).card]
    push_cast
    ring
  · rw [erase_eq_of_notMem hw,ite_eq_right (mt (mem_vacant ..).mpr hw)]
    ring

lemma mart_step (p : Profile n) {s : State n} {i} (e : pick s = some i)
    (hu : 0 < (vacant s).card) :
    mart (proposalStep p s) - mart s = coef s i *
      (((n-s.next i : ℕ) : ℝ) * hit s p.manRank i ⟨_,(picked e).1⟩ - (vacant s).card) := by
  let w := (p.manRank i).symm ⟨_,(picked e).1⟩
  have hpos : 0 < ((vacant s).card : ℝ) := by exact_mod_cast hu
  unfold mart
  rw [survival_step _ e,duration_step _ e,vacant_step _ e]
  unfold hit
  simp only [coef]
  by_cases hw : w ∈ vacant s
  · rw [card_erase_of_mem hw,Nat.cast_sub hu,Nat.cast_one,
        ite_eq_left ((mem_vacant ..).mp hw), sub_add_cancel]
    field_simp
    ring
  · rw [erase_eq_of_notMem hw,ite_eq_right (mt (mem_vacant ..).mpr hw)]
    field_simp
    ring

lemma mart_constant (Q : Lists n) (t : ℕ) :
    (∑ P : Lists n, mart (run ⟨P,Q⟩ (t+1))) = ∑ P : Lists n, mart (run ⟨P,Q⟩ t) := by
  apply by_state Q t
  intro s
  by_cases hz : (reach Q t s).Nonempty
  · obtain ⟨P,hP⟩ := hz
    have hs := mem_reach.mp hP
    rw [← sub_eq_zero, ← sum_sub_distrib]
    have aux : ∀ R ∈ reach Q t s,
        mart (run ⟨R,Q⟩ (t+1)) - mart (run ⟨R,Q⟩ t) =
        mart (proposalStep ⟨R,Q⟩ s) - mart s :=
      fun R hR => by rw [run_succ,mem_reach.mp hR]
    rw [sum_congr rfl aux]
    cases e : pick s with
    | none => simp [idle _ e]
    | some i =>
      have hg : Good s := hs ▸ good ⟨P,Q⟩ t
      have hu := card_pos.mpr (seat_exists hg (picked e).2)
      simp_rw [mart_step _ e hu]
      rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
        hits_sum Q t s i _ rfl, sub_self,mul_zero]
  · rw [not_nonempty_iff_eq_empty.mp hz]; simp

end
end KnuthDA

end KnuthTiltSource

/- KnuthTail -/
section KnuthTailSource

/- The conjectural lower bound is the expectation of an explicit
weighted harmonic function of the final proposal counts. -/
open Finset Function StableMarriage KnuthStableMarriage
namespace KnuthDA
variable {n : ℕ}
noncomputable section

def finished (P Q : Lists n) := run ⟨P,Q⟩ (n*n)
def unitGap (P Q : Lists n) (i : Fin n) : ℝ :=
  let s := finished P Q
  (s.next i : ℝ) - ((n:ℝ)+1)^2 * survival s * spent n (s.next i)

lemma mart_initial (n : ℕ) :
    ((n:ℝ)+1)^2 * mart (init n) = ((n:ℝ)+1) * (harmonic n : ℝ) - n := by
  have hv : vacant (init n) = univ := by ext w; simp [mem_vacant,init]
  have hs : survival (init n) = 1 := by
    have hne : (n:ℝ)+1 ≠ 0 := by positivity
    simp [survival,init,tailFactor,hne]
  have hd : duration (init n) = (harmonic (n+1) : ℝ) - 1 := by
    unfold duration
    rw [hv,card_univ,Fintype.card_fin]
    simp [init,spent]
  rw [mart,hs,hd,hv,card_univ,Fintype.card_fin,harmonic_succ]
  push_cast
  field_simp
  ring

lemma mart_total (Q : Lists n) (t : ℕ) :
    ∑ P : Lists n, mart (run ⟨P,Q⟩ t) = ∑ _ : Lists n, mart (init n) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [mart_constant,ih]

lemma sum_unitGap (P Q : Lists n) :
    (∑ i, unitGap P Q i) =
      ↑(numProposals ⟨P,Q⟩) - ((n:ℝ)+1)^2 * mart (finished P Q) := by
  have he : vacant (finished P Q) = ∅ := terminal _
  have hc : (∑ i, ((finished P Q).next i : ℝ)) = ↑(numProposals ⟨P,Q⟩) := by
    rw [← Nat.cast_sum]; rfl
  have hu : (harmonic 1 : ℝ) = 1 := by simp [harmonic_succ]
  simp only [unitGap,sum_sub_distrib,← mul_sum,hc,mart,duration,he,card_empty,
    zero_add,hu,add_sub_cancel_right,Nat.cast_zero,div_one]
  ring

def weightedGap (Q : Lists n) : ℝ :=
  ∑ i, ∑ P : Lists n, unitGap P Q i

lemma gap_eq (Q : Lists n) : weightedGap Q = turnover Q := by
  rw [← exact_turnover,← exact_sum]
  unfold weightedGap
  rw [sum_comm]
  simp_rw [sum_unitGap]
  rw [sum_sub_distrib, ← mul_sum,show (∑ P, mart (finished P Q)) =
    ∑ _ : Lists n, mart (init n) from mart_total Q (n*n)]
  rw [sum_const,card_univ,nsmul_eq_mul,← mart_initial]
  ring

theorem minimum_iff_weighted (Q : Priorities n) :
    ((n+1 : ℝ) * (harmonic n : ℝ) - n ≤ expectedProposals Q) ↔
       0 ≤ ∑ i, ∑ P : Lists n, unitGap P Q i := by
  rw [minimum_proposals_iff, ← gap_eq]
  rfl

theorem minimum_of_each_applicant (Q : Priorities n)
    (h : ∀ i, 0 ≤ ∑ P : Lists n, unitGap P Q i) :
    (n+1 : ℝ) * (harmonic n : ℝ) - n ≤ expectedProposals Q :=
  (minimum_iff_weighted Q).mpr (sum_nonneg (fun i _ => h i))

end
end KnuthDA

end KnuthTailSource

/- KnuthGhost -/
section KnuthGhostSource

/- Insert a universally rejecting school independently at a uniform position
in each student's list. The fixed upstream DA algorithm is used unchanged.
The set of students reaching the new school is called the marked set. -/

open Finset Function StableMarriage KnuthStableMarriage
namespace KnuthDA.Ghost
open KnuthDA.First
variable {n : ℕ}
noncomputable section

def rate (P Q : Lists n) (i : Fin n) : ℝ := (ranks P Q i : ℝ) / (n + 1 : ℝ)

def prob (P Q : Lists n) (S : Finset (Fin n)) : ℝ :=
  (∏ i ∈ S, rate P Q i) * ∏ i ∈ Sᶜ, tailFactor n (ranks P Q i)

lemma split_rate (P Q : Lists n) (i : Fin n) :
    rate P Q i + tailFactor n (ranks P Q i) = 1 := by
  rw [rate, tailFactor, Nat.cast_sub (rank_pos_le P Q i).2]
  field_simp
  ring

lemma prob_nonneg (P Q : Lists n) (S : Finset (Fin n)) : 0 ≤ prob P Q S := by
  unfold prob rate tailFactor
  exact mul_nonneg (prod_nonneg fun _ _ => by positivity) (prod_nonneg fun _ _ => by positivity)

lemma prob_total (P Q : Lists n) : (∑ S, prob P Q S) = 1 := by
  unfold prob
  rw [← Fintype.prod_add]
  simp [split_rate]

lemma prob_empty (P Q : Lists n) : prob P Q ∅ = survival (finished P Q) := by
  simp only [prob, prod_empty, one_mul, compl_empty]
  rfl

lemma prob_marginal (P Q : Lists n) (i : Fin n) :
    (∑ S : Finset (Fin n), if i ∈ S then prob P Q S else 0) = rate P Q i := by
  let g (j : Fin n) := if j = i then (0:ℝ) else tailFactor n (ranks P Q j)
  have h (j : Fin n) : rate P Q j + g j = if j = i then rate P Q i else 1 := by
    by_cases he : j = i
    · simp [g,he]
    · simp [g,he,split_rate]
  calc
    _ = ∑ S : Finset (Fin n), (∏ j ∈ S, rate P Q j) * ∏ j ∈ Sᶜ, g j := by
      apply sum_congr rfl
      intro S _
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi, prob]
        congr 1
        refine prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := fun he => mem_compl.mp hj (he.symm ▸ hi)
        simp [g, hji]
      · rw [ite_eq_right hi, prod_eq_zero (mem_compl.mpr hi) (show g i = 0 by simp [g]),mul_zero]
    _ = _ := by rw [← Fintype.prod_add]; simp [h]

/-- The conditional probability of seeing no ghost before the end, up to
the current number of untouched schools. -/
def avoid (s : State n) : ℝ := survival s / ((vacant s).card + 1 : ℝ)

lemma avoid_step (p : Profile n) {s : State n} {i} (e : pick s = some i)
    (hu : 0 < (vacant s).card) :
    avoid (proposalStep p s) - avoid s =
      (survival s / ((((n-s.next i : ℕ) : ℝ)+1) *
        ((vacant s).card : ℝ) * ((vacant s).card+1 : ℝ))) *
      (((n-s.next i : ℕ) : ℝ) * hit s p.manRank i ⟨_,(picked e).1⟩ - (vacant s).card) := by
  let w := (p.manRank i).symm ⟨s.next i,(picked e).1⟩
  have hpos : 0 < ((vacant s).card : ℝ) := by exact_mod_cast hu
  unfold avoid
  rw [survival_step _ e,vacant_step _ e]
  unfold hit
  by_cases hw : w ∈ vacant s
  · rw [card_erase_of_mem hw,Nat.cast_sub hu,Nat.cast_one,
        ite_eq_left ((mem_vacant ..).mp hw), sub_add_cancel]
    field_simp
    ring
  · rw [erase_eq_of_notMem hw,ite_eq_right (mt (mem_vacant ..).mpr hw)]
    field_simp
    ring

lemma avoid_constant (Q : Lists n) (t : ℕ) :
    (∑ P : Lists n, avoid (run ⟨P,Q⟩ (t+1))) = ∑ P : Lists n, avoid (run ⟨P,Q⟩ t) := by
  apply by_state Q t
  intro s
  by_cases hz : (reach Q t s).Nonempty
  · obtain ⟨P,hP⟩ := hz
    have hs := mem_reach.mp hP
    rw [← sub_eq_zero, ← sum_sub_distrib]
    have aux : ∀ R ∈ reach Q t s,
        avoid (run ⟨R,Q⟩ (t+1)) - avoid (run ⟨R,Q⟩ t) =
        avoid (proposalStep ⟨R,Q⟩ s) - avoid s :=
      fun R hR => by rw [run_succ,mem_reach.mp hR]
    rw [sum_congr rfl aux]
    cases e : pick s with
    | none => simp [idle _ e]
    | some i =>
      have hg : Good s := hs ▸ good ⟨P,Q⟩ t
      have hu := card_pos.mpr (seat_exists hg (picked e).2)
      simp_rw [avoid_step _ e hu]
      rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
        hits_sum Q t s i _ rfl, sub_self,mul_zero]
  · rw [not_nonempty_iff_eq_empty.mp hz]; simp

lemma avoid_total (Q : Lists n) (t : ℕ) :
    (∑ P : Lists n, avoid (run ⟨P,Q⟩ t)) = ∑ _ : Lists n, avoid (init n) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [avoid_constant,ih]

theorem empty_total (Q : Lists n) :
    (∑ P : Lists n, prob P Q ∅) = Fintype.card (Lists n) / (n+1 : ℝ) := by
  have hs : survival (init n) = 1 := by
    have hne : (n:ℝ)+1 ≠ 0 := by positivity
    simp [survival,init,tailFactor,hne]
  have hv : vacant (init n) = univ := by ext w; simp [mem_vacant,init]
  have hf (P : Lists n) : prob P Q ∅ = avoid (run ⟨P,Q⟩ (n*n)) := by
    rw [prob_empty,avoid,terminal,card_empty,Nat.cast_zero,zero_add,div_one]
    rfl
  simp_rw [hf]
  rw [avoid_total,sum_const,card_univ,nsmul_eq_mul,avoid,hs,hv,card_univ,Fintype.card_fin]
  ring

def score (P Q : Lists n) (S : Finset (Fin n)) : ℝ :=
  (if S = ∅ then 0 else 1) - ∑ i ∈ S, lone P Q i

lemma nonempty_sum (P Q : Lists n) :
    (∑ S : Finset (Fin n), prob P Q S * (if S = ∅ then (0:ℝ) else 1)) =
    1 - prob P Q ∅ := by
  calc
    _ = ∑ S : Finset (Fin n), (prob P Q S - if S = ∅ then prob P Q ∅ else 0) := by
      refine sum_congr rfl fun S _ => ?_
      by_cases h : S = ∅ <;> simp [h]
    _ = _ := by rw [sum_sub_distrib,prob_total]; simp

lemma marked_load (P Q : Lists n) :
    (∑ S : Finset (Fin n), prob P Q S * ∑ i ∈ S, lone P Q i) =
      singletonLoad P Q / (n + 1 : ℝ) := by
  calc
    _ = ∑ S : Finset (Fin n), ∑ i : Fin n,
        (if i ∈ S then prob P Q S else 0) * lone P Q i := by
      refine sum_congr rfl fun S _ => ?_
      simp_rw [ite_mul, zero_mul]
      rw [← sum_filter]
      simp [mul_sum]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul, prob_marginal]
      unfold singletonLoad rate
      rw [sum_div]
      exact sum_congr rfl fun i _ => by ring

theorem ghost_balance (Q : Lists n) :
    (∑ P : Lists n, ∑ S, prob P Q S * score P Q S) =
    ((Fintype.card (Lists n) : ℝ) * n - ∑ P : Lists n, singletonLoad P Q) / (n + 1 : ℝ) := by
  simp only [score, mul_sub]
  have h (P : Lists n) :
      (∑ S : Finset (Fin n), (prob P Q S * (if S = ∅ then 0 else 1) -
        prob P Q S * ∑ i ∈ S, lone P Q i)) =
        (1 - prob P Q ∅) - singletonLoad P Q / (n + 1 : ℝ) := by
    rw [sum_sub_distrib,nonempty_sum,marked_load]
  simp_rw [h]
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    empty_total,← sum_div]
  field_simp
  ring

theorem minimum_iff_ghost (Q : Priorities n) :
    (((n:ℝ)+1) * (harmonic n : ℝ) - n ≤ expectedProposals Q) ↔
    0 ≤ ∑ P : Lists n, ∑ S, prob P Q S * score P Q S := by
  have hc : 0 < (Fintype.card (Lists n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn : 0 < (n + 1 : ℝ) := by positivity
  rw [minimum_iff_singletons,div_le_iff₀ hc, ghost_balance, le_div_iff₀ hn,
    zero_mul,sub_nonneg,mul_comm]

/-- Number of ways to order the rejected and untouched options around
a fixed assignment of rank r in a list of length n. -/
def listOrders (n r : ℕ) : ℝ :=
  (Nat.factorial (r-1) : ℝ) * (Nat.factorial (n-r) : ℝ)

lemma listOrders_pos (n r : ℕ) : 0 < listOrders n r := by
  unfold listOrders
  exact mul_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)

/-- Rejected options include the extra school precisely for a marked student. -/
def expandedRank (P Q : Lists n) (S : Finset (Fin n)) (i : Fin n) : ℕ :=
  ranks P Q i + if i ∈ S then 1 else 0

def orders (P Q : Lists n) : ℝ := ∏ i, listOrders n (ranks P Q i)

def markedOrders (P Q : Lists n) (S : Finset (Fin n)) : ℝ :=
  ∏ i, listOrders (n+1) (expandedRank P Q S i)

lemma order_step (P Q : Lists n) (S : Finset (Fin n)) (i : Fin n) :
    (if i ∈ S then rate P Q i else tailFactor n (ranks P Q i)) *
      (listOrders n (ranks P Q i) * ((n:ℝ)+1)) =
    listOrders (n+1) (expandedRank P Q S i) := by
  have h := rank_pos_le P Q i
  let r := ranks P Q i
  have hfac : Nat.factorial r = r * Nat.factorial (r-1) := by
    have hr : (r-1)+1 = r := Nat.sub_add_cancel h.1
    simpa only [hr] using Nat.factorial_succ (r-1)
  by_cases hi : i ∈ S
  · simp only [hi, ite_true, rate, listOrders, expandedRank,
      Nat.add_sub_cancel, Nat.add_sub_add_right]
    rw [show Nat.factorial (ranks P Q i) = _ from hfac]
    push_cast
    unfold r
    field_simp
  · have hd : n+1-ranks P Q i = (n-ranks P Q i)+1 := by omega
    simp only [hi, ite_false, tailFactor, listOrders, expandedRank, add_zero, hd,
      Nat.factorial_succ]
    push_cast
    field_simp

lemma prob_product (P Q : Lists n) (S : Finset (Fin n)) :
    prob P Q S = ∏ i, (if i ∈ S then rate P Q i else tailFactor n (ranks P Q i)) := by
  rw [← prod_mul_prod_compl S]
  unfold prob
  congr 1
  · exact prod_congr rfl fun i hi => (ite_eq_left hi).symm
  · exact prod_congr rfl fun i hi => (ite_eq_right (mem_compl.mp hi)).symm

theorem prob_orders (P Q : Lists n) (S : Finset (Fin n)) :
    prob P Q S = markedOrders P Q S / (orders P Q * ((n:ℝ)+1)^n) := by
  have ho : 0 < orders P Q := prod_pos fun _ _ => listOrders_pos _ _
  rw [eq_div_iff (by positivity), prob_product]
  have h := prod_congr (rfl : (univ : Finset (Fin n)) = univ) (fun i _ => order_step P Q S i)
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at h
  exact h

theorem minimum_iff_ghost_orders (Q : Priorities n) :
    (((n:ℝ)+1) * (harmonic n : ℝ) - n ≤ expectedProposals Q) ↔
    0 ≤ ∑ P : Lists n, ∑ S,
      markedOrders P Q S / orders P Q * score P Q S := by
  rw [minimum_iff_ghost]
  have hd : 0 < ((n:ℝ)+1)^n := by positivity
  have h (P : Lists n) (S : Finset (Fin n)) :
      prob P Q S * score P Q S =
      (markedOrders P Q S / orders P Q * score P Q S) / ((n:ℝ)+1)^n := by
    rw [prob_orders,← div_div]
    ring
  simp_rw [h, ← sum_div]
  rw [le_div_iff₀ hd, zero_mul]


end
end KnuthDA.Ghost

end KnuthGhostSource

/- KnuthMinimum -/
section KnuthMinimumSource

/- Realization of labeled records and the exact fiber sizes for the upstream algorithm. -/

open Finset Equiv Function StableMarriage KnuthStableMarriage
noncomputable section
open scoped Classical
namespace KnuthDA.Bridge
open Rec KnuthDA.Graph ListCount
variable {n : ℕ} {P Q : Lists n} {r : Data (Fin n)} {S : Finset (Fin n)}

def priority (Q : Lists n) (w i : Fin n) : ℕ := (Q w i).val

lemma inj_priority (Q : Lists n) (w) : Injective (priority Q w) :=
  fun _ _ h => (Q w).injective (Fin.ext h)

def Reports (P : Lists n) (r : Data (Fin n)) : Prop :=
  ∀ i j, r.g i j ↔ P j (r.μ i) < P j (r.μ j)

def Ends (P Q : Lists n) (r : Data (Fin n)) : Prop :=
  ∀ i, (P i (r.μ i)).val + 1 = ranks P Q i

lemma sink {ι : Type} [DecidableEq ι] {g : ι → ι → Prop} {T : Finset ι}
    (hd : DAG g T) (hn : T.Nonempty) : ∃ i ∈ T, ∀ j ∈ T, ¬g i j := by
  induction T using Finset.strongInductionOn
  next T ih =>
    obtain ⟨a,ha,h0⟩ := hd T (Subset.refl _) hn
    by_cases h : (T.erase a).Nonempty
    · obtain ⟨i,hi,h1⟩ := ih (T.erase a) (erase_ssubset ha)
        (fun B hb => hd B (hb.trans (erase_subset _ _))) h
      refine ⟨i,(mem_erase.mp hi).2,fun j hj => ?_⟩
      by_cases he : j = a
      · subst j; exact h0 _ (mem_erase.mp hi).2
      exact h1 j (mem_erase.mpr ⟨he,hj⟩)
    · refine ⟨a,ha,fun j hj => ?_⟩
      have he : j = a := of_not_not fun hj' => h ⟨j,mem_erase.mpr ⟨hj',hj⟩⟩
      rw [he]
      exact h0 a ha

lemma covers (h : Reports P r) (e : Ends P Q r) (i j) :
    (P j (r.μ i)).val < ranks P Q j ↔ j = i ∨ r.g i j := by
  rw [← e j, h i j, Nat.lt_succ_iff]
  have he : (P j (r.μ i)).val = (P j (r.μ j)).val ↔ j = i :=
    ⟨fun a => (r.μ.injective ((P j).injective (Fin.ext a))).symm, fun a => by rw [a]⟩
  omega

lemma strict_from (h : Reports P r) (hs : ∀ i, Seat P Q i (r.μ i)) :
    r.strict (priority Q) := by
  have e : Ends P Q r := fun i => (hs i).1
  intro i j hg
  have hle := (hs i).2 j ((covers h e i j).mpr (Or.inr hg))
  have hne : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ ((h _ _).mp hg)
  exact (show Q (r.μ i) i < Q (r.μ i) j from
    lt_of_le_of_ne hle (fun he => hne ((Q _).injective he)))

/-- A cycle of best losing applicants would provide a strictly shorter
    terminal certificate. Each member picks a predecessor in the cycle. -/
lemma actual_valid (h : Reports P r) (hs : ∀ i, Seat P Q i (r.μ i)) :
    Rec.Valid (priority Q) r := by
  have e : Ends P Q r := fun i => (hs i).1
  refine ⟨strict_from h hs,?_⟩
  intro T _ hn
  by_contra! bad
  have ex (j : Fin n) : ∃ i, (j ∈ T → i ∈ T ∧ r.best (priority Q) i j) ∧
      (j ∉ T → i = j) := by
    by_cases hj : j ∈ T
    · obtain ⟨i,hi,hb⟩ := bad j hj
      exact ⟨i,fun _ => ⟨hi,hb⟩,fun nh => (nh hj).elim⟩
    · exact ⟨j,fun he => (hj he).elim,fun _ => rfl⟩
  choose x hx using ex
  let z := fun j => (P j (r.μ (x j))).val + 1
  have better (j) (hj : j ∈ T) : z j < ranks P Q j := by
    have he : (P j (r.μ (x j))).val < (P j (r.μ j)).val :=
      (h _ _).mp (((hx j).1 hj).2.1)
    rw [← e j]
    exact Nat.succ_lt_succ he
  have weak (j) : z j ≤ ranks P Q j := by
    by_cases hj : j ∈ T
    · exact (better _ hj).le
    · unfold z; rw [(hx j).2 hj,e j]
  have hc : Certificate ⟨P,Q⟩ z := by
    intro j
    refine ⟨r.μ (x j),rfl,?_⟩
    intro k hk
    have hw : (P k (r.μ (x j))).val < z k := hk
    have h0 := hw.trans_le (weak k)
    by_cases hj : j ∈ T
    · have hj' := (hx j).1 hj
      rcases (covers h e _ _).mp h0 with hke | hkg
      · have h1 := better k (hke ▸ hj'.1)
        have h2 := e k
        rw [← hke] at hw
        omega
      · exact (show priority Q (r.μ (x j)) j ≤ priority Q (r.μ (x j)) k from hj'.2.2 k hkg)
    · rw [(hx j).2 hj] at h0 ⊢
      exact (hs j).2 k h0
  obtain ⟨j,hj⟩ := hn
  exact (not_lt.mpr (least_result hc j)) (better j hj)


def assigned (P Q : Lists n) : Perm (Fin n) :=
  Equiv.ofBijective (fun i => (seat P Q i).choose)
    (Finite.injective_iff_bijective.mp (seat_injective (fun i => (seat P Q i).choose_spec)))

lemma held (P Q : Lists n) (i) : Seat P Q i (assigned P Q i) :=
  (seat P Q i).choose_spec

lemma ends_of_valid (h : Reports P r) (hv : Rec.Valid (priority Q) r) : Ends P Q r := by
  let z := fun j => (P j (r.μ j)).val + 1
  have hc : Certificate ⟨P,Q⟩ z := by
    intro i
    refine ⟨r.μ i,rfl,?_⟩
    intro j hj
    have hle : (P j (r.μ i)).val ≤ (P j (r.μ j)).val := Nat.le_of_lt_succ hj
    rcases hle.eq_or_lt with he | hl
    · have hij := r.μ.injective ((P j).injective (Fin.ext he))
      subst i; exact le_rfl
    · exact (hv.strict i j ((h i j).mpr hl)).le
  have weak (i) : ranks P Q i ≤ z i := least_result hc i
  let T := univ.filter fun i => ranks P Q i < z i
  have mem (j) : j ∈ T ↔ ranks P Q j < z j := by simp [T]
  intro x
  change z x = ranks P Q x
  by_contra hn
  have hne : T.Nonempty := ⟨x,(mem x).mpr (lt_of_le_of_ne (weak _) (Ne.symm hn))⟩
  obtain ⟨i,hi,hs⟩ := sink (T := T) (fun B _ => hv.dag B (subset_univ _)) hne
  obtain ⟨k,hk⟩ := (assigned P Q).surjective (r.μ i)
  have seatk := held P Q k
  rw [hk] at seatk
  have hk1 := seatk.1
  have hki : i ≠ k := by
    rintro rfl
    exact (mem _).mp hi |>.ne hk1.symm
  have kg : r.g i k := by
    apply (h i k).mpr
    have hle : (P k (r.μ i)).val ≤ (P k (r.μ k)).val :=
      Nat.le_of_succ_le_succ (hk1.le.trans (weak k))
    exact lt_of_le_of_ne hle (fun he => hki (r.μ.injective ((P k).injective he)))
  have kt : k ∈ T := (mem k).mpr (hk1 ▸ Nat.succ_lt_succ (show
      (P k (r.μ i)).val < (P k (r.μ k)).val from (h i k).mp kg))
  let L := univ.filter (r.g i)
  obtain ⟨j,hj,hmin⟩ := exists_min_image L (priority Q (r.μ i))
    (show L.Nonempty from ⟨k,mem_filter.mpr ⟨mem_univ _,kg⟩⟩)
  have hb : r.best (priority Q) i j :=
    ⟨(mem_filter.mp hj).2,fun a ha => hmin a (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩
  have hnj : j ∉ T := fun he => hs j he hb
  have heq : z j = ranks P Q j := le_antisymm (le_of_not_gt (mt (mem j).mpr hnj)) (weak _)
  have hp : (P j (r.μ i)).val < ranks P Q j := by
    rw [← heq]; exact Nat.lt_succ_of_lt ((h i j).mp hb.1)
  have kj : k = j := inj_priority Q (r.μ i) (le_antisymm (seatk.2 j hp) (hb.2 k kg))
  exact hnj (kj ▸ kt)

def record (P Q : Lists n) (S : Finset (Fin n)) : Data (Fin n) where
  μ := assigned P Q
  g := fun i j => P j (assigned P Q i) < P j (assigned P Q j)
  S := S

lemma reports_record (P Q : Lists n) (S : Finset (Fin n)) : Reports P (record P Q S) :=
  fun _ _ => Iff.rfl

lemma valid_record (P Q : Lists n) (S : Finset (Fin n)) :
    Rec.Valid (priority Q) (record P Q S) :=
  actual_valid (reports_record P Q S) (held P Q)

lemma record_iff (hv : Rec.Valid (priority Q) r) :
    record P Q S = r ↔ S = r.S ∧ Reports P r := by
  constructor
  · rintro rfl; exact ⟨rfl,reports_record P Q S⟩
  · rintro ⟨hS,hp⟩
    subst S
    have he := ends_of_valid hp hv
    have hm : assigned P Q = r.μ := Equiv.ext fun i =>
      (P i).injective (Fin.ext (Nat.succ.inj ((held P Q i).1.trans (he i).symm)))
    unfold record
    rw [hm,show (fun i j => P j (r.μ i) < P j (r.μ j)) = r.g from
      funext fun i => funext fun j => propext (hp i j).symm]


def choices (r : Data (Fin n)) (j : Fin n) : Finset (Perm (Fin n)) :=
  univ.filter fun π => Realizes (r.pre j) j (π * r.μ)

lemma choices_iff (π : Perm (Fin n)) (r : Data (Fin n)) (j : Fin n) :
    π ∈ choices r j ↔ ∀ i, r.g i j ↔ π (r.μ i) < π (r.μ j) := by
  simp [choices,Realizes,Data.pre,Perm.mul_apply]

lemma choices_card (hv : Rec.Valid (priority Q) r) (j : Fin n) :
    (choices r j).card = (r.pre j).card.factorial * (n-((r.pre j).card+1)).factorial := by
  have hj : j ∉ r.pre j := fun hi => lt_irrefl _ (hv.strict _ _ (mem_filter.mp hi).2)
  rw [← num_orders hj]
  apply card_equiv (Equiv.mulRight r.μ)
  intro π
  simp [choices]

def tables (r : Data (Fin n)) : Finset (Lists n) := Fintype.piFinset (choices r)

lemma mem_tables : P ∈ tables r ↔ Reports P r := by
  simp only [tables,Fintype.mem_piFinset, choices_iff, Reports]
  exact ⟨fun h i j => h j i, fun h j i => h i j⟩

lemma rank_eq (h : Reports P r) (e : Ends P Q r) (i : Fin n) :
    (r.pre i).card + 1 = ranks P Q i := by
  have ht := (choices_iff (P i) r i).mpr (fun j => h j i)
  have hc : Realizes (r.pre i) i (P i * r.μ) := (mem_filter.mp ht).2
  rw [card_rank hc,Perm.mul_apply,e i]

lemma tables_card (hv : Rec.Valid (priority Q) r) (hp : Reports P r) :
    ((tables r).card : ℝ) = Ghost.orders P Q := by
  unfold tables Ghost.orders
  rw [Fintype.card_piFinset, Nat.cast_prod]
  apply prod_congr rfl
  intro i _
  rw [choices_card hv,← rank_eq hp (ends_of_valid hp hv)]
  simp [Ghost.listOrders]

def weight (v : Fin n → ℕ) : ℝ := ∏ i, Ghost.listOrders (n+1) (v i + 1)

lemma weight_nonneg (v : Fin n → ℕ) : 0 ≤ weight v :=
  prod_nonneg fun _ _ => (Ghost.listOrders_pos _ _).le

lemma marked_eq (hp : Reports P r) (e : Ends P Q r) :
    Ghost.markedOrders P Q r.S = weight r.count := by
  unfold Ghost.markedOrders weight
  apply prod_congr rfl
  intro i _
  rw [Ghost.expandedRank, ← rank_eq hp e,Data.count]
  congr 1
  omega

lemma lone_eq (P Q : Lists n) (S : Finset (Fin n)) (i : Fin n) :
    First.lone P Q i = if Sink (record P Q S).g i then 1 else 0 := by
  have he : Ends P Q (record P Q S) := fun j => (held P Q j).1
  have h := reports_record P Q S
  have hs : First.Single P Q i ↔ Sink (record P Q S).g i := by
    constructor
    · rintro ⟨w,hw,h0⟩ j hg
      have hw' : w = (record P Q S).μ i :=
        (P i).injective (Fin.ext (Nat.succ.inj (hw.1.trans (he i).symm)))
      have hn : j ≠ i := fun hj => lt_irrefl _ ((h i i).mp (hj ▸ hg))
      subst w
      exact not_lt.mpr (h0 j hn) ((covers h he i j).mpr (Or.inr hg))
    · intro h0
      refine ⟨_,held P Q i,fun j hj => le_of_not_gt ?_⟩
      intro hh
      exact h0 j (((covers h he i j).mp hh).resolve_left hj)
  rw [← hs,First.single_iff]
  unfold First.lone
  split_ifs <;> rfl

lemma score_eq (P Q : Lists n) (S : Finset (Fin n)) :
    Ghost.score P Q S = Rec.score (record P Q S) := by
  unfold Ghost.score Rec.score
  exact congrArg ((if S = ∅ then (0:ℝ) else 1) - ·)
    (sum_congr rfl fun i _ => lone_eq P Q S i)

def value (Q : Lists n) (x : Lists n × Finset (Fin n)) : ℝ :=
  Ghost.markedOrders x.1 Q x.2 / Ghost.orders x.1 Q * Ghost.score x.1 Q x.2

lemma nonempty_tables (hv : Rec.Valid (priority Q) r) : 0 < ((tables r).card : ℝ) := by
  rw [tables,Fintype.card_piFinset,Nat.cast_prod]
  apply prod_pos
  intro i _
  rw [choices_card hv, Nat.cast_mul]
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))

lemma sum_fiber (hv : Rec.Valid (priority Q) r) :
    (∑ x ∈ univ.filter (fun x : Lists n × Finset (Fin n) => record x.1 Q x.2 = r),
      value Q x) = weight r.count * Rec.score r := by
  have h : (∑ P ∈ tables r, value Q (P,r.S)) =
      ∑ P ∈ tables r, weight r.count / ((tables r).card : ℝ) * Rec.score r := by
    apply sum_congr rfl
    intro P hp
    have he := mem_tables.mp hp
    have hh : record P Q r.S = r := (record_iff hv).mpr ⟨rfl,he⟩
    unfold value
    simp only [marked_eq he (ends_of_valid he hv),score_eq,hh,tables_card hv he]
  have hc : (∑ P ∈ tables r, value Q (P,r.S)) = weight r.count * Rec.score r := by
    rw [h,sum_const,nsmul_eq_mul]
    have hp := (nonempty_tables hv).ne'
    field_simp
  refine Eq.trans ?_ hc
  symm
  refine sum_bij (fun P _ => (P,r.S)) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun P hp => mem_filter.mpr ⟨mem_univ _,
      (record_iff hv).mpr ⟨rfl,mem_tables.mp hp⟩⟩
  · exact fun _ _ _ _ h => congrArg Prod.fst h
  · rintro ⟨P,S⟩ hx
    have he : record P Q S = r := (mem_filter.mp hx).2
    obtain ⟨hS,hP⟩ := (record_iff hv).mp he
    exact ⟨P,mem_tables.mpr hP,Prod.ext rfl hS.symm⟩

theorem record_identity (Q : Lists n) :
    (∑ P : Lists n, ∑ S, Ghost.markedOrders P Q S / Ghost.orders P Q * Ghost.score P Q S) =
      ∑ r ∈ univ.filter (Rec.Valid (priority Q)), weight r.count * Rec.score r := by
  have h : ∀ x ∈ (univ : Finset (Lists n × Finset (Fin n))),
      record x.1 Q x.2 ∈ univ.filter (Rec.Valid (priority Q)) :=
    fun x _ => mem_filter.mpr ⟨mem_univ _,valid_record _ _ _⟩
  change (∑ P : Lists n, ∑ S, value Q (P,S)) = _
  rw [← Fintype.sum_prod_type (value Q)]
  rw [← sum_fiberwise_of_maps_to (g := fun x => record x.1 Q x.2) h]
  exact sum_congr rfl fun _ hr => sum_fiber (mem_filter.mp hr).2

end KnuthDA.Bridge

namespace KnuthDA

/-- Knuth's minimum proposal conjecture for all fixed school priorities. -/
theorem minimum_proposals (n : ℕ) (_hn : 1 ≤ n) (Q : Priorities n) :
    (n + 1 : ℝ) * (harmonic n : ℝ) - n ≤ expectedProposals Q := by
  rw [Ghost.minimum_iff_ghost_orders Q, Bridge.record_identity Q]
  exact Rec.records_nonneg Bridge.weight (Bridge.inj_priority Q) Bridge.weight_nonneg


end KnuthDA
end

end KnuthMinimumSource

/- KnuthWitness -/
section KnuthWitnessSource

/- A strict positive contribution from a priority reversal across a third student. -/
open Finset Equiv
noncomputable section
open scoped Classical
namespace KnuthDA.Rec
open KnuthDA.Graph

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def residual (r : Data ι) : Prop := r.S ≠ ∅ ∧ r.S ∩ biggest r.g r.S = ∅

theorem records_pos (W : (ι → ℕ) → ℝ) {q : ι → ι → ℕ}
    (hq : ∀ w, Function.Injective (q w)) (hw : ∀ v, 0 < W v)
    (hr : ∃ r, Valid q r ∧ residual r) :
    0 < ∑ r ∈ univ.filter (Valid q), W r.count * score r := by
  simp only [score,score_decomp,mul_add,mul_sum,sum_add_distrib]
  apply add_pos_of_pos_of_nonneg
  · obtain ⟨r,hv,he⟩ := hr
    apply sum_pos' _ ⟨r,mem_filter.mpr ⟨mem_univ _,hv⟩,?_⟩
    · intro s _
      exact mul_nonneg (hw _).le (by split_ifs <;> simp)
    · unfold residual at he
      rw [ite_eq_left he,mul_one]; exact hw _
  · rw [sum_comm]
    apply sum_nonneg
    intro A _
    by_cases h : 2 ≤ A.card
    · simp only [h,ite_true]
      exact terminal_nonneg W hq (fun v => (hw v).le) h
    · simp [h]

theorem witness {q : ι → ι → ℕ} {x y a b c : ι}
    (hab : q x a < q x b) (hbc : q x b < q x c) (hca : q y c < q y a) :
    ∃ r, Valid q r ∧ residual r := by
  have hac : a ≠ c := fun e => (hab.trans hbc).ne (congrArg _ e)
  have hcb : c ≠ b := fun e => hbc.ne (congrArg _ e.symm)
  have hxy : x ≠ y := by
    intro he; subst y; exact (hab.trans hbc).not_gt hca
  let τ := Equiv.swap a x
  have ht : τ a = x := by simp [τ]
  have hc : x ≠ τ c := by rw [← ht]; exact fun e => hac (τ.injective e)
  let μ := Equiv.swap (τ c) y * τ
  have hx : μ a = x := by
    unfold μ
    rw [Perm.mul_apply,ht,Equiv.swap_apply_of_ne_of_ne hc hxy]
  have hy : μ c = y := by simp [μ,Perm.mul_apply]
  let r : Data ι := ⟨μ,fun i j => (i = a ∧ (j = b ∨ j = c)) ∨ (i = c ∧ j = a),{a}⟩
  refine ⟨r,⟨?_,?_⟩,?_,?_⟩
  · intro i j h
    change q (μ i) i < q (μ i) j
    rcases h with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
    · rwa [hx]
    · rw [hx]; exact hab.trans hbc
    · rwa [hy]
  · have best (i j) (h : r.best q i j) : (i = a ∧ j = b) ∨ (i = c ∧ j = a) := by
      rcases h.1 with ⟨hi,hj|hj⟩ | he
      · exact Or.inl ⟨hi,hj⟩
      · have hl := h.2 b (Or.inl ⟨hi, Or.inl rfl⟩)
        change q (μ i) j ≤ q (μ i) b at hl
        rw [hi,hj,hx] at hl
        exact (hbc.not_ge hl).elim
      · exact Or.inr he
    intro T _ hn
    by_cases h : c ∈ T
    · refine ⟨c,h,fun i _ he => ?_⟩
      rcases best i c he with h0 | h0
      · exact hcb h0.2
      · exact hac h0.2.symm
    by_cases h' : a ∈ T
    · refine ⟨a,h',fun i hi he => ?_⟩
      rcases best i a he with h0 | h0
      · exact hab.ne (congrArg _ h0.2)
      · exact h (h0.1 ▸ hi)
    obtain ⟨j,hj⟩ := hn
    refine ⟨j,hj,fun i hi he => ?_⟩
    rcases best i j he with h0 | h0
    · exact h' (h0.1 ▸ hi)
    · exact h (h0.1 ▸ hi)
  · exact singleton_ne_empty _
  · apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hs,hu⟩ := mem_inter.mp hi
    have hia : i = a := mem_singleton.mp hs
    subst i
    have ok := biggest_ok r.g r.S
    have hc' := ok.closed hu (show r.g a c from Or.inl ⟨rfl,Or.inr rfl⟩)
    exact (ok.mark _ hu).mp hs c hc' (Or.inr ⟨rfl,rfl⟩)

end KnuthDA.Rec
end

end KnuthWitnessSource

/- KnuthPivot -/
section KnuthPivotSource

/- When priorities within an isolated pair vary across schools, their effect
on an applicant profile is determined by a single school. -/
open Finset Function StableMarriage

namespace KnuthDA
variable {n : ℕ} {a b : Fin n} {P Q R : Lists n} {H : Fin n → Prop}

def First (P : Lists n) (W : Fin n → Prop) (a w : Fin n) :=
  W w ∧ ∀ z, W z → P a w ≤ P a z

lemma first_exists (h : Block a b H Q) (P : Lists n) :
    ∃ w, First P (Available P Q H) a w := by
  classical
  obtain ⟨w,hw⟩ := seat P Q a
  let s := univ.filter (Available P Q H)
  have hm : w ∈ s := mem_filter.mpr ⟨mem_univ _,seat_open h (.inl rfl) hw⟩
  obtain ⟨z,hz,hmin⟩ := exists_min_image s (P a) ⟨w,hm⟩
  exact ⟨z,(mem_filter.mp hz).2,fun t ht => hmin t (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

lemma dispute (h : Block a b H Q) {i j w} (hi : Duo a b i) (hj : Duo a b j)
    (hne : i ≠ j) (hw : Seat P Q i w) (hp : (P j w).val < ranks P Q j) :
    First P (Available P Q H) a w := by
  have hv := seat_open h hi hw
  refine ⟨hv,?_⟩
  intro z hz
  by_contra! hlt
  have hw0 := hw.1
  have hne' : w ≠ z := by rintro rfl; exact hlt.false
  rcases hi with hi|hi <;> rcases hj with hj|hj <;> subst i <;> subst j
  · exact hne rfl
  · obtain ⟨k,hk,hk'⟩ := available_taken h (.inl rfl) hz (by omega)
    rcases hk with hk|hk <;> subst k
    · omega
    have hv' : P b w < P b z := lt_of_le_of_ne
      (Fin.le_def.mpr (by omega)) ((P b).injective.ne hne')
    exact no_trade h hv hz hw0 hk' hlt hv'
  · obtain ⟨k,hk,hk'⟩ := available_taken h (.inl rfl) hz (by omega)
    rcases hk with hk|hk <;> subst k
    · omega
    · exact hne' ((P b).injective (Fin.ext (by omega)))
  · exact hne rfl

lemma transfer (h : Block a b H Q) (e : Agree a b Q R)
    {t : Fin n} (ht : First P (Available P Q H) a t)
    (he : ∀ i j, Q t i ≤ Q t j ↔ R t i ≤ R t j) :
    Certificate ⟨P,R⟩ (ranks P Q) := by
  intro i
  obtain ⟨w,hw⟩ := seat P Q i
  refine ⟨w,hw.1,?_⟩
  intro j hj
  by_cases hd : Duo a b i ∧ Duo a b j
  · by_cases hi : i = j
    · subst i; exact le_rfl
    have hs := dispute h hd.1 hd.2 hi hw hj
    have htw := (P a).injective (le_antisymm (ht.2 w hs.1) (hs.2 t ht.1))
    subst w
    exact (he i j).mp (hw.2 j hj)
  exact (e w i j (fun hi hj' => hd ⟨hi,hj'⟩)).mp (hw.2 j hj)

theorem same_pivot (h : Block a b H Q) (g : Block a b H R) (e : Agree a b Q R)
    {t : Fin n} (ht : First P (Available P Q H) a t)
    (he : ∀ i j, Q t i ≤ Q t j ↔ R t i ≤ R t j) :
    numProposals ⟨P,Q⟩ = numProposals ⟨P,R⟩ := by
  have hr : First P (Available P R H) a t := by rw [← available_eq h g e]; exact ht
  have hv : ranks P Q = ranks P R := le_antisymm
    (least_result (transfer g e.symm hr (fun i j => (he i j).symm)))
    (least_result (transfer h e ht he))
  change ∑ i, ranks P Q i = ∑ i, ranks P R i
  rw [hv]
end KnuthDA

end KnuthPivotSource

/- KnuthSymmetry -/
section KnuthSymmetrySource

/- Exchanging the preference lists of two adjacent applicants preserves the
uniform law. For each pair of such lists the two total costs agree in sum. -/
open Finset Function StableMarriage KnuthStableMarriage
namespace KnuthDA
variable {n : ℕ} {a b : Fin n} {P Q R S : Lists n} {H : Fin n → Prop}

def flipDuo (a b : Fin n) (Q : Lists n) : Lists n :=
  fun w => (Equiv.swap a b).trans (Q w)

lemma Agree.trans (e : Agree a b Q R) (f : Agree a b R S) : Agree a b Q S :=
  fun w i j h => (e w i j h).trans (f w i j h)

lemma outside_swap {i} (h : ¬ Duo a b i) : Equiv.swap a b i = i := by
  simp [Duo] at h
  exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

lemma inside_swap {i} (h : Duo a b i) : Duo a b (Equiv.swap a b i) := by
  rcases h with h|h <;> subst i <;> simp [Duo]

lemma flip_block (h : Block a b H Q) : Block a b H (flipDuo a b Q) := by
  refine ⟨h.diff,?_,?_⟩
  · intro w i j hi hj
    have hn : ¬Duo a b i := fun hu => h.disjoint i hu hi
    simpa [flipDuo,outside_swap hn] using h.ahead w i _ hi (inside_swap hj)
  · intro w i j hi hn hj
    simpa [flipDuo,outside_swap hn] using h.behind w i _ hi hn (inside_swap hj)

lemma flip_agree (h : Block a b H Q) : Agree a b Q (flipDuo a b Q) := by
  have g := flip_block h
  intro w i j he
  by_cases hi : Duo a b i
  · have hj : ¬ Duo a b j := he hi
    by_cases hu : H j
    · exact iff_of_false (h.ahead w j i hu hi).not_ge (g.ahead w j i hu hi).not_ge
    · exact iff_of_true (h.behind w j i hu hj hi).le (g.behind w j i hu hj hi).le
  · by_cases hj : Duo a b j
    · by_cases hu : H i
      · exact iff_of_true (h.ahead w i j hu hj).le (g.ahead w i j hu hj).le
      · exact iff_of_false (h.behind w i j hu hi hj).not_ge (g.behind w i j hu hi hj).not_ge
    · simp [flipDuo,outside_swap hi,outside_swap hj]

lemma pivot_agree (e : Agree a b Q R) {t} (hf : Q t a ≤ Q t b ↔ R t a ≤ R t b)
    (hne : a ≠ b) : ∀ i j, Q t i ≤ Q t j ↔ R t i ≤ R t j := by
  intro i j
  by_cases hi : Duo a b i ∧ Duo a b j
  · rcases hi with ⟨hi|hi,hj|hj⟩ <;> subst i <;> subst j
    · simp
    · exact hf
    · rw [← not_lt, ← not_lt, lt_iff_le_and_ne,lt_iff_le_and_ne,
        hf, (show Q t a ≠ Q t b ↔ R t a ≠ R t b from
          iff_of_true ((Q t).injective.ne hne) ((R t).injective.ne hne))]
    · simp
  exact e t i j (fun h₁ h₂ => hi ⟨h₁,h₂⟩)

lemma flip_order (t : Fin n) (Q : Lists n) (hd : a ≠ b) :
    flipDuo a b Q t a ≤ flipDuo a b Q t b ↔ ¬Q t a ≤ Q t b := by
  simp only [flipDuo,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,not_le]
  exact (lt_iff_le_and_ne.trans (and_iff_left ((Q t).injective.ne hd.symm))).symm

theorem paired (h : Block a b H Q) (g : Block a b H R) (e : Agree a b Q R) (P : Lists n) :
    numProposals ⟨P,Q⟩ + numProposals ⟨P,flipDuo a b Q⟩ =
    numProposals ⟨P,R⟩ + numProposals ⟨P,flipDuo a b R⟩ := by
  obtain ⟨t,ht⟩ := first_exists h P
  have ht' : First P (Available P (flipDuo a b Q) H) a t := by
    rw [← available_eq h (flip_block h) (flip_agree h)]
    exact ht
  have e' := (flip_agree h).symm.trans e
  have e'' := e.trans (flip_agree g)
  by_cases hf : Q t a ≤ Q t b ↔ R t a ≤ R t b
  · have he := pivot_agree e hf h.diff
    have he' := pivot_agree (e'.trans (flip_agree g))
      ((flip_order t Q h.diff).trans ((not_congr hf).trans (flip_order t R h.diff).symm)) h.diff
    rw [same_pivot h g e ht he, same_pivot (flip_block h) (flip_block g)
      (e'.trans (flip_agree g)) ht' he']
  · have hne : Q t a ≤ Q t b ↔ ¬R t a ≤ R t b := by tauto
    have he := pivot_agree e'' (hne.trans (flip_order t R h.diff).symm) h.diff
    have he' := pivot_agree e' ((flip_order t Q h.diff).trans
      ((not_congr hne).trans not_not)) h.diff
    rw [same_pivot h (flip_block g) e'' ht he,
      same_pivot (flip_block h) g e' ht' he', Nat.add_comm]

theorem block_expected (h : Block a b H Q) (g : Block a b H R) (e : Agree a b Q R) :
    expectedProposals Q = expectedProposals R := by
  let f := fun T : Lists n => ∑ P : Lists n, (numProposals ⟨P,T⟩ : ℝ)
  have aux : ∀ T : Lists n, f (flipDuo a b T) = f T := by
    intro T
    unfold f
    rw [← Equiv.sum_comp (renameLists (Equiv.swap a b))]
    exact sum_congr rfl fun P _ => congrArg Nat.cast (num_rename ⟨P,T⟩ (Equiv.swap a b))
  have eq : f Q + f (flipDuo a b Q) = f R + f (flipDuo a b R) := by
    unfold f
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun P _ => ?_
    exact_mod_cast paired h g e P
  rw [aux,aux] at eq
  exact congrArg (fun x : ℝ => x / Fintype.card (Priorities n)) (show f Q = f R by linarith)

end KnuthDA

end KnuthSymmetrySource

/- KnuthAcyclic -/
section KnuthAcyclicSource

/- At unit capacities, Ergin's acyclicity forbids reversing the endpoints
of any strict three-person ranking. It suffices for equality in Knuth's bound. -/
open Finset Function StableMarriage KnuthStableMarriage
namespace KnuthDA
variable {n : ℕ} {a b : Fin n} {Q R : Lists n} {H : Fin n → Prop}

def Acyclic {n : ℕ} (Q : KnuthStableMarriage.Priorities n) : Prop :=
  ∀ w v i j k, Q w i < Q w j → Q w j < Q w k → Q v i < Q v k

def Conflict (Q : Lists n) (i j : Fin n) :=
  ∃ w v, Q w i < Q w j ∧ Q v j < Q v i

lemma conflict_block (hc : Acyclic Q) (hd : Conflict Q a b) :
    ∃ H, Block a b H Q := by
  obtain ⟨r,s,hr,hs⟩ := hd
  have ne : a ≠ b := by rintro rfl; exact hr.false
  have near : ∀ w i, Q w a < Q w i → Q w i < Q w b → False :=
    fun w i ha hb => hs.not_ge (hc w s a i b ha hb).le
  have near' : ∀ w i, Q w b < Q w i → Q w i < Q w a → False :=
    fun w i hb ha => hr.not_ge (hc w r b i a hb ha).le
  refine ⟨fun i => Q r i < Q r a,ne,?_,?_⟩
  · intro w i j hi hj
    change Q r i < Q r a at hi
    have hb := hc r w i a b hi hr
    rcases hj with hj|hj <;> subst j
    · exact lt_of_le_of_ne (le_of_not_gt fun ha => near w i ha hb)
        ((Q w).injective.ne (fun e => hi.ne (congrArg (Q r) e)))
    · exact hb
  · intro w i j hi hn hj
    change ¬Q r i < Q r a at hi
    have nia : a ≠ i := fun h => hn (.inl h.symm)
    have nib : b ≠ i := fun h => hn (.inr h.symm)
    have ha := lt_of_le_of_ne (le_of_not_gt hi) ((Q r).injective.ne nia)
    have hb := lt_of_le_of_ne (le_of_not_gt fun hf => near r i ha hf) ((Q r).injective.ne nib)
    have hw := hc r w a b i hr hb
    rcases hj with hj|hj <;> subst j
    · exact hw
    · exact lt_of_le_of_ne (le_of_not_gt fun hi' => near w i hw hi') ((Q w).injective.ne nib)

def straight (Q : Lists n) (a b : Fin n) : Lists n :=
  fun w => if Q w a < Q w b then Q w else flipDuo a b Q w

lemma straighten (h : Block a b H Q) :
    Block a b H (straight Q a b) ∧ Agree a b Q (straight Q a b) ∧
      ∀ w, straight Q a b w a < straight Q a b w b := by
  refine ⟨⟨h.diff,?_,?_⟩,?_,?_⟩
  · intro w i j hi hj
    unfold straight
    split
    · exact h.ahead w i j hi hj
    · exact (flip_block h).ahead w i j hi hj
  · intro w i j hi hn hj
    unfold straight
    split
    · exact h.behind w i j hi hn hj
    · exact (flip_block h).behind w i j hi hn hj
  · intro w i j he
    unfold straight
    split
    · rfl
    · exact flip_agree h w i j he
  · intro w
    unfold straight
    split
    · assumption
    · rename_i hn
      simpa [flipDuo] using lt_of_le_of_ne (le_of_not_gt hn) ((Q w).injective.ne h.diff.symm)

lemma Agree.strict (e : Agree a b Q R) {w i j} (hne : Duo a b i → Duo a b j → False) :
    Q w i < Q w j ↔ R w i < R w j := by
  rw [← not_le, ← not_le,e w j i (fun hj hi => hne hi hj)]

lemma fixed_pair (g : Block a b H R) (hf : ∀ w, R w a < R w b)
    {w i k} (h : R w i < R w k) (hs : Duo a b i ∨ Duo a b k) (v) : R v i < R v k := by
  by_cases hi : Duo a b i
  · by_cases hk : Duo a b k
    · rcases hi with hi|hi <;> rcases hk with hk|hk <;> subst i <;> subst k
      · exact False.elim h.false
      · exact hf v
      · exact False.elim ((hf w).not_ge h.le)
      · exact False.elim h.false
    · exact g.behind v k i (fun hu => (g.ahead w k i hu hi).not_ge h.le) hk hi
  · have hk := hs.resolve_left hi
    have hu : H i := by
      by_contra hn
      exact (g.behind w i k hn hi hk).not_ge h.le
    exact g.ahead v i k hu hk

lemma acyclic_step (hc : Acyclic Q) (g : Block a b H R) (e : Agree a b Q R)
    (hf : ∀ w, R w a < R w b) : Acyclic R := by
  intro w v i j k hi hk
  by_cases hs : Duo a b i ∨ Duo a b k
  · exact fixed_pair g hf (hi.trans hk) hs v
  have ni : ¬Duo a b i := fun h => hs (.inl h)
  have nk : ¬Duo a b k := fun h => hs (.inr h)
  exact (e.strict (fun h _ => ni h)).mp (hc w v i j k
    ((e.strict (fun h _ => ni h)).mpr hi) ((e.strict (fun _ h => nk h)).mpr hk))

noncomputable def conflicts (Q : Lists n) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter fun p => Conflict Q p.1 p.2

lemma mem_conflicts {p : Fin n × Fin n} : p ∈ conflicts Q ↔ Conflict Q p.1 p.2 := by
  classical
  simp [conflicts]

lemma fewer (hd : Conflict Q a b) (g : Block a b H R) (e : Agree a b Q R)
    (hf : ∀ w, R w a < R w b) : (conflicts R).card < (conflicts Q).card := by
  apply card_lt_card
  constructor
  · intro p hp
    obtain ⟨w,v,hw,hv⟩ := mem_conflicts.mp hp
    have hs : ¬ (Duo a b p.1 ∨ Duo a b p.2) :=
      fun hu => hv.not_ge (fixed_pair g hf hw hu v).le
    exact mem_conflicts.mpr ⟨w,v,(e.strict (fun h _ => hs (.inl h))).mpr hw,
      (e.strict (fun _ h => hs (.inl h))).mpr hv⟩
  · intro he
    have hh : (a,b) ∈ conflicts R := he (mem_conflicts.mpr hd)
    obtain ⟨w,v,_,hv⟩ := mem_conflicts.mp hh
    exact (hf v).not_ge hv.le

lemma same_rankings (hn : 1 ≤ n) (hz : ∀ i j, ¬Conflict Q i j) :
    ∃ σ : Equiv.Perm (Fin n), Q = fun _ => σ := by
  let v : Fin n := ⟨0,hn⟩
  refine ⟨Q v,?_⟩
  funext w
  have hh : ∀ i j, Q w i < Q w j → Q v i < Q v j := by
    intro i j h
    have ne : i ≠ j := fun he => h.ne (congrArg (Q w) he)
    exact lt_of_le_of_ne (le_of_not_gt fun h' => hz i j ⟨w,v,h,h'⟩)
      ((Q v).injective.ne ne)
  let σ := (Q w).symm.trans (Q v)
  have hi : StrictMono σ := by
    intro i j hij
    exact hh _ _ (by simpa using hij : Q w ((Q w).symm i) < Q w ((Q w).symm j))
  have he : ∀ i, σ i = i := by
    intro i
    apply le_antisymm
    · have hi' : StrictMono σ.symm := by
        intro x y hxy
        exact hi.lt_iff_lt.mp (by simpa)
      have hy := hi'.id_le (σ i)
      simpa using hy
    · exact hi.id_le i
  apply Equiv.ext
  intro i
  simpa [σ] using (he (Q w i)).symm

theorem acyclic_expected (hn : 1 ≤ n) (Q : Lists n) (hc : Acyclic Q) :
    expectedProposals Q = (n+1 : ℝ) * (harmonic n : ℝ) - n := by
  by_cases hd : ∃ a b, Conflict Q a b
  · obtain ⟨a,b,hd⟩ := hd
    obtain ⟨H,h⟩ := conflict_block hc hd
    obtain ⟨g,e,hf⟩ := straighten h
    rw [block_expected h g e]
    exact acyclic_expected hn (straight Q a b) (acyclic_step hc g e hf)
  · push Not at hd
    obtain ⟨σ,rfl⟩ := same_rankings hn hd
    exact common_priorities σ
termination_by (conflicts Q).card
decreasing_by exact fewer hd g e hf

end KnuthDA

end KnuthAcyclicSource

/- KnuthEquality -/
section KnuthEqualitySource

/- Equality in the minimum proposal bound is equivalent to Ergin acyclicity. -/
open Finset KnuthStableMarriage
noncomputable section
open scoped Classical
namespace KnuthDA
variable {n : ℕ}

/-- A cyclic priority profile gives a strictly positive mass of records
    whose marked set is nonempty but has no good source. -/
theorem strict_of_cycle (Q : Priorities n) (hn : ¬ Acyclic Q) :
    (n+1 : ℝ) * (harmonic n : ℝ) - n < expectedProposals Q := by
  unfold Acyclic at hn
  push Not at hn
  obtain ⟨x,y,a,b,c,hab,hbc,hca⟩ := hn
  have hac : a ≠ c := fun e => (hab.trans hbc).ne (congrArg _ e)
  have hy : Q y c < Q y a :=
    lt_of_le_of_ne hca (fun he => hac ((Q y).injective he.symm))
  have h := Rec.records_pos Bridge.weight (Bridge.inj_priority Q)
    (fun v => prod_pos fun _ _ => Ghost.listOrders_pos _ _)
    (Rec.witness (x := x) (y := y) (a := a) (b := b) (c := c) hab hbc hy)
  rw [← Bridge.record_identity Q] at h
  have hd : 0 < ((n:ℝ)+1)^n := by positivity
  have hterm (P : Lists n) (S : Finset (Fin n)) :
      Ghost.prob P Q S * Ghost.score P Q S =
      (Ghost.markedOrders P Q S / Ghost.orders P Q * Ghost.score P Q S) / ((n:ℝ)+1)^n := by
    rw [Ghost.prob_orders,← div_div]
    ring
  have hp : 0 < ∑ P : Lists n, ∑ S, Ghost.prob P Q S * Ghost.score P Q S := by
    simp_rw [hterm, ← sum_div]
    exact div_pos h hd
  rw [Ghost.ghost_balance] at hp
  have hpos : 0 < (Fintype.card (Lists n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hden : 0 < (n:ℝ)+1 := by positivity
  rw [lt_div_iff₀ hden,zero_mul,sub_pos] at hp
  have hl : (∑ P : Lists n, First.singletonLoad P Q) / (Fintype.card (Lists n) : ℝ) < n := by
    rw [div_lt_iff₀ hpos,mul_comm]
    exact hp
  linarith [First.singleton_identity Q]

theorem minimum_equality_iff (n : ℕ) (hn : 1 ≤ n) (Q : Priorities n) :
    expectedProposals Q = (n+1 : ℝ) * (harmonic n : ℝ) - n ↔ Acyclic Q := by
  refine ⟨fun h => ?_, acyclic_expected hn Q⟩
  by_contra he
  exact (strict_of_cycle Q he).ne h.symm

end KnuthDA
end
end KnuthEqualitySource

/- Bridge to the inlined statement of the GoldBach task. -/
namespace KnuthBridge
open Finset KnuthStableMarriage

def inlineStep {n : ℕ} (P Q : Fin n → Equiv.Perm (Fin n))
    (s : (Fin n → ℕ) × (Fin n → Option (Fin n))) :
    (Fin n → ℕ) × (Fin n → Option (Fin n)) :=
  match (List.finRange n).find? (fun a => decide (s.1 a < n ∧ ∀ b, s.2 b ≠ some a)) with
  | none => s
  | some a =>
    if h : s.1 a < n then
      let b := (P a).symm ⟨s.1 a,h⟩
      let keep := match s.2 b with
        | none => true
        | some r => decide (Q b a < Q b r)
      (Function.update s.1 a (s.1 a+1), if keep then Function.update s.2 b (some a) else s.2)
    else s

lemma inlineStep_eq {n : ℕ} (P Q : Fin n → Equiv.Perm (Fin n))
    (s : (Fin n → ℕ) × (Fin n → Option (Fin n))) :
    inlineStep P Q s =
      let p : StableMarriage.Profile n := ⟨P,Q⟩
      let r := StableMarriage.proposalStep p ⟨s.1,s.2⟩
      (r.next, r.held) := by
  unfold inlineStep StableMarriage.proposalStep
  cases h : (List.finRange n).find? (fun a => decide (s.1 a < n ∧ ∀ b, s.2 b ≠ some a)) with
  | none => rfl
  | some a =>
    dsimp only
    by_cases hlt : s.1 a < n
    · simp only [dif_pos hlt]
      cases hw : s.2 ((Equiv.symm (P a)) ⟨s.1 a, hlt⟩) with
      | none => simp only [hw]
      | some r =>
        by_cases hcmp : (Q ((Equiv.symm (P a)) ⟨s.1 a, hlt⟩)) a <
            (Q ((Equiv.symm (P a)) ⟨s.1 a, hlt⟩)) r
        · simp only [hw, hcmp, decide_true, ite_true]
        · simp only [hw, hcmp, decide_false, ite_false]
    · simp only [dif_neg hlt]

lemma inlineIter_eq {n : ℕ} (P Q : Fin n → Equiv.Perm (Fin n)) (k : ℕ) :
    (inlineStep P Q)^[k] ((fun _ => (0:ℕ)), (fun _ => (none : Option (Fin n)))) =
      let p : StableMarriage.Profile n := ⟨P,Q⟩
      let r := (StableMarriage.proposalStep p)^[k] ⟨fun _ => 0, fun _ => none⟩
      (r.next, r.held) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih]
    rw [inlineStep_eq]

lemma inline_count_eq {n : ℕ} (P Q : Fin n → Equiv.Perm (Fin n)) :
    (let step := inlineStep P Q
     let out := step^[n*n] ((fun _ => (0:ℕ)), (fun _ => (none : Option (Fin n))))
     ∑ a : Fin n, out.1 a) =
    StableMarriage.numProposals (⟨P,Q⟩ : StableMarriage.Profile n) := by
  dsimp only
  rw [inlineIter_eq P Q (n*n)]
  rfl

lemma expectedProposals_eq_inline {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) :
    KnuthStableMarriage.expectedProposals Q =
      (let F := Fin n → Equiv.Perm (Fin n)
       let State := (Fin n → ℕ) × (Fin n → Option (Fin n))
       let mean := fun Q : F =>
         let count := fun P : F =>
           let step := fun s : State =>
             match (List.finRange n).find? (fun a => decide (s.1 a < n ∧ ∀ b, s.2 b ≠ some a)) with
             | none => s
             | some a =>
               if h : s.1 a < n then
                 let b := (P a).symm ⟨s.1 a,h⟩
                 let keep := match s.2 b with
                   | none => true
                   | some r => decide (Q b a < Q b r)
                 (Function.update s.1 a (s.1 a+1), if keep then Function.update s.2 b (some a) else s.2)
               else s
           let out := step^[n*n] ((fun _ => 0), (fun _ => none))
           ∑ a : Fin n, out.1 a
         (∑ P : F, (count P : ℝ)) / Fintype.card F
       mean Q) := by
  unfold KnuthStableMarriage.expectedProposals
  congr 1
  apply Finset.sum_congr rfl
  intro P _
  exact congrArg (fun k : ℕ => (k : ℝ)) (inline_count_eq P Q).symm

lemma expectedProposals_eq_unfolded {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) :
    KnuthStableMarriage.expectedProposals Q =
      (∑ P : Fin n → Equiv.Perm (Fin n),
        ((↑(∑ a : Fin n,
            ((fun s : (Fin n → ℕ) × (Fin n → Option (Fin n)) =>
                match (List.finRange n).find? (fun a => decide (s.1 a < n ∧ ∀ b, s.2 b ≠ some a)) with
                | none => s
                | some a =>
                  if h : s.1 a < n then
                    (Function.update s.1 a (s.1 a + 1),
                      if
                        (match s.2 ((Equiv.symm (P a)) ⟨s.1 a, h⟩) with
                          | none => true
                          | some r =>
                            decide
                              ((Q ((Equiv.symm (P a)) ⟨s.1 a, h⟩)) a <
                                (Q ((Equiv.symm (P a)) ⟨s.1 a, h⟩)) r)) =
                          true then
                        Function.update s.2 ((Equiv.symm (P a)) ⟨s.1 a, h⟩) (some a)
                      else s.2)
                  else s)^[n * n]
            ((fun _ => (0:ℕ)), (fun _ => (none : Option (Fin n))))).1 a)) : ℝ)) /
        (Fintype.card (Fin n → Equiv.Perm (Fin n)) : ℝ) := by
  rw [expectedProposals_eq_inline (n := n) (Q := Q)]

end KnuthBridge




theorem Conjectures.PaperProblems.KnuthHarmonicLower : (by
  classical
  exact
    ∀ n : ℕ, 1 ≤ n →
      let F := Fin n → Equiv.Perm (Fin n)
      let State := (Fin n → ℕ) × (Fin n → Option (Fin n))
      let mean := fun Q : F =>
        let count := fun P : F =>
          let step := fun s : State =>
            match (List.finRange n).find? (fun a => decide (s.1 a < n ∧ ∀ b, s.2 b ≠ some a)) with
            | none => s
            | some a =>
              if h : s.1 a < n then
                let b := (P a).symm ⟨s.1 a,h⟩
                let keep := match s.2 b with
                  | none => true
                  | some r => decide (Q b a < Q b r)
                (Function.update s.1 a (s.1 a+1), if keep then Function.update s.2 b (some a) else s.2)
              else s
          let out := step^[n*n] ((fun _ => 0), (fun _ => none))
          ∑ a : Fin n, out.1 a
        (∑ P : F, (count P : ℝ)) / Fintype.card F
      ∀ Q : F, ((n:ℝ)+1)*(harmonic n : ℝ)-n ≤ mean Q)  := by
  classical
  intro n hn
  dsimp only
  intro Q
  exact (KnuthDA.minimum_proposals n hn Q).trans_eq
    (KnuthBridge.expectedProposals_eq_unfolded (n := n) Q)
