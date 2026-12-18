import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SieveQuotes

/-! SPDX-License-Identifier: Apache-2.0
Adapted from Disc47 (Scope, Iteration, Prices, Mesh). The recursion here
uses the unweighted sum of the absolute errors at each sieve level. -/
open Finset Filter Topology Real
open scoped Classical
noncomputable section
namespace Disc35
namespace Sieve
open Prices

def tailCost (n : ℕ) : ℝ := (1/2:ℝ)^n / 50000

lemma next_tail (n : ℕ) : tailCost (n+1) = 1/2 * tailCost n := by
  unfold tailCost
  rw [pow_succ]
  ring

variable {f : Idl → ℝ} {k N : ℕ} {P : Sheet} {B : ℝ}

structure TableAt (P : Sheet) (f : Idl → ℝ) (B : ℝ) (N : ℕ) : Prop where
  mesh : ∀ q i, i ≤ 1100 → Works f B N (dir q) (levelAt i) (cost P q i)
  high : ∀ q (n : ℕ), Works f B N (dir q) (12+n) (tailCost n)

lemma TableAt.previous (h : Dimension f k) (hb : 2 ≤ B) (v : ValidPrice k P)
    (ih : TableAt P f B N) (q : Bool) (n : ℕ) :
    Works f B N (-dir q) (12+n-1) (2*tailCost n) := by
  rw [← dir_rev]
  cases n with
  | zero =>
    refine Works.weaken h hb ?_ ?_ (ih.mesh (!q) 1000 (by decide))
    · norm_num [levelAt]
    have hu : P (!q) 1000 ≤ 400000 := by
      cases q
      · exact v.back.2
      exact v.back.1
    have hu' : (P (!q) 1000:ℝ) ≤ 400000 := by exact_mod_cast hu
    unfold cost tailCost
    norm_num
    linarith
  | succ n =>
    refine Works.weaken h hb ?_ ?_ (ih.high (!q) n)
    · push_cast;linarith
    rw [next_tail]
    linarith

lemma TableAt.high_step (h : Dimension f k) (hb : 2 ≤ B) (v : ValidPrice k P)
    (ih : TableAt P f B N) (hr : Rate f B (12/13) (1/2) 2 1)
    (q : Bool) (n : ℕ) : Works f B (N+1) (dir q) (12+n) (tailCost n) := by
  have hp : 0 ≤ tailCost n := by unfold tailCost; positivity
  have he := hr.scale hp
  rw [one_mul] at he
  have hh := ih.high q (n+1)
  rw [next_tail] at hh
  refine iterate_cover h hb (dir_le q) (by positivity) ?_ (by positivity) hp he hh
    (ih.previous h hb v q n)
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma TableAt.child (h : Dimension f k) (hb : 2 ≤ B)
    (ih : TableAt P f B N) (q : Bool) (i : ℕ) (hi : i < 1100)
    (hq : q = true ∨ 100 ≤ i) :
    Works f B N (-dir q) (levelAt i-1) (given P q i) := by
  by_cases hlo : i < 100
  · rw [hq.resolve_right (not_le.mpr hlo)]
    have he : given P true i = 1 := by
      simp only [given,debt,show Nat.blt i 100 = true from Nat.blt_eq.mpr hlo]
      norm_num
    rw [he]
    exact bottom h hb _ _
  have hn := le_of_not_gt hlo
  have he : given P q i = cost P (!q) (i-100) := by
    have ha : Nat.blt i 100 = false := Bool.eq_false_iff.mpr (fun e => hlo (Nat.blt_eq.mp e))
    simp [given,debt,ha,cost]
  rw [he,← dir_rev]
  refine Works.weaken h hb ?_ le_rfl (ih.mesh (!q) (i-100) (by omega))
  rw [levelAt,levelAt,Nat.cast_sub hn]
  push_cast
  linarith

lemma TableAt.succ (h : Dimension f k) (hb : 2 ≤ B) (v : ValidPrice k P)
    (ih : TableAt P f B N) (hr : Rate f B (12/13) (1/2) 2 1)
    (ht : ∀ q, ∀ i ∈ range 1100, Quote f P B q i) :
    TableAt P f B (N+1) := by
  refine ⟨?_,ih.high_step h hb v hr⟩
  intro q i hi
  rcases hi.eq_or_lt with rfl|hi
  · have he : P q 1100 = 200000 := by cases q;exact v.tip.1;exact v.tip.2
    refine Works.weaken h hb ?_ ?_ (ih.high_step h hb v hr q 0)
    · norm_num [levelAt]
    norm_num [tailCost,cost,he]
  rcases ht q i (mem_range.mpr hi) with ⟨rfl,he⟩|⟨hq,he⟩
  · rw [he]
    exact bottom h hb _ _
  refine iterate_cover h hb (dir_le q) (by unfold levelAt;positivity) ?_
    (add_nonneg (cost_pos ..) (given_pos ..)) (cost_pos ..) he
    (ih.mesh q (i+1) hi) (ih.child h hb q i hi hq)
  rw [levelAt,levelAt,shrinkAt]
  push_cast
  rw [show (i:ℝ)+1+100 = i+101 by ring]
  apply le_of_eq
  field_simp

theorem cover_table (h : Dimension f k) (hk : k ≤ 2) (v : ValidPrice k P) :
    ∀ᶠ B in atTop, ∀ q i, i ≤ 1100 → Covers f (dir q) (levelAt i) (cost P q i) B := by
  have ht : ∀ᶠ B in atTop, ∀ q, ∀ i ∈ range 1100, Quote f P B q i :=
    eventually_all.mpr fun q => (eventually_all_finset _).mpr fun _ hi =>
      quote_of_row h (by
        cases q
        · exact everyBelow_spec v.lower _ (mem_range.mp hi)
        exact everyBelow_spec v.upper _ (mem_range.mp hi))
  have hv : ∀ᶠ B in atTop, Rate f B (12/13) (1/2) 2 1 := by
    apply rate_eventual h (by norm_num) (by norm_num)
    interval_cases k <;> norm_num
  filter_upwards [eventually_ge_atTop (2:ℝ),ht,hv] with B hb ht hv
  have hall : ∀ N, TableAt P f B N := by
    intro N
    induction N with
    | zero => exact ⟨fun _ _ _ => start ..,fun _ _ => start ..⟩
    | succ N ih => exact ih.succ h hb v hv ht
  exact fun q i hi => cover_all fun N => (hall N).mesh q i hi


end Sieve
open Prices Sieve

theorem cover_1100 :
    ∀ᶠ B in atTop, ∀ q i, i ≤ 1100 →
      Covers freq (dir q) (levelAt i) (Sieve.cost slim q i) B :=
  cover_table freq_dimension (by decide) slim_valid

end Disc35
end
