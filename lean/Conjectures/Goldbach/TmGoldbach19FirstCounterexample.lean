import Mathlib
import Conjectures.Goldbach.TmGoldbach19Boot50
import Conjectures.Goldbach.TmGoldbach19PrimePairStep
import Conjectures.Goldbach.TmGoldbach19TwoStepExit

/- The three verified machine lemmas implement the boot, candidate scan and exit.
The argument below keeps track of the first failed even sum and its entire final tape. -/
namespace Conjectures.Goldbach.TmGoldbach19FirstCounterexample_aux

private abbrev Cfg := Fin 19 × (ℤ → Bool)
private abbrev Move := Bool × Bool × Fin 19
private def machine : Fin 19 → Option Move × Option Move := ![
  (some (true, false, 10), some (true, false, 0)),
  (some (false, true, 12), some (false, false, 1)),
  (none, some (true, true, 3)),
  (some (false, true, 14), some (false, false, 4)),
  (some (true, false, 18), some (true, false, 13)),
  (some (true, true, 12), some (false, false, 5)),
  (some (true, true, 6), some (false, true, 7)),
  (some (true, true, 8), some (true, true, 7)),
  (some (false, false, 0), some (false, false, 11)),
  (some (true, false, 16), some (true, true, 2)),
  (some (true, true, 15), some (true, true, 9)),
  (some (true, false, 5), some (true, false, 11)),
  (some (false, true, 6), some (true, false, 1)),
  (some (false, false, 1), some (false, false, 13)),
  (some (false, true, 4), some (false, true, 9)),
  (some (false, true, 17), some (true, true, 15)),
  (some (false, true, 3), some (false, false, 10)),
  (some (false, false, 9), some (true, false, 4)),
  (some (true, false, 8), some (false, false, 16))]

private def step (c : Cfg) : Option Cfg :=
  let row := machine c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i => let j := i + displacement; if j = 0 then bit else c.2 j)

private def run (c : Cfg) (t : ℕ) : Option Cfg :=
  Nat.rec (motive := fun _ => Option Cfg) (some c) (fun _ prev => prev.bind step) t

private def blank : Cfg := (0, fun _ => false)
private def pair (p q : ℕ) : Cfg := (14, fun i : ℤ =>
  decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨ ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
private def output (n : ℕ) : Cfg := (2, fun i : ℤ =>
  decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
private def positive (a b : Cfg) : Prop := ∃ t : ℕ, 0 < t ∧ run a t = some b
private def good (n : ℕ) : Prop := ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
private def firstFailure (n : ℕ) : Prop :=
  Even n ∧ 4 ≤ n ∧ ¬ good n ∧ ∀ m : ℕ, Even m → 4 ≤ m → m < n → good m
private def terminal (c : Cfg) : Prop := (∃ t : ℕ, run blank t = some c) ∧ step c = none

private theorem boot : run blank 50 = some (pair 2 2) :=
  Conjectures.Goldbach.TmGoldbach19Boot50

private theorem rules : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (Nat.Prime p ∧ Nat.Prime q → positive (pair p q) (pair (p+q) 2)) ∧
    (¬ (Nat.Prime p ∧ Nat.Prime q) → positive (pair p q) (pair (p-1) (q+1))) :=
  Conjectures.Goldbach.TmGoldbach19PrimePairStep

private theorem finish : ∀ q : ℕ, 2 ≤ q →
    run (pair 1 q) 2 = some (output (q+1)) ∧ step (output (q+1)) = none :=
  Conjectures.Goldbach.TmGoldbach19TwoStepExit

private theorem run_add (a : Cfg) (m n : ℕ) :
    run a (m+n) = (run a m).bind (fun b => run b n) := by
  induction n with
  | zero =>
    change run a m = (run a m).bind (fun b => some b)
    cases run a m <;> rfl
  | succ n ih =>
    change (run a (m+n)).bind step = (run a m).bind (fun b => (run b n).bind step)
    rw [ih]
    cases run a m <;> rfl

private theorem join_runs {a b c : Cfg} {m n : ℕ}
    (hm : run a m = some b) (hn : run b n = some c) : run a (m+n) = some c := by
  rw [run_add, hm]
  exact hn

private theorem join_positive {a b c : Cfg} (h : positive a b) (h' : positive b c) :
    positive a c := by
  obtain ⟨m,hm,hr⟩ := h
  obtain ⟨n,hn,hs⟩ := h'
  exact ⟨m+n, by omega, join_runs hr hs⟩

private theorem after_stop {a c : Cfg} {t : ℕ} (hr : run a t = some c)
    (hs : step c = none) (k : ℕ) : run a (t+k+1) = none := by
  induction k with
  | zero =>
    change (run a t).bind step = none
    rw [hr]
    exact hs
  | succ k ih =>
    change (run a (t+k+1)).bind step = none
    rw [ih] <;> rfl

private theorem time_bound {a c d : Cfg} {t u : ℕ} (hr : run a t = some c)
    (hs : step c = none) (hu : run a u = some d) : u ≤ t := by
  by_contra! h
  have he : u = t+(u-t-1)+1 := by omega
  rw [he, after_stop hr hs] at hu
  cases hu

private theorem unique_terminal {c d : Cfg} (hc : terminal c) (hd : terminal d) : c = d := by
  obtain ⟨⟨t,ht⟩, hs⟩ := hc
  obtain ⟨⟨u,hu⟩, hd⟩ := hd
  have le₁ := time_bound ht hs hu
  have le₂ := time_bound hu hd ht
  have eq : t = u := by omega
  subst u
  exact Option.some.inj (ht.symm.trans hu)

/-- A prime pair with first coordinate at most p will be visited by the descending scan. -/
private theorem scan_hit (p : ℕ) : ∀ q : ℕ, 2 ≤ q →
    (∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ a+b = p+q ∧ a ≤ p) →
    positive (pair p q) (pair (p+q) 2) := by
  induction p with
  | zero =>
    rintro q hq ⟨a,b,ha,hb,hs,hle⟩
    have := ha.two_le
    omega
  | succ p ih =>
    rintro q hq ⟨a,b,ha,hb,hs,hle⟩
    have ha2 := ha.two_le
    have hp : 2 ≤ p+1 := by omega
    by_cases h : Nat.Prime (p+1) ∧ Nat.Prime q
    · exact (rules (p+1) q hp hq).1 h
    · have hsmall : a ≤ p := by
        by_contra! hgt
        have he : a = p+1 := by omega
        have he' : b = q := by omega
        exact h ⟨he ▸ ha, he' ▸ hb⟩
      have hn := ih (q+1) (by omega) ⟨a,b,ha,hb,by omega,hsmall⟩
      rw [show p+(q+1) = (p+1)+q by omega] at hn
      exact join_positive ((rules (p+1) q hp hq).2 h) hn

/-- In a failed stage the scan reaches p = 1 and leaves the full sum on the terminal tape. -/
private theorem scan_miss (p : ℕ) : ∀ q : ℕ, 1 ≤ p → 2 ≤ q → ¬ good (p+q) →
    (∃ t : ℕ, run (pair p q) t = some (output (p+q))) ∧ step (output (p+q)) = none := by
  induction p with
  | zero => intro q hp; omega
  | succ p ih =>
    intro q hp hq hbad
    by_cases hz : p = 0
    · subst p
      have he : 0+1+q = q+1 := by omega
      rw [he]
      obtain ⟨hr,hs⟩ := finish q hq
      exact ⟨⟨2,hr⟩,hs⟩
    · have hnp : ¬ (Nat.Prime (p+1) ∧ Nat.Prime q) :=
        fun h => hbad ⟨p+1,q,h.1,h.2,rfl⟩
      obtain ⟨m,hm,hstep⟩ := (rules (p+1) q (by omega) hq).2 hnp
      have he : p+(q+1) = (p+1)+q := by omega
      have hn := ih (q+1) (by omega) (by omega) (he.symm ▸ hbad)
      rw [he] at hn
      obtain ⟨⟨n,hr⟩,hs⟩ := hn
      exact ⟨⟨m+n,join_runs hstep hr⟩,hs⟩

private def value (w : ℕ) := 2*w+4
private def stage (w : ℕ) := pair (2*w+2) 2

private theorem stage_pass (w : ℕ) (h : good (value w)) :
    positive (stage w) (stage (w+1)) := by
  obtain ⟨a,b,ha,hb,hs⟩ := h
  have hb2 := hb.two_le
  change a+b = 2*w+4 at hs
  change positive (pair (2*w+2) 2) (pair (2*(w+1)+2) 2)
  rw [show 2*(w+1)+2 = (2*w+2)+2 by omega]
  exact scan_hit (2*w+2) 2 (by decide) ⟨a,b,ha,hb,by omega,by omega⟩

private theorem prefix_time (w : ℕ) (h : ∀ j < w, good (value j)) :
    ∃ t : ℕ, w ≤ t ∧ run blank t = some (stage w) := by
  induction w with
  | zero => exact ⟨50, by decide, boot⟩
  | succ w ih =>
    obtain ⟨t,ht,hr⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨u,hu,hs⟩ := stage_pass w (h w (by omega))
    exact ⟨t+u,by omega,join_runs hr hs⟩

private theorem halt_at (w : ℕ) (hprev : ∀ j < w, good (value j))
    (hbad : ¬ good (value w)) : terminal (output (value w)) := by
  obtain ⟨t,ht,hr⟩ := prefix_time w hprev
  have hf := scan_miss (2*w+2) 2 (by omega) (by decide) hbad
  obtain ⟨⟨u,hu⟩,hs⟩ := hf
  exact ⟨⟨t+u,join_runs hr hu⟩,hs⟩

private theorem value_even (w : ℕ) : Even (value w) :=
  ⟨w+2, by unfold value; omega⟩

private theorem index_of_even {n : ℕ} (he : Even n) (h4 : 4 ≤ n) : ∃ w, n = value w := by
  obtain ⟨k,hk⟩ := he
  exact ⟨k-2,by unfold value; omega⟩

private theorem find_output {c : Cfg} (hc : terminal c) :
    ∃ n : ℕ, firstFailure n ∧ c = output n := by
  classical
  obtain ⟨⟨t,ht⟩,hs⟩ := hc
  have miss : ∃ j : ℕ, ¬ good (value j) := by
    by_contra h
    have hall : ∀ j : ℕ, good (value j) := by
      intro j
      by_contra hj
      exact h ⟨j,hj⟩
    obtain ⟨u,hu,hr⟩ := prefix_time (t+1) (fun j _ => hall j)
    have := time_bound ht hs hr
    omega
  let w := Nat.find miss
  have hbad : ¬ good (value w) := Nat.find_spec miss
  have hprev : ∀ j < w, good (value j) := by
    intro j hj
    by_contra hf
    have hle : w ≤ j := Nat.find_min' miss hf
    omega
  refine ⟨value w, ⟨value_even w, by unfold value; omega, hbad, ?_⟩,
    unique_terminal ⟨⟨t,ht⟩,hs⟩ (halt_at w hprev hbad)⟩
  intro m hem hm hlt
  obtain ⟨j,rfl⟩ := index_of_even hem hm
  apply hprev j
  unfold value at hlt
  omega

private theorem output_of_first {n : ℕ} (hf : firstFailure n) : terminal (output n) := by
  obtain ⟨he,h4,hbad,hprev⟩ := hf
  obtain ⟨w,rfl⟩ := index_of_even he h4
  apply halt_at w _ hbad
  intro j hj
  exact hprev (value j) (value_even j) (by unfold value; omega) (by unfold value; omega)

end Conjectures.Goldbach.TmGoldbach19FirstCounterexample_aux

open Conjectures.Goldbach.TmGoldbach19FirstCounterexample_aux in
theorem Conjectures.Goldbach.TmGoldbach19FirstCounterexample : (let Config := fun k : ℕ => Fin k × (ℤ → Bool)
let Move := fun k : ℕ => Bool × Bool × Fin k
let Row := fun k : ℕ => Option (Move k) × Option (Move k)
let Machine := fun k : ℕ => Fin k → Row k
let step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)
let run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
  Nat.rec (motive := fun _ => Option (Config k)) (some c)
    (fun _ previous => previous.bind (step M)) t
let M : Machine 19 := ![
  (some (true, false, 10), some (true, false, 0)),
  (some (false, true, 12), some (false, false, 1)),
  (none, some (true, true, 3)),
  (some (false, true, 14), some (false, false, 4)),
  (some (true, false, 18), some (true, false, 13)),
  (some (true, true, 12), some (false, false, 5)),
  (some (true, true, 6), some (false, true, 7)),
  (some (true, true, 8), some (true, true, 7)),
  (some (false, false, 0), some (false, false, 11)),
  (some (true, false, 16), some (true, true, 2)),
  (some (true, true, 15), some (true, true, 9)),
  (some (true, false, 5), some (true, false, 11)),
  (some (false, true, 6), some (true, false, 1)),
  (some (false, false, 1), some (false, false, 13)),
  (some (false, true, 4), some (false, true, 9)),
  (some (false, true, 17), some (true, true, 15)),
  (some (false, true, 3), some (false, false, 10)),
  (some (false, false, 9), some (true, false, 4)),
  (some (true, false, 8), some (false, false, 16))]
let blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)
let output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
  (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
let hasPrimePair := fun n : ℕ => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
let firstCounterexample := fun n : ℕ =>
  Even n ∧ 4 ≤ n ∧ ¬ hasPrimePair n ∧
    ∀ m : ℕ, Even m → 4 ≤ m → m < n → hasPrimePair m
∀ c : Config 19, ((∃ t : ℕ, run M (blank (0 : Fin 19)) t = some c) ∧ step M c = none) ↔
  ∃ n : ℕ, firstCounterexample n ∧ c = output (2 : Fin 19) n) := by
  change ∀ c : Cfg, terminal c ↔ ∃ n : ℕ, firstFailure n ∧ c = output n
  intro c
  constructor
  · exact find_output
  · rintro ⟨n,h,rfl⟩
    exact output_of_first h
