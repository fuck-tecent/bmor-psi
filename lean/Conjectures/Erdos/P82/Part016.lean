import Conjectures.Erdos.P82.Part015

section SourcePath82
namespace Bounty.Regular82
namespace Path82
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Controller (N : ℕ) (M X Y S T : Type) where
  start : M → S
  emit : M → Fin N → S → X → Y → Option T
  advance : M → Fin N → S → X → T → S
namespace Controller
variable {N : ℕ} {M X Y S T H : Type}
variable (p : Controller N M X Y S T)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def trace (m : M) (ω : Fin N → X × Y) : ℕ → Option S
  | 0 => some (p.start m)
  | n+1 =>
    if hn : n < N then
      let i : Fin N := ⟨n,hn⟩
      (trace m ω n).bind fun s =>
        (p.emit m i s (ω i).1 (ω i).2).map (p.advance m i s (ω i).1)
    else none
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trace_zero (m : M) (ω : Fin N → X × Y) :
    p.trace m ω 0 = some (p.start m) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trace_step (m : M) (ω : Fin N → X × Y) (i : Fin N) :
    p.trace m ω (i.val + 1) = (p.trace m ω i.val).bind (fun s =>
      (p.emit m i s (ω i).1 (ω i).2).map (p.advance m i s (ω i).1)) := by
  rw [trace, dite_eq_left i.isLt]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trace_succ {m : M} {ω : Fin N → X × Y} {i : Fin N} {s : S} {t : T}
    (h : p.trace m ω i.val = some s) (he : p.emit m i s (ω i).1 (ω i).2 = some t) :
    p.trace m ω (i.val + 1) = some (p.advance m i s (ω i).1 t) := by
  rw [p.trace_step, h, Option.bind_some, he]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trace_agree (m : M) {ω ω' : Fin N → X × Y} (n : ℕ)
    (same : ∀ j : Fin N, j.val < n → ω j = ω' j) :
    p.trace m ω n = p.trace m ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n < N
    · let i : Fin N := ⟨n,hn⟩
      rw [p.trace_step m ω i, p.trace_step m ω' i,
        ih (fun j hj => same j (Nat.lt_succ_of_lt hj)), same i (Nat.lt_succ_self _)]
    · simp only [trace, hn, ↓reduceDIte]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trace_fresh (m : M) (ω : Fin N → X × Y) (i : Fin N) (z : X × Y) :
    p.trace m (Function.update ω i z) i.val = p.trace m ω i.val := by
  apply p.trace_agree
  intro j hj
  exact Function.update_of_ne (Fin.ne_of_lt hj) _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Passes (B : ℕ) {H : Type} (test : Fin N → Fin N → S → X → H → T → Prop)
    (m : M) (ω : Fin N → X × Y) : Prop :=
  ∀ i j : Fin N, i.val < B → i < j → ∀ s t, p.trace m ω i.val = some s →
    p.emit m i s (ω i).1 (ω i).2 = some t → ∀ h, ¬ test i j s (ω j).1 h t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Pairs (N B : ℕ) := {q : Fin N × Fin N // q.1.val < B ∧ q.1 < q.2}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fails {B : ℕ} (test : Fin N → Fin N → S → X → H → T → Prop)
    (m : M) (q : Pairs N B) (ω : Fin N → X × Y) : Prop :=
  ∃ s t, p.trace m ω q.val.1.val = some s ∧
    p.emit m q.val.1 s (ω q.val.1).1 (ω q.val.1).2 = some t ∧
    ∃ h, test q.val.1 q.val.2 s (ω q.val.2).1 h t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fails_iff (B : ℕ) (test : Fin N → Fin N → S → X → H → T → Prop)
    (m : M) (ω : Fin N → X × Y) :
    (∃ q : Pairs N B, p.fails test m q ω) ↔ ¬ p.Passes B test m ω := by
  constructor
  · rintro ⟨⟨⟨i,j⟩,hi,hij⟩,s,t,h,he,u,hu⟩ hp
    exact hp i j hi hij s t h he u hu
  · intro h
    by_contra hn
    exact h (fun i j hi hij s t hs ht u hu =>
      hn ⟨⟨(i,j),hi,hij⟩,s,t,hs,ht,u,hu⟩)
end Controller
end
end Path82
end Bounty.Regular82
end SourcePath82
section SourceUpdatePlay
namespace Bounty.Regular82.Update
open scoped Classical
noncomputable section
variable {N B : ℕ} {V Z S M A Y : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Replay (N : ℕ) (V Z S M A Y : Type) where
  machine : Path82.Controller N M A Y S (Z → V)
  read : S → Fin N → Z → V
  store : ∀ m i d a t,
    read (machine.advance m i d a t) = Function.update (read d) i t
  test : Fin N → Fin N → (Fin N → Z → V) → A → Z → (Z → V) → Prop
  past : ∀ i j w w', (∀ k, k < i → w k = w' k) → test i j w = test i j w'
namespace Replay
variable (p : Replay N V Z S M A Y) (m : M) (ω : Fin N → A × Y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def failure (i j : Fin N) (d : S) := p.test i j (p.read d)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def passed (B : ℕ) (ω : Fin N → A × Y) (n : ℕ) (w : Fin N → Z → V) : Prop :=
  ∀ i j : Fin N, i.val < B → i.val < n → i < j → ∀ z, ¬p.test i j w (ω j).1 z (w i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def valid (B : ℕ) (ω : Fin N → A × Y) (j : Fin N) (w : Fin N → Z → V) : Prop :=
  ∀ i : Fin N, i.val < B → i < j → ∀ z, ¬p.test i j w (ω j).1 z (w i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pass_step {i : Fin N} {w : Fin N → Z → V} {t : Z → V}
    (h : p.passed B ω i.val w)
    (hi : i.val < B → ∀ j, i < j → ∀ z, ¬p.test i j w (ω j).1 z t) :
    p.passed B ω (i.val+1) (Function.update w i t) := by
  intro k j hk hn hkj z
  have hki : k ≤ i := Nat.le_of_lt_succ hn
  have he : p.test k j w = p.test k j (Function.update w i t) :=
    p.past _ _ _ _ (fun l hl => (Function.update_of_ne (hl.trans_le hki).ne _ _).symm)
  rw [← he]
  rcases hki.eq_or_lt with rfl | hlt
  · rw [Function.update_self]
    exact hi hk j hkj z
  · rw [Function.update_of_ne hlt.ne]
    exact h k j hk hlt hkj z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem play (R : ℕ → (Fin N → Z → V) → Prop)
    (hpass : p.machine.Passes B p.failure m ω)
    (hi : R 0 (p.read (p.machine.start m)))
    (bulk : ∀ (i : Fin N), i.val < B → ∀ d,
      p.machine.trace m ω i.val = some d →
      R i.val (p.read d) → p.valid B ω i (p.read d) →
      ∃ t, p.machine.emit m i d (ω i).1 (ω i).2 = some t ∧
        R (i.val+1) (Function.update (p.read d) i t))
    (tail : ∀ (i : Fin N), B ≤ i.val → ∀ w,
      R i.val w → p.valid B ω i w → ∃ t, R (i.val+1) (Function.update w i t)) :
    ∃ w, R N w := by
  suffices ∀ n ≤ N, ∃ w, R n w ∧ p.passed B ω n w ∧
      (n < B → ∃ d, p.machine.trace m ω n = some d ∧ p.read d = w) by
    obtain ⟨w,hw,_⟩ := this N le_rfl
    exact ⟨w,hw⟩
  intro n hn
  induction n with
  | zero =>
    exact ⟨_, hi, fun _ _ _ h => (Nat.not_lt_zero _ h).elim,
      fun _ => ⟨_, p.machine.trace_zero _ _, rfl⟩⟩
  | succ n ih =>
    let i : Fin N := ⟨n,hn⟩
    obtain ⟨w,hw,hgood,htrace⟩ := ih (by omega)
    have hv : p.valid B ω i w := fun j hj hji => hgood j i hj hji hji
    by_cases hb : n < B
    · obtain ⟨d,hd,rfl⟩ := htrace hb
      obtain ⟨t,ht,hr⟩ := bulk i hb d hd hw hv
      refine ⟨_,hr,p.pass_step ω (i := i) hgood ?_,?_⟩
      · exact fun _ j hj z => hpass i j hb hj d t hd ht z
      · intro _
        exact ⟨_, p.machine.trace_succ (i := i) hd ht, p.store _ _ _ _ _⟩
    · obtain ⟨t,hr⟩ := tail i (not_lt.mp hb) w hw hv
      exact ⟨_,hr,p.pass_step ω (i := i) hgood (fun h => (hb h).elim),fun h => by omega⟩
end Replay
end
end Bounty.Regular82.Update
end SourceUpdatePlay
section SourceUpdate
namespace Bounty.Regular82.Update
open scoped Classical
open Finset
noncomputable section
variable {N B P : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Event (B P : ℕ) := Fin B × Fin P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def left (e : Event B P) : ℕ := e.1.val + 1 + e.2.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def right (e : Event B P) : ℕ := e.1.val + 2 * P - e.2.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered (e : Event B P) :
    e.1.val < left e ∧ left e < right e := by
  unfold left right
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem available (h : B + 2 * P ≤ N) (e : Event B P) : right e < N := by
  unfold right
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev link (a b i j : ℕ) : Prop := i = a ∧ j = b ∨ i = b ∧ j = a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev raises (e : Event B P) (i j : ℕ) : Prop := link (left e) (right e) i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev lowers (e : Event B P) (i j : ℕ) : Prop :=
  link e.1.val (left e) i j ∨ link e.1.val (right e) i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem raises_unique {e f : Event B P} {i j : ℕ}
    (he : raises e i j) (hf : raises f i j) : e = f := by
  unfold raises link left right at he hf
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowers_unique {e f : Event B P} {i j : ℕ}
    (he : lowers e i j) (hf : lowers f i j) : e = f := by
  unfold lowers link left right at he hf
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def weight (q : Fin B → Fin P → ℤ) (t : ℕ) (e : Event B P) : ℤ :=
  if e.1.val < t then q e.1 e.2 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def delta (e : Event B P) (z : ℤ) (i j : ℕ) : ℤ :=
  (if raises e i j then z else 0) - (if lowers e i j then z else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def after (c : Fin N → Fin N → ℤ) (q : Fin B → Fin P → ℤ) (t : ℕ)
    (i j : Fin N) : ℤ :=
  c i j + ∑ e : Event B P, delta e (weight q t e) i.val j.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem initial (c : Fin N → Fin N → ℤ) (q : Fin B → Fin P → ℤ) :
    after c q 0 = c := by
  funext i j
  simp [after, weight, delta]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem causal (c : Fin N → Fin N → ℤ) (q q' : Fin B → Fin P → ℤ) (t : ℕ)
    (h : ∀ s : Fin B, s.val < t → q s = q' s) : after c q t = after c q' t := by
  funext i j
  unfold after
  congr 1
  apply sum_congr rfl
  intro e _
  by_cases hs : e.1.val < t
  · simp [weight, hs, h _ hs]
  · simp [weight, hs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric {c : Fin N → Fin N → ℤ} (hc : ∀ i j, c i j = c j i)
    (q : Fin B → Fin P → ℤ) (t : ℕ) (i j : Fin N) :
    after c q t i j = after c q t j i := by
  have hl : ∀ a b, link a b i.val j.val ↔ link a b j.val i.val := by
    intro a b
    unfold link
    tauto
  unfold after
  rw [hc i j]
  simp only [delta, raises, lowers, hl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diagonal {c : Fin N → Fin N → ℤ} (hc : ∀ i, c i i = 0)
    (q : Fin B → Fin P → ℤ) (t : ℕ) (i : Fin N) :
    after c q t i i = 0 := by
  unfold after
  rw [hc, zero_add]
  apply sum_eq_zero
  intro e _
  have h := ordered e
  have ha : ¬ raises e i.val i.val := by unfold raises link; omega
  have hb : ¬ lowers e i.val i.val := by unfold lowers link; omega
  simp [delta, ha, hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem frozen (c : Fin N → Fin N → ℤ) (q : Fin B → Fin P → ℤ) {t : ℕ}
    (i j : Fin N) (h : i.val < t ∨ j.val < t) :
    after c q t i j = after c q B i j := by
  unfold after
  congr 1
  apply sum_congr rfl
  intro e _
  by_cases hs : e.1.val < t
  · simp [weight, hs]
  have ho := ordered e
  have ha : ¬ raises e i.val j.val := by unfold raises link; omega
  have hb : ¬ lowers e i.val j.val := by unfold lowers link; omega
  simp [delta, ha, hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sparse {E : Type*} [Fintype E] (p : E → Prop) [DecidablePred p]
    (f : E → ℤ) {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ e, 0 ≤ f e ∧ (f e : ℝ) ≤ a)
    (hp : ∀ e d, p e → p d → e = d) :
    0 ≤ ((∑ e, if p e then f e else 0 : ℤ) : ℝ) ∧
    ((∑ e, if p e then f e else 0 : ℤ) : ℝ) ≤ a := by
  by_cases hex : ∃ e, p e
  · obtain ⟨e, he⟩ := hex
    rw [sum_eq_single_of_mem e (mem_univ _), ite_eq_left he]
    · exact ⟨by exact_mod_cast (hf e).1, (hf e).2⟩
    · exact fun d _ hde => ite_eq_right (fun hd => hde (hp d e hd he))
  · push Not at hex
    simp [hex, ha]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deviation (c : Fin N → Fin N → ℤ) (q : Fin B → Fin P → ℤ)
    {a : ℝ} (ha : 0 ≤ a) (hq : ∀ s j, 0 ≤ q s j ∧ (q s j : ℝ) ≤ a)
    (t : ℕ) (i j : Fin N) :
    |(after c q t i j : ℝ) - c i j| ≤ a := by
  have hw : ∀ e : Event B P, 0 ≤ weight q t e ∧ (weight q t e : ℝ) ≤ a := by
    intro e
    unfold weight
    split
    · exact hq _ _
    · simp [ha]
  have h₁ := sparse (fun e : Event B P => raises e i.val j.val) _ ha hw
    (fun _ _ => raises_unique)
  have h₂ := sparse (fun e : Event B P => lowers e i.val j.val) _ ha hw
    (fun _ _ => lowers_unique)
  unfold after delta
  rw [sum_sub_distrib, Int.cast_add, Int.cast_sub]
  rw [abs_le]
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crossing_bound (c : Fin N → Fin N → ℤ) (q : Fin B → Fin P → ℤ)
    {a μ : ℝ} (ha : 0 ≤ a) (hq : ∀ s j, 0 ≤ q s j ∧ (q s j : ℝ) ≤ a)
    (hc : ∀ i j, i ≠ j → |(c i j : ℝ) - μ| ≤ a)
    (t : ℕ) (i j : Fin N) (hij : i ≠ j) :
    |(after c q t i j : ℝ) - μ| ≤ 2 * a := by
  have h := (abs_sub_le (after c q t i j : ℝ) (c i j) μ).trans
    (add_le_add (deviation c q ha hq t i j) (hc i j hij))
  simpa [two_mul] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem link_sum (i : ℕ) {a b : ℕ} (hab : a < b) (hb : b < N) (z : ℤ) :
    (∑ j : Fin N, if link a b i j.val then z else 0) =
      (if i = a then z else 0) + (if i = b then z else 0) := by
  have hsum : ∀ k, k < N → (∑ j : Fin N, if j.val = k then z else 0) = z := by
    intro k hk
    rw [sum_eq_single_of_mem ⟨k,hk⟩ (mem_univ _), ite_eq_left rfl]
    exact fun j _ hj => ite_eq_right (fun he => hj (Fin.ext he))
  by_cases ha : i = a
  · subst i
    simpa [link, hab.ne] using hsum b hb
  by_cases hi : i = b
  · subst i
    simpa [link, ha] using hsum a (hab.trans hb)
  simp [link, ha, hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem delta_sum (h : B + 2 * P ≤ N) (e : Event B P) (i : ℕ) (z : ℤ) :
    (∑ j : Fin N, delta e z i j.val) = if e.1.val = i then -2 * z else 0 := by
  obtain ⟨hs,hl⟩ := ordered e
  have hr := available h e
  have hsplit : ∀ j, (if lowers e i j then z else 0) =
      (if link e.1.val (left e) i j then z else 0) +
      (if link e.1.val (right e) i j then z else 0) := by
    intro j
    unfold lowers
    split_ifs <;> unfold link at * <;> omega
  simp only [delta, hsplit, raises, sum_sub_distrib, sum_add_distrib,
    link_sum i hl hr z, link_sum i hs (hl.trans hr) z, link_sum i (hs.trans hl) hr z]
  by_cases he : i = e.1.val
  · simp only [he, ↓reduceIte]; ring
  · simp only [he, Ne.symm he, ↓reduceIte]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row (h : B + 2 * P ≤ N) (c : Fin N → Fin N → ℤ)
    (q : Fin B → Fin P → ℤ) (t : ℕ) (i : Fin N) :
    (∑ j, after c q t i j) =
      (∑ j, c i j) - (if hi : i.val < B then
        if i.val < t then 2 * ∑ k, q ⟨i.val,hi⟩ k else 0 else 0) := by
  unfold after
  rw [sum_add_distrib, sum_comm (s := (univ : Finset (Fin N))) (t := univ)]
  simp only [delta_sum h]
  rw [Fintype.sum_prod_type]
  by_cases hi : i.val < B
  · rw [sum_eq_single_of_mem (⟨i.val,hi⟩ : Fin B) (mem_univ _), dite_eq_left hi]
    · by_cases ht : i.val < t
      · simp [weight, ht, ← mul_sum, sub_eq_add_neg]
      · simp [weight, ht]
    · intro j _ hj
      have hne : j.val ≠ i.val := fun he => hj (Fin.ext he)
      simp [hne]
  · have hne : ∀ j : Fin B, j.val ≠ i.val := fun j => by omega
    simp [hi, hne]
end
end Bounty.Regular82.Update
end SourceUpdate
section SourceUpdateRound
namespace Bounty.Regular82.Update
open scoped Classical
open Finset
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def part (n : ℕ) (a : ℤ) (j : Fin n) : ℤ :=
  ⌊((a : ℝ) + (j.val : ℝ)) / n⌋
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem part_zero {n : ℕ} (j : Fin n) : part n 0 j = 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le j.val).trans_lt j.isLt
  simp only [part, Int.cast_zero, zero_add]
  apply Int.floor_eq_zero_iff.mpr
  exact ⟨by positivity, (div_lt_one hn).mpr (by exact_mod_cast j.isLt)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem part_succ (n : ℕ) (a : ℤ) :
    (∑ j : Fin (n+1), part (n+1) (a+1) j) =
      (∑ j : Fin (n+1), part (n+1) a j) + 1 := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hnext : ∀ j : Fin n, part (n+1) (a+1) j.castSucc = part (n+1) a j.succ := by
    intro j
    simp only [part, Int.cast_add, Int.cast_one, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one]
    ring_nf
  have hend : part (n+1) (a+1) (Fin.last n) = part (n+1) a 0 + 1 := by
    simp only [part, Int.cast_add, Int.cast_one, Fin.val_last, Fin.val_zero, Nat.cast_zero,
      Nat.cast_add, Nat.cast_one, add_zero]
    rw [show ((a : ℝ) + 1 + n) / (n + 1 : ℝ) = a / (n + 1 : ℝ) + 1 by
      field_simp; ring]
    exact Int.floor_add_one _
  rw [Fin.sum_univ_castSucc (fun j => part (n+1) (a+1) j),
      Fin.sum_univ_succ (fun j => part (n+1) a j), hend]
  simp only [hnext]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem part_sum {n : ℕ} (hn : 0 < n) (a : ℤ) :
    (∑ j, part n a j) = a := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction a with
  | zero => simp [part_zero]
  | succ a ih => exact (part_succ m a).trans (by rw [ih])
  | pred a ih =>
    have h := part_succ m (-(a : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    exact eq_sub_of_add_eq h.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem part_diff {n : ℕ} (a b : ℤ) (j : Fin n) :
    |((part n (b+a) j - part n b j : ℤ) : ℝ) - a / (n : ℝ)| < 1 := by
  let x := ((b : ℝ) + (j.val : ℝ)) / n
  let y := ((↑(b+a : ℤ) : ℝ) + (j.val : ℝ)) / n
  have h : y - x = a / (n : ℝ) := by unfold x y; push_cast; ring
  rw [Int.cast_sub, ← h]
  change |(⌊y⌋ : ℝ) - (⌊x⌋ : ℝ) - (y - x)| < 1
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le x, Int.floor_le y, Int.lt_floor_add_one x,
    Int.lt_floor_add_one y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def spread (Y : Type*) [Fintype Y] (a : ℤ) (j : Y) : ℤ :=
  part (Fintype.card Y) a (Fintype.equivFin Y j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spread_sum [Nonempty Y] (a : ℤ) : (∑ j, spread Y a j) = a :=
  (Equiv.sum_comp (Fintype.equivFin Y) (part _ a)).trans (part_sum Fintype.card_pos a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spread_error (a : ℤ) (j : Y) :
    |(spread Y a j : ℝ) - a / (Fintype.card Y : ℝ)| < 1 := by
  simpa [spread, part_zero] using part_diff a 0 (Fintype.equivFin Y j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split_rows [Nonempty Y] (r : X → ℤ) :
    ∃ A : X → Y → ℤ, (∀ i, ∑ j, A i j = r i) ∧
      (∀ j, ∑ i, A i j = spread Y (∑ i, r i) j) ∧
      ∀ i j, |(A i j : ℝ) - r i / (Fintype.card Y : ℝ)| < 1 := by
  suffices ∀ S : Finset X,
      ∃ A : X → Y → ℤ, (∀ i ∈ S, ∑ j, A i j = r i) ∧
        (∀ j, ∑ i ∈ S, A i j = spread Y (∑ i ∈ S, r i) j) ∧
        ∀ i ∈ S, ∀ j, |(A i j : ℝ) - r i / (Fintype.card Y : ℝ)| < 1 by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp [spread, part_zero]⟩
  | @insert i S hi ih =>
    obtain ⟨A,hr,hc,he⟩ := ih
    let b := ∑ x ∈ S, r x
    let D := fun j => spread Y (b+r i) j - spread Y b j
    let M := fun x j => if x = i then D j else A x j
    have hM : ∀ x ∈ S, ∀ j, M x j = A x j := by
      intro x hx j
      have hne : x ≠ i := by rintro rfl; contradiction
      simp [M, hne]
    refine ⟨M, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | h
      · simp [M, D, sum_sub_distrib, spread_sum]
      · simp only [hM x h]
        exact hr x h
    · intro j
      rw [sum_insert hi, sum_insert hi, sum_congr rfl (fun x hx => hM x hx j), hc]
      change M i j + spread Y b j = spread Y (r i + b) j
      simp [M, D, add_comm]
    · intro x hx j
      rcases mem_insert.mp hx with rfl | h
      · simpa [M, D, spread] using part_diff (r x) b (Fintype.equivFin Y j)
      · rw [hM x h]
        exact he x h j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem round_matrix [Nonempty X] [Nonempty Y] (r : X → ℤ) (c : Y → ℤ)
    (h : ∑ i, r i = ∑ j, c j) :
    ∃ A : X → Y → ℤ, (∀ i, ∑ j, A i j = r i) ∧ (∀ j, ∑ i, A i j = c j) ∧
      ∀ i j, |(A i j : ℝ) - ((r i : ℝ) / Fintype.card Y + (c j : ℝ) / Fintype.card X -
        (∑ i, (r i : ℝ)) / Fintype.card X / Fintype.card Y)| ≤ 3 := by
  obtain ⟨A,hr,hc,he⟩ := split_rows (Y := Y) r
  let d := fun j => c j - spread Y (∑ i, r i) j
  have hd : ∑ j, d j = 0 := by
    simp [d, sum_sub_distrib, spread_sum, h]
  obtain ⟨B,hr',hc',he'⟩ := split_rows (Y := X) d
  refine ⟨fun i j => A i j + B j i, ?_, ?_, ?_⟩
  · intro i
    rw [sum_add_distrib, hr, hc', hd]
    simp [spread, part_zero]
  · intro j
    rw [sum_add_distrib, hc, hr']
    unfold d
    ring
  · intro i j
    have hX : 1 ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
    have hY := spread_error (∑ i, r i) j
    rw [Int.cast_sum] at hY
    have h₁ := he i j
    have h₂ := he' j i
    simp only [d, Int.cast_sub] at h₂
    have h₃ : |(spread Y (∑ i, r i) j - (∑ i, (r i : ℝ)) / (Fintype.card Y : ℝ)) /
        (Fintype.card X : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < Fintype.card X)]
      exact (div_le_one (by positivity)).mpr (hY.le.trans hX)
    rw [Int.cast_add, abs_le]
    rw [abs_lt] at h₁ h₂
    rw [abs_le, sub_div, div_right_comm (∑ i, (r i : ℝ))] at h₃
    rw [sub_div] at h₂
    constructor <;> linarith
end
end Bounty.Regular82.Update
end SourceUpdateRound
section SourceUpdateDemand
namespace Bounty.Regular82.Update
open scoped Classical
open Finset
noncomputable section
variable {N B P : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pieces (P : ℕ) (e : Fin B → ℤ) (s : Fin B) : Fin P → ℤ := spread (Fin P) (e s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pieces_sum (hP : 0 < P) (e : Fin B → ℤ) (s : Fin B) :
    ∑ j, pieces P e s j = e s := by
  let : Nonempty (Fin P) := ⟨⟨0,hP⟩⟩
  exact spread_sum (Y := Fin P) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pieces_bound (e : Fin B → ℤ) {M a : ℝ}
    (he : ∀ s, 0 ≤ e s ∧ (e s : ℝ) ≤ M)
    (ha : M / P + 1 ≤ a) (s : Fin B) (j : Fin P) :
    0 ≤ pieces P e s j ∧ (pieces P e s j : ℝ) ≤ a := by
  have h := spread_error (e s) j
  rw [Fintype.card_fin, abs_lt] at h
  have h0 : 0 ≤ (e s : ℝ) := by exact_mod_cast (he s).1
  have hn : 0 ≤ (e s : ℝ) / P := by positivity
  have h' := div_le_div_of_nonneg_right (he s).2 (Nat.cast_nonneg (α := ℝ) P)
  unfold pieces
  constructor
  · have hI : (-1 : ℤ) < spread (Fin P) (e s) j := by
      exact_mod_cast (show (-1 : ℝ) < spread (Fin P) (e s) j by linarith)
    omega
  · linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem schedule_causal (P : ℕ) (c : Fin N → Fin N → ℤ)
    (e e' : Fin B → ℤ) (t : ℕ) (he : ∀ s : Fin B, s.val < t → e s = e' s) :
    after c (pieces P e) t = after c (pieces P e') t := by
  exact causal _ _ _ _ (fun s h => by simp only [pieces, he s h])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bulk_row (hP : 0 < P) (h : B + 2 * P ≤ N) (c : Fin N → Fin N → ℤ)
    (e : Fin B → ℤ) (s : Fin N) (hs : s.val < B) :
    ∑ j, after c (pieces P e) (s.val+1) s j =
      (∑ j, c s j) - 2 * e ⟨s.val,hs⟩ := by
  rw [row h]
  simp [hs, pieces_sum hP]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_row (h : B + 2 * P ≤ N) (c : Fin N → Fin N → ℤ)
    (e : Fin B → ℤ) (s : Fin N) (hs : B ≤ s.val) :
    ∑ j, after c (pieces P e) B s j = ∑ j, c s j := by
  rw [row h]
  simp [not_lt.mpr hs]
variable {Z Y : Type*} [Fintype Z] [Fintype Y] [Nonempty Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def demand (D : ℤ) (past intr : Z → ℤ) (z : Z) : ℤ := D - past z - intr z
omit [Nonempty Z] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem demand_sum (D : ℤ) (past intr : Z → ℤ) :
    ∑ z, demand D past intr z =
      Fintype.card Z * D - (∑ z, past z) - ∑ z, intr z := by
  simp [demand, sum_sub_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem demand_deviation (D : ℤ) (past intr : Z → ℤ) {K : ℝ}
    (hp : ∀ z, |(past z : ℝ) - (∑ u, (past u : ℝ)) / Fintype.card Z| ≤ K)
    (hi : ∀ z, 0 ≤ intr z ∧ intr z ≤ Fintype.card Z) (z : Z) :
    |(demand D past intr z : ℝ) -
      (∑ u, (demand D past intr u : ℝ)) / Fintype.card Z| ≤ K + Fintype.card Z := by
  have hZ : (0 : ℝ) < Fintype.card Z := by positivity
  have hi' : ∀ u, 0 ≤ (intr u : ℝ) ∧ (intr u : ℝ) ≤ Fintype.card Z :=
    fun u => by exact_mod_cast hi u
  have hlo : 0 ≤ (∑ u, (intr u : ℝ)) / Fintype.card Z :=
    div_nonneg (sum_nonneg (fun u _ => (hi' u).1)) hZ.le
  have hhi : (∑ u, (intr u : ℝ)) / Fintype.card Z ≤ Fintype.card Z := by
    apply (div_le_iff₀ hZ).mpr
    simpa [sum_const] using sum_le_sum (s := univ) (fun u _ => (hi' u).2)
  have h := abs_le.mp (hp z)
  simp only [demand, Int.cast_sub, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    sub_div, mul_div_cancel_left₀ _ hZ.ne']
  rw [abs_le]
  constructor <;> linarith [hi' z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prescribe [Nonempty Y] (D : ℤ) (past intr : Z → ℤ) (c : Y → ℤ)
    {K μ δ : ℝ} (hδ : 3 ≤ δ)
    (hk : K + Fintype.card Z ≤ δ * Fintype.card Y)
    (hp : ∀ z, |(past z : ℝ) - (∑ u, (past u : ℝ)) / Fintype.card Z| ≤ K)
    (hi : ∀ z, 0 ≤ intr z ∧ intr z ≤ Fintype.card Z)
    (hc : ∀ y, |(c y : ℝ) - μ * Fintype.card Z| ≤ 2 * δ * Fintype.card Z)
    (hs : ∑ y, c y = Fintype.card Z * D - (∑ z, past z) - ∑ z, intr z) :
    ∃ A : Z → Y → ℤ,
      (∀ z, past z + intr z + ∑ y, A z y = D) ∧
      (∀ y, ∑ z, A z y = c y) ∧ (∀ z y, |(A z y : ℝ) - μ| ≤ 4 * δ) := by
  have hZ : (0 : ℝ) < Fintype.card Z := by positivity
  have hY : (0 : ℝ) < Fintype.card Y := by positivity
  obtain ⟨A,hA,hA',hA''⟩ := round_matrix (demand D past intr) c
    ((demand_sum _ _ _).trans hs.symm)
  refine ⟨A, ?_, hA', ?_⟩
  · intro z
    rw [hA]
    unfold demand
    ring
  intro z y
  have h₁ : |(c y : ℝ) / Fintype.card Z - μ| ≤ 2 * δ := by
    rw [div_sub' hZ.ne', abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    simpa [mul_comm] using hc y
  have h₂ := demand_deviation D past intr hp hi z
  have h₃ : |((demand D past intr z : ℝ) -
      (∑ u, (demand D past intr u : ℝ)) / Fintype.card Z) / Fintype.card Y| ≤ δ := by
    rw [abs_div, abs_of_pos hY, div_le_iff₀ hY]
    exact h₂.trans hk
  have h₄ := hA'' z y
  rw [sub_div] at h₃
  rw [abs_le] at h₁ h₃ h₄ ⊢
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_error (D : ℤ) (past extra : Z → ℤ) (R : ℤ) {K L : ℝ}
    (hp : ∀ z, |(past z : ℝ) - (∑ u, (past u : ℝ)) / Fintype.card Z| ≤ K)
    (he : ∀ z, 0 ≤ (extra z : ℝ) ∧ (extra z : ℝ) ≤ L)
    (hR : 0 ≤ (R : ℝ) ∧ (R : ℝ) ≤ L * Fintype.card Z)
    (hs : R = Fintype.card Z * D - ∑ z, past z) (z : Z) :
    |(past z : ℝ) + extra z - D| ≤ K + L := by
  have hZ : (0 : ℝ) < Fintype.card Z := by positivity
  have hr : 0 ≤ (R : ℝ) / Fintype.card Z ∧ (R : ℝ) / Fintype.card Z ≤ L :=
    ⟨div_nonneg hR.1 hZ.le, (div_le_iff₀ hZ).mpr hR.2⟩
  rw [hs, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum,
    sub_div, mul_div_cancel_left₀ _ hZ.ne'] at hr
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hp z), he z]
end
end Bounty.Regular82.Update
end SourceUpdateDemand
section SourceUpdatePlan
namespace Bounty.Regular82.Update
open Finset
open scoped Classical
noncomputable section
variable {N B P : ℕ} {Z : Type} [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def prior (B : ℕ) (s : Fin N) : Finset (Fin N) :=
  univ.filter (fun j => j.val < B ∧ j < s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tails (N B : ℕ) : Finset (Fin N) := univ.filter (fun j => B ≤ j.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_prior {s j : Fin N} : j ∈ prior B s ↔ j.val < B ∧ j < s := by
  simp [prior]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_bulk {s : Fin N} (hs : s.val < B) (f : Fin N → ℤ) :
    ∑ j, f j = (∑ j ∈ prior B s, f j) + f s + ∑ j ∈ Ioi s, f j := by
  have h : (insert s (prior B s)) ∪ Ioi s = univ := by
    ext j
    simp only [mem_union, mem_insert, mem_prior, mem_Ioi, mem_univ, iff_true, Fin.lt_def,
      Fin.ext_iff]
    omega
  have hd : Disjoint (insert s (prior B s)) (Ioi s) := by
    rw [disjoint_left]
    intro j hj hk
    rcases mem_insert.mp hj with rfl | hj
    · exact lt_irrefl _ (mem_Ioi.mp hk)
    · exact lt_asymm (mem_prior.mp hj).2 (mem_Ioi.mp hk)
  have hne : s ∉ prior B s := by simp [mem_prior]
  rw [← h, sum_union hd, sum_insert hne, add_comm (f s)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_tail {s : Fin N} (hs : B ≤ s.val) (f : Fin N → ℤ) :
    ∑ j, f j = (∑ j ∈ prior B s, f j) + ∑ j ∈ tails N B, f j := by
  have h : prior B s ∪ tails N B = univ := by
    ext j
    simp only [mem_union, mem_prior, tails, mem_filter, mem_univ, true_and, iff_true, Fin.lt_def]
    omega
  have hd : Disjoint (prior B s) (tails N B) := by
    rw [disjoint_left]
    intro j hj hk
    exact (not_lt.mpr (mem_filter.mp hk).2) (mem_prior.mp hj).1
  rw [← h, sum_union hd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Plan (N B P : ℕ) (Z : Type) [Fintype Z] where
  c : Fin N → Fin N → ℤ
  base : Fin N → ℤ
  D : Fin N → ℤ
  μ : ℝ
  δ : ℝ
  K : ℝ
  groups : B + 2 * P ≤ N
  pos : 0 < P
  margin : 3 ≤ δ
  lower : 2 * δ ≤ μ
  upper : μ + 2 * δ ≤ Fintype.card Z
  slack : K + Fintype.card Z ≤ δ * (↑(N - B) : ℝ)
  small : ((Fintype.card Z : ℝ)^2 / 2) / P + 1 ≤ δ * Fintype.card Z
  symm : ∀ i j, c i j = c j i
  diag : ∀ i, c i i = 0
  row : ∀ i, ∑ j, c i j = Fintype.card Z * D i - base i
  window : ∀ i j, i ≠ j → |(c i j : ℝ) - μ * Fintype.card Z| ≤ δ * Fintype.card Z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def EdgeCounts (Z : Type) [Fintype Z] (e : Fin B → ℤ) : Prop :=
  ∀ s, 0 ≤ e s ∧ (e s : ℝ) ≤ (Fintype.card Z : ℝ)^2 / 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Close (K : ℝ) (v : Z → ℤ) : Prop :=
  ∀ z, |(v z : ℝ) - (∑ u, (v u : ℝ)) / Fintype.card Z| ≤ K
namespace Plan
variable (p : Plan N B P Z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def table (e : Fin B → ℤ) := after p.c (pieces P e) B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem table_symm (e : Fin B → ℤ) (i j : Fin N) :
    p.table e i j = p.table e j i :=
  symmetric p.symm _ _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem table_stable {e e' : Fin B → ℤ} {t : ℕ}
    (he : ∀ s : Fin B, s.val < t → e s = e' s) (i j : Fin N) (hi : i.val < t) :
    p.table e i j = p.table e' i j := by
  unfold table
  rw [← frozen p.c (pieces P e) i j (Or.inl hi), schedule_causal P p.c e e' t he,
    frozen p.c (pieces P e') i j (Or.inl hi)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem table_bound {e : Fin B → ℤ} (he : EdgeCounts Z e)
    {i j : Fin N} (hij : i ≠ j) :
    |(p.table e i j : ℝ) - p.μ * Fintype.card Z| ≤ 2 * p.δ * Fintype.card Z := by
  have hδ : 0 ≤ p.δ := by linarith [p.margin]
  rw [mul_assoc]
  exact crossing_bound p.c (pieces P e) (by positivity) (pieces_bound e he p.small)
    p.window B i j hij
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem table_interval {e : Fin B → ℤ} (he : EdgeCounts Z e)
    (i j : Fin N) :
    0 ≤ (p.table e i j : ℝ) ∧ (p.table e i j : ℝ) ≤
      (Fintype.card Z : ℝ) * Fintype.card Z := by
  by_cases hij : i = j
  · subst j
    unfold table
    rw [diagonal p.diag]
    simp
    positivity
  have h := abs_le.mp (p.table_bound he hij)
  have hl := mul_le_mul_of_nonneg_right p.lower (Nat.cast_nonneg (α := ℝ) (Fintype.card Z))
  have hu := mul_le_mul_of_nonneg_right p.upper (Nat.cast_nonneg (α := ℝ) (Fintype.card Z))
  constructor <;> linarith
variable [Nonempty Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bulk {e : Fin B → ℤ} (he : EdgeCounts Z e)
    (s : Fin N) (hs : s.val < B) (v d : Z → ℤ)
    (hv : Close p.K v) (hd : ∀ z, 0 ≤ d z ∧ d z ≤ Fintype.card Z)
    (hsum : ∑ z, v z = p.base s + ∑ j ∈ prior B s, p.table e j s)
    (hint : ∑ z, d z = 2 * e ⟨s.val,hs⟩) :
    ∃ A : Z → Fin N → ℤ, (∀ z, v z + d z + ∑ j ∈ Ioi s, A z j = p.D s) ∧
      (∀ j ∈ Ioi s, ∑ z, A z j = p.table e s j) ∧
      ∀ z, ∀ j ∈ Ioi s, |(A z j : ℝ) - p.μ| ≤ 4 * p.δ := by
  have hrow : ∑ j, p.table e s j = Fintype.card Z * p.D s - p.base s - 2 * e ⟨s.val,hs⟩ := by
    unfold table
    rw [Update.row p.groups, p.row]
    simp [hs, pieces_sum p.pos]
  have htotal : ∑ j : ↥(Ioi s), p.table e s j.val =
      Fintype.card Z * p.D s - (∑ z, v z) - ∑ z, d z := by
    have hdg : p.table e s s = 0 := diagonal p.diag _ _ _
    rw [sum_bulk hs, hdg] at hrow
    have hleft : (∑ j ∈ prior B s, p.table e j s) =
        ∑ j ∈ prior B s, p.table e s j :=
      sum_congr rfl (fun j _ => p.table_symm e j s)
    rw [hsum, hint, hleft, sum_coe_sort]
    linarith
  have hn : N - B ≤ Fintype.card ↥(Ioi s) := by
    rw [Fintype.card_coe, Fin.card_Ioi]
    omega
  have hP := p.pos
  have hg := p.groups
  have hδ : 0 ≤ p.δ := by linarith [p.margin]
  let : Nonempty ↥(Ioi s) := Fintype.card_pos_iff.mp (by omega)
  have hk := p.slack.trans (mul_le_mul_of_nonneg_left
    (show (↑(N-B) : ℝ) ≤ Fintype.card ↥(Ioi s) by exact_mod_cast hn) hδ)
  obtain ⟨A, hA, hA', hA''⟩ := prescribe (p.D s) v d
    (fun j : ↥(Ioi s) => p.table e s j.val) p.margin hk hv hd
    (fun j => p.table_bound he (mem_Ioi.mp j.property).ne) htotal
  let F (z : Z) (j : Fin N) := if hj : j ∈ Ioi s then A z ⟨j,hj⟩ else 0
  have hF (z : Z) (j : ↥(Ioi s)) : F z j.val = A z j := by
    unfold F
    rw [dite_eq_left j.property]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro z
    rw [← sum_coe_sort]
    simpa only [hF] using hA z
  · intro j hj
    simpa only [F, dite_eq_left hj] using hA' ⟨j,hj⟩
  · intro z j hj
    simpa only [F, dite_eq_left hj] using hA'' z ⟨j,hj⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail {e : Fin B → ℤ} (he : EdgeCounts Z e)
    (s : Fin N) (hs : B ≤ s.val) (v d : Z → ℤ)
    (hv : Close p.K v)
    (hd : ∀ z, 0 ≤ (d z : ℝ) ∧ (d z : ℝ) ≤ (tails N B).card * (Fintype.card Z : ℝ))
    (hsum : ∑ z, v z = p.base s + ∑ j ∈ prior B s, p.table e j s) (z : Z) :
    |(v z : ℝ) + d z - p.D s| ≤ p.K + (tails N B).card * (Fintype.card Z : ℝ) := by
  let R := ∑ j ∈ tails N B, p.table e s j
  have hR : R = Fintype.card Z * p.D s - ∑ u, v u := by
    have hrow : ∑ j, p.table e s j = Fintype.card Z * p.D s - p.base s :=
      (tail_row p.groups p.c e s hs).trans (p.row _)
    rw [sum_tail hs] at hrow
    have hleft : (∑ j ∈ prior B s, p.table e j s) =
        ∑ j ∈ prior B s, p.table e s j :=
      sum_congr rfl (fun j _ => p.table_symm e j s)
    rw [hsum, hleft]
    unfold R
    linarith
  refine tail_error _ _ _ R hv hd ?_ hR z
  unfold R
  rw [Int.cast_sum]
  refine ⟨sum_nonneg fun j _ => (p.table_interval he s j).1, ?_⟩
  simpa [mul_assoc] using sum_le_sum (s := tails N B)
    (fun j _ => (p.table_interval he s j).2)
end Plan
end
end Bounty.Regular82.Update
end SourceUpdatePlan
section SourceControlCore
namespace Bounty.Regular82.Control
open scoped Classical
open Finset
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bit (b : Bool) : ℤ := if b then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit_mem (b : Bool) : bit b = 0 ∨ bit b = 1 := by
  cases b <;> simp [bit]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Slot (T : Type) (E : ℕ) := T × Bool × Fin E
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Block (J : Type) (n : ℕ) := Option (Bool × J) ⊕ Fin n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Variant := Option Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def active : Variant → ℤ
  | none => 0
  | some _ => 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def centerBit (present helper : Bool) (v : Variant) : ℤ :=
  bit ((helper == present) ^^ (v == some (!helper)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sideBit (present : Bool) (v : Variant) : ℤ :=
  bit ((!present) ^^ (v == some false))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sign (present : Bool) : ℤ := if present then 1 else -1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def effect (present : Bool) (v : Variant) : ℤ :=
  match v with
  | none => 0
  | some true => sign present
  | some false => -sign present
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_delta (p : Bool) (v : Variant) :
    (centerBit p false v - centerBit p false none) +
    (centerBit p true v - centerBit p true none) = effect p v := by
  cases p <;> rcases v with _ | (_ | _) <;>
    decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem priv_delta (p : Bool) (v : Variant) :
    (centerBit p false v - centerBit p false none) +
    (sideBit p v - sideBit p none) = sign p * active v := by
  cases p <;> rcases v with _ | (_ | _) <;> decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem helper_delta (p : Bool) (v : Variant) :
    (centerBit p true v - centerBit p true none) +
    (sideBit p v - sideBit p none) = 0 := by
  cases p <;> rcases v with _ | (_ | _) <;> decide
variable {J : Type} {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def core (p : J → Bool) (x y : Block J n) (u v : Variant) : ℤ :=
  match x, y with
  | .inl none, .inl (some (b,j)) => centerBit (p j) b v
  | .inl (some (b,j)), .inl none => centerBit (p j) b u
  | .inl (some (false,j)), .inl (some (true,k)) =>
      if j = k then sideBit (p j) u else 0
  | .inl (some (true,k)), .inl (some (false,j)) =>
      if j = k then sideBit (p j) v else 0
  | _, _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem core_symm (p : J → Bool) (x y : Block J n) (u v : Variant) :
    core p x y u v = core p y x v u := by
  rcases x with (_ | ⟨(_|_),j⟩) | x <;>
    rcases y with (_ | ⟨(_|_),k⟩) | y <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem core_diag (p : J → Bool) (x : Block J n) (u v : Variant) :
    core p x x u v = 0 := by
  rcases x with (_ | ⟨(_|_),j⟩) | x <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem core_mem (p : J → Bool) (x y : Block J n) (u v : Variant) :
    core p x y u v = 0 ∨ core p x y u v = 1 := by
  unfold core
  split
  · exact bit_mem _
  · exact bit_mem _
  · split
    · exact bit_mem _
    · exact .inl rfl
  · split
    · exact bit_mem _
    · exact .inl rfl
  · exact .inl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def choice (w : J → Variant) : Block J n → Variant
  | .inl (some (_,j)) => w j
  | _ => none
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def adjustment (p : J → Bool) (w : J → Variant) : Block J n → ℤ
  | .inl (some (false,j)) => sign (p j) * active (w j)
  | _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem core_delta [Fintype J] (p : J → Bool) (w : J → Variant)
    (hw : ∑ j, effect (p j) (w j) = 0) (x : Block J n) :
    (∑ y, (core p x y (choice w x) (choice w y) - core p x y none none)) =
      adjustment p w x := by
  rcases x with (_ | ⟨(_|_),j⟩) | x
  · simp [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type,
      core, choice, adjustment]
    simp only [← center_delta, sum_add_distrib, sum_sub_distrib] at hw
    linarith
  · simp [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, core, choice, adjustment]
    linarith [priv_delta (p j) (w j)]
  · simp [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, core, choice, adjustment]
    linarith [helper_delta (p j) (w j)]
  · simp [core, adjustment]
end
end Bounty.Regular82.Control
end SourceControlCore
section SourceControlActivate
namespace Bounty.Regular82.Control
open scoped Classical
open Finset
noncomputable section
variable {J T : Type} [Fintype J] [Fintype T] {E : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem routes (p : J → Bool) (D : Finset J)
    (hD : Even (∑ j, sign (p j) * (if j ∈ D then 1 else 0))) :
    ∃ w : J → Variant, (∑ j, effect (p j) (w j)) = 0 ∧
      ∀ j, active (w j) = if j ∈ D then 1 else 0 := by
  have h : Even (((Finset.card D) : ℤ) - ∑ j, sign (p j) * (if j ∈ D then 1 else 0)) := by
    refine ⟨∑ j, if j ∈ D ∧ p j = false then (1 : ℤ) else 0, ?_⟩
    have hid : ((Finset.card D) : ℤ) = ∑ j, if j ∈ D then (1 : ℤ) else 0 := by simp
    rw [hid, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    cases hp : p j <;> by_cases hj : j ∈ D <;> simp [sign, hj]
  have hd : Even (Finset.card D) := (Int.even_coe_nat _).mp (by simpa using h.add hD)
  obtain ⟨r, hr⟩ := hd
  obtain ⟨S, hS, hs⟩ := exists_subset_card_eq (show r ≤ (Finset.card D) by omega)
  let w : J → Variant := fun j => if j ∈ D then some (p j == decide (j ∈ S)) else none
  refine ⟨w, ?_, ?_⟩
  · have he (j : J) : effect (p j) (w j) =
        2 * (if j ∈ S then 1 else 0) - (if j ∈ D then 1 else 0) := by
      by_cases hj : j ∈ S
      · cases hp : p j <;> simp [w, hS hj, hj, hp, effect, sign]
      · cases hp : p j <;> by_cases hk : j ∈ D <;> simp [w, hk, hj, hp, effect, sign]
    simp_rw [he]
    rw [sum_sub_distrib, ← mul_sum]
    simp [hs, hr, two_mul]
  · intro j
    by_cases hj : j ∈ D <;> simp [w, hj, active]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def present (j : Slot T E) := j.2.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem activate (d : T → ℤ) (hd : ∀ t, |d t| ≤ E) (hev : Even (∑ t, d t)) :
    ∃ w : Slot T E → Variant,
      (∑ j, effect (present j) (w j)) = 0 ∧
      (∀ j, d j.1 = 0 → active (w j) = 0) ∧
      ∀ t, (∑ j, if j.1 = t then sign (present j) * active (w j) else 0) = -d t := by
  let count : T → Bool → ℕ := fun t b => if b then (-d t).toNat else (d t).toNat
  have enough (t : T) (b : Bool) : ∃ S : Finset (Fin E), (Finset.card S) = count t b := by
    have h := abs_le.mp (hd t)
    obtain ⟨s, _, hs⟩ := exists_subset_card_eq
      (s := (univ : Finset (Fin E))) (n := count t b) (by simp [count]; split <;> omega)
    exact ⟨s, hs⟩
  choose S hS using enough
  let D : Finset (Slot T E) := univ.filter (fun j => j.2.2 ∈ S j.1 j.2.1)
  let a (j : Slot T E) : ℤ := sign (present j) * (if j ∈ D then 1 else 0)
  have ha (t : T) : (∑ b : Bool × Fin E, a (t,b)) = -d t := by
    have h (b : Bool) :
        (∑ r : Fin E, a (t,b,r)) = sign b * (count t b : ℤ) := by
      simp only [a, present, D, mem_filter, mem_univ, true_and, ← mul_sum]
      simp [hS]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, h, h]
    simp [sign, count]
    omega
  have he : Even (∑ j, a j) := by
    rw [Fintype.sum_prod_type]
    simp_rw [ha]
    rw [sum_neg_distrib]
    exact hev.neg
  obtain ⟨w, hw, hw'⟩ := routes present D (by simpa [a] using he)
  refine ⟨w, hw, ?_, ?_⟩
  · intro j hj
    have h : S j.1 j.2.1 = ∅ := card_eq_zero.mp (by rw [hS]; simp [count, hj])
    simp [hw', D, h]
  · intro t
    simp_rw [hw']
    unfold a at ha
    rw [Fintype.sum_prod_type]
    simpa using ha t
end
end Bounty.Regular82.Control
end SourceControlActivate
section SourceControlBlock
namespace Bounty.Regular82.Control
open scoped Classical
open Finset
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Crossing (B : Type) [Fintype B] (g : ℕ) where
  val : B → B → ℤ
  mem : ∀ x y, val x y = 0 ∨ val x y = 1
  symm : ∀ x y, val x y = val y x
  total : ∀ x, ∑ y, val x y = (Fintype.card B : ℤ) - g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crossing_exists {B : Type} [Fintype B] [Nonempty B] {g : ℕ} (hg : g ≤ Fintype.card B) :
    Nonempty (Crossing B g) := by
  let b := Fintype.card B
  let : NeZero b := ⟨Fintype.card_pos.ne'⟩
  let e : B ≃ Fin b := Fintype.equivFin _
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq
    (show b - g ≤ #(univ : Finset (Fin b)) by simp)
  refine ⟨⟨fun x y => if e x + e y ∈ s then 1 else 0, ?_, ?_, ?_⟩⟩
  · intro x y
    split <;> simp
  · intro x y
    rw [add_comm]
  · intro x
    calc
      _ = ∑ y : Fin b, if y ∈ s then (1 : ℤ) else 0 :=
        Fintype.sum_equiv (e.trans (Equiv.addLeft (e x))) _ _ (fun _ => rfl)
      _ = _ := by simp [hs, b, Nat.cast_sub hg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Posn (B : Type) := Bool × Bool × B
variable {J : Type} {n g : ℕ} [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def expand (p : J → Bool) (C : Crossing (Block J n) g) (x y : Posn (Block J n))
    (u v : Variant) : ℤ :=
  if x.1 = y.1 then
    if x.2.1 = y.2.1 then
      if x.1 || x.2.1 then core p x.2.2 y.2.2 none none
      else core p x.2.2 y.2.2 u v
    else 1 - core p x.2.2 y.2.2 none none
  else if x.2.1 = y.2.1 then C.val x.2.2 y.2.2 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expand_mem (p : J → Bool) (C : Crossing (Block J n) g)
    (x y : Posn (Block J n)) (u v : Variant) :
    expand p C x y u v = 0 ∨ expand p C x y u v = 1 := by
  unfold expand
  split
  · split
    · split <;> exact core_mem _ _ _ _ _
    · rcases core_mem p x.2.2 y.2.2 none none with h|h <;> simp [h]
  · split
    · exact C.mem _ _
    · exact .inl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expand_symm (p : J → Bool) (C : Crossing (Block J n) g)
    (x y : Posn (Block J n)) (u v : Variant) :
    expand p C x y u v = expand p C y x v u := by
  unfold expand
  rw [core_symm p x.2.2 y.2.2 u v, core_symm p x.2.2 y.2.2 none none, C.symm]
  by_cases h : x.1 = y.1 <;> by_cases k : x.2.1 = y.2.1 <;>
    simp [h, k, Ne.symm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expand_diag (p : J → Bool) (C : Crossing (Block J n) g)
    (x : Posn (Block J n)) (u v : Variant) :
    expand p C x x u v = 0 := by
  simp [expand, core_diag]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def localAdjustment (p : J → Bool) (w : J → Variant) (x : Posn (Block J n)) : ℤ :=
  if x.1 || x.2.1 then 0 else adjustment p w x.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expand_total (p : J → Bool) (C : Crossing (Block J n) g)
    (w : J → Variant) (hw : ∑ j, effect (p j) (w j) = 0)
    (x : Posn (Block J n)) :
    (∑ y, expand p C x y (choice w x.2.2) (choice w y.2.2)) =
      2 * Fintype.card (Block J n) - (g : ℤ) + localAdjustment p w x := by
  rcases x with ⟨a, b, x⟩
  have h := core_delta p w hw x
  rw [sum_sub_distrib] at h
  have h1 : (∑ _ : Block J n, (1 : ℤ)) = Fintype.card (Block J n) := by simp
  cases a <;> cases b <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, expand, localAdjustment,
      Bool.false_eq_true, Bool.true_eq_false, Bool.or_true, Bool.or_false, ite_true,
      ite_false, sum_sub_distrib, sum_const_zero, C.total, h1] <;> linarith
end
end Bounty.Regular82.Control
end SourceControlBlock
section SourceControlInc
namespace Bounty.Regular82.Control
open scoped Classical
open Finset
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Tile (T : Type) (E n : ℕ) := Block (Slot T E) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Place (T : Type) (E n : ℕ) := Posn (Tile T E n)
variable {T Z : Type} {E n g : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def colorAt (c : T → Bool) : Tile T E n → Bool
  | .inl (some (false,j)) => if j.2.1 then c j.1 else !c j.1
  | _ => false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def base (c : T → Bool) (t : T) (x : Place T E n) : ℤ :=
  if c t = (colorAt c x.2.2 ^^ x.2.1) then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def single (t : T) (v : Variant) : Tile T E n → ℤ
  | .inl (some (false,j)) => if j.1 = t then sign j.2.1 * active v else 0
  | _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bump (t : T) (x : Place T E n) (v : Variant) : ℤ :=
  if x.1 || x.2.1 then 0 else single t v x.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def incidence (c : T → Bool) (t : T) (x : Place T E n) (v : Variant) : ℤ :=
  base c t x - bump t x v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem base_mem (c : T → Bool) (t : T) (x : Place T E n) :
    base c t x = 0 ∨ base c t x = 1 := by
  unfold base
  split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem incidence_mem (c : T → Bool) (t : T) (x : Place T E n) (v : Variant) :
    incidence c t x v = 0 ∨ incidence c t x v = 1 := by
  by_cases h : bump t x v = 0
  · simpa [incidence, h] using base_mem c t x
  rcases x with ⟨(_|_), (_|_), x⟩ <;> simp [bump] at h
  rcases x with (_ | ⟨(_|_),j⟩) | x <;> simp [single] at h
  by_cases k : j.1 = t
  · subst t
    cases hj : j.2.1 <;> cases v <;> cases hc : c j.1 <;>
      simp [incidence, base, colorAt, bump, single, hj, hc, sign, active]
  · simp [k] at h
variable [Fintype T] [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem base_total (c : T → Bool) (t : T) :
    (∑ x : Place T E n, base c t x) = 2 * Fintype.card (Tile T E n) := by
  have h (y : Tile T E n) : base c t (false, true, y) + base c t (false, false, y) = 1 := by
    cases ht : c t <;> cases hy : colorAt c y <;> simp [base, ht, hy]
  have h' (a : Bool) : (∑ x : Bool × Tile T E n, base c t (a, x)) =
      Fintype.card (Tile T E n) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
    change (∑ y : Tile T E n, (base c t (false,true,y) + base c t (false,false,y))) = _
    simp [h]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, h', h', two_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bump_total (w : Slot T E → Variant) (t : T) :
    (∑ x : Place T E n, bump t x (choice w x.2.2)) =
      ∑ j, if j.1 = t then sign j.2.1 * active (w j) else 0 := by
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_option, bump, single, choice, sum_add_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Balanced (c : T → Bool) (e : Z ↪ T) (g : ℕ) : Prop :=
  ∀ b, (∑ z, if c (e z) = b then (1 : ℤ) else 0) = g
omit [Fintype T] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_adjustment (e : Z ↪ T) (w : Slot T E → Variant)
    (hw : ∀ j, active (w j) ≠ 0 → j.1 ∈ Set.range e)
    (x : Place T E n) :
    (∑ z, bump (e z) x (choice w x.2.2)) =
      localAdjustment (fun j => j.2.1) w x := by
  unfold bump localAdjustment
  by_cases h : (x.1 || x.2.1) = true
  · simp [h]
  simp only [h]
  rcases x with ⟨a, b, (_ | ⟨(_|_),j⟩) | x⟩ <;> simp [single, adjustment, choice]
  by_cases k : active (w j) = 0
  · simp [k]
  obtain ⟨z, hz⟩ := hw j k
  simp [← hz, e.injective.eq_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem incidence_total (c : T → Bool) (e : Z ↪ T) (hb : Balanced c e g)
    (w : Slot T E → Variant) (hw : ∀ j, active (w j) ≠ 0 → j.1 ∈ Set.range e)
    (x : Place T E n) :
    (∑ z, incidence c (e z) x (choice w x.2.2)) =
      g - localAdjustment (fun j => j.2.1) w x := by
  unfold incidence
  rw [sum_sub_distrib, sum_adjustment e w hw, show (∑ z, base c (e z) x) = g from hb _]
end
end Bounty.Regular82.Control
end SourceControlInc
section SourceControlBank
namespace Bounty.Regular82.Control
open scoped Classical
open Finset
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def iv (p : Prop) : ℤ := if p then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iv_mem {x : ℤ} (hx : x = 0 ∨ x = 1) : iv (x = 1) = x := by
  rcases hx with rfl|rfl <;> simp [iv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Bank (T P : Type) [Fintype P] (c : T → Bool) (g m E : ℕ) where
  graph : SimpleGraph (P × Variant)
  word : T → P × Variant → Prop
  size : Fintype.card P = 2 * m
  repair : ∀ {Z : Type} [Fintype Z] (e : Z ↪ T), Balanced c e g →
    ∀ l : Z → ℤ, (∀ z, |l z - m| ≤ E) → Even (∑ z, l z) →
      ∃ w : P → Variant,
        (∀ z, ∑ x, iv (word (e z) (x,w x)) = l z) ∧
        ∀ x, (∑ y, iv (graph.Adj (x,w x) (y,w y))) +
          (∑ z, iv (word (e z) (x,w x))) = m
variable {T Z : Type} [Fintype T] [Fintype Z] {E g n b : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem extend_counts (e : Z ↪ T) (l : Z → ℤ)
    (hl : ∀ z, |l z - 2 * b| ≤ E) (he : Even (∑ z, l z)) :
    ∃ d : T → ℤ, (∀ t, |d t| ≤ E) ∧ Even (∑ t, d t) ∧
      (∀ z, d (e z) = l z - 2 * b) ∧ (∀ t, d t ≠ 0 → t ∈ Set.range e) := by
  let d (t : T) := ∑ z, if e z = t then l z - 2 * b else 0
  have hz (z : Z) : d (e z) = l z - 2 * b := by simp [d, e.injective.eq_iff]
  have hout (t : T) (h : t ∉ Set.range e) : d t = 0 := by
    have k (z : Z) : e z ≠ t := fun h' => h ⟨z,h'⟩
    simp [d, k]
  refine ⟨d, ?_, ?_, hz, fun t ht => Classical.byContradiction (fun h => ht (hout t h))⟩
  · intro t
    by_cases h : t ∈ Set.range e
    · obtain ⟨z, rfl⟩ := h
      simpa [hz] using hl z
    · simp [hout t h]
  · unfold d
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true, sum_sub_distrib]
    exact he.sub (by
      refine ⟨∑ _ : Z, (b : ℤ), ?_⟩
      simp [two_mul, mul_add])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bankGraph (C : Crossing (Tile T E n) g) : SimpleGraph (Place T E n × Variant) where
  Adj a b := expand present C a.1 b.1 a.2 b.2 = 1
  symm := ⟨fun a b h => (expand_symm present C b.1 a.1 b.2 a.2).trans h⟩
  loopless := ⟨fun a => by simp [expand_diag]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bank_exists_aux (c : T → Bool) (C : Crossing (Tile T E n) g)
    (hb : Fintype.card (Tile T E n) = b) :
    Nonempty (Bank T (Place T E n) c g (2*b) E) := by
  refine ⟨⟨bankGraph C, fun t u => incidence c t u.1 u.2 = 1, ?_, ?_⟩⟩
  · simp [Place, Posn, hb]
  · intro Z _ e hc l hl he
    push_cast at hl
    obtain ⟨d, hd, hev, heq, hr⟩ := extend_counts e l hl he
    obtain ⟨w, hw, hzero, htag⟩ := activate d hd hev
    have hs (j : Slot T E) (hj : active (w j) ≠ 0) : j.1 ∈ Set.range e :=
      hr j.1 (fun h => hj (hzero j h))
    refine ⟨fun x => choice w x.2.2, ?_, ?_⟩
    · intro z
      simp only [iv_mem (incidence_mem _ _ _ _)]
      unfold incidence
      rw [sum_sub_distrib, base_total, bump_total, hb]
      change 2 * (b : ℤ) - (∑ j, if j.1 = e z then sign (present j) * active (w j) else 0) = _
      rw [htag, heq]
      ring
    · intro x
      simp only [bankGraph, iv_mem (expand_mem _ _ _ _ _ _), iv_mem (incidence_mem _ _ _ _)]
      rw [expand_total _ _ w hw, incidence_total c e hc w hs, hb]
      unfold present
      push_cast
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bank_exists (c : T → Bool)
    (hb : 4 * Fintype.card T * E + 1 ≤ b) (hg : g ≤ b) :
    ∃ (P : Type) (_ : Fintype P), Nonempty (Bank T P c g (2*b) E) := by
  let n := b - (4 * Fintype.card T * E + 1)
  have h : Fintype.card (Tile T E n) = b := by
    simp [Tile, Block, Slot, n]
    nlinarith [Nat.add_sub_of_le hb]
  have hi : Nonempty (Tile T E n) := ⟨.inl none⟩
  obtain ⟨C⟩ := crossing_exists (B := Tile T E n) (h.symm ▸ hg : g ≤ Fintype.card (Tile T E n))
  exact ⟨_, _, bank_exists_aux c C h⟩
end
end Bounty.Regular82.Control
end SourceControlBank
section SourceControlTail
namespace Bounty.Regular82.Control
open scoped Classical
open Finset
noncomputable section
variable {V I Y Z T P : Type} [Fintype I] [Fintype Y] [Fintype Z] [Fintype P]
  {c : T → Bool} {g m E : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def degree (G : SimpleGraph V) (e : I → V) (x : I) : ℤ :=
  ∑ y, iv (G.Adj (e x) (e y))
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_even_aux (G : SimpleGraph V) (e : I → V) (s : Finset I) :
    Even (∑ x ∈ s, ∑ y ∈ s, iv (G.Adj (e x) (e y))) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx]
    simp only [sum_insert hx, sum_add_distrib]
    have h0 : iv (G.Adj (e x) (e x)) = 0 := by simp [iv]
    have hs : (∑ y ∈ s, iv (G.Adj (e y) (e x))) = ∑ y ∈ s, iv (G.Adj (e x) (e y)) := by
      apply sum_congr rfl
      intro y _
      rw [G.adj_comm]
    rw [h0, zero_add, hs, ← add_assoc]
    exact (Even.add_self _).add ih
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem even_demand (G : SimpleGraph V) (e : Y ⊕ Z → V) (D : ℤ) (hD : Even D)
    (full : Y → Bool)
    (hy : ∀ y, degree G e (.inl y) + (if full y then 2 * (m : ℤ) else 0) = D) :
    Even (∑ z, (D - degree G e (.inr z))) := by
  have ha : Even (∑ x, degree G e x) := degree_even_aux G e univ
  rw [Fintype.sum_sum_type] at ha
  have hb : Even (∑ y, degree G e (.inl y)) := by
    have h (y) : degree G e (.inl y) = D - ((if full y then m else 0 : ℤ) +
        (if full y then m else 0 : ℤ)) := by
      specialize hy y
      cases k : full y <;> simp [k] at hy ⊢ <;> omega
    simp_rw [h]
    rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
    exact (hD.mul_left _).sub (Even.add_self _)
  have hc : Even (∑ z, degree G e (.inr z)) := by simpa using ha.sub hb
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  exact (hD.mul_left _).sub hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_range (G : SimpleGraph V) (e : I ↪ V) (D : ℤ)
    (hD : ∀ i, degree G e i = D) :
    Regular G (Set.range e) := by
  refine ⟨D.toNat, ?_⟩
  rintro _ ⟨i,rfl⟩
  have h := hD i
  simp [degree, iv] at h
  rw [← h, Int.toNat_natCast]
  unfold degIn
  rw [← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun j _ => e j)
  · intro j hj
    exact ⟨⟨j,rfl⟩, (mem_filter.mp hj).2⟩
  · exact fun _ _ _ _ h => e.injective h
  · rintro _ ⟨⟨j,rfl⟩,h⟩
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finish_in [Fintype V] (G : SimpleGraph V) (B : Bank T P c g m E)
    (e : Y ⊕ Z ↪ V) (a : P × Variant ↪ V)
    (ha : ∀ x u, e x ≠ a u)
    (hg : ∀ u v, G.Adj (a u) (a v) ↔ B.graph.Adj u v)
    (t : Z ↪ T) (ht : Balanced c t g)
    (full : Y → Bool)
    (hf : ∀ y u, G.Adj (e (.inl y)) (a u) ↔ full y = true)
    (hz : ∀ z u, G.Adj (e (.inr z)) (a u) ↔ B.word (t z) u)
    (D : ℤ) (hD : Even D)
    (hp : (∑ y, iv (full y = true)) + m = D)
    (hy : ∀ y, degree G e (.inl y) + (if full y then 2 * (m : ℤ) else 0) = D)
    (hd : ∀ z, |degree G e (.inr z) + m - D| ≤ E)
    {W : Set V} (hw : ∀ i, e i ∈ W) (haW : ∀ u, a u ∈ W) :
    ∃ S ⊆ W, Regular G S ∧ S.ncard = Fintype.card Y + Fintype.card Z + 2 * m := by
  obtain ⟨w, hword, hs⟩ := B.repair t ht (fun z => D - degree G e (.inr z))
    (fun z => by rw [show D - degree G e (.inr z) - m = -(degree G e (.inr z) + m - D) by ring, abs_neg]; exact hd z) (even_demand G e D hD full hy)
  let p (i : P) := (i,w i)
  let f : (Y ⊕ Z) ⊕ P → V := Sum.elim e (fun i => a (p i))
  have hi : Function.Injective f := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (e.injective h)
    · exact False.elim (ha x (p y) h)
    · exact False.elim (ha y (p x) h.symm)
    · exact congrArg Sum.inr (congrArg Prod.fst (a.injective h) : x = y)
  refine ⟨Set.range f, ?_, regular_range G ⟨f,hi⟩ D ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    rcases i with i|i
    · exact hw i
    · exact haW (p i)
  · rintro ((y|z)|x)
    · change degree G f (.inl (.inl y)) = _
      rw [degree, Fintype.sum_sum_type]
      change degree G e (.inl y) + (∑ i, iv (G.Adj (e (.inl y)) (a (p i)))) = D
      simp only [hf]
      specialize hy y
      cases k : full y <;> simp [iv, k, B.size] at hy ⊢ <;> omega
    · change degree G f (.inl (.inr z)) = _
      rw [degree, Fintype.sum_sum_type]
      change degree G e (.inr z) + (∑ i, iv (G.Adj (e (.inr z)) (a (p i)))) = D
      simp only [hz, p, hword]
      omega
    · change degree G f (.inr x) = _
      rw [degree, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h (y : Y ⊕ Z) : G.Adj (a (p x)) (e y) ↔ G.Adj (e y) (a (p x)) := G.adj_comm _ _
      simp only [f, Sum.elim_inl, Sum.elim_inr, h, hf, hz, hg]
      unfold p
      specialize hs x
      omega
  · rw [Set.ncard_range_of_injective hi]
    simp [B.size]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finish [Fintype V] (G : SimpleGraph V) (B : Bank T P c g m E)
    (e : Y ⊕ Z ↪ V) (a : P × Variant ↪ V)
    (ha : ∀ x u, e x ≠ a u)
    (hg : ∀ u v, G.Adj (a u) (a v) ↔ B.graph.Adj u v)
    (t : Z ↪ T) (ht : Balanced c t g)
    (full : Y → Bool)
    (hf : ∀ y u, G.Adj (e (.inl y)) (a u) ↔ full y = true)
    (hz : ∀ z u, G.Adj (e (.inr z)) (a u) ↔ B.word (t z) u)
    (D : ℤ) (hD : Even D)
    (hp : (∑ y, iv (full y = true)) + m = D)
    (hy : ∀ y, degree G e (.inl y) + (if full y then 2 * (m : ℤ) else 0) = D)
    (hd : ∀ z, |degree G e (.inr z) + m - D| ≤ E) :
    ∃ S : Set V, Regular G S ∧ S.ncard = Fintype.card Y + Fintype.card Z + 2 * m := by
  obtain ⟨S, _, hS, hcard⟩ := finish_in G B e a ha hg t ht full hf hz D hD hp hy hd
    (W := Set.univ) (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  exact ⟨S, hS, hcard⟩
end
end Bounty.Regular82.Control
end SourceControlTail
section SourceUpdateCount
namespace Bounty.Regular82.Update
open scoped Classical
open Finset
noncomputable section
variable {X Y Z V : Type} [Fintype X] [Fintype Y] [Fintype Z] {N B : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def count (G : SimpleGraph V) (v : V) (x : X → V) : ℤ :=
  ∑ i, Control.iv (G.Adj v (x i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_bounds (G : SimpleGraph V) (v : V) (x : X → V) :
    0 ≤ count G v x ∧ count G v x ≤ Fintype.card X := by
  have h : ∀ i, 0 ≤ Control.iv (G.Adj v (x i)) ∧ Control.iv (G.Adj v (x i)) ≤ 1 := by
    intro i
    unfold Control.iv
    split <;> omega
  refine ⟨sum_nonneg fun i _ => (h i).1, ?_⟩
  simpa [count] using sum_le_sum (s := univ) (fun i _ => (h i).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_swap (G : SimpleGraph V) (x : X → V) (y : Y → V) :
    ∑ i, count G (x i) y = ∑ j, count G (y j) x := by
  unfold count
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [G.adj_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def internal (G : SimpleGraph V) (v : Z → V) : ℤ := (∑ z, count G (v z) v) / 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem internal_twice (G : SimpleGraph V) (v : Z → V) :
    ∑ z, count G (v z) v = 2 * internal G v := by
  have he : Even (∑ z, count G (v z) v) := Control.degree_even_aux G v univ
  unfold internal
  obtain ⟨k,hk⟩ := he
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem internal_bounds (G : SimpleGraph V) (v : Z → V) :
    0 ≤ internal G v ∧ (internal G v : ℝ) ≤ (Fintype.card Z : ℝ)^2 / 2 := by
  have hlo := sum_nonneg (s := univ) (fun z _ => (count_bounds G (v z) v).1)
  have hhi := sum_le_sum (s := univ) (fun z _ => (count_bounds G (v z) v).2)
  rw [internal_twice] at hlo hhi
  rw [sum_const, card_univ, nsmul_eq_mul] at hhi
  refine ⟨by omega, ?_⟩
  rw [sq, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm _ (2 : ℝ)]
  exact_mod_cast hhi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def edges (G : SimpleGraph V) (h : B ≤ N) (w : Fin N → Z → V) (i : Fin B) : ℤ :=
  internal G (w (Fin.castLE h i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def whole (G : SimpleGraph V) (x : X → V) (w : Fin N → Z → V) (v : V) : ℤ :=
  count G v x + ∑ j, count G v (w j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem whole_orig (G : SimpleGraph V) (x : X → V) (w : Fin N → Z → V)
    (r : Fin N → X → ℤ) (i : X)
    (hw : ∀ j, count G (x i) (w j) = r j i) :
    whole G x w (x i) = count G (x i) x + ∑ j, r j i := by
  simp only [whole, hw]
end
end Bounty.Regular82.Update
end SourceUpdateCount
section SourceUpdateGraph
namespace Bounty.Regular82.Update
open scoped Classical
open Finset
noncomputable section
variable {X Z V : Type} [Fintype X] [Fintype Z] {N B P : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def seen (B : ℕ) (G : SimpleGraph V) (x : X → V) (w : Fin N → Z → V)
    (s : Fin N) (z : Z) : ℤ :=
  count G (w s z) x + ∑ j ∈ prior B s, count G (w s z) (w j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seen_eq {G : SimpleGraph V} {x : X → V} {w w' : Fin N → Z → V} {s : Fin N}
    (h : ∀ i, i ≤ s → w i = w' i) :
    seen B G x w s = seen B G x w' s := by
  funext z
  unfold seen
  rw [h _ le_rfl]
  congr 1
  exact sum_congr rfl fun j hj => by rw [h j (mem_prior.mp hj).2.le]
namespace Plan
variable (p : Plan N B P Z) (G : SimpleGraph V) (x : X → V) (r : Fin N → X → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def realized (w : Fin N → Z → V) : Fin B → ℤ :=
  edges G (Nat.le_trans (Nat.le_add_right _ _) p.groups) w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem realized_ok (w : Fin N → Z → V) : EdgeCounts Z (p.realized G w) :=
  fun _ => internal_bounds G _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compatible {w w' : Fin N → Z → V} {s : Fin N}
    (hw : ∀ i, i ≤ s → w i = w' i) (j : Fin N) :
    p.table (p.realized G w) s j = p.table (p.realized G w') s j := by
  apply p.table_stable (t := s.val+1) _ s j (Nat.lt_succ_self _)
  intro i hi
  unfold realized edges
  rw [hw (Fin.castLE (Nat.le_trans (Nat.le_add_right B _) p.groups) i) (Nat.le_of_lt_succ hi)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Done (w : Fin N → Z → V) (A : Fin N → Z → Fin N → ℤ) (s : Fin N) : Prop where
  orig : ∀ i, count G (x i) (w s) = r s i
  prior_counts : ∀ j ∈ prior B s, ∀ z, count G (w j z) (w s) = A j z s
  close : Close p.K (seen B G x w s)
  total : ∑ z, seen B G x w s z = p.base s + ∑ j ∈ prior B s, p.table (p.realized G w) j s
  bulk : s.val < B →
    (∀ z, seen B G x w s z + count G (w s z) (w s) + ∑ j ∈ Ioi s, A s z j = p.D s) ∧
    (∀ j ∈ Ioi s, ∑ z, A s z j = p.table (p.realized G w) s j) ∧
    ∀ z, ∀ j ∈ Ioi s, |(A s z j : ℝ) - p.μ| ≤ 4 * p.δ
variable {p G x r}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Done.keep {w w' : Fin N → Z → V} {A A' : Fin N → Z → Fin N → ℤ} {s : Fin N}
    (h : p.Done G x r w A s)
    (hw : ∀ i, i ≤ s → w i = w' i) (ha : ∀ i, i ≤ s → A i = A' i) :
    p.Done G x r w' A' s := by
  have hv : seen B G x w s = seen B G x w' s := seen_eq hw
  refine ⟨?_,?_,hv ▸ h.close,?_,?_⟩
  · rw [← hw _ le_rfl]
    exact h.orig
  · intro j hj z
    have hjs := (mem_prior.mp hj).2.le
    rw [← hw j hjs, ← hw _ le_rfl, ← ha j hjs]
    exact h.prior_counts j hj z
  · rw [← hv, h.total]
    congr 1
    exact sum_congr rfl fun j hj =>
      p.compatible G (fun i hi => hw i (hi.trans (mem_prior.mp hj).2.le)) s
  · intro hs
    obtain ⟨h₁,h₂,h₃⟩ := h.bulk hs
    rw [← hv, ← hw _ le_rfl, ← ha _ le_rfl]
    exact ⟨h₁, fun j hj => (h₂ j hj).trans (p.compatible G hw j), h₃⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_of_counts {s : Fin N} {w : Fin N → Z → V} {A : Fin N → Z → Fin N → ℤ}
    (hb : ∑ i, r s i = p.base s)
    (ho : ∀ i, count G (x i) (w s) = r s i)
    (hc : ∀ j ∈ prior B s, ∀ z, count G (w j z) (w s) = A j z s)
    (hd : ∀ j, j < s → p.Done G x r w A j) :
    ∑ z, seen B G x w s z = p.base s + ∑ j ∈ prior B s, p.table (p.realized G w) j s := by
  unfold seen
  rw [sum_add_distrib, count_swap G (w s) x, sum_comm (s := univ) (t := prior B s)]
  simp only [ho, hb]
  congr 1
  apply sum_congr rfl
  intro j hj
  obtain ⟨hB,hjs⟩ := mem_prior.mp hj
  rw [count_swap G (w s) (w j)]
  simp only [hc j hj]
  exact ((hd j hjs).bulk hB).2.1 s (mem_Ioi.mpr hjs)
variable [Nonempty Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add_group {s : Fin N} {w : Fin N → Z → V} {A : Fin N → Z → Fin N → ℤ}
    (hb : ∑ i, r s i = p.base s)
    (ho : ∀ i, count G (x i) (w s) = r s i)
    (hc : ∀ j ∈ prior B s, ∀ z, count G (w j z) (w s) = A j z s)
    (hd : ∀ j, j < s → p.Done G x r w A j) (hv : Close p.K (seen B G x w s)) :
    ∃ A', ∀ j, j ≤ s → p.Done G x r w A' j := by
  have ht := total_of_counts hb ho hc hd
  by_cases hs : s.val < B
  · have he : ∑ z, count G (w s z) (w s) = 2 * p.realized G w ⟨s.val,hs⟩ :=
      internal_twice G (w s)
    obtain ⟨F, hf, hf', hf''⟩ := p.bulk (p.realized_ok G w) s hs (seen B G x w s)
      (fun z => count G (w s z) (w s)) hv (fun z => count_bounds _ _ _) ht he
    refine ⟨Function.update A s F, ?_⟩
    intro j hj
    rcases hj.eq_or_lt with rfl | hjs
    · refine ⟨ho, ?_, hv, ht, fun _ => ?_⟩
      · intro i hi z
        rw [Function.update_of_ne (mem_prior.mp hi).2.ne]
        exact hc i hi z
      · rw [Function.update_self]
        exact ⟨hf,hf',hf''⟩
    · exact (hd _ hjs).keep (fun _ _ => rfl)
        (fun i hi => (Function.update_of_ne (hi.trans_lt hjs).ne _ _).symm)
  · refine ⟨A, ?_⟩
    intro j hj
    rcases hj.eq_or_lt with rfl | hjs
    · exact ⟨ho,hc,hv,ht,fun h => (hs h).elim⟩
    · exact hd _ hjs
variable (p G x r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Extends (R : ℕ → (Fin N → Z → V) → Prop) : Prop :=
  ∀ (s : Fin N) w, R s.val w → ∀ req : Fin N → Z → ℤ,
    (∀ j ∈ prior B s, ∀ z, |(req j z : ℝ) - p.μ| ≤ 4 * p.δ) →
    ∃ w', R (s.val+1) w' ∧ (∀ j, j < s → w j = w' j) ∧
      (∀ i, count G (x i) (w' s) = r s i) ∧
      (∀ j ∈ prior B s, ∀ z, count G (w' j z) (w' s) = req j z) ∧
      Close p.K (seen B G x w' s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem run (R : ℕ → (Fin N → Z → V) → Prop)
    (hi : ∃ w, R 0 w) (step : p.Extends G x r R)
    (hb : ∀ s, ∑ i, r s i = p.base s) :
    ∃ w A, R N w ∧ ∀ s, p.Done G x r w A s := by
  suffices ∀ t ≤ N, ∃ w A, R t w ∧ ∀ s : Fin N, s.val < t → p.Done G x r w A s by
    obtain ⟨w,A,hw,hd⟩ := this N le_rfl
    exact ⟨w,A,hw,fun s => hd s s.isLt⟩
  intro t ht
  induction t with
  | zero =>
    obtain ⟨w,hw⟩ := hi
    exact ⟨w,0,hw,fun _ h => by omega⟩
  | succ t ih =>
    let s : Fin N := ⟨t,ht⟩
    obtain ⟨w,A,hw,hd⟩ := ih (by omega)
    have ha : ∀ j ∈ prior B s, ∀ z, |(A j z s : ℝ) - p.μ| ≤ 4 * p.δ := by
      intro j hj z
      obtain ⟨hB,hjs⟩ := mem_prior.mp hj
      exact ((hd j hjs).bulk hB).2.2 z s (mem_Ioi.mpr hjs)
    obtain ⟨w',hw',hkeep,ho,hc,hv⟩ := step s w hw (fun j z => A j z s) ha
    have hold : ∀ j, j < s → p.Done G x r w' A j :=
      fun j hj => (hd j hj).keep (fun i hi => hkeep i (hi.trans_lt hj)) (fun _ _ => rfl)
    obtain ⟨A',hA'⟩ := add_group (hb s) ho hc hold hv
    exact ⟨w',A',hw',fun j hj => hA' j (Nat.le_of_lt_succ hj)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degrees_of_done (w : Fin N → Z → V) (A : Fin N → Z → Fin N → ℤ)
    (hd : ∀ s, p.Done G x r w A s) :
      (∀ i, whole G x w (x i) = count G (x i) x + ∑ j, r j i) ∧
      (∀ s : Fin N, s.val < B → ∀ z, whole G x w (w s z) = p.D s) ∧
      (∀ s : Fin N, B ≤ s.val → ∀ z, |(whole G x w (w s z) : ℝ) - p.D s| ≤
        p.K + (tails N B).card * (Fintype.card Z : ℝ)) := by
  refine ⟨fun i => whole_orig G x w r i (fun j => (hd j).orig i), ?_, ?_⟩
  · intro s hs z
    have hf : (∑ j ∈ Ioi s, count G (w s z) (w j)) = ∑ j ∈ Ioi s, A s z j :=
      sum_congr rfl fun j hj => (hd j).prior_counts s
        (mem_prior.mpr ⟨hs,mem_Ioi.mp hj⟩) z
    have hb' := ((hd s).bulk hs).1 z
    unfold seen at hb'
    unfold whole
    rw [sum_bulk hs, hf]
    linarith
  · intro s hs z
    let d (u : Z) := ∑ j ∈ tails N B, count G (w s u) (w j)
    have hd' (u : Z) : 0 ≤ (d u : ℝ) ∧ (d u : ℝ) ≤
        (tails N B).card * (Fintype.card Z : ℝ) := by
      have hlo := sum_nonneg (s := tails N B)
        (fun j _ => (count_bounds G (w s u) (w j)).1)
      have hhi := sum_le_sum (s := tails N B)
        (fun j _ => (count_bounds G (w s u) (w j)).2)
      rw [sum_const, nsmul_eq_mul] at hhi
      unfold d
      exact_mod_cast And.intro hlo hhi
    have h := p.tail (p.realized_ok G w) s hs (seen B G x w s) d
      (hd s).close hd' (hd s).total z
    have he : whole G x w (w s z) = seen B G x w s z + d z := by
      unfold whole seen d
      rw [sum_tail hs, add_assoc]
    rwa [he, Int.cast_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degrees (R : ℕ → (Fin N → Z → V) → Prop)
    (hi : ∃ w, R 0 w) (step : p.Extends G x r R)
    (hb : ∀ s, ∑ i, r s i = p.base s) :
    ∃ w, R N w ∧
      (∀ i, whole G x w (x i) = count G (x i) x + ∑ j, r j i) ∧
      (∀ s : Fin N, s.val < B → ∀ z, whole G x w (w s z) = p.D s) ∧
      (∀ s : Fin N, B ≤ s.val → ∀ z, |(whole G x w (w s z) : ℝ) - p.D s| ≤
        p.K + (tails N B).card * (Fintype.card Z : ℝ)) := by
  obtain ⟨w,A,hw,hd⟩ := p.run G x r R hi step hb
  exact ⟨w,hw,p.degrees_of_done G x r w A hd⟩
end Plan
end
end Bounty.Regular82.Update
end SourceUpdateGraph
section SourceUpdateGuide
namespace Bounty.Regular82.Update.Plan
open scoped Classical
open Finset
noncomputable section
variable {X Z V : Type} [Fintype X] [Fintype Z] {N B P : ℕ}
  (p : Plan N B P Z) (G : SimpleGraph V) (x : X → V)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def feasible (w : Fin N → Z → V) (s : Fin N) (A : Z → Fin N → ℤ) : Prop :=
  (∀ z, seen B G x w s z + count G (w s z) (w s) + ∑ j ∈ Ioi s, A z j = p.D s) ∧
  (∀ j ∈ Ioi s, ∑ z, A z j = p.table (p.realized G w) s j) ∧
  ∀ z, ∀ j ∈ Ioi s, |(A z j : ℝ) - p.μ| ≤ 4 * p.δ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def command (w : Fin N → Z → V) (s : Fin N) : Z → Fin N → ℤ :=
  Classical.epsilon (p.feasible G x w s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem command_eq {w w' : Fin N → Z → V} {s : Fin N}
    (h : ∀ i, i ≤ s → w i = w' i) :
    p.command G x w s = p.command G x w' s := by
  unfold command
  congr 1
  funext A
  have hrow : p.table (p.realized G w) s = p.table (p.realized G w') s :=
    funext (p.compatible G h)
  unfold feasible
  rw [hrow, seen_eq h, h _ le_rfl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def request (w : Fin N → Z → V) (s j : Fin N) (z : Z) : ℤ :=
  p.command G x w j z s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem request_eq {w w' : Fin N → Z → V} {s : Fin N}
    (h : ∀ i, i < s → w i = w' i) {j : Fin N} (hj : j ∈ prior B s) :
    p.request G x w s j = p.request G x w' s j := by
  funext z
  unfold request
  rw [p.command_eq G x (fun i hi => h i (hi.trans_lt (mem_prior.mp hj).2))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def accepted (r : X → ℤ) (w : Fin N → Z → V) (s : Fin N) : Prop :=
  (∀ i, count G (x i) (w s) = r i) ∧
  (∀ j ∈ prior B s, ∀ z, count G (w j z) (w s) = p.request G x w s j z) ∧
  Close p.K (seen B G x w s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem accepted_eq {w w' : Fin N → Z → V} {s : Fin N} {r : X → ℤ}
    (h : ∀ i, i ≤ s → w i = w' i) :
    p.accepted G x r w s ↔ p.accepted G x r w' s := by
  unfold accepted
  rw [seen_eq h, h _ le_rfl]
  suffices (∀ j ∈ prior B s, ∀ z, count G (w j z) (w' s) = p.request G x w s j z) ↔
      (∀ j ∈ prior B s, ∀ z, count G (w' j z) (w' s) = p.request G x w' s j z) by
    rw [this]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [p.request_eq G x (fun i hi => h i hi.le) hj, h _ (mem_prior.mp hj).2.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ready (r : Fin N → X → ℤ) (w : Fin N → Z → V) (t : ℕ) : Prop :=
  ∀ s : Fin N, s.val < t → p.Done G x r w (p.command G x w) s
variable [Nonempty Z] {p G x}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ready.bound {r : Fin N → X → ℤ} {w : Fin N → Z → V} {s : Fin N}
    (h : p.ready G x r w s.val) :
    ∀ j ∈ prior B s, ∀ z, |(p.request G x w s j z : ℝ) - p.μ| ≤ 4 * p.δ := by
  intro j hj z
  obtain ⟨hj',hjs⟩ := mem_prior.mp hj
  exact ((h j hjs).bulk hj').2.2 z s (mem_Ioi.mpr hjs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ready.advance {r : Fin N → X → ℤ} {w w' : Fin N → Z → V} {s : Fin N}
    (h : p.ready G x r w s.val) (hb : ∑ i, r s i = p.base s)
    (hw : ∀ i, i < s → w i = w' i) (hs : p.accepted G x (r s) w' s) :
    p.ready G x r w' (s.val+1) := by
  have old : ∀ j, j < s → p.Done G x r w' (p.command G x w') j := by
    intro j hj
    exact (h j hj).keep (fun i hi => hw i (hi.trans_lt hj))
      (fun i hi => p.command_eq G x (fun k hk => hw k ((hk.trans hi).trans_lt hj)))
  intro i hi
  have hil : i ≤ s := Nat.le_of_lt_succ hi
  rcases hil.eq_or_lt with rfl | hlt
  · obtain ⟨ho,hc,hv⟩ := hs
    have ht := total_of_counts hb ho hc old
    refine ⟨ho,hc,hv,ht,?_⟩
    intro hB
    have he : ∑ z, count G (w' i z) (w' i) = 2 * p.realized G w' ⟨i.val,hB⟩ :=
      internal_twice G (w' i)
    have hex : ∃ A, p.feasible G x w' i A :=
      p.bulk (p.realized_ok G w') i hB (seen B G x w' i)
        (fun z => count G (w' i z) (w' i)) hv (fun z => count_bounds _ _ _) ht he
    exact Classical.epsilon_spec hex
  · exact old i hlt
end
end Bounty.Regular82.Update.Plan
end SourceUpdateGuide
section SourceUpdateFinish
namespace Bounty.Regular82.Update
open scoped Classical
open Finset
noncomputable section
variable {X V Z T J : Type} [Fintype X] [Fintype Z] [Fintype J]
  {N B P g m E : ℕ} {c : T → Bool}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fronts (N B : ℕ) : Finset (Fin N) := univ.filter (fun i => i.val < B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fronts_tails (N B : ℕ) : fronts N B ∪ tails N B = univ := by
  ext i
  simp [fronts,tails]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated (N B : ℕ) : Disjoint (fronts N B) (tails N B) := by
  rw [disjoint_left]
  intro j hj hk
  exact (not_lt.mpr (mem_filter.mp hk).2) (mem_filter.mp hj).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev NonTail (X Z : Type) (N B : ℕ) := X ⊕ (↥(fronts N B) × Z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Tail (Z : Type) (N B : ℕ) := ↥(tails N B) × Z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def labels (B : ℕ) (x : X → V) (w : Fin N → Z → V) :
    NonTail X Z N B ⊕ Tail Z N B → V :=
  Sum.elim (Sum.elim x (fun i => w i.1.val i.2)) (fun j => w j.1.val j.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def marked (B N : ℕ) (Z : Type) (full : X → Bool) : NonTail X Z N B → Bool :=
  Sum.elim full (fun _ => false)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_labels (G : SimpleGraph V) (x : X → V) (w : Fin N → Z → V)
    (i : NonTail X Z N B ⊕ Tail Z N B) :
    Control.degree G (labels B x w) i = whole G x w (labels B x w i) := by
  let v := labels B x w i
  unfold Control.degree
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  change count G v x + (∑ j : ↥(fronts N B), count G v (w j.val)) +
    (∑ j : ↥(tails N B), count G v (w j.val)) = count G v x + ∑ j, count G v (w j)
  rw [sum_coe_sort (fronts N B) (fun j => count G v (w j)),
    sum_coe_sort (tails N B) (fun j => count G v (w j)), add_assoc, ← sum_union (separated _ _), fronts_tails]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Placed (G : SimpleGraph V) (x : X → V) (w : Fin N → Z → V)
    (B : ℕ) (bank : Control.Bank T J c g m E)
    (a : J × Control.Variant ↪ V) (full : X → Bool) : Prop where
  inj : Function.Injective (labels B x w)
  separate : ∀ i u, labels B x w i ≠ a u
  nontail : ∀ y u, G.Adj (labels B x w (.inl y)) (a u) ↔ marked B N Z full y = true
  tail : ∃ t : Tail Z N B ↪ T, Control.Balanced c t g ∧
    ∀ z u, G.Adj (labels B x w (.inr z)) (a u) ↔ bank.word (t z) u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Plan.finish [Fintype V] [Nonempty Z] (p : Plan N B P Z)
    (G : SimpleGraph V) (x : X → V) (r : Fin N → X → ℤ)
    (w : Fin N → Z → V) (A : Fin N → Z → Fin N → ℤ) (hdone : ∀ s, p.Done G x r w A s)
    (bank : Control.Bank T J c g m E) (a : J × Control.Variant ↪ V)
    (hg : ∀ u v, G.Adj (a u) (a v) ↔ bank.graph.Adj u v)
    (full : X → Bool) (D : ℤ) (hD : Even D)
    (hf : (∑ i, Control.iv (full i = true)) + m = D)
    (horig : ∀ i, count G (x i) x + (∑ j, r j i) +
      (if full i then 2 * (m : ℤ) else 0) = D)
    (hbulk : ∀ s : Fin N, s.val < B → p.D s = D)
    (htail : ∀ s : Fin N, B ≤ s.val → p.D s = D - m)
    (hE : p.K + (tails N B).card * (Fintype.card Z : ℝ) ≤ E)
    (h : Placed G x w B bank a full) {W : Set V}
    (hw : ∀ i, labels B x w i ∈ W) (haW : ∀ u, a u ∈ W) :
    ∃ S ⊆ W, Regular G S ∧ S.ncard = Fintype.card X + N * Fintype.card Z + 2 * m := by
  obtain ⟨ho,hb',ht'⟩ := p.degrees_of_done G x r w A hdone
  obtain ⟨t,ht,hz⟩ := h.tail
  have hp : (∑ y, Control.iv (marked B N Z full y = true)) + m = D := by
    rw [Fintype.sum_sum_type]
    have hz' : Control.iv (false = true) = 0 := by simp [Control.iv]
    simp only [marked, Sum.elim_inl, Sum.elim_inr, hz', sum_const_zero, add_zero]
    exact hf
  have hy : ∀ y, Control.degree G (labels B x w) (.inl y) +
      (if marked B N Z full y then 2 * (m : ℤ) else 0) = D := by
    rintro (i|⟨s,z⟩)
    · rw [degree_labels]
      change whole G x w (x i) + (if full i then 2 * (m : ℤ) else 0) = D
      rw [ho]
      exact horig i
    · have hs : s.val.val < B := (mem_filter.mp s.property).2
      rw [degree_labels]
      change whole G x w (w s.val z) + (if false = true then 2 * (m : ℤ) else 0) = D
      simp [hb' _ hs, hbulk _ hs]
  have hd : ∀ z, |Control.degree G (labels B x w) (.inr z) + m - D| ≤ E := by
    rintro ⟨s,z⟩
    have hs : B ≤ s.val.val := (mem_filter.mp s.property).2
    rw [degree_labels]
    change |whole G x w (w s.val z) + m - D| ≤ E
    have he := (ht' _ hs z).trans hE
    rw [htail _ hs, Int.cast_sub, Int.cast_natCast, abs_le] at he
    have he' : |(whole G x w (w s.val z) : ℝ) + m - D| ≤ E := by
      rw [abs_le]
      constructor <;> linarith
    exact_mod_cast he'
  obtain ⟨S,hsW,hS,hs⟩ := Control.finish_in G bank ⟨labels B x w,h.inj⟩ a h.separate hg
    t ht (marked B N Z full) h.nontail hz D hD hp hy hd hw haW
  have hc : (fronts N B).card + (tails N B).card = N := by
    rw [← card_union_of_disjoint (separated N B), fronts_tails, card_univ, Fintype.card_fin]
  refine ⟨S,hsW,hS,?_⟩
  rw [hs]
  simp only [NonTail, Tail, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe]
  rw [add_assoc (Fintype.card X), ← add_mul, hc]
end
end Bounty.Regular82.Update
end SourceUpdateFinish
section SourcePacketBalance
namespace Bounty.Regular82.Packet
open scoped Classical BigOperators
open Finset
noncomputable section
variable {ι : Type} [Fintype ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Binary (w : ι → ℝ) : Prop := ∀ j, w j = 0 ∨ w j = 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Realizes (β : ℝ) (P : (ι → ℝ) → Prop) : Prop :=
  ∀ (S : Finset ι) (b : ι → ℝ),
    β * Fintype.card ι ≤ S.card → β * Fintype.card ι ≤ (Fintype.card ι : ℝ) - S.card →
    ∃ w, P w ∧ Binary w ∧ ∑ j, w j = (S.card : ℝ) ∧
      ∑ j, b j * ((if j ∈ S then 1 else 0) - w j) ≤ β / 2 * ∑ j, |b j|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem topSet (a : ι → ℝ) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    ∃ S : Finset ι, S.card = k ∧ ∀ j ∈ S, ∀ l ∉ S, a l ≤ a j := by
  obtain ⟨S, hS, hmax⟩ := exists_max_image (powersetCard k univ) (fun R => ∑ j ∈ R, a j)
    (powersetCard_nonempty.mpr (by simpa using hk))
  have hcard := (mem_powersetCard.mp hS).2
  refine ⟨S, hcard, ?_⟩
  intro j hj l hl
  have hn : l ∉ S.erase j := fun h => hl (mem_of_mem_erase h)
  have hmem : insert l (S.erase j) ∈ powersetCard k univ := by
    rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    rw [card_insert_of_notMem hn, card_erase_add_one hj, hcard]
  have hb := hmax _ hmem
  rw [sum_insert hn] at hb
  linarith [add_sum_erase S a hj]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem topCut (a : ι → ℝ) (S : Finset ι) (h : ∀ j ∈ S, ∀ l ∉ S, a l ≤ a j) :
    ∃ c : ℝ, (∀ j ∈ S, c ≤ a j) ∧ ∀ j ∉ S, a j ≤ c := by
  by_cases hs : S.Nonempty
  · obtain ⟨j, hj, hm⟩ := S.exists_min_image a hs
    exact ⟨a j, hm, h j hj⟩
  · by_cases hu : (univ : Finset ι).Nonempty
    · obtain ⟨j, _, hm⟩ := exists_max_image univ a hu
      exact ⟨a j, fun l hl => (hs ⟨l, hl⟩).elim, fun l _ => hm l (mem_univ _)⟩
    · exact ⟨0, fun j hj => (hs ⟨j, hj⟩).elim, fun j _ => (hu ⟨j, mem_univ _⟩).elim⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centeredL1 (a : ι → ℝ) (ha : ∑ j, a j = 0) (c : ℝ) :
    ∑ j, |a j| ≤ 2 * ∑ j, |a j - c| := by
  have h := abs_sum_le_sum_abs (fun j => a j - c) univ
  rw [sum_sub_distrib, ha, zero_sub, abs_neg, sum_const, nsmul_eq_mul, abs_mul,
      Nat.abs_cast] at h
  calc
    _ ≤ ∑ j, (|a j - c| + |c|) := sum_le_sum fun j _ => by
      simpa using abs_add_le (a j - c) c
    _ ≤ _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]; linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def energy (a : ι → ℝ) : ℝ := ∑ j, (a j) ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem energy_nonneg (a : ι → ℝ) : 0 ≤ energy a := sum_nonneg fun _ _ => sq_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem energy_le_l1 (a : ι → ℝ) : Real.sqrt (energy a) ≤ ∑ j, |a j| := by
  refine Real.sqrt_le_iff.mpr ⟨sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  rw [sq, sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun l => |a l|)
    (fun _ _ => abs_nonneg _) hj) (abs_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem directional {β : ℝ} (hβ : 0 < β) {P : (ι → ℝ) → Prop} (hp : Realizes β P)
    (t a : ι → ℝ) (u : ℤ) (ht : ∀ j, β ≤ t j ∧ t j ≤ 1 - β) (hu : ∑ j, t j = u)
    (ha : ∑ j, a j = 0) :
    ∃ w, P w ∧ Binary w ∧ ∑ j, w j = u ∧
      β / 4 * Real.sqrt (energy a) ≤ ∑ j, a j * (w j - t j) := by
  have hlo : β * Fintype.card ι ≤ (u : ℝ) := by
    have h := sum_le_sum (s := univ) fun j _ => (ht j).1
    simpa [sum_const, mul_comm, hu] using h
  have hhi : β * Fintype.card ι ≤ (Fintype.card ι : ℝ) - u := by
    have h := sum_le_sum (s := univ) fun j _ => (ht j).2
    rw [hu, sum_const, card_univ, nsmul_eq_mul] at h
    linarith
  have hpos : 0 ≤ β * Fintype.card ι := by positivity
  have hz : 0 ≤ u := by exact_mod_cast hpos.trans hlo
  have hle : u ≤ (Fintype.card ι : ℤ) := by
    exact_mod_cast (show (u : ℝ) ≤ Fintype.card ι by linarith)
  obtain ⟨S, hs, hs'⟩ := topSet a u.toNat (by omega)
  obtain ⟨c, hmin, hmax⟩ := topCut a S hs'
  have he : (S.card : ℝ) = u := by exact_mod_cast (show (S.card : ℤ) = u by omega)
  obtain ⟨w, hw, hb, hsum, hcost⟩ := hp S (fun j => a j - c)
    (by rwa [he]) (by rwa [he])
  rw [he] at hsum
  refine ⟨w, hw, hb, hsum, ?_⟩
  have hopt : β * ∑ j, |a j - c| ≤
      ∑ j, (a j - c) * ((if j ∈ S then 1 else 0) - t j) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    by_cases hj : j ∈ S
    · have h := sub_nonneg.mpr (hmin j hj)
      rw [ite_eq_left hj, abs_of_nonneg h, mul_comm β]
      exact mul_le_mul_of_nonneg_left (by linarith [(ht j).2]) h
    · have h := sub_nonpos.mpr (hmax j hj)
      rw [ite_eq_right hj, abs_of_nonpos h]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (ht j).1)]
  have heq : ∑ j, (a j - c) * (w j - t j) = ∑ j, a j * (w j - t j) := by
    simp_rw [sub_mul]
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib w t, hsum, hu]
    ring
  have hsub := sub_le_sub hopt hcost
  rw [← sum_sub_distrib] at hsub
  have hr := (energy_le_l1 a).trans (centeredL1 a ha c)
  rw [← heq]
  calc
    _ ≤ β * ∑ j, |a j - c| - β / 2 * ∑ j, |a j - c| := by
      nlinarith [mul_le_mul_of_nonneg_left hr hβ.le]
    _ ≤ _ := hsub.trans (le_of_eq (sum_congr rfl fun j _ => by ring))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def budget (ι : Type) [Fintype ι] (β : ℝ) : ℝ :=
  2 * Fintype.card ι / β + Real.sqrt (Fintype.card ι)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem advance {β : ℝ} (hβ : 0 < β) {P : (ι → ℝ) → Prop} (hp : Realizes β P)
    (t e : ι → ℝ) (u : ℤ) (ht : ∀ j, β ≤ t j ∧ t j ≤ 1 - β) (hu : ∑ j, t j = u)
    (he : ∑ j, e j = 0) (hb : energy e ≤ budget ι β ^ 2) :
    ∃ w, P w ∧ Binary w ∧ ∑ j, w j = u ∧
      energy (fun j => e j + (w j - t j)) ≤ budget ι β ^ 2 := by
  obtain ⟨w, hw, hw', hsum, hgain⟩ :=
    directional hβ hp t (fun j => -e j) u ht hu (by rw [sum_neg_distrib, he, neg_zero])
  refine ⟨w, hw, hw', hsum, ?_⟩
  have hneg : energy (fun j => -e j) = energy e := by simp [energy]
  rw [hneg] at hgain
  let H := (Fintype.card ι : ℝ)
  have hH : 0 ≤ H := by positivity
  have hstep : energy (fun j => e j + (w j - t j)) ≤
      energy e - β / 2 * Real.sqrt (energy e) + H := by
    have hsum1 : H = ∑ _ : ι, (1 : ℝ) := by simp [H]
    calc
      _ ≤ energy e - 2 * ∑ j, (-e j) * (w j - t j) + H := by
        unfold energy
        rw [hsum1, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        apply sum_le_sum
        intro j _
        have hcoord : |w j - t j| ≤ 1 := by
          rcases hw' j with h|h <;> rw [h, abs_le] <;> constructor <;>
            linarith [(ht j).1, (ht j).2]
        nlinarith [sq_le_sq.mpr (hcoord.trans_eq (abs_of_pos one_pos).symm)]
      _ ≤ _ := by linarith
  by_cases hbig : 2 * H / β ≤ Real.sqrt (energy e)
  · nlinarith [(div_le_iff₀ hβ).mp hbig]
  · have hsmall := (sq_le_sq₀ (Real.sqrt_nonneg (energy e))
      (show 0 ≤ 2 * H / β by positivity)).mpr (le_of_not_ge hbig)
    rw [Real.sq_sqrt (energy_nonneg e)] at hsmall
    change _ ≤ (2 * H / β + Real.sqrt H)^2
    nlinarith [mul_nonneg (show 0 ≤ 2 * H / β by positivity) (Real.sqrt_nonneg H),
      Real.sq_sqrt hH, mul_nonneg hβ.le (Real.sqrt_nonneg (energy e))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem online {n : ℕ} {β : ℝ} (hβ : 0 < β) (t : Fin n → ι → ℝ) (u : Fin n → ℤ)
    (ht : ∀ i j, β ≤ t i j ∧ t i j ≤ 1 - β) (hu : ∀ i, ∑ j, t i j = u i)
    (ok : ℕ → (Fin n → ι → ℝ) → Prop) (hi : ok 0 0)
    (step : ∀ (i : Fin n) w, ok i.val w →
      Realizes β (fun z => ok (i.val + 1) (Function.update w i z))) :
    ∃ w, ok n w ∧ (∀ i, Binary (w i) ∧ ∑ j, w i j = u i) ∧
      ∀ j, |∑ i, (w i j - t i j)| ≤ 2 * Fintype.card ι / β + Real.sqrt (Fintype.card ι) := by
  let A (k : ℕ) := univ.filter (fun i : Fin n => i.val < k)
  let err (w : Fin n → ι → ℝ) (k : ℕ) := fun j => ∑ i ∈ A k, (w i j - t i j)
  have h : ∀ k ≤ n, ∃ w, ok k w ∧
      (∀ i ∈ A k, Binary (w i) ∧ ∑ j, w i j = u i) ∧ energy (err w k) ≤ budget ι β ^ 2 := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨0, hi, ?_, ?_⟩
      · simp [A]
      · simpa [energy, err, A] using sq_nonneg (budget ι β)
    | succ k ih =>
      obtain ⟨w, hw, hsum, hb⟩ := ih (by omega)
      let i : Fin n := ⟨k, hk⟩
      have hzero : ∑ j, err w k j = 0 := by
        unfold err
        rw [sum_comm]
        exact sum_eq_zero fun l hl => by rw [sum_sub_distrib, (hsum l hl).2, hu, sub_self]
      obtain ⟨z, hz, hz', hsz, hbz⟩ :=
        advance hβ (step i w hw) (t i) (err w k) (u i) (ht i) (hu i) hzero hb
      have hA : A (k+1) = insert i (A k) := by
        ext l
        simp [A, Fin.ext_iff, i]
        omega
      have hn : i ∉ A k := by simp [A, i]
      refine ⟨Function.update w i z, hz, ?_, ?_⟩
      · rw [hA]
        intro l hl
        rcases mem_insert.mp hl with rfl | hl
        · rw [Function.update_self]
          exact ⟨hz', hsz⟩
        · rw [Function.update_of_ne (show l ≠ i from fun h => hn (h ▸ hl))]
          exact hsum l hl
      · have he : err (Function.update w i z) (k+1) = fun j => err w k j + (z j - t i j) := by
          funext j
          unfold err
          rw [hA, sum_insert hn, Function.update_self, add_comm]
          congr 1
          exact sum_congr rfl fun l hl => by
            rw [Function.update_of_ne (show l ≠ i from fun h => hn (h ▸ hl))]
        rwa [he]
  obtain ⟨w, hw, hsum, hb⟩ := h n le_rfl
  have hA : A n = univ := by ext i; simp [A, i.isLt]
  rw [hA] at hsum
  refine ⟨w, hw, fun i => hsum i (mem_univ i), ?_⟩
  intro j
  have he : (err w n j)^2 ≤ energy (err w n) :=
    single_le_sum (f := fun l => (err w n l)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  have hp : 0 ≤ budget ι β := by unfold budget; positivity
  have hr := (sq_le_sq₀ (abs_nonneg _) hp).mp ((sq_abs _).le.trans (he.trans hb))
  simpa [err, hA, budget] using hr
end
end Bounty.Regular82.Packet
end SourcePacketBalance
