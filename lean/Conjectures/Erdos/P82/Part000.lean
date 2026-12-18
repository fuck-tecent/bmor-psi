import Mathlib

/-
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
Definitions copied from FormalConjectures/ErdosProblems/82.lean at
7d1a8c9912747679d0093f6d1216420c33ee5ffa.
https://raw.githubusercontent.com/google-deepmind/formal-conjectures/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/82.lean
-/

open SimpleGraph Filter
namespace Erdos82
variable {V : Type*} [Fintype V]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IsRegularInduced {G : SimpleGraph V} (S : Subgraph G) : Prop :=
  open scoped Classical in
  S.IsInduced ∧ ∃ k, (S.coe).IsRegularOfDegree k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def F (n : ℕ) : ℕ :=
  sSup {k | ∀ (G : SimpleGraph (Fin n)), ∃ S : Subgraph G,
    IsRegularInduced S ∧ k ≤ S.verts.ncard}

end Erdos82

section SourceTransfer
namespace Bounty
open SimpleGraph Filter
open scoped Classical
noncomputable section
namespace Regular82
variable {V : Type*} [Fintype V] {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def degIn (G : SimpleGraph V) (S : Set V) (x : V) : ℕ :=
  {y | y ∈ S ∧ G.Adj x y}.ncard
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Regular (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ d : ℕ, ∀ v ∈ S, degIn G S v = d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_eq (G : SimpleGraph V) (T : G.Subgraph) (hi : T.IsInduced) (v : T.verts) :
    T.coe.degree v = degIn G T.verts v.val := by
  unfold degIn
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun w _ => w.val)
  · intro w hw
    have hadj : T.coe.Adj v w := by simpa using hw
    exact ⟨w.property, T.adj_sub hadj⟩
  · exact fun a b _ _ hab => Subtype.ext hab
  · rintro y ⟨hy, hxy⟩
    refine ⟨⟨y, hy⟩, ?_, rfl⟩
    have hadj : T.coe.Adj v ⟨y, hy⟩ := hi v.property hy hxy
    simpa using hadj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem toSubgraph (G : SimpleGraph V) (S : Set V) (h : Regular G S) :
    ∃ T : G.Subgraph, Erdos82.IsRegularInduced T ∧ T.verts = S := by
  let T := (⊤ : G.Subgraph).induce S
  have hi : T.IsInduced := by
    intro v hv w hw h
    exact ⟨hv, hw, h⟩
  obtain ⟨d, hd⟩ := h
  refine ⟨T, ⟨hi, d, ?_⟩, rfl⟩
  intro v
  exact (degree_eq G T hi v).trans (hd v v.property)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ofSubgraph (G : SimpleGraph V) (T : G.Subgraph) (h : Erdos82.IsRegularInduced T) :
    Regular G T.verts := by
  obtain ⟨hi, d, hd⟩ := h
  exact ⟨d, fun v hv => (degree_eq G T hi ⟨v,hv⟩).symm.trans (hd ⟨v,hv⟩)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def guarantees (n : ℕ) : Set ℕ :=
  {k | ∀ (G : SimpleGraph (Fin n)), ∃ T : G.Subgraph,
      Erdos82.IsRegularInduced T ∧ k ≤ T.verts.ncard}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero_mem (n : ℕ) : 0 ∈ guarantees n := by
  intro G
  obtain ⟨T, hT, _⟩ := toSubgraph G ∅ ⟨0, by simp⟩
  exact ⟨T, hT, Nat.zero_le _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded (n : ℕ) : BddAbove (guarantees n) := by
  refine ⟨n, ?_⟩
  intro k hk
  obtain ⟨T, _, h⟩ := hk ⊥
  exact h.trans (by simpa using T.verts.ncard_le_card)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem attains (G : SimpleGraph (Fin n)) :
    ∃ S : Set (Fin n), Regular G S ∧ Erdos82.F n ≤ S.ncard := by
  obtain ⟨T, hT, h⟩ := Nat.sSup_mem (zero_mem n |> Set.nonempty_of_mem) (bounded n) G
  exact ⟨T.verts, ofSubgraph G T hT, h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem guarantee_iff (k : ℕ) : k ≤ Erdos82.F n ↔
    ∀ G : SimpleGraph (Fin n), ∃ S : Set (Fin n), Regular G S ∧ k ≤ S.ncard := by
  constructor
  · intro hk G
    obtain ⟨S, hS, hs⟩ := attains G
    exact ⟨S, hS, hk.trans hs⟩
  · intro h
    apply le_csSup (bounded n)
    intro G
    obtain ⟨S, hS, hs⟩ := h G
    obtain ⟨T, ht, he⟩ := toSubgraph G S hS
    exact ⟨T, ht, he.symm ▸ hs⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Bad (C : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Set (Fin n), Regular G S → (S.ncard : ℝ) ≤ C * Real.log n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bad_iff (C : ℝ) (n : ℕ) :
    (∃ G : SimpleGraph (Fin n), Bad C G) ↔ (Erdos82.F n : ℝ) ≤ C * Real.log n := by
  constructor
  · rintro ⟨G,h⟩
    obtain ⟨S,hs,hk⟩ := attains G
    exact le_trans (by exact_mod_cast hk) (h S hs)
  · intro hf
    by_contra! h
    have he : Erdos82.F n + 1 ≤ Erdos82.F n := by
      apply (guarantee_iff _).mpr
      intro G
      have hh := h G
      unfold Bad at hh
      push Not at hh
      obtain ⟨S,hs,hk⟩ := hh
      refine ⟨S, hs, Nat.succ_le_of_lt ?_⟩
      exact_mod_cast lt_of_le_of_lt hf hk
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Exclusion : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop, ¬ ∃ G : SimpleGraph (Fin n), Bad C G
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exact_limit :
    Tendsto (fun n : ℕ => (Erdos82.F n : ℝ) / Real.log n) atTop atTop ↔ Exclusion := by
  constructor
  · intro h C _
    filter_upwards [h.eventually (eventually_gt_atTop C), eventually_gt_atTop (1 : ℕ)]
      with n hn h1
    have hl := Real.log_pos (show 1 < (n : ℝ) by exact_mod_cast h1)
    exact fun hbad => (not_lt_of_ge ((bad_iff C n).mp hbad)) ((lt_div_iff₀ hl).mp hn)
  · intro h
    apply tendsto_atTop.2
    intro C
    filter_upwards [h (max C 1) (by positivity), eventually_gt_atTop (1 : ℕ)] with n hn h1
    have hl := Real.log_pos (show 1 < (n : ℝ) by exact_mod_cast h1)
    exact le_trans (le_max_left C 1) ((lt_div_iff₀ hl).mpr
      (lt_of_not_ge (mt (bad_iff _ _).mpr hn))).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem from_exclusion (h : Exclusion) : (Filter.Tendsto (fun n : ℕ => (Erdos82.F n : ℝ) / Real.log n) Filter.atTop Filter.atTop) :=
  exact_limit.mpr h
end Regular82
end
end Bounty
end SourceTransfer
section SourceAssembly
namespace Bounty.Regular82.Assembly
open Finset
open scoped Classical
noncomputable section
variable {V X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def edge (G : SimpleGraph V) (v w : V) : ℤ := if G.Adj v w then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem edge_symm (G : SimpleGraph V) (v w : V) : edge G v w = edge G w v := by
  unfold edge
  have h : G.Adj v w ↔ G.Adj w v := ⟨fun h => h.symm, fun h => h.symm⟩
  simp only [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_range (G : SimpleGraph V) (v : V) (x : X → V) (hx : Function.Injective x) :
    (degIn G (Set.range x) v : ℤ) = ∑ i, edge G v (x i) := by
  unfold edge
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  unfold degIn
  rw [← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun i _ => x i)
  · intro i hi
    exact ⟨Set.mem_range_self i, (mem_filter.mp hi).2⟩
  · exact fun a b _ _ hab => hx hab
  · rintro v ⟨⟨i, rfl⟩, hv⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def join (x : X → V) (y : Y → V) := Sum.elim x y
omit [Fintype X] [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joined {x : X → V} {y : Y → V} (hx : Function.Injective x)
    (hy : Function.Injective y) (h : ∀ i j, x i ≠ y j) :
    Function.Injective (join x y) := by
  rintro (a|a) (b|b) hab
  · exact congrArg Sum.inl (hx hab)
  · exact (h a b hab).elim
  · exact (h b a hab.symm).elim
  · exact congrArg Sum.inr (hy hab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def total (G : SimpleGraph V) (x : X → V) (v : V) : ℤ := ∑ i, edge G v (x i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_join (G : SimpleGraph V) (x : X → V) (y : Y → V) (v : V) :
    total G (join x y) v = total G x v + total G y v := by
  unfold total
  rw [Fintype.sum_sum_type]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem order_range (x : X → V) (hx : Function.Injective x) :
    (Set.range x).ncard = Fintype.card X := by
  simpa using Set.ncard_image_of_injective (Set.univ : Set X) hx
omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem handshaking (G : SimpleGraph V) (x : X → V) (s : Finset X) :
    Even (∑ i ∈ s, ∑ j ∈ s, edge G (x i) (x j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have eaa : edge G (x a) (x a) = 0 := by simp [edge]
    simp_rw [sum_insert ha]
    rw [eaa, zero_add, sum_add_distrib]
    have hsym : (∑ i ∈ s, edge G (x i) (x a)) = ∑ i ∈ s, edge G (x a) (x i) :=
      sum_congr rfl fun i _ => edge_symm G _ _
    rw [hsym, ← add_assoc]
    exact (Even.add_self _).add ih
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_parity (G : SimpleGraph V) (x : X → V) (y : Y → V) (d : ℤ)
    (hd : Even d) (ho : ∀ i, total G (join x y) (x i) = d) :
    Even (∑ j, (d - total G (join x y) (y j))) := by
  have h : Even (∑ i, total G (join x y) (join x y i)) :=
    handshaking G (join x y) univ
  rw [Fintype.sum_sum_type] at h
  change Even ((∑ i, total G (join x y) (x i)) + ∑ j, total G (join x y) (y j)) at h
  simp_rw [ho] at h
  rw [sum_sub_distrib]
  have he (A : Type) [Fintype A] : Even (∑ _ : A, d) := by
    obtain ⟨w,hw⟩ := hd
    exact ⟨∑ _ : A, w, by simp only [hw, sum_add_distrib]⟩
  have he' := h.sub (he X)
  rw [add_sub_cancel_left] at he'
  exact (he Y).sub he'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem assemble (G : SimpleGraph V) (x : X → V) (y : Y → V) (z : Z → V)
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z)
    (hxy : ∀ i j, x i ≠ y j) (hxz : ∀ i k, x i ≠ z k) (hyz : ∀ j k, y j ≠ z k)
    (d M : ℕ)
    (ho : ∀ i, total G (join x y) (x i) = d)
    (hob : ∀ i, total G z (x i) = M)
    (hs : ∀ j, total G z (y j) = M + ((d : ℤ) - total G (join x y) (y j)))
    (hb : ∀ k, total G (join x y) (z k) + total G z (z k) = (d : ℤ) + M) :
    Regular G (Set.range (join (join x y) z)) ∧
    (Set.range (join (join x y) z)).ncard =
      Fintype.card X + Fintype.card Y + Fintype.card Z := by
  have hi := joined (joined hx hy hxy) hz (by rintro (i|j) k; exact hxz i k; exact hyz j k)
  refine ⟨⟨d + M, ?_⟩, by rw [order_range _ hi, Fintype.card_sum, Fintype.card_sum]⟩
  rintro v ⟨i,rfl⟩
  apply (Int.ofNat_inj).mp
  rw [degree_range _ _ _ hi, Int.natCast_add]
  change total G (join (join x y) z) _ = _
  rw [total_join]
  rcases i with (i | j) | k
  · exact congrArg₂ (· + ·) (ho i) (hob i)
  · change total G (join x y) (y j) + total G z (y j) = _
    rw [hs]
    ring
  · exact hb k
end
end Bounty.Regular82.Assembly
end SourceAssembly
section SourceBankData
namespace Bounty.Regular82.Bank
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Word (q : ℕ) := Bool → Fin q → Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Step := Option Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Layout := Fin 3 × Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev State := Layout × Step × Step × Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Pair (S : Type) := S × Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Vertex (S : Type) := S × State × Bool
variable {S X Y : Type} {q m : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bit (s : Bool) : ℤ := s.toNat
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def side (s u : Bool) : ℤ := if s = u then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sgn (s : Bool) : ℤ := if s then 1 else -1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def step : Step → ℤ
  | none => 0
  | some s => sgn s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem state_card : Fintype.card State = 108 := by
  norm_num [State, Step, Layout, Fintype.card_prod, Fintype.card_option]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit_bounds (s : Bool) : 0 ≤ bit s ∧ bit s ≤ 1 := by cases s <;> decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem side_bounds (s u : Bool) : 0 ≤ side s u ∧ side s u ≤ 1 := by
  unfold side
  split <;> decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem step_bounds (x : Step) : |step x| ≤ 1 := by
  rcases x with _ | (_ | _) <;> decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem realize_step (z : ℤ) (hz : |z| ≤ 1) : ∃ x : Step, step x = z := by
  rw [abs_le] at hz
  rcases show z = -1 ∨ z = 0 ∨ z = 1 by omega with rfl | rfl | rfl
  · exact ⟨some false, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some true, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem step_sum (S : Type) [Fintype S] (z : ℤ) (hz : |z| ≤ Fintype.card S) :
    ∃ f : S → Step, ∑ i, step (f i) = z := by
  obtain ⟨T, -, ht⟩ := exists_subset_card_eq (s := (univ : Finset S))
    (n := z.natAbs) (by
      rw [card_univ]
      rw [← Int.natCast_natAbs] at hz
      exact_mod_cast hz)
  let s := decide (0 ≤ z)
  have he (i : S) : step (if i ∈ T then some s else none) =
      if i ∈ T then sgn s else 0 := by split <;> rfl
  refine ⟨fun i => if i ∈ T then some s else none, ?_⟩
  simp only [he, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, ht, nsmul_eq_mul,
    Int.natCast_natAbs]
  by_cases h : 0 ≤ z
  · simp [sgn, s, h, abs_of_nonneg]
  · simp [sgn, s, h, abs_of_neg (not_le.mp h)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lift (f : S → State) (p : Pair S) : Vertex S := (p.1, f p.1, p.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lift_injective (f : S → State) : Function.Injective (lift f) := by
  rintro ⟨s, a⟩ ⟨t, b⟩ h
  simp [lift] at h
  exact Prod.ext h.1 h.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Binary (z : ℤ) : Prop := 0 ≤ z ∧ z ≤ 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Design (q : ℕ) (S : Type) where
  edge : Vertex S → Vertex S → ℤ
  hit : Word q → Vertex S → ℤ
  edge_binary : ∀ v w, Binary (edge v w)
  hit_binary : ∀ a v, Binary (hit a v)
  symm : ∀ v w, edge v w = edge w v
  loopless : ∀ v, edge v v = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def delta (w : Word q) (j : Fin q) : ℤ := bit (w true j) - bit (w false j)
variable [Fintype X] [Fintype Y] [Fintype S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def count (f : X → Bool) (s : Bool) : ℤ := ∑ x, side (f x) s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_total (f : X → Bool) :
    count f true + count f false = Fintype.card X := by
  rw [count, count, ← sum_add_distrib]
  have h (s : Bool) : side s true + side s false = 1 := by cases s <;> decide
  simp [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_correct (S : Type) [Fintype S] (s : Bool) :
    ∑ p : Pair S, side s p.2 = Fintype.card S := by
  rw [Fintype.sum_prod_type]
  cases s <;> simp [side]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Rounded (w : Y → Word q) (m : ℕ) (R : ℝ) : Prop :=
  ∀ z : Y → ℤ, (∑ y, (z y : ℝ)^2) ≤ R^2 →
    ∃ c : Fin q → ℤ, (∀ j, |c j| ≤ m) ∧ ∀ y, ∑ j, delta (w y) j * c j = z y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Centered (z : Y → ℤ) (R : ℝ) : Prop :=
  let μ := (∑ y, (z y : ℝ)) / (Fintype.card Y : ℝ)
  |μ| ≤ 4 * (Fintype.card Y : ℝ) ∧ (∑ y, ((z y : ℝ) - μ)^2) ≤ (R / 2)^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Balanced (w : Y → Word q) (U : ℤ) : Prop :=
  ∀ s j, ((∑ y, bit (w y s j)) - (Fintype.card Y : ℤ) / 2)^2 ≤ U
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Correct (D : Design q S) (f : S → State) (o : X → Bool) (w : Y → Word q)
    (z : Y → ℤ) (d : ℤ) : Prop :=
  (∀ y, ∑ p : Pair S, D.hit (w y) (lift f p) = Fintype.card S + z y) ∧
  ∀ p : Pair S, count o p.2 + (∑ y, D.hit (w y) (lift f p)) +
      (∑ p' : Pair S, D.edge (lift f p) (lift f p')) = d + Fintype.card S
end
end Bounty.Regular82.Bank
end SourceBankData
section SourcePoolDefs
namespace Bounty.Regular82.Pool
open Function Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def adj (G : SimpleGraph V) (x y : V) : ZMod 2 :=
  if G.Adj x y then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sign (A : V → V → ZMod 2) (x y : V) : ℝ :=
  if A x y = 0 then 1 else -1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def actualSign (G : SimpleGraph V) := sign (adj G)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def RankLE (S T : Set V) (A : V → V → ZMod 2) (r : ℝ) : Prop :=
  ∃ d : ℕ, (d : ℝ) ≤ r ∧ ∃ f g : V → Fin d → ZMod 2,
    ∀ x ∈ S, ∀ y ∈ T, A x y = ∑ k, f x k * g y k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def NormLE (S T : Set V) (K : V → V → ℝ) (ε : ℝ) : Prop :=
  ∀ f g : V → ℝ,
    |∑ x ∈ S.toFinset, ∑ y ∈ T.toFinset, f x * K x y * g y| ≤
      ε * Real.sqrt (S.ncard * (T.ncard : ℝ)) *
        Real.sqrt (∑ x ∈ S.toFinset, (f x)^2) * Real.sqrt (∑ y ∈ T.toFinset, (g y)^2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def error (G : SimpleGraph V) (A : V → V → ZMod 2) (x y : V) : ℝ :=
  if adj G x y = A x y then 0 else 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def MeanLE (G : SimpleGraph V) (S T : Set V) (A : V → V → ZMod 2) (δ : ℝ) : Prop :=
  (∑ x ∈ S.toFinset, ∑ y ∈ T.toFinset, error G A x y) ≤ δ * S.ncard * T.ncard
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def RowLE (G : SimpleGraph V) (S T : Set V) (A : V → V → ZMod 2) (δ : ℝ) : Prop :=
  ∀ x ∈ S, (∑ y ∈ T.toFinset, error G A x y) ≤ δ * T.ncard
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ColLE (G : SimpleGraph V) (S T : Set V) (A : V → V → ZMod 2) (δ : ℝ) : Prop :=
  ∀ y ∈ T, (∑ x ∈ S.toFinset, error G A x y) ≤ δ * S.ncard
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Crossing (G : SimpleGraph V) (S T : Set V) (r ε δ : ℝ) : Prop :=
  ∃ A : V → V → ZMod 2,
    RankLE S T A r ∧ NormLE S T (sign A) ε ∧ RowLE G S T A δ ∧ ColLE G S T A δ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Family (R : Set V) (m : ℕ) (s : ℝ) (P : Set V → Set V → Prop) : Prop :=
  ∃ Q : Fin m → Set V, (∀ i, Q i ⊆ R) ∧ (∀ i, s ≤ ((Q i).ncard : ℝ)) ∧
    Pairwise (Disjoint on Q) ∧ ∀ i j, i < j → P (Q i) (Q j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Four (G : SimpleGraph V) (R : Set V) (s r ε δ : ℝ) : Prop :=
  Family R 4 s (fun S T => Crossing G S T r ε δ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Ordinary (G : SimpleGraph V) (R : Set V) (m : ℕ) (s ε : ℝ) : Prop :=
  Family R m s (fun S T => NormLE S T (actualSign G) ε)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Conclusion (G : SimpleGraph V) (R : Set V) (σ D ξ M B density : ℝ) : Prop where
  four : Four G R ((R.ncard : ℝ) ^ (1 - σ / 1024)) (D * log R.ncard)
    (exp (-ξ * log R.ncard)) (exp (-((log (log R.ncard)) ^ M)))
  ordinary : ∀ S ⊆ R, (R.ncard : ℝ) ^ (1 - σ / 32) ≤ (S.ncard : ℝ) →
    Ordinary G S ⌈(log (log R.ncard)) ^ B⌉₊ (density * S.ncard)
      (exp (-((log (log R.ncard)) ^ M)))
end
end Bounty.Regular82.Pool
end SourcePoolDefs
section SourceRichDefs
namespace Bounty.Regular82.Rich
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IsRich (G : SimpleGraph V) (R : Set V) (ρ σ : ℝ) : Prop :=
  ∀ S ⊆ R, (R.ncard : ℝ) ^ (1 - σ) ≤ (S.ncard : ℝ) →
    ({x | x ∈ R ∧ ((degIn G S x : ℝ) < ρ * S.ncard ∨
      (S.ncard : ℝ) - degIn G S x < ρ * S.ncard)}.ncard : ℝ) ≤
      (R.ncard : ℝ) ^ (1 / 8 : ℝ)
end
end Bounty.Regular82.Rich
end SourceRichDefs
section SourcePoolStatement
namespace Bounty.Regular82.Pool
open Real Filter
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Rich5 (G : SimpleGraph V) (R : Set V) (ρ σ : ℝ) : Prop :=
  ∀ S ⊆ R, (R.ncard : ℝ) ^ (1 - σ) ≤ (S.ncard : ℝ) →
    ({x | x ∈ R ∧ ((degIn G S x : ℝ) < ρ * S.ncard ∨
      (S.ncard : ℝ) - degIn G S x < ρ * S.ncard)}.ncard : ℝ) ≤
      (R.ncard : ℝ) ^ (1 / 5 : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def RefSplit (G : SimpleGraph V) (W : Set V) (s t r δ : ℝ) : Prop :=
  ∃ S T : Set V, S ⊆ W ∧ T ⊆ W ∧ s ≤ (S.ncard : ℝ) ∧ t ≤ (T.ncard : ℝ) ∧
    ∃ A : V → V → ZMod 2, RankLE S T A r ∧ MeanLE G S T A δ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def SplitLemma : Prop :=
  ∀ ρ σ A M : ℝ, 0 < ρ → ρ < 1/4 → 0 < σ → σ < 1/4 → 0 < A → 0 < M →
  ∀ τ : ℕ → ℝ, ((∃ t : ℝ, 0 < t ∧ t ≤ σ ∧ ∀ n, τ n = t) ∨
    (∃ b : ℝ, 0 < b ∧ ∀ n, τ n = (log (log n)) ^ (-b))) →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (W : Set V), W.ncard = n →
    Rich5 G W ρ σ →
      (∃ S ⊆ W, Regular G S ∧ ⌈A * log n⌉₊ ≤ S.ncard) ∨
      RefSplit G W ((n : ℝ) ^ (1 - τ n / 64)) ((n : ℝ) ^ (1 - τ n / 16))
        (C * (1 + log (1 / τ n)) * log n) (exp (-((log (log n)) ^ M)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PoolLemma : Prop :=
  ∀ C ρ σ M B : ℝ, 0 < C → 0 < ρ → ρ < 1/4 → 0 < σ → σ < 1/4 → 0 < M → 0 < B →
  ∃ D ξ : ℝ, 0 < D ∧ 0 < ξ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (R : Set V), R.ncard = n →
    Rich.IsRich G R ρ σ →
    (∀ S ⊆ R, Regular G S → (S.ncard : ℝ) ≤ C * log R.ncard) →
    Conclusion G R σ D ξ M B (exp (-(log n / log (log n))))
end
end Bounty.Regular82.Pool
end SourcePoolStatement
section SourceInstallation
namespace Bounty.Regular82.Assembly
open Bank Finset Filter Real
open scoped Classical
noncomputable section
variable {V S X Y : Type} [Fintype V] [Fintype S] [Fintype X] [Fintype Y] {q : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Installed (G : SimpleGraph V) (D : Design q S)
    (x : X → V) (y : Y → V) (a : Vertex S → V) (o : X → Bool) (w : Y → Word q) : Prop where
  xi : Function.Injective x
  yi : Function.Injective y
  ai : Function.Injective a
  xy : ∀ i j, x i ≠ y j
  xa : ∀ i r, x i ≠ a r
  ya : ∀ j r, y j ≠ a r
  xedge : ∀ i r, edge G (x i) (a r) = side (o i) r.2.2
  yedge : ∀ j r, edge G (y j) (a r) = D.hit (w j) r
  aedge : ∀ r s, edge G (a r) (a s) = D.edge r s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def deficit (G : SimpleGraph V) (x : X → V) (y : Y → V) (d : ℕ) (j : Y) : ℤ :=
  d - total G (join x y) (y j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_of_choice (G : SimpleGraph V) (D : Design q S)
    (x : X → V) (y : Y → V) (a : Vertex S → V) (o : X → Bool) (w : Y → Word q)
    (h : Installed G D x y a o w) (d : ℕ)
    (ho : ∀ i, total G (join x y) (x i) = d)
    (f : S → State) (hc : Correct D f o w (deficit G x y d) d) :
    ∃ T, Regular G T ∧ T.ncard = Fintype.card X + Fintype.card Y + 2 * Fintype.card S := by
  let z : Pair S → V := a ∘ lift f
  have hz : Function.Injective z := h.ai.comp (lift_injective f)
  have hbo (i : X) : total G z (x i) = Fintype.card S := by
    unfold total z
    simp only [Function.comp_apply, h.xedge]
    exact ordinary_correct S (o i)
  have hbs (j : Y) : total G z (y j) = Fintype.card S + deficit G x y d j := by
    unfold total z
    simp only [Function.comp_apply, h.yedge]
    exact hc.1 j
  have hbb (p : Pair S) :
      total G (join x y) (z p) + total G z (z p) = (d : ℤ) + Fintype.card S := by
    rw [total_join]
    have hx (i : X) : edge G (z p) (x i) = side (o i) p.2 :=
      (edge_symm _ _ _).trans (h.xedge i (lift f p))
    have hy (j : Y) : edge G (z p) (y j) = D.hit (w j) (lift f p) :=
      (edge_symm _ _ _).trans (h.yedge j (lift f p))
    have ha (p' : Pair S) : edge G (z p) (z p') = D.edge (lift f p) (lift f p') :=
      h.aedge _ _
    simp only [total, hx, hy, ha]
    exact hc.2 p
  obtain ⟨hr, ht⟩ := assemble G x y z h.xi h.yi hz h.xy
    (fun i p => h.xa i (lift f p)) (fun j p => h.ya j (lift f p))
    d (Fintype.card S) ho hbo hbs hbb
  exact ⟨_, hr, by simpa [Pair, Fintype.card_prod, Nat.mul_comm] using ht⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Ready (G : SimpleGraph V) (D : Design q S) (x : X → V) (y : Y → V)
    (a : Vertex S → V) (o : X → Bool) (w : Y → Word q)
    (d m : ℕ) (U : ℤ) (R : ℝ) : Prop extends Installed G D x y a o w where
  de : Even d
  ordinary : ∀ i, total G (join x y) (x i) = d
  equi : |2 * Bank.count o true - Fintype.card X| ≤ 2 * ((m * q : ℕ) : ℤ)
  center : |2 * (d : ℤ) - (Fintype.card X + (Fintype.card Y : ℤ))| ≤ 2
  round : Rounded w m R
  bal : Balanced w U
  small : 32 * (U+1) ≤ ((m * q : ℕ) : ℤ)
  scatter : Centered (deficit G x y d) R
  radius : 4 * (Fintype.card Y : ℝ) ≤ R^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CanCorrect (D : Design q S) (m t : ℕ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (o : X → Bool) (w : Y → Word q)
    (z : Y → ℤ) (d U : ℤ) (R : ℝ), Fintype.card Y = t →
    |2 * Bank.count o true - Fintype.card X| ≤ 2 * ((m * q : ℕ) : ℤ) →
    |2 * d - (Fintype.card X + (t : ℤ))| ≤ 2 →
    Rounded w m R → Balanced w U → 32 * (U+1) ≤ ((m * q : ℕ) : ℤ) →
    Centered z R → 4 * (t : ℝ) ≤ R^2 → Even (∑ j, z j) →
    ∃ f : S → State, Correct D f o w z d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finish (G : SimpleGraph V) (D : Design q S) (x : X → V) (y : Y → V)
    (a : Vertex S → V) (o : X → Bool) (w : Y → Word q)
    (d m : ℕ) (U : ℤ) (R : ℝ)
    (h : Ready G D x y a o w d m U R) (hc : CanCorrect D m (Fintype.card Y)) :
    ∃ T, Regular G T ∧ T.ncard = Fintype.card X + Fintype.card Y + 2 * Fintype.card S := by
  have he : Even (d : ℤ) := by exact_mod_cast h.de
  obtain ⟨f,hf⟩ := hc o w (deficit G x y d) d U R rfl h.equi h.center h.round h.bal
    h.small h.scatter h.radius (sender_parity G x y d he h.ordinary)
  exact regular_of_choice G D x y a o w h.toInstalled d h.ordinary f hf
end
end Bounty.Regular82.Assembly
end SourceInstallation
section SourceTraceSites
namespace Bounty.Regular82.Trace
noncomputable section
open Finset
open scoped Classical
variable {V S : Type} {q : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Sites (G : SimpleGraph V) (D : Bank.Design q S) (Q : Bool → Finset V)
    (P W : Finset V) (a : Bank.Vertex S → V) (word : V → Bank.Word q)
    (ordEdit : Bool → V → Prop) (sendEdit : V → Prop) : Prop where
  ai : Function.Injective a
  aw : ∀ r, a r ∈ W
  xedge : ∀ b x, x ∈ Q b → ¬ordEdit b x → ∀ r, Assembly.edge G x (a r) = Bank.side b r.2.2
  yedge : ∀ y, y ∈ P → ¬sendEdit y → ∀ r, Assembly.edge G y (a r) = D.hit (word y) r
  aedge : ∀ r s, Assembly.edge G (a r) (a s) = D.edge r s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def loss (G : SimpleGraph V) (A : Bool → V → V → ZMod 2) (Apm : V → V → ZMod 2)
    (ordEdit : Bool → V → Prop) (sendEdit : V → Prop) (p : V × V × V) : ℝ :=
  (if ordEdit true p.1 then 1 else 0) + (if ordEdit false p.2.1 then 1 else 0) +
    (if sendEdit p.2.2 then 1 else 0) + Pool.error G Apm p.1 p.2.1 +
    Pool.error G (A true) p.1 p.2.2 + Pool.error G (A false) p.2.1 p.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Sparse [Fintype V] (G : SimpleGraph V) (Q : Bool → Finset V) (P : Finset V)
    (A : Bool → V → V → ZMod 2) (Apm : V → V → ZMod 2)
    (ordEdit : Bool → V → Prop) (sendEdit : V → Prop) (ε : ℝ) : Prop where
  ordinary : ∀ b, (∑ x ∈ Q b, if ordEdit b x then (1:ℝ) else 0) ≤ ε * (Q b).card
  sender : (∑ y ∈ P, if sendEdit y then (1:ℝ) else 0) ≤ ε * P.card
  pair : ∀ b, Pool.MeanLE G ↑(Q b) ↑P (A b) ε
  mixed : Pool.MeanLE G ↑(Q true) ↑(Q false) Apm ε
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Signs {F : Type} [AddCommGroup F] (Q : Bool → Finset V) (P : Finset V)
    (A : Bool → V → V → ZMod 2) (p : V → F) (b : Bool → V → ℝ)
    (χ : Bool → V → F → ℝ) : Prop where
  unit : ∀ u x, b u x = 1 ∨ b u x = -1
  char : ∀ u x s, χ u x s = 1 ∨ χ u x s = -1
  mul : ∀ u x s t, χ u x (s+t) = χ u x s * χ u x t
  repr : ∀ u x, x ∈ Q u → ∀ y ∈ P, Pool.sign (A u) x y = b u x * χ u x (p y)
end
end Bounty.Regular82.Trace
end SourceTraceSites
section SourceBankSites
namespace Bounty.Regular82.Trace
open Bank
variable {V S X Y : Type} {q : ℕ} {G : SimpleGraph V} {D : Design q S}
  {Q : Bool → Finset V} {P W : Finset V} {a : Vertex S → V} {word : V → Word q}
  {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
  {x : X → V} {y : Y → V} {o : X → Bool} {w : Y → Word q}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Sites.installed (h : Sites G D Q P W a word ordEdit sendEdit)
    (hQP : ∀ b, Disjoint (Q b) P) (hQW : ∀ b, Disjoint (Q b) W) (hPW : Disjoint P W)
    (hxi : Function.Injective x) (hyi : Function.Injective y)
    (hx : ∀ i, x i ∈ Q (o i)) (hy : ∀ j, y j ∈ P)
    (hx' : ∀ i, ¬ordEdit (o i) (x i)) (hy' : ∀ j, ¬sendEdit (y j))
    (hw : ∀ j, word (y j) = w j) : Assembly.Installed G D x y a o w := by
  refine ⟨hxi, hyi, h.ai, ?_, ?_, ?_, fun i => h.xedge _ _ (hx i) (hx' i), ?_, h.aedge⟩
  · intro i j e
    exact Finset.disjoint_left.mp (hQP (o i)) (hx i) (by rw [e]; exact hy j)
  · intro i r e
    exact Finset.disjoint_left.mp (hQW (o i)) (hx i) (by rw [e]; exact h.aw r)
  · intro j r e
    exact Finset.disjoint_left.mp hPW (hy j) (by rw [e]; exact h.aw r)
  · intro j r
    rw [h.yedge _ (hy j) (hy' j), hw]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def obstacle (sendEdit : V → Prop) (y : Y → V) : Y ⊕ Y × Y → Prop
  | .inl j => sendEdit (y j)
  | .inr (j,k) => j ≠ k ∧ y j = y k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clear_iff : (∀ u, ¬obstacle sendEdit y u) ↔
    Function.Injective y ∧ ∀ j, ¬sendEdit (y j) := by
  constructor
  · intro h
    exact ⟨fun i j he => Classical.byContradiction fun hn => h (.inr (i,j)) ⟨hn,he⟩, fun j => h (.inl j)⟩
  · rintro ⟨hi,he⟩ (j|⟨j,k⟩)
    · exact he j
    · exact fun h => h.1 (hi h.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Sites.clean (h : Sites G D Q P W a word ordEdit sendEdit)
    (hQP : ∀ b, Disjoint (Q b) P) (hQW : ∀ b, Disjoint (Q b) W) (hPW : Disjoint P W)
    (hxi : Function.Injective x) (hx : ∀ i, x i ∈ Q (o i)) (hy : ∀ j, y j ∈ P)
    (hx' : ∀ i, ¬ordEdit (o i) (x i)) (hw : ∀ j, word (y j) = w j)
    (hE : ∀ u, ¬obstacle sendEdit y u) : Assembly.Installed G D x y a o w := by
  obtain ⟨hyi,hy'⟩ := clear_iff.mp hE
  exact h.installed hQP hQW hPW hxi hyi hx hy hx' hy' hw
end Bounty.Regular82.Trace
end SourceBankSites
section SourceParityDefs
namespace Bounty.Regular82
namespace Parity
open scoped Classical
noncomputable section
variable {I V P : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Pos (n : I → ℕ) := Σ i, Fin (n i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def deg [Fintype P] (G : SimpleGraph V) (X : P → V) (i : P) : ℕ :=
  (Finset.univ.filter (fun j => G.Adj (X i) (X j))).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ok [Fintype P] (G : SimpleGraph V) (X : P → V) : Prop :=
  ∀ i, Even (deg G X i)
variable [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pos_card (n : I → ℕ) : Fintype.card (Pos n) = ∑ i, n i := by
  simp [Pos, Fintype.card_sigma]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mass (w : ℕ → ℝ) (μ : I → V → ℝ) (n : I → ℕ) (X : Pos n → V) : ℝ :=
  ((∏ i, w (n i)) * (2 : ℝ) ^ (∑ i, n i)) * (∏ j, μ j.1 (X j))
variable [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Z (w : ℕ → ℝ) (μ : I → V → ℝ) (G : SimpleGraph V) : ℝ :=
  ∑' n, ∑ X : Pos n → V, if ok G X then mass w μ n X else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_sum (μ : I → V → ℝ) (hμ : ∀ i, ∑ x, μ i x = 1) (n : I → ℕ) :
    (∑ X : Pos n → V, ∏ j, μ j.1 (X j)) = 1 := by
  rw [← Fintype.prod_sum (fun j : Pos n => μ j.1)]
  simp [hμ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_sum (w : ℕ → ℝ) (μ : I → V → ℝ) (hμ : ∀ i, ∑ x, μ i x = 1) (n : I → ℕ) :
    (∑ X : Pos n → V, mass w μ n X) = (∏ i, w (n i)) * (2 : ℝ) ^ (∑ i, n i) := by
  unfold mass
  rw [← Finset.mul_sum, prob_sum μ hμ, mul_one]
end
end Parity
end Bounty.Regular82
end SourceParityDefs
section SourceFourierCompare
namespace Bounty.Regular82.Fourier
open Finset
open scoped Classical
noncomputable section
variable {Ω : Type*} [Fintype Ω]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def eventWeight (μ : Ω → ℝ) (E : Ω → Prop) (x : Ω) : ℝ := if E x then μ x else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def eventMass (μ : Ω → ℝ) (E : Ω → Prop) : ℝ := ∑ x, eventWeight μ E x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def posterior (μ : Ω → ℝ) (E : Ω → Prop) (x : Ω) : ℝ :=
  eventWeight μ E x / eventMass μ E
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_mass (μ : Ω → ℝ) (E : Ω → Prop) {b η : ℝ}
    (hb : 0 < b) (hη : η < 1) (hm : |eventMass μ E / b - 1| ≤ η) :
    0 < eventMass μ E := by
  have h : 0 < eventMass μ E / b := by linarith [(abs_le.mp hm).1]
  have hx := mul_pos h hb
  rwa [div_mul_cancel₀ _ hb.ne'] at hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem possible (μ : Ω → ℝ) (E : Ω → Prop) (hm : 0 < eventMass μ E) :
    ∃ x, E x ∧ 0 < μ x := by
  by_contra! hn
  refine hm.not_ge (sum_nonpos ?_)
  intro x _
  unfold eventWeight
  split
  · exact hn x (by assumption)
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem posterior_normalized (μ : Ω → ℝ) (E : Ω → Prop) (hm : 0 < eventMass μ E) :
    ∑ x, posterior μ E x = 1 := by
  unfold posterior
  rw [← sum_div]
  exact div_self hm.ne'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem posterior_nonneg (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (E : Ω → Prop)
    (hm : 0 < eventMass μ E) (x : Ω) : 0 ≤ posterior μ E x := by
  refine div_nonneg ?_ hm.le
  unfold eventWeight
  split
  · exact hμ x
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compare_post (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (E : Ω → Prop)
    (f R : Ω → ℝ) (hf : ∀ x, |f x| ≤ 1) {b η ε : ℝ}
    (hb : 0 < b) (hη : η < 1) (hm : |eventMass μ E / b - 1| ≤ η)
    (hn : |(∑ x, eventWeight μ E x * f x) / b - ∑ x, μ x * f x * R x| ≤ ε) :
    |(∑ x, posterior μ E x * f x) - ∑ x, μ x * f x * R x| ≤ η + ε := by
  have hm' := positive_mass μ E hb hη hm
  let U := ∑ x, posterior μ E x * f x
  have hu : |U| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (posterior_normalized μ E hm').le)
    refine sum_le_sum ?_
    intro x _
    have h := posterior_nonneg μ hμ E hm' x
    rw [abs_mul, abs_of_nonneg h]
    exact mul_le_of_le_one_right h (hf x)
  have heq : U * (eventMass μ E / b) = (∑ x, eventWeight μ E x * f x) / b := by
    rw [← mul_div_assoc]
    unfold U posterior
    rw [sum_mul]
    congr 1
    exact sum_congr rfl (fun x _ => by rw [mul_right_comm, div_mul_cancel₀ _ hm'.ne'])
  refine le_trans (abs_sub_le U (U * (eventMass μ E / b)) _) (add_le_add ?_ ?_)
  · rw [abs_sub_comm, ← mul_sub_one, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hm
  · rwa [heq]
end
end Bounty.Regular82.Fourier
end SourceFourierCompare
section SourceSelect
namespace Bounty.Regular82
namespace Selection
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Law (X : Type) [Fintype X] where
  wt : X → ℝ
  nonneg : ∀ x, 0 ≤ wt x
  total : ∑ x, wt x = 1
namespace Law
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mean (μ : Law X) (f : X → ℝ) : ℝ := ∑ x, μ.wt x * f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def prob (μ : Law X) (E : X → Prop) : ℝ := μ.mean fun x => if E x then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_mono (μ : Law X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.mean f ≤ μ.mean g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_const (μ : Law X) (c : ℝ) : μ.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, μ.total, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_le (μ : Law X) {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) :
    μ.mean f ≤ c := (μ.mean_mono h).trans_eq (μ.mean_const c)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_nonneg (μ : Law X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ μ.mean f := sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (h x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_nonneg (μ : Law X) (E : X → Prop) : 0 ≤ μ.prob E :=
  μ.mean_nonneg fun x => by split <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_le_one (μ : Law X) (E : X → Prop) : μ.prob E ≤ 1 :=
  μ.mean_le fun x => by split <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_mono (μ : Law X) {E F : X → Prop} (h : ∀ x, E x → F x) :
    μ.prob E ≤ μ.prob F := μ.mean_mono fun x => by
  by_cases he : E x
  · simp [he, h x he]
  · simp only [ite_eq_right he]
    split <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_add (μ : Law X) (f g : X → ℝ) :
    μ.mean (fun x => f x + g x) = μ.mean f + μ.mean g := by
  simp [mean, mul_add, sum_add_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_sub (μ : Law X) (f g : X → ℝ) :
    μ.mean (fun x => f x - g x) = μ.mean f - μ.mean g := by
  simp [mean, mul_sub, sum_sub_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_mul (μ : Law X) (c : ℝ) (f : X → ℝ) :
    μ.mean (fun x => f x * c) = μ.mean f * c := by
  simp [mean, sum_mul, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_mean (μ : Law X) (c : ℝ) (f : X → ℝ) :
    μ.mean (fun x => c * f x) = c * μ.mean f := by
  simp only [mean, mul_sum, mul_left_comm c]
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_sum (μ : Law X) (s : Finset I) (f : I → X → ℝ) :
    μ.mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.mean (f i) := by
  simp only [mean, mul_sum]
  rw [sum_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_comm (μ : Law X) (ν : Law Y) (f : X → Y → ℝ) :
    μ.mean (fun x => ν.mean (f x)) = ν.mean fun y => μ.mean (fun x => f x y) := by
  simp only [mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_or (μ : Law X) (E F : X → Prop) :
    μ.prob (fun x => E x ∨ F x) ≤ μ.prob E + μ.prob F := by
  unfold prob
  rw [← mean_add]
  apply mean_mono
  intro x
  by_cases he : E x <;> by_cases hf : F x <;> simp [he,hf]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_not (μ : Law X) (E : X → Prop) : μ.prob (fun x => ¬ E x) = 1 - μ.prob E := by
  rw [eq_sub_iff_add_eq, prob, prob, ← mean_add]
  apply Eq.trans _ (μ.mean_const 1)
  congr 1
  ext x
  by_cases h : E x <;> simp [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_exists (μ : Law X) (E : I → X → Prop) :
    μ.prob (fun x => ∃ i, E i x) ≤ ∑ i, μ.prob (E i) := by
  unfold prob
  rw [← mean_sum]
  apply mean_mono
  intro x
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    exact (show (1 : ℝ) ≤ if E i x then (1 : ℝ) else 0 by simp [hi]).trans
      (single_le_sum (f := fun j => if E j x then (1 : ℝ) else 0)
        (fun j _ => by split <;> norm_num) (mem_univ i))
  · apply sum_nonneg
    intro i _
    split <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_pos (μ : Law X) {E : X → Prop} (h : 0 < μ.prob E) :
    ∃ x, 0 < μ.wt x ∧ E x := by
  by_contra! he
  apply (not_le_of_gt h)
  apply sum_nonpos
  intro x _
  by_cases hx : 0 < μ.wt x
  · simp [he x hx]
  · rw [le_antisymm (le_of_not_gt hx) (μ.nonneg x), zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def uniform (X : Type) [Fintype X] [Nonempty X] : Law X where
  wt _ := (Fintype.card X : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_uniform [Nonempty X] (E : X → Prop) :
    (uniform X).prob E = (univ.filter E).card / (Fintype.card X : ℝ) := by
  simp only [prob, mean, uniform, ← mul_sum, ← sum_filter]
  simp [div_eq_mul_inv, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bind (μ : Law X) (K : X → Law Y) : Law Y where
  wt y := μ.mean (fun x => (K x).wt y)
  nonneg y := μ.mean_nonneg fun x => (K x).nonneg y
  total := by
    rw [← mean_sum]
    simp only [Law.total, mean_const]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_bind (μ : Law X) (K : X → Law Y) (f : Y → ℝ) :
    (μ.bind K).mean f = μ.mean (fun x => (K x).mean f) := by
  simp only [mean, bind, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_bind (μ : Law X) (K : X → Law Y) (E : Y → Prop) :
    (μ.bind K).prob E = μ.mean (fun x => (K x).prob E) := mean_bind _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_inter_not (μ : Law X) (E F : X → Prop) :
    μ.prob (fun x => E x ∧ ¬F x) = μ.prob E - μ.prob (fun x => E x ∧ F x) := by
  rw [eq_sub_iff_add_eq, prob, prob, prob, ← mean_add]
  congr 1
  ext x
  by_cases h : E x <;> by_cases g : F x <;> simp [h,g]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def given (μ : Law X) (E : X → Prop) (h : 0 < μ.prob E) : Law X where
  wt x := (if E x then μ.wt x else 0) / μ.prob E
  nonneg x := div_nonneg (by split; exact μ.nonneg x; exact le_rfl) h.le
  total := by
    rw [← sum_div, div_eq_iff h.ne', one_mul]
    simp [prob, mean, mul_ite]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_given (μ : Law X) (E : X → Prop) (h : 0 < μ.prob E) (F : X → Prop) :
    (μ.given E h).prob F = μ.prob (fun x => E x ∧ F x) / μ.prob E := by
  rw [prob, mean, prob, mean, sum_div]
  apply sum_congr rfl
  intro x _
  by_cases e : E x <;> by_cases f : F x <;> simp [given,e,f]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_given_error (μ : Law X) (E : X → Prop) (h : 0 < μ.prob E)
    (f : X → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    |(μ.given E h).mean f - μ.mean f| ≤ 1 - μ.prob E := by
  have he := μ.prob_le_one E
  have hu := (μ.given E h).mean_le (fun x => (hf x).2)
  have hl := (μ.given E h).mean_nonneg (fun x => (hf x).1)
  have hr : μ.mean f = μ.prob E * (μ.given E h).mean f +
      μ.mean (fun x => if E x then 0 else f x) := by
    rw [mean, mean, mean, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : E x
    · simp only [given, hx, ↓reduceIte, mul_zero, add_zero]
      field_simp
    · simp [given,hx]
  have hq : μ.mean (fun x => if E x then 0 else f x) ≤ 1 - μ.prob E := by
    rw [← prob_not]
    apply mean_mono
    intro x
    by_cases hx : E x <;> simp [hx,(hf x).2]
  have hn := μ.mean_nonneg (f := fun x => if E x then 0 else f x)
    fun x => by split; exact le_rfl; exact (hf x).1
  rw [hr, abs_le]
  constructor <;> nlinarith
section Independent
variable {A : I → Type} [∀ i, Fintype (A i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def product (p : ∀ i, Law (A i)) : Law (∀ i, A i) where
  wt x := ∏ i, (p i).wt (x i)
  nonneg x := prod_nonneg fun i _ => (p i).nonneg _
  total := by
    rw [← Fintype.prod_sum (fun i => (p i).wt)]
    simp [total]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def graft (S : Finset I) (x y : ∀ i, A i) : ∀ i, A i :=
  fun i => if i ∈ S then y i else x i
omit [Fintype I] [∀ i, Fintype (A i)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graft_twice (S : Finset I) (x y : ∀ i, A i) :
    graft S (graft S x y) (graft S y x) = x := by
  funext i
  by_cases h : i ∈ S <;> simp [graft,h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def exchange (S : Finset I) : (∀ i, A i) × (∀ i, A i) ≃ (∀ i, A i) × (∀ i, A i) where
  toFun z := (graft S z.1 z.2, graft S z.2 z.1)
  invFun z := (graft S z.1 z.2, graft S z.2 z.1)
  left_inv z := Prod.ext (graft_twice S z.1 z.2) (graft_twice S z.2 z.1)
  right_inv z := Prod.ext (graft_twice S z.1 z.2) (graft_twice S z.2 z.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graft_weight (p : ∀ i, Law (A i)) (S : Finset I) (x y : ∀ i, A i) :
    (product p).wt (graft S x y) * (product p).wt (graft S y x) =
    (product p).wt x * (product p).wt y := by
  simp only [product, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ S <;> simp [graft,h,mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem resample (p : ∀ i, Law (A i)) (S : Finset I) (f : (∀ i, A i) → ℝ) :
    (product p).mean f =
    (product p).mean (fun x => (product p).mean fun y => f (graft S x y)) := by
  let μ := product p
  have h : μ.mean (fun x => μ.mean fun _ => f x) = μ.mean f := by
    simp [mean_const]
  rw [← show (product p).mean (fun x => (product p).mean fun _ => f x) =
      (product p).mean f from h]
  simp only [mean, mul_sum, ← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (exchange (A := A) S)
  rintro ⟨x,y⟩
  simp only [exchange, Equiv.coe_fn_mk, ← mul_assoc, graft_weight]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem resample_one (p : ∀ i, Law (A i)) (i : I) (f : (∀ i, A i) → ℝ) :
    (product p).mean f =
    (product p).mean (fun x => (p i).mean fun a => f (Function.update x i a)) := by
  have marg (g : A i → ℝ) : (product p).mean (fun y => g (y i)) = (p i).mean g := by
    let d : ∀ j, A j → ℝ := Function.update (fun j => (p j).wt) i (fun a => (p i).wt a * g a)
    calc
      _ = ∑ y : ∀ i, A i, ∏ j, d j (y j) := by
        apply sum_congr rfl
        intro y _
        rw [show (product p).wt y = ∏ j, (p j).wt (y j) from rfl,
          ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => d j (y j)) (mem_univ i)]
        have h : ∏ j ∈ univ.erase i, d j (y j) =
            ∏ j ∈ univ.erase i, (p j).wt (y j) := by
          apply prod_congr rfl
          intro j hj
          simp [d, (mem_erase.mp hj).1]
        rw [h]
        simp only [d, Function.update_self]
        ring
      _ = _ := by
        rw [← Fintype.prod_sum d, prod_eq_single i]
        · simp [d, mean]
        · intro j _ hj
          simp [d,hj,total]
        · simp
  rw [resample p {i}]
  apply congrArg (product p).mean
  funext x
  rw [← marg (fun a => f (Function.update x i a))]
  apply congrArg (product p).mean
  funext y
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp [graft]
  · simp [graft, hj]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marginal (p : ∀ i, Law (A i)) (i : I) (g : A i → ℝ) :
    (product p).mean (fun y => g (y i)) = (p i).mean g := by
  rw [resample_one p i]
  simp [mean_const]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cylinder_probability (p : ∀ i, Law (A i)) (S : Finset I)
    (f : (∀ i, A i) → Prop) (h : ∀ x y, f (graft S x y) ↔ f y)
    (g : (∀ i, A i) → Prop) (k : ∀ x y, g (graft S x y) ↔ g x) :
    (product p).prob (fun x => f x ∧ g x) = (product p).prob f * (product p).prob g := by
  rw [prob, resample p S]
  unfold prob
  rw [← mul_mean]
  apply congrArg (product p).mean
  funext x
  rw [← mean_mul]
  apply congrArg (product p).mean
  funext y
  by_cases hx : g x <;> simp [k,h,hx]
end Independent
end Law
end
end Selection
end Bounty.Regular82
end SourceSelect
section SourceMomentPost
namespace Bounty.Regular82
namespace Moment
open Finset Selection
open scoped Classical
noncomputable section
variable {Ω : Type} [Fintype Ω]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def post (μ : Law Ω) (C : Ω → Prop) (hm : 0 < Fourier.eventMass μ.wt C) : Law Ω where
  wt := Fourier.posterior μ.wt C
  nonneg := Fourier.posterior_nonneg μ.wt μ.nonneg C hm
  total := Fourier.posterior_normalized μ.wt C hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem post_support (μ : Law Ω) (C : Ω → Prop) (hm : 0 < Fourier.eventMass μ.wt C)
    (x : Ω) (hx : 0 < (post μ C hm).wt x) : 0 < μ.wt x ∧ C x := by
  change 0 < Fourier.eventWeight μ.wt C x / Fourier.eventMass μ.wt C at hx
  rw [lt_div_iff₀ hm, zero_mul] at hx
  by_cases h : C x
  · exact ⟨by simpa [Fourier.eventWeight,h] using hx,h⟩
  · simp [Fourier.eventWeight,h] at hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Numerator (μ : Law Ω) (C : Ω → Prop) (b ε : ℝ) (f R : Ω → ℝ) : Prop :=
  |(∑ x, Fourier.eventWeight μ.wt C x * f x) / b - ∑ x, μ.wt x * f x * R x| ≤ ε
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem numerator_compare (μ : Law Ω) (C : Ω → Prop) {b η ε : ℝ}
    (hb : 0 < b) (hη : η < 1) (hm : |Fourier.eventMass μ.wt C / b - 1| ≤ η)
    (f R : Ω → ℝ) (hf : ∀ x, |f x| ≤ 1) (hn : Numerator μ C b ε f R) :
    |(post μ C (Fourier.positive_mass μ.wt C hb hη hm)).mean f -
        ∑ x, μ.wt x * f x * R x| ≤ η + ε :=
  Fourier.compare_post μ.wt μ.nonneg C f R hf hb hη hm hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem numerator_plain (μ : Law Ω) (C : Ω → Prop) {b η ε : ℝ}
    (hb : 0 < b) (hη : η < 1) (hm : |Fourier.eventMass μ.wt C / b - 1| ≤ η)
    (f : Ω → ℝ) (hf : ∀ x, |f x| ≤ 1) (hn : Numerator μ C b ε f (fun _ => 1)) :
    |(post μ C (Fourier.positive_mass μ.wt C hb hη hm)).mean f - μ.mean f| ≤ η + ε := by
  simpa only [Law.mean, mul_one] using numerator_compare μ C hb hη hm f _ hf hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def eventTest (E : Ω → Prop) (x : Ω) : ℝ := if E x then 1 else 0
omit [Fintype Ω] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventTest_le (E : Ω → Prop) (x : Ω) : |eventTest E x| ≤ 1 := by
  unfold eventTest
  split <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit_mem {x : ℝ} (hx : x = 0 ∨ x = 1) : x ∈ Set.Icc (0:ℝ) 1 := by
  rcases hx with rfl|rfl <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_abs {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |x| ≤ 1 := by
  rw [abs_of_nonneg hx.1]
  exact hx.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_mul {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |x*y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (unit_abs hy)).trans (unit_abs hx)
end
end Moment
end Bounty.Regular82
end SourceMomentPost
section SourceMomentBit
namespace Bounty.Regular82
namespace Moment
open Finset Selection
open scoped Classical
noncomputable section
variable {Ω : Type} [Fintype Ω]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def signOf (x : ℝ) : ℝ := 1 - 2*x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit_compare (μ ν : Law Ω) (f R : Ω → ℝ) {a δ ε : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (hR : ∀ x, f x = 1 → R x = 2*a)
    (hs : |μ.mean (fun x => signOf (f x))| ≤ δ)
    (hc : |ν.mean f - ∑ x, μ.wt x * f x * R x| ≤ ε) :
    |ν.mean f - a| ≤ ε + δ := by
  have eq : (∑ x, μ.wt x * f x * R x) =
      a * μ.mean (fun x => 1 - signOf (f x)) := by
    rw [← Law.mul_mean, Law.mean]
    apply sum_congr rfl
    intro x _
    rcases hf x with h|h
    · simp [signOf, h]
    · rw [hR x h, h, signOf]
      ring
  rw [eq, Law.mean_sub, Law.mean_const] at hc
  refine (abs_sub_le _ (a * (1 - μ.mean (fun x => signOf (f x)))) _).trans
    (add_le_add hc ?_)
  rw [mul_sub, mul_one, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit_pair_compare (μ ν : Law Ω) (f g R : Ω → ℝ) {a b δ ε : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hg : ∀ x, g x = 0 ∨ g x = 1)
    (hR : ∀ x, f x = 1 → g x = 1 → R x = (2*a)*(2*b))
    (hs : |μ.mean (fun x => signOf (f x))| ≤ δ)
    (hu : |μ.mean (fun x => signOf (g x))| ≤ δ)
    (hv : |μ.mean (fun x => signOf (f x) * signOf (g x))| ≤ δ)
    (hc : |ν.mean (fun x => f x * g x) - ∑ x, μ.wt x * (f x * g x) * R x| ≤ ε) :
    |ν.mean (fun x => f x * g x) - a * b| ≤ ε + 3 * δ := by
  let u := fun x => signOf (f x)
  let v := fun x => signOf (g x)
  let w := fun x => u x * v x
  have eq : (∑ x, μ.wt x * (f x * g x) * R x) =
      (a*b) * μ.mean (fun x => 1 - u x - v x + w x) := by
    rw [← Law.mul_mean, Law.mean]
    apply sum_congr rfl
    intro x _
    simp only [w, u, v, signOf]
    rcases hf x with h|h
    · rw [h]
      ring
    rcases hg x with k|k
    · rw [k]
      ring
    rw [hR x h k, h, k]
    ring
  rw [eq, Law.mean_add, Law.mean_sub, Law.mean_sub, Law.mean_const] at hc
  have H : |μ.mean w - μ.mean u - μ.mean v| ≤ 3 * δ := by
    have hu' : |μ.mean u| ≤ δ := hs
    have hv' : |μ.mean v| ≤ δ := hu
    have hw' : |μ.mean w| ≤ δ := hv
    rw [abs_le] at hu' hv' hw' ⊢
    constructor <;> linarith
  have hab := mul_nonneg ha.1 hb.1
  have hab' := (mul_le_of_le_one_right ha.1 hb.2).trans ha.2
  apply le_trans (abs_sub_le _ (a*b * (1 - μ.mean u - μ.mean v + μ.mean w)) _)
  apply add_le_add hc
  rw [show a*b * (1 - μ.mean u - μ.mean v + μ.mean w) - a*b =
    a*b * (μ.mean w - μ.mean u - μ.mean v) by ring, abs_mul, abs_of_nonneg hab]
  exact (mul_le_of_le_one_left (abs_nonneg _) hab').trans H
end
end Moment
end Bounty.Regular82
end SourceMomentBit
section SourceMomentRatio
namespace Bounty.Regular82
namespace Moment
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fairMass (n k : ℕ) : ℝ := (n.choose k : ℝ) / 2^n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ratio (t h : ℕ) (x : ℝ) : ℝ :=
  (if x = 1 then (if h = 0 then 0 else fairMass (t-1) (h-1)) else
    fairMass (t-1) h) / fairMass t h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fairMass_pos {t h : ℕ} (hh : h ≤ t) : 0 < fairMass t h :=
  div_pos (by exact_mod_cast Nat.choose_pos hh) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratio_one {t h : ℕ} (ht : 0 < t) (hh : h ≤ t) :
    ratio t h 1 = 2 * ((h:ℝ) / t) := by
  cases t with
  | zero => omega
  | succ n =>
    cases h with
    | zero => simp [ratio]
    | succ m =>
      have H : ((n.succ:ℕ):ℝ) * n.choose m =
          ((n.succ.choose m.succ : ℕ):ℝ) * m.succ := by
        exact_mod_cast Nat.add_one_mul_choose_eq n m
      simp only [ratio, ↓reduceIte, Nat.succ_ne_zero, Nat.succ_sub_one]
      rw [div_eq_iff (fairMass_pos hh).ne', fairMass, fairMass, pow_succ]
      have hn : (n.succ : ℝ) ≠ 0 := by positivity
      field_simp
      nlinarith only [H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratio_zero {t h : ℕ} (ht : 0 < t) (hh : h ≤ t) :
    ratio t h 0 = 2 * (1 - (h:ℝ) / t) := by
  cases t with
  | zero => omega
  | succ n =>
    have H : (n.choose h : ℝ) * n.succ =
        (n.succ.choose h : ℝ) * ((n.succ:ℝ) - h) := by
      rw [← Nat.cast_sub hh]
      exact_mod_cast Nat.choose_mul_succ_eq n h
    simp only [ratio, zero_ne_one, ↓reduceIte, Nat.succ_sub_one]
    rw [div_eq_iff (fairMass_pos hh).ne', fairMass, fairMass, pow_succ]
    have hn : (n.succ : ℝ) ≠ 0 := by positivity
    field_simp
    nlinarith only [H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratio_le_two {t h : ℕ} (ht : 0 < t) (hh : h ≤ t)
    {x : ℝ} (hx : x = 0 ∨ x = 1) :
    ratio t h x ≤ 2 := by
  have hp : (h:ℝ) / t ≤ 1 := (div_le_one (by positivity : (0:ℝ) < t)).mpr
    (by exact_mod_cast hh)
  have hn : 0 ≤ (h:ℝ) / t := by positivity
  rcases hx with rfl | rfl
  · rw [ratio_zero ht hh]
    linarith
  · rw [ratio_one ht hh]
    linarith
end
end Moment
end Bounty.Regular82
end SourceMomentRatio
section SourceMoment
namespace Bounty.Regular82
namespace Moment
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def evenDegree (k t : ℕ) : ℕ := 2 * ((k + t + 2) / 4)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem evenDegree_spec (k t : ℕ) :
    Even (evenDegree k t) ∧ |(evenDegree k t : ℝ) - ((k : ℝ) + t)/2| ≤ 1 := by
  have h₁ : k+t ≤ 2*(evenDegree k t) + 2 := by unfold evenDegree; omega
  have h₂ : 2*(evenDegree k t) ≤ k+t+2 := by unfold evenDegree; omega
  refine ⟨even_two_mul _, abs_le.mpr ?_⟩
  have h₃ : (k:ℝ)+t ≤ 2*(evenDegree k t : ℝ) + 2 := by exact_mod_cast h₁
  have h₄ : 2*(evenDegree k t : ℝ) ≤ (k:ℝ)+t+2 := by exact_mod_cast h₂
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem demand_spec (k t a : ℕ) {δ : ℝ} (he : Even a)
    (ha : |(a:ℝ) - (k:ℝ)/2| ≤ δ) (hw : 1 + δ ≤ (t:ℝ)/2) :
    let h := evenDegree k t - a
    Even h ∧ a + h = evenDegree k t ∧ h ≤ t ∧ |(h:ℝ) - (t:ℝ)/2| ≤ 1 + δ := by
  obtain ⟨hd,hd'⟩ := evenDegree_spec k t
  rw [abs_le] at ha hd'
  have hl : a ≤ evenDegree k t := by
    have : (a:ℝ) ≤ (evenDegree k t : ℝ) := by linarith
    exact_mod_cast this
  have hu : evenDegree k t ≤ t + a := by
    have : (evenDegree k t : ℝ) ≤ (t:ℝ) + a := by linarith
    exact_mod_cast this
  refine ⟨(Nat.even_sub hl).mpr (iff_of_true hd he), Nat.add_sub_of_le hl,
    Nat.sub_le_iff_le_add.mpr hu, ?_⟩
  rw [Nat.cast_sub hl, abs_le]
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def avg (x : I → ℝ) : ℝ := (∑ i, x i) / Fintype.card I
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def target (h : J → ℝ) (t : ℝ) : ℝ := ∑ j, h j / t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_eq_card_mul_avg (hI : 0 < Fintype.card I) (x : I → ℝ) :
    ∑ i, x i = (Fintype.card I : ℝ) * avg x := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  rw [avg, mul_div_cancel₀ _ hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_le (hI : 0 < Fintype.card I) (x : I → ℝ) (a : ℝ) :
    ∑ i, (x i - avg x)^2 ≤ ∑ i, (x i - a)^2 := by
  have key : (∑ i, (x i - a)^2) - ∑ i, (x i - avg x)^2 =
      (Fintype.card I : ℝ) * (avg x - a)^2 := by
    rw [← sum_sub_distrib]
    calc
      _ = ∑ i, ((2 * (avg x - a)) * x i + (a^2 - (avg x)^2)) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_eq_card_mul_avg hI, sum_const,
          card_univ, nsmul_eq_mul]
        ring
  exact sub_nonneg.mp (key.symm ▸ (by positivity : 0 ≤ (Fintype.card I : ℝ) * (avg x - a)^2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_bound (h : J → ℝ) {t δ : ℝ} (ht : 0 < t)
    (hh : ∀ j, |h j - t/2| ≤ δ) :
    |target h t - (Fintype.card J : ℝ)/2| ≤ (Fintype.card J : ℝ) * δ / t := by
  have ident : target h t - (Fintype.card J : ℝ)/2 = (∑ j, (h j - t/2)) / t := by
    rw [target, ← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rw [ident, abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (s := univ) fun j _ => hh j).trans_eq (by simp))) ht.le
variable [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def internal (A : I → I → ℝ) (i : I) : ℝ := ∑ l ∈ univ.erase i, A i l
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def deficit (d : ℝ) (A : I → I → ℝ) (B : I → J → ℝ) (i : I) : ℝ :=
  d - ((∑ j, B i j) + internal A i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def intErr (A : I → I → ℝ) (p : ℝ) : ℝ :=
  ∑ i, (internal A i - ((Fintype.card I : ℝ) - 1) * p)^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rowErr (B : I → J → ℝ) (h : J → ℝ) : ℝ :=
  ∑ i, ((∑ j, B i j) - target h (Fintype.card I))^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_deficit_le (hI : 0 < Fintype.card I) (d p : ℝ)
    (A : I → I → ℝ) (B : I → J → ℝ) (h : J → ℝ) :
    ∑ i, (deficit d A B i - avg (deficit d A B))^2 ≤ 2 * (intErr A p + rowErr B h) := by
  let a := ((Fintype.card I : ℝ) - 1) * p
  let b := target h (Fintype.card I)
  apply (centered_le hI _ (d - (b + a))).trans
  rw [intErr, rowErr, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  change (d - ((∑ j, B i j) + internal A i) - (d - (b + a)))^2 ≤
    2 * ((internal A i - a)^2 + ((∑ j, B i j) - b)^2)
  nlinarith only [sq_nonneg (internal A i - a - ((∑ j, B i j) - b))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem avg_internal_bounds (A : I → I → ℝ) (hA : ∀ i l, A i l ∈ Set.Icc 0 1) :
    avg (internal A) ∈ Set.Icc 0 (Fintype.card I : ℝ) := by
  have hi (i : I) : internal A i ∈ Set.Icc 0 (Fintype.card I : ℝ) := by
    constructor
    · exact sum_nonneg fun l _ => (hA i l).1
    · refine (sum_le_sum fun l _ => (hA i l).2).trans ?_
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_le_univ (univ.erase i)
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => (hi i).1) (by positivity)
  · by_cases hI : Fintype.card I = 0
    · simp [avg, hI]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card I)).mpr
    exact (sum_le_sum fun i _ => (hi i).2).trans_eq (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem avg_deficit_eq (hI : 0 < Fintype.card I) (d : ℝ) (A : I → I → ℝ)
    (B : I → J → ℝ) (h : J → ℝ) (he : ∀ j, ∑ i, B i j = h j) :
    avg (deficit d A B) = d - (target h (Fintype.card I) + avg (internal A)) := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  rw [avg, deficit_sum, avg, target, ← sum_div, sub_div, add_div, mul_div_cancel_left₀ _ hn]
where
  deficit_sum : (∑ i, deficit d A B i) = (Fintype.card I : ℝ) * d -
      ((∑ j, h j) + ∑ i, internal A i) := by
    unfold deficit
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, sum_comm]
    simp only [he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem avg_deficit_le (hI : 0 < Fintype.card I) {d δ : ℝ}
    (A : I → I → ℝ) (B : I → J → ℝ) (h : J → ℝ)
    (hA : ∀ i l, A i l ∈ Set.Icc 0 1) (he : ∀ j, ∑ i, B i j = h j)
    (hd : |d - ((Fintype.card J : ℝ) + Fintype.card I)/2| ≤ 1)
    (hw : ∀ j, |h j - (Fintype.card I : ℝ)/2| ≤ δ)
    (hc : (Fintype.card J : ℝ) * δ ≤ (Fintype.card I : ℝ)^2) :
    |avg (deficit d A B)| ≤ 4 * (Fintype.card I : ℝ) := by
  have ht : (0 : ℝ) < Fintype.card I := by positivity
  have h1 : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast hI
  have hh := (target_bound h ht hw).trans
    ((div_le_iff₀ ht).mpr (show (Fintype.card J : ℝ) * δ ≤
       (Fintype.card I : ℝ) * Fintype.card I by rwa [← sq]))
  obtain ⟨hl,hu⟩ := avg_internal_bounds A hA
  rw [avg_deficit_eq hI d A B h he, abs_le]
  rw [abs_le] at hd hh
  constructor <;> linarith
end
end Moment
end Bounty.Regular82
end SourceMoment
section SourceMomentVariance
namespace Bounty.Regular82
namespace Moment
open Finset Selection
open scoped Classical
noncomputable section
variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_product (μ : Law Ω) (f g : Ω → ℝ) (a b : ℝ) :
    μ.mean (fun x => (f x - a) * (g x - b)) =
      μ.mean (fun x => f x * g x) - μ.mean f * b - a * μ.mean g + a*b := by
  simp only [mul_sub, sub_mul, Law.mean_sub, Law.mean_mul, Law.mul_mean, Law.mean_const]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diag_le_one (μ : Law Ω) (f : Ω → ℝ) (a : ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (ha : a ∈ Set.Icc 0 1) :
    μ.mean (fun x => (f x - a) * (f x - a)) ≤ 1 := by
  apply μ.mean_le
  intro x
  have u : f x - a ≤ 1 := by linarith [(hf x).2, ha.1]
  have l : -1 ≤ f x - a := by linarith [(hf x).1, ha.2]
  nlinarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l)]
omit [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_sq_sum (μ : Law Ω) (s : Finset J) (u : Ω → J → ℝ) :
    μ.mean (fun x => (∑ j ∈ s, u x j)^2) =
      ∑ j ∈ s, ∑ l ∈ s, μ.mean (fun x => u x j * u x l) := by
  simp only [sq, sum_mul_sum, Law.mean_sum]
omit [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_sq_sum_le (μ : Law Ω) (s : Finset J) (u : Ω → J → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (diag : ∀ j ∈ s, μ.mean (fun x => u x j * u x j) ≤ 1)
    (off : ∀ j ∈ s, ∀ l ∈ s, j ≠ l → μ.mean (fun x => u x j * u x l) ≤ δ) :
    μ.mean (fun x => (∑ j ∈ s, u x j)^2) ≤ (s.card : ℝ) + (s.card : ℝ)^2 * δ := by
  rw [mean_sq_sum]
  calc
    _ ≤ ∑ _j ∈ s, (1 + s.card * δ) := by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ l ∈ s, ((if j = l then (1:ℝ) else 0) + δ) := by
          apply sum_le_sum
          intro l hl
          by_cases he : j = l
          · subst l
            simpa using (diag j hj).trans (le_add_of_nonneg_right hδ)
          · simpa [he] using off j hj l hl he
        _ = _ := by simp [sum_add_distrib, hj]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_compare (μ ν : Law Ω) (f g : Ω → ℝ) {p ε : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hε : 0 ≤ ε)
    (hf : |ν.mean f - μ.mean f| ≤ ε) (hg : |ν.mean g - μ.mean g| ≤ ε)
    (hfg : ν.mean (fun x => f x * g x) - μ.mean (fun x => f x * g x) ≤ ε) :
    ν.mean (fun x => (f x - p) * (g x - p)) ≤
      μ.mean (fun x => (f x - p) * (g x - p)) + 3 * ε := by
  rw [centered_product, centered_product]
  have hu := mul_le_mul_of_nonneg_right hp.2 hε
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hf).1 hp.1
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hg).1 hp.1
  linarith only [hfg, hu, h₁, h₂]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_marginals (ν : Law Ω) (f g : Ω → ℝ) {a b ε : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hε : 0 ≤ ε)
    (hf : |ν.mean f - a| ≤ ε) (hg : |ν.mean g - b| ≤ ε)
    (hfg : ν.mean (fun x => f x * g x) - a * b ≤ ε) :
    ν.mean (fun x => (f x - a) * (g x - b)) ≤ 3 * ε := by
  rw [centered_product]
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hf).1 hb.1
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hg).1 ha.1
  linarith only [hfg, h₁, h₂, mul_le_mul_of_nonneg_right ha.2 hε,
    mul_le_mul_of_nonneg_right hb.2 hε]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rowErr_le (ν : Law Ω) (B : Ω → I → J → ℝ) (h : J → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ x i j, B x i j ∈ Set.Icc 0 1)
    (hh : ∀ j, h j / (Fintype.card I : ℝ) ∈ Set.Icc 0 1)
    (hf : ∀ i j, |ν.mean (fun x => B x i j) - h j / (Fintype.card I : ℝ)| ≤ ε)
    (hfg : ∀ i j l, j ≠ l → |ν.mean (fun x => B x i j * B x i l) -
        h j / (Fintype.card I : ℝ) * (h l / (Fintype.card I : ℝ))| ≤ ε) :
    ν.mean (fun x => rowErr (B x) h) ≤ (Fintype.card I : ℝ) *
      ((Fintype.card J : ℝ) + (Fintype.card J : ℝ)^2 * (3 * ε)) := by
  simp only [rowErr, target, ← sum_sub_distrib, Law.mean_sum]
  have ht : (Fintype.card I : ℝ) *
      ((Fintype.card J : ℝ) + (Fintype.card J : ℝ)^2 * (3 * ε)) =
      ∑ _ : I, (((univ : Finset J).card : ℝ) + ((univ : Finset J).card : ℝ)^2 * (3 * ε)) := by
    rw [sum_const, nsmul_eq_mul, card_univ, card_univ]
  rw [ht]
  apply sum_le_sum
  intro i _
  apply mean_sq_sum_le _ _ _ (by positivity : 0 ≤ 3 * ε)
  · exact fun j _ => diag_le_one ν _ _ (fun x => hb x i j) (hh j)
  · exact fun j _ l _ hne => centered_marginals ν _ _ (hh j) (hh l) hε
      (hf i j) (hf i l) ((le_abs_self _).trans (hfg i j l hne))
variable [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem internal_sub_eq (A : I → I → ℝ) (i : I) (p : ℝ) :
    internal A i - ((Fintype.card I : ℝ) - 1) * p = ∑ l ∈ univ.erase i, (A i l - p) := by
  have n : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [internal, sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ i), card_univ,
    nsmul_eq_mul, Nat.cast_sub n, Nat.cast_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem intErr_compare (μ ν : Law Ω) (A : Ω → I → I → ℝ) {p ε : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hε : 0 ≤ ε)
    (hf : ∀ i l, l ≠ i → |ν.mean (fun x => A x i l) - μ.mean (fun x => A x i l)| ≤ ε)
    (hfg : ∀ i l j, l ≠ i → j ≠ i →
      |ν.mean (fun x => A x i l * A x i j) - μ.mean (fun x => A x i l * A x i j)| ≤ ε) :
    ν.mean (fun x => intErr (A x) p) ≤ μ.mean (fun x => intErr (A x) p)
      + (Fintype.card I : ℝ)^3 * (3 * ε) := by
  simp only [intErr, internal_sub_eq, Law.mean_sum, mean_sq_sum]
  have cost : (Fintype.card I : ℝ)^3 * (3 * ε) =
      ∑ _ : I, (Fintype.card I : ℝ)^2 * (3 * ε) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [cost, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let s := univ.erase i
  have hcard : (s.card : ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ s
  have hsum : (∑ _ ∈ s, ∑ _ ∈ s, 3 * ε) ≤ (Fintype.card I : ℝ)^2 * (3 * ε) := by
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← sq]
    gcongr
  apply le_trans _ (add_le_add (le_refl _) hsum)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro l hl
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have hli := (mem_erase.mp hl).1
  have hji := (mem_erase.mp hj).1
  exact centered_compare μ ν _ _ hp hε (hf i l hli) (hf i j hji)
    ((le_abs_self _).trans (hfg i l j hli hji))
end
end Moment
end Bounty.Regular82
end SourceMomentVariance
section SourceMomentMarkov
namespace Bounty.Regular82
namespace Moment
open Finset Selection
open scoped Classical
noncomputable section
variable {Ω I J U : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem edit_comparison (μ ν : Law Ω) (E : Ω → Prop) (R : Ω → ℝ)
    {ε : ℝ} (hR : ∀ x, R x ≤ 2)
    (hE : |ν.prob E - ∑ x, μ.wt x * (if E x then 1 else 0) * R x| ≤ ε) :
    ν.prob E ≤ 2 * μ.prob E + ε := by
  have h : (∑ x, μ.wt x * (if E x then 1 else 0) * R x) ≤ 2 * μ.prob E := by
    rw [Law.prob, Law.mean, mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (hR x) (mul_nonneg (μ.nonneg x)
      (by split <;> norm_num))
  linarith only [(abs_le.mp hE).2, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fail_le (μ ν : Law Ω) (E : U → Ω → Prop) (F : J → I → Ω → Prop)
    {α β ε : ℝ} (he : ∑ u, μ.prob (E u) ≤ α) (hf : ∀ j, ∑ i, μ.prob (F j i) ≤ β)
    (hE : ∀ u, ν.prob (E u) ≤ μ.prob (E u) + ε)
    (hF : ∀ j i, ν.prob (F j i) ≤ 2 * μ.prob (F j i) + ε) :
    ν.prob (fun x => (∃ u, E u x) ∨ ∃ j i, F j i x) ≤
      (α + Fintype.card U * ε) + Fintype.card J * (2 * β + Fintype.card I * ε) := by
  apply (ν.prob_or _ _).trans
  apply add_le_add
  · refine (ν.prob_exists E).trans ((sum_le_sum (fun u _ => hE u)).trans ?_)
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    exact add_le_add he le_rfl
  · refine (ν.prob_exists (fun j x => ∃ i, F j i x)).trans ?_
    rw [← card_univ (α := J), ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro j _
    refine (ν.prob_exists (F j)).trans ((sum_le_sum (fun i _ => hF j i)).trans ?_)
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf j) (by norm_num)) le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem markov (ν : Law Ω) (G : Ω → ℝ) (hG : ∀ x, 0 ≤ G x) {r : ℝ} (hr : 0 < r) :
    ν.prob (fun x => r ≤ G x) ≤ ν.mean G / r := by
  rw [le_div_iff₀ hr, Law.prob, ← Law.mean_mul]
  apply ν.mean_mono
  intro x
  by_cases h : r ≤ G x
  · simp [h]
  · simpa [h] using hG x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem select_clean (ν : Law Ω) (bad : Ω → Prop) (G : Ω → ℝ)
    {r b u : ℝ} (hr : 0 < r) (hb : ν.prob bad ≤ b)
    (hG : ∀ x, 0 ≤ G x) (hu : ν.mean G ≤ u) (hc : b + u / r < 1) :
    ∃ x, 0 < ν.wt x ∧ ¬bad x ∧ G x < r := by
  have hm := (markov ν G hG hr).trans (div_le_div_of_nonneg_right hu hr.le)
  have hp : 0 < ν.prob (fun x => ¬ (bad x ∨ r ≤ G x)) := by
    rw [ν.prob_not]
    exact sub_pos.mpr (lt_of_le_of_lt ((ν.prob_or _ _).trans (add_le_add hb hm)) hc)
  obtain ⟨x,hx,h⟩ := ν.prob_pos hp
  exact ⟨x, hx, fun h' => h (.inl h'), lt_of_not_ge fun h' => h (.inr h')⟩
end
end Moment
end Bounty.Regular82
end SourceMomentMarkov
section SourceMomentChoice
namespace Bounty.Regular82
namespace Moment
open Finset Selection
open scoped Classical
noncomputable section
variable {Ω I J U : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Comparison (μ ν : Law Ω) (A : Ω → I → I → ℝ) (B : Ω → I → J → ℝ)
    (E : U → Ω → Prop) (F : J → I → Ω → Prop) (h : J → ℝ) (ε : ℝ) : Prop where
  bank : ∀ u, ν.prob (E u) ≤ μ.prob (E u) + ε
  edit : ∀ j i, ν.prob (F j i) ≤ 2 * μ.prob (F j i) + ε
  bit : ∀ i j, |ν.mean (fun x => B x i j) - h j / (Fintype.card I : ℝ)| ≤ ε
  pair : ∀ i j l, j ≠ l → |ν.mean (fun x => B x i j * B x i l) -
    h j / (Fintype.card I : ℝ) * (h l / (Fintype.card I : ℝ))| ≤ ε
  adj : ∀ i l, l ≠ i → |ν.mean (fun x => A x i l) - μ.mean (fun x => A x i l)| ≤ ε
  wedge : ∀ i l j, l ≠ i → j ≠ i →
    |ν.mean (fun x => A x i l * A x i j) - μ.mean (fun x => A x i l * A x i j)| ≤ ε
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cost (t k u α β D ε R : ℝ) : ℝ :=
  (α + u * ε) + k * (2 * β + t * ε) +
    (2 * ((D + t^3 * (3 * ε)) + t * (k + k^2 * (3 * ε)))) / R^2
variable [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose (μ ν : Law Ω) (A : Ω → I → I → ℝ) (B : Ω → I → J → ℝ)
    (E : U → Ω → Prop) (F : J → I → Ω → Prop) (h : J → ℝ)
    {p ε α β D R d δ : ℝ}
    (hI : 0 < Fintype.card I) (hp : p ∈ Set.Icc 0 1) (hε : 0 ≤ ε) (hR : 0 < R)
    (hA : ∀ x i l, A x i l ∈ Set.Icc 0 1) (hB : ∀ x i j, B x i j ∈ Set.Icc 0 1)
    (hh : ∀ j, h j / (Fintype.card I : ℝ) ∈ Set.Icc 0 1)
    (hd : |d - ((Fintype.card J : ℝ) + Fintype.card I)/2| ≤ 1)
    (hw : ∀ j, |h j - (Fintype.card I : ℝ)/2| ≤ δ)
    (hc : (Fintype.card J : ℝ) * δ ≤ (Fintype.card I : ℝ)^2)
    (hexact : ∀ x, 0 < ν.wt x → ∀ j, ∑ i, B x i j = h j)
    (he : ∑ u, μ.prob (E u) ≤ α) (hf : ∀ j, ∑ i, μ.prob (F j i) ≤ β)
    (hD : μ.mean (fun x => intErr (A x) p) ≤ D)
    (hcomp : Comparison μ ν A B E F h ε)
    (hcost : cost (Fintype.card I) (Fintype.card J) (Fintype.card U) α β D ε R < 1) :
    ∃ x, 0 < ν.wt x ∧ (∀ u, ¬E u x) ∧ (∀ j i, ¬F j i x) ∧
      (∀ j, ∑ i, B x i j = h j) ∧ |avg (deficit d (A x) (B x))| ≤ 4 * Fintype.card I ∧
      ∑ i, (deficit d (A x) (B x) i - avg (deficit d (A x) (B x)))^2 ≤ R^2 := by
  have hi := (intErr_compare μ ν A hp hε hcomp.adj hcomp.wedge).trans
    (add_le_add hD le_rfl)
  have hj := rowErr_le ν B h hε hB hh hcomp.bit hcomp.pair
  let G := fun x => 2 * (intErr (A x) p + rowErr (B x) h)
  have hG (x : Ω) : 0 ≤ G x := by
    unfold G intErr rowErr
    positivity
  have hu := mul_le_mul_of_nonneg_left (add_le_add hi hj) (by norm_num : (0:ℝ) ≤ 2)
  rw [← Law.mean_add, ← Law.mul_mean] at hu
  have hb := fail_le μ ν E F he hf hcomp.bank hcomp.edit
  obtain ⟨x,hx,hclean,hsq⟩ := select_clean ν _ G (sq_pos_of_pos hR) hb hG hu hcost
  exact ⟨x, hx, fun u h' => hclean (.inl ⟨u,h'⟩), fun j i h' => hclean (.inr ⟨j,i,h'⟩),
    hexact x hx, avg_deficit_le hI _ _ h (hA x) (hexact x hx) hd hw hc,
    (centered_deficit_le hI d p (A x) (B x) h).trans hsq.le⟩
end
end Moment
end Bounty.Regular82
end SourceMomentChoice
section SourceMomentCompare
namespace Bounty.Regular82
namespace Moment
open Finset Selection
open scoped Classical
noncomputable section
variable {Ω I J U : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Inversion (μ : Law Ω) (C : Ω → Prop) (b ε : ℝ)
    (A : Ω → I → I → ℝ) (B : Ω → I → J → ℝ)
    (E : U → Ω → Prop) (F : J → I → Ω → Prop) (h : J → ℕ) : Prop where
  bank : ∀ u, Numerator μ C b ε (eventTest (E u)) (fun _ => 1)
  edit : ∀ j i, Numerator μ C b ε (eventTest (F j i))
    (fun x => ratio (Fintype.card I) (h j) (B x i j))
  bit : ∀ i j, Numerator μ C b ε (fun x => B x i j)
    (fun x => ratio (Fintype.card I) (h j) (B x i j))
  pair : ∀ i j l, j ≠ l → Numerator μ C b ε (fun x => B x i j * B x i l)
    (fun x => ratio (Fintype.card I) (h j) (B x i j) *
      ratio (Fintype.card I) (h l) (B x i l))
  adj : ∀ i l, l ≠ i → Numerator μ C b ε (fun x => A x i l) (fun _ => 1)
  wedge : ∀ i l j, l ≠ i → j ≠ i →
    Numerator μ C b ε (fun x => A x i l * A x i j) (fun _ => 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Signs (μ : Law Ω) (B : Ω → I → J → ℝ) (δ : ℝ) : Prop where
  single : ∀ i j, |μ.mean (fun x => signOf (B x i j))| ≤ δ
  pair : ∀ i j l, j ≠ l →
    |μ.mean (fun x => signOf (B x i j) * signOf (B x i l))| ≤ δ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem proportion {t n : ℕ} (ht : 0 < t) (hn : n ≤ t) :
    (n:ℝ)/t ∈ Set.Icc 0 1 :=
  ⟨by positivity, (div_le_one (by positivity : (0:ℝ) < t)).mpr (by exact_mod_cast hn)⟩
omit [Fintype J] [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compare_after_count (μ : Law Ω) (C : Ω → Prop)
    (A : Ω → I → I → ℝ) (B : Ω → I → J → ℝ)
    (E : U → Ω → Prop) (F : J → I → Ω → Prop) (h : J → ℕ)
    {b η ε δ : ℝ} (hI : 0 < Fintype.card I) (hb : 0 < b) (hη : η < 1) (hδ : 0 ≤ δ)
    (hA : ∀ x i l, A x i l ∈ Set.Icc 0 1) (hB : ∀ x i j, B x i j = 0 ∨ B x i j = 1)
    (hh : ∀ j, h j ≤ Fintype.card I)
    (hm : |Fourier.eventMass μ.wt C / b - 1| ≤ η)
    (hs : Signs μ B δ) (hn : Inversion μ C b ε A B E F h) :
    Comparison μ (post μ C (Fourier.positive_mass μ.wt C hb hη hm))
      A B E F (fun j => h j) (η + ε + 3 * δ) := by
  let ν := post μ C (Fourier.positive_mass μ.wt C hb hη hm)
  have hp (j) := proportion hI (hh j)
  have hbase : η + ε ≤ η + ε + 3 * δ := by linarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro u
    have hk : |ν.prob (E u) - μ.prob (E u)| ≤ η + ε :=
      numerator_plain μ C hb hη hm _ (eventTest_le (E u)) (hn.bank u)
    change ν.prob (E u) ≤ _
    linarith only [(abs_le.mp hk).2,hbase]
  · intro j i
    let R := fun x => ratio (Fintype.card I) (h j) (B x i j)
    have hk := numerator_compare μ C hb hη hm _ R (eventTest_le (F j i)) (hn.edit j i)
    exact edit_comparison μ ν (F j i) R (fun x => ratio_le_two hI (hh j) (hB x i j))
      (hk.trans hbase)
  · intro i j
    let R := fun x => ratio (Fintype.card I) (h j) (B x i j)
    have hk := numerator_compare μ C hb hη hm _ R
      (fun x => unit_abs (bit_mem (hB x i j))) (hn.bit i j)
    have hr (x) (hx : B x i j = 1) : R x = 2 * ((h j : ℝ)/Fintype.card I) := by
      simpa [R,hx] using ratio_one hI (hh j)
    exact (bit_compare μ ν _ R (hp j) (fun x => hB x i j) hr
      (hs.single i j) hk).trans (by linarith)
  · intro i j l hne
    let R := fun x => ratio (Fintype.card I) (h j) (B x i j) *
      ratio (Fintype.card I) (h l) (B x i l)
    have hk := numerator_compare μ C hb hη hm _ R
      (fun x => unit_mul (bit_mem (hB x i j)) (bit_mem (hB x i l))) (hn.pair i j l hne)
    have hr (x) (hx : B x i j = 1) (hy : B x i l = 1) :
        R x = (2 * ((h j : ℝ)/Fintype.card I)) * (2 * ((h l : ℝ)/Fintype.card I)) := by
      unfold R
      rw [hx,hy,ratio_one hI (hh j),ratio_one hI (hh l)]
    exact bit_pair_compare μ ν _ _ R (hp j) (hp l)
      (fun x => hB x i j) (fun x => hB x i l) hr
      (hs.single i j) (hs.single i l) (hs.pair i j l hne) hk
  · intro i l hli
    exact (numerator_plain μ C hb hη hm _ (fun x => unit_abs (hA x i l))
      (hn.adj i l hli)).trans hbase
  · intro i l j hli hji
    exact (numerator_plain μ C hb hη hm _ (fun x => unit_mul (hA x i l) (hA x i j))
      (hn.wedge i l j hli hji)).trans hbase
end
end Moment
end Bounty.Regular82
end SourceMomentCompare
section SourceFourierAssignments
namespace Bounty.Regular82.Fourier
open Finset
open scoped Classical symmDiff
noncomputable section
variable {I H J : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Pattern (I H J : Type*) := I ⊕ H → Finset J
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Code (I J : Type*) := Finset J × (I → Finset J) × Finset J
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Leading (T : Finset J) (A : Pattern I H J) : Prop :=
  (∀ i, A (.inl i) = ∅) ∧ (∀ i, A (.inr i) ⊆ T)
variable [Fintype I] [Nonempty I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def anchor (A : Pattern I H J) : I :=
  Classical.choose (exists_min_image univ (fun i : I => (A (.inl i)).card) univ_nonempty)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem anchor_min (A : Pattern I H J) (i : I) :
    (A (.inl (anchor A))).card ≤ (A (.inl i)).card :=
  (Classical.choose_spec
    (exists_min_image univ (fun i : I => (A (.inl i)).card) univ_nonempty)).2 i (mem_univ i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ref (A : Pattern I H J) : Finset J := A (.inl (anchor A))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def marked (A : Pattern I H J) (i : H) : Finset J := A (.inr i) ∆ ref A
variable [Fintype H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def code (T : Finset J) (A : Pattern I H J) : Code I J :=
  (ref A, fun i => A (.inl i) ∆ ref A, (univ.biUnion (marked A)) \ T)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem code_injective (T : Finset J) {A B : Pattern I H J}
    (hc : code T A = code T B) (hm : marked A = marked B) : A = B := by
  have he : ref A = ref B := congrArg Prod.fst hc
  funext i
  cases i with
  | inl i =>
    have h : A (.inl i) ∆ ref A = B (.inl i) ∆ ref B :=
      congrArg (fun c : Code I J => c.2.1 i) hc
    rw [he] at h
    exact symmDiff_left_injective _ h
  | inr i =>
    have h := congrFun hm i
    unfold marked at h
    rw [he] at h
    exact symmDiff_left_injective _ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def nullCode (I J : Type*) : Code I J := (∅, fun _ => ∅, ∅)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem code_eq_null (T : Finset J) (A : Pattern I H J) :
    code T A = nullCode I J ↔ Leading T A := by
  constructor
  · intro h
    have hr : ref A = ∅ := congrArg Prod.fst h
    constructor
    · intro i
      have hs : A (.inl i) ∆ ref A = ∅ := congrArg (fun c : Code I J => c.2.1 i) h
      simpa [hr] using hs
    · intro i j hj
      by_contra hn
      have hempty : univ.biUnion (marked A) \ T = ∅ :=
        congrArg (fun c : Code I J => c.2.2) h
      have hmem : j ∈ univ.biUnion (marked A) \ T := by
        exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _,
          by simpa [marked, hr, mem_symmDiff] using hj⟩, hn⟩
      rw [hempty] at hmem
      exact notMem_empty _ hmem
  · rintro ⟨h₁,h₂⟩
    have hr : ref A = ∅ := h₁ _
    have hempty : univ.biUnion (marked A) \ T = ∅ := by
      apply sdiff_eq_empty_iff_subset.mpr
      intro j hj
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hj
      exact h₂ i (by simpa [marked, hr, mem_symmDiff] using hi)
    simp [code, nullCode, hempty, hr, h₁]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_subset (T : Finset J) (A : Pattern I H J) (i : H) :
    marked A i ⊆ (code T A).2.2 ∪ T := by
  intro j hj
  by_cases ht : j ∈ T
  · exact mem_union_right _ ht
  · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, hj⟩,ht⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_card (T : Finset J) (U : Finset (Pattern I H J)) (c : Code I J) :
    (U.filter fun A => code T A = c).card ≤
      (2 ^ (c.2.2.card + T.card)) ^ Fintype.card H := by
  let V := Fintype.piFinset (fun _ : H => (c.2.2 ∪ T).powerset)
  have h : (U.filter fun A => code T A = c).card ≤ V.card := by
    apply card_le_card_of_injOn marked
    · intro A hA
      have he := (mem_filter.mp hA).2
      apply Fintype.mem_piFinset.mpr
      intro i
      apply mem_powerset.mpr
      rw [← he]
      exact marked_subset T A i
    · intro A hA B hB hm
      exact code_injective T ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm) hm
  refine h.trans ?_
  simp only [V, Fintype.card_piFinset, card_powerset, prod_const, card_univ]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (card_union_le _ _)) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mult (A : Pattern I H J) (j : J) : ℕ := (univ.filter fun i => j ∈ A i).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def weight (A : Pattern I H J) : ℕ := ∑ i, (A i).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem code_size (T : Finset J) (A : Pattern I H J) :
    Fintype.card I * (code T A).1.card + (∑ i, ((code T A).2.1 i).card) ≤
      3 * weight A := by
  have hreg : (∑ i : I, (A (.inl i)).card) ≤ weight A := by
    unfold weight
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_right _ _
  have hmin : Fintype.card I * (ref A).card ≤ ∑ i : I, (A (.inl i)).card := by
    simpa [ref] using (sum_le_sum (s := (univ : Finset I)) (fun i _ => anchor_min A i))
  have hdev : (∑ i : I, (A (.inl i) ∆ ref A).card) ≤
      (∑ i : I, (A (.inl i)).card) + Fintype.card I * (ref A).card := by
    have h (i : I) : (A (.inl i) ∆ ref A).card ≤ (A (.inl i)).card + (ref A).card := by
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro j hj
      rcases mem_symmDiff.mp hj with h|h
      · exact mem_union_left _ h.1
      · exact mem_union_right _ h.1
    simpa [sum_add_distrib] using (sum_le_sum (s := univ) (fun i _ => h i))
  simp only [code]
  omega
variable [Fintype J]
omit [Nonempty I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_mult (A : Pattern I H J) : ∑ j, mult A j = weight A := by
  unfold mult weight
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [← card_filter]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_size (T : Finset J) (A : Pattern I H J) :
    (code T A).2.2.card ≤ ∑ j, if mult A j = 0 then 0 else 1 := by
  have he : (∑ j, if mult A j = 0 then 0 else 1) =
      (univ.filter fun j => mult A j ≠ 0).card := by
    rw [card_filter]
    simp
  rw [he]
  apply card_le_card
  intro j hj
  obtain ⟨i,_, hi⟩ := mem_biUnion.mp (mem_sdiff.mp hj).1
  refine mem_filter.mpr ⟨mem_univ _, card_ne_zero.mpr ?_⟩
  rcases mem_symmDiff.mp hi with h|h
  · exact ⟨.inr i, mem_filter.mpr ⟨mem_univ _, h.1⟩⟩
  · exact ⟨.inl (anchor A), mem_filter.mpr ⟨mem_univ _, h.1⟩⟩
end
end Bounty.Regular82.Fourier
end SourceFourierAssignments
section SourceFourierAngular
namespace Bounty.Regular82.Fourier
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {I H J : Type*} [Fintype I] [Fintype H] [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def kernel (M : J → ℕ → ℂ) (A : Pattern I H J) : ℂ := ∏ j, M j (mult A j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem strengthen {α : Type*} {l : Filter α} {d b : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hb : 0 < b) (u : α → ℕ → ℝ) (t : α → ℕ)
    (hgeom : ∀ᶠ n in l, ∀ k : ℕ, 0 < k → k ≤ t n → u n k ≤ (d * d) ^ k)
    (hsmall : ∀ k : ℕ, 0 < k → Tendsto (fun n => u n k) l (𝓝 0)) :
    ∀ᶠ n in l, ∀ k : ℕ, 0 < k → k ≤ t n → u n k ≤ d ^ k * b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hd.le hd').eventually (gt_mem_nhds hb))
  have h : ∀ᶠ n in l, ∀ k ∈ range N, 0 < k → u n k ≤ d ^ k * b := by
    refine (eventually_all_finset _).mpr ?_
    intro k _
    by_cases hk : 0 < k
    · exact ((hsmall k hk).eventually
        (gt_mem_nhds (show 0 < d ^ k * b by positivity))).mono (fun _ hn _ => le_of_lt hn)
    · exact Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [hgeom, h] with n hn hs
  intro k hk hkt
  rcases lt_or_ge k N with hlt|hle
  · exact hs _ (mem_range.mpr hlt) hk
  · refine (hn k hk hkt).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_of_lt (hN _ hle)) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_bound (M : J → ℕ → ℂ) (A : Pattern I H J)
    {C a b : ℝ} (hC : 1 ≤ C)
    (hzero : ∀ j, ‖M j 0‖ ≤ C)
    (hpos : ∀ j l, 0 < l → l ≤ Fintype.card (I ⊕ H) → ‖M j l‖ ≤ (a ^ 3) ^ l * b) :
    ‖kernel M A‖ ≤ C ^ Fintype.card J *
      (a ^ (3 * weight A) * b ^ (∑ j, if mult A j = 0 then 0 else 1 : ℕ)) := by
  rw [kernel, norm_prod]
  calc
    _ ≤ ∏ j, C * ((a ^ 3) ^ mult A j * b ^ (if mult A j = 0 then 0 else 1 : ℕ)) := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      by_cases h : mult A j = 0
      · simpa [h] using hzero j
      · have he := hpos j _ (Nat.pos_of_ne_zero h) (card_le_univ _)
        rw [if_neg h, pow_one]
        exact he.trans (le_mul_of_one_le_left ((norm_nonneg _).trans he) hC)
    _ = _ := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ,
        prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, sum_mult, pow_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_uniform (M : J → ℕ → ℂ) (A : Pattern I H J)
    {C : ℝ} (hzero : ∀ j l, l ≤ Fintype.card (I ⊕ H) → ‖M j l‖ ≤ C) :
    ‖kernel M A‖ ≤ C ^ Fintype.card J := by
  rw [kernel, norm_prod]
  exact (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun j _ => hzero j (mult A j) (card_le_univ _))).trans (by simp)
end
end Bounty.Regular82.Fourier
end SourceFourierAngular
section SourceFourierCore
namespace Bounty.Regular82.Fourier
open Finset
open scoped Classical
noncomputable section
variable {Ω F Z I : Type*} [Fintype Ω] [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def slice (w : Ω → ℝ) (S : Ω → F) (s : F) (f : Ω → ℝ) : ℝ :=
  ∑ x, if S x = s then w x * f x else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mass (w : Ω → ℝ) (S : Ω → F) (s : F) : ℝ :=
  slice w S s (fun _ => 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cond (w : Ω → ℝ) (S : Ω → F) (s : F) (f : Ω → ℝ) : ℝ :=
  slice w S s f / mass w S s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_slice_le (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (S : Ω → F) (s : F)
    (f : Ω → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |slice w S s f| ≤ mass w S s := by
  unfold mass slice
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  split
  · rw [abs_mul, abs_of_nonneg (hw x)]
    exact mul_le_mul_of_nonneg_left (hf x) (hw x)
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_cond_le (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (S : Ω → F) (s : F)
    (hm : 0 < mass w S s) (f : Ω → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |cond w S s f| ≤ 1 := by
  rw [cond, abs_div, abs_of_pos hm, div_le_one hm]
  exact abs_slice_le w hw S s f hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem orthogonal [AddGroup Z] (χ : Z → F → ℝ) (s : F)
    (hmul : ∀ z u x, χ (z + u) x = χ z x * χ u x)
    (hunit : ∀ z, χ z s * χ z s = 1)
    (hsep : ∀ y, y ≠ s → ∃ u, χ u s * χ u y ≠ 1) (y : F) :
    ∑ z, χ z s * χ z y = if y = s then (Fintype.card Z : ℝ) else 0 := by
  split
  · subst y
    simp [hunit]
  next hy =>
    obtain ⟨u, hu⟩ := hsep y hy
    let a := ∑ z, χ z s * χ z y
    have h : a * (χ u s * χ u y) = a := by
      unfold a
      rw [sum_mul]
      refine (sum_congr rfl (g := fun z => χ (z + u) s * χ (z + u) y) ?_).trans ?_
      · intro z _
        rw [hmul, hmul]
        ring
      · exact Equiv.sum_comp (Equiv.addRight u) (fun z => χ z s * χ z y)
    exact (mul_eq_zero.mp (show a * (χ u s * χ u y - 1) = 0 by
      rw [mul_sub, h, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr hu)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restore (w : Ω → ℝ) (S : Ω → F) (s : F) (f : Ω → ℝ)
    (χ : Z → F → ℝ) (q : ℝ) (hq : q ≠ 0)
    (horth : ∀ y, ∑ z, χ z s * χ z y = if y = s then q else 0)
    (a : Z → ℝ) (ha : ∀ z, a z = ∑ x, w x * f x * χ z (S x)) :
    (∑ z, χ z s * a z) / (q * mass w S s) = cond w S s f := by
  have h : ∑ z, χ z s * a z = q * slice w S s f := by
    simp only [ha, mul_sum]
    rw [sum_comm]
    unfold slice
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro x _
    calc
      _ = (∑ z, χ z s * χ z (S x)) * (w x * f x) := by
        rw [sum_mul]
        exact sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [horth]; split <;> simp
  rw [h, mul_div_mul_left _ _ hq]
  rfl
variable [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def kept (a : I → Z → ℝ) (δ : ℝ) (z : Z) : Prop := ∀ i, δ < |a i z|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def clipped (a : I → Z → ℝ) (δ : ℝ) (z : Z) : ℝ :=
  if kept a δ z then ∏ i, a i z else 0
omit [Fintype Z] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pointwise_loss (a : I → Z → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (z : Z) :
    |(∏ i, a i z) - clipped a δ z| ≤
      ∑ i, δ * ∏ j ∈ univ.erase i, |a j z| := by
  have hn : ∀ i ∈ (univ : Finset I), 0 ≤ δ * ∏ j ∈ univ.erase i, |a j z| :=
    fun _ _ => mul_nonneg hδ (prod_nonneg (fun _ _ => abs_nonneg _))
  unfold clipped
  split
  · rw [sub_self, abs_zero]
    exact sum_nonneg hn
  next h =>
    unfold kept at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    refine le_trans ?_ (single_le_sum hn (mem_univ i))
    rw [sub_zero, abs_prod, ← mul_prod_erase _ _ (mem_univ i)]
    exact mul_le_mul_of_nonneg_right hi (prod_nonneg (fun _ _ => abs_nonneg _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem missing_loss (a : I → Z → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (M : ℝ)
    (hM : ∀ i, ∑ z, ∏ j ∈ univ.erase i, |a j z| ≤ M)
    (u : Z → ℝ) (hu : ∀ z, |u z| ≤ 1) :
    |(∑ z, u z * ∏ i, a i z) - ∑ z, u z * clipped a δ z| ≤
      Fintype.card I * (δ * M) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ z, ∑ i, δ * ∏ j ∈ univ.erase i, |a j z| := by
      refine sum_le_sum ?_
      intro z _
      rw [← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hu z)).trans (pointwise_loss a δ hδ z)
    _ ≤ ∑ _i : I, δ * M := by
      rw [sum_comm]
      refine sum_le_sum ?_
      intro i _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hM i) hδ
    _ = _ := by simp
end
end Bounty.Regular82.Fourier
end SourceFourierCore
