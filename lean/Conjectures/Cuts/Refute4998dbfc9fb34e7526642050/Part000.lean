import Mathlib

/-
Erdős 322, official accepted source credited to Sam.
https://conjectures.io/results/fb5a0508-d2f1-4611-a899-306847407acd
Original SHA256: 1cb189b322b02f17c23662ac9448652742a8fff1d645ade122416f0227431af2
Reused OpenAI math portions: Apache-2.0, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Original author and license notices retained in the accepted-source archive.
-/

namespace Erdos322Aux
abbrev rootAlias02 := @IntermediateField.adjoin_le_iff
abbrev rootAlias03 := @IntermediateField.subset_adjoin
abbrev rootAlias04 := @MvPolynomial.algebraMap_apply
abbrev rootAlias05 := @IntermediateField.finrank_bot
abbrev rootAlias06 := @IntermediateField.intCast_mem
abbrev rootAlias07 := @IntermediateField.inclusion
abbrev rootAlias08 := @IntermediateField.map_sup
abbrev rootAlias09 := @IntermediateField.adjoin
abbrev rootAlias11 := @MvPolynomial.coeff_mul
abbrev rootAlias13 := @MvPolynomial.ext_iff
abbrev rootAlias14 := @Matrix.smul_apply
abbrev rootAlias15 := @Finsupp.add_apply
abbrev rootAlias17 := @Matrix.zero_apply
abbrev rootAlias18 := @Matrix.sub_apply
abbrev rootAlias19 := @Matrix.add_apply
abbrev rootAlias22 := @norm_sum_le
abbrev rootAlias23 := @map_ne_zero
abbrev rootAlias25 := @map_zero
abbrev rootAlias27 := @map_prod
abbrev rootAlias29 := @map_mul
abbrev rootAlias30 := @map_one
abbrev rootAlias31 := @map_add
abbrev rootAlias32 := @funext
abbrev rootAlias34 := @Finite
abbrev rootAlias35 := @id
abbrev rootLengthToList := @Multiset.length_toList
end Erdos322Aux

namespace Erdos322
noncomputable def representationCount (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)).card
end Erdos322

open Multiset

namespace Port322
section Source270
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Port := Fin 4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Dart (V : Type) := V × Port
variable {I V W α β : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev onDart (f : V → W) (d : Dart V) : Dart W := (f d.1, d.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Map (V : Type) where
  flip : Dart V → Dart V
  involutive : Function.Involutive flip
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Env (α : Type) where
  self : α
  nbr : Port → α × Port
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Env.map (f : α → β) (e : Env α) : Env β := ⟨f e.self, fun i => onDart f (e.nbr i)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Env.self_map (f : α → β) (e : Env α) : (e.map f).self = f e.self := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Env.nbr_map (f : α → β) (e : Env α) (i : Port) :
    (e.map f).nbr i = (f (e.nbr i).1, (e.nbr i).2) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Env.equiv : Env α ≃ α × (Port → α × Port) where
  toFun e := (e.self, e.nbr)
  invFun p := ⟨p.1, p.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Map.ext {G H : Map V} (e : G.flip = H.flip) : G = H := by
  cases G
  cases H
  cases e
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Env.ext {e e' : Env α} (h : e.self = e'.self) (k : e.nbr = e'.nbr) : e = e' := by
  cases e
  cases e'
  cases h
  cases k
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Env.finite [Finite α] : Finite (Env α) := Finite.of_equiv _ Env.equiv.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Env.card : Nat.card (Env α) = Nat.card α * (Nat.card α * 4)^4 := by
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_fun, Nat.card_prod, Nat.card_fin]
namespace Map
variable (G : Map V)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flip_flip (d : Dart V) : G.flip (G.flip d) = d := G.involutive d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def env (L : V → α) (v : V) : Env α := ⟨L v, fun i => onDart L (G.flip (v, i))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem env_self (L : V → α) (v : V) : (G.env L v).self = L v := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem env_nbr (L : V → α) (v : V) (i : Port) :
    (G.env L v).nbr i = (L (G.flip (v, i)).1, (G.flip (v, i)).2) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem env_map (L : V → α) (f : α → β) (v : V) :
    (G.env L v).map f = G.env (fun v => f (L v)) v := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Adj (x y : V) := ∃ i, (G.flip (x, i)).1 = y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Reach := Relation.ReflTransGen G.Adj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Preconn := ∀ x y, G.Reach x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adj_flip (d : Dart V) : G.Adj d.1 (G.flip d).1 := ⟨d.2, rfl⟩
variable {G} {x y z : V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Adj.reach (h : G.Adj x y) : G.Reach x y := .tail .refl h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reach_flip (G : Map V) (d : Dart V) : G.Reach d.1 (G.flip d).1 := (G.adj_flip d).reach
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Adj.symm (h : G.Adj x y) : G.Adj y x := by
  rcases h with ⟨i, rfl⟩
  simpa [G.flip_flip] using G.adj_flip (G.flip (x, i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Reach.refl (x : V) : G.Reach x x := Relation.ReflTransGen.refl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reach_refl (G : Map V) (x : V) : G.Reach x x := .refl x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Reach.trans (h : G.Reach x y) (h' : G.Reach y z) : G.Reach x z :=
  Relation.ReflTransGen.trans h h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Reach.induct (h : G.Reach x y) {P : V → Prop} (base : P x)
    (step : ∀ (v : V) (i : Port), P v → P (G.flip (v, i)).1) : P y := by
  induction h with
  | refl => exact base
  | tail _ s ih =>
    rcases s with ⟨i, rfl⟩
    exact step _ i ih
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Reach.symm (h : G.Reach x y) : G.Reach y x :=
  h.induct (P := (G.Reach · x)) (.refl _) fun v i hv => (G.adj_flip (v, i)).symm.reach.trans hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Reach.map (h : G.Reach x y) {H : Map W} (f : V → W)
    (he : ∀ d, H.Reach (f d.1) (f (G.flip d).1)) :
    H.Reach (f x) (f y) :=
  h.induct (P := fun y => H.Reach (f x) (f y)) (.refl _) fun v i hv => hv.trans (he (v, i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Reach.const (h : G.Reach x y) (f : V → α)
    (hc : ∀ d, f d.1 = f (G.flip d).1) : f x = f y :=
  h.induct (P := fun y => f x = f y) rfl fun v i hv => hv.trans (hc (v, i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def induce (G : Map V) (p : V → Prop) : Map (Subtype p) := by
  classical
  let f : Dart (Subtype p) → Dart (Subtype p) :=
    fun d => if h : p (G.flip (d.1, d.2)).1 then
      (⟨(G.flip (d.1, d.2)).1, h⟩, (G.flip (d.1, d.2)).2)
    else d
  refine ⟨f, fun d => ?_⟩
  rcases d with ⟨⟨x, hx⟩, i⟩
  by_cases h : p (G.flip (x, i)).1 <;> simp [f, h, hx, G.flip_flip]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem induce_flip_of_pos (G : Map V) (p : V → Prop) (d : Dart (Subtype p))
    (h : p (G.flip (d.1, d.2)).1) :
    (G.induce p).flip d = (⟨(G.flip (d.1, d.2)).1, h⟩, (G.flip (d.1, d.2)).2) := by
  simp [induce, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem induce_flip_of_neg (G : Map V) (p : V → Prop) (d : Dart (Subtype p))
    (h : ¬p (G.flip (d.1, d.2)).1) :
    (G.induce p).flip d = d := by
  simp [induce, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Part (G : Map V) (p : V → I) : Prop :=
  ∀ i, (G.induce (p · = i)).Preconn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rename (G : Map V) (e : V ≃ W) : Map W where
  flip d := onDart e (G.flip (e.symm d.1, d.2))
  involutive := fun d => by simp [onDart, G.flip_flip]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rename_flip (G : Map V) (e : V ≃ W) (d : Dart W) :
    (G.rename e).flip d = onDart e (G.flip (e.symm d.1, d.2)) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rename_flip_apply (G : Map V) (e : V ≃ W) (d : Dart V) :
    (G.rename e).flip (e d.1, d.2) = onDart e (G.flip d) := by simp [rename_flip]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rename_env (G : Map V) (e : V ≃ W) (L : W → α) (v : V) :
    (G.rename e).env L (e v) = G.env (L ∘ e) v := by
  simp [env, rename_flip, onDart]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Preconn.rename (h : G.Preconn) (e : V ≃ W) : (G.rename e).Preconn := by
  intro x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  apply (h x y).map e
  intro d
  simpa [rename_flip, onDart] using (G.rename e).reach_flip (e d.1, d.2)
end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source270
section Source271
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
variable {V : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Plane := ℚ × ℚ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wedge (x y : Plane) : ℚ := x.1 * y.2 - x.2 * y.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def area : List Plane → ℚ
  | [] => 0
  | p :: l => area l + wedge p l.sum
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def vertexArea (u : Dart V → Plane) (v : V) : ℚ :=
  area [u (v,0), u (v,1), u (v,2), u (v,3)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def totalArea (u : Dart V → Plane) : ℚ := ∑ᶠ v, vertexArea u v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Flow {A : Type} [AddCommGroup A]
    (G : Map V) (boundary : List (Dart V)) (u : Dart V → A) : Prop where
  sum (v : V) : ∑ p, u (v,p) = 0
  neg (d : Dart V) (hd : d ∉ boundary) : u (G.flip d) = - u d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Disk (G : Map V) (boundary : List (Dart V)) : Prop :=
  ∀ u : Dart V → Plane, G.Flow boundary u → totalArea u = area (boundary.map u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def OpenLift (G : Map V) (boundary : List (Dart V)) : Prop :=
  ∀ l : List Plane, l.length = boundary.length → l.sum = 0 →
    ∃ u, G.Flow boundary u ∧ boundary.map u = l ∧ totalArea u = area l
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Limited (G : Map V) (k : ℕ) : Prop :=
  ∃ test : (Dart V → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ u : Dart V → Plane,
    G.Flow [] u → test (fun d => (u d).1) = 0 → totalArea u = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Panel (G : Map V) {b : ℕ} (terminal : V → Option (Fin b)) : Prop where
  preconn : G.Preconn
  each (i : Fin b) : ∃! v, terminal v = some i
  stub (v : V) : terminal v ≠ none → G.flip (v,0) = (v,0)
  disk_of (r : Fin b → V) (hr : ∀ i, terminal (r i) = some i) :
    G.Disk (List.ofFn fun i => (r i,0))
namespace Panel
variable {G : Map V} {b : ℕ} {terminal : V → Option (Fin b)} (h : G.Panel terminal)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def root (i : Fin b) : V := (h.each i).exists.choose
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem terminal_root (i : Fin b) : terminal (h.root i) = some i :=
  (h.each i).exists.choose_spec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eq_root {v : V} {i : Fin b} (hv : terminal v = some i) : v = h.root i :=
  (h.each i).unique hv (h.terminal_root i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_injective : Function.Injective h.root :=
  fun i j e => Option.some.inj (by rw [← h.terminal_root, ← h.terminal_root, e])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flip_root (i : Fin b) : G.flip (h.root i,0) = (h.root i,0) :=
  h.stub _ (by simp [h.terminal_root])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem disk : G.Disk (List.ofFn fun i => (h.root i,0)) :=
  h.disk_of _ h.terminal_root
end Panel
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end Source271
section Source272
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
section Area
variable (x y z : Plane)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wedge_zero : wedge x 0 = 0 := by simp [wedge]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero_wedge : wedge 0 x = 0 := by simp [wedge]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wedge_self : wedge x x = 0 := by simp [wedge, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wedge_neg : wedge x (-y) = -wedge x y := by simp [wedge]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem neg_wedge : wedge (-x) y = -wedge x y := by simp [wedge]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wedge_flip : wedge y x = -wedge x y := by unfold wedge; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wedge_add : wedge x (y + z) = wedge x y + wedge x z := by simp [wedge]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add_wedge : wedge (x + y) z = wedge x z + wedge y z := by simp [wedge]; ring
variable (a b : List Plane)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem area_nil : area [] = 0 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem area_cons : area (x::a) = area a + wedge x a.sum := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem area_singleton : area [x] = 0 := by simp [area_cons, area_nil, wedge_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem area_cons_zero : area (0::a) = area a := by simp [area_cons, zero_wedge]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem area_append :
    area (a ++ b) = area a + area b + wedge a.sum b.sum := by
  induction a with
  | nil => simp [area_nil, zero_wedge]
  | cons _ _ ih =>
    simp only [List.cons_append, area_cons, ih, List.sum_append, wedge_add,
      List.sum_cons, add_wedge]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem area_append_closed (h : a.sum + b.sum = 0) :
    area (a ++ b) = area a + area b := by
  rw [area_append]
  simp [eq_neg_of_add_eq_zero_left h, neg_wedge, wedge_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem area_cycle (h : a.sum + b.sum = 0) : area (a ++ b) = area (b ++ a) := by
  rw [area_append_closed _ _ h, area_append_closed, add_comm]
  rwa [add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem area_cons_closed (h : x + a.sum = 0) : area (x::a) = area a := by
  simp [area_cons, eq_neg_of_add_eq_zero_left h, neg_wedge, wedge_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem area_reverse : area a.reverse = -area a := by
  induction a with
  | nil => simp [area_nil]
  | cons _ _ ih =>
    rw [List.reverse_cons, area_append, ih, area_singleton, area_cons,
      List.sum_reverse, List.sum_singleton, wedge_flip]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_map_neg : (a.map (-·)).sum = -a.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih, add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem area_map_neg : area (a.map (-·)) = area a := by
  induction a with
  | nil => simp [area_nil]
  | cons _ _ ih =>
    rw [List.map_cons, area_cons, ih, area_cons, sum_map_neg]
    simp [neg_wedge, wedge_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem area_append_zero : area (a ++ 0::b) = area (a ++ b) := by
  simp [area_append, area_cons_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem area_concat_zero : area (a ++ [0]) = area a := by simp [area_append, area_singleton, wedge_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem area_replicate_zero (n : ℕ) : area (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, area_cons_zero] using ih
end Area
section Flow
variable {V A : Type} [AddCommGroup A] {G : Map V} {b : List (Dart V)} {u : Dart V → A}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Flow.mono (h : G.Flow b u) {b' : List (Dart V)} (hsub : b ⊆ b') :
    G.Flow b' u := ⟨h.sum, fun d hd => h.neg d (mt (@hsub d) hd)⟩
variable [IsAddTorsionFree A]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Flow.zero (h : G.Flow b u) (d : Dart V) (hd : d ∉ b) (hs : G.flip d = d) :
    u d = 0 :=
  neg_eq_self.mp (by simpa [hs] using (h.neg d hd).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_internal_zero [DecidableEq V] [Fintype V]
    (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) :
    ∑ d ∈ b.toFinsetᶜ, u d = 0 := by
  refine Finset.sum_involution (fun d _ => G.flip d) ?_ ?_ ?_ (fun _ _ => G.flip_flip _)
  · intro d hd
    rw [hn d (by simpa using hd), add_neg_cancel]
  · intro d hd ne eq
    exact ne (neg_eq_self.mp (by simpa [eq] using (hn d (by simpa using hd)).symm))
  · simp only [Finset.mem_compl, List.mem_toFinset]
    intro d hd hm
    exact hd (by rwa [← G.flip_flip d, hs _ hm])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_boundary_eq [Fintype V] (hb : b.Nodup)
    (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) :
    (b.map u).sum = ∑ v : V, ∑ p, u (v,p) := by
  classical
  rw [← Fintype.sum_prod_type, ← Finset.sum_add_sum_compl b.toFinset,
    sum_internal_zero hs hn, add_zero, List.sum_toFinset _ hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Flow.boundary_sum [Finite V] (h : G.Flow b u) (hb : b.Nodup)
    (hs : ∀ d ∈ b, G.flip d = d) :
    (b.map u).sum = 0 := by
  let := Fintype.ofFinite V
  simp [sum_boundary_eq hb hs h.neg, h.sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Disk.closed (h : G.Disk b) (hs : ∀ d ∈ b, G.flip d = d) : G.Disk [] := by
  intro u hu
  have hb : b.map u = List.replicate b.length 0 := by
    rw [List.eq_replicate_iff]
    refine ⟨List.length_map .., ?_⟩
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact hu.zero _ (by simp) (hs d hd)
  rw [h u (hu.mono (by simp)), hb, area_replicate_zero]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Disk.limited (h : G.Disk b) (hs : ∀ d ∈ b, G.flip d = d) (k : ℕ) :
    G.Limited k :=
  ⟨0, fun u hu _ => h.closed hs u hu⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Panel.limited {n : ℕ} {terminal : V → Option (Fin n)}
    (h : G.Panel terminal) : G.Limited 0 := by
  apply h.disk.limited
  simp [h.flip_root]
end Flow
section Rename
variable {V W : Type} {G : Map V} {b : List (Dart V)} (e : V ≃ W)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totalArea_eq [Fintype V] (u : Dart V → Plane) :
    totalArea u = ∑ v, vertexArea u v :=
  finsum_eq_sum_of_fintype _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totalArea_comp (u : Dart W → Plane) :
    totalArea (u ∘ onDart e) = totalArea u :=
  finsum_comp_equiv e (f := vertexArea u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flow_rename_iff {A : Type} [AddCommGroup A] (u : Dart W → A) :
    (G.rename e).Flow (b.map (onDart e)) u ↔ G.Flow b (u ∘ onDart e) := by
  have hinj : Function.Injective (onDart e) :=
    fun _ _ h => by simpa [onDart] using congrArg (onDart e.symm) h
  constructor
  · intro h
    refine ⟨fun v => h.sum (e v), ?_⟩
    rintro ⟨v,p⟩ hd
    simp only [Function.comp_apply]
    rw [← rename_flip_apply]
    exact h.neg _ (mt (List.mem_map_of_injective hinj).mp hd)
  · intro h
    constructor
    · intro w
      obtain ⟨v,rfl⟩ := e.surjective w
      exact h.sum v
    · rintro ⟨w,p⟩ hd
      obtain ⟨v,rfl⟩ := e.surjective w
      rw [G.rename_flip_apply e (v,p)]
      exact h.neg (v,p) (fun hm => hd (List.mem_map_of_mem hm))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Disk.rename (h : G.Disk b) : (G.rename e).Disk (b.map (onDart e)) := by
  intro u hu
  rw [← totalArea_comp e, List.map_map]
  exact h _ ((flow_rename_iff e u).mp hu)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OpenLift.rename (h : G.OpenLift b) : (G.rename e).OpenLift (b.map (onDart e)) := by
  intro l hl hs
  obtain ⟨u, hu, he, ha⟩ := h l (by simpa using hl) hs
  have hc : (u ∘ onDart e.symm) ∘ onDart e = u := by funext d; simp [onDart]
  refine ⟨u ∘ onDart e.symm, ?_, ?_, ?_⟩
  · rwa [flow_rename_iff, hc]
  · rwa [List.map_map, hc]
  · rwa [totalArea_comp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Panel.rename {n : ℕ} {terminal : V → Option (Fin n)}
    (h : G.Panel terminal) : (G.rename e).Panel (terminal ∘ e.symm) := by
  refine ⟨h.preconn.rename e, fun i => ⟨e (h.root i), ?_, ?_⟩, ?_, ?_⟩
  · simpa using h.terminal_root i
  · intro w hw
    rw [← h.eq_root hw, e.apply_symm_apply]
  · intro w hw
    rw [rename_flip]
    simp [onDart, h.stub (e.symm w) hw]
  · intro r hr
    have := (h.disk_of (e.symm ∘ r) hr).rename e
    simpa [List.map_ofFn, Function.comp_def, onDart] using this
end Rename
section Join
variable {I : Type} {V B : I → Type}
    (G : (i : I) → Map (V i))
    (stub : (i : I) → B i → Dart (V i))
    (hinj : ∀ i, Function.Injective (stub i))
    (hfix : ∀ i s, (G i).flip (stub i s) = stub i s)
    (φ : Sigma B → Sigma B)
    (hinv : Function.Involutive φ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev embedDart (i : I) : Dart (V i) → Dart (Sigma V) :=
  onDart (Sigma.mk i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def embedStub (s : Sigma B) : Dart (Sigma V) :=
  embedDart s.1 (stub s.1 s.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def joinFlip (d : Dart (Sigma V)) : Dart (Sigma V) := by
  classical
  exact if h : (d.1.2,d.2) ∈ Set.range (stub d.1.1) then
    embedStub stub (φ ⟨d.1.1,h.choose⟩)
  else
    embedDart d.1.1 ((G d.1.1).flip (d.1.2,d.2))
include hinj in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem joinFlip_stub (s : Sigma B) :
    joinFlip G stub φ (embedStub stub s) = embedStub stub (φ s) := by
  classical
  have h := Set.mem_range_self (f := stub s.1) s.2
  unfold joinFlip
  split
  · change embedStub stub (φ ⟨s.1,h.choose⟩) = _
    rw [hinj _ h.choose_spec]
  · exact False.elim (by rename_i he; exact he h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem joinFlip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    joinFlip G stub φ (embedDart i d) = embedDart i ((G i).flip d) :=
  dite_eq_right hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dart_cases {P : Dart (Sigma V) → Prop}
    (h : ∀ i d, P (embedDart i d)) : ∀ d, P d :=
  fun d => h d.1.1 (d.1.2,d.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stub_cases {P : Dart (Sigma V) → Prop}
    (hs : ∀ s, P (embedStub stub s))
    (ho : ∀ i d, d ∉ Set.range (stub i) → P (embedDart i d)) : ∀ d, P d :=
  dart_cases fun i d => by
    by_cases hd : d ∈ Set.range (stub i)
    · obtain ⟨s,rfl⟩ := hd
      exact hs ⟨i,s⟩
    · exact ho i d hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def join : Map (Sigma V) where
  flip := joinFlip G stub φ
  involutive := by
    refine stub_cases stub ?_ ?_
    · intro s
      rw [joinFlip_stub G stub hinj, joinFlip_stub G stub hinj, hinv]
    · intro i d hd
      have he : (G i).flip d ∉ Set.range (stub i) := by
        rintro ⟨s,e⟩
        exact hd ⟨s, (G i).involutive.injective ((hfix i s).trans e)⟩
      rw [joinFlip_other _ _ _ _ _ hd, joinFlip_other _ _ _ _ _ he, flip_flip]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem join_flip_stub (s : Sigma B) :
    ((join G stub hinj hfix φ hinv)).flip (embedStub stub s) = embedStub stub (φ s) :=
  joinFlip_stub G stub hinj φ s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem join_flip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    ((join G stub hinj hfix φ hinv)).flip (embedDart i d) = embedDart i ((G i).flip d) :=
  joinFlip_other G stub φ i d hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem join_inner (i : I) {x y : V i} (h : (G i).Reach x y) : ((join G stub hinj hfix φ hinv)).Reach ⟨i,x⟩ ⟨i,y⟩ := by
  refine h.map _ ?_
  intro d
  by_cases hd : d ∈ Set.range (stub i)
  · obtain ⟨s,rfl⟩ := hd
    rw [hfix i s]
    exact Reach.refl _
  · have := ((join G stub hinj hfix φ hinv)).reach_flip (embedDart i d)
    rw [join_flip_other _ _ _ _ _ _ _ _ hd] at this
    exact this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def WiringReach : I → I → Prop :=
  Relation.ReflTransGen fun i j => ∃ s, (φ ⟨i,s⟩).1 = j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem join_reach_iff (conn : ∀ i, (G i).Preconn) (x y : Sigma V) :
    ((join G stub hinj hfix φ hinv)).Reach x y ↔ WiringReach φ x.1 y.1 := by
  constructor
  · have step : ∀ d, WiringReach φ d.1.1 (((join G stub hinj hfix φ hinv)).flip d).1.1 := by
      refine stub_cases stub ?_ ?_
      · intro s
        rw [join_flip_stub]
        exact .tail .refl ⟨s.2,rfl⟩
      · intro i d hd
        rw [join_flip_other _ _ _ _ _ _ _ _ hd]
        exact .refl
    intro h
    exact h.induct (P := fun y => WiringReach φ x.1 y.1) .refl
      fun v p ih => Relation.ReflTransGen.trans ih (step (v,p))
  · obtain ⟨j,y⟩ := y
    change WiringReach φ x.1 j → _
    intro h
    induction h with
    | refl =>
      exact join_inner _ _ _ _ _ _ x.1 (conn x.1 x.2 y)
    | @tail i j _ e ih =>
      obtain ⟨s,rfl⟩ := e
      have k := ((join G stub hinj hfix φ hinv)).reach_flip (embedStub stub ⟨i,s⟩)
      rw [join_flip_stub] at k
      exact ((ih _).trans k).trans (join_inner _ _ _ _ _ _ _ (conn _ _ _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem join_preconn_iff [∀ i, Nonempty (V i)] (conn : ∀ i, (G i).Preconn) :
    ((join G stub hinj hfix φ hinv)).Preconn ↔ ∀ i j, WiringReach φ i j :=
  ⟨fun h i j =>
    (join_reach_iff _ _ _ _ _ _ conn _ _).mp
      (h ⟨i,Classical.ofNonempty⟩ ⟨j,Classical.ofNonempty⟩),
   fun h x y => (join_reach_iff _ _ _ _ _ _ conn x y).mpr (h _ _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totalArea_sigma [Fintype I] [∀ i, Finite (V i)]
    (u : Dart (Sigma V) → Plane) :
    totalArea u = ∑ i, totalArea (u ∘ embedDart i) := by
  let : ∀ i, Fintype (V i) := fun _ => Fintype.ofFinite _
  simp only [totalArea_eq]
  exact Fintype.sum_sigma _
end Join
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end Source272
section Source273
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Function
namespace Map
variable {I V : Type}
open Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def arcs (G : Map V) (p : V → I) (s : Finset I) : Finset (I × I) :=
  (s ×ˢ s).filter fun z => z.1 ≠ z.2 ∧ ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_arcs (G : Map V) (p : V → I) (s : Finset I) (z : I × I) :
    z ∈ G.arcs p s ↔ z.1 ∈ s ∧ z.2 ∈ s ∧ z.1 ≠ z.2 ∧
      ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2 := by
  simp [arcs, and_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Sparse (G : Map V) (k : ℕ) : Prop :=
  ∀ {I : Type} [Finite I] (p : V → I), G.Part p → ∀ s,
    (G.arcs p s).card ≤ 200 * (s.card + k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cross (G : Map V) (p : V → I) : ℕ :=
  Nat.card {d : Dart V // p d.1 ≠ p (G.flip d).1}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_range_le_cross_add_one (G : Map V) [Finite V] (h : G.Preconn)
    (p : V → I) : Nat.card (Set.range p) ≤ G.cross p + 1 := by
  cases isEmpty_or_nonempty V
  · exact (Nat.card_le_card_of_surjective (Set.rangeFactorization p)
      Set.rangeFactorization_surjective).trans (by simp)
  let x : V := Classical.arbitrary V
  let f (d : Option {d : Dart V // p d.1 ≠ p (G.flip d).1}) : Set.range p :=
    Set.rangeFactorization p (d.elim x fun d => d.val.1)
  have sur : Surjective f := by
    rintro ⟨_, y, rfl⟩
    apply (h x y).induct (P := fun z => ∃ d, f d = Set.rangeFactorization p z) ⟨none, rfl⟩
    rintro v i ⟨d, hd⟩
    by_cases hc : p v = p (G.flip (v, i)).1
    · exact ⟨d, hd.trans (Subtype.ext hc)⟩
    · exact ⟨some ⟨G.flip (v, i), by simpa [G.flip_flip] using Ne.symm hc⟩, rfl⟩
  simpa [cross] using Nat.card_le_card_of_surjective f sur
end Map
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Cut {V I : Type} (G : Map V) (name key : V → I) (a K : ℕ) : Prop where
  part : G.Part key
  leader : ∀ v, ∃ w, key w = key v ∧ name w = key v
  small : ∀ i, Nat.card {v // key v = i} ≤ K
  bound : ∀ k, G.Sparse k → a * G.cross key ≤ Nat.card V + K * k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure SepScheme (M a K : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  test : Env (Fin M × alphabet) → Prop
  key : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun v => (n v, c v)) v)
  cut {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n)
    (c : V → alphabet) (hc : ∀ v, test (G.env (fun v => (n v, c v)) v)) :
    Cut G n (fun v => key (c v)) a K
class HasSeparator : Prop where
  scheme (a : ℕ) : ∃ K e : ℕ, 0 < K ∧ ∀ M, ∃ S : SepScheme M a K,
    Nat.card S.alphabet ≤ (M + 2)^e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure NameScheme (M : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+2)^10
  test : Env alphabet → Bool → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn) :
    ∃! c, ∀ v, test (G.env c v) (root v)
  sound {V : Type} [Finite V] (G : Map V) (root : V → Bool) (hr : ∃! v, root v = true)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) :
    G.Preconn ∧ Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) (v : V) :
    ∃ w, root w = true
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure SumScheme (M B : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+B+2)^10
  test : Env alphabet → Bool → ℕ → Prop
  total : alphabet → ℕ
  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn)
    (wt : V → ℕ) (hw : ∀ v, wt v ≤ B) :
    ∃! c, ∀ v, test (G.env c v) (root v) (wt v)
  sound {V : Type} [Fintype V] (G : Map V) (root : V → Bool)
    (hr : ∃! v, root v = true) (wt : V → ℕ)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v) (wt v)) (v : V) :
    total (c v) = ∑ u, wt u
class HasNames : Prop where
  names (M : ℕ) : Nonempty (NameScheme M)
  sums (M B : ℕ) : Nonempty (SumScheme M B)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source273
section Source274
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
class HasOpenLift : Prop where
  order {V : Type} [Finite V] (G : Map V) (conn : G.Preconn)
      (S : Dart V → Prop) (fixed : ∀ d, S d → G.flip d = d) :
    ∃ (k : ℕ) (stub : Fin k → Dart V), Function.Injective stub ∧
      (∀ d, d ∈ Set.range stub ↔ S d) ∧ G.OpenLift (List.ofFn stub)
class SparseGenus : Prop where
  sparse {V : Type} [Finite V] {G : Map V} {k : ℕ} :
    G.Limited k → G.Sparse k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Map.Panel.sparse [SparseGenus] {V : Type} [Finite V] {G : Map V}
    {b : ℕ} {terminal : V → Option (Fin b)} (h : G.Panel terminal) :
    G.Sparse 0 :=
  SparseGenus.sparse h.limited
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure PanelCert (M b : ℕ) [NeZero b] where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+b+2)^1000
  test : Env (Option (Fin b) × alphabet) → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hm : Nat.card V ≤ M) (h : G.Panel terminal) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun x => (terminal x,c x)) v)
  sound {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hr : ∃! v, terminal v = some 0)
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) :
    G.Panel terminal ∧ Function.Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) (v : V) :
    ∃ w, terminal w = some 0
class HasPanelCert : Prop where
  scheme (M b : ℕ) [NeZero b] : Nonempty (PanelCert M b)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source274
end Port322
namespace Port322
section Source278
section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def peak : ℕ := 10^1000
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def gap : ℕ := 10^900
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def horizon : ℕ := 10^5000
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Scale where
  T : ℕ
  B : ℕ → ℕ
  B_eq (i) : B i = 2^(i*T)
  far : ℕ
  far_large : horizon ≤ far
  T_large : far < T
  T_small : T ^ far < B 1
namespace Scale
variable (s : Scale)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev n := s.B peak
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev L := s.B 1000000
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def N := 2 ^ s.L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev pid := Fin s.L → Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Input := s.pid → Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev D := s.N ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_large (t : ℕ) : ∃ s : Scale, t ≤ s.T := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ, horizon ≤ f := ⟨_, le_rfl⟩
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℕ, t ≤ u ∧ 2*f ≤ u := ⟨max _ _, le_max_left .., le_max_right ..⟩
  let a := 2^(u*2)
  have h : u < a := lt_of_le_of_lt (show u ≤ u*2 by omega) Nat.lt_two_pow_self
  refine ⟨⟨a, fun i => 2^(i*a), fun _ => rfl, f, hf, by omega, ?_⟩, hu.trans h.le⟩
  change (2^(u*2))^f < 2^(1*a)
  rw [← Nat.pow_mul, Nat.one_mul]
  apply Nat.pow_lt_pow_right (by decide)
  rw [Nat.mul_assoc]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left u hu')
  calc
    u * u < 2^u * 2^u := Nat.mul_self_lt_mul_self Nat.lt_two_pow_self
    _ = a := by rw [← Nat.pow_add, ← Nat.mul_two]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem horizon_lt_T : horizon < s.T :=
  s.far_large.trans_lt s.T_large
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem T_pos : 0 < s.T := Nat.zero_le _ |>.trans_lt s.T_large
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem B_zero : s.B 0 = 1 := by rw [s.B_eq, Nat.zero_mul, Nat.pow_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem B_one : s.B 1 = 2^s.T := by rw [s.B_eq, Nat.one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem B_pos (i : ℕ) : 0 < s.B i := s.B_eq i ▸ Nat.pow_pos (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem B_add (i j : ℕ) : s.B (i+j) = s.B i * s.B j := by
  rw [s.B_eq, s.B_eq i, s.B_eq j, Nat.add_mul, Nat.pow_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem B_mul (i j : ℕ) : s.B (i*j) = s.B i ^ j := by
  rw [s.B_eq, s.B_eq i, ← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm j s.T, ← Nat.mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem B_strictMono : StrictMono s.B := by
  intro i j h
  rw [s.B_eq i, s.B_eq j]
  exact Nat.pow_lt_pow_right (by decide) ((Nat.mul_lt_mul_right s.T_pos).mpr h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem B_mono : Monotone s.B := s.B_strictMono.monotone
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem L_pos : 0 < s.L := s.B_pos _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem n_pos : 0 < s.n := s.B_pos _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem N_pos : 0 < s.N := Nat.pow_pos (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem B_far_lt_N : s.B s.far < s.N := by
  rw [s.B_eq]
  apply Nat.pow_lt_pow_right (by decide)
  calc
    s.far * s.T < s.B 1 * s.B 1 := by
      have ht : s.T < s.B 1 := s.B_one ▸ Nat.lt_two_pow_self
      exact (Nat.mul_le_mul_right s.T s.T_large.le).trans_lt (Nat.mul_self_lt_mul_self ht)
    _ ≤ s.L := by rw [← s.B_add]; exact s.B_mono (by decide)
end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end Source278
section Source279
section
noncomputable section
namespace Multiset
open Multiset
variable {α : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def encoderOfCardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    {m // P m} ↪ (Fin n → Option α) where
  toFun m i := m.val.toList[i.val]?
  inj' := by
    rintro ⟨m,hm⟩ ⟨m',hm'⟩ he
    apply Subtype.ext
    change m = m'
    suffices hl : m.toList = m'.toList by
      rw [← m.coe_toList, ← m'.coe_toList, hl]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact congrFun he ⟨i, hi⟩
    · have := h m hm
      have := h m' hm'
      rw [List.getElem?_eq_none (by rw [Erdos322Aux.rootLengthToList]; omega),
          List.getElem?_eq_none (by rw [Erdos322Aux.rootLengthToList]; omega)]
variable [Finite α]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_of_cardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Finite {m // P m} := Finite.of_injective _ (encoderOfCardBound n h).injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_of_cardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Nat.card {m // P m} ≤ (Nat.card α + 1)^n := by
  refine (Nat.card_le_card_of_injective _ (encoderOfCardBound n h).injective).trans_eq ?_
  let := Fintype.ofFinite α
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_option]
end Multiset
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Soup (s : Scale) where
  Row : Type
  Coord : Type
  Key : Type
  [row_fin : Finite Row]
  [coord_fin : Finite Coord]
  [coord_ne : Nonempty Coord]
  [key_fin : Finite Key]
  charge : Row → Coord → ℤ
  extCharge : s.pid → Bool → Coord → ℤ
  threshold : Coord → Bool
  exp : Row → ℤ
  weight : Row → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
  cap : ℕ
  key : Row → Key
namespace Soup
variable {s : Scale} (S : Soup s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def charges (m : Multiset S.Row) : S.Coord → ℤ :=
  (m.map S.charge).sum
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def exponent (m : Multiset S.Row) : ℤ := (m.map S.exp).sum
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def weights (m : Multiset S.Row) : ℤ := (m.map S.weight).prod
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Valid (x : s.Input) (m : Multiset S.Row) : Prop where
  size : m.card ≤ S.cap
  lo : -(s.D : ℤ) ≤ S.exponent m
  hi : S.exponent m ≤ 0
  charges : ∀ c, S.charges m c + ∑ p, S.extCharge p (x p) c ≤ (S.threshold c).toNat
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Config (x : s.Input) := {m // S.Valid x m}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem configFinite (x : s.Input) : Finite (S.Config x) := by
  letI := S.row_fin
  exact Port322.Multiset.finite_of_cardBound S.cap (fun _ h => h.size)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def term (m : Multiset S.Row) : ℝ :=
  (2 : ℝ) ^ (S.exponent m) * S.weights m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def val (x : s.Input) : ℝ := ∑ᶠ m : S.Config x, S.term m.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pinCounts (x : s.Input) (i : ℕ) : ℤ :=
  ∑ᶠ m : S.Config x, if S.exponent m.val = -(i : ℤ) then S.weights m.val else 0
open Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def group (m : Multiset S.Row) (k : S.Key) : Multiset S.Row :=
  m.filter (fun r => S.key r = k)
open Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sparsity (m : Multiset S.Row) : ℕ :=
  ∑ᶠ k, ((if S.group m k = 0 then 0 else 1) +
    Nat.card {c // S.charges (S.group m k) c ≠ 0})
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure SmallA : Prop where
  cap : S.cap ≤ s.N * s.B (peak + 10^20)
  sparse : ∀ x m, S.Valid x m → S.sparsity m ≤ s.N * s.B (peak-gap)
  group : ∀ x m, S.Valid x m → ∀ k, (S.group m k).card ≤ s.B (10^950)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def SmallB : Prop := S.cap ≤ s.N * s.B (peak - gap/10)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem val_by_pin (x : s.Input) :
    S.val x = ∑ i : Fin (s.D+1), (2 : ℝ) ^ (-(i.val : ℤ)) * S.pinCounts x i.val := by
  letI := S.configFinite x
  let := Fintype.ofFinite (S.Config x)
  simp only [val, pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  have : ∃ i : Fin (s.D + 1), S.exponent m.val = -(i.val : ℤ) := by
    have h := m.property.hi
    have h' := m.property.lo
    exact ⟨⟨(- S.exponent m.val).toNat, by omega⟩, by simp only; omega⟩
  obtain ⟨i, hi⟩ := this
  symm
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [ite_eq_left hi, term, hi]
  · intro j _ hj
    rw [ite_eq_right (by omega), Int.cast_zero, mul_zero]
end Soup
namespace Scale
variable (s : Scale)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Pin := Fin (s.D+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Cables := Fin s.L → Fin s.n → Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def neighbor (p : s.pid) (i : Fin s.L) : s.pid :=
  fun j => if j = i then !(p j) else p j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem neighbor_neighbor (p : s.pid) (i : Fin s.L) :
    s.neighbor (s.neighbor p i) i = p := by
  funext j
  by_cases h : j = i <;> simp [neighbor, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Paired (c : s.pid → s.Cables) : Prop :=
  ∀ p i j, c p i j = c (s.neighbor p i) i j.rev
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Wiring := {c : s.pid → s.Cables // s.Paired c}
end Scale
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Host (s : Scale) := s.pid → Bool → s.Pin → s.Cables → ℤ
namespace Host
variable {s : Scale} (F : Host s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pinCounts (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ c : s.Wiring, ∏ p, F p (x p) i (c.val p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def val (x : s.Input) : ℝ :=
  ∑ i : s.Pin, (2 : ℝ) ^ (-(i.val : ℤ)) * F.pinCounts x i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem val_eq_one_add (S : Soup s) (x : s.Input)
    (h : ∀ i, F.pinCounts x i = (if i.val = 0 then 1 else 0) + S.pinCounts x i.val) :
    F.val x = 1 + S.val x := by
  rw [val, S.val_by_pin]
  simp only [h, Int.cast_add, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem (0 : s.Pin) (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    rw [ite_eq_right (by exact fun e => hi (Fin.ext e)), Int.cast_zero, mul_zero]
end Host
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source279
section Source280
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ α : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Signals (σ : Type) := Set (σ → Bool)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def available (S : Signals σ) : Signals σ :=
  S ∪ Set.range (fun b _ => b)
inductive Makes (w : ℕ) : Signals σ → ℕ → Signals σ → Prop
  | stop {S : Signals σ} {k} {D} (h : D ⊆ available S) : Makes w S k D
  | step {S : Signals σ} {k} {D} {n : ℕ} (hn : n ≤ max 4 w)
      (A : Fin n → σ → Bool) (hA : ∀ i, A i ∈ available S) (f : (Fin n → Bool) → Bool)
      (h : Makes w (insert (fun x => f (A · x)) S) k D) : Makes w S (k+1) D
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Bit (w : ℕ) (S : Signals σ) (k : ℕ) (b : σ → Bool) : Prop := Makes w S k {b}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Test (w : ℕ) (S : Signals σ) (k : ℕ) (P : σ → Prop) : Prop :=
  Bit w S k (fun x => decide (P x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Digits (w : ℕ) (S : Signals σ) (k : ℕ) (z : σ → ℤ) : Prop :=
  ∀ i, Bit w S k (fun x => (z x).testBit i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Codec (α : Type) where
  idx : Type
  [finite : Finite idx]
  val : α → idx → Bool
  inj : Function.Injective val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coords (I : Type) : Signals (I → Bool) :=
  Set.range fun i u => u i
namespace Codec
variable {β : Type} (c : Codec α)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def len : ℕ := Nat.card c.idx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ofFn (x : σ → α) : Signals σ := Set.range fun i s => c.val (x s) i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def src : Signals α := c.ofFn id
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Easy (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → α) : Prop :=
  ∀ i, Bit w S k (fun s => c.val (x s) i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Fast (c : Codec α) (w k : ℕ) : Prop where
  len_le : c.len ≤ k
  test : Test w (coords c.idx) k (fun u => u ∈ Set.range c.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def word (I : Type) [Finite I] : Codec (I → Bool) where
  idx := I
  val := id
  inj := Function.injective_id
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bool : Codec Bool where
  idx := Unit
  val b _ := b
  inj _ _ h := congrFun h ()
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def trivial (α : Type) [Subsingleton α] : Codec α where
  idx := Empty
  val _ := Empty.elim
  inj _ _ _ := Subsingleton.elim _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def restrict (f : β → α) (hf : Function.Injective f) : Codec β where
  idx := c.idx
  finite := c.finite
  val b := c.val (f b)
  inj := c.inj.comp hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def equiv (e : β ≃ α) : Codec β :=
  c.restrict _ e.injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def subtype (p : α → Prop) : Codec {a // p a} :=
  c.restrict _ Subtype.val_injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def prod (d : Codec β) : Codec (α × β) where
  idx := c.idx ⊕ d.idx
  finite := by
    letI := @Codec.finite
    infer_instance
  val p := Sum.elim (c.val p.1) (d.val p.2)
  inj _ _ h :=
    Prod.ext
      (c.inj (funext fun i => congrFun h (.inl i)))
      (d.inj (funext fun j => congrFun h (.inr j)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pi {I : Type} [Finite I] {A : I → Type} (d : ∀ i, Codec (A i)) :
    Codec (∀ i, A i) where
  idx := Σ i, (d i).idx
  finite := by
    letI := @Codec.finite
    infer_instance
  val x ij := (d ij.1).val (x ij.1) ij.2
  inj _ _ h := funext fun i => (d i).inj (funext fun j => congrFun h ⟨i, j⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def option : Codec (Option α) where
  idx := Unit ⊕ c.idx
  finite := by
    letI := @Codec.finite
    infer_instance
  val x := Sum.elim (fun _ => x.isSome) (Option.elim x (fun _ => false) c.val)
  inj := by
    intro x y h
    have he : x.isSome = y.isSome := congrFun h (.inl ())
    cases x <;> cases y
    · rfl
    · cases he
    · cases he
    · exact congrArg some (c.inj (funext fun i => congrFun h (.inr i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sum (d : Codec β) : Codec (α ⊕ β) :=
  (c.option.prod d.option).restrict
    (Sum.elim (fun x => (some x, none)) (fun x => (none, some x))) (by
      rintro (x|x) (y|y) <;> simp)
end Codec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finBit_hi {m i : ℕ} (x : Fin m) (hi : Nat.clog 2 m ≤ i) :
    x.val.testBit i = false :=
  Nat.testBit_lt_two_pow (x.isLt.trans_le ((Nat.clog_le_iff_le_pow (by decide)).mp hi))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Codec.fin (m : ℕ) : Codec (Fin m) where
  idx := Fin (Nat.clog 2 m)
  val x i := x.val.testBit i
  inj x y h := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    cases lt_or_ge i (Nat.clog 2 m) with
    | inl hi => exact congrFun h ⟨i, hi⟩
    | inr hi => rw [finBit_hi x hi, finBit_hi y hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Codec.tiny (α : Type) [Finite α] : Codec α :=
  (Codec.fin (Nat.card α)).equiv (Finite.equivFin α)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Signed (n : ℕ) := {z : ℤ // z.natAbs ≤ 2^n}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem testBit_hi {x : ℤ} {n i : ℕ} (hx : x.natAbs ≤ 2^n) (hi : n < i) :
    x.testBit i = decide (x < 0) := by
  have h := hx.trans_lt (Nat.pow_lt_pow_right (by decide) hi)
  cases x with
  | ofNat x =>
    rw [decide_eq_false (not_lt_of_ge (show (0:ℤ) ≤ Int.ofNat x from Int.natCast_nonneg x))]
    exact Nat.testBit_lt_two_pow (show x < 2^i from h)
  | negSucc x =>
    have : x < 2^i := by omega
    simp [Int.testBit, Nat.testBit_lt_two_pow this]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Codec.signed (n : ℕ) : Codec (Signed n) where
  idx := Fin (n+2)
  val z i := z.val.testBit i
  inj := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    have eqm (i : ℕ) (hi : i < n+2) : x.testBit i = y.testBit i :=
      congrFun h ⟨i,hi⟩
    have hs : (x < 0) = (y < 0) := by
      have ht := eqm (n+1) (by omega)
      rw [testBit_hi hx (by omega), testBit_hi hy (by omega)] at ht
      simpa using ht
    have eq (i : ℕ) : x.testBit i = y.testBit i := by
      by_cases hi : i < n+2
      · exact eqm _ hi
      rw [testBit_hi hx (by omega), testBit_hi hy (by omega)]
      simp [hs]
    apply Subtype.ext
    change x = y
    cases x <;> cases y
    · exact congrArg _ (Nat.eq_of_testBit_eq eq)
    · rename_i x y; exact False.elim ((not_lt_of_ge (Int.natCast_nonneg x)) (hs.mpr (Int.negSucc_lt_zero _)))
    · rename_i x y; exact False.elim ((not_lt_of_ge (Int.natCast_nonneg y)) (hs.mp (Int.negSucc_lt_zero _)))
    · exact congrArg _ (Nat.eq_of_testBit_eq (fun i => by simpa [Int.testBit] using eq i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Codec.finite_dom (c : Codec α) : Finite α := by
  letI := c.finite
  exact Finite.of_injective c.val c.inj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteSigned (n : ℕ) : Finite (Signed n) := (Codec.signed n).finite_dom
variable {S D E : Signals σ} {w k : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem available_sup (h : S ⊆ available D) : available S ⊆ available D := by
  rintro b (hb|hb)
  · exact h hb
  · exact .inr hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem available_insert (A : Signals σ) (b : σ → Bool) :
    available (insert b A) = insert b (available A) := by
  ext
  simp only [available, Set.mem_union, Set.mem_insert_iff, or_assoc]
namespace Makes
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weaken (h : Makes w S k D) {w' k' : ℕ} {S' D' : Signals σ}
    (hw : w ≤ w') (hs : S ⊆ available S') (hk : k ≤ k')
    (hd : D' ⊆ D ∪ available S') : Makes w' S' k' D' := by
  induction h generalizing k' S' with
  | stop hd₀ =>
    exact .stop (hd.trans (Set.union_subset (hd₀.trans (available_sup hs)) (Set.Subset.refl _)))
  | step hn A hA f _ ih =>
    obtain _|k' := k'
    · omega
    apply step (hn.trans (max_le_max le_rfl hw)) A (fun i => available_sup hs (hA i)) f
    apply ih _ (Nat.le_of_succ_le_succ hk)
    · rw [available_insert]
      exact hd.trans (Set.union_subset_union_right _ (Set.subset_insert _ _))
    · rw [available_insert]
      exact Set.insert_subset_insert hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (h : Makes w S k D) {k' : ℕ} (hk : k ≤ k') : Makes w S k' D :=
  h.weaken le_rfl Set.subset_union_left hk Set.subset_union_left
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem widen (h : Makes w S k D) {w' : ℕ} (hw : w ≤ w') : Makes w' S k D :=
  h.weaken hw Set.subset_union_left le_rfl Set.subset_union_left
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem more (h : Makes w S k D) {S' : Signals σ} (hs : S ⊆ S') : Makes w S' k D :=
  h.weaken le_rfl (hs.trans Set.subset_union_left) le_rfl Set.subset_union_left
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sub (h : Makes w S k D) (he : E ⊆ D) : Makes w S k E :=
  h.weaken le_rfl Set.subset_union_left le_rfl (he.trans Set.subset_union_left)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem keep (h : Makes w S k D) : Makes w S k (S ∪ D) :=
  h.weaken le_rfl Set.subset_union_left le_rfl
    (Set.union_subset (Set.subset_union_left.trans Set.subset_union_right) Set.subset_union_left)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem refl : Makes w S k S := .stop Set.subset_union_left
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trans {k' : ℕ} (h : Makes w S k D) (g : Makes w D k' E) : Makes w S (k + k') E := by
  induction h with
  | stop hs =>
    exact g.weaken le_rfl hs (Nat.le_add_left ..) Set.subset_union_left
  | step hn A hA f _ ih =>
    rw [Nat.succ_add]
    exact step hn A hA f (ih g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem union (h : Makes w S k D) {k' : ℕ} (g : Makes w S k' E) : Makes w S (k + k') (D ∪ E) :=
  h.keep.trans (((g.more Set.subset_union_left).keep).sub
    (Set.union_subset_union_left _ Set.subset_union_right))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit (h : Makes w S k D) {b : σ → Bool} (hb : b ∈ D) : Bit w S k b :=
  h.sub (Set.singleton_subset_iff.mpr hb)
end Makes
namespace Bit
variable {b : σ → Bool}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (h : Bit w S k b) {k' : ℕ} (hk : k ≤ k') : Bit w S k' b :=
  Makes.mono h hk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem widen (h : Bit w S k b) {w' : ℕ} (hw : w ≤ w') : Bit w' S k b :=
  Makes.widen h hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem more (h : Bit w S k b) (hs : S ⊆ D) : Bit w D k b :=
  Makes.more h hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem const (a : Bool) : Bit w S k (fun _ => a) :=
  Makes.stop (Set.singleton_subset_iff.mpr (.inr ⟨a, rfl⟩))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem congr (h : Bit w S k b) {b' : σ → Bool} (he : ∀ s, b s = b' s) :
    Bit w S k b' :=
  (funext he : b = b') ▸ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem after (h : Bit w D k b) {j : ℕ} (g : Makes w S j D) : Bit w S (j+k) b :=
  g.trans h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem input (hb : b ∈ S) : Bit w S k b :=
  Makes.refl.bit hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coord {I : Type} (i : I) : Bit w (coords I) k (fun u => u i) :=
  input ⟨i, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem src (c : Codec α) (i : c.idx) : Bit w c.src k (fun a => c.val a i) :=
  input ⟨i, rfl⟩
end Bit
namespace Test
variable {P : σ → Prop}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (h : Test w S k P) {k' : ℕ} (hk : k ≤ k') : Test w S k' P :=
  Bit.mono h hk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem widen (h : Test w S k P) {w' : ℕ} (hw : w ≤ w') : Test w' S k P :=
  Bit.widen h hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem more (h : Test w S k P) (hs : S ⊆ D) : Test w D k P :=
  Bit.more h hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem const (p : Prop) : Test w S k (fun _ => p) := Bit.const _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem congr (h : Test w S k P) {Q : σ → Prop} (he : ∀ s, P s ↔ Q s) : Test w S k Q :=
  (funext (fun s => propext (he s)) : P = Q) ▸ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem after (h : Test w D k P) {j : ℕ} (g : Makes w S j D) : Test w S (j+k) P :=
  Bit.after h g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit (h : Test w S k P) [DecidablePred P] :
    Bit w S k (fun s => decide (P s)) :=
  Bit.congr h (by intro; exact decide_eq_decide.mpr Iff.rfl)
end Test
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Bit.test {b : σ → Bool} (h : Bit w S k b) : Test w S k (fun s => b s = true) :=
  h.congr (by intro s; simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem test_bit_iff {b : σ → Bool} :
    Test w S k (fun s => b s = true) ↔ Bit w S k b :=
  ⟨fun h => h.bit.congr (by simp), Bit.test⟩
namespace Digits
variable {x : σ → ℤ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (h : Digits w S k x) {k' : ℕ} (hk : k ≤ k') : Digits w S k' x :=
  fun i => (h i).mono hk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem widen (h : Digits w S k x) {w' : ℕ} (hw : w ≤ w') : Digits w' S k x :=
  fun i => (h i).widen hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem more (h : Digits w S k x) (hs : S ⊆ D) : Digits w D k x :=
  fun i => (h i).more hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem const (a : ℤ) : Digits w S k (fun _ => a) := fun _ => Bit.const _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem congr (h : Digits w S k x) {y : σ → ℤ} (he : ∀ s, x s = y s) : Digits w S k y :=
  (funext he : x = y) ▸ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem after (h : Digits w D k x) {j : ℕ} (g : Makes w S j D) : Digits w S (j+k) x :=
  fun i => (h i).after g
end Digits
namespace Codec.Easy
variable {c : Codec α} {x : σ → α}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (h : c.Easy w S k x) {k' : ℕ} (hk : k ≤ k') : c.Easy w S k' x :=
  fun i => (h i).mono hk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem widen (h : c.Easy w S k x) {w' : ℕ} (hw : w ≤ w') : c.Easy w' S k x :=
  fun i => (h i).widen hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem more (h : c.Easy w S k x) (hs : S ⊆ D) : c.Easy w D k x :=
  fun i => (h i).more hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem const (a : α) : c.Easy w S k (fun _ => a) := fun _ => Bit.const _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem congr (h : c.Easy w S k x) {y : σ → α} (he : ∀ s, x s = y s) : c.Easy w S k y :=
  (funext he : x = y) ▸ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem after (h : c.Easy w D k x) {j : ℕ} (g : Makes w S j D) : c.Easy w S (j+k) x :=
  fun i => (h i).after g
end Codec.Easy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Codec.Easy.id (c : Codec α) : c.Easy w c.src k id := Bit.src c
namespace Codec.Fast
variable {c : Codec α}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (h : c.Fast w k) {k' : ℕ} (hk : k ≤ k') : c.Fast w k' :=
  ⟨h.len_le.trans hk, h.test.mono hk⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem widen (h : c.Fast w k) {w' : ℕ} (hw : w ≤ w') : c.Fast w' k :=
  ⟨h.len_le, h.test.widen hw⟩
end Codec.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source280
section Source281
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Near (ε x y : ℝ) : Prop :=
  ∃ z : ℤ, |x - y - 2*z| ≤ ε
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def err (n : ℕ) : ℝ := ((2 : ℝ)^n)⁻¹
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem err_pos (n : ℕ) : 0 < err n := by
  exact inv_pos.mpr (pow_pos (by norm_num) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem err_nonneg (n : ℕ) : 0 ≤ err n := (err_pos n).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem err_zero : err 0 = 1 := by simp [err]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem err_strictAnti : StrictAnti err := by
  intro m n h
  exact inv_strictAnti₀ (pow_pos (by norm_num) _) (pow_lt_pow_right₀ (by norm_num) h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem err_anti : Antitone err := err_strictAnti.antitone
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_pow_mul_err_add (m n : ℕ) : 2^m * err (m + n) = err n := by
  rw [err, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
  · rfl
  · exact pow_ne_zero _ (by norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_err_budget {n m k c : ℕ}
    (hc : c ≤ 2^k) (hcost : k + m ≤ n) : c * err n ≤ err m :=
  (mul_le_mul (by exact_mod_cast hc) (err_anti hcost) (err_nonneg _) (pow_nonneg (by norm_num) _)).trans
    (two_pow_mul_err_add k m).le
namespace Near
variable {ε δ x y z : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_abs (h : |x - y| ≤ ε) : Near ε x y :=
  ⟨0, by simpa using h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem refl (x : ℝ) : Near 0 x x :=
  of_abs (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (h : Near ε x y) (he : ε ≤ δ) : Near δ x y :=
  ⟨h.choose, h.choose_spec.trans he⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relax {n m : ℕ} (h : Near (err n) x y) (hm : m ≤ n) : Near (err m) x y :=
  h.mono (err_anti hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symm (h : Near ε x y) : Near ε y x := by
  obtain ⟨i,hi⟩ := h
  refine ⟨-i, ?_⟩
  rw [Int.cast_neg, show y-x-2* -(i:ℝ) = -(x-y-2*i) by linarith, abs_neg]
  exact hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trans (h : Near ε x y) (j : Near δ y z) : Near (ε + δ) x z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := j
  refine ⟨a+b, ?_⟩
  rw [Int.cast_add,
    show x-z-2*((a:ℝ)+b) = (x-y-2*a)+(y-z-2*b) by linarith]
  exact (abs_add_le _ _).trans (add_le_add ha hb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trans_budget {m n k : ℕ} (h : Near (err m) x y) (j : Near (err n) y z)
    (hm : k < m) (hn : k < n) : Near (err k) x z := by
  refine ((h.relax hm).trans (j.relax hn)).mono ?_
  simpa [two_mul, Nat.add_comm 1 k] using (two_pow_mul_err_add 1 k).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add {x' y' : ℝ} (h : Near ε x y) (j : Near δ x' y') :
    Near (ε + δ) (x + x') (y + y') := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := j
  refine ⟨a+b, ?_⟩
  rw [Int.cast_add,
    show x+x'-(y+y')-2*((a:ℝ)+b) = (x-y-2*a)+(x'-y'-2*b) by linarith]
  exact (abs_add_le _ _).trans (add_le_add ha hb)
variable {ι : Type*} {s : Finset ι} {e f g : ι → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum (h : ∀ i ∈ s, Near (e i) (f i) (g i)) :
    Near (∑ i ∈ s, e i) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Near.refl 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_budget {n m k : ℕ} (h : ∀ i ∈ s, Near (err n) (f i) (g i))
    (hcard : s.card ≤ 2^k) (hcost : k + m ≤ n) :
    Near (err m) (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  (Near.sum h).mono (by simpa using mul_err_budget hcard hcost)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diag (h : Near ε x y) (hd : x = 1 + y) : 1 ≤ ε := by
  obtain ⟨i, hi⟩ := h
  rw [hd, add_sub_cancel_right] at hi
  suffices j : 1 ≤ |1 - 2*i| from le_trans (by exact_mod_cast j) hi
  rw [le_abs]
  omega
end Near
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source281
section Source282
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def postAt {C : Type*} (c : C) (z : ℤ) : C → ℤ :=
  fun x => if x = c then z else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem postAt_apply {C : Type*} (a b : C) (z : ℤ) :
    postAt a z b = if b = a then z else 0 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem postAt_zero {C : Type*} (a : C) : postAt a 0 = 0 := by
  ext; simp [postAt]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def load {C : Type*} (q : C → ℤ) := Nat.card {a // q a ≠ 0}
namespace Codec
variable {C : Type} {σ : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Emissions (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) (I : Type) [Fintype I] where
  dst : I → σ → C
  amount : I → σ → ℤ
  dst_easy : ∀ i, c.Easy w S k (dst i)
  amount_easy : ∀ i, Digits w S k (amount i)
  small : ∀ i x, (amount i x).natAbs ≤ 2 ^ k
  spec : ∀ x, charge x = ∑ i, postAt (dst i x) (amount i x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Emits (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ k ∧
    Nonempty (c.Emissions w S k charge I)
end Codec
namespace Soup
variable {s : Scale}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def inputCodec (s : Scale) : Codec (s.pid × Bool) :=
  (Codec.word (Fin s.L)).prod Codec.bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure FastData (A : Soup s) (w k : ℕ) where
  row : Codec A.Row
  key : Codec A.Key
  coord : Codec A.Coord
  row_fast : row.Fast w k
  key_fast : key.Fast w k
  coord_fast : coord.Fast w k
  key_easy : key.Easy w row.src k A.key
  threshold_easy : Bit w coord.src k A.threshold
  weight_easy : Digits w row.src k A.weight
  exp_small : ∀ r, (A.exp r).natAbs ≤ 2 ^ k
  exp_easy : Digits w row.src k A.exp
  charge_emits : coord.Emits w row.src k A.charge
  ext_emits : coord.Emits w (inputCodec s).src k (fun p => A.extCharge p.1 p.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Fast (A : Soup s) (w k : ℕ) : Prop := Nonempty (A.FastData w k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FastA (A : Soup s) : Prop := A.Fast (s.B 1000) (s.B (10^200))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FastB (A : Soup s) : Prop := A.Fast (s.B 30000) (s.B (10^600))
end Soup
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PhaseB : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ A : Soup s, A.SmallA → A.FastA →
      ∃ B : Soup s, B.SmallB ∧ B.FastB ∧ ∀ x, Near (1/4) (A.val x) (B.val x)
namespace Codec
variable {σ C : Type} {c : Codec C} {S : Signals σ}
  {w k : ℕ} {q : σ → C → ℤ}
namespace Emissions
variable {I : Type} [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem emits (r : c.Emissions w S k q I) (h : Fintype.card I ≤ k) :
    c.Emits w S k q :=
  ⟨I, _, h, ⟨r⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem apply (r : c.Emissions w S k q I) (x : σ) (b : C) :
    q x b = ∑ i, if b = r.dst i x then r.amount i x else 0 := by
  conv => lhs; rw [r.spec x]
  rw [Finset.sum_apply]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hit (r : c.Emissions w S k q I) {x : σ} {a : C} (ha : q x a ≠ 0) :
    ∃ i, a = r.dst i x := by
  by_contra hn
  apply ha
  exact (r.apply x a).trans (Finset.sum_eq_zero (fun i _ => ite_eq_right (not_exists.mp hn i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mono (r : c.Emissions w S k q I) {k'} (h : k ≤ k') :
    c.Emissions w S k' q I where
  dst := r.dst
  amount := r.amount
  dst_easy i := (r.dst_easy i).mono h
  amount_easy i := (r.amount_easy i).mono h
  small i x := (r.small i x).trans (Nat.pow_le_pow_right (by decide) h)
  spec := r.spec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def idle (a : C) : c.Emissions w S k (fun _ => 0) I where
  dst _ _ := a
  amount _ _ := 0
  dst_easy _ := .const _
  amount_easy _ := .const _
  small _ _ := Nat.zero_le _
  spec _ := by simp [postAt_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def add (r : c.Emissions w S k q I)
    {J : Type} [Fintype J] {q'} (r' : c.Emissions w S k q' J) :
    c.Emissions w S k (fun x => q x + q' x) (I ⊕ J) where
  dst := Sum.elim r.dst r'.dst
  amount := Sum.elim r.amount r'.amount
  dst_easy
    | .inl i => r.dst_easy i
    | .inr j => r'.dst_easy j
  amount_easy
    | .inl i => r.amount_easy i
    | .inr j => r'.amount_easy j
  small
    | .inl i => r.small i
    | .inr j => r'.small j
  spec x := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (r.spec x) (r'.spec x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def reindex (r : c.Emissions w S k q I) {J : Type} [Fintype J] (e : J ≃ I) :
    c.Emissions w S k q J where
  dst j := r.dst (e j)
  amount j := r.amount (e j)
  dst_easy j := r.dst_easy (e j)
  amount_easy j := r.amount_easy (e j)
  small j := r.small (e j)
  spec x := (r.spec x).trans
    (e.sum_comp (fun i => postAt (r.dst i x) (r.amount i x))).symm
end Emissions
namespace Emits
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem congr (h : c.Emits w S k q) {q'} (he : ∀ x b, q x b = q' x b) :
    c.Emits w S k q' := by
  have : q = q' := funext fun x => funext (he x)
  exact this ▸ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (h : c.Emits w S k q) {k'} (hk : k ≤ k') :
    c.Emits w S k' q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact (r.mono hk).emits (hI.trans hk)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem widen (h : c.Emits w S k q) {w'} (hw : w ≤ w') :
    c.Emits w' S k q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{ r with
    dst_easy i := (r.dst_easy i).widen hw
    amount_easy i := (r.amount_easy i).widen hw
  }⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem more (h : c.Emits w S k q) {S'} (hs : S ⊆ S') :
    c.Emits w S' k q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{ r with
    dst_easy i := (r.dst_easy i).more hs
    amount_easy i := (r.amount_easy i).more hs
  }⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem after (h : c.Emits w S k q) {S' t} (hs : Makes w S' t S) :
    c.Emits w S' (t+k) q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  have hk := Nat.le_add_left k t
  exact ⟨I,_,hI.trans hk,⟨{
    dst := r.dst
    amount := r.amount
    dst_easy i := (r.dst_easy i).after hs
    amount_easy i := (r.amount_easy i).after hs
    small := (r.mono hk).small
    spec := r.spec
  }⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pad [Nonempty C] (h : c.Emits w S k q) :
    Nonempty (c.Emissions w S k q (Fin k)) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  let e : Fin k ≃ I ⊕ Fin (k - Fintype.card I) :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hI])
  let r' := (r.add (Emissions.idle (Classical.ofNonempty (α := C)))).reindex e
  simpa using Nonempty.intro r'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero : c.Emits w S k (fun _ => 0) :=
  ⟨Empty,_,by simp,⟨{
    dst i := Empty.elim i
    amount i := Empty.elim i
    dst_easy i := Empty.elim i
    amount_easy i := Empty.elim i
    small i := Empty.elim i
    spec _ := by simp
  }⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add (h : c.Emits w S k q) {q' k'} (h' : c.Emits w S k' q') :
    c.Emits w S (k+k') (fun x => q x + q' x) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  obtain ⟨J,_,hJ,⟨r'⟩⟩ := h'
  exact ((r.mono (Nat.le_add_right ..)).add (r'.mono (Nat.le_add_left ..))).emits
    (by simpa using Nat.add_le_add hI hJ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem single {d : σ → C} {z : σ → ℤ} (hd : c.Easy w S k d)
    (hz : Digits w S k z) (hm : ∀ x, (z x).natAbs ≤ 2^k) (hk : 1 ≤ k) :
    c.Emits w S k (fun x => postAt (d x) (z x)) :=
  ⟨Unit,_,by simpa,⟨{
    dst _ := d
    amount _ := z
    dst_easy _ := hd
    amount_easy _ := hz
    small _ := hm
    spec _ := by simp
  }⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finset_sum {I : Type*} (s : Finset I) {t : I → ℕ} {f : I → σ → C → ℤ}
    (h : ∀ i ∈ s, c.Emits w S (t i) (f i)) :
    c.Emits w S (∑ i ∈ s, t i) (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero (c := c) (w := w) (S := S) (k := 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum {I : Type*} [Fintype I] {f : I → σ → C → ℤ}
    (h : ∀ i, c.Emits w S k (f i)) :
    c.Emits w S (Fintype.card I * k) (fun x => ∑ i, f i x) := by
  simpa using finset_sum Finset.univ (fun i _ => h i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dense [Fintype C]
    (hq : ∀ b, Digits w S k (fun x => q x b))
    (hm : ∀ x b, (q x b).natAbs ≤ 2^k) (hs : Fintype.card C ≤ k) :
    c.Emits w S k q :=
  ⟨C,_,hs,⟨{
    dst b _ := b
    amount b x := q x b
    dst_easy b := .const b
    amount_easy := hq
    small b x := hm x b
    spec x := by
      ext a
      simp [Finset.sum_apply, postAt_apply]
  }⟩⟩
variable {D : Type} {d : Codec D}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem embed (h : c.Emits w S k q)
    (send : σ → C → D) (h_inj : ∀ x, Function.Injective (send x))
    (h_easy : ∀ f : σ → C, c.Easy w S k f → d.Easy w S k (fun x => send x (f x)))
    (q' : σ → D → ℤ)
    (h_send : ∀ x a, q' x (send x a) = q x a)
    (h_zero : ∀ x b, b ∉ Set.range (send x) → q' x b = 0) :
    d.Emits w S k q' := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  refine ⟨I,_,hI,⟨{
    dst i x := send x (r.dst i x)
    amount := r.amount
    dst_easy i := h_easy _ (r.dst_easy i)
    amount_easy := r.amount_easy
    small := r.small
    spec x := ?_
  }⟩⟩
  ext b
  simp only [Finset.sum_apply, postAt_apply]
  by_cases hb : b ∈ Set.range (send x)
  · obtain ⟨a,rfl⟩ := hb
    simp only [(h_inj x).eq_iff, h_send]
    exact r.apply x a
  · rw [h_zero _ _ hb]
    symm
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun e => hb ⟨_,e.symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inl (h : c.Emits w S k q) (d : Codec D) :
    (c.sum d).Emits w S k (fun x => Sum.elim (q x) 0) := by
  apply h.embed (fun _ => Sum.inl) (fun _ => Sum.inl_injective)
  · intro f hf
    rintro ((_|i)|j)
    · exact Bit.const true
    · exact hf i
    · exact Bit.const (d.option.val none j)
  · exact fun _ _ => rfl
  · rintro x (y|y) hy
    · exact (hy ⟨_,rfl⟩).elim
    · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inr (h : c.Emits w S k q) (d : Codec D) :
    (d.sum c).Emits w S k (fun x => Sum.elim 0 (q x)) := by
  apply h.embed (fun _ => Sum.inr) (fun _ => Sum.inr_injective)
  · intro f hf
    rintro (j|(_|i))
    · exact Bit.const (d.option.val none j)
    · exact Bit.const true
    · exact hf i
  · exact fun _ _ => rfl
  · rintro x (y|y) hy
    · rfl
    · exact (hy ⟨_,rfl⟩).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sumElim {q' : σ → D → ℤ} {k' : ℕ}
    (h : c.Emits w S k q) (h' : d.Emits w S k' q') :
    (c.sum d).Emits w S (k+k') (fun x => Sum.elim (q x) (q' x)) := by
  apply ((h.inl d).add (h'.inr c)).congr
  rintro x (a|b) <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tag (h : c.Emits w S k q) {u : σ → D} (hu : d.Easy w S k u) :
    (d.prod c).Emits w S k (fun x a => if a.1 = u x then q x a.2 else 0) := by
  apply h.embed (fun x a => (u x,a)) (fun _ _ _ he => congrArg Prod.snd he)
  · intro f hf
    rintro (i|j)
    · exact hu i
    · exact hf j
  · simp
  · rintro x ⟨a,b⟩ hne
    exact ite_eq_right fun he => hne ⟨b,Prod.ext he.symm rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem equiv (h : c.Emits w S k q) (e : D ≃ C) :
    (c.equiv e).Emits w S k (fun x a => q x (e a)) := by
  apply h.embed (fun _ => e.symm) (fun _ => e.symm.injective)
  · intro f hf i
    change Bit _ _ _ (fun x => c.val (e (e.symm (f x))) i)
    simpa using hf i
  · simp
  · exact fun _ b h => (h (e.symm.surjective b)).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem support_bound (h : c.Emits w S k q) (x : σ) :
    load (q x) ≤ k := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  choose f hf using (fun a : {a // q x a ≠ 0} => r.hit a.property)
  refine (Nat.card_le_card_of_injective f ?_).trans (by simpa)
  intro a b he
  exact Subtype.ext (by rw [hf a, hf b, he])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bound (h : c.Emits w S k q) (x : σ) (a : C) :
    (q x a).natAbs ≤ k * 2^k := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  conv => lhs; rw [r.apply x a]
  exact (Int.natAbs_sum_le ..).trans ((Finset.sum_le_sum (g := fun _ => 2^k) (by
    intro i _
    split
    · exact r.small i x
    · exact Nat.zero_le _
    )).trans (by simpa using Nat.mul_le_mul_right (2^k) hI))
end Emits
end Codec
section support
variable {C D : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_eq_sum [Fintype C] (q : C → ℤ) :
    load q = ∑ a, if q a ≠ 0 then 1 else 0 := by
  rw [load, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp
variable [Finite C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_le_card (q : C → ℤ) : load q ≤ Nat.card C :=
  Nat.card_le_card_of_injective _ Subtype.val_injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_pos_iff (q : C → ℤ) : 0 < load q ↔ ∃ a, q a ≠ 0 := by
  rw [load, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨⟨a,h⟩⟩,_⟩ => ⟨a,h⟩, fun ⟨a,h⟩ => ⟨⟨⟨a,h⟩⟩,inferInstance⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_zero : load (0 : C → ℤ) = 0 := by
  let := Fintype.ofFinite C
  simp [load_eq_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_mono {q q' : C → ℤ} (h : ∀ a, q' a = 0 → q a = 0) :
    load q ≤ load q' := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, load_eq_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : q' a = 0
  · simp [ha, h a ha]
  · rw [ite_eq_left ha]
    split <;> decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_neg (q : C → ℤ) : load (-q) = load q :=
  le_antisymm (load_mono (by simp)) (load_mono (by simp))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_add_le (q q' : C → ℤ) : load (q+q') ≤ load q + load q' := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, load_eq_sum, load_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Pi.add_apply]
  split_ifs <;> omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_finset_sum_le (s : Finset D) (q : D → C → ℤ) :
    load (∑ i ∈ s, q i) ≤ ∑ i ∈ s, load (q i) := by
  induction s using Finset.induction_on with
  | empty => simp [load_zero]
  | @insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (load_add_le _ _).trans (Nat.add_le_add_left ih _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_postAt_le (a : C) (z : ℤ) : load (postAt a z) ≤ 1 := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · split <;> decide
  · intro b _ hb
    simp [postAt, hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_multiset_sum_le (m : Multiset D) (q : D → C → ℤ) :
    load (m.map q).sum ≤ (m.map (load <| q ·)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [load_zero]
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (load_add_le _ _).trans (Nat.add_le_add_left ih _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_sum_elim [Finite D] (q : C → ℤ) (q' : D → ℤ) :
    load (Sum.elim q q') = load q + load q' := by
  let := Fintype.ofFinite C
  let := Fintype.ofFinite D
  simp only [load_eq_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_prod [Fintype D] (q : D × C → ℤ) :
    load q = ∑ i, load (fun a => q (i,a)) := by
  let := Fintype.ofFinite C
  simp [load_eq_sum, Fintype.sum_prod_type]
end support
namespace Soup.FastData
variable {s : Scale} {A : Soup s} {w k : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mono (d : A.FastData w k) {w' k'} (hw : w ≤ w') (hk : k ≤ k') : A.FastData w' k' :=
  { row := d.row, coord := d.coord, key := d.key
    row_fast := (d.row_fast.widen hw).mono hk
    key_fast := (d.key_fast.widen hw).mono hk
    coord_fast := (d.coord_fast.widen hw).mono hk
    key_easy := (d.key_easy.widen hw).mono hk
    threshold_easy := (d.threshold_easy.widen hw).mono hk
    weight_easy := (d.weight_easy.widen hw).mono hk
    exp_small := fun r => (d.exp_small r).trans (Nat.pow_le_pow_right (by decide) hk)
    exp_easy := (d.exp_easy.widen hw).mono hk
    charge_emits := (d.charge_emits.widen hw).mono hk
    ext_emits := (d.ext_emits.widen hw).mono hk }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_charges (d : A.FastData w k) (m : Multiset A.Row) :
    load (A.charges m) ≤ m.card * k := by
  letI := A.coord_fin
  induction m using Multiset.induction_on with
  | empty => simp [Soup.charges, load_zero]
  | cons r m ih =>
    rw [Soup.charges, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ k]
    exact (load_add_le _ _).trans (Nat.add_le_add (d.charge_emits.support_bound r) ih)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem charges_bound (d : A.FastData w k) (m : Multiset A.Row) (a : A.Coord) :
    (A.charges m a).natAbs ≤ m.card * (k * 2^k) := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.charges]
  | cons r m ih =>
    rw [Soup.charges, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply,
        Multiset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ (k * 2^k)]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (d.charge_emits.bound r a) ih)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponent_bound (d : A.FastData w k) (m : Multiset A.Row) :
    (A.exponent m).natAbs ≤ m.card * 2^k := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.exponent]
  | cons r m ih =>
    rw [Soup.exponent, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ (2^k)]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (d.exp_small r) ih)
end Soup.FastData
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source282
section Source283
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Scale
open Codec
variable (s : Scale)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Header := s.pid × Bool × s.Pin
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Invoc := s.Header × s.Cables
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev pidCodec : Codec s.pid := word _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev pinCodec : Codec s.Pin := fin _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev headerCodec : Codec s.Header := s.pidCodec.prod (bool.prod s.pinCodec)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev cablesCodec : Codec s.Cables := pi (fun _ => word _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev invocCodec : Codec s.Invoc := s.headerCodec.prod s.cablesCodec
end Scale
namespace Host
variable {s : Scale}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def run (F : Host s) : s.Invoc → ℤ
  | ((p, b, i), c) => F p b i c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Fast (F : Host s) : Prop where
  bound (p b i c) : |F p b i c| ≤ 1
  digits : Digits (s.B 50) s.invocCodec.src (s.B (10^1200)) F.run
end Host
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HostDiagonal : Prop :=
  ∀ s : Scale, ∃ F : Host s, F.Fast ∧
    ∀ S : Soup s, S.SmallB → S.FastB → ∃ x, F.val x = 1 + S.val x
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source283
section Source303
section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure G where
  n : ℕ
  b : ℕ
  t : ℕ
  c : ℕ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def dom (a b : G) : Bool :=
  decide (a.c = 0 ∧ b.c > 0 ∨
    b.c > 0 ∧ (
      a.n < b.n ∧ a.b < horizon ∧ a.t < horizon ∧ a.c ≤ horizon ∨
      a.n = b.n ∧ (
        a.b < b.b ∧ a.t < horizon ∧ a.c ≤ horizon ∨
        a.b = b.b ∧ (
          a.t < b.t ∧ a.c ≤ horizon ∨
          a.t = b.t ∧ a.c < b.c))))
noncomputable section
variable (s : Scale)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def evalBundle : {f : G → ℕ // ∀ g, f g = g.c * s.T^g.t * s.B g.b * s.N^g.n} :=
  ⟨fun g => g.c * s.T^g.t * s.B g.b * s.N^g.n, fun _ => rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def v (g : G) : ℕ := (evalBundle s).val g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem v_eq (g : G) : v s g = g.c * s.T^g.t * s.B g.b * s.N^g.n :=
  (evalBundle s).property g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jump {x y z i j : ℕ} (h : x < z) (hy : 0 < y) (hij : i < j) :
    x * z^i < y * z^j := by
  have hz : 0 < z := Nat.zero_le _ |>.trans_lt h
  calc
    _ < z * z^i := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hz)
    _ = z^(i+1) := (pow_succ' ..).symm
    _ ≤ z^j := Nat.pow_le_pow_right hz hij
    _ ≤ _ := Nat.le_mul_of_pos_left _ hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jumpB {x y i j : ℕ} (h : x < s.B 1) (hy : 0 < y) (hij : i < j) :
    x * s.B i < y * s.B j := by
  simpa only [← s.B_mul, one_mul] using jump h hy hij
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem auxT {t c : ℕ} (ht : t < horizon) (hc : c ≤ horizon) :
    c * s.T^t < s.B 1 := by
  have h := jump (hc.trans_lt s.horizon_lt_T) (Nat.zero_lt_one) (ht.trans_le s.far_large)
  rw [Nat.one_mul] at h
  exact h.trans s.T_small
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem auxN {t c b : ℕ} (hb : b < horizon) (ht : t < horizon) (hc : c ≤ horizon) :
    c * s.T^t * s.B b < s.N := by
  have h := jumpB s (auxT s ht hc) (Nat.zero_lt_one) (hb.trans_le s.far_large)
  rw [Nat.one_mul] at h
  exact h.trans s.B_far_lt_N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lt_of_dom (a b : G) (h : dom a b = true) : v s a < v s b := by
  rw [v_eq, v_eq]
  have hbn : 0 < s.N ^ b.n := Nat.pow_pos s.N_pos
  have hbb : 0 < s.B b.b := s.B_pos _
  have hbt : 0 < s.T ^ b.t := Nat.pow_pos s.T_pos
  simp only [dom, decide_eq_true_eq] at h
  rcases h with ⟨hac,hbc⟩ | ⟨hbc,h⟩
  · rw [hac, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hbc hbt) hbb) hbn
  rcases h with ⟨hn,hb,ht,hc⟩ | ⟨hn,h⟩
  · exact jump (auxN s hb ht hc) (Nat.mul_pos (Nat.mul_pos hbc hbt) hbb) hn
  rw [hn]
  refine Nat.mul_lt_mul_of_pos_right ?_ hbn
  rcases h with ⟨hb,ht,hc⟩ | ⟨hb,h⟩
  · exact jumpB s (auxT s ht hc) (Nat.mul_pos hbc hbt) hb
  rw [hb]
  refine Nat.mul_lt_mul_of_pos_right ?_ hbb
  rcases h with ⟨ht,hc⟩ | ⟨ht,hc⟩
  · exact jump (hc.trans_lt s.horizon_lt_T) hbc ht
  rw [ht]
  exact Nat.mul_lt_mul_of_pos_right hc hbt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem v_lit (c : ℕ) : c = v s ⟨0,0,0,c⟩ := by simp [v_eq, s.B_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem v_T : s.T = v s ⟨0,0,1,1⟩ := by simp [v_eq, s.B_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem v_B (b : ℕ) : s.B b = v s ⟨0,b,0,1⟩ := by simp [v_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem v_N : s.N = v s ⟨1,0,0,1⟩ := by simp [v_eq, s.B_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def G.mul (a b : G) : G :=
  ⟨a.n + b.n, a.b + b.b, a.t + b.t, a.c * b.c⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem v_mul (a b : G) : v s (a.mul b) = v s a * v s b := by
  simp only [v_eq, G.mul, s.B_add, Nat.pow_add]
  ac_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def G.pow (a : G) (k : ℕ) : G :=
  ⟨a.n * k, a.b * k, a.t * k, a.c ^ k⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem v_pow (a : G) (k : ℕ) : v s (a.pow k) = v s a ^ k := by
  simp only [v_eq, G.pow, s.B_mul, Nat.pow_mul, Nat.mul_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def G.coef (a : G) (c : ℕ) : G :=
  ⟨a.n,a.b,a.t,c⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem v_add (a : G) (p q : ℕ) :
    v s (a.coef (p+q)) = v s (a.coef p) + v s (a.coef q) := by
  simp only [v_eq, G.coef, Nat.add_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def R (up : Bool) (x y : ℕ) : Prop :=
  cond up (x ≤ y) (y ≤ x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem R_of_eq (up : Bool) (x y : ℕ) (h : x = y) : R up x y := by
  cases up
  · exact Nat.le_of_eq h.symm
  · exact Nat.le_of_eq h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem R_trans (up : Bool) (x y z : ℕ) (h : R up x y) (h' : R up y z) : R up x z := by
  cases up
  · exact Nat.le_trans h' h
  · exact Nat.le_trans h h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem R_mul (up : Bool) (x y : ℕ) (a b : G)
    (h : R up x (v s a)) (h' : R up y (v s b)) :
    R up (x*y) (v s (a.mul b)) := by
  rw [v_mul]
  cases up <;> exact Nat.mul_le_mul h h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem R_pow (up : Bool) (x k : ℕ) (a : G)
    (h : R up x (v s a)) : R up (x^k) (v s (a.pow k)) := by
  rw [v_pow]
  cases up <;> exact Nat.pow_le_pow_left h _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem R_add (up : Bool) (x y : ℕ) (a : G) (p q : ℕ)
    (h : R up x (v s (a.coef p))) (h' : R up y (v s (a.coef q))) :
    R up (x+y) (v s (a.coef (p+q))) := by
  rw [v_add]
  cases up <;> exact Nat.add_le_add h h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem v_zero (a : G) : 0 = v s (a.coef 0) := by simp [v_eq,G.coef]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem R_two (up : Bool) (x y : ℕ) (h : R up x y) : R up (2^x) (2^y) := by
  cases up <;> exact Nat.pow_le_pow_right (by decide) h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem L_mul (up : Bool) (x y : ℕ) (a : G) (p q : ℕ)
    (h : R up x (2^(v s (a.coef p)))) (h' : R up y (2^(v s (a.coef q)))) :
    R up (x*y) (2^(v s (a.coef (p+q)))) := by
  rw [v_add, Nat.pow_add]
  cases up <;> exact Nat.mul_le_mul h h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem L_pow (up : Bool) (x y : ℕ) (a b : G)
    (h : R up x (2^(v s a))) (h' : R up y (v s b)) :
    R up (x^y) (2^(v s (a.mul b))) := by
  rw [v_mul, Nat.pow_mul]
  have pos : 0 < 2^v s a := Nat.pow_pos (by decide)
  cases up
  · exact Nat.le_trans (Nat.pow_le_pow_right pos h') (Nat.pow_le_pow_left h _)
  · exact Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right pos h')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem L_add (x y p : ℕ) (h : x ≤ 2^p) (h' : y ≤ 2^p) : x+y ≤ 2^(p+1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_le_add h h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem L_N : s.N = 2^(v s ⟨0,1000000,0,1⟩) := by
  rw [← v_B]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem L_B (b : ℕ) : s.B b = 2^(v s ⟨0,0,1,b⟩) := by
  simp [v_eq,s.B_zero]; exact s.B_eq b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem L_T : s.T ≤ 2^(v s ⟨0,0,1,1⟩) := by
  rw [← v_T]
  exact Nat.le_of_lt Nat.lt_two_pow_self
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem L_T_lo : 2^(v s ⟨0,0,0,0⟩) ≤ s.T := by
  rw [← v_lit, Nat.pow_zero]
  exact s.T_pos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem L_lit_lo (x z : ℕ)
    (h : decide (2^z ≤ x) = true) : 2^(v s ⟨0,0,0,z⟩) ≤ x := by
  rw [← v_lit]
  exact of_decide_eq_true h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem L_lit_hi (x z : ℕ)
    (h : decide (x ≤ 2^z) = true) : x ≤ 2^(v s ⟨0,0,0,z⟩) := by
  rw [← v_lit]
  exact of_decide_eq_true h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem L_lit_hi' (x : ℕ) : x ≤ 2^(v s ⟨0,0,0,x⟩) := by
  rw [← v_lit]
  exact Nat.lt_two_pow_self.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem le_of_zeros (a b : G) :
    v s (a.coef 0) ≤ v s (b.coef 0) := by rw [← v_zero, ← v_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_lt {a b : ℕ} : a < b → 2^a < (2:ℕ)^b := Nat.pow_lt_pow_right (by decide)
end
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
end
end Source303
end Port322

