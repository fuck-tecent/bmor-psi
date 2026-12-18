import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part000
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_EmbeddingRotation
open Equiv Function

namespace GNW

 
lemma sameCycle_invariant {α β : Type*} {f : Perm α} (P : α → β)
    (hP : ∀ x, P (f x) = P x) {x y : α} (h : f.SameCycle x y) : P x = P y := by
  have hn : ∀ n : ℕ, ∀ z, P ((f ^ n) z) = P z := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [pow_succ', Perm.mul_apply, hP, ih]
  obtain ⟨i, rfl⟩ := h
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, hn]
  · rw [zpow_neg, zpow_natCast]
    have := hn n ((f ^ n)⁻¹ x)
    simpa using this

namespace CMap

variable {D : Type*} (M : CMap D)

 
lemma reach_σ_pow (d : D) (n : ℕ) :
    Relation.ReflTransGen (fun x y => y = M.σ x ∨ y = M.α x) d ((M.σ ^ n) d) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.tail (Or.inl rfl)

 
lemma reach_of_sameCycle_σ [Finite D] {d e : D} (h : M.σ.SameCycle d e) :
    Relation.ReflTransGen (fun x y => y = M.σ x ∨ y = M.α x) d e := by
  obtain ⟨n, -, rfl⟩ := h.exists_pow_eq'
  exact M.reach_σ_pow d n

 
lemma reach_α (d : D) :
    Relation.ReflTransGen (fun x y => y = M.σ x ∨ y = M.α x) d (M.α d) :=
  Relation.ReflTransGen.single (Or.inr rfl)

end CMap

end GNW

namespace SimpleGraph

open GNW

namespace RotationSystem

variable {V : Type*} {G : SimpleGraph V} (ρ : G.RotationSystem)

@[simp] lemma toCMap_σ : ρ.toCMap.σ = ρ.σ := rfl

@[simp] lemma toCMap_α_apply (d : G.Dart) : ρ.toCMap.α d = d.symm := rfl

 

 
lemma fst_eq_of_sameCycle {d e : G.Dart} (h : ρ.σ.SameCycle d e) : d.fst = e.fst :=
  GNW.sameCycle_invariant (fun d : G.Dart => d.fst) ρ.fst_σ h

lemma sameCycle_iff_fst_eq (d e : G.Dart) : ρ.σ.SameCycle d e ↔ d.fst = e.fst :=
  ⟨ρ.fst_eq_of_sameCycle, ρ.sameCycle d e⟩

 
def vertexToV : ρ.toCMap.Vertex → V :=
  Quotient.lift (s := ρ.toCMap.vertexSetoid) (fun d : G.Dart => d.fst)
    (fun _ _ h => ρ.fst_eq_of_sameCycle h)

@[simp] lemma vertexToV_vert (d : G.Dart) : ρ.vertexToV (ρ.toCMap.vert d) = d.fst := rfl

lemma vertexToV_injective : Injective ρ.vertexToV := by
  intro a b h
  obtain ⟨d, rfl⟩ := ρ.toCMap.vert_surjective a
  obtain ⟨e, rfl⟩ := ρ.toCMap.vert_surjective b
  rw [CMap.vert_eq_iff]
  exact (ρ.sameCycle_iff_fst_eq d e).2 h

lemma vertexToV_surjective (hiso : ∀ v, ∃ w, G.Adj v w) : Surjective ρ.vertexToV := by
  intro v
  obtain ⟨w, hw⟩ := hiso v
  exact ⟨ρ.toCMap.vert ⟨(v, w), hw⟩, rfl⟩

 
@[simp] lemma vertexToV_head (d : G.Dart) : ρ.vertexToV (ρ.toCMap.head d) = d.snd := rfl

lemma vert_eq_vert_iff (d e : G.Dart) : ρ.toCMap.vert d = ρ.toCMap.vert e ↔ d.fst = e.fst := by
  rw [CMap.vert_eq_iff]; exact ρ.sameCycle_iff_fst_eq d e

lemma head_eq_vert_iff (d e : G.Dart) : ρ.toCMap.head d = ρ.toCMap.vert e ↔ d.snd = e.fst :=
  ρ.vert_eq_vert_iff d.symm e

 
lemma toCMap_adj_iff_vertexToV (a b : ρ.toCMap.Vertex) :
    ρ.toCMap.Adj a b ↔ G.Adj (ρ.vertexToV a) (ρ.vertexToV b) := by
  constructor
  · rintro ⟨d, rfl, rfl⟩
    exact d.adj
  · intro h
    refine ⟨⟨(ρ.vertexToV a, ρ.vertexToV b), h⟩, ?_, ?_⟩
    · apply ρ.vertexToV_injective; rfl
    · apply ρ.vertexToV_injective; rfl

@[simp] lemma toCMap_adj_vert_iff (d e : G.Dart) :
    ρ.toCMap.Adj (ρ.toCMap.vert d) (ρ.toCMap.vert e) ↔ G.Adj d.fst e.fst :=
  ρ.toCMap_adj_iff_vertexToV _ _

 
noncomputable def vertexEquiv (hiso : ∀ v, ∃ w, G.Adj v w) : ρ.toCMap.Vertex ≃ V :=
  Equiv.ofBijective ρ.vertexToV ⟨ρ.vertexToV_injective, ρ.vertexToV_surjective hiso⟩

section vertexEquiv

variable (hiso : ∀ v, ∃ w, G.Adj v w)

lemma vertexEquiv_apply (a : ρ.toCMap.Vertex) : ρ.vertexEquiv hiso a = ρ.vertexToV a := rfl

@[simp] lemma vertexEquiv_vert (d : G.Dart) : ρ.vertexEquiv hiso (ρ.toCMap.vert d) = d.fst := rfl

@[simp] lemma vertexEquiv_head (d : G.Dart) : ρ.vertexEquiv hiso (ρ.toCMap.head d) = d.snd := rfl

@[simp] lemma vertexEquiv_symm_fst (d : G.Dart) :
    (ρ.vertexEquiv hiso).symm d.fst = ρ.toCMap.vert d :=
  (Equiv.symm_apply_eq _).2 rfl

@[simp] lemma vertexEquiv_symm_snd (d : G.Dart) :
    (ρ.vertexEquiv hiso).symm d.snd = ρ.toCMap.head d :=
  (Equiv.symm_apply_eq _).2 rfl

 
lemma toCMap_adj_iff (a b : ρ.toCMap.Vertex) :
    ρ.toCMap.Adj a b ↔ G.Adj (ρ.vertexEquiv hiso a) (ρ.vertexEquiv hiso b) :=
  ρ.toCMap_adj_iff_vertexToV a b

@[simp] lemma toCMap_adj_symm_iff (u v : V) :
    ρ.toCMap.Adj ((ρ.vertexEquiv hiso).symm u) ((ρ.vertexEquiv hiso).symm v) ↔ G.Adj u v := by
  rw [ρ.toCMap_adj_iff hiso, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end vertexEquiv

 
theorem numV_toCMap (hiso : ∀ v, ∃ w, G.Adj v w) : ρ.toCMap.numV = Nat.card V :=
  Nat.card_congr (ρ.vertexEquiv hiso)

 

lemma sameCycle_α_iff (d e : G.Dart) : ρ.toCMap.α.SameCycle d e ↔ d.edge = e.edge := by
  constructor
  · intro h
    exact GNW.sameCycle_invariant Dart.edge (fun x => by simp) h
  · intro h
    rcases (dart_edge_eq_iff d e).1 h with rfl | rfl
    · exact Perm.SameCycle.refl _ _
    · have := (Perm.SameCycle.refl ρ.toCMap.α e.symm).apply_right
      simpa using this

 
def edgeToSet : ρ.toCMap.Edge → G.edgeSet :=
  Quotient.lift (s := ρ.toCMap.edgeSetoid) (fun d : G.Dart => ⟨d.edge, d.edge_mem⟩)
    (fun _ _ h => Subtype.ext ((ρ.sameCycle_α_iff _ _).1 h))

@[simp] lemma edgeToSet_edge (d : G.Dart) :
    ρ.edgeToSet (ρ.toCMap.edge d) = ⟨d.edge, d.edge_mem⟩ := rfl

lemma edgeToSet_injective : Injective ρ.edgeToSet := by
  intro a b h
  obtain ⟨d, rfl⟩ := ρ.toCMap.edge_surjective a
  obtain ⟨e, rfl⟩ := ρ.toCMap.edge_surjective b
  rw [CMap.edge_eq_iff]
  rw [edgeToSet_edge, edgeToSet_edge] at h
  exact (ρ.sameCycle_α_iff d e).2 (congrArg Subtype.val h)

lemma edgeToSet_surjective : Surjective ρ.edgeToSet := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    exact ⟨ρ.toCMap.edge ⟨(a, b), (mem_edgeSet G).1 he⟩, rfl⟩

lemma edge_eq_edge_iff (d e : G.Dart) : ρ.toCMap.edge d = ρ.toCMap.edge e ↔ d.edge = e.edge := by
  rw [CMap.edge_eq_iff]; exact ρ.sameCycle_α_iff d e

 
noncomputable def edgeEquiv : ρ.toCMap.Edge ≃ G.edgeSet :=
  Equiv.ofBijective ρ.edgeToSet ⟨ρ.edgeToSet_injective, ρ.edgeToSet_surjective⟩

lemma edgeEquiv_apply (a : ρ.toCMap.Edge) : ρ.edgeEquiv a = ρ.edgeToSet a := rfl

@[simp] lemma edgeEquiv_edge (d : G.Dart) :
    ρ.edgeEquiv (ρ.toCMap.edge d) = ⟨d.edge, d.edge_mem⟩ := rfl

@[simp] lemma coe_edgeEquiv_edge (d : G.Dart) :
    (ρ.edgeEquiv (ρ.toCMap.edge d) : Sym2 V) = d.edge := rfl

@[simp] lemma edgeEquiv_symm_edge (d : G.Dart) :
    ρ.edgeEquiv.symm ⟨d.edge, d.edge_mem⟩ = ρ.toCMap.edge d :=
  (Equiv.symm_apply_eq _).2 rfl

 
theorem numE_toCMap : ρ.toCMap.numE = Nat.card G.edgeSet :=
  Nat.card_congr ρ.edgeEquiv

 

 
theorem euler_eq_toCMap_euler (hiso : ∀ v, ∃ w, G.Adj v w) : ρ.euler = ρ.toCMap.euler := by
  rw [RotationSystem.euler, CMap.euler, ρ.numV_toCMap hiso, ρ.numE_toCMap]
  rfl

 

 
lemma reachable_of_reach {d e : G.Dart}
    (h : Relation.ReflTransGen (fun x y => y = ρ.toCMap.σ x ∨ y = ρ.toCMap.α x) d e) :
    G.Reachable d.fst e.fst := by
  induction h with
  | refl => exact Reachable.refl _
  | tail _ hst ih =>
    rename_i b c _
    rcases hst with rfl | rfl
    · rw [toCMap_σ, ρ.fst_σ]; exact ih
    · rw [toCMap_α_apply, Dart.symm_toProd, Prod.fst_swap]
      exact ih.trans b.adj.reachable

 
theorem preconnected_of_toCMap_connected (h : ρ.toCMap.Connected)
    (hiso : ∀ v, ∃ w, G.Adj v w) : G.Preconnected := by
  intro u v
  obtain ⟨u', hu⟩ := hiso u
  obtain ⟨v', hv⟩ := hiso v
  exact ρ.reachable_of_reach (h ⟨(u, u'), hu⟩ ⟨(v, v'), hv⟩)

 
theorem connected_of_toCMap_connected [Nonempty V] (h : ρ.toCMap.Connected)
    (hiso : ∀ v, ∃ w, G.Adj v w) : G.Connected :=
  (connected_iff G).2 ⟨ρ.preconnected_of_toCMap_connected h hiso, inferInstance⟩

section Finite

variable [Fintype V] [DecidableRel G.Adj]

 
lemma reach_of_fst_eq {d e : G.Dart} (h : d.fst = e.fst) :
    Relation.ReflTransGen (fun x y => y = ρ.toCMap.σ x ∨ y = ρ.toCMap.α x) d e :=
  ρ.toCMap.reach_of_sameCycle_σ (ρ.sameCycle d e h)

 
theorem toCMap_connected_of_preconnected (hG : G.Preconnected) : ρ.toCMap.Connected := by
  intro d e
  obtain ⟨p⟩ := hG d.fst e.fst
  suffices H : ∀ (u w : V) (_ : G.Walk u w) (d e : G.Dart), d.fst = u → e.fst = w →
      Relation.ReflTransGen (fun x y => y = ρ.toCMap.σ x ∨ y = ρ.toCMap.α x) d e from
    H _ _ p d e rfl rfl
  intro u w p
  induction p with
  | nil =>
    intro d e hd he
    exact ρ.reach_of_fst_eq (hd.trans he.symm)
  | @cons u v w huv p ih =>
    intro d e hd he
    let d0 : G.Dart := ⟨(u, v), huv⟩
    exact ((ρ.reach_of_fst_eq (d := d) (e := d0) hd).trans (ρ.toCMap.reach_α d0)).trans
      (ih d0.symm e rfl he)

 
theorem toCMap_connected_of_connected (hG : G.Connected) : ρ.toCMap.Connected :=
  ρ.toCMap_connected_of_preconnected hG.preconnected

 
theorem connected_iff_toCMap_connected [Nonempty V] (hiso : ∀ v, ∃ w, G.Adj v w) :
    G.Connected ↔ ρ.toCMap.Connected :=
  ⟨ρ.toCMap_connected_of_connected, fun h => ρ.connected_of_toCMap_connected h hiso⟩

end Finite

end RotationSystem

 

 
theorem Connected.exists_adj_of_two_le_card {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Nat.card V) (v : V) : ∃ w, G.Adj v w := by
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨u, hu⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v u
  cases p with
  | nil => exact absurd rfl hu
  | cons h _ => exact ⟨_, h⟩

namespace RotationSystem

variable {V : Type*} {G : SimpleGraph V} (ρ : G.RotationSystem)

 
theorem numV_toCMap_of_connected (hG : G.Connected) (hV : 2 ≤ Nat.card V) :
    ρ.toCMap.numV = Nat.card V :=
  ρ.numV_toCMap (hG.exists_adj_of_two_le_card hV)

 
theorem euler_eq_toCMap_euler_of_connected (hG : G.Connected) (hV : 2 ≤ Nat.card V) :
    ρ.euler = ρ.toCMap.euler :=
  ρ.euler_eq_toCMap_euler (hG.exists_adj_of_two_le_card hV)

end RotationSystem

end SimpleGraph
end Source_EmbeddingRotation

section Source_EmbeddingRestrict
open Equiv Function

namespace GNW


section Remove

variable {α : Type*} [Fintype α] [DecidableEq α]

open Equiv.Perm

private lemma perm_apply_inv (f : Perm α) (x : α) : f (f⁻¹ x) = x := by simp
private lemma perm_inv_apply (f : Perm α) (x : α) : f⁻¹ (f x) = x := by simp

 
def removeFrom (f : Perm α) (d : α) : Perm α := f * swap (f⁻¹ d) d

lemma removeFrom_apply_self (f : Perm α) (d : α) : removeFrom f d d = d := by
  simp [removeFrom, swap_apply_right]

lemma removeFrom_apply_of_fixed {f : Perm α} {d x : α} (hx : f x = x) :
    removeFrom f d x = x := by
  by_cases hxd : x = d
  · subst hxd; exact removeFrom_apply_self f x
  have hxa : x ≠ f⁻¹ d := by
    intro h
    apply hxd
    have h' : f x = d := by rw [h, perm_apply_inv]
    exact hx.symm.trans h'
  simp only [removeFrom, Perm.mul_apply, swap_apply_of_ne_of_ne hxa hxd, hx]

lemma removeFrom_eq_self {f : Perm α} {d : α} (hd : f d = d) : removeFrom f d = f := by
  have : f⁻¹ d = d := by rw [Perm.inv_eq_iff_eq, hd]
  ext x
  simp [removeFrom, this, swap_self]

lemma removeFrom_mul {f τ : Perm α} {d : α} (hτ : τ d = d) :
    removeFrom f d * τ = removeFrom (f * τ) d := by
  have hτ' : τ⁻¹ d = d := by rw [Perm.inv_eq_iff_eq, hτ]
  ext x
  simp only [removeFrom, Perm.mul_apply, mul_inv_rev]
  by_cases h1 : x = τ⁻¹ (f⁻¹ d)
  · subst h1
    rw [perm_apply_inv, swap_apply_left, swap_apply_left, hτ]
  by_cases h2 : x = d
  · subst h2
    rw [hτ, swap_apply_right, swap_apply_right]
    simp
  have h1' : τ x ≠ f⁻¹ d := by
    intro h; apply h1; rw [← h, perm_inv_apply]
  have h2' : τ x ≠ d := by
    intro h; apply h2; rw [← hτ] at h; exact τ.injective h
  rw [swap_apply_of_ne_of_ne h1' h2', swap_apply_of_ne_of_ne h1 h2]

lemma numCycles_removeFrom_of_ne {f : Perm α} {d : α} (hd : f d ≠ d) :
    numCycles (removeFrom f d) = numCycles f + 1 := by
  have hne : f⁻¹ d ≠ d := by
    intro h; apply hd; rw [Perm.inv_eq_iff_eq] at h; exact h.symm
  have hsc : f.SameCycle (f⁻¹ d) d := ⟨1, by simp⟩
  exact numCycles_mul_swap_of_sameCycle hne hsc

lemma numCycles_le_removeFrom (f : Perm α) (d : α) :
    numCycles f ≤ numCycles (removeFrom f d) := by
  by_cases hd : f d = d
  · rw [removeFrom_eq_self hd]
  · rw [numCycles_removeFrom_of_ne hd]; omega

lemma sameCycle_of_fixed {f : Perm α} {d w : α} (hd : f d = d) (h : f.SameCycle d w) :
    w = d :=
  (h.eq_of_left hd).symm

 
lemma sameCycle_removeFrom_iff {f : Perm α} {d z w : α} (hz : z ≠ d) (hw : w ≠ d) :
    (removeFrom f d).SameCycle z w ↔ f.SameCycle z w := by
  by_cases hd : f d = d
  · rw [removeFrom_eq_self hd]
  set g := removeFrom f d with hg
  set a := f⁻¹ d with ha
  have hgd : g d = d := removeFrom_apply_self f d
  have hfg : g * swap a d = f := by
    rw [hg, removeFrom, mul_swap_mul_swap]
  have hne : a ≠ d := by
    intro h; apply hd; rw [ha, Perm.inv_eq_iff_eq] at h; exact h.symm
  have hnot : ¬ g.SameCycle a d := fun h => hne (sameCycle_of_fixed hgd h.symm)
  have key := sameCycle_mul_swap_iff_of_not hnot z w
  rw [hfg] at key
  have hzd : ¬ g.SameCycle z d := fun h => hz (sameCycle_of_fixed hgd h.symm)
  have hwd : ¬ g.SameCycle w d := fun h => hw (sameCycle_of_fixed hgd h.symm)
  rw [key]
  constructor
  · intro h; exact Or.inl h
  · rintro (h | ⟨h1, h2⟩)
    · exact h
    · rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact h1.trans h2.symm
        · exact absurd h2 hwd
      · exact absurd h1 hzd

lemma sameCycle_of_removeFrom {f : Perm α} {d z w : α}
    (h : (removeFrom f d).SameCycle z w) : f.SameCycle z w := by
  have hgd : removeFrom f d d = d := removeFrom_apply_self f d
  by_cases hz : z = d
  · subst hz
    rw [sameCycle_of_fixed hgd h]
  by_cases hw : w = d
  · subst hw
    rw [sameCycle_of_fixed hgd h.symm]
  exact (sameCycle_removeFrom_iff hz hw).1 h

end Remove

 

section Semiconj

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open Equiv.Perm

lemma pow_semiconj {f : Perm α} {g : Perm β} {ι : β → α} (hcomm : ∀ b, ι (g b) = f (ι b))
    (n : ℕ) (b : β) : ι ((g ^ n) b) = (f ^ n) (ι b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, hcomm, ih, pow_succ', Perm.mul_apply]

lemma sameCycle_semiconj_iff {f : Perm α} {g : Perm β} {ι : β → α} (hι : Injective ι)
    (hcomm : ∀ b, ι (g b) = f (ι b)) (a b : β) :
    f.SameCycle (ι a) (ι b) ↔ g.SameCycle a b := by
  rw [sameCycle_iff_nat, sameCycle_iff_nat]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, hι (by rw [pow_semiconj hcomm, hn])⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← pow_semiconj hcomm, hn]⟩

 

lemma numCycles_semiconj {f : Perm α} {g : Perm β} {ι : β → α} (hι : Injective ι)
    (hcomm : ∀ b, ι (g b) = f (ι b)) (p : α → Prop) (hp : ∀ x, p x ↔ ∃ b, ι b = x)
    (hfix : ∀ x, ¬ p x → f x = x) :
    numCycles f = numCycles g + Nat.card {x // ¬ p x} := by
  classical
  have hrange : ∀ (a : β) (y : α), f.SameCycle (ι a) y → p y := by
    intro a y h
    obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 h
    rw [← pow_semiconj hcomm] at hn
    exact (hp y).2 ⟨_, hn⟩
  let F : Quotient (SameCycle.setoid g) ⊕ {x // ¬ p x} → Quotient (SameCycle.setoid f) :=
    fun s => match s with
      | Sum.inl q => Quotient.lift (fun b => Quotient.mk (SameCycle.setoid f) (ι b))
          (fun a b h => Quotient.sound ((sameCycle_semiconj_iff hι hcomm a b).2 h)) q
      | Sum.inr x => Quotient.mk (SameCycle.setoid f) x.1
  have hF : Bijective F := by
    constructor
    · rintro (q1 | x1) (q2 | x2) h
      · induction q1 using Quotient.inductionOn
        induction q2 using Quotient.inductionOn
        exact congrArg Sum.inl (Quotient.sound ((sameCycle_semiconj_iff hι hcomm _ _).1
          (Quotient.exact h)))
      · induction q1 using Quotient.inductionOn
        exact absurd (hrange _ _ (Quotient.exact h)) x2.2
      · induction q2 using Quotient.inductionOn
        exact absurd (hrange _ _ (Quotient.exact h).symm) x1.2
      · have h' : f.SameCycle x1.1 x2.1 := Quotient.exact h
        exact congrArg Sum.inr (Subtype.ext (h'.eq_of_left (hfix _ x1.2)))
    · intro q
      induction q using Quotient.inductionOn with
      | h x =>
        by_cases hx : p x
        · obtain ⟨b, rfl⟩ := (hp x).1 hx
          exact ⟨Sum.inl (Quotient.mk _ b), rfl⟩
        · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  unfold numCycles
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sum]

end Semiconj

 

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

open Equiv.Perm

 






structure IsRestrict (T : Finset D) (σT αT : Perm D) : Prop where
  α_apply : ∀ x, αT x = if x ∈ T then x else M.α x
  σ_fixed : ∀ x ∈ T, σT x = x
  sameCycle_le : ∀ x y, σT.SameCycle x y → M.σ.SameCycle x y
  sameCycle_ge : ∀ x y, x ∉ T → y ∉ T → M.σ.SameCycle x y → σT.SameCycle x y
  card_le : 2 * numCycles M.φ + T.card ≤ 2 * numCycles (σT * αT)

lemma isRestrict_empty : M.IsRestrict ∅ M.σ M.α where
  α_apply := by simp
  σ_fixed := by simp
  sameCycle_le := fun _ _ h => h
  sameCycle_ge := fun _ _ _ _ h => h
  card_le := by
    show 2 * numCycles M.φ + (∅ : Finset D).card ≤ 2 * numCycles M.φ
    simp

 
lemma isRestrict_insert (hloop : ∀ x, ¬ M.σ.SameCycle x (M.α x)) {T : Finset D}
    {σT αT : Perm D} (h : M.IsRestrict T σT αT) {d : D} (hd : d ∉ T) (hd' : M.α d ∉ T) :
    M.IsRestrict (insert d (insert (M.α d) T)) (removeFrom (removeFrom σT d) (M.α d))
      (αT * swap d (M.α d)) := by
  set d' := M.α d with hd'def
  have hdd' : d ≠ d' := (M.α_ne d).symm
  have hαd' : M.α d' = d := M.α_α d
  have hαTd : αT d = d' := by rw [h.α_apply, ite_eq_right hd]
  have hαTd' : αT d' = d := by rw [h.α_apply, ite_eq_right hd', hαd']
  have mem : ∀ x, x ∈ insert d (insert d' T) ↔ x = d ∨ x = d' ∨ x ∈ T := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Perm.mul_apply]
    by_cases h1 : x = d
    · subst h1
      rw [swap_apply_left, hαTd', ite_eq_left ((mem _).2 (Or.inl rfl))]
    by_cases h2 : x = d'
    · subst h2
      rw [swap_apply_right, hαTd, ite_eq_left ((mem _).2 (Or.inr (Or.inl rfl)))]
    rw [swap_apply_of_ne_of_ne h1 h2, h.α_apply]
    by_cases h3 : x ∈ T
    · rw [ite_eq_left h3, ite_eq_left ((mem _).2 (Or.inr (Or.inr h3)))]
    · rw [ite_eq_right h3, ite_eq_right (by rw [mem]; tauto)]
  · intro x hx
    rcases (mem x).1 hx with rfl | rfl | hx
    · exact removeFrom_apply_of_fixed (removeFrom_apply_self σT x)
    · exact removeFrom_apply_self _ _
    · exact removeFrom_apply_of_fixed (removeFrom_apply_of_fixed (h.σ_fixed x hx))
  · intro x y hxy
    exact h.sameCycle_le _ _ (sameCycle_of_removeFrom (sameCycle_of_removeFrom hxy))
  · intro x y hx hy hxy
    rw [mem] at hx hy
    push Not at hx hy
    rw [sameCycle_removeFrom_iff hx.2.1 hy.2.1, sameCycle_removeFrom_iff hx.1 hy.1]
    exact h.sameCycle_ge x y hx.2.2 hy.2.2 hxy
  · 
    have hcard : (insert d (insert d' T)).card = T.card + 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hd']
      rw [Finset.mem_insert]; push Not; exact ⟨hdd', hd⟩
    set φT := σT * αT with hφT
    set ψ := φT * swap d d' with hψ
    have hτd : (αT * swap d d') d = d := by rw [Perm.mul_apply, swap_apply_left, hαTd']
    have hτd' : (αT * swap d d') d' = d' := by rw [Perm.mul_apply, swap_apply_right, hαTd]
    have heq : removeFrom (removeFrom σT d) d' * (αT * swap d d') =
        removeFrom (removeFrom ψ d) d' := by
      rw [removeFrom_mul hτd', removeFrom_mul hτd, hψ, hφT, mul_assoc]
    have hψd : ψ d = σT d := by
      rw [hψ, Perm.mul_apply, swap_apply_left, hφT, Perm.mul_apply, hαTd']
    have hψd' : ψ d' = σT d' := by
      rw [hψ, Perm.mul_apply, swap_apply_right, hφT, Perm.mul_apply, hαTd]
    have hφd : φT d = σT d' := by rw [hφT, Perm.mul_apply, hαTd]
    have hφd' : φT d' = σT d := by rw [hφT, Perm.mul_apply, hαTd']
    have key : numCycles φT + 1 ≤ numCycles (removeFrom (removeFrom ψ d) d') := by
      by_cases hsc : φT.SameCycle d d'
      · have h1 : numCycles ψ = numCycles φT + 1 := numCycles_mul_swap_of_sameCycle hdd' hsc
        have h2 := numCycles_le_removeFrom ψ d
        have h3 := numCycles_le_removeFrom (removeFrom ψ d) d'
        omega
      · have h1 : numCycles ψ + 1 = numCycles φT := numCycles_mul_swap_of_not_sameCycle hsc
        have hσd : σT d ≠ d := by
          intro e
          apply hsc
          have : φT d' = d := by rw [hφd', e]
          have hs : φT.SameCycle d' d := ⟨1, by simpa using this⟩
          exact hs.symm
        have hσd' : σT d' ≠ d' := by
          intro e
          apply hsc
          have : φT d = d' := by rw [hφd, e]
          exact ⟨1, by simpa using this⟩
        have h2 : numCycles (removeFrom ψ d) = numCycles ψ + 1 :=
          numCycles_removeFrom_of_ne (by rw [hψd]; exact hσd)
        have hψ1 : removeFrom ψ d d' ≠ d' := by
          simp only [removeFrom, Perm.mul_apply]
          by_cases hinv : ψ⁻¹ d = d'
          · rw [hinv, swap_apply_left, hψd]
            intro e
            apply hloop d
            have : σT.SameCycle d (σT d) := sameCycle_apply_right.2 (SameCycle.refl _ _)
            have := h.sameCycle_le _ _ this
            rwa [e] at this
          · rw [swap_apply_of_ne_of_ne (Ne.symm hinv) hdd'.symm, hψd']
            exact hσd'
        have h3 : numCycles (removeFrom (removeFrom ψ d) d') =
            numCycles (removeFrom ψ d) + 1 := numCycles_removeFrom_of_ne hψ1
        omega
    have hc : 2 * numCycles M.φ + T.card ≤ 2 * numCycles φT := h.card_le
    rw [hcard, heq]
    omega

 
theorem exists_isRestrict (hloop : ∀ x, ¬ M.σ.SameCycle x (M.α x)) (T : Finset D)
    (hT : ∀ x ∈ T, M.α x ∈ T) : ∃ σT αT : Perm D, M.IsRestrict T σT αT := by
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
    · exact ⟨_, _, M.isRestrict_empty⟩
    set T₀ := (T.erase d).erase (M.α d) with hT₀
    have hmem : ∀ x, x ∈ T₀ ↔ x ≠ M.α d ∧ x ≠ d ∧ x ∈ T := by
      intro x; simp [hT₀]
    have hdT₀ : d ∉ T₀ := by rw [hmem]; tauto
    have hd'T₀ : M.α d ∉ T₀ := by rw [hmem]; tauto
    have hsub : T₀ ⊂ T := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨d, hd, hdT₀⟩
      · intro x hx; exact ((hmem x).1 hx).2.2
    have hT₀cl : ∀ x ∈ T₀, M.α x ∈ T₀ := by
      intro x hx
      rw [hmem] at hx ⊢
      refine ⟨fun e => hx.2.1 (M.α.injective e), fun e => hx.1 ?_, hT x hx.2.2⟩
      rw [← e, M.α_α]
    obtain ⟨σ₀, α₀, h₀⟩ := ih T₀ hsub hT₀cl
    have hTeq : insert d (insert (M.α d) T₀) = T := by
      ext x
      rw [Finset.mem_insert, Finset.mem_insert, hmem]
      constructor
      · rintro (rfl | rfl | ⟨-, -, hx⟩)
        · exact hd
        · exact hT _ hd
        · exact hx
      · intro hx
        by_cases h1 : x = d
        · exact Or.inl h1
        by_cases h2 : x = M.α d
        · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨h2, h1, hx⟩)
    exact ⟨_, _, hTeq ▸ M.isRestrict_insert hloop h₀ hdT₀ hd'T₀⟩

end CMap

end GNW

 

namespace SimpleGraph

namespace RotationSystem

open GNW Equiv Function

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma fst_eq_of_sameCycle_restrict {H : SimpleGraph V} [DecidableRel H.Adj] (ρ : H.RotationSystem)
    {x y : H.Dart} (h : ρ.σ.SameCycle x y) : x.fst = y.fst := by
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, ρ.fst_σ, ih]

 

theorem exists_restrict_of_le {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) (ρ : H.RotationSystem) : ∃ ρ' : G.RotationSystem, ρ.euler ≤ ρ'.euler := by
  classical
  set M := ρ.toCMap with hM
  have hloop : ∀ x, ¬ M.σ.SameCycle x (M.α x) := by
    intro x hx
    have := fst_eq_of_sameCycle_restrict ρ hx
    exact x.fst_ne_snd this
  set T : Finset H.Dart := Finset.univ.filter (fun x => ¬ G.Adj x.fst x.snd) with hTdef
  have hmemT : ∀ x, x ∈ T ↔ ¬ G.Adj x.fst x.snd := by intro x; simp [hTdef]
  have hT : ∀ x ∈ T, M.α x ∈ T := by
    intro x hx
    rw [hmemT] at hx ⊢
    intro h'
    exact hx h'.symm
  obtain ⟨σT, αT, h⟩ := M.exists_isRestrict hloop T hT
  
  let ι : G.Dart → H.Dart := fun d => ⟨d.toProd, hGH d.adj⟩
  have hι : Injective ι := by
    intro a b hab
    have h' : (ι a).toProd = (ι b).toProd := congrArg Dart.toProd hab
    exact Dart.ext _ _ h'
  have hpres : ∀ x : H.Dart, G.Adj x.fst x.snd → G.Adj (σT x).fst (σT x).snd := by
    intro x hx
    have hxT : x ∉ T := by rw [hmemT]; exact not_not.2 hx
    by_contra hc
    have hc' : σT x ∈ T := (hmemT _).2 hc
    have := h.σ_fixed _ hc'
    exact hxT (σT.injective this ▸ hc')
  have hpres' : ∀ x : H.Dart, G.Adj x.fst x.snd → G.Adj (σT⁻¹ x).fst (σT⁻¹ x).snd := by
    intro x hx
    have hxT : x ∉ T := by rw [hmemT]; exact not_not.2 hx
    by_contra hc
    have hc' : σT⁻¹ x ∈ T := (hmemT _).2 hc
    have := h.σ_fixed _ hc'
    rw [perm_apply_inv] at this
    exact hxT (this ▸ hc')
  let f1 : G.Dart → G.Dart := fun d => ⟨(σT (ι d)).toProd, hpres (ι d) d.adj⟩
  let f2 : G.Dart → G.Dart := fun d => ⟨(σT⁻¹ (ι d)).toProd, hpres' (ι d) d.adj⟩
  have hf1 : ∀ d, ι (f1 d) = σT (ι d) := fun d => rfl
  have hf2 : ∀ d, ι (f2 d) = σT⁻¹ (ι d) := fun d => rfl
  let σ' : Perm G.Dart :=
    { toFun := f1
      invFun := f2
      left_inv := fun d => hι (by rw [hf2, hf1, perm_inv_apply])
      right_inv := fun d => hι (by rw [hf1, hf2, perm_apply_inv]) }
  have hcomm : ∀ d, ι (σ' d) = σT (ι d) := fun d => rfl
  have hnotT : ∀ d : G.Dart, ι d ∉ T := by
    intro d; rw [hmemT]; exact not_not.2 d.adj
  let ρ' : G.RotationSystem :=
    { σ := σ'
      fst_σ := fun d => by
        have h1 : σT.SameCycle (ι d) (σT (ι d)) :=
          Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
        exact (fst_eq_of_sameCycle_restrict ρ (h.sameCycle_le _ _ h1)).symm
      sameCycle := fun d e hde => by
        have h1 : ρ.σ.SameCycle (ι d) (ι e) := ρ.sameCycle (ι d) (ι e) hde
        have h2 := h.sameCycle_ge _ _ (hnotT d) (hnotT e) h1
        exact (sameCycle_semiconj_iff hι hcomm d e).1 h2 }
  refine ⟨ρ', ?_⟩
  
  have hfaces : numCycles (σT * αT) =
      numCycles ρ'.toCMap.φ + Nat.card {x : H.Dart // ¬ G.Adj x.fst x.snd} := by
    refine numCycles_semiconj hι (fun b => ?_) (fun x => G.Adj x.fst x.snd) (fun x => ?_)
      (fun x hx => ?_)
    · show σT (ι b.symm) = σT (αT (ι b))
      rw [h.α_apply, ite_eq_right (hnotT b)]
      rfl
    · exact ⟨fun hx => ⟨⟨x.toProd, hx⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.adj⟩
    · have hxT : x ∈ T := (hmemT x).2 hx
      rw [Perm.mul_apply, h.α_apply, ite_eq_left hxT, h.σ_fixed x hxT]
  have hTcard : Nat.card {x : H.Dart // ¬ G.Adj x.fst x.snd} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  
  let e : G.Dart ≃ {x : H.Dart // G.Adj x.fst x.snd} :=
    { toFun := fun d => ⟨ι d, d.adj⟩
      invFun := fun x => ⟨x.1.toProd, x.2⟩
      left_inv := fun d => rfl
      right_inv := fun x => rfl }
  have hdarts : Fintype.card H.Dart = Fintype.card G.Dart + T.card := by
    rw [Fintype.card_congr e, Fintype.card_subtype, hTdef,
      Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hEH : Fintype.card H.Dart = 2 * Nat.card H.edgeSet := by
    rw [H.dart_card_eq_twice_card_edges, edgeFinset_card, Nat.card_eq_fintype_card]
  have hEG : Fintype.card G.Dart = 2 * Nat.card G.edgeSet := by
    rw [G.dart_card_eq_twice_card_edges, edgeFinset_card, Nat.card_eq_fintype_card]
  have hc := h.card_le
  have e1 : ρ.numFaces = numCycles M.φ := rfl
  have e2 : ρ'.numFaces = numCycles ρ'.toCMap.φ := rfl
  unfold RotationSystem.euler
  rw [e1, e2]
  omega

 
theorem exists_restrict {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) (_hG : G.Connected) (ρ : H.RotationSystem) :
    ∃ ρ' : G.RotationSystem, ρ.euler ≤ ρ'.euler :=
  exists_restrict_of_le hGH ρ

end RotationSystem

end SimpleGraph
end Source_EmbeddingRestrict

section Source_EmbeddingApex
open Equiv Function

namespace GNW.CMap


 

section Label

variable {α β : Type*} [Fintype α] [DecidableEq α]

 
theorem natCard_sameCycle_eq_range (f : Perm α) (g : α → β)
    (hinv : ∀ x, g (f x) = g x) (hfib : ∀ x y, g x = g y → f.SameCycle x y) :
    Nat.card (Quotient (Perm.SameCycle.setoid f)) = Nat.card (Set.range g) := by
  have hpow : ∀ n : ℕ, ∀ x, g ((f ^ n) x) = g x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ', Perm.mul_apply, hinv, ih]
  have hresp : ∀ x y, f.SameCycle x y → g x = g y := by
    intro x y h
    obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
    exact (hpow n x).symm
  let F : Quotient (Perm.SameCycle.setoid f) → Set.range g :=
    Quotient.lift (fun x => ⟨g x, x, rfl⟩) (fun x y h => Subtype.ext (hresp x y h))
  refine Nat.card_eq_of_bijective F ⟨?_, ?_⟩
  · intro a b hab
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound (hfib _ _ (congrArg Subtype.val hab))
  · rintro ⟨_, x, rfl⟩
    exact ⟨Quotient.mk _ x, rfl⟩

 
theorem natCard_sameCycle_eq_of_surjective (f : Perm α) (g : α → β)
    (hinv : ∀ x, g (f x) = g x) (hfib : ∀ x y, g x = g y → f.SameCycle x y)
    (hsurj : Surjective g) :
    Nat.card (Quotient (Perm.SameCycle.setoid f)) = Nat.card β := by
  rw [natCard_sameCycle_eq_range f g hinv hfib, Set.range_eq_univ.2 hsurj, Nat.card_univ]

 
lemma label_eq_of_sameCycle {f : Perm α} {g : α → β} (hinv : ∀ x, g (f x) = g x) {x y : α}
    (h : f.SameCycle x y) : g x = g y := by
  have hpow : ∀ n : ℕ, ∀ x, g ((f ^ n) x) = g x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ', Perm.mul_apply, hinv, ih]
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
  exact (hpow n x).symm

 
lemma sameCycle_of_step {γ : Type*} [Fintype γ] [DecidableEq γ] {f : Perm α} {g : Perm γ}
    (ι : γ → α) (h : ∀ y, f.SameCycle (ι y) (ι (g y))) {y z : γ} (hyz : g.SameCycle y z) :
    f.SameCycle (ι y) (ι z) := by
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 hyz
  clear hyz
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (h _)

end Label

 

section SwapProd

variable {β ι : Type*} [DecidableEq β] (a b : ι → β)

 
def swapProd (l : List ι) : Perm β := (l.map fun i => swap (a i) (b i)).prod

variable {a b}

lemma swapProd_cons (j : ι) (l : List ι) :
    swapProd a b (j :: l) = swap (a j) (b j) * swapProd a b l := by
  simp [swapProd]

lemma swapProd_apply_of_ne {l : List ι} {x : β} (hx : ∀ i ∈ l, x ≠ a i ∧ x ≠ b i) :
    swapProd a b l x = x := by
  induction l with
  | nil => simp [swapProd]
  | cons j l ih =>
    rw [swapProd_cons, Perm.mul_apply, ih (fun i hi => hx i (List.mem_cons_of_mem _ hi))]
    have := hx j List.mem_cons_self
    exact swap_apply_of_ne_of_ne this.1 this.2

variable (ha : Injective a) (hb : Injective b) (hab : ∀ i j, a i ≠ b j)
include ha hb hab

lemma swapProd_apply_left {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    swapProd a b l (a i) = b i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [swapProd_cons, Perm.mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [swapProd_apply_of_ne (fun k hk => ⟨fun h => hl.1 (by rw [ha h]; exact hk), hab i k⟩),
        swap_apply_left]
    · rw [ih hl.2 ((List.mem_cons.1 hi).resolve_left hij)]
      exact swap_apply_of_ne_of_ne (fun h => hab j i h.symm) (fun h => hij (hb h))

lemma swapProd_apply_right {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    swapProd a b l (b i) = a i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [swapProd_cons, Perm.mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [swapProd_apply_of_ne (fun k hk => ⟨fun h => hab k i h.symm,
          fun h => hl.1 (by rw [hb h]; exact hk)⟩), swap_apply_right]
    · rw [ih hl.2 ((List.mem_cons.1 hi).resolve_left hij)]
      exact swap_apply_of_ne_of_ne (fun h => hij (ha h)) (hab i j)

end SwapProd

 

 
def apexRot (m : ℕ) : Perm (Fin (m + 1) × Bool) where
  toFun p := if p.2 then (p.1 - 1, true) else p
  invFun p := if p.2 then (p.1 + 1, true) else p
  left_inv p := by rcases p with ⟨i, _ | _⟩ <;> simp
  right_inv p := by rcases p with ⟨i, _ | _⟩ <;> simp

@[simp] lemma apexRot_true (m : ℕ) (i : Fin (m + 1)) : apexRot m (i, true) = (i - 1, true) := rfl
@[simp] lemma apexRot_false (m : ℕ) (i : Fin (m + 1)) : apexRot m (i, false) = (i, false) := rfl

 
def apexFlip (m : ℕ) : Perm (Fin (m + 1) × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp

@[simp] lemma apexFlip_apply (m : ℕ) (p : Fin (m + 1) × Bool) : apexFlip m p = (p.1, !p.2) := rfl

variable {D : Type*} [DecidableEq D]

 
def apexSwaps (m : ℕ) (c : Fin (m + 1) → D) : Perm (D ⊕ (Fin (m + 1) × Bool)) :=
  swapProd (fun i => Sum.inl (c i)) (fun i => Sum.inr (i, false)) (List.finRange (m + 1))

 
def addApex (M : CMap D) (m : ℕ) (c : Fin (m + 1) → D) : CMap (D ⊕ (Fin (m + 1) × Bool)) where
  σ := Perm.sumCongr M.σ (apexRot m) * apexSwaps m c
  α := Perm.sumCongr M.α (apexFlip m)
  α_α := by rintro (d | ⟨i, b⟩) <;> simp
  α_ne := by rintro (d | ⟨i, b⟩) <;> simp [M.α_ne]

variable (M : CMap D) (m : ℕ) (c : Fin (m + 1) → D)

section Apply

variable {m c}

lemma apexSwaps_inl_c (hc : Injective c) (i : Fin (m + 1)) :
    apexSwaps m c (Sum.inl (c i)) = Sum.inr (i, false) :=
  swapProd_apply_left (a := fun i => Sum.inl (c i)) (b := fun i => Sum.inr (i, false))
    (fun _ _ h => hc (Sum.inl_injective h)) (fun _ _ h => by simpa using h)
    (fun _ _ => Sum.inl_ne_inr) (List.nodup_finRange _) (List.mem_finRange i)

lemma apexSwaps_inr_false (hc : Injective c) (i : Fin (m + 1)) :
    apexSwaps m c (Sum.inr (i, false)) = Sum.inl (c i) :=
  swapProd_apply_right (a := fun i => Sum.inl (c i)) (b := fun i => Sum.inr (i, false))
    (fun _ _ h => hc (Sum.inl_injective h)) (fun _ _ h => by simpa using h)
    (fun _ _ => Sum.inl_ne_inr) (List.nodup_finRange _) (List.mem_finRange i)

lemma apexSwaps_inl_of {d : D} (hd : ∀ i, d ≠ c i) : apexSwaps m c (Sum.inl d) = Sum.inl d :=
  swapProd_apply_of_ne (fun i _ => ⟨fun h => hd i (Sum.inl_injective h), Sum.inl_ne_inr⟩)

lemma apexSwaps_inr_true (i : Fin (m + 1)) :
    apexSwaps m c (Sum.inr (i, true)) = Sum.inr (i, true) :=
  swapProd_apply_of_ne (fun _ _ => ⟨Sum.inr_ne_inl, fun h => by simp at h⟩)

@[simp] lemma addApex_α_inl (d : D) : (M.addApex m c).α (Sum.inl d) = Sum.inl (M.α d) := rfl

@[simp] lemma addApex_α_inr (i : Fin (m + 1)) (b : Bool) :
    (M.addApex m c).α (Sum.inr (i, b)) = Sum.inr (i, !b) := rfl

lemma addApex_σ_inl_c (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).σ (Sum.inl (c i)) = Sum.inr (i, false) := by
  simp [addApex, Perm.mul_apply, apexSwaps_inl_c hc i]

lemma addApex_σ_inl_of {d : D} (hd : ∀ i, d ≠ c i) :
    (M.addApex m c).σ (Sum.inl d) = Sum.inl (M.σ d) := by
  simp [addApex, Perm.mul_apply, apexSwaps_inl_of hd]

lemma addApex_σ_inr_false (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).σ (Sum.inr (i, false)) = Sum.inl (M.σ (c i)) := by
  simp [addApex, Perm.mul_apply, apexSwaps_inr_false hc i]

lemma addApex_σ_inr_true (i : Fin (m + 1)) :
    (M.addApex m c).σ (Sum.inr (i, true)) = Sum.inr (i - 1, true) := by
  simp [addApex, Perm.mul_apply, apexSwaps_inr_true i]

lemma addApex_φ_inl_αc (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).φ (Sum.inl (M.α (c i))) = Sum.inr (i, false) := by
  rw [φ_apply, addApex_α_inl, M.α_α', addApex_σ_inl_c M hc]

lemma addApex_φ_inl_of {d : D} (hd : ∀ i, d ≠ M.α (c i)) :
    (M.addApex m c).φ (Sum.inl d) = Sum.inl (M.φ d) := by
  rw [φ_apply, addApex_α_inl, addApex_σ_inl_of M, φ_apply]
  intro i h
  exact hd i (by rw [← h, M.α_α'])

lemma addApex_φ_inr_true (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).φ (Sum.inr (i, true)) = Sum.inl (M.σ (c i)) := by
  rw [φ_apply, addApex_α_inr, Bool.not_true, addApex_σ_inr_false M hc]

lemma addApex_φ_inr_false (i : Fin (m + 1)) :
    (M.addApex m c).φ (Sum.inr (i, false)) = Sum.inr (i - 1, true) := by
  rw [φ_apply, addApex_α_inr, Bool.not_false, addApex_σ_inr_true M]

end Apply

 

section VertexEdge

variable [Fintype D] {m}

 
lemma addApex_σ_sameCycle_true {c : Fin (m + 1) → D} (i j : Fin (m + 1)) :
    (M.addApex m c).σ.SameCycle (Sum.inr (i, true)) (Sum.inr (j, true)) := by
  have step : ∀ k : Fin (m + 1),
      (M.addApex m c).σ.SameCycle (Sum.inr (k, true)) (Sum.inr (k - 1, true)) := by
    intro k
    have := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inr (k, true))).apply_right
    rwa [addApex_σ_inr_true] at this
  have toZero : ∀ n : ℕ, ∀ k : Fin (m + 1), k.val = n →
      (M.addApex m c).σ.SameCycle (Sum.inr (k, true)) (Sum.inr (0, true)) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := by ext; simpa using hk
      exact Perm.SameCycle.refl _ _
    | succ n ih =>
      intro k hk
      have hk0 : k ≠ 0 := fun h => by simp [h] at hk
      refine (step k).trans (ih _ ?_)
      simp [Fin.coe_sub_one, hk0, hk]
  exact (toZero _ i rfl).trans (toZero _ j rfl).symm

 
def apexVLabel (c : Fin (m + 1) → D) : D ⊕ (Fin (m + 1) × Bool) → M.Vertex ⊕ Unit
  | Sum.inl d => Sum.inl (M.vert d)
  | Sum.inr (i, false) => Sum.inl (M.vert (c i))
  | Sum.inr (_, true) => Sum.inr ()

 
theorem addApex_numV {c : Fin (m + 1) → D} (hc : Injective c) :
    (M.addApex m c).numV = M.numV + 1 := by
  have hinv : ∀ x, M.apexVLabel c ((M.addApex m c).σ x) = M.apexVLabel c x := by
    rintro (d | ⟨i, _ | _⟩)
    · by_cases hd : ∃ i, d = c i
      · obtain ⟨i, rfl⟩ := hd
        rw [addApex_σ_inl_c M hc]; rfl
      · push Not at hd
        rw [addApex_σ_inl_of M hd]
        simp [apexVLabel]
    · rw [addApex_σ_inr_false M hc]; simp [apexVLabel]
    · rw [addApex_σ_inr_true]; rfl
  have stepL : ∀ y : D, (M.addApex m c).σ.SameCycle (Sum.inl y) (Sum.inl (M.σ y)) := by
    intro y
    by_cases hy : ∃ i, y = c i
    · obtain ⟨i, rfl⟩ := hy
      have h := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inl (c i))).apply_right.apply_right
      rwa [addApex_σ_inl_c M hc, addApex_σ_inr_false M hc] at h
    · push Not at hy
      have h := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inl y)).apply_right
      rwa [addApex_σ_inl_of M hy] at h
  let base : M.Vertex ⊕ Unit → D ⊕ (Fin (m + 1) × Bool) := fun v =>
    match v with
    | Sum.inl v => Sum.inl v.out
    | Sum.inr _ => Sum.inr (0, true)
  have hl : ∀ d : D, (M.addApex m c).σ.SameCycle (Sum.inl d) (Sum.inl (M.vert d).out) :=
    fun d => sameCycle_of_step Sum.inl stepL ((M.vert_eq_iff _ _).1 (Quotient.out_eq _).symm)
  have hbase : ∀ x, (M.addApex m c).σ.SameCycle x (base (M.apexVLabel c x)) := by
    rintro (d | ⟨i, _ | _⟩)
    · exact hl d
    · have h := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inl (c i))).apply_right
      rw [addApex_σ_inl_c M hc] at h
      exact h.symm.trans (hl (c i))
    · exact M.addApex_σ_sameCycle_true i 0
  have hfib : ∀ x y, M.apexVLabel c x = M.apexVLabel c y →
      (M.addApex m c).σ.SameCycle x y := by
    intro x y h
    have hy := hbase y
    rw [← h] at hy
    exact (hbase x).trans hy.symm
  have hsurj : Surjective (M.apexVLabel c) := by
    rintro (v | u)
    · exact ⟨Sum.inl v.out, congrArg Sum.inl (Quotient.out_eq v)⟩
    · exact ⟨Sum.inr (0, true), rfl⟩
  show Nat.card (Quotient (Perm.SameCycle.setoid (M.addApex m c).σ)) = Nat.card M.Vertex + 1
  rw [natCard_sameCycle_eq_of_surjective _ _ hinv hfib hsurj, Nat.card_sum, Nat.card_unique (α := Unit)]

 
def apexELabel : D ⊕ (Fin (m + 1) × Bool) → M.Edge ⊕ Fin (m + 1)
  | Sum.inl d => Sum.inl (M.edge d)
  | Sum.inr (i, _) => Sum.inr i

 
theorem addApex_numE (c : Fin (m + 1) → D) : (M.addApex m c).numE = M.numE + (m + 1) := by
  have hinv : ∀ x, M.apexELabel ((M.addApex m c).α x) = M.apexELabel (m := m) x := by
    rintro (d | ⟨i, b⟩) <;> simp [apexELabel]
  have hl : ∀ d : D, (M.addApex m c).α.SameCycle (Sum.inl d) (Sum.inl (M.edge d).out) :=
    fun d => sameCycle_of_step Sum.inl (fun y => (Perm.SameCycle.refl _ _).apply_right)
      ((M.edge_eq_iff _ _).1 (Quotient.out_eq _).symm)
  let base : M.Edge ⊕ Fin (m + 1) → D ⊕ (Fin (m + 1) × Bool) := fun v =>
    match v with
    | Sum.inl e => Sum.inl e.out
    | Sum.inr i => Sum.inr (i, true)
  have hbase : ∀ x, (M.addApex m c).α.SameCycle x (base (M.apexELabel x)) := by
    rintro (d | ⟨i, _ | _⟩)
    · exact hl d
    · exact (Perm.SameCycle.refl _ _).apply_right
    · exact Perm.SameCycle.refl _ _
  have hfib : ∀ x y, M.apexELabel (m := m) x = M.apexELabel y →
      (M.addApex m c).α.SameCycle x y := by
    intro x y h
    have hy := hbase y
    rw [← h] at hy
    exact (hbase x).trans hy.symm
  have hsurj : Surjective (M.apexELabel (m := m)) := by
    rintro (e | i)
    · exact ⟨Sum.inl e.out, congrArg Sum.inl (Quotient.out_eq e)⟩
    · exact ⟨Sum.inr (i, true), rfl⟩
  show Nat.card (Quotient (Perm.SameCycle.setoid (M.addApex m c).α)) = Nat.card M.Edge + (m + 1)
  rw [natCard_sameCycle_eq_of_surjective _ _ hinv hfib hsurj, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin (m + 1)), Fintype.card_fin]

end VertexEdge

 

 
theorem addApex_connected {m : ℕ} {c : Fin (m + 1) → D} (hc : Injective c) (hM : M.Connected) :
    (M.addApex m c).Connected := by
  intro x y
  have stepσ : ∀ x, Relation.ReflTransGen
      (fun x y => y = (M.addApex m c).σ x ∨ y = (M.addApex m c).α x) x ((M.addApex m c).σ x) :=
    fun x => Relation.ReflTransGen.single (Or.inl rfl)
  have stepα : ∀ x, Relation.ReflTransGen
      (fun x y => y = (M.addApex m c).σ x ∨ y = (M.addApex m c).α x) x ((M.addApex m c).α x) :=
    fun x => Relation.ReflTransGen.single (Or.inr rfl)
  have hinl : ∀ d e : D, Relation.ReflTransGen
      (fun x y => y = (M.addApex m c).σ x ∨ y = (M.addApex m c).α x) (Sum.inl d) (Sum.inl e) := by
    intro d e
    have h := hM d e
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rcases hst with rfl | rfl
      · rename_i b _
        by_cases hb : ∃ i, b = c i
        · obtain ⟨i, rfl⟩ := hb
          have h1 := stepσ (Sum.inl (c i))
          rw [addApex_σ_inl_c M hc] at h1
          have h2 := stepσ (Sum.inr (i, false))
          rw [addApex_σ_inr_false M hc] at h2
          exact (ih.trans h1).trans h2
        · push Not at hb
          have h1 := stepσ (Sum.inl b)
          rw [addApex_σ_inl_of M hb] at h1
          exact ih.trans h1
      · exact ih.trans (stepα _)
  have toInl : ∀ x, ∃ d, Relation.ReflTransGen
      (fun x y => y = (M.addApex m c).σ x ∨ y = (M.addApex m c).α x) x (Sum.inl d) := by
    rintro (d | ⟨i, _ | _⟩)
    · exact ⟨d, Relation.ReflTransGen.refl⟩
    · have h1 := stepσ (Sum.inr (i, false))
      rw [addApex_σ_inr_false M hc] at h1
      exact ⟨_, h1⟩
    · have h0 := stepα (Sum.inr (i, true))
      have h1 := stepσ (Sum.inr (i, false))
      rw [addApex_σ_inr_false M hc] at h1
      exact ⟨_, h0.trans h1⟩
  have fromInl : ∀ y, ∃ e, Relation.ReflTransGen
      (fun x y => y = (M.addApex m c).σ x ∨ y = (M.addApex m c).α x) (Sum.inl e) y := by
    rintro (d | ⟨i, _ | _⟩)
    · exact ⟨d, Relation.ReflTransGen.refl⟩
    · have h1 := stepσ (Sum.inl (c i))
      rw [addApex_σ_inl_c M hc] at h1
      exact ⟨_, h1⟩
    · have h1 := stepσ (Sum.inl (c i))
      rw [addApex_σ_inl_c M hc] at h1
      exact ⟨_, h1.trans (stepα _)⟩
  obtain ⟨d, hd⟩ := toInl x
  obtain ⟨e, he⟩ := fromInl y
  exact (hd.trans (hinl d e)).trans he

 

section Faces

variable [Fintype D] {m}

 

def FirstHitAt (d : D) (j : Fin (m + 1)) (n : ℕ) : Prop :=
  (M.φ ^ n) d = M.α (c j) ∧ ∀ k < n, ∀ j', (M.φ ^ k) d ≠ M.α (c j')

 
def FirstHit (d : D) (j : Fin (m + 1)) : Prop := ∃ n, M.FirstHitAt c d j n

variable {M c}

lemma FirstHitAt.unique (hc : Injective c) {d : D} {j₁ j₂ : Fin (m + 1)} {n₁ n₂ : ℕ}
    (h₁ : M.FirstHitAt c d j₁ n₁) (h₂ : M.FirstHitAt c d j₂ n₂) : j₁ = j₂ ∧ n₁ = n₂ := by
  have hn : n₁ = n₂ := by
    rcases lt_trichotomy n₁ n₂ with h | h | h
    · exact absurd h₁.1 (h₂.2 n₁ h j₁)
    · exact h
    · exact absurd h₂.1 (h₁.2 n₂ h j₂)
  subst hn
  exact ⟨hc (M.α.injective (h₁.1.symm.trans h₂.1)), rfl⟩

lemma FirstHit.unique (hc : Injective c) {d : D} {j₁ j₂ : Fin (m + 1)}
    (h₁ : M.FirstHit c d j₁) (h₂ : M.FirstHit c d j₂) : j₁ = j₂ := by
  obtain ⟨_, h₁⟩ := h₁
  obtain ⟨_, h₂⟩ := h₂
  exact (h₁.unique hc h₂).1

lemma firstHitAt_self (j : Fin (m + 1)) : M.FirstHitAt c (M.α (c j)) j 0 :=
  ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

lemma firstHitAt_succ_iff {d : D} (hd : ∀ j, d ≠ M.α (c j)) {j : Fin (m + 1)} {n : ℕ} :
    M.FirstHitAt c d j (n + 1) ↔ M.FirstHitAt c (M.φ d) j n := by
  have hp : ∀ k, (M.φ ^ (k + 1)) d = (M.φ ^ k) (M.φ d) := fun k => by
    rw [pow_succ, Perm.mul_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← hp]; exact h1, fun k hk j' => by rw [← hp]; exact h2 (k + 1) (by omega) j'⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [hp]; exact h1, fun k hk j' => ?_⟩
    rcases k with _ | k
    · simpa using hd j'
    · rw [hp]; exact h2 k (by omega) j'

 

lemma FirstHitAt.of_le {d₀ : D} {j : Fin (m + 1)} {n k : ℕ} (h : M.FirstHitAt c d₀ j n)
    (hk : k ≤ n) : M.FirstHitAt c ((M.φ ^ k) d₀) j (n - k) := by
  refine ⟨?_, fun t ht j' => ?_⟩
  · rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hk]; exact h.1
  · rw [← Perm.mul_apply, ← pow_add]; exact h.2 (t + k) (by omega) j'

lemma exists_firstHitAt {d : D} (h : ∃ n j, (M.φ ^ n) d = M.α (c j)) :
    ∃ j n, M.FirstHitAt c d j n := by
  classical
  obtain ⟨j, hj⟩ := Nat.find_spec h
  exact ⟨j, Nat.find h, hj, fun k hk j' hk' => Nat.find_min h hk ⟨j', hk'⟩⟩

 
lemma addApex_φ_pow_inl {d : D} (hd : ∀ n j, (M.φ ^ n) d ≠ M.α (c j)) (n : ℕ) :
    ((M.addApex m c).φ ^ n) (Sum.inl d) = Sum.inl ((M.φ ^ n) d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, addApex_φ_inl_of M (hd n), ← Perm.mul_apply, ← pow_succ']

 
lemma addApex_sameCycle_of_firstHit (hc : Injective c) {d : D} {j : Fin (m + 1)}
    (h : M.FirstHit c d j) : (M.addApex m c).φ.SameCycle (Sum.inl d) (Sum.inr (j, false)) := by
  obtain ⟨n, h1, h2⟩ := h
  have hk : ∀ k ≤ n, ((M.addApex m c).φ ^ k) (Sum.inl d) = Sum.inl ((M.φ ^ k) d) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hkn
      rw [pow_succ', Perm.mul_apply, ih (by omega),
        addApex_φ_inl_of M (fun i => h2 k (by omega) i), ← Perm.mul_apply, ← pow_succ']
  exact sameCycle_iff_nat.2 ⟨n + 1, by
    rw [pow_succ', Perm.mul_apply, hk n le_rfl, h1, addApex_φ_inl_αc M hc]⟩

lemma addApex_sameCycle_inr_false (j : Fin (m + 1)) :
    (M.addApex m c).φ.SameCycle (Sum.inr (j, false)) (Sum.inr (j - 1, true)) := by
  have := (Perm.SameCycle.refl (M.addApex m c).φ (Sum.inr (j, false))).apply_right
  rwa [addApex_φ_inr_false] at this

variable (M c) in
open Classical in
 
noncomputable def apexFLabel : D ⊕ (Fin (m + 1) × Bool) → M.Face ⊕ Fin (m + 1)
  | Sum.inl d => if h : ∃ j, M.FirstHit c d j then Sum.inr (h.choose - 1) else Sum.inl (M.face d)
  | Sum.inr (i, true) => Sum.inr i
  | Sum.inr (i, false) => Sum.inr (i - 1)

lemma apexFLabel_inl_of_firstHit (hc : Injective c) {d : D} {j : Fin (m + 1)}
    (h : M.FirstHit c d j) : M.apexFLabel c (Sum.inl d) = Sum.inr (j - 1) := by
  have hex : ∃ j, M.FirstHit c d j := ⟨j, h⟩
  rw [apexFLabel, dite_eq_left hex, hex.choose_spec.unique hc h]

lemma apexFLabel_inl_of_not {d : D} (h : ∀ j, ¬ M.FirstHit c d j) :
    M.apexFLabel c (Sum.inl d) = Sum.inl (M.face d) := by
  rw [apexFLabel, dite_eq_right (not_exists.2 h)]

@[simp] lemma apexFLabel_inr_true (i : Fin (m + 1)) :
    M.apexFLabel c (Sum.inr (i, true)) = Sum.inr i := rfl

@[simp] lemma apexFLabel_inr_false (i : Fin (m + 1)) :
    M.apexFLabel c (Sum.inr (i, false)) = Sum.inr (i - 1) := rfl

lemma apexFLabel_eq_inl {x : D ⊕ (Fin (m + 1) × Bool)} {F : M.Face}
    (h : M.apexFLabel c x = Sum.inl F) :
    ∃ d, x = Sum.inl d ∧ (∀ j, ¬ M.FirstHit c d j) ∧ M.face d = F := by
  rcases x with d | ⟨i, _ | _⟩
  · by_cases hex : ∃ j, M.FirstHit c d j
    · rw [apexFLabel, dite_eq_left hex] at h; cases h
    · rw [apexFLabel_inl_of_not (not_exists.1 hex)] at h
      exact ⟨d, rfl, not_exists.1 hex, Sum.inl_injective h⟩
  · cases h
  · cases h

 
lemma apexFLabel_φ (hc : Injective c) (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1))
    (x : D ⊕ (Fin (m + 1) × Bool)) :
    M.apexFLabel c ((M.addApex m c).φ x) = M.apexFLabel c x := by
  rcases x with d | ⟨i, _ | _⟩
  · by_cases hd : ∃ j, d = M.α (c j)
    · obtain ⟨j, rfl⟩ := hd
      rw [addApex_φ_inl_αc M hc, apexFLabel_inl_of_firstHit hc ⟨0, firstHitAt_self j⟩,
        apexFLabel_inr_false]
    · push Not at hd
      rw [addApex_φ_inl_of M hd]
      by_cases hex : ∃ j, M.FirstHit c (M.φ d) j
      · obtain ⟨j, n, hn⟩ := hex
        rw [apexFLabel_inl_of_firstHit hc ⟨n, hn⟩,
          apexFLabel_inl_of_firstHit hc ⟨n + 1, (firstHitAt_succ_iff hd).2 hn⟩]
      · have hex' : ∀ j, ¬ M.FirstHit c d j := by
          rintro j ⟨n, hn⟩
          rcases n with _ | n
          · exact hd j hn.1
          · exact hex ⟨j, n, (firstHitAt_succ_iff hd).1 hn⟩
        rw [apexFLabel_inl_of_not (not_exists.1 hex), apexFLabel_inl_of_not hex', face_φ]
  · rw [addApex_φ_inr_false, apexFLabel_inr_true, apexFLabel_inr_false]
  · rw [addApex_φ_inr_true M hc, apexFLabel_inl_of_firstHit hc (hseg i), apexFLabel_inr_true, add_sub_cancel_right]

 
lemma addApex_sameCycle_of_apexFLabel (hc : Injective c) {x : D ⊕ (Fin (m + 1) × Bool)}
    {i : Fin (m + 1)} (h : M.apexFLabel c x = Sum.inr i) :
    (M.addApex m c).φ.SameCycle x (Sum.inr (i, true)) := by
  rcases x with d | ⟨i', _ | _⟩
  · by_cases hex : ∃ j, M.FirstHit c d j
    · obtain ⟨j, hj⟩ := hex
      rw [apexFLabel_inl_of_firstHit hc hj] at h
      obtain rfl := Sum.inr_injective h
      exact (addApex_sameCycle_of_firstHit hc hj).trans (addApex_sameCycle_inr_false j)
    · rw [apexFLabel_inl_of_not (not_exists.1 hex)] at h; cases h
  · rw [apexFLabel_inr_false] at h
    obtain rfl := Sum.inr_injective h
    exact addApex_sameCycle_inr_false i'
  · rw [apexFLabel_inr_true] at h
    obtain rfl := Sum.inr_injective h
    exact Perm.SameCycle.refl _ _

 
lemma addApex_sameCycle_of_apexFLabel_inl {x y : D ⊕ (Fin (m + 1) × Bool)}
    {F : M.Face} (hx : M.apexFLabel c x = Sum.inl F) (hy : M.apexFLabel c y = Sum.inl F) :
    (M.addApex m c).φ.SameCycle x y := by
  obtain ⟨d, rfl, hd, rfl⟩ := apexFLabel_eq_inl hx
  obtain ⟨e, rfl, -, he⟩ := apexFLabel_eq_inl hy
  have hnot : ∀ n j, (M.φ ^ n) d ≠ M.α (c j) := by
    intro n j h
    obtain ⟨j', n', h'⟩ := exists_firstHitAt (c := c) ⟨n, j, h⟩
    exact hd j' ⟨n', h'⟩
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 ((M.face_eq_iff d e).1 he.symm)
  exact sameCycle_iff_nat.2 ⟨n, addApex_φ_pow_inl hnot n⟩

 

theorem addApex_numF (hc : Injective c) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) :
    (M.addApex m c).numF = M.numF + m := by
  have hαB : ∀ j, M.face (M.α (c j)) = B := fun j => (M.cornerFace_eq (c j)).symm.trans (hB j)
  have hitB : ∀ d j, M.FirstHit c d j → M.face d = B := by
    rintro d j ⟨n, h1, -⟩
    rw [← hαB j, ← h1]
    exact (M.face_eq_iff _ _).2 ((Perm.SameCycle.refl _ _).pow_right)
  have hfib : ∀ x y, M.apexFLabel c x = M.apexFLabel c y → (M.addApex m c).φ.SameCycle x y := by
    intro x y h
    rcases hx : M.apexFLabel c x with F | i
    · rw [hx] at h
      exact addApex_sameCycle_of_apexFLabel_inl hx h.symm
    · rw [hx] at h
      exact (addApex_sameCycle_of_apexFLabel hc hx).trans
        (addApex_sameCycle_of_apexFLabel hc h.symm).symm
  have hrange : Set.range (M.apexFLabel c) = {z | z ≠ Sum.inl B} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩ hx
      obtain ⟨d, rfl, hd, hdB⟩ := apexFLabel_eq_inl hx
      obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 ((M.face_eq_iff d (M.α (c 0))).1 (hdB.trans (hαB 0).symm))
      obtain ⟨j, n', h'⟩ := exists_firstHitAt (c := c) ⟨n, 0, hn⟩
      exact hd j ⟨n', h'⟩
    · intro hz
      rcases z with F | i
      · obtain ⟨d, rfl⟩ := M.face_surjective F
        have hd : ∀ j, ¬ M.FirstHit c d j := fun j h => hz (by rw [hitB d j h])
        exact ⟨Sum.inl d, apexFLabel_inl_of_not hd⟩
      · exact ⟨Sum.inr (i, true), rfl⟩
  show Nat.card (Quotient (Perm.SameCycle.setoid (M.addApex m c).φ)) = Nat.card M.Face + m
  rw [natCard_sameCycle_eq_range _ _ (apexFLabel_φ hc hseg) hfib, hrange, Set.coe_ofPred]
  have h := Nat.card_congr (Equiv.optionSubtypeNe (Sum.inl B : M.Face ⊕ Fin (m + 1)))
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_sum,
    Nat.card_eq_fintype_card (α := Fin (m + 1)), Fintype.card_fin,
    ← Nat.card_eq_fintype_card] at h
  omega

 


theorem addApex_face_apex_iff (hc : Injective c) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) (i : Fin (m + 1)) {n : ℕ}
    (hn : M.FirstHitAt c (M.σ (c i)) (i + 1) n) (x : D ⊕ (Fin (m + 1) × Bool)) :
    (M.addApex m c).φ.SameCycle (Sum.inr (i, true)) x ↔
      x = Sum.inr (i, true) ∨ x = Sum.inr (i + 1, false) ∨
        ∃ k ≤ n, x = Sum.inl ((M.φ ^ k) (M.σ (c i))) := by
  have hαB : ∀ j, M.face (M.α (c j)) = B := fun j => (M.cornerFace_eq (c j)).symm.trans (hB j)
  have hσB : ∀ j, M.face (M.σ (c j)) = B := hB
  constructor
  · intro h
    have hl := (label_eq_of_sameCycle (apexFLabel_φ hc hseg) h).symm
    rw [apexFLabel_inr_true] at hl
    rcases x with d | ⟨i', _ | _⟩
    · right; right
      by_cases hex : ∃ j, M.FirstHit c d j
      · obtain ⟨j, nd, hd1, hd2⟩ := hex
        rw [apexFLabel_inl_of_firstHit hc ⟨nd, hd1, hd2⟩] at hl
        have hj : j = i + 1 := by rw [← Sum.inr_injective hl, sub_add_cancel]
        subst hj
        
        have hdB : M.face d = B := by
          rw [← hαB (i + 1), ← hd1]
          exact (M.face_eq_iff _ _).2 ((Perm.SameCycle.refl _ _).pow_right)
        have hex : ∃ s, ∃ j, (M.φ ^ s) (M.σ (c j)) = d := by
          obtain ⟨s, hs⟩ := sameCycle_iff_nat.1
            ((M.face_eq_iff (M.σ (c i)) d).1 ((hσB i).trans hdB.symm))
          exact ⟨s, i, hs⟩
        classical
        obtain ⟨j, hj⟩ := Nat.find_spec hex
        set s := Nat.find hex with hs_def
        have hmin : ∀ r < s, ∀ j', (M.φ ^ r) (M.σ (c j)) ≠ M.α (c j') := by
          intro r hr j' h
          have h1 : (M.φ ^ (r + 1)) (M.σ (c j)) = M.σ (c j') := by
            rw [pow_succ', Perm.mul_apply, h, φ_apply, M.α_α']
          have h2 : (M.φ ^ (s - (r + 1))) (M.σ (c j')) = d := by
            rw [← h1, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (show r + 1 ≤ s by omega), hj]
          exact Nat.find_min hex (show s - (r + 1) < s by omega) ⟨j', h2⟩
        have hfa : M.FirstHitAt c (M.σ (c j)) (i + 1) (s + nd) := by
          refine ⟨by rw [add_comm s nd, pow_add, Perm.mul_apply, hj, hd1], fun k hk j' => ?_⟩
          by_cases hks : k < s
          · exact hmin k hks j'
          · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hks)
            rw [add_comm s t, pow_add, Perm.mul_apply, hj]
            exact hd2 t (by omega) j'
        obtain ⟨nj, hnj⟩ := hseg j
        have hji : j = i := add_right_cancel (hfa.unique hc hnj).1.symm
        subst hji
        have := (hfa.unique hc hn).2
        exact ⟨s, by omega, by rw [hj]⟩
      · rw [apexFLabel_inl_of_not (not_exists.1 hex)] at hl; cases hl
    · right; left
      rw [apexFLabel_inr_false] at hl
      rw [← Sum.inr_injective hl, sub_add_cancel]
    · left
      rw [apexFLabel_inr_true] at hl
      rw [Sum.inr_injective hl]
  · rintro (rfl | rfl | ⟨k, hk, rfl⟩)
    · exact Perm.SameCycle.refl _ _
    · exact (addApex_sameCycle_of_apexFLabel hc (by rw [apexFLabel_inr_false, add_sub_cancel_right])).symm
    · refine (addApex_sameCycle_of_apexFLabel hc ?_).symm
      rw [apexFLabel_inl_of_firstHit hc ⟨n - k, hn.of_le hk⟩, add_sub_cancel_right]

 
theorem addApex_face_inl_iff {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B) {d : D}
    (hd : M.face d ≠ B) (x : D ⊕ (Fin (m + 1) × Bool)) :
    (M.addApex m c).φ.SameCycle (Sum.inl d) x ↔ ∃ e, x = Sum.inl e ∧ M.φ.SameCycle d e := by
  have hnot : ∀ n j, (M.φ ^ n) d ≠ M.α (c j) := by
    intro n j h
    apply hd
    rw [← (M.cornerFace_eq (c j)).symm.trans (hB j), ← h]
    exact (M.face_eq_iff _ _).2 ((Perm.SameCycle.refl _ _).pow_right)
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
    exact ⟨_, addApex_φ_pow_inl hnot n, (Perm.SameCycle.refl _ _).pow_right⟩
  · rintro ⟨e, rfl, h⟩
    obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
    exact sameCycle_iff_nat.2 ⟨n, addApex_φ_pow_inl hnot n⟩

 
theorem addApex_euler (hc : Injective c) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) : (M.addApex m c).euler = M.euler := by
  unfold euler
  rw [addApex_numV M hc, addApex_numE M c, addApex_numF hc hB hseg]
  push_cast
  ring

 
theorem addApex_isSphere (hc : Injective c) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) (hM : M.IsSphere) :
    (M.addApex m c).IsSphere :=
  ⟨addApex_connected M hc hM.1, (addApex_euler hc hB hseg).trans hM.2⟩

 
theorem addApex_isTorus (hc : Injective c) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) (hM : M.IsTorus) :
    (M.addApex m c).IsTorus :=
  ⟨addApex_connected M hc hM.1, (addApex_euler hc hB hseg).trans hM.2⟩

end Faces

end GNW.CMap
end Source_EmbeddingApex
