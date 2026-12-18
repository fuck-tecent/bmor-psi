import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part024
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_EmbeddingBridgeGrid
open Equiv Function

namespace GNW.Bridge


 

section Classify

variable {α β : Type*} [Fintype α] [DecidableEq α]

 
lemma numCycles_eq_natCard_of {f : Perm α} (g : α → β) (hg : Surjective g)
    (h : ∀ x y, f.SameCycle x y ↔ g x = g y) : numCycles f = Nat.card β := by
  unfold numCycles
  let F : Quotient (Perm.SameCycle.setoid f) → β :=
    Quotient.lift g (fun a b hab => (h a b).1 hab)
  have hF : Bijective F := by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact Quotient.sound ((h _ _).2 hab)
    · intro b
      obtain ⟨a, rfl⟩ := hg b
      exact ⟨Quotient.mk _ a, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective F hF)

 
lemma numCycles_le_natCard_of [Finite β] {f : Perm α} (g : α → β)
    (h : ∀ x y, f.SameCycle x y ↔ g x = g y) : numCycles f ≤ Nat.card β := by
  unfold numCycles
  let F : Quotient (Perm.SameCycle.setoid f) → β :=
    Quotient.lift g (fun a b hab => (h a b).1 hab)
  have hF : Injective F := by
    intro a b hab
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound ((h _ _).2 hab)
  exact Nat.card_le_card_of_injective F hF

end Classify

 

section RemL

variable {α : Type*} [Fintype α] [DecidableEq α]

open Equiv.Perm

 
def remL (f : Perm α) : List α → Perm α
  | [] => f
  | d :: l => remL (removeFrom f d) l

@[simp] lemma remL_nil (f : Perm α) : remL f [] = f := rfl
@[simp] lemma remL_cons (f : Perm α) (d : α) (l : List α) :
    remL f (d :: l) = remL (removeFrom f d) l := rfl

lemma remL_mul (f g : Perm α) (l : List α) (hg : ∀ d ∈ l, g d = d) :
    remL f l * g = remL (f * g) l := by
  induction l generalizing f with
  | nil => rfl
  | cons d l ih =>
    rw [remL_cons, remL_cons, ih _ (fun e he => hg e (List.mem_cons_of_mem _ he)),
      removeFrom_mul (hg d List.mem_cons_self)]

lemma remL_apply_of_fixed (f : Perm α) (l : List α) {x : α} (hx : f x = x) :
    remL f l x = x := by
  induction l generalizing f with
  | nil => exact hx
  | cons d l ih => exact ih _ (removeFrom_apply_of_fixed hx)

lemma remL_apply_mem (f : Perm α) (l : List α) {x : α} (hx : x ∈ l) : remL f l x = x := by
  induction l generalizing f with
  | nil => simp at hx
  | cons d l ih =>
    rw [remL_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact remL_apply_of_fixed _ _ (removeFrom_apply_self f x)
    · exact ih _ hx

lemma remL_apply_not_mem (f : Perm α) (l : List α) {x : α} (hx : x ∉ l) : remL f l x ∉ l := by
  intro h
  have h1 := remL_apply_mem f l h
  have : remL f l x = x := (remL f l).injective (by rw [h1])
  rw [this] at h
  exact hx h

lemma sameCycle_remL_iff (f : Perm α) (l : List α) {x y : α} (hx : x ∉ l) (hy : y ∉ l) :
    (remL f l).SameCycle x y ↔ f.SameCycle x y := by
  induction l generalizing f with
  | nil => rfl
  | cons d l ih =>
    rw [remL_cons, ih _ (fun h => hx (List.mem_cons_of_mem _ h))
      (fun h => hy (List.mem_cons_of_mem _ h))]
    exact sameCycle_removeFrom_iff (fun h => hx (h ▸ List.mem_cons_self))
      (fun h => hy (h ▸ List.mem_cons_self))

lemma numCycles_remL (f : Perm α) (l : List α) (hl : l.Nodup)
    (h : ∀ d ∈ l, ∃ y, y ∉ l ∧ f.SameCycle d y) :
    numCycles (remL f l) = numCycles f + l.length := by
  induction l generalizing f with
  | nil => simp
  | cons d l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨y, hy, hdy⟩ := h d List.mem_cons_self
    have hyd : y ≠ d := fun e => hy (e ▸ List.mem_cons_self)
    have hfd : f d ≠ d := by
      intro e
      exact hyd (sameCycle_of_fixed e hdy)
    have h1 : numCycles (removeFrom f d) = numCycles f + 1 := numCycles_removeFrom_of_ne hfd
    have h2 : ∀ e ∈ l, ∃ y, y ∉ l ∧ (removeFrom f d).SameCycle e y := by
      intro e he
      obtain ⟨z, hz, hez⟩ := h e (List.mem_cons_of_mem _ he)
      have hed : e ≠ d := fun h' => hl.1 (h' ▸ he)
      have hzd : z ≠ d := fun h' => hz (h' ▸ List.mem_cons_self)
      exact ⟨z, fun h' => hz (List.mem_cons_of_mem _ h'),
        (sameCycle_removeFrom_iff hed hzd).2 hez⟩
    rw [remL_cons, ih _ hl.2 h2, h1, List.length_cons]
    ring

end RemL

 

section Grid

variable (N : ℕ) [NeZero N]

 
abbrev GPt := Fin 2 → ZMod N

 
def dir : Fin 4 → GPt N := ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

 
abbrev GDart := GPt N × Fin 4

 
def gstep (p q : GPt N) : Prop := ∃ k, q = p + dir N k

lemma fin4_add_two_add_two : ∀ k : Fin 4, k + 2 + 2 = k := by decide

lemma fin4_add_two_ne : ∀ k : Fin 4, k + 2 ≠ k := by decide

lemma dir_add_two (k : Fin 4) : dir N (k + 2) = - dir N k := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [dir]

lemma gstep_symm {p q : GPt N} (h : gstep N p q) : gstep N q p := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k + 2, by rw [dir_add_two]; abel⟩

 
def gσ : Perm (GDart N) := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)

@[simp] lemma gσ_apply (x : GDart N) : gσ N x = (x.1, x.2 + 1) := rfl

 
def gαFun (x : GDart N) : GDart N := (x.1 + dir N x.2, x.2 + 2)

lemma gαFun_involutive : Involutive (gαFun N) := by
  intro x
  simp only [gαFun, dir_add_two, fin4_add_two_add_two]
  ext <;> simp

 
def gα : Perm (GDart N) := Function.Involutive.toPerm (gαFun N) (gαFun_involutive N)

@[simp] lemma gα_apply (x : GDart N) : gα N x = (x.1 + dir N x.2, x.2 + 2) := rfl

lemma gα_gα (x : GDart N) : gα N (gα N x) = x := gαFun_involutive N x

 
def gridMap : CMap (GDart N) where
  σ := gσ N
  α := gα N
  α_α := gα_gα N
  α_ne := fun x h => fin4_add_two_ne x.2 (congrArg Prod.snd h)

@[simp] lemma gridMap_σ : (gridMap N).σ = gσ N := rfl
@[simp] lemma gridMap_α : (gridMap N).α = gα N := rfl

lemma gridMap_φ_apply (x : GDart N) : (gridMap N).φ x = (x.1 + dir N x.2, x.2 + 2 + 1) := rfl

 

lemma fin4_val_nsmul_one : ∀ k : Fin 4, k.val • (1 : Fin 4) = k := by decide

lemma gσ_pow_apply (n : ℕ) (x : GDart N) : (gσ N ^ n) x = (x.1, x.2 + n • (1 : Fin 4)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, gσ_apply, succ_nsmul, add_assoc]

lemma gσ_sameCycle_iff (x y : GDart N) : (gσ N).SameCycle x y ↔ x.1 = y.1 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 h
    rw [gσ_pow_apply] at hn
    rw [← hn]
  · intro h
    refine sameCycle_iff_nat.2 ⟨(y.2 - x.2).val, ?_⟩
    rw [gσ_pow_apply, fin4_val_nsmul_one, add_sub_cancel]
    exact Prod.ext h rfl

lemma numCycles_gσ : numCycles (gσ N) = Nat.card (GPt N) :=
  numCycles_eq_natCard_of Prod.fst (fun p => ⟨(p, 0), rfl⟩) (gσ_sameCycle_iff N)

 

 
def fcorner : Fin 4 → GPt N := ![0, dir N 1, dir N 2 + dir N 1, dir N 2]

 
def fface (x : GDart N) : GPt N := x.1 + fcorner N x.2

lemma dir_add_fcorner (k : Fin 4) : dir N k + fcorner N (k + 2 + 1) = fcorner N k := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [dir, fcorner]

lemma fface_φ (x : GDart N) : fface N ((gridMap N).φ x) = fface N x := by
  rw [gridMap_φ_apply]
  simp only [fface]
  rw [add_assoc, dir_add_fcorner]

lemma fface_φ_pow (n : ℕ) (x : GDart N) : fface N (((gridMap N).φ ^ n) x) = fface N x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, fface_φ, ih]

lemma fin4_two_add_one : (2 : Fin 4) + 1 = 3 := by decide

lemma φ_pow_snd (n : ℕ) (x : GDart N) :
    (((gridMap N).φ ^ n) x).2 = x.2 + n • (3 : Fin 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, gridMap_φ_apply, ih, succ_nsmul, ← add_assoc, add_assoc _ 2 1, fin4_two_add_one]

lemma fin4_add_val_nsmul_three : ∀ k : Fin 4, k + k.val • (3 : Fin 4) = 0 := by decide

lemma φ_sameCycle_base (x : GDart N) : (gridMap N).φ.SameCycle x (fface N x, 0) := by
  refine sameCycle_iff_nat.2 ⟨x.2.val, ?_⟩
  have h2 := φ_pow_snd N x.2.val x
  rw [fin4_add_val_nsmul_three] at h2
  have h1 := fface_φ_pow N x.2.val x
  apply Prod.ext
  · rw [← h1]
    simp only [fface, h2]
    simp [fcorner]
  · exact h2

lemma φ_sameCycle_iff (x y : GDart N) : (gridMap N).φ.SameCycle x y ↔ fface N x = fface N y := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 h
    rw [← hn, fface_φ_pow]
  · intro h
    have h1 := φ_sameCycle_base N x
    have h2 := φ_sameCycle_base N y
    rw [h] at h1
    exact h1.trans h2.symm

lemma fface_zero (p : GPt N) : fface N (p, 0) = p := by simp [fface, fcorner]

lemma numCycles_gridMap_φ : numCycles (gridMap N).φ = Nat.card (GPt N) :=
  numCycles_eq_natCard_of (fface N) (fun p => ⟨(p, 0), fface_zero N p⟩) (φ_sameCycle_iff N)

lemma natCard_gDart : Nat.card (GDart N) = 4 * Nat.card (GPt N) := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin, mul_comm]

 
lemma not_φ_sameCycle_zero_one (hN : 2 ≤ N) (p : GPt N) :
    ¬ (gridMap N).φ.SameCycle (p, 0) (p, 1) := by
  intro h
  rw [φ_sameCycle_iff] at h
  have hnt : Nontrivial (ZMod N) := ZMod.nontrivial_iff.2 (by omega)
  have h1 := congrFun h 1
  simp [fface, fcorner, dir] at h1

 

lemma gstep_reach_nsmul (p : GPt N) (k : Fin 4) (n : ℕ) :
    Relation.ReflTransGen (gstep N) p (p + n • dir N k) := by
  induction n with
  | zero => simp only [zero_nsmul, add_zero]; exact Relation.ReflTransGen.refl
  | succ n ih =>
    refine ih.tail ⟨k, ?_⟩
    rw [succ_nsmul, add_assoc]

lemma gstep_reach (p q : GPt N) : Relation.ReflTransGen (gstep N) p q := by
  have h1 := gstep_reach_nsmul N p 0 (q 0 - p 0).val
  have h2 := gstep_reach_nsmul N (p + (q 0 - p 0).val • dir N 0) 1 (q 1 - p 1).val
  have heq : p + (q 0 - p 0).val • dir N 0 + (q 1 - p 1).val • dir N 1 = q := by
    ext i
    fin_cases i <;> simp [dir, Matrix.vecHead, Matrix.vecTail] <;> abel
  rw [heq] at h2
  exact h1.trans h2

end Grid

end GNW.Bridge
end Source_EmbeddingBridgeGrid

section Source_DiscBridgeA
open Classical

namespace GNW

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

namespace Bridge

variable (M) in
 
def RelOf (C : Finset D) (v w : M.Vertex) : Prop := ∃ d ∈ C, M.vert d = v ∧ M.head d = w

omit [Fintype D] [DecidableEq D] in
theorem relOf_mono {C C' : Finset D} (h : C ⊆ C') {v w : M.Vertex} (hr : RelOf M C v w) :
    RelOf M C' v w := by
  obtain ⟨d, hd, h1, h2⟩ := hr
  exact ⟨d, h hd, h1, h2⟩

omit [Fintype D] [DecidableEq D] in
theorem relOf_symm {C : Finset D} (hC : ∀ d ∈ C, M.α d ∈ C) {v w : M.Vertex}
    (hr : RelOf M C v w) : RelOf M C w v := by
  obtain ⟨d, hd, h1, h2⟩ := hr
  exact ⟨M.α d, hC d hd, by rw [vert_α, h2], by rw [head_α, h1]⟩

variable (M) in
 
def PathIn (C : Finset D) (l : List M.Vertex) (x y : M.Vertex) : Prop :=
  l.IsChain (RelOf M C) ∧ l.Nodup ∧ l.head? = some x ∧ l.getLast? = some y

omit [Fintype D] [DecidableEq D] in
theorem PathIn.reverse {C : Finset D} (hC : ∀ d ∈ C, M.α d ∈ C) {l : List M.Vertex}
    {x y : M.Vertex} (h : PathIn M C l x y) : PathIn M C l.reverse y x :=
  ⟨List.isChain_reverse.2 (h.1.imp fun _ _ hab => relOf_symm hC hab), List.nodup_reverse.2 h.2.1,
    by rw [List.head?_reverse, h.2.2.2], by rw [List.getLast?_reverse, h.2.2.1]⟩

omit [Fintype D] [DecidableEq D] in
 
theorem exists_pathIn {C : Finset D} {x y : M.Vertex}
    (h : Relation.ReflTransGen (RelOf M C) x y) : ∃ l, PathIn M C l x y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[y], List.isChain_singleton _, List.nodup_singleton _, rfl, rfl⟩
  | @head a c hac _ ih =>
    obtain ⟨l, hc, hnd, hh, hl⟩ := ih
    by_cases hal : a ∈ l
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hal
      refine ⟨a :: l₂, hc.subsegment (List.suffix_append _ _).isInfix,
        hnd.sublist (List.suffix_append _ _).sublist, rfl, ?_⟩
      rw [← hl, List.getLast?_append]
      cases h' : (a :: l₂).getLast? with
      | none => simp at h'
      | some z => rfl
    · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hh
      refine ⟨a :: c :: t, List.isChain_cons_cons.2 ⟨hac, hc⟩, List.nodup_cons.2 ⟨hal, hnd⟩, rfl, ?_⟩
      rw [List.getLast?_cons_cons]
      exact hl

 
theorem mem_cases {α : Type*} {R : α → α → Prop} : ∀ {l : List α}, l.IsChain R → ∀ {x : α},
    x ∈ l → l.head? = some x ∨ ∃ a, R a x
  | [], _, _, hx => by simp at hx
  | [a], _, x, hx => by
    rw [List.mem_singleton] at hx
    subst hx
    exact Or.inl rfl
  | a :: b :: l, hl, x, hx => by
    rw [List.isChain_cons_cons] at hl
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inl rfl
    · rcases mem_cases hl.2 hx with h | h
      · simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        exact Or.inr ⟨a, hl.1⟩
      · exact Or.inr h

 
noncomputable def compDarts (K : Disc M) (F : Finset D) (i : Fin K.n) : Finset D :=
  F.filter fun d => M.FReach F (K.t i) (M.vert d)

variable {K : Disc M} {F : Finset D}

theorem compDarts_sub {i : Fin K.n} : compDarts K F i ⊆ F := Finset.filter_subset _ _

theorem compDarts_α (hF : ∀ d ∈ F, M.α d ∈ F) {i : Fin K.n} :
    ∀ d ∈ compDarts K F i, M.α d ∈ compDarts K F i := by
  intro d hd
  rw [compDarts, Finset.mem_filter] at hd ⊢
  exact ⟨hF d hd.1, hd.2.tail ⟨d, hd.1, rfl, rfl⟩⟩

theorem reach_compDarts {i : Fin K.n} {y : M.Vertex} (h : M.FReach F (K.t i) y) :
    Relation.ReflTransGen (RelOf M (compDarts K F i)) (K.t i) y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    obtain ⟨d, hd, h1, h2⟩ := hbc
    refine ih.tail ⟨d, Finset.mem_filter.2 ⟨hd, ?_⟩, h1, h2⟩
    rw [h1]
    exact hb

theorem compDarts_π {P : Pairing K.n} (hF : K.IsLinkage P F) (i : Fin K.n) :
    compDarts K F (P.π i) = compDarts K F i := by
  ext d
  simp only [compDarts, Finset.mem_filter]
  have h1 := hF.conn i
  constructor
  · rintro ⟨hd, h⟩
    exact ⟨hd, h1.trans h⟩
  · rintro ⟨hd, h⟩
    exact ⟨hd, (freach_symm hF.α_mem h1).trans h⟩

variable (M) in
 
noncomputable def pathOf (C : Finset D) (x y : M.Vertex) : List M.Vertex :=
  if h : ∃ l, PathIn M C l x y then h.choose else [x]

omit [Fintype D] [DecidableEq D] in
theorem pathOf_spec {C : Finset D} {x y : M.Vertex} (h : ∃ l, PathIn M C l x y) :
    PathIn M C (pathOf M C x y) x y := by
  unfold pathOf
  rw [dif_pos h]
  exact h.choose_spec

variable (K) in
 
noncomputable def lpath (P : Pairing K.n) (F : Finset D) (i : Fin K.n) : List M.Vertex :=
  if i ≤ P.π i then pathOf M (compDarts K F i) (K.t i) (K.t (P.π i))
  else (pathOf M (compDarts K F i) (K.t (P.π i)) (K.t i)).reverse

variable {P : Pairing K.n}

theorem lpath_spec (hF : K.IsLinkage P F) (i : Fin K.n) :
    PathIn M (compDarts K F i) (lpath K P F i) (K.t i) (K.t (P.π i)) := by
  have hα := compDarts_α (K := K) (i := i) hF.α_mem
  have hex : ∃ l, PathIn M (compDarts K F i) l (K.t i) (K.t (P.π i)) :=
    exists_pathIn (reach_compDarts (hF.conn i))
  unfold lpath
  split_ifs with h
  · exact pathOf_spec hex
  · obtain ⟨l, hl⟩ := hex
    exact (pathOf_spec ⟨l.reverse, hl.reverse hα⟩).reverse hα

theorem lpath_chainF (hF : K.IsLinkage P F) (i : Fin K.n) :
    (lpath K P F i).IsChain (RelOf M F) :=
  (lpath_spec hF i).1.imp fun _ _ h => relOf_mono compDarts_sub h

theorem lpath_symm (hF : K.IsLinkage P F) (i : Fin K.n) :
    lpath K P F (P.π i) = (lpath K P F i).reverse := by
  have hπ := compDarts_π hF i
  have hinv := P.invol i
  rcases lt_trichotomy i (P.π i) with h | h | h
  · have h1 : ¬ P.π i ≤ P.π (P.π i) := by rw [hinv]; exact not_le.2 h
    have h2 : i ≤ P.π i := h.le
    unfold lpath
    rw [if_neg h1, if_pos h2, hπ, hinv]
  · have hs := lpath_spec hF i
    rw [← h] at hs ⊢
    rw [PathList.eq_singleton hs.2.1 hs.2.2.1 hs.2.2.2]
    rfl
  · have h1 : P.π i ≤ P.π (P.π i) := by rw [hinv]; exact h.le
    have h2 : ¬ i ≤ P.π i := not_le.2 h
    unfold lpath
    rw [if_pos h1, if_neg h2, hπ, hinv, List.reverse_reverse]

theorem lpath_avoid (hF : K.IsLinkage P F) (i : Fin K.n) : K.ω ∉ lpath K P F i := by
  intro hω
  obtain ⟨hc, -, hh, -⟩ := lpath_spec hF i
  rcases mem_cases hc hω with h | ⟨a, d, hd, -, h2⟩
  · rw [hh] at h
    exact t_ne_ω K i (Option.some.inj h)
  · exact hF.avoid (M.α d) (hF.α_mem d (compDarts_sub hd)) h2

omit [Fintype D] [DecidableEq D] in
theorem relF_of_nbr (hFα : ∀ d ∈ F, M.α d ∈ F) {l : List M.Vertex} (hl : l.IsChain (RelOf M F))
    {x w : M.Vertex} (hw : w ∈ PathList.nbr l x) : RelOf M F x w := by
  rcases PathList.usesEdge_rel hl (PathList.mem_nbr.1 hw) with h | h
  · exact h
  · exact relOf_symm hFα h

theorem darts_nbr_sub (K : Disc M) (hFα : ∀ d ∈ F, M.α d ∈ F) {l : List M.Vertex}
    (hl : l.IsChain (RelOf M F)) (x : M.Vertex) :
    (Finset.univ.filter fun d => M.vert d = x ∧ M.head d ∈ PathList.nbr l x) ⊆
      F.filter (fun d => M.vert d = x) := by
  intro d hd
  rw [Finset.mem_filter] at hd
  obtain ⟨d', hd', h1, h2⟩ := relF_of_nbr hFα hl hd.2.2
  have : d = d' := K.noMulti d d' (hd.2.1.trans h1.symm) h2.symm
  subst this
  exact Finset.mem_filter.2 ⟨hd', hd.2.1⟩

theorem card_nbr_le_deg (K : Disc M) (hFα : ∀ d ∈ F, M.α d ∈ F) {l : List M.Vertex}
    (hl : l.IsChain (RelOf M F)) (x : M.Vertex) :
    (PathList.nbr l x).card ≤ M.degIn F x := by
  rw [← card_darts_to K (PathList.nbr l x) (fun w hw => by
    obtain ⟨d, -, h1, h2⟩ := relF_of_nbr hFα hl hw
    exact ⟨d, h1, h2⟩)]
  exact Finset.card_le_card (darts_nbr_sub K hFα hl x)

theorem head_mem_nbr (K : Disc M) (hFα : ∀ d ∈ F, M.α d ∈ F) {l : List M.Vertex}
    (hl : l.IsChain (RelOf M F)) {x : M.Vertex} (hle : M.degIn F x ≤ (PathList.nbr l x).card)
    {d : D} (hd : d ∈ F) (hdx : M.vert d = x) : M.head d ∈ PathList.nbr l x := by
  have hsub := darts_nbr_sub K hFα hl x
  have hcard := card_darts_to K (PathList.nbr l x) (fun w hw => by
    obtain ⟨d, -, h1, h2⟩ := relF_of_nbr hFα hl hw
    exact ⟨d, h1, h2⟩)
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hle)
  have hmem : d ∈ F.filter (fun d => M.vert d = x) := Finset.mem_filter.2 ⟨hd, hdx⟩
  rw [← heq] at hmem
  exact (Finset.mem_filter.1 hmem).2.2

theorem deg_le_card_nbr (hF : K.IsLinkage P F) (i : Fin K.n) {x : M.Vertex}
    (hx : x ∈ lpath K P F i) : M.degIn F x ≤ (PathList.nbr (lpath K P F i) x).card := by
  obtain ⟨-, hnd, hh, hl⟩ := lpath_spec hF i
  rw [PathList.card_nbr hnd hx, hh, hl]
  by_cases h1 : K.t i = x
  · subst h1
    rw [hF.deg_t i]
    by_cases hπ : P.π i = i
    · simp [hπ]
    · have : K.t (P.π i) ≠ K.t i := fun h => hπ (t_inj K h)
      simp [hπ, this]
  · by_cases h2 : K.t (P.π i) = x
    · subst h2
      rw [hF.deg_t (P.π i), P.invol i]
      have : ¬ i = P.π i := fun h => h1 (by rw [← h])
      simp [this, h1]
    · simp only [Option.some.injEq, h1, h2, if_false]
      exact hF.deg_le x

theorem lpath_closed (hF : K.IsLinkage P F) (i : Fin K.n) {x : M.Vertex}
    (hx : x ∈ lpath K P F i) {d : D} (hd : d ∈ F) (hdx : M.vert d = x) :
    M.head d ∈ lpath K P F i :=
  (PathList.mem_nbr.1 (head_mem_nbr K hF.α_mem (lpath_chainF hF i) (deg_le_card_nbr hF i hx) hd
    hdx)).mem_right

theorem lpath_disj (hF : K.IsLinkage P F) (i j : Fin K.n) (hji : j ≠ i) (hjπ : j ≠ P.π i) :
    List.Disjoint (lpath K P F i) (lpath K P F j) := by
  intro x hxi hxj
  have hA : ∀ {a b : M.Vertex}, a ∈ {z | z ∈ lpath K P F i} → RelOf M F a b →
      b ∈ {z | z ∈ lpath K P F i} := by
    intro a b ha hab
    obtain ⟨d, hd, h1, h2⟩ := hab
    rw [← h2]
    exact lpath_closed hF i ha hd h1
  have hall := PathList.mem_of_closed (relOf_symm hF.α_mem) hA (lpath_chainF hF j) hxj hxi
  have hsj := lpath_spec hF j
  have htj : K.t j ∈ lpath K P F i :=
    hall _ (List.mem_of_mem_head? (by rw [hsj.2.2.1]; rfl))
  have hsi := lpath_spec hF i
  have hle := card_nbr_le_deg K hF.α_mem (lpath_chainF hF i) (K.t j)
  rw [hF.deg_t j, PathList.card_nbr hsi.2.1 htj, hsi.2.2.1, hsi.2.2.2] at hle
  have h1 : K.t i ≠ K.t j := fun h => hji (t_inj K h).symm
  have h2 : K.t (P.π i) ≠ K.t j := fun h => hjπ (t_inj K h).symm
  simp only [Option.some.injEq, h1, h2, if_false] at hle
  split_ifs at hle <;> omega

 
theorem lpath_congr {P P' : Pairing K.n} {F F' : Finset D} {i : Fin K.n}
    (hπ : P.π i = P'.π i)
    (hC : ∀ d, (d ∈ F ∧ M.FReach F (K.t i) (M.vert d)) ↔ (d ∈ F' ∧ M.FReach F' (K.t i) (M.vert d))) :
    lpath K P F i = lpath K P' F' i := by
  have : compDarts K F i = compDarts K F' i := by
    ext d
    simp only [compDarts, Finset.mem_filter]
    exact hC d
  unfold lpath
  rw [hπ, this]

end Bridge

variable {K : Disc M} {PD : PDisc M.Vertex K.n}

 
noncomputable def linkageOf (hc : K.Compat PD) {P : Pairing K.n} {F : Finset D}
    (hF : K.IsLinkage P F) : PD.Linkage P where
  path := Bridge.lpath K P F
  isPath i := by
    obtain ⟨hch, hnd, hh, hl⟩ := Bridge.lpath_spec hF i
    simp only [hc.t_eq]
    refine ⟨⟨?_, hch.imp fun a b h => ?_, hnd, fun x _ => hc.mem x⟩, hh, hl⟩
    · intro h
      rw [h] at hh
      simp at hh
    · obtain ⟨d, -, h1, h2⟩ := h
      exact (hc.adj a b).2 ⟨d, h1, h2⟩
  symm i := Bridge.lpath_symm hF i
  avoid i := by
    rw [hc.ω_eq]
    exact Bridge.lpath_avoid hF i
  disj i j h1 h2 := Bridge.lpath_disj hF i j h1 h2

theorem linkageOf_path (hc : K.Compat PD) {P : Pairing K.n} {F : Finset D}
    (hF : K.IsLinkage P F) (i : Fin K.n) : (linkageOf hc hF).path i = Bridge.lpath K P F i := rfl

end Disc

end GNW
end Source_DiscBridgeA

section Source_DiscBridgeB
open Classical

namespace GNW

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

 
noncomputable def edgesOf {n : ℕ} {PD : PDisc M.Vertex n} {P : Pairing n} (L : PD.Linkage P) :
    Finset D :=
  Finset.univ.filter fun d => ∃ i, UsesEdge (L.path i) (M.vert d) (M.head d)

variable {K : Disc M} {PD : PDisc M.Vertex K.n}

namespace BridgeB

theorem mem_edgesOf {P : Pairing K.n} (L : PD.Linkage P) (d : D) :
    d ∈ edgesOf L ↔ ∃ i, UsesEdge (L.path i) (M.vert d) (M.head d) := by
  unfold edgesOf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

 
theorem usesEdge_of_mem {P : Pairing K.n} (L : PD.Linkage P) {i j : Fin K.n} {v w : M.Vertex}
    (hv : v ∈ L.path i) (h : UsesEdge (L.path j) v w) : UsesEdge (L.path i) v w := by
  by_cases hji : j = i
  · rwa [hji] at h
  by_cases hjπ : j = P.π i
  · rw [hjπ, L.symm] at h
    exact usesEdge_reverse.1 h
  · exact absurd h.mem_left (fun hvj => L.disj i j hji hjπ hv hvj)

theorem head?_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n) :
    (L.path i).head? = some (K.t i) := by
  rw [(L.isPath i).2.1, hc.t_eq]

theorem getLast?_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n) :
    (L.path i).getLast? = some (K.t (P.π i)) := by
  rw [(L.isPath i).2.2, hc.t_eq]

theorem t_mem_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n) :
    K.t i ∈ L.path i := by
  have h := (L.isPath i).first_mem
  rwa [hc.t_eq] at h

theorem t_π_mem_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n) :
    K.t (P.π i) ∈ L.path i := by
  have h := (L.isPath i).last_mem
  rwa [hc.t_eq] at h

 
theorem degIn_of_mem (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) {i : Fin K.n}
    {v : M.Vertex} (hv : v ∈ L.path i) :
    M.degIn (edgesOf L) v = (PathList.nbr (L.path i) v).card := by
  have hW : ∀ w ∈ PathList.nbr (L.path i) v, M.Adj v w := fun w hw =>
    (hc.adj v w).1 ((L.isPath i).1.adj_of_usesEdge (PathList.mem_nbr.1 hw))
  rw [← Bridge.card_darts_to K _ hW]
  unfold CMap.degIn
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edgesOf, PathList.mem_nbr]
  constructor
  · rintro ⟨⟨j, hj⟩, hdv⟩
    rw [hdv] at hj
    exact ⟨hdv, usesEdge_of_mem L hv hj⟩
  · rintro ⟨hdv, hw⟩
    rw [← hdv] at hw
    exact ⟨⟨i, hw⟩, hdv⟩

 
theorem degIn_of_not_mem {P : Pairing K.n} (L : PD.Linkage P) {v : M.Vertex}
    (hv : ∀ i, v ∉ L.path i) : M.degIn (edgesOf L) v = 0 := by
  unfold CMap.degIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd hdv
  obtain ⟨i, hi⟩ := (mem_edgesOf L d).1 hd
  exact hv i (hdv ▸ hi.mem_left)

 
theorem isChain_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n) :
    (L.path i).IsChain (fun a b => ∃ d ∈ edgesOf L, M.vert d = a ∧ M.head d = b) :=
  (List.isChain_isInfix (L.path i)).imp fun a b hab => by
    obtain ⟨d, hda, hdb⟩ := (hc.adj a b).1 ((L.isPath i).1.adj_of_usesEdge (Or.inl hab))
    exact ⟨d, (mem_edgesOf L d).2 ⟨i, by rw [hda, hdb]; exact Or.inl hab⟩, hda, hdb⟩

 
theorem freach_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n)
    {y : M.Vertex} (hy : y ∈ L.path i) : M.FReach (edgesOf L) (K.t i) y :=
  PathList.reach_of_mem (isChain_path hc L i) (head?_path hc L i) hy

theorem α_mem {P : Pairing K.n} (L : PD.Linkage P) : ∀ d ∈ edgesOf L, M.α d ∈ edgesOf L := by
  intro d hd
  obtain ⟨i, hi⟩ := (mem_edgesOf L d).1 hd
  exact (mem_edgesOf L _).2 ⟨i, by rw [Bridge.vert_α, Bridge.head_α]; exact hi.symm⟩

 
theorem mem_sdiff_cl {V : Type*} {s t : Finset V} {a : V} : a ∈ s \ t ↔ a ∈ s ∧ a ∉ t :=
  Finset.mem_sdiff

theorem mem_insert_cl {V : Type*} {s : Finset V} {a b : V} : a ∈ insert b s ↔ a = b ∨ a ∈ s :=
  Finset.mem_insert

theorem mem_sel_iff {P : Pairing K.n} (L : PD.Linkage P) (v : M.Vertex) :
    v ∈ L.sel ↔ ∃ i, v ∈ L.path i := by
  unfold PDisc.Linkage.sel
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]

end BridgeB

open BridgeB in
theorem isLinkage_edgesOf (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) :
    K.IsLinkage P (edgesOf L) where
  α_mem := α_mem L
  avoid := by
    intro d hd hω
    obtain ⟨i, hi⟩ := (mem_edgesOf L d).1 hd
    apply L.avoid i
    rw [hc.ω_eq, ← hω]
    exact hi.mem_left
  deg_le := by
    intro v
    by_cases hv : ∃ i, v ∈ L.path i
    · obtain ⟨i, hi⟩ := hv
      rw [degIn_of_mem hc L hi, PathList.card_nbr (L.isPath i).1.nodup hi]
      split_ifs <;> omega
    · push_neg at hv
      rw [degIn_of_not_mem L hv]
      omega
  deg_t := by
    intro i
    rw [degIn_of_mem hc L (t_mem_path hc L i),
      PathList.card_nbr (L.isPath i).1.nodup (t_mem_path hc L i),
      head?_path hc L i, getLast?_path hc L i]
    by_cases h : P.π i = i
    · simp [h]
    · have h' : K.t (P.π i) ≠ K.t i := fun e => h (Bridge.t_inj K e)
      simp [h, h']
  deg_ne_one := by
    intro v hvt
    by_cases hv : ∃ i, v ∈ L.path i
    · obtain ⟨i, hi⟩ := hv
      rw [degIn_of_mem hc L hi, PathList.card_nbr (L.isPath i).1.nodup hi,
        head?_path hc L i, getLast?_path hc L i]
      have h1 : ¬ some (K.t i) = some v := fun e => hvt i (Option.some.inj e).symm
      have h2 : ¬ some (K.t (P.π i)) = some v := fun e => hvt (P.π i) (Option.some.inj e).symm
      rw [if_neg h1, if_neg h2]
      omega
    · push_neg at hv
      rw [degIn_of_not_mem L hv]
      omega
  conn := fun i => freach_path hc L i (t_π_mem_path hc L i)
  noCycle := by
    intro d hd
    obtain ⟨i, hi⟩ := (mem_edgesOf L d).1 hd
    exact ⟨i, Bridge.freach_symm (α_mem L) (freach_path hc L i hi.mem_left)⟩

open BridgeB in
theorem sel_edgesOf_iff (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (v : M.Vertex) :
    K.Sel (edgesOf L) v ↔ v ∈ L.sel := by
  rw [mem_sel_iff]
  constructor
  · rintro (h | ⟨i, rfl⟩)
    · by_contra hn
      push_neg at hn
      exact h (degIn_of_not_mem L hn)
    · exact ⟨i, t_mem_path hc L i⟩
  · rintro ⟨i, hi⟩
    by_cases hvt : v = K.t i
    · exact Or.inr ⟨i, hvt⟩
    · left
      rw [degIn_of_mem hc L hi, PathList.card_nbr (L.isPath i).1.nodup hi, head?_path hc L i]
      have h1 : ¬ some (K.t i) = some v := fun e => hvt (Option.some.inj e).symm
      rw [if_neg h1]
      omega

theorem isTutte_edgesOf (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P)
    (hT : L.IsTutte) : K.IsTutte (edgesOf L) := by
  intro v hvω hvs
  have hS : ∀ u, ¬ K.Sel (edgesOf L) u → u ≠ K.ω → u ∈ PD.Γ.verts ∧ u ∉ L.S := by
    intro u hu huω
    refine ⟨hc.mem u, ?_⟩
    unfold PDisc.Linkage.S
    rw [BridgeB.mem_insert_cl, hc.ω_eq, ← sel_edgesOf_iff hc L]
    rintro (h | h)
    · exact huω h
    · exact hu h
  have hcomp : ∀ w, K.SameComp (edgesOf L) v w → w ∈ PD.Γ.comp L.S v := by
    intro w hw
    unfold Disc.SameComp at hw
    induction hw with
    | refl => exact PD.Γ.mem_comp_self (BridgeB.mem_sdiff_cl.2 (hS v hvs hvω))
    | tail _ hst ih =>
      obtain ⟨d, ⟨-, hd2⟩, rfl, rfl, -, hnc⟩ := hst
      exact PD.Γ.mem_comp_of_adj ih ((hc.adj _ _).2 ⟨d, rfl, rfl⟩) (hS _ hnc hd2).2
  have hsub : K.attach (edgesOf L) v ⊆ ↑(PD.Γ.att L.S v) := by
    rintro u ⟨hu, w, d, hw, -, hdw, hdu⟩
    rw [Finset.mem_coe, PGraph.mem_att]
    refine ⟨?_, w, hcomp w hw, (hc.adj _ _).2 ⟨d, hdw, hdu⟩⟩
    unfold PDisc.Linkage.S
    exact BridgeB.mem_insert_cl.2 (Or.inr ((sel_edgesOf_iff hc L u).1 hu))
  calc (K.attach (edgesOf L) v).ncard
      ≤ (↑(PD.Γ.att L.S v) : Set M.Vertex).ncard := Set.ncard_le_ncard hsub
    _ = (PD.Γ.att L.S v).card := Set.ncard_coe_finset _
    _ ≤ 3 := hT v (BridgeB.mem_sdiff_cl.2 (hS v hvs hvω))

end Disc

end GNW
end Source_DiscBridgeB
