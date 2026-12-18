import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part000
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part002
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part005
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part006
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part010
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_EmbeddingPGraph
open Equiv Function

namespace GNW.CMap

variable {D : Type*} (M : CMap D)

 

 
structure IsSimple : Prop where
  head_ne : ∀ d, M.head d ≠ M.vert d
  eq_of_vert_head : ∀ d e, M.vert d = M.vert e → M.head d = M.head e → d = e

@[simp] lemma vert_α (d : D) : M.vert (M.α d) = M.head d := rfl

@[simp] lemma head_α (d : D) : M.head (M.α d) = M.vert d := by
  simp [head]

lemma vert_φ (d : D) : M.vert (M.φ d) = M.head d := by
  simp [φ_apply]

lemma vert_σ_pow (n : ℕ) (d : D) : M.vert ((M.σ ^ n) d) = M.vert d :=
  (M.vert_eq_iff _ _).2 ((Perm.SameCycle.refl _ d).pow_right).symm

lemma face_φ_pow (n : ℕ) (d : D) : M.face ((M.φ ^ n) d) = M.face d :=
  (M.face_eq_iff _ _).2 ((Perm.SameCycle.refl _ d).pow_right).symm

lemma adj_vert_head (d : D) : M.Adj (M.vert d) (M.head d) := ⟨d, rfl, rfl⟩

variable {M}

namespace IsSimple

variable (hS : M.IsSimple)
include hS

lemma eq_of_adj {d : D} (h : M.Adj (M.vert d) (M.head d)) : h.choose = d :=
  hS.eq_of_vert_head _ _ h.choose_spec.1 h.choose_spec.2

lemma adj_irrefl (v : M.Vertex) : ¬ M.Adj v v := by
  rintro ⟨d, rfl, h⟩
  exact hS.head_ne d h

end IsSimple

lemma adj_symm {v u : M.Vertex} (h : M.Adj v u) : M.Adj u v := by
  obtain ⟨d, rfl, rfl⟩ := h
  exact ⟨M.α d, rfl, M.head_α d⟩

 

variable (M) in
open Classical in
 
noncomputable def pRot (v u : M.Vertex) : M.Vertex :=
  if h : M.Adj v u then M.head (M.σ h.choose) else u

lemma pRot_of_not {v u : M.Vertex} (h : ¬ M.Adj v u) : M.pRot v u = u := by
  rw [pRot, dite_eq_right h]

lemma IsSimple.pRot_dart (hS : M.IsSimple) (d : D) :
    M.pRot (M.vert d) (M.head d) = M.head (M.σ d) := by
  rw [pRot, dite_eq_left (M.adj_vert_head d), hS.eq_of_adj]

lemma IsSimple.pRot_adj (hS : M.IsSimple) {v u : M.Vertex} (h : M.Adj v u) :
    M.Adj v (M.pRot v u) := by
  obtain ⟨d, rfl, rfl⟩ := h
  rw [hS.pRot_dart]
  exact ⟨M.σ d, M.vert_σ d, rfl⟩

lemma IsSimple.pRot_inj (hS : M.IsSimple) {v u w : M.Vertex} (hu : M.Adj v u) (hw : M.Adj v w)
    (h : M.pRot v u = M.pRot v w) : u = w := by
  obtain ⟨d, rfl, rfl⟩ := hu
  obtain ⟨e, he, rfl⟩ := hw
  rw [hS.pRot_dart, ← he, hS.pRot_dart] at h
  have : M.σ d = M.σ e := hS.eq_of_vert_head _ _ (by rw [M.vert_σ, M.vert_σ, he]) h
  rw [M.σ.injective this]

lemma IsSimple.pRot_iterate (hS : M.IsSimple) (d : D) (n : ℕ) :
    (M.pRot (M.vert d))^[n] (M.head d) = M.head ((M.σ ^ n) d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, ← M.vert_σ_pow n d, hS.pRot_dart, pow_succ', Perm.mul_apply]

lemma IsSimple.pRot_orbit [Finite D] (hS : M.IsSimple) {v u w : M.Vertex} (hu : M.Adj v u)
    (hw : M.Adj v w) : ∃ n, (M.pRot v)^[n] u = w := by
  obtain ⟨d, rfl, rfl⟩ := hu
  obtain ⟨e, he, rfl⟩ := hw
  obtain ⟨n, hn⟩ := ((M.vert_eq_iff d e).1 he.symm).exists_nat_pow_eq
  exact ⟨n, by rw [hS.pRot_iterate, hn]⟩

 

section Jordan

open Classical in
 
noncomputable def pairSide (s : D → Prop) (u v : M.Vertex) : Bool :=
  if h : M.Adj u v then @decide (s h.choose) (Classical.dec _) else false

lemma IsSimple.pairSide_dart (hS : M.IsSimple) (s : D → Prop) (d : D) :
    M.pairSide s (M.vert d) (M.head d) = @decide (s d) (Classical.dec _) := by
  rw [pairSide, dite_eq_left (M.adj_vert_head d)]
  congr 1
  exact congrArg s (hS.eq_of_adj _)

lemma IsSimple.pairSide_dart_rev (hS : M.IsSimple) (s : D → Prop) (d : D) :
    M.pairSide s (M.head d) (M.vert d) = @decide (s (M.α d)) (Classical.dec _) := by
  have := hS.pairSide_dart s (M.α d)
  rwa [M.head_α] at this

 
theorem IsSimple.jordan [Fintype D] [DecidableEq D] (hS : M.IsSimple) (hs : M.IsSphere)
    (E : M.Vertex → M.Vertex → Prop) (hEs : ∀ {u v}, E u v → E v u) (hEadj : ∀ {u v}, E u v → M.Adj u v)
    (hEv : ∀ v, ∃ F : Finset M.Vertex, (∀ u, u ∈ F ↔ E v u) ∧ Even F.card) :
    ∃ s : M.Vertex → M.Vertex → Bool, (∀ {u v}, M.Adj u v → s v (M.pRot v u) = s u v) ∧
      (∀ {u v}, M.Adj u v → (s u v ≠ s v u ↔ E u v)) := by
  classical
  let Ed : Finset D := Finset.univ.filter fun d => E (M.vert d) (M.head d)
  have hmem : ∀ d, d ∈ Ed ↔ E (M.vert d) (M.head d) := fun d => by simp [Ed]
  have hEα : ∀ d ∈ Ed, M.α d ∈ Ed := by
    intro d hd
    rw [hmem] at hd ⊢
    rw [vert_α, head_α]
    exact hEs hd
  have hev : ∀ v, Even (Ed.filter fun d => M.vert d = v).card := by
    intro v
    obtain ⟨F, hF, hFe⟩ := hEv v
    convert hFe using 1
    refine Finset.card_bij (fun d _ => M.head d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, hmem] at hd
      rw [hF, ← hd.2]
      exact hd.1
    · intro d₁ h₁ d₂ h₂ h
      rw [Finset.mem_filter] at h₁ h₂
      exact hS.eq_of_vert_head _ _ (h₁.2.trans h₂.2.symm) h
    · intro u hu
      rw [hF] at hu
      obtain ⟨d, hd, rfl⟩ := hEadj hu
      refine ⟨d, ?_, rfl⟩
      rw [Finset.mem_filter, hmem, hd]
      exact ⟨hu, rfl⟩
  obtain ⟨s, hsφ, hsE⟩ := M.even_side hs Ed hEα hev
  refine ⟨M.pairSide s, ?_, ?_⟩
  · rintro _ _ ⟨d, rfl, rfl⟩
    have h1 : M.pRot (M.head d) (M.vert d) = M.head (M.φ d) := by
      have := hS.pRot_dart (M.α d)
      rwa [M.head_α] at this
    rw [h1, hS.pairSide_dart s d, ← M.vert_φ d, hS.pairSide_dart s (M.φ d)]
    simp only [decide_eq_decide]
    exact hsφ d
  · rintro _ _ ⟨d, rfl, rfl⟩
    rw [hS.pairSide_dart s d, hS.pairSide_dart_rev s d, ← hmem, hsE d]
    by_cases h1 : s d <;> by_cases h2 : s (M.α d) <;> simp [h1, h2]

end Jordan

 

section ToPGraph

variable [Fintype D] [DecidableEq D]

variable (M) in
 
noncomputable def toPGraph (hS : M.IsSimple) (hs : M.IsSphere) : PGraph M.Vertex where
  verts := Finset.univ
  adj := M.Adj
  adj_symm := adj_symm
  adj_irrefl := hS.adj_irrefl
  adj_mem := fun _ => Finset.mem_univ _
  rot := M.pRot
  rot_adj := hS.pRot_adj
  rot_inj := hS.pRot_inj
  rot_orbit := hS.pRot_orbit
  jordan := by
    intro E hEs hEadj hEv
    exact hS.jordan hs E hEs hEadj fun v =>
      ⟨_, fun u => by simp, hEv v⟩

variable (hS : M.IsSimple) (hs : M.IsSphere)

@[simp] lemma toPGraph_verts : (M.toPGraph hS hs).verts = Finset.univ := rfl
@[simp] lemma toPGraph_adj : (M.toPGraph hS hs).adj = M.Adj := rfl
@[simp] lemma toPGraph_rot : (M.toPGraph hS hs).rot = M.pRot := rfl

 
lemma toPGraph_card_verts : (M.toPGraph hS hs).verts.card = M.numV := by
  rw [toPGraph_verts, Finset.card_univ, numV, Nat.card_eq_fintype_card]

 
lemma toPGraph_rot_dart (d : D) :
    (M.toPGraph hS hs).rot (M.vert d) (M.head d) = M.head (M.σ d) := hS.pRot_dart d

open Classical in
 
lemma toPGraph_degree (v : M.Vertex) :
    ((M.toPGraph hS hs).verts.filter fun u => (M.toPGraph hS hs).adj v u).card =
      (Finset.univ.filter fun d => M.vert d = v).card := by
  symm
  refine Finset.card_bij (fun d _ => M.head d) ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter] at hd
    rw [toPGraph_verts, toPGraph_adj, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, d, hd.2, rfl⟩
  · intro d₁ h₁ d₂ h₂ h
    rw [Finset.mem_filter] at h₁ h₂
    exact hS.eq_of_vert_head _ _ (h₁.2.trans h₂.2.symm) h
  · intro u hu
    rw [toPGraph_verts, toPGraph_adj, Finset.mem_filter] at hu
    obtain ⟨d, hd, rfl⟩ := hu.2
    exact ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩, rfl⟩

 
theorem toPGraph_connected : (M.toPGraph hS hs).Connected := by
  rintro u - v -
  obtain ⟨d, rfl⟩ := M.vert_surjective u
  obtain ⟨e, rfl⟩ := M.vert_surjective v
  induction hs.1 d e with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih =>
    rcases hxy with rfl | rfl
    · rwa [M.vert_σ]
    · refine ih.tail ⟨M.adj_vert_head _, ?_, ?_⟩ <;> simp

end ToPGraph

 

section Faces

variable (M) in
 
def dartPair (d : D) : M.Vertex × M.Vertex := (M.vert d, M.head d)

@[simp] lemma dartPair_fst (d : D) : (M.dartPair d).1 = M.vert d := rfl
@[simp] lemma dartPair_snd (d : D) : (M.dartPair d).2 = M.head d := rfl

lemma IsSimple.dartPair_injective (hS : M.IsSimple) : Injective M.dartPair := fun d e h =>
  hS.eq_of_vert_head d e (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma adj_iff_exists_dartPair {u v : M.Vertex} : M.Adj u v ↔ ∃ d, M.dartPair d = (u, v) := by
  constructor
  · rintro ⟨d, rfl, rfl⟩; exact ⟨d, rfl⟩
  · rintro ⟨d, h⟩
    exact ⟨d, congrArg Prod.fst h, congrArg Prod.snd h⟩

 
lemma dartPair_α (d : D) : M.dartPair (M.α d) = (M.head d, M.vert d) := by
  simp [dartPair]

 
lemma IsSimple.dartPair_φ (hS : M.IsSimple) (d : D) :
    M.dartPair (M.φ d) = ((M.dartPair d).2, M.pRot (M.dartPair d).2 (M.dartPair d).1) := by
  have := hS.pRot_dart (M.α d)
  rw [M.head_α] at this
  simp only [dartPair, M.vert_φ, Prod.mk.injEq, true_and]
  rw [← M.vert_α d, this, φ_apply]

variable [Fintype D] [DecidableEq D] (hS : M.IsSimple) (hs : M.IsSphere)

 
theorem toPGraph_dartSeq (d : D) (n : ℕ) :
    (M.toPGraph hS hs).dartSeq (M.vert d) (M.head d) n = M.dartPair ((M.φ ^ n) d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PGraph.dartSeq, ih, pow_succ', Perm.mul_apply, hS.dartPair_φ]
    rfl

theorem toPGraph_faceSeq (d : D) (n : ℕ) :
    (M.toPGraph hS hs).faceSeq (M.vert d) (M.head d) n = M.vert ((M.φ ^ n) d) := by
  rw [PGraph.faceSeq, toPGraph_dartSeq]
  rfl

 
theorem toPGraph_dartSeq_eq_iff (d e : D) (n : ℕ) :
    (M.toPGraph hS hs).dartSeq (M.vert d) (M.head d) n = M.dartPair e ↔ (M.φ ^ n) d = e := by
  rw [toPGraph_dartSeq]
  exact hS.dartPair_injective.eq_iff

 
theorem toPGraph_dartSeq_eq_self_iff (d : D) (n : ℕ) :
    (M.toPGraph hS hs).dartSeq (M.vert d) (M.head d) n = (M.vert d, M.head d) ↔
      (M.φ ^ n) d = d :=
  toPGraph_dartSeq_eq_iff hS hs d d n

 
theorem toPGraph_dartOnFace_iff (d : D) (a b : M.Vertex) :
    (M.toPGraph hS hs).DartOnFace (M.vert d) (M.head d) a b ↔
      ∃ e, M.face e = M.face d ∧ M.vert e = a ∧ M.head e = b := by
  constructor
  · rintro ⟨n, hn⟩
    rw [toPGraph_dartSeq] at hn
    exact ⟨(M.φ ^ n) d, M.face_φ_pow n d, congrArg Prod.fst hn, congrArg Prod.snd hn⟩
  · rintro ⟨e, he, rfl, rfl⟩
    obtain ⟨n, hn⟩ := ((M.face_eq_iff d e).1 he.symm).exists_nat_pow_eq
    exact ⟨n, by rw [toPGraph_dartSeq, hn]; rfl⟩

 
theorem toPGraph_onFace_iff (d : D) (x : M.Vertex) :
    (M.toPGraph hS hs).OnFace (M.vert d) (M.head d) x ↔ ∃ e, M.face e = M.face d ∧ M.vert e = x := by
  constructor
  · rintro ⟨n, hn⟩
    rw [toPGraph_faceSeq] at hn
    exact ⟨(M.φ ^ n) d, M.face_φ_pow n d, hn⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨n, hn⟩ := ((M.face_eq_iff d e).1 he.symm).exists_nat_pow_eq
    exact ⟨n, by rw [toPGraph_faceSeq, hn]⟩

 
theorem toPGraph_dartOnFace_dart_iff (d e : D) :
    (M.toPGraph hS hs).DartOnFace (M.vert d) (M.head d) (M.vert e) (M.head e) ↔
      M.face e = M.face d := by
  rw [toPGraph_dartOnFace_iff]
  constructor
  · rintro ⟨e', he', h1, h2⟩
    rw [← hS.eq_of_vert_head _ _ h1 h2]; exact he'
  · intro h; exact ⟨e, h, rfl, rfl⟩

end Faces

 

section Apex


variable (M) [Fintype D] [DecidableEq D] {m : ℕ} {c : Fin (m + 1) → D}

omit [Fintype D] [DecidableEq D] in
lemma vert_out (v : M.Vertex) : M.vert v.out = v := Quotient.out_eq v

lemma injective_of_vert_comp (hcv : Injective fun i => M.vert (c i)) : Injective c :=
  fun i j h => hcv (by simp only [h])

 
lemma apexVLabel_σ (hc : Injective c) (x : D ⊕ (Fin (m + 1) × Bool)) :
    M.apexVLabel c ((M.addApex m c).σ x) = M.apexVLabel c x := by
  rcases x with d | ⟨i, _ | _⟩
  · by_cases hd : ∃ i, d = c i
    · obtain ⟨i, rfl⟩ := hd
      rw [addApex_σ_inl_c M hc]; rfl
    · push Not at hd
      rw [addApex_σ_inl_of M hd]
      simp [apexVLabel]
  · rw [addApex_σ_inr_false M hc]; simp [apexVLabel]
  · rw [addApex_σ_inr_true]; rfl

 
lemma addApex_sameCycle_of_apexVLabel (hc : Injective c) {x y : D ⊕ (Fin (m + 1) × Bool)}
    (h : M.apexVLabel c x = M.apexVLabel c y) : (M.addApex m c).σ.SameCycle x y := by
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
  have hy := hbase y
  rw [← h] at hy
  exact (hbase x).trans hy.symm

 
theorem addApex_vert_eq_iff (hc : Injective c) (x y : D ⊕ (Fin (m + 1) × Bool)) :
    (M.addApex m c).vert x = (M.addApex m c).vert y ↔ M.apexVLabel c x = M.apexVLabel c y := by
  rw [vert_eq_iff]
  exact ⟨label_eq_of_sameCycle (M.apexVLabel_σ hc), M.addApex_sameCycle_of_apexVLabel hc⟩

 
theorem addApex_isSimple (hS : M.IsSimple) (hcv : Injective fun i => M.vert (c i)) :
    (M.addApex m c).IsSimple := by
  have hc := M.injective_of_vert_comp hcv
  refine ⟨fun x => ?_, fun x y h1 h2 => ?_⟩
  · rw [head, Ne, M.addApex_vert_eq_iff hc]
    rcases x with d | ⟨i, _ | _⟩
    · simpa [apexVLabel] using hS.head_ne d
    · simp [apexVLabel]
    · simp [apexVLabel]
  · rw [head, head, M.addApex_vert_eq_iff hc] at h2
    rw [M.addApex_vert_eq_iff hc] at h1
    rcases x with d | ⟨i, _ | _⟩ <;> rcases y with e | ⟨j, _ | _⟩ <;>
      simp [apexVLabel] at h1 h2 ⊢
    · exact hS.eq_of_vert_head d e h1 h2
    · exact hcv h1
    · exact hcv h2

variable (m c) in
 
def apexVertex : (M.addApex m c).Vertex := (M.addApex m c).vert (Sum.inr (0, true))

variable (c) in
 
noncomputable def apexIncl (v : M.Vertex) : (M.addApex m c).Vertex :=
  (M.addApex m c).vert (Sum.inl v.out)

lemma addApex_vert_inr_true (j : Fin (m + 1)) :
    (M.addApex m c).vert (Sum.inr (j, true)) = M.apexVertex m c :=
  ((M.addApex m c).vert_eq_iff _ _).2 (M.addApex_σ_sameCycle_true j 0)

lemma addApex_vert_inr_false (hc : Injective c) (j : Fin (m + 1)) :
    (M.addApex m c).vert (Sum.inr (j, false)) = (M.addApex m c).vert (Sum.inl (c j)) := by
  rw [← addApex_σ_inl_c M hc j, vert_σ]

lemma addApex_vert_inl (hc : Injective c) (d : D) :
    (M.addApex m c).vert (Sum.inl d) = M.apexIncl c (M.vert d) := by
  rw [apexIncl, M.addApex_vert_eq_iff hc]
  simp only [apexVLabel, vert_out]

lemma addApex_head_inl (hc : Injective c) (d : D) :
    (M.addApex m c).head (Sum.inl d) = M.apexIncl c (M.head d) := by
  rw [head, addApex_α_inl, addApex_vert_inl M hc, vert_α]

lemma addApex_head_inr_true (hc : Injective c) (j : Fin (m + 1)) :
    (M.addApex m c).head (Sum.inr (j, true)) = M.apexIncl c (M.vert (c j)) := by
  rw [head, addApex_α_inr, Bool.not_true, addApex_vert_inr_false M hc, addApex_vert_inl M hc]

lemma addApex_head_inr_false (j : Fin (m + 1)) :
    (M.addApex m c).head (Sum.inr (j, false)) = M.apexVertex m c := by
  rw [head, addApex_α_inr, Bool.not_false, addApex_vert_inr_true]

lemma apexIncl_injective (hc : Injective c) : Injective (M.apexIncl c) := by
  intro u v h
  obtain ⟨d, rfl⟩ := M.vert_surjective u
  obtain ⟨e, rfl⟩ := M.vert_surjective v
  rw [← addApex_vert_inl M hc, ← addApex_vert_inl M hc, M.addApex_vert_eq_iff hc] at h
  simpa [apexVLabel] using h

lemma apexIncl_ne_apexVertex (hc : Injective c) (v : M.Vertex) :
    M.apexIncl c v ≠ M.apexVertex m c := by
  rw [apexIncl, apexVertex, Ne, M.addApex_vert_eq_iff hc]
  simp [apexVLabel]

 
lemma eq_apexVertex_or_apexIncl (hc : Injective c) (x : (M.addApex m c).Vertex) :
    x = M.apexVertex m c ∨ ∃ v, x = M.apexIncl c v := by
  obtain ⟨y, rfl⟩ := (M.addApex m c).vert_surjective x
  rcases y with d | ⟨i, _ | _⟩
  · exact Or.inr ⟨_, addApex_vert_inl M hc d⟩
  · exact Or.inr ⟨_, (addApex_vert_inr_false M hc i).trans (addApex_vert_inl M hc _)⟩
  · exact Or.inl (addApex_vert_inr_true M i)

 
lemma addApex_vert_eq_apexVertex_iff (hc : Injective c) (x : D ⊕ (Fin (m + 1) × Bool)) :
    (M.addApex m c).vert x = M.apexVertex m c ↔ ∃ j, x = Sum.inr (j, true) := by
  rw [apexVertex, M.addApex_vert_eq_iff hc]
  rcases x with d | ⟨i, _ | _⟩ <;> simp [apexVLabel]

 
theorem addApex_adj_apexIncl_iff (hc : Injective c) (u v : M.Vertex) :
    (M.addApex m c).Adj (M.apexIncl c u) (M.apexIncl c v) ↔ M.Adj u v := by
  constructor
  · rintro ⟨x, hx, hy⟩
    rcases x with d | ⟨i, _ | _⟩
    · rw [addApex_vert_inl M hc] at hx
      rw [addApex_head_inl M hc] at hy
      exact ⟨d, apexIncl_injective M hc hx, apexIncl_injective M hc hy⟩
    · rw [addApex_head_inr_false] at hy
      exact absurd hy.symm (apexIncl_ne_apexVertex M hc v)
    · rw [addApex_vert_inr_true] at hx
      exact absurd hx.symm (apexIncl_ne_apexVertex M hc u)
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨Sum.inl d, addApex_vert_inl M hc d, addApex_head_inl M hc d⟩

 
theorem addApex_adj_apexVertex_iff (hc : Injective c) (x : (M.addApex m c).Vertex) :
    (M.addApex m c).Adj (M.apexVertex m c) x ↔ ∃ j, x = M.apexIncl c (M.vert (c j)) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, rfl⟩ := (addApex_vert_eq_apexVertex_iff M hc y).1 hy
    exact ⟨j, addApex_head_inr_true M hc j⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Sum.inr (j, true), addApex_vert_inr_true M j, addApex_head_inr_true M hc j⟩

variable (c) in
 

noncomputable def apexEnd (i : Fin (m + 1)) : (M.addApex m c).Vertex :=
  M.apexIncl c (M.vert (c (-i)))

 
lemma apexEnd_dart (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).vert (Sum.inr (-i, true)) = M.apexVertex m c ∧
      (M.addApex m c).head (Sum.inr (-i, true)) = M.apexEnd c i :=
  ⟨addApex_vert_inr_true M _, addApex_head_inr_true M hc _⟩

 
lemma apexEnd_dart_rev (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).vert (Sum.inr (-i, false)) = M.apexEnd c i ∧
      (M.addApex m c).head (Sum.inr (-i, false)) = M.apexVertex m c :=
  ⟨(addApex_vert_inr_false M hc _).trans (addApex_vert_inl M hc _), addApex_head_inr_false M _⟩

 

noncomputable def apexPDisc (hS : M.IsSimple) (hs : M.IsSphere)
    (hcv : Injective fun i => M.vert (c i)) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) : PDisc (M.addApex m c).Vertex (m + 1) where
  Γ := (M.addApex m c).toPGraph (M.addApex_isSimple hS hcv)
    (addApex_isSphere (M.injective_of_vert_comp hcv) hB hseg hs)
  ω := M.apexVertex m c
  t := M.apexEnd c
  ω_mem := Finset.mem_univ _
  t_adj i := by
    have h := apexEnd_dart M (M.injective_of_vert_comp hcv) i
    exact ⟨_, h.1, h.2⟩
  t_all v h := by
    have hc := M.injective_of_vert_comp hcv
    obtain ⟨j, rfl⟩ := (addApex_adj_apexVertex_iff M hc v).1 h
    exact ⟨-j, by rw [apexEnd, neg_neg]⟩
  t_inj i j h := by
    have hc := M.injective_of_vert_comp hcv
    exact neg_injective (hcv (apexIncl_injective M hc h))
  t_rot i := by
    have hc := M.injective_of_vert_comp hcv
    change (M.addApex m c).pRot _ _ = _
    obtain ⟨h1, h2⟩ := apexEnd_dart M hc i
    rw [← h1, ← h2, (M.addApex_isSimple hS hcv).pRot_dart, addApex_σ_inr_true,
      addApex_head_inr_true M hc, finRotate_apply, apexEnd]
    congr 3
    abel


section ApexRot

variable {M} (hS : M.IsSimple) (hcv : Injective fun i => M.vert (c i))
include hS hcv

 
theorem addApex_pRot_incl {d : D} (hd : ∀ j, d ≠ c j) :
    (M.addApex m c).pRot (M.apexIncl c (M.vert d)) (M.apexIncl c (M.head d)) =
      M.apexIncl c (M.pRot (M.vert d) (M.head d)) := by
  have hc := M.injective_of_vert_comp hcv
  rw [← addApex_vert_inl M hc, ← addApex_head_inl M hc, (M.addApex_isSimple hS hcv).pRot_dart,
    addApex_σ_inl_of M hd, addApex_head_inl M hc, hS.pRot_dart]

 
theorem addApex_pRot_incl_c (j : Fin (m + 1)) :
    (M.addApex m c).pRot (M.apexIncl c (M.vert (c j))) (M.apexIncl c (M.head (c j))) =
      M.apexVertex m c := by
  have hc := M.injective_of_vert_comp hcv
  rw [← addApex_vert_inl M hc, ← addApex_head_inl M hc, (M.addApex_isSimple hS hcv).pRot_dart,
    addApex_σ_inl_c M hc, addApex_head_inr_false]

 
theorem addApex_pRot_apexVertex (j : Fin (m + 1)) :
    (M.addApex m c).pRot (M.apexIncl c (M.vert (c j))) (M.apexVertex m c) =
      M.apexIncl c (M.head (M.σ (c j))) := by
  have hc := M.injective_of_vert_comp hcv
  have h1 : (M.addApex m c).vert (Sum.inr (j, false)) = M.apexIncl c (M.vert (c j)) :=
    (addApex_vert_inr_false M hc j).trans (addApex_vert_inl M hc _)
  rw [← h1, ← addApex_head_inr_false M j, (M.addApex_isSimple hS hcv).pRot_dart,
    addApex_σ_inr_false M hc, addApex_head_inl M hc]

end ApexRot

 
theorem addApex_onFace_of_ne (hS : M.IsSimple) (hcv : Injective fun i => M.vert (c i))
    (hs : (M.addApex m c).IsSphere) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B) {d : D}
    (hd : M.face d ≠ B) (x : (M.addApex m c).Vertex) :
    ((M.addApex m c).toPGraph (M.addApex_isSimple hS hcv) hs).OnFace
        (M.apexIncl c (M.vert d)) (M.apexIncl c (M.head d)) x ↔
      ∃ e, M.face e = M.face d ∧ M.apexIncl c (M.vert e) = x := by
  have hc := M.injective_of_vert_comp hcv
  rw [← addApex_vert_inl M hc, ← addApex_head_inl M hc, toPGraph_onFace_iff]
  constructor
  · rintro ⟨e', he', rfl⟩
    rw [face_eq_iff] at he'
    obtain ⟨e, rfl, he⟩ := (addApex_face_inl_iff hB hd e').1 he'.symm
    exact ⟨e, ((M.face_eq_iff _ _).2 he).symm, (addApex_vert_inl M hc e).symm⟩
  · rintro ⟨e, he, rfl⟩
    refine ⟨Sum.inl e, ?_, addApex_vert_inl M hc e⟩
    rw [face_eq_iff]
    exact ((addApex_face_inl_iff hB hd _).2 ⟨e, rfl, (M.face_eq_iff _ _).1 he.symm⟩).symm

section ApexPDisc

variable (hS : M.IsSimple) (hs : M.IsSphere) (hcv : Injective fun i => M.vert (c i))
  {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B) (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1))

@[simp] lemma apexPDisc_ω : (M.apexPDisc hS hs hcv hB hseg).ω = M.apexVertex m c := rfl
@[simp] lemma apexPDisc_t : (M.apexPDisc hS hs hcv hB hseg).t = M.apexEnd c := rfl
@[simp] lemma apexPDisc_Γ : (M.apexPDisc hS hs hcv hB hseg).Γ =
    (M.addApex m c).toPGraph (M.addApex_isSimple hS hcv)
      (addApex_isSphere (M.injective_of_vert_comp hcv) hB hseg hs) := rfl

 

theorem apexPDisc_seg (i : Fin (m + 1)) {n : ℕ}
    (hn : M.FirstHitAt c (M.σ (c (-i - 1))) (-i) n) (x : (M.addApex m c).Vertex) :
    x ∈ (M.apexPDisc hS hs hcv hB hseg).seg i ↔
      x = M.apexEnd c i ∨ ∃ k ≤ n, x = M.apexIncl c (M.vert ((M.φ ^ k) (M.σ (c (-i - 1))))) := by
  have hc := M.injective_of_vert_comp hcv
  have hj : -i - 1 + 1 = -i := sub_add_cancel _ _
  have hn' : M.FirstHitAt c (M.σ (c (-i - 1))) (-i - 1 + 1) n := by rw [hj]; exact hn
  have hface := addApex_face_apex_iff (M := M) hc hB hseg (-i - 1) hn'
  obtain ⟨h1, h2⟩ := apexEnd_dart_rev M hc i
  simp only [PDisc.seg, Set.mem_ofPred_eq, apexPDisc_ω, apexPDisc_t, apexPDisc_Γ]
  rw [← h1, ← h2, toPGraph_onFace_iff, h2]
  have hsame : ∀ e, (M.addApex m c).face e = (M.addApex m c).face (Sum.inr (-i, false)) ↔
      (M.addApex m c).φ.SameCycle (Sum.inr (-i - 1, true)) e := by
    intro e
    have h0 : (M.addApex m c).φ.SameCycle (Sum.inr (-i - 1, true)) (Sum.inr (-i, false)) := by
      have := (hface (Sum.inr (-i - 1 + 1, false))).2 (Or.inr (Or.inl rfl))
      rwa [hj] at this
    rw [face_eq_iff]
    exact ⟨fun h => h0.trans h.symm, fun h => (h0.symm.trans h).symm⟩
  simp only [hsame, hface]
  constructor
  · rintro ⟨hx, e, he, rfl⟩
    rcases he with rfl | rfl | ⟨k, hk, rfl⟩
    · exact absurd (addApex_vert_inr_true M _) hx
    · left; rw [hj]
    · right; exact ⟨k, hk, addApex_vert_inl M hc _⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · refine ⟨fun h => ?_, Sum.inr (-i - 1 + 1, false), Or.inr (Or.inl rfl), by rw [hj]⟩
      exact apexIncl_ne_apexVertex M hc (M.vert (c (-i))) (h1.symm.trans h)
    · exact ⟨apexIncl_ne_apexVertex M hc _, _, Or.inr (Or.inr ⟨k, hk, rfl⟩),
        addApex_vert_inl M hc _⟩

end ApexPDisc

 

section ApexDisc

open Fin.NatCast

 
lemma addApex_σ_pow_inr_true (k : ℕ) (j : Fin (m + 1)) :
    ((M.addApex m c).σ ^ k) (Sum.inr (j, true)) = Sum.inr (j - (k : Fin (m + 1)), true) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, addApex_σ_inr_true, Nat.cast_succ, sub_sub]

 
lemma addApex_card_apexVertex (hc : Injective c) :
    (Finset.univ.filter fun d => (M.addApex m c).vert d = M.apexVertex m c).card = m + 1 := by
  have h : (Finset.univ : Finset (Fin (m + 1))).card =
      (Finset.univ.filter fun d => (M.addApex m c).vert d = M.apexVertex m c).card := by
    refine Finset.card_bij (fun j _ => Sum.inr (j, true)) ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, addApex_vert_inr_true M j⟩
    · intro j₁ _ j₂ _ h
      simpa using h
    · intro x hx
      obtain ⟨j, rfl⟩ := (addApex_vert_eq_apexVertex_iff M hc x).1 (Finset.mem_filter.1 hx).2
      exact ⟨j, Finset.mem_univ _, rfl⟩
  rw [← h, Finset.card_univ, Fintype.card_fin]

 

noncomputable def apexDisc (hS : M.IsSimple) (hs : M.IsSphere)
    (hcv : Injective fun i => M.vert (c i)) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) : Disc (M.addApex m c) where
  x0 := Sum.inr (0, true)
  n := m + 1
  sphere := addApex_isSphere (M.injective_of_vert_comp hcv) hB hseg hs
  deg_ω := M.addApex_card_apexVertex (M.injective_of_vert_comp hcv)
  head_ne d hd := by
    have hc := M.injective_of_vert_comp hcv
    obtain ⟨j, rfl⟩ := (addApex_vert_eq_apexVertex_iff M hc d).1 hd
    rw [addApex_head_inr_true M hc]
    exact apexIncl_ne_apexVertex M hc _
  term_inj i j h := by
    have hc := M.injective_of_vert_comp hcv
    rw [addApex_σ_pow_inr_true, addApex_σ_pow_inr_true, Fin.cast_val_eq_self,
      Fin.cast_val_eq_self, addApex_head_inr_true M hc, addApex_head_inr_true M hc] at h
    exact sub_right_injective (hcv (apexIncl_injective M hc h))
  noLoop := (M.addApex_isSimple hS hcv).head_ne
  noMulti := (M.addApex_isSimple hS hcv).eq_of_vert_head

variable (hS : M.IsSimple) (hs : M.IsSphere) (hcv : Injective fun i => M.vert (c i))
  {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B) (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1))

@[simp] lemma apexDisc_x0 : (M.apexDisc hS hs hcv hB hseg).x0 = Sum.inr (0, true) := rfl
@[simp] lemma apexDisc_n : (M.apexDisc hS hs hcv hB hseg).n = m + 1 := rfl

 
lemma apexDisc_ω : (M.apexDisc hS hs hcv hB hseg).ω = M.apexVertex m c := rfl

 
theorem apexDisc_tDart (i : Fin (m + 1)) :
    (M.apexDisc hS hs hcv hB hseg).tDart i = Sum.inr (-i, true) := by
  change ((M.addApex m c).σ ^ (i : ℕ)) (Sum.inr (0, true)) = _
  rw [addApex_σ_pow_inr_true, Fin.cast_val_eq_self, zero_sub]

 
theorem apexDisc_t (i : Fin (m + 1)) :
    (M.apexDisc hS hs hcv hB hseg).t i = M.apexEnd c i := by
  change (M.addApex m c).head ((M.apexDisc hS hs hcv hB hseg).tDart i) = _
  rw [apexDisc_tDart]
  exact addApex_head_inr_true M (M.injective_of_vert_comp hcv) _

 
theorem apexDisc_cornerFace_tDart (i : Fin (m + 1)) :
    (M.addApex m c).cornerFace ((M.apexDisc hS hs hcv hB hseg).tDart i) =
      (M.addApex m c).face (Sum.inr (-i - 1, true)) := by
  rw [apexDisc_tDart, cornerFace, addApex_σ_inr_true]

 

theorem apexDisc_gap_iff (i : Fin (m + 1)) {n : ℕ}
    (hn : M.FirstHitAt c (M.σ (c (-i - 1))) (-i) n) (x : D ⊕ (Fin (m + 1) × Bool)) :
    (M.addApex m c).face x = (M.addApex m c).cornerFace ((M.apexDisc hS hs hcv hB hseg).tDart i) ↔
      x = Sum.inr (-i - 1, true) ∨ x = Sum.inr (-i, false) ∨
        ∃ k ≤ n, x = Sum.inl ((M.φ ^ k) (M.σ (c (-i - 1)))) := by
  have hc := M.injective_of_vert_comp hcv
  have hj : -i - 1 + 1 = -i := sub_add_cancel _ _
  have hn' : M.FirstHitAt c (M.σ (c (-i - 1))) (-i - 1 + 1) n := by rw [hj]; exact hn
  have hface := addApex_face_apex_iff (M := M) hc hB hseg (-i - 1) hn' x
  rw [hj] at hface
  rw [apexDisc_cornerFace_tDart, face_eq_iff, ← hface]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

end ApexDisc

end Apex

end GNW.CMap
end Source_EmbeddingPGraph

section Source_DiscCycle
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (G : PGraph V)

 
def InArc (v x y w : V) : Prop :=
  ∃ j, 0 < j ∧ (G.rot v)^[j] x = w ∧ ∀ j' ≤ j, (G.rot v)^[j'] x ≠ y

 
def ConnOn (A : Set V) : Prop := ∀ x ∈ A, ∀ y ∈ A, G.ReachIn A x y

 
def cycAt (C : List V) (h : C ≠ []) (k : ℕ) : V :=
  C.get ⟨k % C.length, Nat.mod_lt _ (List.length_pos_of_ne_nil h)⟩

private lemma mod_two_aux (L j : ℕ) (h : j < 2 * L) : j % L = if j < L then j else j - L := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma mod_ne_aux (L k d : ℕ) (hd : 0 < d) (hdL : d < L) : (k + d) % L ≠ k % L := by
  intro h
  rw [← Nat.mod_add_mod k L d] at h
  have hr : k % L < L := Nat.mod_lt _ (by omega)
  rw [mod_two_aux L (k % L + d) (by omega)] at h
  split_ifs at h <;> omega

section cycTools

variable {C : List V} (hC : C ≠ [])

lemma cycAt_mem (k : ℕ) : cycAt C hC k ∈ C := List.get_mem _ _

lemma cycAt_congr {k k' : ℕ} (h : k % C.length = k' % C.length) : cycAt C hC k = cycAt C hC k' := by
  unfold cycAt; congr 1; exact Fin.ext h

lemma cycAt_of_lt {k : ℕ} (hk : k < C.length) : cycAt C hC k = C[k] := by
  unfold cycAt; simp [Nat.mod_eq_of_lt hk]

lemma cycAt_eq_iff (hnd : C.Nodup) {k k' : ℕ} :
    cycAt C hC k = cycAt C hC k' ↔ k % C.length = k' % C.length := by
  unfold cycAt; rw [hnd.get_inj_iff, Fin.ext_iff]

lemma exists_cycAt {v : V} (hv : v ∈ C) : ∃ i, i < C.length ∧ cycAt C hC i = v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  exact ⟨i, hi, cycAt_of_lt hC hi⟩

 
def cycE (C : List V) (hC : C ≠ []) (u v : V) : Prop :=
  ∃ k, (cycAt C hC k = u ∧ cycAt C hC (k + 1) = v) ∨ (cycAt C hC (k + 1) = u ∧ cycAt C hC k = v)

lemma cycE_symm {u v : V} (h : cycE C hC u v) : cycE C hC v u := by
  obtain ⟨k, h | h⟩ := h
  · exact ⟨k, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨k, Or.inl ⟨h.2, h.1⟩⟩

lemma cycE_mem {u v : V} (h : cycE C hC u v) : u ∈ C := by
  obtain ⟨k, h | h⟩ := h
  · rw [← h.1]; exact cycAt_mem hC _
  · rw [← h.1]; exact cycAt_mem hC _

lemma cycE_iff (hnd : C.Nodup) (k : ℕ) {u : V} :
    cycE C hC (cycAt C hC k) u ↔ u = cycAt C hC (k + 1) ∨ u = cycAt C hC (k + C.length - 1) := by
  have hL : 0 < C.length := List.length_pos_of_ne_nil hC
  constructor
  · rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left
      rw [← h2]
      rw [cycAt_eq_iff hC hnd] at h1 ⊢
      exact Nat.ModEq.add_right 1 h1
    · right
      rw [← h2]
      rw [cycAt_eq_iff hC hnd] at h1 ⊢
      have := Nat.ModEq.add_right (C.length - 1) h1
      rw [show j + 1 + (C.length - 1) = j + C.length by omega,
        show k + (C.length - 1) = k + C.length - 1 by omega] at this
      unfold Nat.ModEq at this
      rwa [Nat.add_mod_right] at this
  · rintro (h | h)
    · exact ⟨k, Or.inl ⟨rfl, h.symm⟩⟩
    · refine ⟨k + C.length - 1, Or.inr ⟨?_, h.symm⟩⟩
      rw [cycAt_eq_iff hC hnd, show k + C.length - 1 + 1 = k + C.length by omega, Nat.add_mod_right]

lemma cycAt_adj_lt (hcy : G.IsCycle C) {r : ℕ} (hr : r < C.length) :
    G.adj (cycAt C hC r) (cycAt C hC (r + 1)) := by
  have hL : 0 < C.length := List.length_pos_of_ne_nil hC
  rcases Nat.lt_or_ge (r + 1) C.length with h1 | h1
  · rw [cycAt_of_lt hC hr, cycAt_of_lt hC h1]
    exact hcy.1.2.1.getElem r h1
  · have hr1 : r + 1 = C.length := by omega
    rw [cycAt_congr hC (show (r + 1) % C.length = 0 % C.length by
      rw [hr1, Nat.mod_self, Nat.zero_mod]), cycAt_of_lt hC hr, cycAt_of_lt hC hL]
    obtain ⟨a, b, ha, hb, hba⟩ := hcy.2.2
    have h0 : C[0] = a := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hL] at ha
      exact Option.some.inj ha
    have hl : C[r] = b := by
      rw [List.getLast?_eq_getElem?, show C.length - 1 = r by omega,
        List.getElem?_eq_getElem hr] at hb
      exact Option.some.inj hb
    rw [h0, hl]
    exact hba

lemma cycAt_adj (hcy : G.IsCycle C) (k : ℕ) : G.adj (cycAt C hC k) (cycAt C hC (k + 1)) := by
  have hL : 0 < C.length := List.length_pos_of_ne_nil hC
  have e1 : cycAt C hC k = cycAt C hC (k % C.length) := cycAt_congr hC (Nat.mod_mod _ _).symm
  have e2 : cycAt C hC (k + 1) = cycAt C hC (k % C.length + 1) :=
    cycAt_congr hC (Nat.mod_add_mod k C.length 1).symm
  rw [e1, e2]
  exact G.cycAt_adj_lt hC hcy (Nat.mod_lt _ hL)

lemma cycE_adj (hcy : G.IsCycle C) {u v : V} (h : cycE C hC u v) : G.adj u v := by
  obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · rw [← h1, ← h2]; exact G.cycAt_adj hC hcy k
  · rw [← h1, ← h2]; exact G.adj_symm (G.cycAt_adj hC hcy k)

lemma cycE_even (hcy : G.IsCycle C) (v : V) :
    Even (G.verts.filter (fun u => cycE C hC v u)).card := by
  have hL3 : 3 ≤ C.length := hcy.2.1
  have hnd : C.Nodup := hcy.1.2.2.1
  by_cases hv : v ∈ C
  · obtain ⟨r, hr, rfl⟩ := exists_cycAt hC hv
    have hne : cycAt C hC (r + 1) ≠ cycAt C hC (r + C.length - 1) := by
      rw [Ne, cycAt_eq_iff hC hnd, mod_two_aux _ (r + 1) (by omega),
        mod_two_aux _ (r + C.length - 1) (by omega)]
      split_ifs <;> omega
    have heq : G.verts.filter (fun u => cycE C hC (cycAt C hC r) u) =
        {cycAt C hC (r + 1), cycAt C hC (r + C.length - 1)} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rw [cycE_iff hC hnd]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rcases h with rfl | rfl <;> exact hcy.1.2.2.2 _ (cycAt_mem hC _)
    rw [heq, Finset.card_pair hne]
    exact even_two
  · rw [Finset.filter_false_of_mem (fun u _ h => hv (cycE_mem hC h))]
    simp

 
lemma cycle_jordan (hcy : G.IsCycle C) : ∃ s : V → V → Bool,
    (∀ {u v}, G.adj u v → s v (G.rot v u) = s u v) ∧
      (∀ {u v}, G.adj u v → (s u v ≠ s v u ↔ cycE C hC u v)) :=
  G.jordan (cycE C hC) (fun h => cycE_symm hC h) (fun h => G.cycE_adj hC hcy h)
    (fun v => G.cycE_even hC hcy v)

end cycTools

section sideAux

variable {G} {E : V → V → Prop} {s : V → V → Bool}
  (hface : ∀ {u v}, G.adj u v → s v (G.rot v u) = s u v)
  (hflip : ∀ {u v}, G.adj u v → (s u v ≠ s v u ↔ E u v))
include hface hflip

lemma sA_symm {x y : V} (h : G.adj x y) (hE : ¬ E x y) : s y x = s x y := by
  by_contra hne; exact hE ((hflip h).1 (Ne.symm hne))

 
lemma sA_rot {x w : V} (hw : G.adj x w) (j : ℕ) (hj : 0 < j)
    (hmin : ∀ j', 0 < j' → j' < j → ¬ E x ((G.rot x)^[j'] w)) :
    s x ((G.rot x)^[j] w) = s w x := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simpa using hface (G.adj_symm hw)
    · rw [Function.iterate_succ_apply']
      have hadj := G.rot_iterate_adj hw j
      rw [hface (G.adj_symm hadj), sA_symm hface hflip hadj (hmin j hpos (by omega))]
      exact ih hpos (fun j' h0 h1 => hmin j' h0 (by omega))

 
lemma sA_off {x y z : V} (hy : G.adj x y) (hz : G.adj x z) (hx : ∀ w, ¬ E x w) :
    s x y = s x z := by
  obtain ⟨m, rfl⟩ := G.rot_orbit hy hz
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; rfl
  · rw [sA_rot hface hflip hy m hpos (fun j' _ _ => hx _)]
    exact (sA_symm hface hflip hy (hx y)).symm

 
lemma sA_arc {x q p : V} (hq : G.adj x q) (hp : G.adj x p) (hE : ∀ w, E x w → w = q ∨ w = p)
    {j : ℕ} (hj0 : 0 < j) (hjp : ∀ j' < j, (G.rot x)^[j'] q ≠ p) :
    s x ((G.rot x)^[j] q) = s q x := by
  apply sA_rot hface hflip hq j hj0
  intro j' h0 h1 hEj
  rcases hE _ hEj with he | he
  · obtain ⟨m, hm⟩ := G.rot_orbit hq hp
    have hper : Function.IsPeriodicPt (G.rot x) j' q := he
    have := hper.iterate_mod_apply m
    rw [hm] at this
    exact hjp (m % j') (lt_trans (Nat.mod_lt m h0) h1) this
  · exact hjp j' h1 he

 
lemma sA_dartSeq {u v : V} (h : G.adj u v) (n : ℕ) :
    G.adj (G.dartSeq u v n).1 (G.dartSeq u v n).2 ∧
      s (G.dartSeq u v n).1 (G.dartSeq u v n).2 = s u v := by
  induction n with
  | zero => exact ⟨h, rfl⟩
  | succ n ih => exact ⟨G.rot_adj (G.adj_symm ih.1), (hface ih.1).trans ih.2⟩

end sideAux

 





theorem cycle_sides {C : List V} (hC : G.IsCycle C) : ∃ side : V → Prop,
    (∀ u v, G.adj u v → u ∉ C → v ∉ C → (side u ↔ side v)) ∧
    (∀ k w, G.adj (cycAt C hC.1.1 k) w → w ∉ C →
      (G.InArc (cycAt C hC.1.1 k) (cycAt C hC.1.1 (k + 1)) (cycAt C hC.1.1 (k + C.length - 1)) w
        → side w) ∧
      (G.InArc (cycAt C hC.1.1 k) (cycAt C hC.1.1 (k + C.length - 1)) (cycAt C hC.1.1 (k + 1)) w
        → ¬ side w)) ∧
    (∀ a b x, G.adj a b → G.OnFace a b x → x ∉ C → a ∉ C → (side x ↔ side a)) ∧
    (∀ k x, G.OnFace (cycAt C hC.1.1 k) (cycAt C hC.1.1 (k + 1)) x → x ∉ C → ¬ side x) := by
  have hne : C ≠ [] := hC.1.1
  have hnd : C.Nodup := hC.1.2.2.1
  have hL3 : 3 ≤ C.length := hC.2.1
  obtain ⟨s, hface, hflip⟩ := G.cycle_jordan hne hC
  set c := cycAt C hne with hc
  set b0 := s (c 1) (c 0) with hb0def
  have hoff : ∀ x, x ∉ C → ∀ w, ¬ cycE C hne x w := fun x hx w h => hx (cycE_mem hne h)
  have hside : ∀ x y, x ∉ C → G.adj x y → ((∃ y', G.adj x y' ∧ s x y' = b0) ↔ s x y = b0) :=
    fun x y hx hxy => ⟨fun ⟨y', hy', hs⟩ => (sA_off hface hflip hxy hy' (hoff x hx)).trans hs,
      fun h => ⟨y, hxy, h⟩⟩
  have hEk : ∀ k w, cycE C hne (c k) w → w = c (k + 1) ∨ w = c (k + C.length - 1) :=
    fun k w h => (cycE_iff hne hnd k).1 h
  have hprev : ∀ k, c (k + C.length - 1 + 1) = c k := fun k =>
    cycAt_congr hne (by rw [show k + C.length - 1 + 1 = k + C.length by omega, Nat.add_mod_right])
  have hadjp : ∀ k, G.adj (c k) (c (k + C.length - 1)) := fun k => by
    have : G.adj (c (k + C.length - 1)) (c (k + C.length - 1 + 1)) := G.cycAt_adj hne hC _
    rw [hprev] at this
    exact G.adj_symm this
  have hstep : ∀ k, s (c (k + 1)) (c k) = s (c (k + 1 + 1)) (c (k + 1)) := by
    intro k
    have hq : G.adj (c (k + 1)) (c (k + 1 + 1)) := G.cycAt_adj hne hC (k + 1)
    have hp : G.adj (c (k + 1)) (c (k + 1 + C.length - 1)) := hadjp (k + 1)
    have hpk : c (k + 1 + C.length - 1) = c k :=
      cycAt_congr hne (by rw [show k + 1 + C.length - 1 = k + C.length by omega, Nat.add_mod_right])
    have hex : ∃ m, (G.rot (c (k + 1)))^[m] (c (k + 1 + 1)) = c (k + 1 + C.length - 1) :=
      G.rot_orbit hq hp
    have hm := Nat.find_spec hex
    have hm0 : 0 < Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · exfalso
        rw [h0, hpk] at hm
        simp only [Function.iterate_zero, id_eq] at hm
        rw [hc, cycAt_eq_iff hne hnd] at hm
        exact mod_ne_aux C.length k 2 (by norm_num) (by omega) hm
      · exact h0
    have := sA_arc hface hflip hq hp (hEk (k + 1)) hm0 (fun j' hj' => Nat.find_min hex hj')
    rw [hm, hpk] at this
    exact this
  have hb0 : ∀ k, s (c (k + 1)) (c k) = b0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← ih, hstep k]
  refine ⟨fun x => ∃ y, G.adj x y ∧ s x y = b0, ?_, ?_, ?_, ?_⟩
  · intro u v huv hu hv
    show (∃ y, G.adj u y ∧ s u y = b0) ↔ (∃ y, G.adj v y ∧ s v y = b0)
    rw [hside u v hu huv, hside v u hv (G.adj_symm huv),
      sA_symm hface hflip huv (hoff u hu v)]
  · intro k w hw hwC
    have hwE : ¬ cycE C hne (c k) w := by
      intro h; rcases hEk k w h with rfl | rfl <;> exact hwC (cycAt_mem hne _)
    have hsw : s w (c k) = s (c k) w := sA_symm hface hflip hw hwE
    have hqk : G.adj (c k) (c (k + 1)) := G.cycAt_adj hne hC k
    constructor
    · rintro ⟨j, hj0, rfl, hjp⟩
      show ∃ y, _
      rw [hside _ (c k) hwC (G.adj_symm hw), hsw,
        sA_arc hface hflip hqk (hadjp k) (hEk k) hj0 (fun j' hj' => hjp j' hj'.le)]
      exact hb0 k
    · rintro ⟨j, hj0, rfl, hjp⟩
      show ¬ ∃ y, _
      rw [hside _ (c k) hwC (G.adj_symm hw), hsw,
        sA_arc hface hflip (hadjp k) hqk (fun w h => (hEk k w h).symm) hj0
          (fun j' hj' => hjp j' hj'.le)]
      have h1 := hb0 (k + C.length - 1)
      rw [hprev] at h1
      have h2 : s (c k) (c (k + C.length - 1)) ≠ s (c (k + C.length - 1)) (c k) :=
        (hflip (hadjp k)).2 ((cycE_iff hne hnd k).2 (Or.inr rfl))
      rw [h1] at h2
      exact fun h => h2 h.symm
  · rintro a b x hab ⟨n, rfl⟩ hx ha
    obtain ⟨hd, hs⟩ := sA_dartSeq hface hflip hab n
    have hs' : s (G.faceSeq a b n) (G.dartSeq a b n).2 = s a b := hs
    have e1 := hside (G.faceSeq a b n) _ hx hd
    have e2 := hside a b ha hab
    show (∃ y, _) ↔ (∃ y, _)
    rw [e1, e2, hs']
  · rintro k x ⟨n, rfl⟩ hx
    have hab : G.adj (c k) (c (k + 1)) := G.cycAt_adj hne hC k
    obtain ⟨hd, hs⟩ := sA_dartSeq hface hflip hab n
    have hs' : s (G.faceSeq (c k) (c (k + 1)) n) (G.dartSeq (c k) (c (k + 1)) n).2 =
        s (c k) (c (k + 1)) := hs
    have e1 := hside (G.faceSeq (c k) (c (k + 1)) n) _ hx hd
    show ¬ ∃ y, _
    rw [e1, hs']
    have h2 : s (c k) (c (k + 1)) ≠ s (c (k + 1)) (c k) :=
      (hflip hab).2 ((cycE_iff hne hnd k).2 (Or.inl rfl))
    rw [hb0 k] at h2
    exact h2

end PGraph

namespace PDisc

variable {V : Type*} {n : ℕ} (D : PDisc V n)

private lemma val_finRotate_cy {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  · rw [coe_finRotate]
    split_ifs with h
    · subst h; simp
    · have h1 : i.val ≠ n := fun e => h (Fin.ext (by simpa using e))
      have h2 := i.isLt
      rw [Nat.mod_eq_of_lt (by omega)]

private lemma t_ne_ω_cy (i : Fin n) : D.t i ≠ D.ω := by
  intro h
  have := D.t_adj i
  rw [h] at this
  exact D.Γ.adj_irrefl _ this

lemma t_mem_seg (i : Fin n) : D.t i ∈ D.seg i := ⟨t_ne_ω_cy D i, ⟨0, rfl⟩⟩

lemma t_succ_mem_seg (i : Fin n) : D.t (finRotate n i) ∈ D.seg i :=
  ⟨t_ne_ω_cy D _, ⟨2, D.t_rot i⟩⟩

 
private def tC (hn : 0 < n) (j : ℕ) : V := D.t ⟨j % n, Nat.mod_lt _ hn⟩

private lemma rot_tC (hn : 0 < n) (j : ℕ) : D.Γ.rot D.ω (tC D hn j) = tC D hn (j + 1) := by
  unfold tC
  rw [D.t_rot]
  congr 1
  apply Fin.ext
  rw [val_finRotate_cy]
  simp [Nat.mod_add_mod]

private lemma tC_congr (hn : 0 < n) {i j : ℕ} (h : i % n = j % n) : tC D hn i = tC D hn j := by
  unfold tC; congr 1; exact Fin.ext h

private lemma t_finRotate_tC (hn : 0 < n) (j : Fin n) : D.t (finRotate n j) = tC D hn (j.val + 1) := by
  unfold tC; congr 1; exact Fin.ext (val_finRotate_cy j)

private lemma bool_ne_aux {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all

 
private lemma cyc_of_path {a c : Fin n} (hac : a < c) {P : List V}
    (hP : D.Γ.IsPathFT P (D.t a) (D.t c)) (hPω : D.ω ∉ P) :
    ∃ hC : D.Γ.IsCycle (D.ω :: P),
      PGraph.cycAt (D.ω :: P) hC.1.1 0 = D.ω ∧
      PGraph.cycAt (D.ω :: P) hC.1.1 (0 + 1) = D.t a ∧
      PGraph.cycAt (D.ω :: P) hC.1.1 (0 + (D.ω :: P).length - 1) = D.t c := by
  obtain ⟨⟨hne, hch, hnd, hmem⟩, hhd, hlast⟩ := hP
  cases P with
  | nil => exact absurd rfl hne
  | cons b P' =>
    have hb : b = D.t a := Option.some.inj hhd
    subst hb
    have hac' : D.t a ≠ D.t c := fun h => (ne_of_lt hac) (D.t_inj h)
    have hlen : 2 ≤ (D.t a :: P').length := by
      cases P' with
      | nil => exact absurd (by simpa using hlast) hac'
      | cons b' P'' => simp
    have hlast' : (D.ω :: D.t a :: P').getLast? = some (D.t c) := by
      rw [List.getLast?_cons_cons]; exact hlast
    have hcyc : D.Γ.IsCycle (D.ω :: D.t a :: P') := by
      refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩, ?_, D.ω, D.t c, rfl, hlast',
        D.Γ.adj_symm (D.t_adj c)⟩
      · exact List.isChain_cons_cons.2 ⟨D.t_adj a, hch⟩
      · exact List.nodup_cons.2 ⟨hPω, hnd⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact D.ω_mem
        · exact hmem x hx
      · simp only [List.length_cons] at hlen ⊢; omega
    refine ⟨hcyc, ?_, ?_, ?_⟩
    · rw [PGraph.cycAt_of_lt _ (by simp)]; rfl
    · rw [PGraph.cycAt_of_lt _ (by simp)]; rfl
    · have hL' : (D.ω :: D.t a :: P').length - 1 < (D.ω :: D.t a :: P').length := by simp
      rw [PGraph.cycAt_congr hcyc.1.1 (k' := (D.ω :: D.t a :: P').length - 1)
        (by rw [Nat.zero_add]), PGraph.cycAt_of_lt _ hL']
      have h2 : (D.ω :: D.t a :: P')[(D.ω :: D.t a :: P').length - 1]? = some (D.t c) := by
        rw [← List.getLast?_eq_getElem?]; exact hlast'
      rw [List.getElem?_eq_getElem hL'] at h2
      exact Option.some.inj h2

 


theorem seg_separate {a c : Fin n} (hac : a < c) {P : List V}
    (hP : D.Γ.IsPathFT P (D.t a) (D.t c)) (hPω : D.ω ∉ P) {j j' : Fin n}
    (hj : a ≤ j ∧ j < c) (hj' : c ≤ j' ∨ j' < a) {x y : V} (hx : x ∈ D.seg j) (hy : y ∈ D.seg j')
    (hxP : x ∉ P) (hyP : y ∉ P) : ¬ D.ReachOff {z | z ∈ P} x y := by
  intro hr
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hcn := c.isLt
  have hac2 : a.val < c.val := Fin.lt_def.1 hac
  have hj1 : a.val ≤ j.val := Fin.le_def.1 hj.1
  have hj2 : j.val < c.val := Fin.lt_def.1 hj.2
  have hj'n := j'.isLt
  obtain ⟨hC, hc0, hc1, hcl⟩ := cyc_of_path D hac hP hPω
  have hne : D.ω :: P ≠ [] := hC.1.1
  have hnd : (D.ω :: P).Nodup := hC.1.2.2.1
  obtain ⟨s, hface, hflip⟩ := D.Γ.cycle_jordan hne hC
  have hEω : ∀ z, PGraph.cycE (D.ω :: P) hne D.ω z ↔ z = D.t a ∨ z = D.t c := by
    intro z
    have := PGraph.cycE_iff hne hnd 0 (u := z)
    rw [hc1, hcl] at this
    rwa [hc0] at this
  have hoff : ∀ z, z ≠ D.ω → z ∉ P → ∀ w, ¬ PGraph.cycE (D.ω :: P) hne z w := by
    intro z hz hzP w h
    rcases List.mem_cons.1 (PGraph.cycE_mem hne h) with h' | h'
    · exact hz h'
    · exact hzP h'
  have hadjT : ∀ i, D.Γ.adj D.ω (tC D hn i) := fun i => D.t_adj _
  have hstepF : ∀ i, s D.ω (tC D hn (i + 1)) = s (tC D hn i) D.ω := by
    intro i; rw [← rot_tC D hn i]; exact hface (D.Γ.adj_symm (hadjT i))
  have hsame : ∀ i, i % n ≠ a.val → i % n ≠ c.val →
      s D.ω (tC D hn (i + 1)) = s D.ω (tC D hn i) := by
    intro i hia hic
    rw [hstepF]
    apply PGraph.sA_symm hface hflip (hadjT i)
    rw [hEω]
    rintro (h | h)
    · exact hia (congrArg Fin.val (D.t_inj h))
    · exact hic (congrArg Fin.val (D.t_inj h))
  have hflipF : ∀ i, (i % n = a.val ∨ i % n = c.val) →
      s D.ω (tC D hn (i + 1)) = !s D.ω (tC D hn i) := by
    intro i h
    rw [hstepF]
    have hE : PGraph.cycE (D.ω :: P) hne D.ω (tC D hn i) := by
      rw [hEω]
      rcases h with h | h
      · exact Or.inl (congrArg D.t (Fin.ext h))
      · exact Or.inr (congrArg D.t (Fin.ext h))
    exact bool_ne_aux ((hflip (hadjT i)).2 hE)
  
  have hA : ∀ d, a.val + 1 + d ≤ c.val → s D.ω (tC D hn (a.val + 1 + d)) = s D.ω (tC D hn (a.val + 1)) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [show a.val + 1 + (d + 1) = a.val + 1 + d + 1 by omega,
        hsame _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      exact ih (by omega)
  have hB : ∀ d, c.val + 1 + d ≤ n → s D.ω (tC D hn (c.val + 1 + d)) = !s D.ω (tC D hn (a.val + 1)) := by
    intro d
    induction d with
    | zero =>
      intro _
      have h1 := hA (c.val - a.val - 1) (by omega)
      rw [show a.val + 1 + (c.val - a.val - 1) = c.val by omega] at h1
      rw [Nat.add_zero, hflipF c.val (Or.inr (Nat.mod_eq_of_lt hcn)), h1]
    | succ d ih =>
      intro hd
      rw [show c.val + 1 + (d + 1) = c.val + 1 + d + 1 by omega,
        hsame _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      exact ih (by omega)
  have hCa : ∀ i, i ≤ a.val → s D.ω (tC D hn i) = !s D.ω (tC D hn (a.val + 1)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h1 := hB (n - c.val - 1) (by omega)
      rw [show c.val + 1 + (n - c.val - 1) = n by omega,
        tC_congr D hn (show n % n = 0 % n by rw [Nat.mod_self, Nat.zero_mod])] at h1
      exact h1
    | succ i ih =>
      intro hi
      rw [hsame _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      exact ih (by omega)
  
  have hval : ∀ (k : Fin n) (z : V), z ∈ D.seg k →
      ∃ w, D.Γ.adj z w ∧ s z w = s D.ω (tC D hn (k.val + 1)) := by
    intro k z hz
    obtain ⟨-, m, rfl⟩ := hz
    have h0 : D.Γ.adj (D.t k) D.ω := D.Γ.adj_symm (D.t_adj k)
    obtain ⟨hd, hs⟩ := PGraph.sA_dartSeq hface hflip h0 m
    refine ⟨(D.Γ.dartSeq (D.t k) D.ω m).2, hd, ?_⟩
    have e1 : s (D.Γ.faceSeq (D.t k) D.ω m) (D.Γ.dartSeq (D.t k) D.ω m).2 = s (D.t k) D.ω := hs
    rw [e1, ← hface h0, D.t_rot k, t_finRotate_tC D hn k]
  obtain ⟨x', hxx', hsx⟩ := hval j x hx
  obtain ⟨y', hyy', hsy⟩ := hval j' y hy
  have hxω : x ≠ D.ω := hx.1
  have hprop : ∀ u, D.Γ.ReachIn {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ P}} x u →
      ∀ w, D.Γ.adj u w → s u w = s x x' := by
    intro u hu
    induction hu with
    | refl => intro w hw; exact PGraph.sA_off hface hflip hw hxx' (hoff x hxω hxP)
    | tail _ hbc ih =>
      intro w hw
      obtain ⟨hadj, ⟨-, hbω, hbP⟩, ⟨-, hcω, hcP⟩⟩ := hbc
      rw [PGraph.sA_off hface hflip hw (D.Γ.adj_symm hadj) (hoff _ hcω hcP),
        PGraph.sA_symm hface hflip hadj (hoff _ hbω hbP _)]
      exact ih _ hadj
  have heq := hprop y hr y' hyy'
  rw [hsy, hsx] at heq
  have hjv := hA (j.val - a.val) (by omega)
  rw [show a.val + 1 + (j.val - a.val) = j.val + 1 by omega] at hjv
  have hj'v : s D.ω (tC D hn (j'.val + 1)) = !s D.ω (tC D hn (a.val + 1)) := by
    rcases hj' with h | h
    · have h' := Fin.le_def.1 h
      have := hB (j'.val - c.val) (by omega)
      rwa [show c.val + 1 + (j'.val - c.val) = j'.val + 1 by omega] at this
    · have h' := Fin.lt_def.1 h
      exact hCa _ (by omega)
  have key : ∀ b : Bool, b = !b → False := by decide
  exact key _ (hjv.symm.trans (heq.symm.trans hj'v))

 
theorem crossing {a b c e : Fin n} (hab : a < b) (hbc : b < c) (hce : c < e) {P Q : List V}
    (hP : D.Γ.IsPathFT P (D.t a) (D.t c)) (hQ : D.Γ.IsPathFT Q (D.t b) (D.t e))
    (hPω : D.ω ∉ P) (hQω : D.ω ∉ Q) : ¬ List.Disjoint P Q := by
  intro hdisj
  have hbP : D.t b ∉ P := fun h => hdisj h hQ.first_mem
  have heP : D.t e ∉ P := fun h => hdisj h hQ.last_mem
  apply D.seg_separate (lt_trans hab hbc) hP hPω ⟨hab.le, hbc⟩ (Or.inl hce.le)
    (D.t_mem_seg b) (D.t_mem_seg e) hbP heP
  exact hQ.reachIn (fun z hz => ⟨hQ.1.2.2.2 z hz, fun h => hQω (h ▸ hz), fun h => hdisj h hz⟩)

end PDisc

end GNW
end Source_DiscCycle

section Source_DiscLinkOfDigraph
open Classical

namespace GNW

namespace DLinkDg

variable {V : Type*}

 
noncomputable def nx (R : V → V → Prop) (v : V) : V :=
  if h : ∃ w, R v w then h.choose else v

lemma nx_spec {R : V → V → Prop} {v : V} (h : ∃ w, R v w) : R v (nx R v) := by
  unfold nx; rw [dif_pos h]; exact h.choose_spec

 
noncomputable def it (R : V → V → Prop) (a : V) (k : ℕ) : V := (nx R)^[k] a

lemma it_zero (R : V → V → Prop) (a : V) : it R a 0 = a := rfl

lemma it_succ (R : V → V → Prop) (a : V) (k : ℕ) : it R a (k + 1) = nx R (it R a k) :=
  Function.iterate_succ_apply' _ _ _

 
lemma it_eq {R : V → V → Prop} (hin : ∀ {u v w}, R u w → R v w → u = v)
    {a b : V} (ha : ∀ u, ¬ R u a) (hb : ∀ u, ¬ R u b) {ma mb : ℕ}
    (hla : ∀ j < ma, ∃ w, R (it R a j) w) (hlb : ∀ j < mb, ∃ w, R (it R b j) w) :
    ∀ j k, j ≤ ma → k ≤ mb → it R a j = it R b k → a = b ∧ j = k := by
  intro j
  induction j with
  | zero =>
    intro k _ hk h
    cases k with
    | zero => exact ⟨h, rfl⟩
    | succ k =>
      have hr := nx_spec (hlb k (by omega))
      rw [← it_succ, ← h, it_zero] at hr
      exact absurd hr (ha _)
  | succ j ih =>
    intro k hj hk h
    cases k with
    | zero =>
      have hr := nx_spec (hla j (by omega))
      rw [← it_succ, h, it_zero] at hr
      exact absurd hr (hb _)
    | succ k =>
      have hra := nx_spec (hla j (by omega))
      have hrb := nx_spec (hlb k (by omega))
      rw [← it_succ] at hra hrb
      rw [h] at hra
      obtain ⟨hab, hjk⟩ := ih k (by omega) (by omega) (hin hra hrb)
      exact ⟨hab, by omega⟩

lemma it_mem {G : PGraph V} {R : V → V → Prop} (hadj : ∀ {u v}, R u v → G.adj u v) {a : V}
    (ha : a ∈ G.verts) : ∀ k, (∀ j < k, ∃ w, R (it R a j) w) → it R a k ∈ G.verts
  | 0, _ => ha
  | k + 1, h => by
    rw [it_succ]; exact G.adj_mem' (hadj (nx_spec (h k (by omega))))

 
lemma it_stop {G : PGraph V} {R : V → V → Prop} (hadj : ∀ {u v}, R u v → G.adj u v)
    (hin : ∀ {u v w}, R u w → R v w → u = v) {a : V} (ha : a ∈ G.verts) (ha0 : ∀ u, ¬ R u a) :
    ∃ m, ¬ ∃ w, R (it R a m) w := by
  by_contra hcon
  push_neg at hcon
  have hinj : Set.InjOn (it R a) ((Finset.range (G.verts.card + 1) : Finset ℕ) : Set ℕ) := by
    intro j _ k _ h
    exact (it_eq (R := R) hin ha0 ha0 (ma := max j k) (mb := max j k) (fun i _ => hcon i)
      (fun i _ => hcon i) j k (le_max_left _ _) (le_max_right _ _) h).2
  have hmaps : Set.MapsTo (it R a) ((Finset.range (G.verts.card + 1) : Finset ℕ) : Set ℕ)
      (G.verts : Set V) := fun k _ => it_mem hadj ha k (fun i _ => hcon i)
  have := Finset.card_le_card_of_injOn (it R a) hmaps hinj
  rw [Finset.card_range] at this
  omega

 
noncomputable def walk (R : V → V → Prop) (a : V) (m : ℕ) : List V :=
  (List.range (m + 1)).map (it R a)

lemma walk_head? (R : V → V → Prop) (a : V) (m : ℕ) : (walk R a m).head? = some a := by
  rw [walk, List.range_succ_eq_map, List.map_cons, List.head?_cons, it_zero]

lemma walk_getLast? (R : V → V → Prop) (a : V) (m : ℕ) :
    (walk R a m).getLast? = some (it R a m) := by
  simp [walk, List.range_succ]

lemma walk_chain {R : V → V → Prop} {a : V} {m : ℕ} (hl : ∀ j < m, ∃ w, R (it R a j) w) :
    (walk R a m).IsChain R := by
  rw [walk, List.isChain_map]
  refine (List.isChain_range_succ _ _).2 fun j hj => ?_
  show R (it R a j) (it R a (j + 1))
  rw [it_succ]
  exact nx_spec (hl j hj)

lemma walk_nodup {R : V → V → Prop} {a : V} {m : ℕ}
    (hinj : ∀ j k, j ≤ m → k ≤ m → it R a j = it R a k → j = k) : (walk R a m).Nodup := by
  rw [walk]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro j hj k hk h
  rw [List.mem_range] at hj hk
  exact hinj j k (by omega) (by omega) h

lemma mem_walk {R : V → V → Prop} {a : V} {m : ℕ} {x : V} :
    x ∈ walk R a m ↔ ∃ k ≤ m, it R a k = x := by
  rw [walk, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by rw [List.mem_range]; omega, rfl⟩

 
lemma getLast?_of_noOut {R : V → V → Prop} {x : V} (hno : ∀ w, ¬ R x w) :
    ∀ l : List V, l.IsChain R → x ∈ l → l.getLast? = some x := by
  intro l
  induction l with
  | nil => intro _ hx; simp at hx
  | cons a r ih =>
    intro hc hx
    cases r with
    | nil => rw [List.mem_singleton.1 hx]; simp
    | cons b r =>
      rw [List.isChain_cons_cons] at hc
      rw [List.getLast?_cons_cons]
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact absurd hc.1 (hno b)
      · exact ih hc.2 hx'

 
lemma mem_of_transGen {R : V → V → Prop} (hout : ∀ {u v w}, R u v → R u w → v = w) :
    ∀ (l : List V) (a : V), (a :: l).IsChain R → (∀ e ∈ (a :: l).getLast?, ∀ w, ¬ R e w) →
      ∀ y, Relation.TransGen R a y → y ∈ l := by
  intro l
  induction l with
  | nil =>
    intro a _ hlast y hy
    obtain ⟨z, haz, -⟩ := Relation.TransGen.head'_iff.1 hy
    exact absurd haz (hlast a (by simp) z)
  | cons b r ih =>
    intro a hc hlast y hy
    rw [List.isChain_cons_cons] at hc
    obtain ⟨z, haz, hzy⟩ := Relation.TransGen.head'_iff.1 hy
    have hzb : z = b := hout haz hc.1
    subst hzb
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hzy with rfl | h
    · exact List.mem_cons.2 (Or.inl rfl)
    · refine List.mem_cons.2 (Or.inr (ih z hc.2 ?_ y h))
      intro e he
      exact hlast e (by rwa [List.getLast?_cons_cons])

end DLinkDg

namespace PDisc

variable {V : Type*} {n : ℕ}

open DLinkDg

 

theorem exists_linkage_of_digraph (D : PDisc V n) (R : V → V → Prop)
    (hadj : ∀ {u v}, R u v → D.Γ.adj u v)
    (hω : ∀ u, ¬ R u D.ω)
    (hout : ∀ {u v w}, R u v → R u w → v = w)
    (hin : ∀ {u v w}, R u w → R v w → u = v)
    (hbal : ∀ v, (∀ i, D.t i ≠ v) → ((∃ u, R u v) ↔ ∃ w, R v w))
    (hend : ∀ i, (∃ u, R u (D.t i)) → ∀ w, ¬ R (D.t i) w) :
    ∃ (Q : Pairing n) (L : D.Linkage Q),
      (∀ i, (∃ w, R (D.t i) w) → (L.path i).IsChain R ∧ ∃ u, R u (D.t (Q.π i))) ∧
      (∀ i, (∃ u, R u (D.t i)) → (L.path i).reverse.IsChain R ∧ ∃ w, R (D.t (Q.π i)) w) ∧
      (∀ i, (∀ w, ¬ R (D.t i) w) → (∀ u, ¬ R u (D.t i)) → Q.π i = i) := by
  have tmem : ∀ i, D.t i ∈ D.Γ.verts := fun i => D.Γ.adj_mem' (D.t_adj i)
  have tne : ∀ i, D.t i ≠ D.ω := fun i => (D.Γ.adj_ne (D.t_adj i)).symm
  have src_in : ∀ i, (∃ w, R (D.t i) w) → ∀ u, ¬ R u (D.t i) :=
    fun i h u hu => hend i ⟨u, hu⟩ _ h.choose_spec
  have snk_out : ∀ i, (∃ u, R u (D.t i)) → ¬ ∃ w, R (D.t i) w :=
    fun i h ⟨w, hw⟩ => hend i h w hw
  have endpt : ∀ v, (∃ u, R u v) → (¬ ∃ w, R v w) → ∃ j, D.t j = v := by
    intro v h1 h2
    by_contra h
    push_neg at h
    exact h2 ((hbal v h).1 h1)
  have startpt : ∀ v, (∃ w, R v w) → (¬ ∃ u, R u v) → ∃ j, D.t j = v := by
    intro v h1 h2
    by_contra h
    push_neg at h
    exact h2 ((hbal v h).2 h1)
   
  have hM : ∀ i, ∃ m, (∃ w, R (D.t i) w) →
      (∀ j < m, ∃ w, R (it R (D.t i) j) w) ∧ ¬ ∃ w, R (it R (D.t i) m) w := by
    intro i
    by_cases h : ∃ w, R (D.t i) w
    · have hs := it_stop (R := R) hadj hin (tmem i) (src_in i h)
      exact ⟨Nat.find hs, fun _ => ⟨fun j hj => not_not.1 (Nat.find_min hs hj), Nat.find_spec hs⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose M hM using hM
  have hMpos : ∀ i, (∃ w, R (D.t i) w) → 0 < M i := by
    intro i h
    rcases Nat.eq_zero_or_pos (M i) with h0 | h0
    · exfalso
      have := (hM i h).2
      rw [h0, it_zero] at this
      exact this h
    · exact h0
  have hMin : ∀ i, (∃ w, R (D.t i) w) → ∃ u, R u (it R (D.t i) (M i)) := by
    intro i h
    refine ⟨it R (D.t i) (M i - 1), ?_⟩
    have hpos := hMpos i h
    have := nx_spec ((hM i h).1 (M i - 1) (by omega))
    rwa [← it_succ, Nat.sub_add_cancel hpos] at this
  have hE : ∀ i, ∃ j, (∃ w, R (D.t i) w) → D.t j = it R (D.t i) (M i) := by
    intro i
    by_cases h : ∃ w, R (D.t i) w
    · obtain ⟨j, hj⟩ := endpt _ (hMin i h) (hM i h).2
      exact ⟨j, fun _ => hj⟩
    · exact ⟨i, fun h' => absurd h' h⟩
  choose E hE using hE
  have E_snk : ∀ i, (∃ w, R (D.t i) w) → ∃ u, R u (D.t (E i)) := by
    intro i h; rw [hE i h]; exact hMin i h
  have E_inj : ∀ i i', (∃ w, R (D.t i) w) → (∃ w, R (D.t i') w) → E i = E i' → i = i' := by
    intro i i' h h' he
    have heq : it R (D.t i) (M i) = it R (D.t i') (M i') := by rw [← hE i h, ← hE i' h', he]
    exact D.t_inj (it_eq (R := R) hin (src_in i h) (src_in i' h') (hM i h).1 (hM i' h').1 _ _
      le_rfl le_rfl
      heq).1
   
  have hadj' : ∀ {u v}, flip R u v → D.Γ.adj u v := fun h => D.Γ.adj_symm (hadj h)
  have hin' : ∀ {u v w}, flip R u w → flip R v w → u = v := fun h1 h2 => hout h1 h2
  have hM' : ∀ i, ∃ m, (∃ u, R u (D.t i)) →
      (∀ j < m, ∃ w, flip R (it (flip R) (D.t i) j) w) ∧
        ¬ ∃ w, flip R (it (flip R) (D.t i) m) w := by
    intro i
    by_cases h : ∃ u, R u (D.t i)
    · have hs := it_stop (R := flip R) hadj' hin' (tmem i) (fun u hu => hend i h u hu)
      exact ⟨Nat.find hs, fun _ => ⟨fun j hj => not_not.1 (Nat.find_min hs hj), Nat.find_spec hs⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose M' hM' using hM'
  have hM'pos : ∀ i, (∃ u, R u (D.t i)) → 0 < M' i := by
    intro i h
    rcases Nat.eq_zero_or_pos (M' i) with h0 | h0
    · exfalso
      have := (hM' i h).2
      rw [h0, it_zero] at this
      exact this h
    · exact h0
  have hM'out : ∀ i, (∃ u, R u (D.t i)) → ∃ w, R (it (flip R) (D.t i) (M' i)) w := by
    intro i h
    have hpos := hM'pos i h
    refine ⟨it (flip R) (D.t i) (M' i - 1), ?_⟩
    have := nx_spec ((hM' i h).1 (M' i - 1) (by omega))
    rw [← it_succ, Nat.sub_add_cancel hpos] at this
    exact this
  have hS : ∀ i, ∃ s, (∃ u, R u (D.t i)) → D.t s = it (flip R) (D.t i) (M' i) := by
    intro i
    by_cases h : ∃ u, R u (D.t i)
    · have hno : ¬ ∃ u, R u (it (flip R) (D.t i) (M' i)) := (hM' i h).2
      obtain ⟨s, hs⟩ := startpt _ (hM'out i h) hno
      exact ⟨s, fun _ => hs⟩
    · exact ⟨i, fun h' => absurd h' h⟩
  choose S hS using hS
  have S_src : ∀ j, (∃ u, R u (D.t j)) → ∃ w, R (D.t (S j)) w := by
    intro j h; rw [hS j h]; exact hM'out j h
  have hback : ∀ j, (∃ u, R u (D.t j)) → ∀ k, k ≤ M' j →
      it R (D.t (S j)) k = it (flip R) (D.t j) (M' j - k) := by
    intro j h k
    induction k with
    | zero => intro _; rw [it_zero, Nat.sub_zero]; exact hS j h
    | succ k ih =>
      intro hk
      rw [it_succ, ih (by omega)]
      have hr := nx_spec ((hM' j h).1 (M' j - (k + 1)) (by omega))
      rw [← it_succ, show M' j - (k + 1) + 1 = M' j - k by omega] at hr
      have hr' : R (it (flip R) (D.t j) (M' j - k)) (it (flip R) (D.t j) (M' j - (k + 1))) := hr
      exact hout (nx_spec ⟨_, hr'⟩) hr'
  have S_E : ∀ j, (∃ u, R u (D.t j)) → E (S j) = j := by
    intro j h
    have hsrc := S_src j h
    have hlive : ∀ k < M' j, ∃ w, R (it R (D.t (S j)) k) w := by
      intro k hk
      rw [hback j h k hk.le]
      have := nx_spec ((hM' j h).1 (M' j - (k + 1)) (by omega))
      rw [← it_succ, show M' j - (k + 1) + 1 = M' j - k by omega] at this
      exact ⟨it (flip R) (D.t j) (M' j - (k + 1)), this⟩
    have hstopj : ¬ ∃ w, R (it R (D.t (S j)) (M' j)) w := by
      rw [hback j h _ le_rfl, Nat.sub_self, it_zero]; exact snk_out j h
    have hMeq : M (S j) = M' j := by
      rcases lt_trichotomy (M (S j)) (M' j) with hlt | heq | hgt
      · exact absurd (hlive _ hlt) (hM (S j) hsrc).2
      · exact heq
      · exact absurd ((hM (S j) hsrc).1 _ hgt) hstopj
    apply D.t_inj
    rw [hE (S j) hsrc, hMeq, hback j h _ le_rfl, Nat.sub_self, it_zero]
  have ES : ∀ i, (∃ w, R (D.t i) w) → S (E i) = i := by
    intro i h
    have hs := E_snk i h
    exact E_inj _ _ (S_src _ hs) h (S_E _ hs)
   
  obtain ⟨πQ, hπs, hπk, hπo⟩ : ∃ f : Fin n → Fin n, (∀ i, (∃ w, R (D.t i) w) → f i = E i) ∧
      (∀ i, (¬ ∃ w, R (D.t i) w) → (∃ u, R u (D.t i)) → f i = S i) ∧
      (∀ i, (¬ ∃ w, R (D.t i) w) → (¬ ∃ u, R u (D.t i)) → f i = i) := by
    refine ⟨fun i => if (∃ w, R (D.t i) w) then E i else if (∃ u, R u (D.t i)) then S i else i,
      ?_, ?_, ?_⟩
    · intro i h; simp [h]
    · intro i h1 h2; simp [h1, h2]
    · intro i h1 h2; simp [h1, h2]
  have hinv : ∀ i, πQ (πQ i) = i := by
    intro i
    by_cases h1 : ∃ w, R (D.t i) w
    · rw [hπs i h1]
      have hs := E_snk i h1
      rw [hπk _ (snk_out _ hs) hs, ES i h1]
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hπk i h1 h2, hπs _ (S_src i h2), S_E i h2]
      · rw [hπo i h1 h2, hπo i h1 h2]
  obtain ⟨Q, hQ⟩ : ∃ Q : Pairing n, ∀ i, Q.π i = πQ i := ⟨⟨πQ, hinv⟩, fun _ => rfl⟩
   
  obtain ⟨path, hps, hpk, hpo⟩ : ∃ p : Fin n → List V,
      (∀ i, (∃ w, R (D.t i) w) → p i = walk R (D.t i) (M i)) ∧
      (∀ i, (¬ ∃ w, R (D.t i) w) → (∃ u, R u (D.t i)) →
        p i = (walk R (D.t (S i)) (M (S i))).reverse) ∧
      (∀ i, (¬ ∃ w, R (D.t i) w) → (¬ ∃ u, R u (D.t i)) → p i = [D.t i]) := by
    refine ⟨fun i => if (∃ w, R (D.t i) w) then walk R (D.t i) (M i) else
      if (∃ u, R u (D.t i)) then (walk R (D.t (S i)) (M (S i))).reverse else [D.t i], ?_, ?_, ?_⟩
    · intro i h; simp [h]
    · intro i h1 h2; simp [h1, h2]
    · intro i h1 h2; simp [h1, h2]
  have W_path : ∀ s, (∃ w, R (D.t s) w) →
      D.Γ.IsPathFT (walk R (D.t s) (M s)) (D.t s) (D.t (E s)) := by
    intro s h
    have hl := (hM s h).1
    refine ⟨⟨?_, ?_, ?_, ?_⟩, walk_head? _ _ _, ?_⟩
    · intro he
      have := walk_head? R (D.t s) (M s)
      rw [he] at this
      simp at this
    · exact (walk_chain hl).imp fun _ _ h => hadj h
    · exact walk_nodup fun j k hj hk he =>
        (it_eq (R := R) hin (src_in s h) (src_in s h) hl hl j k hj hk he).2
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_walk.1 hx
      exact it_mem (R := R) hadj (tmem s) k (fun j hj => hl j (by omega))
    · rw [walk_getLast?, hE s h]
  have W_avoid : ∀ s, (∃ w, R (D.t s) w) → D.ω ∉ walk R (D.t s) (M s) := by
    intro s h hω'
    obtain ⟨k, hk, hkx⟩ := mem_walk.1 hω'
    cases k with
    | zero => rw [it_zero] at hkx; exact tne s hkx
    | succ k =>
      have := nx_spec ((hM s h).1 k (by omega))
      rw [← it_succ, hkx] at this
      exact hω _ this
  have W_meet : ∀ s s', (∃ w, R (D.t s) w) → (∃ w, R (D.t s') w) → ∀ k k', k ≤ M s → k' ≤ M s' →
      it R (D.t s) k = it R (D.t s') k' → s = s' := fun s s' h h' k k' hk hk' he =>
    D.t_inj (it_eq (R := R) hin (src_in s h) (src_in s' h') (hM s h).1 (hM s' h').1 k k' hk hk' he).1
  have W_iso : ∀ s j, (∃ w, R (D.t s) w) → (¬ ∃ w, R (D.t j) w) → (¬ ∃ u, R u (D.t j)) →
      ∀ k ≤ M s, it R (D.t s) k ≠ D.t j := by
    intro s j h hj1 hj2 k hk he
    cases k with
    | zero =>
      rw [it_zero] at he
      obtain rfl := D.t_inj he
      exact hj1 h
    | succ k =>
      have := nx_spec ((hM s h).1 k (by omega))
      rw [← it_succ, he] at this
      exact hj2 ⟨_, this⟩
  have hmem : ∀ i x, x ∈ path i →
      (∃ s, (∃ w, R (D.t s) w) ∧ (s = i ∨ s = πQ i) ∧ ∃ k ≤ M s, it R (D.t s) k = x) ∨
      ((¬ ∃ w, R (D.t i) w) ∧ (¬ ∃ u, R u (D.t i)) ∧ x = D.t i) := by
    intro i x hx
    by_cases h1 : ∃ w, R (D.t i) w
    · rw [hps i h1] at hx
      exact Or.inl ⟨i, h1, Or.inl rfl, mem_walk.1 hx⟩
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hpk i h1 h2, List.mem_reverse] at hx
        exact Or.inl ⟨S i, S_src i h2, Or.inr (hπk i h1 h2).symm, mem_walk.1 hx⟩
      · rw [hpo i h1 h2, List.mem_singleton] at hx
        exact Or.inr ⟨h1, h2, hx⟩
   
  have f1 : ∀ i, D.Γ.IsPathFT (path i) (D.t i) (D.t (Q.π i)) := by
    intro i
    rw [hQ]
    by_cases h1 : ∃ w, R (D.t i) w
    · rw [hps i h1, hπs i h1]; exact W_path i h1
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hpk i h1 h2, hπk i h1 h2]
        have := (W_path (S i) (S_src i h2)).reverse
        rwa [S_E i h2] at this
      · rw [hpo i h1 h2, hπo i h1 h2]
        exact PGraph.isPathFT_singleton (tmem i)
  have f2 : ∀ i, path (Q.π i) = (path i).reverse := by
    intro i
    rw [hQ]
    by_cases h1 : ∃ w, R (D.t i) w
    · have hs := E_snk i h1
      rw [hπs i h1, hpk _ (snk_out _ hs) hs, ES i h1, hps i h1]
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hπk i h1 h2, hps _ (S_src i h2), hpk i h1 h2, List.reverse_reverse]
      · rw [hπo i h1 h2, hpo i h1 h2, List.reverse_singleton]
  have f3 : ∀ i, D.ω ∉ path i := by
    intro i
    by_cases h1 : ∃ w, R (D.t i) w
    · rw [hps i h1]; exact W_avoid i h1
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hpk i h1 h2, List.mem_reverse]; exact W_avoid _ (S_src i h2)
      · rw [hpo i h1 h2, List.mem_singleton]; exact (tne i).symm
  have f4 : ∀ i j, j ≠ i → j ≠ Q.π i → List.Disjoint (path i) (path j) := by
    intro i j hji hjπ
    rw [hQ] at hjπ
    intro x hxi hxj
    rcases hmem i x hxi with ⟨s, hs, hsi, k, hk, hkx⟩ | ⟨hi1, hi2, hxi'⟩ <;>
      rcases hmem j x hxj with ⟨s', hs', hsj, k', hk', hkx'⟩ | ⟨hj1, hj2, hxj'⟩
    · have hss := W_meet s s' hs hs' k k' hk hk' (hkx.trans hkx'.symm)
      rcases hsi with hsi | hsi <;> rcases hsj with hsj | hsj
      · exact hji (hsj.symm.trans (hss.symm.trans hsi))
      · have e : πQ j = i := hsj.symm.trans (hss.symm.trans hsi)
        apply hjπ
        rw [← e, hinv]
      · exact hjπ (hsj.symm.trans (hss.symm.trans hsi))
      · have e : πQ j = πQ i := hsj.symm.trans (hss.symm.trans hsi)
        apply hji
        have e2 := congrArg πQ e
        rwa [hinv, hinv] at e2
    · exact W_iso s j hs hj1 hj2 k hk (hkx.trans hxj')
    · exact W_iso s' i hs' hi1 hi2 k' hk' (hkx'.trans hxi')
    · exact hji (D.t_inj (hxj'.symm.trans hxi'))
   
  have c1 : ∀ i, (∃ w, R (D.t i) w) → (path i).IsChain R ∧ ∃ u, R u (D.t (Q.π i)) := by
    intro i h1
    rw [hQ, hps i h1, hπs i h1]
    exact ⟨walk_chain (hM i h1).1, E_snk i h1⟩
  have c2 : ∀ i, (∃ u, R u (D.t i)) → (path i).reverse.IsChain R ∧ ∃ w, R (D.t (Q.π i)) w := by
    intro i h2
    have h1 : ¬ ∃ w, R (D.t i) w := snk_out i h2
    rw [hQ, hpk i h1 h2, hπk i h1 h2, List.reverse_reverse]
    exact ⟨walk_chain (hM _ (S_src i h2)).1, S_src i h2⟩
  have c3 : ∀ i, (∀ w, ¬ R (D.t i) w) → (∀ u, ¬ R u (D.t i)) → Q.π i = i := by
    intro i h1 h2
    rw [hQ]
    exact hπo i (fun ⟨w, hw⟩ => h1 w hw) (fun ⟨u, hu⟩ => h2 u hu)
  exact ⟨Q, ⟨path, f1, f2, f3, f4⟩, c1, c2, c3⟩

 

theorem linkage_of_digraph (D : PDisc V n) (P : Pairing n) (R : V → V → Prop)
    (hadj : ∀ {u v}, R u v → D.Γ.adj u v)
    (hω : ∀ u, ¬ R u D.ω)
    (hout : ∀ {u v w}, R u v → R u w → v = w)
    (hin : ∀ {u v w}, R u w → R v w → u = v)
    (hbal : ∀ v, (∀ i, D.t i ≠ v) → ((∃ u, R u v) ↔ ∃ w, R v w))
    (hend : ∀ i, (∃ u, R u (D.t i)) → ∀ w, ¬ R (D.t i) w)
    (hpair : ∀ i, (∃ w, R (D.t i) w) → Relation.TransGen R (D.t i) (D.t (P.π i)))
    (hfix : ∀ i, (∀ w, ¬ R (D.t i) w) → (∀ u, ¬ R u (D.t i)) → P.π i = i) :
    ∃ L : D.Linkage P, ∀ i, (L.path i).IsChain R ∨ (L.path i).reverse.IsChain R := by
  obtain ⟨Q, L, h1, h2, h3⟩ := D.exists_linkage_of_digraph R hadj hω hout hin hbal hend
  have hsrc : ∀ i, (∃ w, R (D.t i) w) → Q.π i = P.π i := by
    intro i hi
    obtain ⟨hc, hlast⟩ := h1 i hi
    have hp := L.isPath i
    obtain ⟨r, hr⟩ := List.head?_eq_some_iff.1 hp.2.1
    have hno : ∀ w, ¬ R (D.t (Q.π i)) w := hend _ hlast
    have hmemP : D.t (P.π i) ∈ r := by
      refine mem_of_transGen (R := R) hout r (D.t i) (by rw [← hr]; exact hc) ?_ _ (hpair i hi)
      rw [← hr, hp.2.2]
      intro e he
      obtain rfl : D.t (Q.π i) = e := Option.some_inj.1 (Option.mem_def.1 he)
      exact hno
    have hinP : ∃ u, R u (D.t (P.π i)) := by
      obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.1 (hpair i hi)
      exact ⟨b, hb⟩
    have hl := getLast?_of_noOut (hend _ hinP) (L.path i) hc
      (by rw [hr]; exact List.mem_cons_of_mem _ hmemP)
    rw [hp.2.2, Option.some_inj] at hl
    exact D.t_inj hl
  have hQP : ∀ i, Q.π i = P.π i := by
    intro i
    by_cases hi : ∃ w, R (D.t i) w
    · exact hsrc i hi
    · by_cases hj : ∃ u, R u (D.t i)
      · have hs : ∃ w, R (D.t (Q.π i)) w := (h2 i hj).2
        have := hsrc _ hs
        rw [Q.invol] at this
        calc Q.π i = P.π (P.π (Q.π i)) := (P.invol _).symm
          _ = P.π i := by rw [← this]
      · have hfi : ∀ w, ¬ R (D.t i) w := fun w hw => hi ⟨w, hw⟩
        have hfu : ∀ u, ¬ R u (D.t i) := fun u hu => hj ⟨u, hu⟩
        rw [h3 i hfi hfu, hfix i hfi hfu]
  have hQeq : Q = P := by
    obtain ⟨πq, iq⟩ := Q
    obtain ⟨πp, ip⟩ := P
    congr 1
    funext i
    exact hQP i
  subst hQeq
  refine ⟨L, fun i => ?_⟩
  by_cases hi : ∃ w, R (D.t i) w
  · exact Or.inl (h1 i hi).1
  · by_cases hj : ∃ u, R u (D.t i)
    · exact Or.inr (h2 i hj).1
    · left
      have hfi : ∀ w, ¬ R (D.t i) w := fun w hw => hi ⟨w, hw⟩
      have hfu : ∀ u, ¬ R u (D.t i) := fun u hu => hj ⟨u, hu⟩
      have hp := L.isPath i
      rw [h3 i hfi hfu] at hp
      rw [hp.eq_singleton]
      exact List.isChain_singleton _

end PDisc

end GNW
end Source_DiscLinkOfDigraph
