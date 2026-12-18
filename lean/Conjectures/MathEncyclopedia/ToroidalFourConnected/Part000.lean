import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

theorem List.IsChain.subsegment {α : Type*} {r : α → α → Prop}
    {l seg : List α} (h : l.IsChain r) (hs : seg <:+: l) : seg.IsChain r := by
  rcases hs with ⟨a, b, rfl⟩
  exact h.left_of_append.right_of_append

-- Adapted from Init/Data/List/Sublist.lean (Apache-2.0).
theorem List.subsegment_refl {α : Type*} (l : List α) : l <:+: l :=
  List.prefix_rfl.isInfix

theorem List.subsegment_cons_iff {α : Type*} {l₁ l₂ : List α} {a : α} :
    l₁ <:+: a :: l₂ ↔ l₁ <+: a :: l₂ ∨ l₁ <:+: l₂ := by
  constructor
  · rintro ⟨⟨hd, tl⟩, t, h⟩
    · exact Or.inl ⟨t, h⟩
    · simp only [List.cons_append] at h
      injection h with _ ht
      exact Or.inr ⟨_, t, ht⟩
  · rintro (h | ⟨s, t, e⟩)
    · exact h.isInfix
    · exact ⟨a :: s, t, e ▸ rfl⟩

section Source_Embedding
open Equiv Function

namespace GNW

 

 
structure CMap (D : Type*) where
   
  σ : Perm D
   
  α : Perm D
  α_α : ∀ d, α (α d) = d
  α_ne : ∀ d, α d ≠ d

namespace CMap

variable {D : Type*} (M : CMap D)

 
def φ : Perm D := M.σ * M.α

@[simp] lemma φ_apply (d : D) : M.φ d = M.σ (M.α d) := rfl

@[simp] lemma α_α' (d : D) : M.α (M.α d) = d := M.α_α d

lemma α_symm_apply (d : D) : M.α.symm d = M.α d := by
  apply M.α.injective; simp

 
def vertexSetoid : Setoid D := Perm.SameCycle.setoid M.σ
 
def edgeSetoid : Setoid D := Perm.SameCycle.setoid M.α
 
def faceSetoid : Setoid D := Perm.SameCycle.setoid M.φ

 
def Vertex : Type _ := Quotient M.vertexSetoid
 
def Edge : Type _ := Quotient M.edgeSetoid
 
def Face : Type _ := Quotient M.faceSetoid

 
def vert (d : D) : M.Vertex := Quotient.mk M.vertexSetoid d
 
def head (d : D) : M.Vertex := M.vert (M.α d)
 
def edge (d : D) : M.Edge := Quotient.mk M.edgeSetoid d
 
def face (d : D) : M.Face := Quotient.mk M.faceSetoid d

 
def cornerFace (c : D) : M.Face := M.face (M.σ c)

lemma vert_eq_iff (d e : D) : M.vert d = M.vert e ↔ M.σ.SameCycle d e := Quotient.eq
lemma edge_eq_iff (d e : D) : M.edge d = M.edge e ↔ M.α.SameCycle d e := Quotient.eq
lemma face_eq_iff (d e : D) : M.face d = M.face e ↔ M.φ.SameCycle d e := Quotient.eq

@[simp] lemma vert_σ (d : D) : M.vert (M.σ d) = M.vert d :=
  (M.vert_eq_iff _ _).2 (Perm.SameCycle.refl _ _ |>.apply_left)

@[simp] lemma face_φ (d : D) : M.face (M.φ d) = M.face d :=
  (M.face_eq_iff _ _).2 (Perm.SameCycle.refl _ _ |>.apply_left)

@[simp] lemma edge_α (d : D) : M.edge (M.α d) = M.edge d :=
  (M.edge_eq_iff _ _).2 (Perm.SameCycle.refl _ _ |>.apply_left)

lemma face_α_eq_face_σ (c : D) : M.face (M.α c) = M.face (M.σ c) := by
  rw [← M.face_φ (M.α c)]; simp

lemma cornerFace_eq (c : D) : M.cornerFace c = M.face (M.α c) :=
  (M.face_α_eq_face_σ c).symm

lemma vert_surjective : Surjective M.vert := Quotient.mk_surjective
lemma face_surjective : Surjective M.face := Quotient.mk_surjective
lemma edge_surjective : Surjective M.edge := Quotient.mk_surjective

section Finite

variable [Fintype D] [DecidableEq D]

instance : DecidableRel M.vertexSetoid.r := Perm.instDecidableRelSameCycle M.σ
instance : DecidableRel M.edgeSetoid.r := Perm.instDecidableRelSameCycle M.α
instance : DecidableRel M.faceSetoid.r := Perm.instDecidableRelSameCycle M.φ

instance : Fintype M.Vertex := Quotient.fintype _
instance : Fintype M.Edge := Quotient.fintype _
instance : Fintype M.Face := Quotient.fintype _
instance : DecidableEq M.Vertex := Quotient.decidableEq
instance : DecidableEq M.Edge := Quotient.decidableEq
instance : DecidableEq M.Face := Quotient.decidableEq

end Finite

 
noncomputable def numV : ℕ := Nat.card M.Vertex
 
noncomputable def numE : ℕ := Nat.card M.Edge
 
noncomputable def numF : ℕ := Nat.card M.Face

 
noncomputable def euler : ℤ := (M.numV : ℤ) - M.numE + M.numF

 
def Connected : Prop :=
  ∀ d e : D, Relation.ReflTransGen (fun x y => y = M.σ x ∨ y = M.α x) d e

 
def IsSphere : Prop := M.Connected ∧ M.euler = 2

 
def IsTorus : Prop := M.Connected ∧ M.euler = 0

 
def Adj (v w : M.Vertex) : Prop := ∃ d : D, M.vert d = v ∧ M.head d = w

 

section Split

variable [DecidableEq D]

 


def splitCorners (cs : List (D × D)) : CMap D where
  σ := M.σ * (cs.map fun p => swap p.1 p.2).prod
  α := M.α
  α_α := M.α_α
  α_ne := M.α_ne

@[simp] lemma splitCorners_α (cs : List (D × D)) : (M.splitCorners cs).α = M.α := rfl
@[simp] lemma splitCorners_nil : M.splitCorners [] = M := by
  cases M; simp [splitCorners]

end Split

 


structure VFCurve (n : ℕ) where
   
  inC : Fin (n + 1) → D
   
  outC : Fin (n + 1) → D
  same_vertex : ∀ i, M.σ.SameCycle (inC i) (outC i)
  ne : ∀ i, inC i ≠ outC i
  same_face : ∀ i, M.cornerFace (outC i) = M.cornerFace (inC (i + 1))

namespace VFCurve

variable {M} {n : ℕ} (S : M.VFCurve n)

 
def vertex (i : Fin (n + 1)) : M.Vertex := M.vert (S.inC i)

 
def face (i : Fin (n + 1)) : M.Face := M.cornerFace (S.outC i)

 
def IsSimple : Prop := Injective S.vertex ∧ Injective S.face

 
def pairs : List (D × D) := (List.finRange (n + 1)).map fun i => (S.inC i, S.outC i)

 
def cut [DecidableEq D] : CMap D := M.splitCorners S.pairs

end VFCurve

end CMap

end GNW

 

namespace SimpleGraph

open GNW

variable {V : Type*} (G : SimpleGraph V)

 
def dartSymmPerm : Perm G.Dart where
  toFun := Dart.symm
  invFun := Dart.symm
  left_inv := Dart.symm_symm
  right_inv := Dart.symm_symm

 
structure RotationSystem where
   
  σ : Perm G.Dart
  fst_σ : ∀ d, (σ d).fst = d.fst
  sameCycle : ∀ d e : G.Dart, d.fst = e.fst → σ.SameCycle d e

namespace RotationSystem

variable {G} (ρ : G.RotationSystem)

 
def toCMap : CMap G.Dart where
  σ := ρ.σ
  α := G.dartSymmPerm
  α_α := Dart.symm_symm
  α_ne := fun d => Dart.symm_ne d

 
noncomputable def numFaces : ℕ := ρ.toCMap.numF

 
noncomputable def euler : ℤ :=
  (Nat.card V : ℤ) - Nat.card G.edgeSet + ρ.numFaces

end RotationSystem

 

def IsPlanar : Prop :=
  ∃ H : SimpleGraph V, G ≤ H ∧ H.Connected ∧ ∃ ρ : H.RotationSystem, ρ.euler = 2

 

def IsToroidal : Prop :=
  ∃ H : SimpleGraph V, G ≤ H ∧ H.Preconnected ∧ ∃ ρ : H.RotationSystem, 0 ≤ ρ.euler

 
def IsKVertexConnected (k : ℕ) : Prop :=
  (k : ℕ∞) < ENat.card V ∧ ∀ S : Set V, S.encard < k → (G.induce Sᶜ).Connected

end SimpleGraph
end Source_Embedding

section Source_EmbeddingCount
open Equiv Function

namespace GNW

variable {α : Type*}


 

section Classes

variable [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R]

 
def cls (z : α) : Finset α := Finset.univ.filter (R z)

variable {R}

lemma mem_cls {z w : α} : w ∈ cls R z ↔ R z w := by simp [cls]

lemma cls_eq_iff (hR : Equivalence R) {z w : α} : cls R z = cls R w ↔ R z w := by
  constructor
  · intro h
    have : w ∈ cls R w := mem_cls.2 (hR.refl w)
    rw [← h] at this
    exact mem_cls.1 this
  · intro h
    ext u
    simp only [mem_cls]
    exact ⟨fun h' => hR.trans (hR.symm h) h', fun h' => hR.trans h h'⟩

variable (R)

 
def classes : Finset (Finset α) := Finset.univ.image (cls R)

 
def avoidClasses (x y : α) : Finset (Finset α) :=
  (Finset.univ.filter fun z => ¬ R z x ∧ ¬ R z y).image (cls R)

variable {R}

lemma natCard_quotient (hR : Equivalence R) :
    Nat.card (Quotient (⟨R, hR⟩ : Setoid α)) = (classes R).card := by
  let f : Quotient (⟨R, hR⟩ : Setoid α) → {s // s ∈ classes R} :=
    Quotient.lift (fun z => ⟨cls R z, Finset.mem_image_of_mem _ (Finset.mem_univ z)⟩)
      (fun a b h => Subtype.ext ((cls_eq_iff hR).2 h))
  have hf : Bijective f := by
    constructor
    · intro a b h
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact Quotient.sound ((cls_eq_iff hR).1 (congrArg Subtype.val h))
    · rintro ⟨s, hs⟩
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨Quotient.mk _ z, rfl⟩
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_coe]

lemma card_classes (hR : Equivalence R) (x y : α) :
    (classes R).card = (avoidClasses R x y).card + (if R x y then 1 else 2) := by
  have hsplit : classes R = avoidClasses R x y ∪ {cls R x, cls R y} := by
    ext s
    simp only [classes, avoidClasses, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hx : R z x
      · exact Or.inr (Or.inl ((cls_eq_iff hR).2 hx))
      by_cases hy : R z y
      · exact Or.inr (Or.inr ((cls_eq_iff hR).2 hy))
      exact Or.inl ⟨z, ⟨hx, hy⟩, rfl⟩
    · rintro (⟨z, -, rfl⟩ | rfl | rfl)
      · exact ⟨z, rfl⟩
      · exact ⟨x, rfl⟩
      · exact ⟨y, rfl⟩
  have hdisj : Disjoint (avoidClasses R x y) {cls R x, cls R y} := by
    rw [Finset.disjoint_left]
    intro s hs hs'
    simp only [avoidClasses, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hs
    obtain ⟨z, ⟨hx, hy⟩, rfl⟩ := hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with h | h
    · exact hx ((cls_eq_iff hR).1 h)
    · exact hy ((cls_eq_iff hR).1 h)
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  split_ifs with h
  · rw [(cls_eq_iff hR).2 h]; simp
  · rw [Finset.card_pair]
    intro h'; exact h ((cls_eq_iff hR).1 h')

lemma avoidClasses_congr {S : α → α → Prop} [DecidableRel S] (x y : α)
    (hav : ∀ z, (¬ R z x ∧ ¬ R z y) ↔ (¬ S z x ∧ ¬ S z y))
    (hcls : ∀ z, ¬ R z x → ¬ R z y → ∀ w, R z w ↔ S z w) :
    avoidClasses R x y = avoidClasses S x y := by
  unfold avoidClasses
  rw [Finset.filter_congr (fun z _ => hav z)]
  apply Finset.image_congr
  intro z hz
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
  have hz' := (hav z).2 hz
  ext w
  simp only [mem_cls]
  exact hcls z hz'.1 hz'.2 w

end Classes

 

section Perm

open Equiv.Perm

variable [Fintype α] [DecidableEq α]

 
noncomputable def numCycles (f : Perm α) : ℕ := Nat.card (Quotient (SameCycle.setoid f))

lemma sameCycle_iff_nat {f : Perm α} {a b : α} : f.SameCycle a b ↔ ∃ n : ℕ, (f ^ n) a = b := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
    exact ⟨i, hi⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa [zpow_natCast] using hn⟩

lemma sameCycle_equivalence (f : Perm α) : Equivalence f.SameCycle :=
  ⟨SameCycle.refl f, SameCycle.symm, SameCycle.trans⟩

lemma numCycles_eq_card (f : Perm α) :
    numCycles f = (classes f.SameCycle).card :=
  natCard_quotient (R := f.SameCycle) (sameCycle_equivalence f)

variable {f : Perm α} {x y : α}

lemma mul_swap_apply_of_ne {z : α} (hx : z ≠ x) (hy : z ≠ y) : (f * swap x y) z = f z := by
  simp [swap_apply_of_ne_of_ne hx hy]

lemma mul_swap_mul_swap (f : Perm α) (x y : α) : f * swap x y * swap x y = f := by
  rw [mul_assoc, swap_mul_self, mul_one]

 
lemma sameCycle_mul_swap_iff_of_avoid {z : α} (hzx : ¬ f.SameCycle z x) (hzy : ¬ f.SameCycle z y)
    (w : α) : (f * swap x y).SameCycle z w ↔ f.SameCycle z w := by
  have key : ∀ n : ℕ, ((f * swap x y) ^ n) z = (f ^ n) z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply, ih, pow_succ', mul_apply]
      apply mul_swap_apply_of_ne
      · intro h; exact hzx ⟨n, by simpa [zpow_natCast] using h⟩
      · intro h; exact hzy ⟨n, by simpa [zpow_natCast] using h⟩
  rw [sameCycle_iff_nat, sameCycle_iff_nat]
  simp only [key]

lemma avoid_mul_swap_iff (z : α) :
    (¬ (f * swap x y).SameCycle z x ∧ ¬ (f * swap x y).SameCycle z y) ↔
      (¬ f.SameCycle z x ∧ ¬ f.SameCycle z y) := by
  constructor
  · rintro ⟨h1, h2⟩
    have e := sameCycle_mul_swap_iff_of_avoid (f := f * swap x y) (x := x) (y := y) h1 h2
    rw [mul_swap_mul_swap] at e
    exact ⟨fun h => h1 ((e x).1 h), fun h => h2 ((e y).1 h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 ((sameCycle_mul_swap_iff_of_avoid h1 h2 x).1 h),
      fun h => h2 ((sameCycle_mul_swap_iff_of_avoid h1 h2 y).1 h)⟩

 
lemma exists_period (f : Perm α) (x : α) : ∃ n : ℕ, 0 < n ∧ (f ^ n) x = x :=
  ⟨orderOf f, orderOf_pos f, by rw [pow_orderOf_eq_one]; rfl⟩

lemma pow_sub_apply_eq {f : Perm α} {x : α} {i k : ℕ} (hki : k ≤ i) (h : (f ^ i) x = (f ^ k) x) :
    (f ^ (i - k)) x = x := by
  have : (f ^ k) ((f ^ (i - k)) x) = (f ^ k) x := by
    rw [← mul_apply, ← pow_add, Nat.add_sub_cancel' hki, h]
  exact (f ^ k).injective this

 
lemma sameCycle_mul_swap_of_not (hxy : ¬ f.SameCycle x y) : (f * swap x y).SameCycle y x := by
  classical
  have hP := exists_period f x
  set L := Nat.find hP with hL
  have hLpos : 0 < L := (Nat.find_spec hP).1
  have hLx : (f ^ L) x = x := (Nat.find_spec hP).2
  have hmin : ∀ i, 0 < i → i < L → (f ^ i) x ≠ x := by
    intro i hi hiL h
    exact Nat.find_min hP hiL ⟨hi, h⟩
  have claim : ∀ i, 1 ≤ i → i ≤ L → ((f * swap x y) ^ i) y = (f ^ i) x := by
    intro i hi hiL
    induction i with
    | zero => omega
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · rw [pow_succ', mul_apply, ih hi0 (by omega), pow_succ', mul_apply (f := f)]
        apply mul_swap_apply_of_ne
        · exact hmin i hi0 (by omega)
        · intro h; exact hxy ⟨i, by simpa [zpow_natCast] using h⟩
  exact sameCycle_iff_nat.2 ⟨L, by rw [claim L hLpos le_rfl, hLx]⟩

 
lemma not_sameCycle_mul_swap_of_sameCycle (hne : x ≠ y) (hxy : f.SameCycle x y) :
    ¬ (f * swap x y).SameCycle x y := by
  classical
  have hP := exists_period f x
  set L := Nat.find hP with hL
  have hLpos : 0 < L := (Nat.find_spec hP).1
  have hLx : (f ^ L) x = x := (Nat.find_spec hP).2
  have hmin : ∀ i, 0 < i → i < L → (f ^ i) x ≠ x := by
    intro i hi hiL h
    exact Nat.find_min hP hiL ⟨hi, h⟩
  have hperiod : ∀ q r : ℕ, (f ^ (L * q + r)) x = (f ^ r) x := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show L * (q + 1) + r = L + (L * q + r) by ring, pow_add, mul_apply, ih]
      rw [← mul_apply, ← pow_add, add_comm, pow_add, mul_apply, hLx]
  obtain ⟨k0, hk0⟩ := sameCycle_iff_nat.1 hxy
  set k := k0 % L with hk
  have hky : (f ^ k) x = y := by
    rw [← hk0, ← hperiod (k0 / L) k, hk, Nat.div_add_mod]
  have hkL : k < L := Nat.mod_lt _ hLpos
  have hk0' : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hky; simp at hky; exact absurd hky hne
    · exact h
  
  have inv : ∀ n : ℕ, ∃ i, k < i ∧ i ≤ L ∧ ((f * swap x y) ^ n) x = (f ^ i) x := by
    intro n
    induction n with
    | zero => exact ⟨L, hkL, le_rfl, by simp [hLx]⟩
    | succ n ih =>
      obtain ⟨i, hki, hiL, hi⟩ := ih
      rw [pow_succ', mul_apply, hi]
      rcases lt_or_eq_of_le hiL with hiL' | rfl
      · refine ⟨i + 1, by omega, by omega, ?_⟩
        rw [mul_swap_apply_of_ne, pow_succ', mul_apply]
        · exact hmin i (by omega) hiL'
        · intro h
          rw [← hky] at h
          exact hmin (i - k) (by omega) (by omega) (pow_sub_apply_eq hki.le h)
      · refine ⟨k + 1, by omega, by omega, ?_⟩
        rw [hLx, mul_apply, swap_apply_left, ← hky, pow_succ', mul_apply]
  intro h
  obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 h
  obtain ⟨i, hki, hiL, hi⟩ := inv n
  rw [hn, ← hky] at hi
  have := pow_sub_apply_eq hki.le hi.symm
  exact hmin (i - k) (by omega) (by omega) this

theorem numCycles_mul_swap_of_sameCycle (hne : x ≠ y) (h : f.SameCycle x y) :
    numCycles (f * swap x y) = numCycles f + 1 := by
  rw [numCycles_eq_card, numCycles_eq_card,
    card_classes (sameCycle_equivalence (f * swap x y)) x y,
    card_classes (sameCycle_equivalence f) x y,
    avoidClasses_congr (S := f.SameCycle) x y avoid_mul_swap_iff
      (fun z h1 h2 w => by
        have h1' := ((avoid_mul_swap_iff z).1 ⟨h1, h2⟩)
        exact sameCycle_mul_swap_iff_of_avoid h1'.1 h1'.2 w)]
  simp only [not_sameCycle_mul_swap_of_sameCycle hne h, h, ite_true, ite_false]

theorem numCycles_mul_swap_of_not_sameCycle (h : ¬ f.SameCycle x y) :
    numCycles (f * swap x y) + 1 = numCycles f := by
  rw [numCycles_eq_card, numCycles_eq_card,
    card_classes (sameCycle_equivalence (f * swap x y)) x y,
    card_classes (sameCycle_equivalence f) x y,
    avoidClasses_congr (S := f.SameCycle) x y avoid_mul_swap_iff
      (fun z h1 h2 w => by
        have h1' := ((avoid_mul_swap_iff z).1 ⟨h1, h2⟩)
        exact sameCycle_mul_swap_iff_of_avoid h1'.1 h1'.2 w)]
  simp only [(sameCycle_mul_swap_of_not h).symm, h, ite_true, ite_false]

 
theorem sameCycle_mul_swap_iff_of_not (h : ¬ f.SameCycle x y) (z w : α) :
    (f * swap x y).SameCycle z w ↔
      f.SameCycle z w ∨ ((f.SameCycle z x ∨ f.SameCycle z y) ∧
        (f.SameCycle w x ∨ f.SameCycle w y)) := by
  have hxy' : (f * swap x y).SameCycle x y := (sameCycle_mul_swap_of_not h).symm
  
  have toX : ∀ u, (f.SameCycle u x ∨ f.SameCycle u y) → (f * swap x y).SameCycle u x := by
    intro u hu
    by_contra hcon
    have hcy : ¬ (f * swap x y).SameCycle u y := fun h' => hcon (h'.trans hxy'.symm)
    have := (avoid_mul_swap_iff u).1 ⟨hcon, hcy⟩
    rcases hu with hu | hu
    · exact this.1 hu
    · exact this.2 hu
  constructor
  · intro hzw
    by_cases hz : f.SameCycle z x ∨ f.SameCycle z y
    · right
      refine ⟨hz, ?_⟩
      by_contra hw
      push Not at hw
      have hw' := (avoid_mul_swap_iff w).2 hw
      exact hw'.1 (hzw.symm.trans (toX z hz))
    · left
      push Not at hz
      exact (sameCycle_mul_swap_iff_of_avoid hz.1 hz.2 w).1 hzw
  · rintro (hzw | ⟨hz, hw⟩)
    · by_cases hz : f.SameCycle z x ∨ f.SameCycle z y
      · have hw : f.SameCycle w x ∨ f.SameCycle w y := by
          rcases hz with hz | hz
          · exact Or.inl (hzw.symm.trans hz)
          · exact Or.inr (hzw.symm.trans hz)
        exact (toX z hz).trans (toX w hw).symm
      · push Not at hz
        exact (sameCycle_mul_swap_iff_of_avoid hz.1 hz.2 w).2 hzw
    · exact (toX z hz).trans (toX w hw).symm

end Perm

end GNW
end Source_EmbeddingCount

section Source_PlanarBasic
open Classical

namespace GNW

 
structure PGraph (V : Type*) where
   
  verts : Finset V
   
  adj : V → V → Prop
  adj_symm : ∀ {u v}, adj u v → adj v u
  adj_irrefl : ∀ v, ¬ adj v v
  adj_mem : ∀ {u v}, adj u v → u ∈ verts
   
  rot : V → V → V
  rot_adj : ∀ {v u}, adj v u → adj v (rot v u)
  rot_inj : ∀ {v u w}, adj v u → adj v w → rot v u = rot v w → u = w
  rot_orbit : ∀ {v u w}, adj v u → adj v w → ∃ n, (rot v)^[n] u = w
   
  jordan : ∀ E : V → V → Prop, (∀ {u v}, E u v → E v u) → (∀ {u v}, E u v → adj u v) →
    (∀ v, Even (verts.filter (fun u => E v u)).card) →
    ∃ s : V → V → Bool, (∀ {u v}, adj u v → s v (rot v u) = s u v) ∧
      (∀ {u v}, adj u v → (s u v ≠ s v u ↔ E u v))

 
def UsesEdge {V : Type*} (l : List V) (a b : V) : Prop := [a, b] <:+: l ∨ [b, a] <:+: l

 
def CycleUsesEdge {V : Type*} (l : List V) (a b : V) : Prop :=
  UsesEdge l a b ∨ (l.head? = some a ∧ l.getLast? = some b) ∨ (l.head? = some b ∧ l.getLast? = some a)

namespace PGraph

variable {V : Type*} (P : PGraph V)

lemma adj_mem' {u v : V} (h : P.adj u v) : v ∈ P.verts := P.adj_mem (P.adj_symm h)

lemma adj_ne {u v : V} (h : P.adj u v) : u ≠ v := fun e => P.adj_irrefl u (e ▸ h)

lemma rot_iterate_adj {v u : V} (h : P.adj v u) (n : ℕ) : P.adj v ((P.rot v)^[n] u) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply']; exact P.rot_adj ih

 
lemma rot_period {v u : V} (h : P.adj v u) : ∃ n, 0 < n ∧ (P.rot v)^[n] u = u := by
  obtain ⟨m, hm⟩ := P.rot_orbit (P.rot_adj h) h
  exact ⟨m + 1, Nat.succ_pos _, by rw [Function.iterate_succ_apply]; exact hm⟩

lemma rot_iterate_inj {v u w : V} (hu : P.adj v u) (hw : P.adj v w) (n : ℕ)
    (h : (P.rot v)^[n] u = (P.rot v)^[n] w) : u = w := by
  induction n generalizing u w with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact P.rot_inj hu hw (ih (P.rot_adj hu) (P.rot_adj hw) h)

 

 
def adjIn (A : Set V) (a b : V) : Prop := P.adj a b ∧ a ∈ A ∧ b ∈ A

 
def ReachIn (A : Set V) : V → V → Prop := Relation.ReflTransGen (P.adjIn A)

 
noncomputable def comp (S : Finset V) (u : V) : Finset V :=
  (P.verts \ S).filter (fun w => P.ReachIn (↑(P.verts \ S)) u w)

 
noncomputable def att (S : Finset V) (u : V) : Finset V :=
  S.filter (fun p => ∃ w ∈ P.comp S u, P.adj w p)

 
def IsTutte (S : Finset V) : Prop := ∀ u ∈ P.verts \ S, (P.att S u).card ≤ 3

 
def Controls (S : Finset V) (X : Set V) : Prop :=
  ∀ u ∈ P.verts \ S, (∃ w ∈ P.comp S u, w ∈ X) → (P.att S u).card ≤ 2

 
def IsPath (l : List V) : Prop :=
  l ≠ [] ∧ l.IsChain P.adj ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ P.verts

 
def IsPathFT (l : List V) (x y : V) : Prop :=
  P.IsPath l ∧ l.head? = some x ∧ l.getLast? = some y

 
def IsCycle (l : List V) : Prop :=
  P.IsPath l ∧ 3 ≤ l.length ∧ ∃ a b, l.head? = some a ∧ l.getLast? = some b ∧ P.adj b a

 

 
def dartSeq (u v : V) : ℕ → V × V
  | 0 => (u, v)
  | n + 1 => ((dartSeq u v n).2, P.rot (dartSeq u v n).2 (dartSeq u v n).1)

 
def faceSeq (u v : V) (n : ℕ) : V := (P.dartSeq u v n).1

 
def OnFace (u v x : V) : Prop := ∃ n, P.faceSeq u v n = x

 
def DartOnFace (u v a b : V) : Prop := ∃ n, P.dartSeq u v n = (a, b)

 

 
structure SubData where
  W : Finset V
  K : V → V → Prop
  K_symm : ∀ {u v}, K u v → K v u
  K_adj : ∀ {u v}, K u v → P.adj u v
  K_mem : ∀ {u v}, K u v → u ∈ W
  W_sub : W ⊆ P.verts

 
noncomputable def subRot (K : V → V → Prop) (v u : V) : V :=
  if h : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) then (P.rot v)^[Nat.find h] u else u

section subRot

variable {P} {K : V → V → Prop} (hK : ∀ {u v}, K u v → P.adj u v)
include hK

lemma subRot_exists {v u : V} (h : K v u) : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) := by
  obtain ⟨n, hn, hnu⟩ := P.rot_period (hK h)
  exact ⟨n, hn, by rwa [hnu]⟩

lemma subRot_eq {v u : V} (h : K v u) :
    P.subRot K v u = (P.rot v)^[Nat.find (subRot_exists hK h)] u := by
  unfold subRot; rw [dif_pos (subRot_exists hK h)]

lemma subRot_K {v u : V} (h : K v u) : K v (P.subRot K v u) := by
  rw [subRot_eq hK h]; exact (Nat.find_spec (subRot_exists hK h)).2

lemma subRot_inj {v u w : V} (hu : K v u) (hw : K v w) (h : P.subRot K v u = P.subRot K v w) :
    u = w := by
  rw [subRot_eq hK hu, subRot_eq hK hw] at h
  set a := Nat.find (subRot_exists hK hu) with ha
  set b := Nat.find (subRot_exists hK hw) with hb
  have ha0 : 0 < a := (Nat.find_spec (subRot_exists hK hu)).1
  have hb0 : 0 < b := (Nat.find_spec (subRot_exists hK hw)).1
  
  have key : ∀ {u w : V} (hu : K v u) (hw : K v w) (a b : ℕ), 0 < a →
      (∀ m, m < b → ¬ (0 < m ∧ K v ((P.rot v)^[m] w))) → a ≤ b →
      (P.rot v)^[a] u = (P.rot v)^[b] w → u = w := by
    intro u w hu hw a b ha0 hbmin hab h
    have h' : (P.rot v)^[a] u = (P.rot v)^[a] ((P.rot v)^[b - a] w) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab]; exact h
    have hu' := P.rot_iterate_inj (hK hu) (P.rot_iterate_adj (hK hw) _) a h'
    by_cases hba : b - a = 0
    · rw [hba] at hu'; simpa using hu'
    · exfalso
      exact hbmin (b - a) (by omega) ⟨by omega, hu' ▸ hu⟩
  rcases le_total a b with hab | hab
  · exact key hu hw a b ha0 (fun m hm => Nat.find_min (subRot_exists hK hw) hm) hab h
  · exact (key hw hu b a hb0 (fun m hm => Nat.find_min (subRot_exists hK hu) hm) hab h.symm).symm

lemma subRot_orbit {v u w : V} (hu : K v u) (hw : K v w) :
    ∃ n, (P.subRot K v)^[n] u = w := by
  obtain ⟨m, hm⟩ := P.rot_orbit (hK hu) (hK hw)
  induction m using Nat.strong_induction_on generalizing u with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exact ⟨0, by simpa [h0] using hm⟩
    · have hk : Nat.find (subRot_exists hK hu) ≤ m :=
        Nat.find_min' (subRot_exists hK hu) ⟨hpos, hm ▸ hw⟩
      have hk0 : 0 < Nat.find (subRot_exists hK hu) := (Nat.find_spec (subRot_exists hK hu)).1
      have h2 : (P.rot v)^[m - Nat.find (subRot_exists hK hu)] (P.subRot K v u) = w := by
        rw [subRot_eq hK hu, ← Function.iterate_add_apply, Nat.sub_add_cancel hk]; exact hm
      obtain ⟨n, hn⟩ := ih _ (by omega) (subRot_K hK hu) h2
      exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩

 
lemma subRot_side (E : V → V → Prop) (hE : ∀ {u v}, E u v → K u v) (s : V → V → Bool)
    (hface : ∀ {u v}, P.adj u v → s v (P.rot v u) = s u v)
    (hflip : ∀ {u v}, P.adj u v → (s u v ≠ s v u ↔ E u v)) {u v : V} (huv : K u v)
    (hvu : K v u) : s v (P.subRot K v u) = s u v := by
  rw [subRot_eq hK hvu]
  have key : ∀ j, 0 < j → j ≤ Nat.find (subRot_exists hK hvu) →
      s v ((P.rot v)^[j] u) = s u v := by
    intro j hj0 hjk
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0; simpa using hface (hK huv)
      · have hjlt : j < Nat.find (subRot_exists hK hvu) := by omega
        have hnot := Nat.find_min (subRot_exists hK hvu) hjlt
        have hw : P.adj v ((P.rot v)^[j] u) := P.rot_iterate_adj (hK hvu) j
        have hnE : ¬ E v ((P.rot v)^[j] u) := fun he => hnot ⟨hpos, hE he⟩
        have hsym : s v ((P.rot v)^[j] u) = s ((P.rot v)^[j] u) v := by
          by_contra hne; exact hnE ((hflip hw).1 hne)
        rw [Function.iterate_succ_apply', hface (P.adj_symm hw), ← hsym]
        exact ih hpos (by omega)
  exact key _ (Nat.find_spec (subRot_exists hK hvu)).1 le_rfl

end subRot

 
noncomputable def restrict (D : P.SubData) : PGraph V where
  verts := D.W
  adj := D.K
  adj_symm := D.K_symm
  adj_irrefl v h := P.adj_irrefl v (D.K_adj h)
  adj_mem := D.K_mem
  rot := P.subRot D.K
  rot_adj := fun h => subRot_K D.K_adj h
  rot_inj := fun hu hw h => subRot_inj D.K_adj hu hw h
  rot_orbit := fun hu hw => subRot_orbit D.K_adj hu hw
  jordan := by
    intro E hEs hEK hEv
    have hEadj : ∀ {u v}, E u v → P.adj u v := fun h => D.K_adj (hEK h)
    have hev : ∀ v, Even (P.verts.filter (fun u => E v u)).card := by
      intro v
      have : P.verts.filter (fun u => E v u) = D.W.filter (fun u => E v u) := by
        ext u; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨-, h⟩; exact ⟨D.K_mem (D.K_symm (hEK h)), h⟩
        · rintro ⟨-, h⟩; exact ⟨P.adj_mem' (hEadj h), h⟩
      rw [this]; exact hEv v
    obtain ⟨s, hface, hflip⟩ := P.jordan E hEs hEadj hev
    exact ⟨s, fun h => subRot_side D.K_adj E hEK s hface hflip h (D.K_symm h),
      fun h => hflip (D.K_adj h)⟩

@[simp] lemma restrict_verts (D : P.SubData) : (P.restrict D).verts = D.W := rfl
@[simp] lemma restrict_adj (D : P.SubData) : (P.restrict D).adj = D.K := rfl
@[simp] lemma restrict_rot (D : P.SubData) : (P.restrict D).rot = P.subRot D.K := rfl

 
noncomputable def deleteVerts (Z : Finset V) : PGraph V := P.restrict
  { W := P.verts \ Z
    K := fun u v => P.adj u v ∧ u ∉ Z ∧ v ∉ Z
    K_symm := fun ⟨h, hu, hv⟩ => ⟨P.adj_symm h, hv, hu⟩
    K_adj := fun h => h.1
    K_mem := fun ⟨h, hu, _⟩ => Finset.mem_sdiff.2 ⟨P.adj_mem h, hu⟩
    W_sub := Finset.sdiff_subset }

 
noncomputable def deleteEdge (a b : V) : PGraph V := P.restrict
  { W := P.verts
    K := fun u v => P.adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))
    K_symm := fun ⟨h, hn⟩ => ⟨P.adj_symm h, fun h' => hn (by tauto)⟩
    K_adj := fun h => h.1
    K_mem := fun h => P.adj_mem h.1
    W_sub := subset_rfl }

 

 
noncomputable def rotInv (v u : V) : V :=
  if h : ∃ w, P.adj v w ∧ P.rot v w = u then Classical.choose h else u

lemma rotInv_spec {v u : V} (h : P.adj v u) : P.adj v (P.rotInv v u) ∧ P.rot v (P.rotInv v u) = u := by
  have hex : ∃ w, P.adj v w ∧ P.rot v w = u := by
    obtain ⟨n, hn, hnu⟩ := P.rot_period h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨(P.rot v)^[m] u, P.rot_iterate_adj h m, by rw [← Function.iterate_succ_apply' (P.rot v) m u]; exact hnu⟩
  unfold rotInv; rw [dif_pos hex]; exact Classical.choose_spec hex

lemma rot_rotInv {v u : V} (h : P.adj v u) : P.rot v (P.rotInv v u) = u := (P.rotInv_spec h).2

lemma rotInv_rot {v u : V} (h : P.adj v u) : P.rotInv v (P.rot v u) = u :=
  P.rot_inj (P.rotInv_spec (P.rot_adj h)).1 h (P.rot_rotInv (P.rot_adj h))

lemma rotInv_adj {v u : V} (h : P.adj v u) : P.adj v (P.rotInv v u) := (P.rotInv_spec h).1

 

 
def Connected : Prop := ∀ u ∈ P.verts, ∀ v ∈ P.verts, P.ReachIn ↑P.verts u v

 
def TwoConnected : Prop :=
  3 ≤ P.verts.card ∧ P.Connected ∧ ∀ z ∈ P.verts, (P.deleteVerts {z}).Connected

 
def IsFaceCycle (u v : V) (n : ℕ) : Prop :=
  P.adj u v ∧ 3 ≤ n ∧ P.dartSeq u v n = (u, v) ∧
    ∀ i j, i < n → j < n → P.faceSeq u v i = P.faceSeq u v j → i = j

 
def faceSeg (u0 v0 : V) (i j : ℕ) : Set V := {w | ∃ t, i ≤ t ∧ t ≤ j ∧ P.faceSeq u0 v0 t = w}

 
def SegInj (u0 v0 : V) (i j : ℕ) : Prop :=
  ∀ s t, i ≤ s → s ≤ j → i ≤ t → t ≤ j → P.faceSeq u0 v0 s = P.faceSeq u0 v0 t → s = t

end PGraph

end GNW
end Source_PlanarBasic
