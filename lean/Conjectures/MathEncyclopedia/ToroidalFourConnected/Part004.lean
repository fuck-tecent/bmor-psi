import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part000

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_EmbeddingGlue
open Equiv Function

namespace GNW

 
lemma Perm.sameCycle_of_sameCycle_of_apply {α : Type*} {f τ : Perm α}
    (h : ∀ x, f.SameCycle (τ x) x) {d e : α} (hde : τ.SameCycle d e) : f.SameCycle d e := by
  obtain ⟨n, rfl⟩ := hde
  suffices key : ∀ n : ℤ, f.SameCycle ((τ ^ n) d) d from (key n).symm
  intro n
  induction n using Int.induction_on with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
    exact (h _).trans ih
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply]
    have := h (τ⁻¹ ((τ ^ (-(n : ℤ))) d))
    rw [show τ (τ⁻¹ ((τ ^ (-(n : ℤ))) d)) = (τ ^ (-(n : ℤ))) d by simp] at this
    exact this.symm.trans ih

namespace CMap

variable {D : Type*} [DecidableEq D] (M : CMap D)

 
def PairsAtVertices (cs : List (D × D)) : Prop := ∀ p ∈ cs, M.σ.SameCycle p.1 p.2

lemma prod_swap_sameCycle (cs : List (D × D)) (h : M.PairsAtVertices cs) (d : D) :
    M.σ.SameCycle ((cs.map fun p => swap p.1 p.2).prod d) d := by
  induction cs generalizing d with
  | nil => exact Perm.SameCycle.refl _ _
  | cons p cs ih =>
    have hp : M.σ.SameCycle p.1 p.2 := h p (by simp)
    have hcs : M.PairsAtVertices cs := fun q hq => h q (by simp [hq])
    simp only [List.map_cons, List.prod_cons, Perm.mul_apply]
    have h1 := ih hcs d
    set x := (cs.map fun p => swap p.1 p.2).prod d
    have h2 : M.σ.SameCycle (swap p.1 p.2 x) x := by
      by_cases hx1 : x = p.1
      · rw [hx1, swap_apply_left]; exact hp.symm
      by_cases hx2 : x = p.2
      · rw [hx2, swap_apply_right]; exact hp
      rw [swap_apply_of_ne_of_ne hx1 hx2]
    exact h2.trans h1

 
lemma splitCorners_σ_sameCycle (cs : List (D × D)) (h : M.PairsAtVertices cs) (d : D) :
    M.σ.SameCycle ((M.splitCorners cs).σ d) d := by
  show M.σ.SameCycle (M.σ ((cs.map fun p => swap p.1 p.2).prod d)) d
  exact Perm.sameCycle_apply_left.2 (M.prod_swap_sameCycle cs h d)

 
lemma sameCycle_of_splitCorners (cs : List (D × D)) (h : M.PairsAtVertices cs) {d e : D}
    (hde : (M.splitCorners cs).σ.SameCycle d e) : M.σ.SameCycle d e :=
  Perm.sameCycle_of_sameCycle_of_apply (M.splitCorners_σ_sameCycle cs h) hde

 
def splitProj (cs : List (D × D)) (h : M.PairsAtVertices cs) :
    (M.splitCorners cs).Vertex → M.Vertex :=
  Quotient.lift M.vert (fun _ _ hde => (M.vert_eq_iff _ _).2 (M.sameCycle_of_splitCorners cs h hde))

@[simp] lemma splitProj_vert (cs : List (D × D)) (h : M.PairsAtVertices cs) (d : D) :
    M.splitProj cs h ((M.splitCorners cs).vert d) = M.vert d := rfl

@[simp] lemma splitProj_head (cs : List (D × D)) (h : M.PairsAtVertices cs) (d : D) :
    M.splitProj cs h ((M.splitCorners cs).head d) = M.head d := rfl

lemma splitProj_surjective (cs : List (D × D)) (h : M.PairsAtVertices cs) :
    Surjective (M.splitProj cs h) := by
  intro v
  obtain ⟨d, rfl⟩ := M.vert_surjective v
  exact ⟨_, M.splitProj_vert cs h d⟩

 
lemma Adj.splitProj {cs : List (D × D)} (h : M.PairsAtVertices cs)
    {u v : (M.splitCorners cs).Vertex} (huv : (M.splitCorners cs).Adj u v) :
    M.Adj (M.splitProj cs h u) (M.splitProj cs h v) := by
  obtain ⟨d, rfl, rfl⟩ := huv
  exact ⟨d, rfl, rfl⟩

 
lemma card_filter_vert_eq_sum [Fintype D] (cs : List (D × D)) (h : M.PairsAtVertices cs)
    (F : Finset D) (v : M.Vertex) :
    (F.filter fun d => M.vert d = v).card =
      ∑ u ∈ Finset.univ.filter (fun u => M.splitProj cs h u = v),
        (F.filter fun d => (M.splitCorners cs).vert d = u).card := by
  have H : ∀ d ∈ F.filter (fun d => M.vert d = v),
      (M.splitCorners cs).vert d ∈ Finset.univ.filter (fun u => M.splitProj cs h u = v) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rw [Finset.mem_filter, splitProj_vert]
    exact ⟨Finset.mem_univ _, hd.2⟩
  rw [Finset.card_eq_sum_card_fiberwise H]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_filter] at hu
  congr 1
  ext d
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hd, -⟩, h2⟩; exact ⟨hd, h2⟩
  · rintro ⟨hd, h2⟩
    refine ⟨⟨hd, ?_⟩, h2⟩
    rw [← hu.2, ← h2, splitProj_vert]

omit [DecidableEq D] in
 
lemma VFCurve.pairsAtVertices {n : ℕ} (S : M.VFCurve n) : M.PairsAtVertices S.pairs := by
  intro p hp
  simp only [VFCurve.pairs, List.mem_map, List.mem_finRange, true_and] at hp
  obtain ⟨i, rfl⟩ := hp
  exact S.same_vertex i

end CMap

end GNW
end Source_EmbeddingGlue

section Source_DiscBasic
open Equiv Function

namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

 
def degIn (F : Finset D) (v : M.Vertex) : ℕ := (F.filter fun d => M.vert d = v).card

 
def FReach (F : Finset D) : M.Vertex → M.Vertex → Prop :=
  Relation.ReflTransGen fun v w => ∃ d ∈ F, M.vert d = v ∧ M.head d = w

end CMap

 
structure Pairing (n : ℕ) where
  π : Fin n → Fin n
  invol : ∀ i, π (π i) = i

namespace Pairing

variable {n : ℕ} (P : Pairing n)

 
def NonCrossing : Prop := ∀ i j : Fin n, i < j → j < P.π i → P.π i < P.π j → False

 
def leaves : Finset (Fin n) :=
  Finset.univ.filter fun i => P.π i = i ∨ (P.π i).val = (i.val + 1) % n

end Pairing

 

structure Disc {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D) where
  x0 : D
  n : ℕ
  sphere : M.IsSphere
  deg_ω : (Finset.univ.filter fun d => M.vert d = M.vert x0).card = n
  head_ne : ∀ d, M.vert d = M.vert x0 → M.head d ≠ M.vert x0
  term_inj : ∀ i j : Fin n, M.head ((M.σ ^ (i : ℕ)) x0) = M.head ((M.σ ^ (j : ℕ)) x0) → i = j
   
  noLoop : ∀ d, M.head d ≠ M.vert d
   
  noMulti : ∀ d e, M.vert d = M.vert e → M.head d = M.head e → d = e

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

 
def ω : M.Vertex := M.vert K.x0

 
def tDart (i : Fin K.n) : D := (M.σ ^ (i : ℕ)) K.x0

 
def t (i : Fin K.n) : M.Vertex := M.head (K.tDart i)

 

structure IsLinkage (P : Pairing K.n) (F : Finset D) : Prop where
  α_mem : ∀ d ∈ F, M.α d ∈ F
  avoid : ∀ d ∈ F, M.vert d ≠ K.ω
  deg_le : ∀ v, M.degIn F v ≤ 2
  deg_t : ∀ i, M.degIn F (K.t i) = if P.π i = i then 0 else 1
  deg_ne_one : ∀ v, (∀ i, v ≠ K.t i) → M.degIn F v ≠ 1
  conn : ∀ i, M.FReach F (K.t i) (K.t (P.π i))
  noCycle : ∀ d ∈ F, ∃ i, M.FReach F (M.vert d) (K.t i)

 
def Sel (F : Finset D) (v : M.Vertex) : Prop := M.degIn F v ≠ 0 ∨ ∃ i, v = K.t i

 
def IsDiscDart (d : D) : Prop := M.vert d ≠ K.ω ∧ M.head d ≠ K.ω

 
def SameComp (F : Finset D) : M.Vertex → M.Vertex → Prop :=
  Relation.ReflTransGen fun v w => ∃ d, K.IsDiscDart d ∧ M.vert d = v ∧ M.head d = w ∧
    ¬ K.Sel F v ∧ ¬ K.Sel F w

 
def attach (F : Finset D) (v : M.Vertex) : Set M.Vertex :=
  {u | K.Sel F u ∧ ∃ w d, K.SameComp F v w ∧ K.IsDiscDart d ∧ M.vert d = w ∧ M.head d = u}

 
def IsTutte (F : Finset D) : Prop :=
  ∀ v, v ≠ K.ω → ¬ K.Sel F v → (K.attach F v).ncard ≤ 3

 
def Spans (F : Finset D) : Prop := ∀ v, v ≠ K.ω → K.Sel F v

end Disc

end GNW
end Source_DiscBasic

section Source_EmbeddingEuler
open Equiv Function

namespace GNW


section PermFacts

open Equiv.Perm

variable {X : Type*} [Fintype X] [DecidableEq X]

 

lemma numCycles_one : numCycles (1 : Perm X) = Fintype.card X := by
  unfold numCycles
  rw [← Nat.card_eq_fintype_card (α := X)]
  symm
  apply Nat.card_eq_of_bijective (Quotient.mk (SameCycle.setoid (1 : Perm X)))
  refine ⟨fun a b h => ?_, Quotient.mk_surjective⟩
  exact sameCycle_one.1 (Quotient.exact h)

lemma numCycles_le_card (f : Perm X) : numCycles f ≤ Fintype.card X := by
  unfold numCycles
  rw [← Nat.card_eq_fintype_card (α := X)]
  exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective

 
theorem sign_eq_neg_one_pow_add (f : Perm X) :
    Perm.sign f = (-1) ^ (Fintype.card X + numCycles f) := by
  induction f using Equiv.Perm.swap_induction_on' with
  | one =>
    rw [numCycles_one, ← two_mul, pow_mul]
    simp
  | mul_swap f x y hxy ih =>
    rw [Perm.sign_mul, Perm.sign_swap hxy, ih]
    by_cases h : f.SameCycle x y
    · rw [numCycles_mul_swap_of_sameCycle hxy h, ← add_assoc, pow_succ]
    · have h' := numCycles_mul_swap_of_not_sameCycle h
      rw [← h', ← add_assoc, pow_succ, mul_assoc]
      simp

 
theorem sign_eq_neg_one_pow (f : Perm X) :
    Perm.sign f = (-1) ^ (Fintype.card X - numCycles f) := by
  rw [sign_eq_neg_one_pow_add]
  have h := numCycles_le_card f
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card X = numCycles f + k := ⟨_, (Nat.add_sub_cancel' h).symm⟩
  rw [hk, Nat.add_sub_cancel_left, add_comm (numCycles f) k, add_assoc, ← two_mul, pow_add,
    pow_mul]
  simp

 
theorem two_mul_numCycles_of_involutive (f : Perm X) (hff : ∀ a, f (f a) = a)
    (hne : ∀ a, f a ≠ a) : 2 * numCycles f = Fintype.card X := by
  classical
  have hpow : ∀ (n : ℕ) (a : X), (f ^ n) a = a ∨ (f ^ n) a = f a := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      rw [pow_succ', mul_apply]
      rcases ih a with h | h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl (hff a)
  have hsc : ∀ a b : X, f.SameCycle b a ↔ b = a ∨ b = f a := by
    intro a b
    rw [sameCycle_iff_nat]
    constructor
    · rintro ⟨n, hn⟩
      rcases hpow n b with h | h
      · exact Or.inl (h ▸ hn)
      · right; rw [← hn, h, hff]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, by simp [hff]⟩
  have hfib : ∀ q : Quotient (SameCycle.setoid f),
      (Finset.univ.filter fun b => Quotient.mk (SameCycle.setoid f) b = q).card = 2 := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      have : (Finset.univ.filter fun b => Quotient.mk (SameCycle.setoid f) b =
          Quotient.mk (SameCycle.setoid f) a) = {a, f a} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [Quotient.eq]
        exact hsc a b
      rw [this, Finset.card_pair (hne a).symm]
  unfold numCycles
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := X),
    Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := Quotient.mk (SameCycle.setoid f)) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

 

 
def orbRel (f g : Perm X) : X → X → Prop := Relation.EqvGen (fun a b => b = f a ∨ b = g a)

lemma orbRel_equivalence (f g : Perm X) : Equivalence (orbRel f g) :=
  Relation.EqvGen.is_equivalence _

 
def orbSetoid (f g : Perm X) : Setoid X := ⟨orbRel f g, orbRel_equivalence f g⟩

 
noncomputable def numOrbits (f g : Perm X) : ℕ := Nat.card (Quotient (orbSetoid f g))

variable {f g : Perm X}

lemma orbRel_left (a : X) : orbRel f g a (f a) := Relation.EqvGen.rel _ _ (Or.inl rfl)
lemma orbRel_right (a : X) : orbRel f g a (g a) := Relation.EqvGen.rel _ _ (Or.inr rfl)

 
lemma eqvGen_le {r : X → X → Prop} {S : X → X → Prop} (hS : Equivalence S)
    (h : ∀ a b, r a b → S a b) {a b : X} (hab : Relation.EqvGen r a b) : S a b := by
  induction hab with
  | rel a b hr => exact h a b hr
  | refl a => exact hS.refl a
  | symm a b _ ih => exact hS.symm ih
  | trans a b c _ _ ih1 ih2 => exact hS.trans ih1 ih2

 
lemma orbRel_of_sameCycle {h : Perm X} (hstep : ∀ c, orbRel f g c (h c)) {a b : X}
    (hab : h.SameCycle a b) : orbRel f g a b := by
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 hab
  clear hab
  induction n with
  | zero => exact (orbRel_equivalence f g).refl a
  | succ n ih =>
    rw [pow_succ', mul_apply]
    exact (orbRel_equivalence f g).trans ih (hstep _)

lemma orbRel_of_sameCycle_mul {a b : X} (hab : (f * g).SameCycle a b) : orbRel f g a b :=
  orbRel_of_sameCycle (fun c => (orbRel_equivalence f g).trans (orbRel_right c)
    (orbRel_left (g c))) hab

lemma orbRel_of_sameCycle_right {a b : X} (hab : g.SameCycle a b) : orbRel f g a b :=
  orbRel_of_sameCycle orbRel_right hab

 
lemma numCycles_le_numOrbits_one (f : Perm X) : numCycles f ≤ numOrbits f 1 := by
  unfold numCycles numOrbits
  have hle : ∀ a b, orbRel f 1 a b → f.SameCycle a b := fun a b hab =>
    eqvGen_le (sameCycle_equivalence f) (fun a b h => by
      rcases h with h | h
      · rw [h]; exact (SameCycle.refl f a).apply_right
      · rw [h, Perm.one_apply]) hab
  exact Nat.card_le_card_of_surjective
    (Quotient.map' id (fun a b h => hle a b h) : Quotient (orbSetoid f 1) → _)
    (fun q => by
      induction q using Quotient.inductionOn with
      | h a => exact ⟨Quotient.mk _ a, rfl⟩)

 

section Step

 


variable {x y : X}

lemma orbRel_swap_step (hxy : g.SameCycle x y) :
    ∀ a b, orbRel f (g * swap x y) a b → orbRel f g a b := by
  intro a b hab
  have hR := orbRel_equivalence f g
  have hRxy : orbRel f g x y := orbRel_of_sameCycle_right hxy
  have hsw : ∀ c, orbRel f g c (swap x y c) := by
    intro c
    rcases eq_or_ne c x with rfl | hcx
    · rw [swap_apply_left]; exact hRxy
    rcases eq_or_ne c y with rfl | hcy
    · rw [swap_apply_right]; exact hR.symm hRxy
    rw [swap_apply_of_ne_of_ne hcx hcy]; exact hR.refl c
  refine eqvGen_le hR (fun c d hcd => ?_) hab
  rcases hcd with rfl | rfl
  · exact orbRel_left c
  · rw [mul_apply]; exact hR.trans (hsw c) (orbRel_right _)

 
lemma orbRel_le_merge (z w : X) (hzw : orbRel f g z w) :
    orbRel f (g * swap x y) z w ∨
      ((orbRel f (g * swap x y) z x ∨ orbRel f (g * swap x y) z y) ∧
        (orbRel f (g * swap x y) w x ∨ orbRel f (g * swap x y) w y)) := by
  set S := orbRel f (g * swap x y) with hSdef
  have hS : Equivalence S := orbRel_equivalence f _
  let T : X → X → Prop := fun z w => S z w ∨ ((S z x ∨ S z y) ∧ (S w x ∨ S w y))
  have hT : Equivalence T := by
    refine ⟨fun a => Or.inl (hS.refl a), ?_, ?_⟩
    · rintro a b (h | ⟨h1, h2⟩)
      · exact Or.inl (hS.symm h)
      · exact Or.inr ⟨h2, h1⟩
    · rintro a b c (h | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩)
      · exact Or.inl (hS.trans h h')
      · refine Or.inr ⟨?_, h2'⟩
        rcases h1' with h1' | h1'
        · exact Or.inl (hS.trans h h1')
        · exact Or.inr (hS.trans h h1')
      · refine Or.inr ⟨h1, ?_⟩
        rcases h2 with h2 | h2
        · exact Or.inl (hS.trans (hS.symm h') h2)
        · exact Or.inr (hS.trans (hS.symm h') h2)
      · exact Or.inr ⟨h1, h2'⟩
  refine eqvGen_le hT (fun c d hcd => ?_) hzw
  rcases hcd with rfl | rfl
  · exact Or.inl (orbRel_left c)
  · 
    have hg : g c = (g * swap x y) (swap x y c) := by simp
    rcases eq_or_ne c x with rfl | hcx
    · right
      refine ⟨Or.inl (hS.refl _), Or.inr ?_⟩
      rw [hg, swap_apply_left]
      exact hS.symm (orbRel_right _)
    rcases eq_or_ne c y with rfl | hcy
    · right
      refine ⟨Or.inr (hS.refl _), Or.inl ?_⟩
      rw [hg, swap_apply_right]
      exact hS.symm (orbRel_right _)
    left
    rw [hg, swap_apply_of_ne_of_ne hcx hcy]
    exact orbRel_right c

 
lemma numOrbits_eq_of_orbRel (hxy : g.SameCycle x y) (hS : orbRel f (g * swap x y) x y) :
    numOrbits f g = numOrbits f (g * swap x y) := by
  have heq : orbSetoid f g = orbSetoid f (g * swap x y) := by
    have hS' := orbRel_equivalence f (g * swap x y)
    ext a b
    show orbRel f g a b ↔ orbRel f (g * swap x y) a b
    constructor
    · intro h
      rcases orbRel_le_merge a b h with h | ⟨h1, h2⟩
      · exact h
      · have ha : orbRel f (g * swap x y) a x := by
          rcases h1 with h1 | h1
          · exact h1
          · exact hS'.trans h1 (hS'.symm hS)
        have hb : orbRel f (g * swap x y) b x := by
          rcases h2 with h2 | h2
          · exact h2
          · exact hS'.trans h2 (hS'.symm hS)
        exact hS'.trans ha (hS'.symm hb)
    · exact orbRel_swap_step hxy a b
  unfold numOrbits
  rw [heq]

 
lemma numOrbits_add_one_of_not_orbRel (hxy : g.SameCycle x y)
    (hS : ¬ orbRel f (g * swap x y) x y) :
    numOrbits f g + 1 = numOrbits f (g * swap x y) := by
  classical
  set S := orbRel f (g * swap x y) with hSdef
  have hSe : Equivalence S := orbRel_equivalence f _
  have hRe : Equivalence (orbRel f g) := orbRel_equivalence f g
  have hRxy : orbRel f g x y := orbRel_of_sameCycle_right hxy
  have hSR : ∀ a b, S a b → orbRel f g a b := orbRel_swap_step hxy
  unfold numOrbits
  rw [show orbSetoid f g = ⟨orbRel f g, hRe⟩ from rfl,
    show orbSetoid f (g * swap x y) = ⟨S, hSe⟩ from rfl,
    natCard_quotient hRe, natCard_quotient hSe, card_classes hRe x y, card_classes hSe x y]
  simp only [hRxy, hS, ↓reduceIte]
  have hav : ∀ z, (¬ orbRel f g z x ∧ ¬ orbRel f g z y) ↔ (¬ S z x ∧ ¬ S z y) := by
    intro z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (hSR _ _ h), fun h => h2 (hSR _ _ h)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases orbRel_le_merge z x h with h | ⟨h', -⟩
        · exact h1 h
        · rcases h' with h' | h'
          · exact h1 h'
          · exact h2 h'
      · rcases orbRel_le_merge z y h with h | ⟨h', -⟩
        · exact h2 h
        · rcases h' with h' | h'
          · exact h1 h'
          · exact h2 h'
  have hcls : ∀ z, ¬ orbRel f g z x → ¬ orbRel f g z y → ∀ w, orbRel f g z w ↔ S z w := by
    intro z h1 h2 w
    constructor
    · intro h
      rcases orbRel_le_merge z w h with h | ⟨h', -⟩
      · exact h
      · rcases h' with h' | h'
        · exact absurd (hSR _ _ h') h1
        · exact absurd (hSR _ _ h') h2
    · exact hSR z w
  rw [avoidClasses_congr x y hav hcls]

end Step

 
theorem numCycles_add_le (f g : Perm X) :
    numCycles f + numCycles g + numCycles (f * g) ≤ Fintype.card X + 2 * numOrbits f g := by
  induction hm : Fintype.card X - numCycles g using Nat.strong_induction_on generalizing g with
  | _ m ih =>
    by_cases hg : g = 1
    · subst hg
      rw [numCycles_one, mul_one]
      have := numCycles_le_numOrbits_one f
      omega
    obtain ⟨x, hx⟩ : ∃ x, g x ≠ x := by
      by_contra h
      exact hg (Perm.ext fun a => by
        by_contra ha
        exact h ⟨a, ha⟩)
    set y := g x with hy
    have hxy : x ≠ y := fun h => hx h.symm
    have hsc : g.SameCycle x y := ⟨1, by simp [hy]⟩
    have hc' : numCycles (g * swap x y) = numCycles g + 1 :=
      numCycles_mul_swap_of_sameCycle hxy hsc
    have hcard := numCycles_le_card (g * swap x y)
    have ih' := ih (Fintype.card X - numCycles (g * swap x y)) (by omega) (g * swap x y) rfl
    have hfg : f * g = f * (g * swap x y) * swap x y := by
      rw [mul_assoc, mul_assoc, swap_mul_self, mul_one]
    by_cases hS : orbRel f (g * swap x y) x y
    · have hk := numOrbits_eq_of_orbRel (f := f) hsc hS
      have hfc : numCycles (f * g) ≤ numCycles (f * (g * swap x y)) + 1 := by
        rw [hfg]
        by_cases h : (f * (g * swap x y)).SameCycle x y
        · rw [numCycles_mul_swap_of_sameCycle hxy h]
        · have := numCycles_mul_swap_of_not_sameCycle h
          omega
      omega
    · have hk := numOrbits_add_one_of_not_orbRel (f := f) hsc hS
      have hnot : ¬ (f * (g * swap x y)).SameCycle x y := fun h => hS (orbRel_of_sameCycle_mul h)
      have hfc : numCycles (f * g) + 1 = numCycles (f * (g * swap x y)) := by
        rw [hfg]; exact numCycles_mul_swap_of_not_sameCycle hnot
      omega

end PermFacts

 

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

lemma numV_eq : M.numV = numCycles M.σ := rfl
lemma numE_eq : M.numE = numCycles M.α := rfl
lemma numF_eq : M.numF = numCycles M.φ := rfl

 
theorem two_mul_numE : 2 * M.numE = Fintype.card D :=
  two_mul_numCycles_of_involutive M.α M.α_α M.α_ne

 
theorem even_euler : Even M.euler := by
  have hs : Perm.sign M.φ = Perm.sign M.σ * Perm.sign M.α := Perm.sign_mul _ _
  rw [sign_eq_neg_one_pow_add, sign_eq_neg_one_pow_add, sign_eq_neg_one_pow_add, ← pow_add,
    ← M.numV_eq, ← M.numE_eq, ← M.numF_eq, ← M.two_mul_numE] at hs
  have hs' := congrArg (fun u : ℤˣ => (u : ℤ)) hs
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hs'
  have hab : Even (2 * M.numE + M.numF) ↔
      Even (2 * M.numE + M.numV + (2 * M.numE + M.numE)) := by
    rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite] at hs'
    split_ifs at hs' with h1 h2 h2 <;> tauto
  clear hs hs'
  unfold euler
  simp only [Int.even_add, Int.even_sub, Int.even_coe_nat, Nat.even_add] at hab ⊢
  have h2 : Even (2 * M.numE) := even_two_mul _
  tauto

 
noncomputable def numComponents : ℕ := numOrbits M.σ M.α

 
def step (M : CMap D) (x y : D) : Prop := y = M.σ x ∨ y = M.α x

lemma reflTransGen_pow (f : Perm D) (hf : ∀ a, M.step a (f a)) (a : D) (n : ℕ) :
    Relation.ReflTransGen M.step a ((f ^ n) a) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.tail (hf _)

lemma reflTransGen_symm_step {a b : D} (h : M.step a b) : Relation.ReflTransGen M.step b a := by
  have key : ∀ f : Perm D, (∀ c, M.step c (f c)) → ∀ c, Relation.ReflTransGen M.step (f c) c := by
    intro f hf c
    have hpos := orderOf_pos f
    have hpow := M.reflTransGen_pow f hf (f c) (orderOf f - 1)
    rwa [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one] at hpow
  rcases h with rfl | rfl
  · exact key M.σ (fun c => Or.inl rfl) a
  · exact key M.α (fun c => Or.inr rfl) a

lemma reflTransGen_symm {a b : D} (h : Relation.ReflTransGen M.step a b) :
    Relation.ReflTransGen M.step b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcd ih => exact (M.reflTransGen_symm_step hcd).trans ih

lemma eqvGen_iff_reflTransGen (a b : D) :
    Relation.EqvGen M.step a b ↔ Relation.ReflTransGen M.step a b := by
  constructor
  · intro h
    induction h with
    | rel a b h => exact Relation.ReflTransGen.single h
    | refl a => exact Relation.ReflTransGen.refl
    | symm a b _ ih => exact M.reflTransGen_symm ih
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hcd ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hcd)

lemma orbRel_eq_eqvGen : orbRel M.σ M.α = Relation.EqvGen M.step := rfl

theorem connected_iff_numComponents_le_one : M.Connected ↔ M.numComponents ≤ 1 := by
  unfold numComponents numOrbits
  rw [Finite.card_le_one_iff_subsingleton]
  constructor
  · intro h
    constructor
    intro p q
    induction p using Quotient.inductionOn with
    | h a =>
      induction q using Quotient.inductionOn with
      | h b =>
        apply Quotient.sound
        show orbRel M.σ M.α a b
        rw [orbRel_eq_eqvGen, eqvGen_iff_reflTransGen]
        exact h a b
  · intro h a b
    have := Subsingleton.elim (Quotient.mk (orbSetoid M.σ M.α) a) (Quotient.mk _ b)
    have hab : orbRel M.σ M.α a b := Quotient.exact this
    rw [orbRel_eq_eqvGen, eqvGen_iff_reflTransGen] at hab
    exact hab

theorem connected_iff_numComponents_eq_one [Nonempty D] :
    M.Connected ↔ M.numComponents = 1 := by
  rw [connected_iff_numComponents_le_one]
  have : 0 < M.numComponents := by
    unfold numComponents numOrbits
    have : Nonempty (Quotient (orbSetoid M.σ M.α)) :=
      Nonempty.map (Quotient.mk _) inferInstance
    exact Nat.card_pos
  omega

 
theorem euler_le_two_mul_numComponents : M.euler ≤ 2 * M.numComponents := by
  have h := numCycles_add_le M.σ M.α
  have h2 := M.two_mul_numE
  rw [← M.numV_eq, ← M.numE_eq, show M.σ * M.α = M.φ from rfl, ← M.numF_eq] at h
  unfold euler numComponents
  omega

theorem Connected.euler_le_two {M : CMap D} (h : M.Connected) : M.euler ≤ 2 := by
  have h1 := (M.connected_iff_numComponents_le_one).1 h
  have h2 := M.euler_le_two_mul_numComponents
  omega

theorem Connected.euler_eq_two_or_le_zero {M : CMap D} (h : M.Connected) :
    M.euler = 2 ∨ M.euler ≤ 0 := by
  have h1 := h.euler_le_two
  obtain ⟨k, hk⟩ := M.even_euler
  omega

end CMap

end GNW
end Source_EmbeddingEuler
