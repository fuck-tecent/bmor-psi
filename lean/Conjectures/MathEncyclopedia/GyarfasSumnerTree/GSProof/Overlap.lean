import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Records

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Overlap
open Records Positions
open scoped Classical
noncomputable section
variable {g : Graph} {r h n K B E σ k d : ℕ} {p : Blocks g r} {X : Set g.V}
  {A : Type} {w : ℕ → ℕ} {F : Graph → Prop}

def heavy (q : Proxy p) (C : Finset g.V) (i : Fin r) (S : Set p.B) (t : ℕ) :=
  {x | x ∈ C ∧ t < q.ν (S ∩ p.slice i x)}

theorem heavyMono (q : Proxy p) (C : Finset g.V) (i : Fin r)
    {S T : Set p.B} (sub : S ⊆ T) {t u : ℕ} (le : t ≤ u) :
    heavy q C i S u ⊆ heavy q C i T t := fun _ hx =>
  ⟨hx.1,lt_of_le_of_lt le (lt_of_lt_of_le hx.2
    (q.mono (Set.inter_subset_inter sub (Set.Subset.refl _))))⟩

variable (q : Proxy p) (C : Finset g.V) (J : g.V → Finset A) (i : Fin r)

theorem existsSmall (S : Set p.B) : ∃ t, mat J (heavy q C i S t) ≤ t := by
  refine ⟨q.ν S,(matCard _ _).trans ?_⟩
  have he : heavy q C i S (q.ν S) = ∅ := Set.eq_empty_of_forall_notMem fun _ h =>
    h.2.not_ge (q.mono Set.inter_subset_left)
  simp [he]

def score (S : Set p.B) := Nat.find (existsSmall q C J i S)

theorem score_le (S : Set p.B) (t : ℕ) :
    score q C J i S ≤ t ↔ mat J (heavy q C i S t) ≤ t := by
  refine ⟨fun h => ?_,Nat.find_min' (existsSmall q C J i S)⟩
  exact (matMono J (heavyMono q C i (Set.Subset.refl _) h)).trans
    ((Nat.find_spec (existsSmall q C J i S)).trans h)

theorem score_dom (S : Set p.B) : score q C J i S ≤ q.ν S := by
  rw [score_le]
  have he : heavy q C i S (q.ν S) = ∅ := Set.eq_empty_of_forall_notMem fun _ h =>
    h.2.not_ge (q.mono Set.inter_subset_left)
  exact (matCard _ _).trans (by simp [he])

def next (q : Proxy p) (C : Finset g.V) (J : g.V → Finset A) (i : Fin r) : Proxy p where
  ν := score q C J i
  mono := by
    intro S T sub
    rw [score_le]
    exact (matMono _ (heavyMono _ _ _ sub le_rfl)).trans ((score_le _ _ _ _ T _).mp le_rfl)
  dom := fun S => (score_dom _ _ _ _ _).trans (q.dom S)
  add := by
    intro S T
    rw [score_le]
    have hs := (score_le q C J i S _).mp le_rfl
    have ht := (score_le q C J i T _).mp le_rfl
    refine le_trans (matMono J ?_) ((matSub J _ _).trans (Nat.add_le_add hs ht))
    rintro x ⟨hx,gt⟩
    rw [Set.union_inter_distrib_right] at gt
    have := q.add (S ∩ p.slice i x) (T ∩ p.slice i x)
    exact or_iff_not_imp_left.mpr fun hh => ⟨hx, by
      have low := le_of_not_gt fun h => hh ⟨hx,h⟩
      omega⟩

theorem options (S : Set p.B) (t : ℕ) : t < (next q C J i).ν S ↔
    ∃ D : Finset g.V, t < D.card ∧ Separated J D ∧
      ∀ x ∈ D, x ∈ C ∧ t < q.ν (S ∩ p.slice i x) := by
  change t < score q C J i S ↔ _
  rw [← not_le,score_le,not_le]
  constructor
  · intro gt
    obtain ⟨D,hd,e⟩ := matWitness J (heavy q C i S t)
    exact ⟨D,e.symm ▸ gt,hd.2,fun _ hx => hd.1 hx⟩
  · rintro ⟨D,gt,sep,sub⟩
    exact gt.trans_le (matBound J ⟨fun _ hx => sub _ hx,sep⟩)

def Witness (q : Proxy p) (w : ℕ → ℕ) :=
  ∀ t S, t < q.ν S → ∃ Z ⊆ S, Set.ncard Z ≤ w t ∧ t < q.ν Z

theorem supportWitness (hw : Witness q w) :
    Witness (next q C J i) (fun t => (t+1)*w t) := by
  intro t S gt
  obtain ⟨D,size,sep,h⟩ := (options q C J i S t).mp gt
  obtain ⟨Y,sub,num⟩ := Finset.exists_subset_card_eq (s := D) (show t+1 ≤ D.card from size)
  have one (x) (hx : x ∈ Y) := hw t _ (h x (sub hx)).2
  choose! Z contained bound big using one
  let U := {b | ∃ x ∈ Y, b ∈ Z x}
  have := p.fin
  refine ⟨U,?_,?_,(options _ _ _ _ _ _).mpr ⟨Y,by omega,
    fun x hx y hy => sep x (sub hx) y (sub hy),?_⟩⟩
  · rintro b ⟨x,hx,hb⟩
    exact (contained x hx hb).1
  · let D' := fun x => (Set.toFinite (Z x)).toFinset
    have eq : U = ↑(Y.biUnion D') := by ext; simp [U,D']
    simp only [eq,Set.ncard_coe_finset,← num]
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_card_nsmul _ _ _
    intro x hx
    exact (Set.ncard_eq_toFinset_card (Z x)).symm.le.trans (bound x hx)
  · intro x hx
    exact ⟨(h x (sub hx)).1,(big x hx).trans_le (q.mono fun u hu =>
      ⟨⟨x,hx,hu⟩,(contained x hx hu).2⟩)⟩

def base (p : Blocks g r) : Proxy p := ⟨p.ρ,p.mono,p.subadd,fun _ => le_rfl⟩

 

inductive Chain (p : Blocks g r) (h n K B E t : ℕ) : ℕ → Proxy p → Set g.V → Prop
| start (X : Set g.V) (sub : X ⊆ p.X) : Chain p h n K B E t 0 (base p) X
| step {l : ℕ} {q : Proxy p} {X : Set g.V} (prev : Chain p h n K B E t l q X) {U : Set g.V} (sub : U ⊆ X)
    (rec : Record p h n K B E U) (i : Fin r)
    (big : ∀ x ∈ U, t < q.ν (p.slice i x)) :
    Chain p h n K B E t (l+1) (next q rec.C rec.R i) rec.Y

def Stops (s : FailedC F d h r σ k w) (n K B E : ℕ) :=
  ∃ l t, ∀ j q X, Chain (s.p j) h n K B E t l q X →
    ∀ Y ⊆ X, (∀ x ∈ Y, t < q.ν ((s.p j).support x)) → χ (s.g j).G Y ≤ t

def ControlledOverlap (q : Proxy p) (X : Set g.V) (h n K B E c : ℕ) :=
  ∀ U ⊆ X, ∀ rec : Record p h n K B E U,
    ∃ Y ⊆ rec.Y, χ g.G (rec.Y \ Y) ≤ c ∧
      ∃ H : g.V → Finset rec.A, (∀ y, (H y).card ≤ c*B) ∧
        ∀ z ∈ rec.C, ∀ y ∈ Y, Disjoint (rec.R z) (H y) →
          q.ν (p.support z ∩ p.support y) ≤ c
end
end GS.Overlap
