import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Profiles
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Canonical

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph Profiles

namespace HeightProof

variable {V : Type} [Finite V] {R : V → V → Prop} {l n h : ℕ} {A : Set V}

omit [Finite V] in
theorem layers (H : Height R l A n) :
    ∃ S : ℕ → Set V, S 0 = A ∧ ∀ k < n, Lift R l (S k) (S (k+1)) := by
  induction n generalizing A with
  | zero => exact ⟨fun _ => A,rfl,fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ n ih =>
    obtain ⟨B,step,ht⟩ := H
    obtain ⟨S,rfl,hS⟩ := ih ht
    refine ⟨fun k => Nat.casesOn k A S, rfl, ?_⟩
    rintro (_|k) hk
    · exact step
    · exact hS k (Nat.lt_of_succ_lt_succ hk)

 
theorem children (S : ℕ → Set V) (hs : ∀ k < h, Lift R l (S k) (S (k+1))) :
    ∃ c : ℕ → V → Fin l → V, ∀ k < h, ∀ x ∈ S k,
      Function.Injective (c k x) ∧ ∀ i, c k x i ∈ S (k+1) ∧ R x (c k x i) ∧
        ∀ z ∈ S k, R z (c k x i) → z = x := by
  classical
  have one (k : ℕ) (x : V) : ∃ f : Fin l → V, k < h → x ∈ S k →
      Function.Injective f ∧ ∀ i, f i ∈ S (k+1) ∧ R x (f i) ∧
        ∀ z ∈ S k, R z (f i) → z = x := by
    by_cases he : k < h ∧ x ∈ S k
    · let B := {y | y ∈ S (k+1) ∧ R x y ∧ ∀ z ∈ S k, R z y → z = x}
      let := Fintype.ofFinite B
      have b : l ≤ Fintype.card B := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact hs k he.1 x he.2
      let g := (Fin.castLEEmb b).trans (Fintype.equivFin B).symm.toEmbedding
      exact ⟨fun i => (g i).val,fun _ _ =>
        ⟨Subtype.val_injective.comp g.injective,fun i => (g i).property⟩⟩
    · exact ⟨fun _ => x,fun hk hx => (he ⟨hk,hx⟩).elim⟩
  choose c hc using one
  exact ⟨c,fun k hk x hx => hc k x hk hx⟩

def loc (c : ℕ → V → Fin l → V) (r : V) : List (Fin l) → V
  | [] => r
  | i::u => c u.length (loc c r u) i

theorem rooted (hh : h ≤ n) (ha : A.Nonempty) (H : Height R l A n) :
    ∃ p : Addr l h → V,
      (∀ x y, x.val.length = y.val.length → p x = p y → x = y) ∧
      ∀ x y, x.val.length + 1 = y.val.length →
        (R (p x) (p y) ↔ ∃ i, y.val = i :: x.val) := by
  obtain ⟨S,rfl,hS⟩ := layers H
  obtain ⟨r,hr⟩ := ha
  obtain ⟨c,hc⟩ := children S hS
  let p := loc c r
  have mem (u : List (Fin l)) (hu : u.length ≤ n) : p u ∈ S u.length := by
    induction u with
    | nil => exact hr
    | cons i u ih =>
      have lt : u.length < n := hu
      exact ((hc _ lt _ (ih lt.le)).2 i).1
  have inj (u v : List (Fin l)) (hu : u.length ≤ n) (eq : u.length = v.length)
      (pe : p u = p v) : u = v := by
    induction u generalizing v with
    | nil => cases v <;> simp_all only [List.length_nil,List.length_cons,Nat.zero_ne_add_one]
    | cons i u ih =>
      cases v with
      | nil => simp at eq
      | cons j v =>
        simp only [List.length_cons,Nat.succ.injEq] at eq
        have lt : u.length < n := hu
        have lt' : v.length < n := eq ▸ lt
        have h1 := hc _ lt _ (mem u lt.le)
        have h2 := hc _ lt' _ (mem v lt'.le)
        have r1 : R (p u) (p (i::u)) := (h1.2 i).2.1
        rw [pe] at r1
        have ev := (h2.2 j).2.2 _ (eq ▸ mem u lt.le) r1
        obtain rfl := ih v lt.le eq ev
        exact congrArg (· :: u) (h1.1 pe)
  refine ⟨fun x => p x.val,fun x y eq pe => Subtype.ext (inj _ _ (x.property.trans hh) eq pe),?_⟩
  rintro ⟨u,hu⟩ ⟨_|⟨i,v⟩,hv⟩ eq
  · simp at eq
  · simp only [List.length_cons,Nat.succ.injEq] at eq
    have lt : v.length < n := hv.trans hh
    have hi := (hc _ lt _ (mem v lt.le)).2 i
    constructor
    · intro a
      have ev := hi.2.2 (p u) (eq ▸ mem u (hu.trans hh)) a
      obtain rfl := inj u v (hu.trans hh) eq ev
      exact ⟨i,rfl⟩
    · rintro ⟨j,ej⟩
      obtain ⟨rfl,rfl⟩ := List.cons.inj ej
      exact hi.2.1

theorem extend {d b h : ℕ} (le : d ≤ b) : Full d h ⊴ Full b h := by
  let g := Fin.castLEEmb le
  let p : Addr d h → Addr b h := fun x => ⟨x.val.map g,by simpa using x.property⟩
  have inj := List.map_injective_iff.mpr g.injective
  have iff (x y : Addr d h) : (∃ j, (p x).val = j :: (p y).val) ↔ ∃ i, x.val = i :: y.val := by
    constructor
    · rintro ⟨j,e⟩
      obtain ⟨i,u,hx,_,hu⟩ := List.map_eq_cons_iff.mp (show x.val.map g = j :: y.val.map g from e)
      exact ⟨i,by rw [hx,inj hu]⟩
    · rintro ⟨i,e⟩
      exact ⟨g i,by simp [p,e]⟩
  refine ⟨⟨⟨p,fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))⟩,?_⟩⟩
  intro x y
  exact or_congr (iff x y) (iff y x)

omit [Finite V] in
theorem inherited {d : ℕ} (q : Full d h ↪g Full l h)
    (level : ∀ x, (q x).val.length = x.val.length)
    (p : Addr l h → V)
    (priv : ∀ x y, x.val.length+1 = y.val.length → (R (p x) (p y) ↔ ∃ i, y.val = i :: x.val)) :
    ∀ x y, x.val.length+1 = y.val.length → (R (p (q x)) (p (q y)) ↔ ∃ i, y.val = i :: x.val) := by
  intro x y depth
  have direction {b : ℕ} (u v : Addr b h) (eq : u.val.length + 1 = v.val.length) :
      (Full b h).Adj u v ↔ ∃ i, v.val = i :: u.val := by
    refine ⟨fun e => e.resolve_left ?_,Or.inr⟩
    rintro ⟨i,he⟩
    rw [he,List.length_cons] at eq
    omega
  have dep : (q x).val.length + 1 = (q y).val.length := by rw [level,level,depth]
  rw [priv _ _ dep,← direction _ _ dep,← direction _ _ depth]
  exact q.map_rel_iff
end HeightProof

variable {W : Type} {T : SimpleGraph W} {d h : ℕ}

 


theorem short_of_full (sub : T ⊴ Full d h) (a : ℕ) :
    ∃ l, Profiles.Short T a l h := by
  let b := d+a+3
  obtain ⟨l,hl⟩ := Thinning.pairs (Prop × Prop × Prop × Prop × Prop) b h
  refine ⟨l,?_⟩
  intro f e A n ne ht
  by_contra! le
  obtain ⟨p,inj,priv⟩ := HeightProof.rooted le ne ht
  obtain ⟨q,level,_,reg⟩ := hl l le_rfl (fun x y => tag f (p x) (p y))
  let t : Addr b h → f.g.V := p ∘ q
  have edge : ∀ x y, x.val.length+1=y.val.length →
      (f.dir e (t x) (t y) ↔ ∃ i, y.val = i :: x.val) :=
    HeightProof.inherited q level p priv
  have step (x y : Addr b h) (ch : ∃ i, y.val = i :: x.val) : f.dir e (t x) (t y) := by
    obtain ⟨i,eq⟩ := ch
    exact (edge _ _ (by rw [eq,List.length_cons])).2 ⟨i,eq⟩
  have same (x y : Addr b h) (lev : x.val.length=y.val.length) (eq : t x = t y) : x = y :=
    q.injective (inj _ _ (by rw [level,level,lev]) eq)
  obtain ⟨it,cl⟩ := classify f e t (by unfold b; omega) (by unfold b; omega) step same reg
  have forward (x y : Addr b h) (ch : ∃ i, y.val = i :: x.val) : f.g.G.Adj (t x) (t y) := by
    have r := step x y ch
    cases e
    · exact (f.rule.mp r).1.symm
    · exact (f.rule.mp r).1
  apply f.free
  apply sub.trans
  apply (HeightProof.extend (h := h) (show d ≤ b by unfold b; omega)).trans
  refine ⟨⟨⟨t,it⟩,?_⟩⟩
  intro x y
  constructor
  · intro r
    rcases cl x y r with ⟨dep,u⟩|⟨dep,u⟩
    · exact Or.inr ((edge _ _ dep).mp u)
    · exact Or.inl ((edge _ _ dep).mp u)
  · rintro (r|r)
    · exact (forward _ _ r).symm
    · exact forward _ _ r

theorem short [Finite W] (ht : T.IsTree) (a : ℕ) :
    ∃ l h, Profiles.Short T a l h := by
  let := Fintype.ofFinite W
  obtain ⟨l,h⟩ := short_of_full (universal ht (Fintype.equivFin W).toEmbedding) a
  exact ⟨l,Fintype.card W,h⟩

end GS
