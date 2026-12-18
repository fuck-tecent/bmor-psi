import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Block
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Thinning
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Depth

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph
namespace Layer

variable {d h k b t q m : ℕ} {W : Type} {T : SimpleGraph W} {F β}
  {g : Graph} {A : Type} {L : g.V → Finset A} {Y : Set g.V}

theorem pruneBad (a : Normal T k F β) (lb : ListBound T) (q b t : ℕ) (hq : 2 ≤ q) :
    ∃ n : ℕ, ∀ g, F g → ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ t) →
    (∀ c, χ g.G {x | c ∈ L x} ≤ b) → ∀ Y, χ g.G {x | x ∈ Y ∧ ¬ Green g.G L q x Y} ≤ n := by
  classical
  obtain ⟨n,v⟩ := vertexOne a lb q hq t b
  refine ⟨n,?_⟩
  intro g hg A L width tr Y
  let S := {x | x ∈ Y ∧ ¬ Green g.G L q x Y}
  by_contra! large
  obtain ⟨f,hf⟩ := v (g.sub S) (a.hereditary _ hg S)
    (by rw [chi_sub]; exact large) (fun x : S => L x.val) (fun x => width x.val)
    (fun c => (chi_trace_sub g S {x | c ∈ L x}).trans
      ((chi_mono _ Set.inter_subset_right).trans (tr c)))
  let z := fun u => (show S from f u).val
  let y := fun i : Fin q => z (tip i)
  have inj : Function.Injective y := by
    intro i j e
    have e' : tip i = tip j := f.injective (Subtype.ext e)
    exact (List.cons.inj (congrArg Subtype.val e')).1
  apply (show S from f (root q)).property.2
  refine ⟨Finset.univ.image y,by rw [Finset.card_image_of_injective _ inj]; simp,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(show S from f (tip i)).property.1,
      f.map_rel_iff.mpr (show (Full q 1).Adj (root q) (tip i) from Or.inr ⟨i,rfl⟩)⟩
  · intro u hu w hw e
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    refine ⟨fun he => ?_,hf (tip i) rfl (tip j) (fun h => e (congrArg z h))⟩
    have edge : (Full q 1).Adj (tip i) (tip j) := f.map_rel_iff.mp he
    simp [Full,tip] at edge

structure Weak (g : Graph) (L : g.V → Finset A) (Y : Set g.V) (d h : ℕ) where
  f : Addr d h → g.V
  mem : ∀ x, f x ∈ Y
  edge : ∀ x y, (Full d h).Adj x y → g.G.Adj (f x) (f y)
  sep : ∀ x y, x ≠ y → Disjoint (L (f x)) (L (f y))

theorem growStep (width : ∀ x, (L x).card ≤ t) (room : Room d h t < q)
    (w : Weak g L {x | x ∈ Y ∧ Green g.G L q x Y} d h) :
    Nonempty (Weak g L Y d (h+1)) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  choose B many hits pair using fun x : EndPt d h => (w.mem x.val).2
  let D := Finset.univ.biUnion fun x => L (w.f x)
  have small : D.card ≤ Nat.card (Addr d h) * t := by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => width (w.f j))).trans
    simp [Nat.card_eq_fintype_card]
  obtain ⟨s,hs,ps⟩ := chooseAll (I := EndPt d h × Fin d) L (fun z => B z.1) D t width
    (fun z x hx y hy he => (pair z.1 x hx y hy he).2)
    (fun z => lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_right small _) room) (many z.1))
  let j := fun x : Addr d (h+1) =>
    if hx : x.val.length ≤ h then w.f ⟨x.val,hx⟩ else
      s (exact_depth (d := d) (h := h) ⟨x,Nat.le_antisymm x.property (Nat.lt_of_not_ge hx)⟩).choose
  have old (x : Addr d h) : j (up x) = w.f x := by simp [j,up,x.property]
  have new (z : EndPt d h × Fin d) : j (child z) = s z := by
    unfold j
    rw [dite_eq_right (by rw [child_depth]; omega)]
    apply congrArg s
    apply child_inj
    exact (exact_depth ⟨child z,child_depth z⟩).choose_spec.symm
  have sep (z : EndPt d h × Fin d) (x : Addr d h) : Disjoint (L (s z)) (L (w.f x)) :=
    (hs z).2.mono_right (Finset.subset_biUnion_of_mem (fun u => L (w.f u)) (Finset.mem_univ x))
  refine ⟨j,?_,?_,?_⟩
  · intro x
    rcases split x with ⟨u,rfl⟩|⟨z,rfl⟩
    · rw [old]; exact (w.mem u).1
    · rw [new]; exact (hits z.1 _ (hs z).1).1
  · intro x y e
    rcases split x with ⟨u,rfl⟩|⟨z,rfl⟩ <;>
      rcases split y with ⟨v,rfl⟩|⟨r,rfl⟩ <;> simp only [old,new]
    · exact w.edge u v e
    · rw [(adj_up_child _ _).mp e]; exact (hits r.1 _ (hs r).1).2
    · rw [(adj_up_child _ _).mp e.symm]; exact (hits z.1 _ (hs z).1).2.symm
    · exact (child_indep _ _ e).elim
  · intro x y ne
    rcases split x with ⟨u,rfl⟩|⟨z,rfl⟩ <;>
      rcases split y with ⟨v,rfl⟩|⟨r,rfl⟩ <;> simp only [old,new]
    · exact w.sep u v (fun e => ne (congrArg up e))
    · exact (sep _ _).symm
    · exact sep _ _
    · exact ps z r (fun e => ne (congrArg child e))

theorem grow (a : Normal T k F β) (lb : ListBound T) (d h b t : ℕ) :
    ∃ n : ℕ, ∀ g, F g → ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ t) →
      (∀ c, χ g.G {x | c ∈ L x} ≤ b) → ∀ Y, n < χ g.G Y → Nonempty (Weak g L Y d h) := by
  classical
  induction h with
  | zero =>
    refine ⟨0,?_⟩
    intro g hg A L _ _ Y big
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr (show Y ≠ ∅ by
      rintro rfl; rw [chi_zero] at big; omega)
    obtain ⟨f,hf⟩ := point g.G x d
    exact ⟨f,fun z => (hf z).symm ▸ hx,fun _ _ => f.map_rel_iff.mpr,
      fun u v h => (h (f.injective ((hf u).trans (hf v).symm))).elim⟩
  | succ h ih =>
    obtain ⟨n,build⟩ := ih
    let q := Room d h t + 2
    obtain ⟨l,prune⟩ := pruneBad a lb q b t (by unfold q; omega)
    refine ⟨n+l,?_⟩
    intro g hg A L width tr Y big
    let S := {x | x ∈ Y ∧ Green g.G L q x Y}
    let R := {x | x ∈ Y ∧ ¬ Green g.G L q x Y}
    have inc : Y ⊆ S ∪ R := fun x hx => (em (Green g.G L q x Y)).imp
      (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
    have cost := (chi_mono g.G inc).trans
      ((chi_union _ _ _).trans (Nat.add_le_add_left (prune _ hg _ width tr Y) _))
    obtain ⟨w⟩ := build _ hg _ width tr S (by omega)
    exact growStep width (by unfold q; omega) w

open Thinning

def Weak.Uniform (w : Weak g L Y d h) : Prop :=
  ∀ {x y u v : Addr d h} {s a b t A B : List (Fin d)},
    Pattern s a b x y → Pattern t A B u v →
    s.length = t.length → a.length = A.length → b.length = B.length →
    (g.G.Adj (w.f x) (w.f y) ↔ g.G.Adj (w.f u) (w.f v))

theorem growUniform (a : Normal T k F β) (lb : ListBound T) (d h b t : ℕ) :
    ∃ n : ℕ, ∀ g, F g → ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ t) →
      (∀ c, χ g.G {x | c ∈ L x} ≤ b) → ∀ Y, n < χ g.G Y → ∃ w : Weak g L Y d h, w.Uniform := by
  classical
  obtain ⟨D,thin⟩ := pairs Prop d h
  obtain ⟨n,build⟩ := grow a lb D h b t
  refine ⟨n,?_⟩
  intro g hg A L width tr Y big
  obtain ⟨w⟩ := build _ hg _ width tr Y big
  obtain ⟨f,_,_,hf⟩ := thin D le_rfl (fun x y => g.G.Adj (w.f x) (w.f y))
  refine ⟨⟨w.f ∘ f,fun x => w.mem (f x),fun x y e => w.edge _ _ (f.map_rel_iff.mpr e),
    fun x y ne => w.sep _ _ (f.injective.ne ne)⟩,?_⟩
  intro x y u v s a b t A B p r hs ha hb
  exact Iff.of_eq (congrArg Prod.fst (hf p r hs ha hb))


def Obtained (g : Graph) (L : g.V → Finset A) (Y : Set g.V) (m : ℕ) : Prop :=
  ∃ v : Fin ((2*m+1)+(2*m+1)) → g.V, Set.range v ⊆ Y ∧ Single g L m v

theorem Weak.inj (w : Weak g L Y d h) (ne : ∀ x, (L x).Nonempty) :
    Function.Injective w.f := by
  intro x y e
  by_contra hn
  obtain ⟨c,hc⟩ := ne (w.f x)
  exact Finset.disjoint_left.mp (w.sep _ _ hn) hc (e ▸ hc)

def number (k m : ℕ) := (k+2*m).choose k

theorem Weak.cross (w : Weak g L Y d h) (ne : ∀ x, (L x).Nonempty)
    (hk : g.G.cliqueNum ≤ k) (X Z : Fin (number k m) → Addr d h)
    (hx : Function.Injective X) (hz : Function.Injective Z)
    (adj : ∀ i j, g.G.Adj (w.f (X i)) (w.f (Z j))) :
    Obtained g L Y m := by
  classical
  have one (U : Fin (number k m) → Addr d h) (hu : Function.Injective U) :
      ∃ B : Finset g.V, B.card = 2*m+1 ∧ g.G.IsIndepSet B ∧
        ∀ x ∈ B, ∃ i, w.f (U i) = x := by
    let S := Finset.univ.image (w.f ∘ U)
    have size : (k+2*m).choose k ≤ S.card := by
      unfold S
      rw [Finset.card_image_of_injective _ ((w.inj ne).comp hu)]
      rw [Finset.card_univ,Fintype.card_fin]; exact le_rfl
    rcases ramsey g.G S k (2*m) size with ⟨B,_,hc⟩|⟨B,sub,hc,hi⟩
    · exact (((clique_iff g.G k).mp hk) B hc).elim
    refine ⟨B,hc,hi,?_⟩
    intro x hx
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (sub hx)
    exact ⟨i,eq⟩
  obtain ⟨P,pc,pii,ph⟩ := one X hx
  obtain ⟨Q,qc,qi,qh⟩ := one Z hz
  have complete : ∀ x ∈ P, ∀ y ∈ Q, g.G.Adj x y := by
    intro x px y qy
    obtain ⟨i,rfl⟩ := ph _ px
    obtain ⟨j,rfl⟩ := qh _ qy
    exact adj i j
  have card : (P ∪ Q).card = (2*m+1)+(2*m+1) := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
      (fun _ hp hq => (complete _ hp _ hq).ne rfl)),pc,qc]
  let e : ↥(P ∪ Q : Finset g.V) ≃ Fin ((2*m+1)+(2*m+1)) :=
    Fintype.equivFinOfCardEq (by simpa using card)
  let v := fun i => (e.symm i).val
  have vr (x : g.V) : x ∈ Set.range v ↔ x ∈ P ∪ Q := by
    constructor
    · rintro ⟨i,rfl⟩; exact (e.symm i).property
    · intro hx
      exact ⟨e ⟨x,hx⟩,by simp [v]⟩
  have src {x} (hx : x ∈ P ∪ Q) : ∃ u, w.f u = x := by
    rcases Finset.mem_union.mp hx with hp|hq
    · obtain ⟨i,hi⟩ := ph x hp
      exact ⟨X i,hi⟩
    obtain ⟨i,hi⟩ := qh x hq
    exact ⟨Z i,hi⟩
  have sep {x y} (hx : x ∈ P ∪ Q) (hy : y ∈ P ∪ Q) (hxy : x ≠ y) : Disjoint (L x) (L y) := by
    obtain ⟨i,rfl⟩ := src hx
    obtain ⟨j,rfl⟩ := src hy
    exact w.sep _ _ (fun e => hxy (congrArg w.f e))
  refine ⟨v,?_,fun i j he => e.symm.injective (Subtype.ext he),?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := src ((vr x).mp hx)
    exact w.mem _
  intro x hx
  rcases Finset.mem_union.mp ((vr x).mp hx) with px|qx
  · have inc : Q ⊆ P ∪ Q := Finset.subset_union_right
    exact ⟨Q,by omega,fun y hy => ⟨(vr y).mpr (inc hy),complete _ px y hy⟩,
      fun _ hy _ hz n => ⟨(g.G.isIndepSet_iff.mp qi) hy hz n,sep (inc hy) (inc hz) n⟩⟩
  have inc : P ⊆ P ∪ Q := Finset.subset_union_left
  exact ⟨P,by omega,fun y hy => ⟨(vr y).mpr (inc hy),(complete y hy _ qx).symm⟩,
    fun _ hy _ hz n => ⟨(g.G.isIndepSet_iff.mp pii) hy hz n,sep (inc hy) (inc hz) n⟩⟩


def forked (x y : List (Fin d)) : Prop :=
  ∃ s i j a b, x = s ++ i::a ∧ y = s ++ j::b ∧ i < j

theorem wordCases (x y : List (Fin d)) : x <+: y ∨ y <+: x ∨ forked x y ∨ forked y x := by
  induction x generalizing y with
  | nil => exact Or.inl List.nil_prefix
  | cons i x ih =>
    cases y with
    | nil => exact Or.inr (Or.inl List.nil_prefix)
    | cons j y =>
      rcases lt_trichotomy i j with lt|rfl|gt
      · exact Or.inr (Or.inr (Or.inl ⟨[],i,j,x,y,rfl,rfl,lt⟩))
      · rcases ih y with ⟨a,e⟩|⟨a,e⟩|⟨s,u,v,a,b,e,f,l⟩|⟨s,u,v,a,b,e,f,l⟩
        · exact Or.inl ⟨a,congrArg (i :: ·) e⟩
        · exact Or.inr (Or.inl ⟨a,congrArg (i :: ·) e⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨i::s,u,v,a,b,congrArg (i :: ·) e,congrArg (i :: ·) f,l⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨i::s,u,v,a,b,congrArg (i :: ·) e,congrArg (i :: ·) f,l⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨[],j,i,y,x,rfl,rfl,gt⟩))

def word (h : ℕ) (l : List (Fin d)) (hl : l.length ≤ h) : Addr d h :=
  ⟨l.reverse,by simpa using hl⟩

@[simp] theorem word_rev {l : List (Fin d)} {hl : l.length ≤ h} :
    (word h l hl).val.reverse = l := List.reverse_reverse l

@[simp] theorem word_len {l : List (Fin d)} {hl : l.length ≤ h} :
    (word h l hl).val.length = l.length := List.length_reverse

theorem Weak.comparable (w : Weak g L Y d h) (uni : w.Uniform)
    (ne : ∀ x, (L x).Nonempty) (hk : g.G.cliqueNum ≤ k)
    (hd : 2*number k m ≤ d) (no : ¬ Obtained g L Y m)
    (x y : Addr d h) (e : g.G.Adj (w.f x) (w.f y)) :
    x.val.reverse <+: y.val.reverse ∨ y.val.reverse <+: x.val.reverse := by
  have fork {u v : Addr d h} (f : forked u.val.reverse v.val.reverse)
      (edge : g.G.Adj (w.f u) (w.f v)) : False := by
    obtain ⟨s,i,j,a,b,eu,ev,lt⟩ := f
    have bound (l : List (Fin d)) (p : Fin d) (z : Addr d h)
        (eq : z.val.reverse = s ++ p::l) (r : Fin d) : (s ++ r::l).length ≤ h := by
      have hs : z.val.reverse.length ≤ h := by simpa using z.property
      rw [eq] at hs
      simpa using hs
    let early : Fin (number k m) → Fin d := fun n => ⟨n,by omega⟩
    let late : Fin (number k m) → Fin d := fun n => ⟨number k m + n,by omega⟩
    let X := fun n => word h _ (bound a i u eu (early n))
    let Z := fun n => word h _ (bound b j v ev (late n))
    apply no
    apply w.cross ne hk X Z
    · intro n r he
      have e' := congrArg (fun z : Addr d h => z.val.reverse) he
      simp only [X,word_rev] at e'
      exact Fin.ext (congrArg (@Fin.val d) (List.cons.inj (List.append_cancel_left e')).1)
    · intro n r he
      have e' := congrArg (fun z : Addr d h => z.val.reverse) he
      simp only [Z,word_rev] at e'
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val
        (List.cons.inj (List.append_cancel_left e')).1))
    · intro n r
      have src : Pattern s (i::a) (j::b) u v :=
        ⟨eu,ev,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,lt⟩)⟩
      have tgt : Pattern s (early n :: a) (late r :: b) (X n) (Z r) :=
        ⟨word_rev,word_rev,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,by
          change n.val < number k m + r.val
          omega⟩)⟩
      exact (uni src tgt rfl rfl rfl).mp edge
  rcases wordCases x.val.reverse y.val.reverse with p|p|p|p
  · exact Or.inl p
  · exact Or.inr p
  · exact (fork p e).elim
  · exact (fork p e.symm).elim

def Weak.links (w : Weak g L Y d h) (i j : ℕ) : Prop :=
  ∃ x y, x.val.length = i ∧ y.val.length = j ∧ x.val.reverse <+: y.val.reverse ∧
    g.G.Adj (w.f x) (w.f y)

theorem Weak.link_iff (w : Weak g L Y d h) (uni : w.Uniform)
    {x y : Addr d h} (p : x.val.reverse <+: y.val.reverse) :
    w.links x.val.length y.val.length ↔ g.G.Adj (w.f x) (w.f y) := by
  refine ⟨?_,fun e => ⟨x,y,rfl,rfl,p,e⟩⟩
  rintro ⟨u,v,hu,hv,⟨r,hr⟩,e⟩
  obtain ⟨t,ht⟩ := p
  have src : Pattern u.val.reverse [] r u v :=
    ⟨by simp,hr.symm,Or.inl rfl⟩
  have tgt : Pattern x.val.reverse [] t x y :=
    ⟨by simp,ht.symm,Or.inl rfl⟩
  have eq : r.length = t.length := by
    have a := congrArg List.length hr
    have b := congrArg List.length ht
    simp only [List.length_append,List.length_reverse] at a b
    omega
  exact (uni src tgt (by simpa using hu) rfl eq).mp e

theorem Weak.consec (w : Weak g L Y d h) (c : Fin d) (i : ℕ) (hi : i < h) :
    w.links i (i+1) := by
  let x : Addr d h := ⟨List.replicate i c,by simp; omega⟩
  let y : Addr d h := ⟨c :: x.val,by simp [x]; omega⟩
  exact ⟨x,y,by simp [x],by simp [x,y],by simp [y],
    w.edge _ _ (Or.inr ⟨c,rfl⟩)⟩

theorem Weak.few (w : Weak g L Y d h) (uni : w.Uniform)
    (ne : ∀ x, (L x).Nonempty) (hk : g.G.cliqueNum ≤ k)
    (hd : number k m ≤ d) (no : ¬ Obtained g L Y m)
    (c : Fin d) (j : ℕ) (hj : j ≤ h) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i < j ∧ w.links i j) : S.card ≤ number k m := by
  classical
  by_contra! thick
  have pos : 0 < j := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt thick)
    exact Nat.zero_lt_of_lt (hs i hi).1
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (number k m)) ≤ Fintype.card S by
      rw [Fintype.card_fin,Fintype.card_coe]; exact thick.le)
  let X := fun i => word h (List.replicate (e i).val c)
    (by rw [List.length_replicate]; exact (hs _ (e i).property).1.le.trans hj)
  let Z := fun i : Fin (number k m) => word h (List.replicate (j-1) c ++ [i.castLE hd])
    (by simp; omega)
  have lenX (i) : (X i).val.length = (e i).val := by simp [X]
  have lenZ (i) : (Z i).val.length = j := by simp [Z]; omega
  apply no
  apply w.cross ne hk X Z
  · intro i l eq
    apply e.injective
    apply Subtype.ext
    rw [← lenX,← lenX,eq]
  · intro i l eq
    have eq' := congrArg (fun z : Addr d h => z.val.reverse) eq
    simp only [Z,word_rev] at eq'
    exact Fin.ext (congrArg (@Fin.val d) (List.cons.inj (List.append_cancel_left eq')).1)
  · intro i l
    obtain ⟨lt,link⟩ := hs _ (e i).property
    have pre : (X i).val.reverse <+: (Z l).val.reverse := by
      simp only [X,Z,word_rev]
      refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
      refine ⟨List.replicate (j-1-(e i).val) c,?_⟩
      rw [← List.replicate_add, Nat.add_sub_of_le (by omega)]
    apply (w.link_iff uni pre).mp
    rw [lenX,lenZ]
    exact link


section Skip
variable {D j : ℕ} (hd : d ≤ D) (c : Fin D) (p : ℕ → ℕ)

def expand : List (Fin d) → List (Fin D)
  | [] => List.replicate (p 0) c
  | i::x => expand x ++ i.castLE hd :: List.replicate (p (x.length+1) - (p x.length+1)) c

theorem expand_len (hp : StrictMono p) (x : List (Fin d)) :
    (expand hd c p x).length = p x.length := by
  induction x with
  | nil => simp [expand]
  | cons i x ih =>
    have lt : p x.length < p (x.length + 1) := hp (Nat.lt_succ_self x.length)
    simp only [expand,List.length_append,List.length_cons,List.length_replicate,ih]
    omega

theorem expand_inj (hp : StrictMono p) : Function.Injective (expand hd c p) := by
  intro x y eq
  have len := hp.injective (show p x.length = p y.length by rw [← expand_len hd c p hp,eq,
    expand_len hd c p hp])
  induction x generalizing y with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons i x ih =>
    cases y with
    | nil => simp at len
    | cons r y =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [expand] at eq
      obtain ⟨hx,hi⟩ := List.append_inj eq (by rw [expand_len hd c p hp,expand_len hd c p hp,len])
      rw [Fin.castLE_injective _ (List.cons.inj hi).1,ih hx len]

theorem expand_parent (hp : StrictMono p) (x y : List (Fin d)) (len : y.length = x.length+1)
    (pre : expand hd c p x <+: expand hd c p y) : ∃ i, y = i::x := by
  cases y with
  | nil => simp at len
  | cons i y =>
    simp only [List.length_cons,Nat.succ.injEq] at len
    have hp' : expand hd c p y <+: expand hd c p (i::y) := List.prefix_append _ _
    have eq := List.prefix_iff_eq_take.mp pre
    rw [show (expand hd c p x).length = (expand hd c p y).length by
      rw [expand_len hd c p hp,expand_len hd c p hp,len],
      ← List.prefix_iff_eq_take.mp hp'] at eq
    exact ⟨i,congrArg (i :: ·) (expand_inj hd c p hp eq).symm⟩

include hd c in
theorem Weak.extract (w : Weak g L Y D h) (uni : w.Uniform)
    (ne : ∀ x, (L x).Nonempty)
    (chain : ∀ x y, g.G.Adj (w.f x) (w.f y) →
      x.val.reverse <+: y.val.reverse ∨ y.val.reverse <+: x.val.reverse)
    (hp : StrictMono p) (bound : p j ≤ h)
    (path : ∀ i r, i < r → r ≤ j → (w.links (p i) (p r) ↔ r = i+1)) :
    Private g.G L d j := by
  let u := fun x : Addr d j => word h (expand hd c p x.val)
    (by rw [expand_len hd c p hp]; exact (hp.monotone x.property).trans bound)
  have rev (x) : (u x).val.reverse = expand hd c p x.val := word_rev
  have len (x) : (u x).val.length = p x.val.length := word_len.trans (expand_len hd c p hp _)
  have inj : Function.Injective u := by
    intro x y e
    apply Subtype.ext
    apply expand_inj hd c p hp
    rw [← rev,← rev,e]
  have down {x y : Addr d j} (e : g.G.Adj (w.f (u x)) (w.f (u y)))
      (pre : (u x).val.reverse <+: (u y).val.reverse) : ∃ i, y.val = i::x.val := by
    have le := pre.length_le
    rw [List.length_reverse,List.length_reverse,len,len] at le
    have lt : x.val.length < y.val.length := by
      apply hp.lt_iff_lt.mp
      apply lt_of_le_of_ne le
      intro eq
      have eq' := pre.eq_of_length (by rw [List.length_reverse,List.length_reverse,len,len,eq])
      exact e.ne (congrArg w.f (Subtype.ext (List.reverse_injective eq')))
    have link := (w.link_iff uni pre).mpr e
    rw [len,len] at link
    rw [rev,rev] at pre
    exact expand_parent hd c p hp _ _ ((path _ _ lt y.property).mp link) pre
  have edge {x y : Addr d j} (step : ∃ i, y.val = i::x.val) :
      g.G.Adj (w.f (u x)) (w.f (u y)) := by
    obtain ⟨i,hi⟩ := step
    have pre : (u x).val.reverse <+: (u y).val.reverse := by
      rw [rev,rev,hi]; exact List.prefix_append _ _
    apply (w.link_iff uni pre).mp
    rw [len,len]
    have eq : y.val.length = x.val.length+1 := by rw [hi]; rfl
    exact (path _ _ (by omega) y.property).mpr eq
  refine ⟨⟨⟨w.f ∘ u,(w.inj ne).comp inj⟩,?_⟩,fun x _ y n => w.sep _ _ (inj.ne n)⟩
  intro x y
  change g.G.Adj (w.f (u x)) (w.f (u y)) ↔ _
  constructor
  · intro e
    rcases chain _ _ e with pre|pre
    · exact Or.inr (down e pre)
    · exact Or.inl (down e.symm pre)
  · rintro (step|step)
    · exact (edge step).symm
    · exact edge step

end Skip


 


theorem claim7 (a : Normal T k F β) (lb : ListBound T) : Claim7 F h := by
  classical
  intro d hd t b m
  let D := d + 2 * number k m
  let H := (number k m + 1)^(h+1) + 1
  let c : Fin D := ⟨0,by unfold D; omega⟩
  obtain ⟨n,grow'⟩ := growUniform a lb D H b t
  refine ⟨(2*m+1)+(2*m+1),n,by omega,?_⟩
  intro g hg A L width ne tr bad Y big
  obtain ⟨w,uni⟩ := grow' _ hg _ width tr Y big
  change Obtained g L Y m
  by_contra no
  have comp := w.comparable uni ne (a.clique g hg) (by unfold D; omega) no
  have few := w.few uni ne (a.clique g hg) (by unfold D; omega) no c
  obtain ⟨p,hp,bound,path⟩ := depthPath (number k m) (h+1) H (Nat.lt_succ_self _)
    w.links (w.consec c) few
  exact bad (w.extract (by unfold D; omega) c p uni ne comp hp bound path)

end Layer
end GS
