import Mathlib.Data.Fintype.Sum
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Vertex

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph

 

def Local17 {W : Type} (T : SimpleGraph W) : Prop :=
  ∀ a b : ℕ, ∃ n, ∀ (g : Graph), ¬ T ⊴ g.G → ∀ (A : Type) (c : g.V → A)
    (E : g.V → Finset A) (X : Set g.V), (∀ x ∈ X, (E x).card ≤ a) →
    (∀ x ∈ X, ∀ y ∈ X, g.G.Adj x y → c y ∈ E x) →
    (∀ s, χ g.G {x | c x = s} ≤ b) → χ g.G X ≤ n

namespace Lists

 












open Finset

 

theorem sample {I : Type} [Fintype I] {k F : ℕ}
    (room : Fintype.card (I × I) * k < F)
    (bad : I → I → Fin F → Fin F → Prop)
    (diag : ∀ i x y, ¬ bad i i x y)
    (low : ∀ i j y, ∀ S : Finset (Fin F), (∀ x ∈ S, bad i j x y) → S.card ≤ k) :
    ∃ f : I → Fin F, ∀ i j, ¬ bad i j (f i) (f j) := by
  classical
  have : NeZero F := ⟨by omega⟩
  let Ω := I → Fin F
  let B := fun p : I × I => univ.filter (fun f : I → Fin F => bad p.1 p.2 (f p.1) (f p.2))
  have bound (p : I × I) : (B p).card * F ≤ Fintype.card (I → Fin F) * k := by
    rcases p with ⟨i,j⟩
    let E := fun y => univ.filter (fun x => bad i j x y)
    let code (y : Fin F) : E y ↪ Fin k := (Fintype.equivFin (E y)).toEmbedding.trans
      (Fin.castLEEmb (by
        rw [Fintype.card_coe]
        exact low i j y _ (fun _ hx => (mem_filter.mp hx).2)))
    let send (z : B (i,j) × Fin F) : (I → Fin F) × Fin k :=
      (Function.update z.1.val i z.2,code (z.1.val j)
        ⟨z.1.val i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp z.1.property).2⟩⟩)
    have inj : Function.Injective send := by
      rintro ⟨⟨f,hf⟩,a⟩ ⟨⟨g,hg⟩,b⟩ h
      have he : Function.update f i a = Function.update g i b := congrArg Prod.fst h
      have eq (l : I) (ne : l ≠ i) : f l = g l := by
        simpa [Function.update_of_ne ne] using congrFun he l
      have ne : j ≠ i := by
        intro e; subst j; exact diag i _ _ (mem_filter.mp hf).2
      have hi : f i = g i := by
        have hh := congrArg Prod.snd h
        dsimp only [send] at hh
        generalize_proofs ha hb at hh
        have aux : ∀ y z, y = z → ∀ (x : E y) (w : E z), code y x = code z w → x.val = w.val := by
          rintro y _ rfl x w h; exact congrArg Subtype.val ((code y).injective h)
        exact aux _ _ (eq j ne) _ _ hh
      exact Prod.ext (Subtype.ext (funext fun l => by
        by_cases e : l = i
        · exact e.symm ▸ hi
        · exact eq l e)) (by simpa using congrFun he i)
    simpa using Fintype.card_le_of_injective send inj
  by_contra! h
  have incl : (univ : Finset (I → Fin F)) ⊆ univ.biUnion B := by
    intro f _
    obtain ⟨i,j,hf⟩ := h f
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  have up := Nat.mul_le_mul_right F ((card_le_card incl).trans card_biUnion_le)
  rw [card_univ,Finset.sum_mul] at up
  apply (Nat.mul_lt_mul_of_pos_left room (Fintype.card_pos (α := I → Fin F))).not_ge
  apply up.trans
  simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
    (Finset.sum_le_card_nsmul (univ : Finset (I × I)) _ _
      (fun i _ => bound i))


variable {W : Type} {T : SimpleGraph W} {r b d h t : ℕ}

structure Data (T : SimpleGraph W) (r b t : ℕ) where
  g : Graph
  free : ¬ T ⊴ g.G
  A : Type
  S : g.V → Finset A
  c : g.V → A
  K : g.V → Finset A
  width : ∀ x, (S x).card ≤ r
  trace : ∀ a, χ g.G {x | a ∈ S x} ≤ b
  hit : ∀ x y, g.G.Adj x y → ¬ Disjoint (S x) (S y)
  label : ∀ x, c x ∈ S x
  own : ∀ x, c x ∈ K x
  cap : ∀ x, (K x).card ≤ t

variable (D : Data T r b t)

def Tree (X : Set D.g.V) (d h : ℕ) := ∃ f : Full d h ↪g D.g.G, (∀ u, f u ∈ X) ∧
  ∀ u : EndPt d h, ∀ v, v ≠ u.val → D.c (f u.val) ∉ D.K (f v)

def Force (T : SimpleGraph W) (r b d h : ℕ) := ∀ t, ∃ n,
  ∀ D : Data T r b t, ∀ X, n < χ D.g.G X → Tree D X d h

abbrev Slot (d h : ℕ) := (EndPt d h × Fin d) ⊕ Addr d h

def Conflict (z : D.g.V) (P : Prop) (y : D.g.V) :=
  D.c y ∈ D.K z ∨ (P ∧ D.g.G.Adj z y)

theorem conflictSize {F k : ℕ} (z : D.g.V) (P : Prop)
    (L : Fin F → D.g.V) (inj : Function.Injective (fun i => D.c (L i)))
    (hb : P → ∀ S : Finset D.g.V, (∀ y ∈ S, (∃ i, y = L i) ∧ D.g.G.Adj z y) → S.card ≤ k)
    (S : Finset (Fin F)) (hs : ∀ i ∈ S, Conflict D z P (L i)) : S.card ≤ t+k := by
  classical
  let Q := fun i => D.c (L i) ∈ D.K z
  rw [← S.card_filter_add_card_filter_not Q]
  apply Nat.add_le_add
  · exact (card_le_card_of_injOn (fun i => D.c (L i))
      (fun _ hi => (mem_filter.mp hi).2) inj.injOn).trans (D.cap z)
  · let B := S.filter (fun i => ¬ Q i)
    have hh (i) (hi : i ∈ B) := (hs i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2
    by_cases hp : P
    · have hi : Function.Injective L := fun i j he => inj (congrArg D.c he)
      rw [← card_image_of_injective B hi]
      apply hb hp
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact ⟨⟨i,rfl⟩,(hh i hi).2⟩
    · have e : B = ∅ := eq_empty_of_forall_notMem fun i hi => hp (hh i hi).1
      exact (show B.card ≤ k from by simp [e])

theorem graftStep {X : Set D.g.V} (f : Full d h ↪g D.g.G)
    (fx : ∀ u, f u ∈ X) {F k : ℕ} (room : Nat.card (Slot d h × Slot d h) * (t+k) < F)
    (L : EndPt d h → Fin F → D.g.V)
    (lx : ∀ u i, L u i ∈ X)
    (ladj : ∀ u i, D.g.G.Adj (f u.val) (L u i))
    (linj : ∀ u, Function.Injective (fun i => D.c (L u i)))
    (ind : ∀ u i j, ¬ D.g.G.Adj (L u i) (L u j))
    (low : ∀ u v, v ≠ u.val → ∀ z, (z = f v ∨ ∃ (w : EndPt d h) (i : Fin F), w.val = v ∧ z = L w i) →
      ∀ S : Finset D.g.V, (∀ y ∈ S, (∃ i, y = L u i) ∧ D.g.G.Adj z y) → S.card ≤ k) :
    Tree D X d (h+1) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  let := Fintype.ofFinite (EndPt d h)
  let := Fintype.ofFinite (Slot d h)
  let bad : Slot d h → Slot d h → Fin F → Fin F → Prop
    | .inl a, .inl c, i, j => a ≠ c ∧ Conflict D (L c.1 j) (c.1.val ≠ a.1.val) (L a.1 i)
    | .inl a, .inr v, i, _ => Conflict D (f v) (v ≠ a.1.val) (L a.1 i)
    | .inr _, _, _, _ => False
  have hl : ∀ a c j, ∀ S : Finset (Fin F), (∀ i ∈ S, bad a c i j) → S.card ≤ t+k := by
    rintro (a|a) (c|c) j S hs
    · exact conflictSize D _ _ _ (linj a.1) (fun he => low a.1 c.1.val he _
        (Or.inr ⟨c.1,j,rfl,rfl⟩)) S (fun i hi => (hs i hi).2)
    · exact conflictSize D _ _ _ (linj a.1) (fun he => low a.1 c he _ (Or.inl rfl)) S hs
    all_goals
      have : S = ∅ := eq_empty_of_forall_notMem fun i hi => hs i hi
      simp [this]
  obtain ⟨s,hs⟩ := sample (by rwa [← Nat.card_eq_fintype_card]) bad
    (by rintro (i|i) x y <;> simp [bad]) hl
  let g (z : EndPt d h × Fin d) := L z.1 (s (.inl z))
  have old (z : EndPt d h × Fin d) (v : Addr d h) :
      ¬ Conflict D (f v) (v ≠ z.1.val) (g z) := hs (.inl z) (.inr v)
  have new (z w : EndPt d h × Fin d) (ne : z ≠ w) :
      ¬ Conflict D (g w) (w.1.val ≠ z.1.val) (g z) :=
    fun he => hs (.inl z) (.inl w) ⟨ne,he⟩
  have inj : Function.Injective g := by
    intro z w e
    exact by_contra fun ne => new z w ne (Or.inl (by rw [e]; exact D.own _))
  have diff (v z) : f v ≠ g z := fun e => old z v (Or.inl (by rw [← e]; exact D.own _))
  have attach (v z) : D.g.G.Adj (f v) (g z) ↔ v = z.1.val := by
    exact ⟨fun e => by_contra fun ne => old z v (Or.inr ⟨ne,e⟩),fun he => he.symm ▸ ladj _ _⟩
  have independent (z w) : ¬ D.g.G.Adj (g z) (g w) := by
    by_cases e : w.1.val = z.1.val
    · have h : w.1 = z.1 := Subtype.ext e
      unfold g
      rw [h]
      exact ind _ _ _
    · exact fun he => new z w (fun eq => e (eq ▸ rfl)) (Or.inr ⟨e,he.symm⟩)
  obtain ⟨f',up,child⟩ := Layer.graft f g inj diff attach independent
  refine ⟨f',?_,?_⟩
  · intro v
    rcases Layer.split v with ⟨a,rfl⟩|⟨a,rfl⟩
    · rw [up]; exact fx a
    · rw [child]; exact lx _ _
  · intro z v ne
    obtain ⟨a,ha⟩ := Layer.exact_depth z
    rw [ha,child]
    rcases Layer.split v with ⟨w,rfl⟩|⟨w,rfl⟩
    · rw [up]; exact fun he => old a w (Or.inl he)
    · rw [child]
      exact fun he => new a w (fun e => ne ((congrArg Layer.child e.symm).trans ha.symm)) (Or.inl he)

structure Rep (X : Set D.g.V) (x : D.g.V) (a m u e : ℕ) where
  R : Finset (Finset D.A)
  E : Finset D.A
  width : R.card ≤ u
  cap : E.card ≤ e
  small : (R.filter fun B => B.card = a).card ≤ m
  size : ∀ B ∈ R, a ≤ B.card ∧ B.card ≤ r
  meet : ∀ B ∈ R, ¬ Disjoint B (D.S x)
  account : ∀ y ∈ X, D.g.G.Adj x y → D.c y ∈ E ∨ ∃ B ∈ R, B ⊆ D.S y

def Pool (X : Set D.g.V) (x : D.g.V) (C : Finset D.A) (Y : Finset D.g.V) :=
  (∀ y ∈ Y, y ∈ X ∧ D.g.G.Adj x y ∧ C ⊆ D.S y) ∧
  ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → D.c y ≠ D.c z ∧ ∀ i ∈ D.S y, i ∈ D.S z → i ∈ C

def Ready (X : Set D.g.V) (x : D.g.V) (a F : ℕ) :=
  ∃ (C : Finset D.A) (p : D.A) (L : Fin F → D.g.V), C.card = a ∧ p ∈ C ∧ p ∈ D.S x ∧
    (∀ i, L i ∈ X ∧ D.g.G.Adj x (L i)) ∧ (∀ i j, ¬ D.g.G.Adj (L i) (L j)) ∧
    Function.Injective (fun i => D.c (L i)) ∧
    ∀ y z, (∃ i, y = L i) → (∃ j, z = L j) → y ≠ z →
      ∀ i ∈ D.S y, i ∈ D.S z → i ∈ C

variable {D} {X : Set D.g.V} {x : D.g.V} {a u e m F : ℕ}

theorem ready_of_pool {C : Finset D.A} {Y : Finset D.g.V}
    (hc : C.card = a) (meet : ¬ Disjoint C (D.S x)) (hy : Pool D X x C Y)
    (big : b*F < Y.card) : Ready D X x a F := by
  classical
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp meet
  obtain ⟨c,hc',pc⟩ := (chi_le _ _ _).mp (D.trace p)
  let B := fun i => Y.filter (fun y => c y = i)
  have : ∃ i, F ≤ (B i).card := by
    by_contra! h
    have inc : Y ⊆ (range b).biUnion B := by
      intro y hy'
      exact mem_biUnion.mpr ⟨c y,mem_range.mpr (hc' y ((hy.1 y hy').2.2 hp)),mem_filter.mpr ⟨hy',rfl⟩⟩
    apply big.not_ge
    apply ((card_le_card inc).trans card_biUnion_le).trans
    simpa using (sum_le_card_nsmul (range b) _ F (fun i _ => (h i).le))
  obtain ⟨i,hi⟩ := this
  obtain ⟨Z,hz,sz⟩ := exists_subset_card_eq hi
  let f := (Fintype.equivFinOfCardEq (by simpa using sz : Fintype.card Z = F)).symm
  let L := fun j => (f j).val
  have l (j) : L j ∈ Y ∧ c (L j) = i := mem_filter.mp (hz (f j).property)
  have hl (j) : L j ∈ X ∧ D.g.G.Adj x (L j) ∧ C ⊆ D.S (L j) := hy.1 _ (l j).1
  refine ⟨C,p,L,hc,hp,hp',fun j => ⟨(hl j).1,(hl j).2.1⟩,?_,?_,?_⟩
  · exact fun j k hadj => pc _ ((hl j).2.2 hp) _ ((hl k).2.2 hp) hadj ((l j).2.trans (l k).2.symm)
  · intro j k he
    apply f.injective
    exact Subtype.ext (by_contra fun ne => (hy.2 _ (l j).1 _ (l k).1 ne).1 he)
  · rintro _ _ ⟨j,rfl⟩ ⟨k,rfl⟩ ne
    exact (hy.2 _ (l j).1 _ (l k).1 ne).2

 

theorem lower (R : Rep D X x a (m+1) u e) (bad : ¬ Ready D X x a F) :
    Nonempty (Rep D X x a m (u+b*F*r) (e+b*F)) := by
  classical
  by_cases cc : ∃ C ∈ R.R, C.card = a
  case neg =>
    have z : (R.R.filter fun B => B.card = a) = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun B h => cc ⟨B,mem_filter.mp h⟩
    exact ⟨⟨R.R,R.E, R.width.trans (Nat.le_add_right _ _), R.cap.trans (Nat.le_add_right _ _),
      by simp [z], R.size,R.meet,R.account⟩⟩
  obtain ⟨C,hc,sz⟩ := cc
  let := Fintype.ofFinite D.g.V
  let K := univ.filter (Pool D X x C)
  have hn : K.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _, by simp [Pool]⟩⟩
  obtain ⟨Y,hY,maximal⟩ := K.exists_max_image Finset.card hn
  have hy := (mem_filter.mp hY).2
  have le : Y.card ≤ b*F := le_of_not_gt fun h => bad (ready_of_pool sz (R.meet C hc) hy h)
  let W := (Y.biUnion D.S) \ C
  let P := (W.image fun i => insert i C).filter fun B => B.card ≤ r
  have hp {B} (hb : B ∈ P) : C ⊆ B ∧ B.card = a+1 ∧ B.card ≤ r := by
    obtain ⟨hi,hs⟩ := mem_filter.mp hb
    obtain ⟨i,hi2,rfl⟩ := mem_image.mp hi
    exact ⟨subset_insert _ _,by rw [card_insert_of_notMem (mem_sdiff.mp hi2).2,sz],hs⟩
  have pc : P.card ≤ b*F*r := by
    apply ((card_filter_le _ _).trans card_image_le).trans
    apply (card_le_card (show W ⊆ Y.biUnion D.S from sdiff_subset)).trans
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul Y _ r (fun y _ => D.width y)).trans
    simpa using Nat.mul_le_mul_right r le
  refine ⟨⟨R.R.erase C ∪ P,R.E ∪ Y.image D.c,?_,?_,?_,?_,?_,?_⟩⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_le_card (erase_subset _ _)).trans R.width) pc)
  · exact (card_union_le _ _).trans (Nat.add_le_add R.cap (card_image_le.trans le))
  · have sub : ((R.R.erase C ∪ P).filter fun B => B.card = a) ⊆
        (R.R.filter fun B => B.card = a).erase C := by
      intro B hb
      obtain ⟨hs,he⟩ := mem_filter.mp hb
      rcases mem_union.mp hs with h|h
      · exact mem_erase.mpr ⟨(mem_erase.mp h).1,mem_filter.mpr ⟨(mem_erase.mp h).2,he⟩⟩
      · exact (Nat.succ_ne_self a ((hp h).2.1.symm.trans he)).elim
    apply (card_le_card sub).trans
    rw [card_erase_of_mem (mem_filter.mpr ⟨hc,sz⟩)]
    have := R.small
    omega
  · intro B hb
    rcases mem_union.mp hb with h|h
    · exact R.size _ (mem_erase.mp h).2
    · exact ⟨by rw [(hp h).2.1]; omega,(hp h).2.2⟩
  · intro B hb
    rcases mem_union.mp hb with h|h
    · exact R.meet _ (mem_erase.mp h).2
    · exact fun he => R.meet C hc (Disjoint.mono_left (hp h).1 he)
  · intro y hyx adj
    rcases R.account y hyx adj with h|⟨B,hb,sub⟩
    · exact Or.inl (mem_union_left _ h)
    by_cases he : B = C
    case neg => exact Or.inr ⟨B,mem_union_left _ (mem_erase.mpr ⟨he,hb⟩),sub⟩
    subst B
    by_cases ex : D.c y ∈ Y.image D.c
    · exact Or.inl (mem_union_right _ ex)
    right
    by_contra fail
    have yn : y ∉ Y := fun h => ex (mem_image_of_mem D.c h)
    have pair (z) (hz : z ∈ Y) : D.c y ≠ D.c z ∧ ∀ i ∈ D.S y, i ∈ D.S z → i ∈ C := by
      refine ⟨fun e => ex (mem_image.mpr ⟨z,hz,e.symm⟩),?_⟩
      intro i hi hj
      by_contra hn
      have wi : i ∈ W := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨z,hz,hj⟩,hn⟩
      have sub' := insert_subset hi sub
      exact fail ⟨insert i C,mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ wi,
        (card_le_card sub').trans (D.width _)⟩),sub'⟩
    have ins : Pool D X x C (insert y Y) := by
      constructor
      · intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact ⟨hyx,adj,sub⟩
        · exact hy.1 z hz
      intro z hz w hw ne
      rcases mem_insert.mp hz with rfl|hz2 <;> rcases mem_insert.mp hw with rfl|hw
      · exact (ne rfl).elim
      · exact pair _ hw
      · exact ⟨(pair _ hz2).1.symm,fun i hi hj => (pair _ hz2).2 i hj hi⟩
      · exact hy.2 z hz2 w hw ne
    have hh := maximal (insert y Y) (mem_filter.mpr ⟨mem_univ _,ins⟩)
    rw [card_insert_of_notMem yn] at hh
    omega

noncomputable def roomFor (d h t u e : ℕ) := Nat.card (Slot d h × Slot d h) * (t+(u+e)) + 1

theorem good (ind : Force T r b d h) (t u e : ℕ) :
    ∃ n, ∀ (D : Data T r b t) (X : Set D.g.V) (a m : ℕ)
      (_rec : ∀ x ∈ X, Nonempty (Rep D X x a m u e)),
      ¬ Tree D X d (h+1) →
      χ D.g.G {x | x ∈ X ∧ Ready D X x a (roomFor d h t u e)} ≤ n := by
  classical
  let F := roomFor d h t u e
  obtain ⟨n,hn⟩ := ind (1 + (u*r + F*(u*r)))
  refine ⟨n,?_⟩
  intro D X a m rec no
  let Y := {x | x ∈ X ∧ Ready D X x a F}
  let R (z) := if hz : z ∈ X then (Classical.choice (rec z hz)).R else ∅
  let U := fun z => (R z).biUnion id
  have uw (z) : (U z).card ≤ u*r := by
    by_cases hz : z ∈ X
    · let B := Classical.choice (rec z hz)
      change ((R z).biUnion id).card ≤ u*r
      rw [show R z = B.R by simp [R,hz,B]]
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul B.R _ r (fun C hc => (B.size C hc).2)).trans
      simpa using Nat.mul_le_mul_right r B.width
    · simp [U,R,hz]
  choose C p L hc hp hx hy hi hj hk using fun z : Y => z.property.2
  let q := fun z => if hz : z ∈ Y then p ⟨z,hz⟩ else D.c z
  let P := fun z i => if hz : z ∈ Y then L ⟨z,hz⟩ i else z
  let H := fun z => ({q z} : Finset D.A) ∪ (U z ∪ univ.biUnion fun i => U (P z i))
  have hw (z) : (H z).card ≤ 1 + (u*r + F*(u*r)) := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add (by simp)
    apply (card_union_le _ _).trans
    apply Nat.add_le_add (uw _)
    apply card_biUnion_le.trans
    simpa using (sum_le_card_nsmul (univ : Finset (Fin F)) _ (u*r) (fun i _ => uw (P z i)))
  have ql (z) : q z ∈ D.S z := by
    by_cases hz : z ∈ Y
    · exact (show q z = _ from dite_eq_left hz).symm ▸ hx ⟨z,hz⟩
    · simpa [q,hz] using D.label z
  let D' : Data T r b (1+(u*r + F*(u*r))) :=
    ⟨D.g,D.free,D.A,D.S,q,H,D.width,D.trace,D.hit,ql,
      fun _ => mem_union_left _ (mem_singleton_self _),hw⟩
  by_contra! ht
  obtain ⟨f,hf,privateL⟩ := hn D' Y ht
  let Z := fun z => (⟨f z,hf z⟩ : Y)
  apply no
  apply graftStep D (k := u+e) f (fun z => (Z z).property.1)
    (Nat.lt_succ_self _) (fun w => L (Z w.val))
    (fun w i => (hy (Z w.val) i).1) (fun w i => (hy (Z w.val) i).2) (fun w => hj (Z w.val)) (fun w => hi (Z w.val))
  intro w v ne z hz S seen
  let W := Z w.val
  have hz' : z ∈ X ∧ p W ∉ U z := by
    have miss : q (f w.val) ∉ H (f v) := privateL w v ne
    rw [show q (f w.val) = p W from dite_eq_left (hf w.val)] at miss
    rcases hz with rfl|⟨v',i,rfl,rfl⟩
    · exact ⟨(Z v).property.1,fun h => miss (mem_union_right _ (mem_union_left _ h))⟩
    · refine ⟨(hy _ i).1,fun h => miss (mem_union_right _ (mem_union_right _
        (mem_biUnion.mpr ⟨i,mem_univ _,?_⟩)))⟩
      rw [show P (f v'.val) i = L (Z v'.val) i from dite_eq_left (hf v'.val)]
      exact h
  let B := Classical.choice (rec z hz'.1)
  apply le_trans _ (Nat.add_le_add B.width B.cap)
  apply inequality25 S D.S D.c (C W) B.E B.R (p W) (hp W)
  · intro T hT hh
    apply hz'.2
    exact mem_biUnion.mpr ⟨T,by simpa [R,hz'.1,B] using hT,hh⟩
  · intro T hT
    rw [hc]
    exact (B.size _ hT).1
  · intro y sy z sz ne he
    obtain ⟨i,rfl⟩ := (seen y sy).1
    obtain ⟨j,rfl⟩ := (seen z sz).1
    exact ne (congrArg (L W) (hj W he))
  · intro y sy z sz ne
    exact hk W y z (seen y sy).1 (seen z sz).1 ne
  · intro y sy
    obtain ⟨⟨i,rfl⟩,adj⟩ := seen y sy
    exact B.account _ (hy W i).1 adj

 



theorem repBound (loc : Local17 T) (ind : Force T r b d h)
    (t a m u e : ℕ) :
    ∃ n, ∀ (D : Data T r b t) (X : Set D.g.V), (∀ x ∈ X, Nonempty (Rep D X x a m u e)) →
      ¬ Tree D X d (h+1) → χ D.g.G X ≤ n := by
  classical
  by_cases stop : r < a
  · obtain ⟨n,hn⟩ := loc e b
    refine ⟨n,?_⟩
    intro D X rep _
    let E (z) := if hz : z ∈ X then (Classical.choice (rep z hz)).E else ∅
    apply hn D.g D.free D.A D.c E
    · intro z hz
      simpa [E,hz] using (Classical.choice (rep z hz)).cap
    · intro z hz y hy hzy
      let B := Classical.choice (rep z hz)
      rcases B.account y hy hzy with h|⟨C,hc,_⟩
      · simpa [E,hz,B] using h
      · exact (stop.not_ge ((B.size C hc).1.trans (B.size C hc).2)).elim
    · intro i
      apply le_trans _ (D.trace i)
      exact chi_mono _ fun z hz => (show D.c z = i from hz) ▸ D.label z
  cases m with
  | zero =>
    obtain ⟨n,hn⟩ := repBound loc ind t (a+1) u u e
    refine ⟨n,?_⟩
    intro D X rep no
    apply hn D X _ no
    intro x hx
    obtain ⟨B⟩ := rep x hx
    refine ⟨⟨B.R,B.E,B.width,B.cap,(card_filter_le _ _).trans B.width,
      fun C hc => ⟨?_,(B.size C hc).2⟩,B.meet,B.account⟩⟩
    refine Nat.lt_of_le_of_ne (B.size C hc).1 ?_
    intro eq
    exact (not_lt_of_ge B.small) (card_pos.mpr ⟨C,mem_filter.mpr ⟨hc,eq.symm⟩⟩)
  | succ m =>
    let F := roomFor d h t u e
    obtain ⟨n,hn⟩ := good ind t u e
    obtain ⟨n',hn'⟩ := repBound loc ind t a m (u+b*F*r) (e+b*F)
    refine ⟨n+n',?_⟩
    intro D X rep no
    let Y := {x | x ∈ X ∧ Ready D X x a F}
    have sub : X ⊆ Y ∪ (X \ Y) := fun x hx => or_iff_not_imp_left.mpr fun hy => ⟨hx,hy⟩
    apply (chi_mono _ sub).trans
    apply (chi_union _ _ _).trans
    apply Nat.add_le_add (hn D X a (m+1) rep no)
    apply hn' D (X \ Y)
    · intro x hx
      have bad : ¬ Ready D X x a F := fun he => hx.2 ⟨hx.1,he⟩
      obtain ⟨B⟩ := lower (Classical.choice (rep x hx.1)) bad
      exact ⟨⟨B.R,B.E,B.width,B.cap,B.small,B.size,B.meet,fun y hy => B.account y hy.1⟩⟩
    · rintro ⟨f,hf,hp⟩
      exact no ⟨f,fun z => (hf z).1,hp⟩
termination_by (r+1-a,m)

theorem forcing (loc : Local17 T) (r b d h : ℕ) : Force T r b d h := by
  classical
  induction h with
  | zero =>
    intro t
    refine ⟨0,?_⟩
    intro D X large
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr (show X ≠ ∅ from by
      rintro rfl; simp [chi_zero] at large)
    obtain ⟨f,hf⟩ := point D.g.G x d
    refine ⟨f,fun z => by rw [hf]; exact hx,?_⟩
    intro u v ne
    exact (ne (Subtype.ext ((addressZero v).trans (addressZero u.val).symm))).elim
  | succ h ih =>
    intro t
    obtain ⟨n,hn⟩ := repBound loc ih t 1 r r 0
    refine ⟨n,?_⟩
    intro D X large
    by_contra no
    apply large.not_ge
    apply hn D X _ no
    intro x _
    let R := (D.S x).image (fun i => ({i} : Finset D.A))
    have width : R.card ≤ r := card_image_le.trans (D.width x)
    refine ⟨⟨R,∅,width,by simp,(card_filter_le _ _).trans width,?_,?_,?_⟩⟩
    · intro B hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      simpa using Nat.succ_le_iff.mpr <| (card_pos.mpr (show (D.S x).Nonempty from ⟨i,hi⟩)).trans_le (D.width x)
    · intro B hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact not_disjoint_iff.mpr ⟨i,mem_singleton_self _,hi⟩
    · intro y _ hxy
      obtain ⟨i,hx,hy⟩ := not_disjoint_iff.mp (D.hit x y hxy)
      exact Or.inr ⟨{i},mem_image_of_mem _ hx,singleton_subset_iff.mpr hy⟩

end Lists

open Finset
theorem listBound_of_local17 {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree)
    (loc : Local17 T) : ListBound T := by
  classical
  let := Fintype.ofFinite W
  let d := Fintype.card W
  have emb := universal ht (Fintype.equivFin W).toEmbedding
  intro r b
  obtain ⟨n,hn⟩ := Lists.forcing loc (r+1) (b+1) d d 1
  refine ⟨n,?_⟩
  intro V A _ G L free width trace hit
  apply (chi_univ G _).mp
  let D : Lists.Data T (r+1) (b+1) 1 :=
    ⟨⟨V,inferInstance,G⟩,free,A ⊕ V,named L,Sum.inr,fun x => {Sum.inr x},
      namedWidth _ width,namedTrace G _ trace,
      fun x y e => by
        obtain ⟨i,hx,hy⟩ := not_disjoint_iff.mp (hit x y e)
        exact not_disjoint_iff.mpr ⟨Sum.inl i,by simp [named,hx],
          by simp [named,hy]⟩,
      fun x => by simp [named],fun x => by simp,fun x => by simp⟩
  by_contra! large
  obtain ⟨f,_⟩ := hn D Set.univ large
  exact free (emb.trans ⟨f⟩)


 

def Ordered17 {W : Type} (T : SimpleGraph W) : Prop :=
  ∀ a : ℕ, ∃ n : ℕ, ∀ (g : Graph), ¬ T ⊴ g.G → ∀ γ : g.V → ℕ,
    (∀ x y, g.G.Adj x y → γ x ≠ γ y) →
    (∀ x, {k | ∃ y, g.G.Adj x y ∧ γ y = k ∧ k < γ x}.ncard ≤ a) →
    g.G.Colorable n

theorem local_of_ordered17 {W : Type} {T : SimpleGraph W}
    (ordered : Ordered17 T) : Local17 T := by
  classical
  intro a b
  obtain ⟨n,hn⟩ := ordered (a*b)
  refine ⟨n,?_⟩
  intro g free A c E X width acc tr
  choose f bound proper using fun i => (chi_le _ _ _).mp (tr i)
  let tag := fun x => (c x,f (c x) x)
  let := (Set.finite_range tag).fintype
  let q := Fintype.equivFin (Set.range tag)
  let num := Function.extend (Subtype.val : Set.range tag → A × ℕ) (fun u => (q u).val)
    (fun _ => 0)
  have eq (x) : num (tag x) = (q (Set.rangeFactorization tag x)).val :=
    Subtype.val_injective.extend_apply _ _ (Set.rangeFactorization tag x)
  let γ := fun x : X => num (tag x.val)
  apply (chi_le _ _ _).mpr
  apply (paint_iff _ _ _).mpr
  apply hn (g.sub X) (fun h => free (h.trans (subContained _ _))) γ
  · intro x y e he
    change num (tag x.val) = num (tag y.val) at he
    rw [eq,eq] at he
    have h : tag x.val = tag y.val := congrArg Subtype.val (q.injective (Fin.ext he))
    have ec : c x.val = c y.val := congrArg Prod.fst h
    have ec' : f (c x.val) x.val = f (c y.val) y.val := congrArg Prod.snd h
    rw [ec] at ec'
    exact proper _ _ ec _ rfl e ec'
  · intro x
    let B := ((E x.val) ×ˢ range b).image num
    have small : B.card ≤ a*b := card_image_le.trans (by
      rw [card_product,card_range]
      exact Nat.mul_le_mul_right _ (width _ x.property))
    apply le_trans _ small
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Finset.finite_toSet B)
    rintro k ⟨y,e,rfl,_⟩
    exact mem_image_of_mem num (mem_product.mpr
      ⟨acc _ x.property _ y.property e,mem_range.mpr (bound _ _ rfl)⟩)

theorem lemma3 {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree)
    (ordered : Ordered17 T) : ListBound T :=
  listBound_of_local17 ht (local_of_ordered17 ordered)

end GS
