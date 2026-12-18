import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Vertex

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph
namespace Layer
variable {d h : ℕ} {V A : Type} {G : SimpleGraph V}

theorem splitShade (P : Fin (2*d) → Prop) :
    ∃ b : Prop, ∃ e : Fin d ↪ Fin (2*d), ∀ i, P (e i) ↔ b := by
  classical
  have hl : d ≤ (Finset.univ.filter P).card ∨
      d ≤ (Finset.univ.filter (fun i => ¬ P i)).card := by
    have ht := Finset.univ.card_filter_add_card_filter_not P
    rw [Finset.card_univ, Fintype.card_fin] at ht
    omega
  rcases hl with hl|hl
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin d) ≤ Fintype.card (Finset.univ.filter P) by simpa only [Fintype.card_fin,Fintype.card_coe] using hl)
    exact ⟨True,f.trans (Function.Embedding.subtype _),
      fun i => iff_true_intro (Finset.mem_filter.mp (f i).property).2⟩
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin d) ≤ Fintype.card (Finset.univ.filter fun i => ¬ P i) by simpa only [Fintype.card_fin,Fintype.card_coe] using hl)
    exact ⟨False,f.trans (Function.Embedding.subtype _),
      fun i => iff_false_intro (Finset.mem_filter.mp (f i).property).2⟩

theorem thin (P : EndPt (2*d) h → Prop) :
    ∃ (f : Full d h ↪g Full (2*d) h) (b : Prop), ∀ z : EndPt d h,
      ∃ hz : (f z.val).val.length = h, P ⟨f z.val,hz⟩ ↔ b := by
  classical
  induction h with
  | zero =>
    let x : Addr (2*d) 0 := ⟨[],by simp⟩
    obtain ⟨f,hf⟩ := point (Full (2*d) 0) x d
    refine ⟨f,P ⟨x,rfl⟩,?_⟩
    intro z
    rw [hf]
    exact ⟨rfl,Iff.rfl⟩
  | succ h ih =>
    choose shade e he using fun x : EndPt (2*d) h =>
      splitShade (d := d) fun i => P ⟨child (x,i),child_depth _⟩
    obtain ⟨f,b,hf⟩ := ih shade
    choose depth agree using hf
    let f' : Full d h ↪g Full (2*d) (h+1) :=
      ⟨⟨fun x => up (f x),fun {x y} a => f.injective (Subtype.ext (congrArg (fun w : Addr (2*d) (h+1) => w.val) a))⟩,f.map_rel_iff⟩
    let t := fun z : EndPt d h => (⟨f z.val,depth z⟩ : EndPt (2*d) h)
    let a := fun z : EndPt d h × Fin d => (t z.1,e (t z.1) z.2)
    have inj : Function.Injective a := by
      rintro ⟨x,i⟩ ⟨y,j⟩ eq
      have hxy : x = y := Subtype.ext (f.injective (congrArg Subtype.val (congrArg Prod.fst eq)))
      subst y
      exact Prod.ext rfl ((e (t x)).injective (congrArg Prod.snd eq))
    have diff (x : Addr d h) (z : EndPt d h × Fin d) : f' x ≠ child (a z) := by
      intro hx
      have he := congrArg (fun v : Addr (2*d) (h+1) => v.val.length) hx
      change (f x).val.length = (child _).val.length at he
      rw [child_depth] at he
      have := (f x).property
      omega
    have att (x : Addr d h) (z : EndPt d h × Fin d) :
        (Full (2*d) (h+1)).Adj (f' x) (child (a z)) ↔ x = z.1.val :=
      (adj_up_child (f x) (a z)).trans f.injective.eq_iff
    obtain ⟨g,_,hg⟩ := graft f' (fun z => child (a z)) (child_inj.comp inj)
      diff att (fun _ _ => child_indep _ _)
    refine ⟨g,b,?_⟩
    intro x
    obtain ⟨z,hz⟩ := exact_depth x
    rw [hz,hg]
    exact ⟨child_depth _,(he (t z.1) z.2).trans (agree z.1)⟩

 
theorem dropRoot {L : V → Finset A} (x : Fin d) (p : Private G L d (h+1)) :
    Private G L d h := by
  obtain ⟨f,hf⟩ := p
  let a : Addr d h → Addr d (h+1) := fun z => ⟨z.val ++ [x],by simp [z.property]⟩
  have inj : Function.Injective a := fun _ _ e =>
    Subtype.ext (List.append_cancel_right (congrArg Subtype.val e))
  have rel : ∀ z w, (Full d (h+1)).Adj (a z) (a w) ↔ (Full d h).Adj z w := by
    intro z w
    change ((∃ i,z.val ++ [x] = (i :: w.val) ++ [x]) ∨
      (∃ i,w.val ++ [x] = (i :: z.val) ++ [x])) ↔ _
    simp only [List.append_cancel_right_eq]
    exact Iff.rfl
  let j : Full d h ↪g Full d (h+1) := ⟨⟨a,inj⟩,rel _ _⟩
  exact ⟨f.comp j,fun z hz w ne => hf (a z) (by simp [a,hz]) (a w) (inj.ne ne)⟩

 

theorem chooseAll {I : Type} [Finite I] (L : V → Finset A)
    (pool : I → Finset V) (D : Finset A) (r : ℕ) (width : ∀ x, (L x).card ≤ r)
    (dis : ∀ i, ∀ x ∈ pool i, ∀ y ∈ pool i, x ≠ y → Disjoint (L x) (L y))
    (many : ∀ i, D.card + Nat.card I * r < (pool i).card) :
    ∃ f : I → V, (∀ i, f i ∈ pool i ∧ Disjoint (L (f i)) D) ∧
      ∀ i j, i ≠ j → Disjoint (L (f i)) (L (f j)) := by
  classical
  let := Fintype.ofFinite I
  by_cases h : Nonempty I
  · obtain ⟨i₀⟩ := h
    have aux (S : Finset I) :
        ∃ f : I → V, (∀ i ∈ S, f i ∈ pool i ∧ Disjoint (L (f i)) D) ∧
          ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (L (f i)) (L (f j)) := by
      induction S using Finset.induction_on with
      | empty =>
        obtain ⟨a,_⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (many i₀))
        exact ⟨fun _ => a,by simp,by simp⟩
      | @insert i S hi ih =>
        obtain ⟨f,hf,pf⟩ := ih
        let E := S.biUnion (fun j => L (f j))
        have small : E.card ≤ Nat.card I * r := by
          apply Finset.card_biUnion_le.trans
          apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => width (f j))).trans
          simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right r (Finset.card_le_univ S)
        have room : (D ∪ E).card + 1 ≤ (pool i).card :=
          lt_of_le_of_lt ((Finset.card_union_le _ _).trans (Nat.add_le_add_left small _)) (many i)
        obtain ⟨B,hB,hb,hD⟩ := avoidUsed L (pool i) (D ∪ E) (dis i) 1 room
        obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        obtain ⟨vd,ve⟩ := Finset.disjoint_union_right.mp (hD v hv)
        have vf (j : I) (hj : j ∈ S) : Disjoint (L v) (L (f j)) :=
          ve.mono_right (Finset.subset_biUnion_of_mem (fun j => L (f j)) hj)
        refine ⟨Function.update f i v,?_,?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl|h
          · rw [Function.update_self]; exact ⟨hB hv,vd⟩
          · rw [Function.update_of_ne (show j ≠ i from fun eq => hi (eq ▸ h))]; exact hf _ h
        · intro j hj k hk ne
          rcases Finset.mem_insert.mp hj with rfl|hjs
          · rw [Function.update_self,Function.update_of_ne ne.symm]
            exact vf k ((Finset.mem_insert.mp hk).resolve_left ne.symm)
          have jn : j ≠ i := fun e => hi (e ▸ hjs)
          rw [Function.update_of_ne jn]
          rcases Finset.mem_insert.mp hk with rfl|hk
          · rw [Function.update_self]; exact (vf j hjs).symm
          · rw [Function.update_of_ne (show k ≠ i from fun e => hi (e ▸ hk))]
            exact pf j hjs k hk ne
    obtain ⟨f,hf,pf⟩ := aux Finset.univ
    exact ⟨f,fun i => hf i (Finset.mem_univ _),fun i j => pf i (Finset.mem_univ _) j (Finset.mem_univ _)⟩
  · exact ⟨fun i => (h ⟨i⟩).elim,fun i => (h ⟨i⟩).elim,fun i => (h ⟨i⟩).elim⟩

noncomputable def Room (d h r : ℕ) := Nat.card (Addr d h) * r + Nat.card (EndPt d h × Fin d) * r

structure Frame (f : Full d h ↪g G) (S : EndPt d h → Set V) : Prop where
  outside : ∀ i, ∀ y ∈ S i, ∀ x, f x ≠ y
  contact : ∀ i, ∀ y ∈ S i, ∀ x, G.Adj (f x) y → x = i.val
  apart : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, x ≠ y ∧ ¬ G.Adj x y

def Green (G : SimpleGraph V) (L : V → Finset A) (m : ℕ) (x : V) (S : Set V) :=
  ∃ B : Finset V, m ≤ B.card ∧ (∀ y ∈ B, y ∈ S ∧ G.Adj x y) ∧
    ∀ y ∈ B, ∀ z ∈ B, y ≠ z → ¬ G.Adj y z ∧ Disjoint (L y) (L z)

theorem frameGraft (f : Full d h ↪g G) {S : EndPt d h → Set V} (frame : Frame f S)
    (y : EndPt d h → Fin d → V)
    (hits : ∀ i j, y i j ∈ S i ∧ G.Adj (f i.val) (y i j))
    (pair : ∀ i j k, j ≠ k → y i j ≠ y i k ∧ ¬ G.Adj (y i j) (y i k)) :
    ∃ f' : Full d (h+1) ↪g G, (∀ x, f' (up x) = f x) ∧ ∀ z, f' (child z) = y z.1 z.2 := by
  have diff (z w : EndPt d h × Fin d) (hne : z ≠ w) :
      y z.1 z.2 ≠ y w.1 w.2 ∧ ¬ G.Adj (y z.1 z.2) (y w.1 w.2) := by
    rcases z with ⟨i,j⟩
    rcases w with ⟨u,v⟩
    by_cases e : i = u
    · subst u; exact pair i j v (fun he => hne (Prod.ext rfl he))
    exact frame.apart i u e _ (hits i j).1 _ (hits u v).1
  apply graft f (fun z => y z.1 z.2)
  · exact fun z w e => by_contra fun hn => (diff z w hn).1 e
  · exact fun x z => frame.outside z.1 _ (hits _ _).1 x
  · exact fun x z => ⟨frame.contact _ _ (hits z.1 z.2).1 x,fun e => e.symm ▸ (hits z.1 z.2).2⟩
  · intro z w
    by_cases he : z = w
    · subst w; exact G.loopless.irrefl _
    exact (diff z w he).2

theorem completeGreen {S : EndPt d h → Set V} {L : V → Finset A} {r m : ℕ}
    (f : Full d h ↪g G) (frame : Frame f S)
    (width : ∀ x, (L x).card ≤ r) (ne : ∀ x, (L x).Nonempty)
    (room : Room d h r < m) (green : ∀ i, Green G L m (f i.val) (S i)) :
    Private G L d (h+1) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  choose B many hits pair using green
  let D := Finset.univ.biUnion fun x => L (f x)
  have small : D.card ≤ Nat.card (Addr d h) * r := by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => width (f j))).trans
    simp [Nat.card_eq_fintype_card]
  obtain ⟨g,hg,pg⟩ := chooseAll (I := EndPt d h × Fin d) L (fun z => B z.1) D r width
    (fun z x hx y hy he => (pair z.1 x hx y hy he).2)
    (fun z => lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_right small _) room) (many z.1))
  have sep (i : EndPt d h) (j k : Fin d) (e : j ≠ k) : g (i,j) ≠ g (i,k) := by
    intro he
    obtain ⟨a,ha⟩ := ne (g (i,j))
    exact Finset.disjoint_left.mp (pg (i,j) (i,k) (fun h => e (congrArg Prod.snd h))) ha (he ▸ ha)
  obtain ⟨f',old,new⟩ := frameGraft f frame (fun i j => g (i,j))
    (fun i j => hits i _ (hg (i,j)).1)
    (fun i j k e => ⟨sep i j k e,(pair i _ (hg (i,j)).1 _ (hg (i,k)).1 (sep i j k e)).1⟩)
  refine ⟨f',?_⟩
  intro x hx y hne
  obtain ⟨z,hz⟩ := exact_depth (d := d) (h := h) ⟨x,hx⟩
  change x = child z at hz
  subst x
  rw [new]
  rcases split y with ⟨w,rfl⟩|⟨w,rfl⟩
  · rw [old]
    exact (hg z).2.mono_right (Finset.subset_biUnion_of_mem (fun j => L (f j)) (Finset.mem_univ w))
  · rw [new]; exact pg z w (fun e => hne (congrArg child e))

def Orange (G : SimpleGraph V) (L : V → Finset A) (m d : ℕ) (x : V) (S : Set V) :=
  ∃ (y : Fin d → V) (T : Fin d → Set V), (∀ j, y j ∈ S ∧ G.Adj x (y j)) ∧
    (∀ i j, i ≠ j → y i ≠ y j ∧ ¬ G.Adj (y i) (y j)) ∧
    (∀ i, Green G L m (y i) (T i)) ∧
    (∀ i, ∀ z ∈ T i, z ∈ S ∧ ¬ G.Adj x z ∧
      (∀ j, y j ≠ z ∧ (G.Adj (y j) z → j = i))) ∧
    (∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a ≠ b ∧ ¬ G.Adj a b)

theorem completeOrange {S : EndPt d h → Set V} {L : V → Finset A} {r m : ℕ}
    (f : Full d h ↪g G) (frame : Frame f S)
    (width : ∀ x, (L x).card ≤ r) (ne : ∀ x, (L x).Nonempty)
    (room : Room d (h+1) r < m) (orange : ∀ i, Orange G L m d (f i.val) (S i)) :
    Private G L d (h+2) := by
  classical
  choose y T hits pair green newInfo apart using orange
  obtain ⟨f',old,new⟩ := frameGraft f frame y hits pair
  choose a ha using (@exact_depth d h)
  have ai : Function.Injective a := fun u v e =>
    Subtype.ext ((ha u).trans ((congrArg child e).trans (ha v).symm))
  let S' := fun i : EndPt d (h+1) => T (a i).1 (a i).2
  have relation (i : EndPt d (h+1)) (w : EndPt d h × Fin d) (z : V) (hz : z ∈ S' i) :
      f' (child w) ≠ z ∧ (G.Adj (f' (child w)) z → child w = i.val) := by
    rw [new,ha i]
    have hz' := newInfo (a i).1 (a i).2 z hz
    by_cases e : w.1 = (a i).1
    · rw [e]
      exact ⟨(hz'.2.2 w.2).1,fun h => congrArg child (Prod.ext e ((hz'.2.2 w.2).2 h))⟩
    · have hp := frame.apart _ _ e _ (hits w.1 w.2).1 z hz'.1
      exact ⟨hp.1, fun h => (hp.2 h).elim⟩
  have frame' : Frame f' S' := by
    constructor
    · intro i z hz x
      rcases split x with ⟨u,rfl⟩|⟨w,rfl⟩
      · rw [old]
        exact frame.outside _ _ (newInfo _ _ z hz).1 u
      exact (relation i w z hz).1
    · intro i z hz x
      rcases split x with ⟨u,rfl⟩|⟨w,rfl⟩
      · rw [old]
        intro e
        have hz' := newInfo (a i).1 (a i).2 z hz
        exact (hz'.2.1 ((frame.contact _ _ hz'.1 _ e) ▸ e)).elim
      exact (relation i w z hz).2
    · intro i j hne x hx z hz
      by_cases he : (a i).1 = (a j).1
      · change x ∈ T (a i).1 (a i).2 at hx
        rw [he] at hx
        exact apart _ _ _ (fun e => hne (ai (Prod.ext he e))) _ hx _ hz
      · exact frame.apart _ _ he _ (newInfo _ _ x hx).1 _ (newInfo _ _ z hz).1
  refine completeGreen f' frame' width ne room ?_
  intro i
  rw [ha i,new]
  exact green _ _

theorem complete {S : EndPt (2*d) h → Set V} {L : V → Finset A} {r m : ℕ}
    (f : Full (2*d) h ↪g G) (frame : Frame f S)
    (hd : 2 ≤ d) (width : ∀ x, (L x).card ≤ r) (ne : ∀ x, (L x).Nonempty)
    (room : max (Room d h r) (Room d (h+1) r) < m)
    (eitherSide : ∀ i, Green G L m (f i.val) (S i) ∨ Orange G L m d (f i.val) (S i)) :
    Private G L d (h+1) := by
  classical
  obtain ⟨e,b,he⟩ := thin (fun i => Green G L m (f i.val) (S i))
  choose dep color using he
  let t := fun i : EndPt d h => (⟨e i.val,dep i⟩ : EndPt (2*d) h)
  have ti : Function.Injective t := fun _ _ eq =>
    Subtype.ext (e.injective (congrArg Subtype.val eq))
  have frame' : Frame (f.comp e) (S ∘ t) :=
    ⟨fun i y hy x => frame.outside _ y hy (e x),
     fun i y hy x had => e.injective (frame.contact (t i) y hy (e x) had),
     fun i j he => frame.apart (t i) (t j) (ti.ne he)⟩
  by_cases hb : b
  · exact completeGreen _ frame' width ne (lt_of_le_of_lt (le_max_left _ _) room)
      (fun i => (color i).mpr hb)
  · exact dropRoot ⟨0,by omega⟩ (completeOrange _ frame' width ne
      (lt_of_le_of_lt (le_max_right _ _) room)
      (fun i => (eitherSide (t i)).resolve_left (fun g => hb ((color i).mp g))))

 

structure Bricks {g : Graph} {r : ℕ} (p : Blocks g r) (L : g.V → Finset A)
    (m : ℕ) (S : p.B → Set g.V) : Prop where
  position : ∀ b i, p.pos (b,i) ∈ S b
  outside : ∀ b, ∀ x ∈ p.X, x ∉ S b
  marked : ∀ x ∈ p.X, ∀ b, ∀ y ∈ S b, g.G.Adj x y → b ∈ p.support x
  apart : ∀ b c, b ≠ c → ∀ x ∈ S b, ∀ y ∈ S c, x ≠ y ∧ ¬ g.G.Adj x y
  opposite : ∀ b, ∀ y ∈ S b, ∃ B : Finset g.V, 2*m ≤ B.card ∧
    (∀ z ∈ B, z ∈ S b ∧ g.G.Adj y z) ∧
    ∀ z ∈ B, ∀ w ∈ B, z ≠ w → ¬ g.G.Adj z w ∧ Disjoint (L z) (L w)

theorem brickColor {g : Graph} {r m : ℕ} {p : Blocks g r} {L : g.V → Finset A}
    {S : p.B → Set g.V} (br : Bricks p L m S) (x : g.V) (b : Fin d ↪ p.B)
    (touch : ∀ i, b i ∈ p.support x) :
    Green g.G L m x (⋃ i, S (b i)) ∨ Orange g.G L m d x (⋃ i, S (b i)) := by
  classical
  choose k hk using touch
  let y := fun i => p.pos (b i,k i)
  have ys (i) : y i ∈ S (b i) := br.position _ _
  choose B size side pair using fun i => br.opposite (b i) (y i) (ys i)
  let C := fun i => (B i).filter (g.G.Adj x)
  let D := fun i => (B i).filter (fun v => ¬ g.G.Adj x v)
  by_cases green : ∃ i, m ≤ (C i).card
  · obtain ⟨i,hi⟩ := green
    refine Or.inl ⟨C i,hi,?_,?_⟩
    · intro z hz
      obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hz
      exact ⟨Set.mem_iUnion.mpr ⟨i,(side i z hb).1⟩,ha⟩
    · exact fun z hz w hw => pair i z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1
  · push Not at green
    have count (i) : m ≤ (D i).card := by
      have add : (C i).card + (D i).card = (B i).card :=
        (B i).card_filter_add_card_filter_not (g.G.Adj x)
      have := size i
      have := green i
      omega
    have inside (i) (v) (hv : v ∈ D i) : v ∈ S (b i) :=
      (side i v (Finset.mem_filter.mp hv).1).1
    right
    refine ⟨y,fun i => ↑(D i),fun i => ⟨Set.mem_iUnion.mpr ⟨i,ys i⟩,hk i⟩,
      fun i j he => br.apart _ _ (b.injective.ne he) _ (ys i) _ (ys j),?_,?_,?_⟩
    · intro i
      exact ⟨D i,count i,fun v hv => ⟨hv,(side i v (Finset.mem_filter.mp hv).1).2⟩,
        fun z hz w hw => pair i z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1⟩
    · intro i v hv
      refine ⟨Set.mem_iUnion.mpr ⟨i,inside i v hv⟩,(Finset.mem_filter.mp hv).2,?_⟩
      intro j
      by_cases e : j = i
      · subst j; exact ⟨(side i v (Finset.mem_filter.mp hv).1).2.ne,fun _ => rfl⟩
      have hsep := br.apart _ _ (b.injective.ne e) _ (ys j) _ (inside i v hv)
      exact ⟨hsep.1,fun h => (hsep.2 h).elim⟩
    · exact fun i j he v hv w hw => br.apart _ _ (b.injective.ne he)
        v (inside i v hv) w (inside j w hw)

theorem fromBlocks {g : Graph} {r m t : ℕ} {p : Blocks g r} {L : g.V → Finset A}
    {S : p.B → Set g.V} (br : Bricks p L m S)
    (hd : 2 ≤ d) (width : ∀ x, (L x).card ≤ t) (ne : ∀ x, (L x).Nonempty)
    (room : max (Room d h t) (Room d (h+1) t) < m)
    (result : p.Result (2*d) h (Nat.card (Addr (2*d) h) + d)) :
    Private g.G L d (h+1) := by
  classical
  let := p.fin
  obtain ⟨k,f,verts,ends⟩ := result
  let used := {b | p.pos (b,k) ∈ Set.range f}
  have bound : used.ncard ≤ Nat.card (Addr (2*d) h) := by
    let v := fun b => p.pos (b,k)
    have vi : Function.Injective v := fun _ _ e => congrArg Prod.fst (p.pos.injective e)
    rw [← Set.ncard_image_of_injective used vi]
    exact (Set.ncard_le_ncard (show v '' used ⊆ Set.range f from by
      rintro _ ⟨b,hb,rfl⟩; exact hb)).trans (by
        rw [← Set.image_univ]; exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp))
  let avail := fun i : EndPt (2*d) h =>
    p.kept (Set.range f ∩ p.X) (f i.val) \ used
  have enough (i : EndPt (2*d) h) : d ≤ (avail i).ncard := by
    let K := p.kept (Set.range f ∩ p.X) (f i.val)
    have big : Nat.card (Addr (2*d) h) + d < K.ncard :=
      lt_of_lt_of_le (ends _ i.property).2 (p.card _)
    have cover : K ⊆ avail i ∪ used := fun b hb => or_iff_not_imp_right.mpr fun hn => ⟨hb,hn⟩
    have small := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
    omega
  have pick (i : EndPt (2*d) h) : ∃ v : Fin d ↪ p.B, ∀ j, v j ∈ avail i := by
    let := Fintype.ofFinite (avail i)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin d) ≤ Fintype.card (avail i) by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact enough i)
    exact ⟨e.trans (Function.Embedding.subtype _),fun j => (e j).property⟩
  choose b hb using pick
  let T := fun i => ⋃ j, S (b i j)
  have unused (i j c) (u) (e : f u = p.pos (c,k)) : c ≠ b i j := by
    rintro rfl
    exact (hb i j).2 ⟨u,e⟩
  have frame : Frame f T := by
    constructor
    · intro i y hy u e
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
      rcases verts u with hu|⟨c,hc⟩
      · exact br.outside _ _ hu (e.symm ▸ hj)
      · exact (br.apart _ _ (unused i j c u hc) _ (br.position c k) y hj).1 (hc.symm.trans e)
    · intro i y hy u e
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
      rcases verts u with hu|⟨c,hc⟩
      · exact by_contra fun ne => (hb i j).1.2 (f u) ⟨⟨u,rfl⟩,hu⟩ (f.injective.ne ne)
          (br.marked _ hu _ y hj e)
      · rw [hc] at e
        exact ((br.apart _ _ (unused i j c u hc) _ (br.position c k) y hj).2 e).elim
    · intro i j ne x hx y hy
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
      obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hy
      refine br.apart _ _ ?_ _ ha _ hc
      intro e
      apply (hb i a).1.2 (f j.val) ⟨⟨j.val,rfl⟩,(ends _ j.property).1⟩
        (f.injective.ne (fun hj => ne (Subtype.ext hj.symm)))
      exact e.symm ▸ (hb j c).1.1
  exact complete f frame hd width ne room
    (fun i => brickColor br _ (b i) (fun j => (hb i j).1.1))

theorem discardFew {W : Type} {F k β} {T : SimpleGraph W} (a : Normal T k F β)
    {g : Graph} (hg : F g) {r : ℕ} (p : Blocks g r)
    (touch : ∀ x ∈ p.X, (p.support x).Nonempty) (n : ℕ) :
    χ g.G {x | x ∈ p.X ∧ (p.support x).ncard ≤ n} ≤ β (n*r) := by
  classical
  let := p.fin
  let U := Set.range p.pos
  refine le_trans (chi_mono _ ?_) (a.sparse g hg U (n*r))
  rintro x ⟨hx,hs⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨v,rfl⟩; exact p.outside v hx
  · obtain ⟨b,i,hi⟩ := touch _ hx
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨p.pos (b,i),⟨(b,i),rfl⟩,hi⟩
  · have inc : U ∩ g.G.neighborSet x ⊆ p.pos '' (p.support x ×ˢ Set.univ) := by
      rintro _ ⟨⟨⟨b,i⟩,rfl⟩,ha⟩
      exact ⟨(b,i),⟨⟨i,ha⟩,trivial⟩,rfl⟩
    apply (Set.ncard_le_ncard inc).trans
    apply (Set.ncard_image_le (Set.toFinite _)).trans
    simpa [Set.ncard_prod] using Nat.mul_le_mul_right r hs

theorem regularExtension {W : Type} {F k β} {T : SimpleGraph W} (a : Normal T k F β)
    {r σ t m : ℕ} (hd : 2 ≤ d) (hr : 0 < r)
    (room : max (Room d h t) (Room d (h+1) t) < m) (cov : Cover F h) :
    ∃ N : ℕ, ∀ g, F g → ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ t) →
    (∀ x, (L x).Nonempty) → ∀ p : Blocks g r, p.Regular σ (fun n => n+1) →
    (∀ U, p.ρ U = U.ncard) → (∀ x ∈ p.X, (p.support x).Nonempty) →
    N < χ g.G p.X → ∀ S, Bricks p L m S → Private g.G L d (h+1) := by
  classical
  obtain ⟨n,hn⟩ := cov (2*d) (by omega) r hr σ (Nat.card (Addr (2*d) h)+d) (fun n => n+1)
  refine ⟨n + β (n*r),?_⟩
  intro g hg A L width ne p reg cnt touch many S br
  let Y := {x | x ∈ p.X ∧ n < (p.support x).ncard}
  let Z := {x | x ∈ p.X ∧ (p.support x).ncard ≤ n}
  have large : n < χ g.G Y := by
    have inc : p.X ⊆ Y ∪ Z := fun x hx => (lt_or_ge n (p.support x).ncard).imp
      (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
    have small : χ g.G Z ≤ β (n*r) := discardFew a hg p touch n
    have := (chi_mono g.G inc).trans (chi_union g.G Y Z)
    omega
  let q : Blocks g r := {p with X := Y, outside := fun v h => p.outside v h.1}
  have qr : q.Regular σ (fun n => n+1) := by
    refine ⟨?_,?_,reg.2.2⟩
    · intro x hx
      apply le_trans _ (reg.1 x hx.1)
      exact chi_mono g.G fun y hy => ⟨hy.1.1,hy.2⟩
    · intro D i
      apply le_trans _ (reg.2.1 D i)
      exact chi_mono g.G fun y hy =>
        ⟨⟨hy.1.1.1,hy.1.2⟩,fun h => hy.2 ⟨hy.1.1,h.2⟩⟩
  have qb : Bricks q L m S :=
    ⟨br.position,fun b _ hx => br.outside b _ hx.1, fun x hx => br.marked x hx.1,
      br.apart,br.opposite⟩
  exact fromBlocks qb hd width ne room (hn g hg q qr large fun x hx => by
    change n < p.ρ (p.support x); rw [cnt]; exact hx.2)

 


def BlockSelection (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ t b m : ℕ, ∀ (g : ℕ → Graph) (A : ℕ → Type)
    (L : ∀ n, (g n).V → Finset (A n)), (∀ n, F (g n)) →
    (∀ n, n < χ (g n).G Set.univ) → (∀ n x, (L n x).card ≤ t) →
    (∀ n x, (L n x).Nonempty) → (∀ n a, χ (g n).G {x | a ∈ L n x} ≤ b) →
    (∀ n, ¬ Private (g n).G (L n) d (h+1)) →
    ∃ r σ : ℕ, 0 < r ∧ ∀ N : ℕ, ∃ n, ∃ p : Blocks (g n) r,
      p.Regular σ (fun k => k+1) ∧ (∀ U, p.ρ U = U.ncard) ∧
      (∀ x ∈ p.X, (p.support x).Nonempty) ∧ N < χ (g n).G p.X ∧
      ∃ S, Bricks p (L n) m S

theorem vertexStep {W : Type} {F k β} {T : SimpleGraph W} (a : Normal T k F β)
    (sel : BlockSelection F h) (cov : Cover F h) : Vertex F (h+1) := by
  classical
  intro d hd t b
  by_contra! fail
  choose g hg large A L w tr no using fail
  let m := max (Room d h (t+1)) (Room d (h+1) (t+1)) + 1
  let J := fun n => named (L n)
  have width (n) := namedWidth (L n) (w n)
  have ne (n x) : (J n x).Nonempty := ⟨Sum.inr x,by simp [J,named]⟩
  have no' (n) : ¬ Private (g n).G (J n) d (h+1) := fun p => no n (forgetNames _ _ p)
  obtain ⟨r,σ,hr,big⟩ := sel d hd (t+1) (b+1) m g _ J hg large width ne
    (fun n => namedTrace _ _ (tr n)) no'
  obtain ⟨N,hN⟩ := regularExtension (m:=m) (t:=t+1) (σ:=σ) a hd hr (Nat.lt_succ_self _) cov
  obtain ⟨n,p,reg,cnt,touch,many,S,br⟩ := big N
  exact no' n (hN _ (hg n) _ (width n) (ne n) p reg cnt touch many S br)

end Layer
end GS
