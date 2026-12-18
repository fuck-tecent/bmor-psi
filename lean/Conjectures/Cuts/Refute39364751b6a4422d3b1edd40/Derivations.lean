import Conjectures.Cuts.Refute39364751b6a4422d3b1edd40.Counting

/- A derivation with its finite set of initial residues. An unrestricted join with two disjoint sets is treated separately when a child already uses three hits. -/
namespace Veto
open Finset

abbrev Seeds := Finset ℤ

def residue (L : ℕ) (x : ℤ) : ℤ := x % 2^L

def addr (L : ℕ) (x : ℤ) : ℕ := (residue L x).toNat

theorem cast_addr (L : ℕ) (x : ℤ) : (addr L x : ℤ) = residue L x :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem addr_lt (L : ℕ) (x : ℤ) : addr L x < 2^L := by
  have h : (addr L x : ℤ) < (2:ℤ)^L := by
    rw [cast_addr]
    exact Int.emod_lt_of_pos _ (by positivity)
  exact_mod_cast h

def offsets (L : ℕ) (S : Seeds) (x : ℤ) : Seeds :=
  S.image (fun a => residue L (a-x))

inductive Tree (L : ℕ) : ℕ → ℤ → Seeds → Prop
  | leaf (x) : Tree L 0 x {residue L x}
  | stay {t x S} : Tree L t x S → Tree L (t+1) x S
  | branch {t x S D} (p q : Step) : p.1 ≠ q.1 → p.1 < L → q.1 < L →
      Tree L t (x+jump p) S → Tree L t (x+jump q) D →
      (Disjoint S D → S.card ≤ 2 ∧ D.card ≤ 2) →
      Tree L (t+1) x (S ∪ D)

def Cone (T : ℕ) (z : ℤ) (t : ℕ) (x : ℤ) : Prop :=
  t ≤ T ∧ Light (T-t) (x-z)

variable {L T t s d : ℕ} {x y z v : ℤ} {S D A B : Seeds} {P : ℤ → Prop}

theorem res_congr (L : ℕ) (x : ℤ) : residue L x ≡ x [ZMOD 2^L] :=
  Int.emod_emod _ _

theorem res_eq (h : x ≡ y [ZMOD 2^L]) : residue L x = residue L y := h

@[simp] theorem res_res (L : ℕ) (x : ℤ) : residue L (residue L x) = residue L x :=
  res_eq (res_congr _ _)

theorem Cone.self (T : ℕ) (x : ℤ) : Cone T x T x :=
  ⟨le_rfl,by rw [sub_self]; exact Light.zero _⟩

theorem Cone.earlier (h : Cone T z (t+1) x) : Cone T z t x :=
  ⟨Nat.le_of_succ_le h.1,h.2.mono (Nat.sub_le_sub_left (Nat.le_succ _) _)⟩

theorem Cone.child (h : Cone T z (t+1) x) (p : Step) : Cone T z t (x+jump p) := by
  refine ⟨Nat.le_of_succ_le h.1,?_⟩
  rw [add_sub_right_comm]
  have := h.1
  exact (h.2.add (Light.one p)).mono (by omega)

theorem Cone.trans (h : Cone T z t x) (g : Cone t x s y) : Cone T z s y := by
  refine ⟨g.1.trans h.1,?_⟩
  have hh := g.2.add h.2
  rw [sub_add_sub_cancel] at hh
  have := h.1
  have := g.1
  exact hh.mono (by omega)

theorem Tree.nonempty (h : Tree L t x S) : S.Nonempty := by
  induction h with
  | leaf _ => exact singleton_nonempty _
  | stay _ ih => exact ih
  | branch _ _ _ _ _ _ _ _ ih _ => exact ih.mono subset_union_left

theorem Tree.reduced (h : Tree L t x S) : ∀ a ∈ S, residue L a = a := by
  induction h with
  | leaf x => simp
  | stay _ ih => exact ih
  | branch _ _ _ _ _ _ _ _ ih jh =>
    intro a ha
    exact (mem_union.mp ha).elim (ih _) (jh _)

theorem Tree.cut (h : Tree L t x S) (hd : d ≤ t)
    (hP : ∀ y A, Cone t x d y → A ⊆ S → Tree L d y A → P y) :
    Live P (t-d) x := by
  induction h with
  | leaf x =>
    have he : d = 0 := by omega
    subst d
    exact .root (hP _ _ (.self ..) Subset.rfl (.leaf x))
  | @stay t x S h ih =>
    rcases hd.eq_or_lt with he|he
    · subst d
      rw [Nat.sub_self]
      exact .root (hP _ _ (.self ..) Subset.rfl (.stay h))
    rw [show t+1-d = t-d+1 by omega]
    exact .hold (ih (by omega) fun _ _ hc => hP _ _ (((Cone.self _ _).earlier).trans hc))
  | @branch t x S D p q hn hp hq h g hm ih jh =>
    rcases hd.eq_or_lt with he|he
    · subst d
      rw [Nat.sub_self]
      exact .root (hP _ _ (.self ..) Subset.rfl (.branch p q hn hp hq h g hm))
    rw [show t+1-d = t-d+1 by omega]
    apply Live.meet p q hn
    · apply ih (by omega)
      exact fun _ _ hc ha => hP _ _ (((Cone.self _ _).child p).trans hc)
        (ha.trans subset_union_left)
    · apply jh (by omega)
      exact fun _ _ hc ha => hP _ _ (((Cone.self _ _).child q).trans hc)
        (ha.trans subset_union_right)

theorem Tree.initial (h : Tree L t x S) :
    Live (fun z => residue L z ∈ S) t x := by
  apply h.cut (d := 0) (Nat.zero_le _)
  intro y A _ ha hy
  cases hy with
  | leaf _ => exact singleton_subset_iff.mp ha

theorem Tree.single (h : Tree L t x {v}) : x ≡ v [ZMOD 2^L] := by
  apply h.initial.common
  intro z hz
  exact (res_congr L z).symm.trans (by rw [mem_singleton.mp hz])

theorem Tree.single_eq (h : Tree L t x S) (ha : S.card ≤ 1) :
    S = {residue L x} := by
  have hb := card_pos.mpr h.nonempty
  obtain ⟨a,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  have hv := h.reduced a (mem_singleton_self _)
  exact congrArg singleton ((res_eq h.single).trans hv).symm

def Frame (L : ℕ) (S : Seeds) (v : ℤ) (p q : Step) : Prop :=
  p.1 < L ∧ q.1 < L ∧
    S = {residue L (v+jump p),residue L (v+jump q)}

def Close (L : ℕ) (S : Seeds) : Prop := ∃ v p q, Frame L S v p q

theorem Tree.pair (h : Tree L t x S) (hh : 2 ≤ S.card) :
    ∃ A ⊆ S, A.card = 2 ∧ Close L A := by
  induction h with
  | leaf _ => simp at hh
  | stay _ ih => exact ih hh
  | @branch t x A B p q _ hp hq h g _ ih jh =>
    by_cases ha : 2 ≤ A.card
    · obtain ⟨D,hd,hc,he⟩ := ih ha
      exact ⟨D,hd.trans subset_union_left,hc,he⟩
    by_cases hb : 2 ≤ B.card
    · obtain ⟨D,hd,hc,he⟩ := jh hb
      exact ⟨D,hd.trans subset_union_right,hc,he⟩
    have hu := card_union_le A B
    refine ⟨A ∪ B,Subset.rfl,by omega,x,p,q,hp,hq,?_⟩
    rw [h.single_eq (by omega),g.single_eq (by omega)]
    simp

theorem Tree.close (h : Tree L t x S) (hh : S.card = 2) : Close L S := by
  obtain ⟨A,ha,hc,he⟩ := h.pair hh.ge
  rwa [←eq_of_subset_of_card_le ha (hc.trans hh.symm).ge]

end Veto

/- The first derivation crossing a partition in the backward cone has one child from each side. -/
namespace Veto
open Finset

def Mixed (L T : ℕ) (z : ℤ) (A B : Seeds) (t : ℕ) : Prop :=
  ∃ x S, Cone T z t x ∧ Tree L t x S ∧ S ⊆ A ∪ B ∧ ¬S ⊆ A ∧ ¬S ⊆ B

structure Meeting (L T : ℕ) (z : ℤ) (A B : Seeds) (t : ℕ)
    (v : ℤ) (p q : Step) (U V : Seeds) : Prop where
  loc : Cone T z (t+1) v
  smallP : p.1 < L
  smallQ : q.1 < L
  left : Tree L t (v+jump p) U
  right : Tree L t (v+jump q) V
  sideA : U ⊆ A
  sideB : V ⊆ B
  sizeA : U.card ≤ 2
  sizeB : V.card ≤ 2
  prior : ∀ s ≤ t, ∀ x S, Cone T z s x → Tree L s x S → S ⊆ A ∪ B → S ⊆ A ∨ S ⊆ B

variable {L T t s : ℕ} {x z v : ℤ} {A B U V S : Seeds} {p q : Step}

theorem Tree.meeting (h : Tree L T z (A ∪ B)) (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : Disjoint A B) : ∃ t v p q U V, Meeting L T z A B t v p q U V := by
  classical
  have hex : ∃ u, Mixed L T z A B u := by
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    exact ⟨T,z,_,.self ..,h,Subset.rfl,fun hx =>
      disjoint_left.mp hd (hx (mem_union_right _ hb)) hb,
      fun hx => disjoint_left.mp hd ha (hx (mem_union_left _ ha))⟩
  obtain ⟨x,S,hc,hs,ht,hl,hr⟩ := Nat.find_spec hex
  have hpre : ∀ s < Nat.find hex, ∀ y D, Cone T z s y → Tree L s y D → D ⊆ A ∪ B →
      D ⊆ A ∨ D ⊆ B := by
    intro s hle y D hz hy hh
    by_contra! hn
    exact Nat.find_min hex hle ⟨_,_,hz,hy,hh,hn.1,hn.2⟩
  generalize Nat.find hex = k at hs hc hpre
  cases hs with
  | leaf x =>
    rcases mem_union.mp (singleton_subset_iff.mp ht) with he|he
    · exact False.elim (hl (singleton_subset_iff.mpr he))
    · exact False.elim (hr (singleton_subset_iff.mpr he))
  | @stay t x S h' =>
    exact False.elim ((hpre t (by omega) _ _ hc.earlier h' ht).elim hl hr)
  | @branch t x S D p q hne hp hq h₁ h₂ hm =>
    have prior : ∀ s ≤ t, ∀ y E, Cone T z s y → Tree L s y E → E ⊆ A ∪ B →
        E ⊆ A ∨ E ⊆ B := fun s hh => hpre s (by omega)
    obtain ⟨hs,hd'⟩ := union_subset_iff.mp ht
    rcases prior t le_rfl _ _ (hc.child p) h₁ hs with hu|hu <;>
      rcases prior t le_rfl _ _ (hc.child q) h₂ hd' with hv|hv
    · exact False.elim (hl (union_subset hu hv))
    · have hsz := hm (hd.mono hu hv)
      exact ⟨t,x,p,q,S,D,hc,hp,hq,h₁,h₂,hu,hv,hsz.1,hsz.2,prior⟩
    · have hsz := hm (hd.symm.mono hu hv)
      exact ⟨t,x,q,p,D,S,hc,hq,hp,h₂,h₁,hv,hu,hsz.2,hsz.1,prior⟩
    · exact False.elim (hr (union_subset hu hv))

theorem Meeting.cloud (h : Meeting L T z A B t v p q U V)
    (ht : Tree L T z (A ∪ B)) {C D : Zone}
    (hl : ∀ x S, Cone T z t x → Tree L t x S → S ⊆ A → Quiet L C 8 (x-v))
    (hr : ∀ x S, Cone T z t x → Tree L t x S → S ⊆ B → Quiet L D 8 (x-v)) :
    Cloud L (T-t) C D (z-v) := by
  have hle := h.loc.1
  constructor
  · have h₁ : Live (fun x => Quiet L C 8 (x-v) ∨ Quiet L D 8 (x-v)) (T-t) z := by
      apply ht.cut (by omega)
      intro x S hx hs hS
      exact (h.prior t le_rfl _ _ hx hS hs).imp (hl x S hx hS) (hr x S hx hS)
    apply (h₁.translate v).lift
    intro y hy
    simpa using hy
  · have hn := h.loc.2.neg
    rw [neg_sub] at hn
    obtain ⟨l,hl,he⟩ := hn
    exact ⟨l,by omega,by rw [he]⟩

theorem Tree.under_one (h : Tree L t x S) (hs : S ⊆ {v}) :
    S = {v} ∧ x ≡ v [ZMOD 2^L] := by
  have he : S = {v} := by
    have := card_pos.mpr h.nonempty
    exact eq_of_subset_of_card_le hs (by rw [card_singleton]; omega)
  subst S
  exact ⟨rfl,h.single⟩

theorem one_relative {a : ℤ} (h : Tree L t (v+jump p) S) (hs : S ⊆ {a})
    (h' : Tree L s x U) (hu : U ⊆ {a}) {C : Zone} (hc : p.1 ∈ ink C) :
    Quiet L C 8 (x-v) := by
  have hm := ((h'.under_one hu).2.trans (h.under_one hs).2.symm).sub_right v
  apply ((Quiet.jump p hc).mono Subset.rfl (by decide : 1 ≤ 8)).shift
  simpa using hm

end Veto

/- The growing intervals carried by a pair and by a pair that has met a third hit. -/
namespace Veto
open Finset

def trio (p q r s : Step) (c t : ℕ) :=
  grow (mark p q) (c+t) ∪ mark r s

def quartet (p q r s a b : Step) (c t u : ℕ) :=
  grow (trio p q r s c t) (c+(u-t)) ∪ mark a b

variable {L T t u c : ℕ} {x v z m d : ℤ} {A B S D U V : Seeds} {p q r s a b : Step}

theorem Frame.leaf (h : Frame L A m p q) (he : residue L x ∈ A) :
    x-m ≡ jump p [ZMOD 2^L] ∨ x-m ≡ jump q [ZMOD 2^L] := by
  rw [h.2.2,mem_insert,mem_singleton] at he
  rcases he with hp|hq
  · have hu : x ≡ m+jump p [ZMOD 2^L] := hp
    exact Or.inl (by simpa using hu.sub_right m)
  · have hu : x ≡ m+jump q [ZMOD 2^L] := hq
    exact Or.inr (by simpa using hu.sub_right m)

theorem Frame.start (h : Frame L A m p q) (ht : Tree L t x S) (hs : S ⊆ A) :
    Live (Quiet L (mark p q) 1) t (x-m) := by
  apply (ht.initial.translate m).lift
  intro y hy
  rcases h.leaf (hs hy) with e|e
  · rw [add_sub_cancel_right] at e
    exact (Quiet.jump p (by simp [ink_mark])).shift e
  · rw [add_sub_cancel_right] at e
    exact (Quiet.jump q (by simp [ink_mark])).shift e

theorem Frame.spread (h : Frame L A m p q) (ht : Tree L t x S) (hs : S ⊆ A)
    (hc : 1+t < 2^c) : Quiet L (grow (mark p q) (c+t)) 1 (x-m) := by
  simpa using (h.start ht hs).spread (v := 0) (fun y h' => by simpa) hc

theorem Frame.cloud (h : Frame L A m p q) (ht : Tree L t x S) (hs : S ⊆ A) :
    Cloud L t (mark p q) (mark p q) (x-m) := by
  constructor
  · apply (h.start ht hs).lift
    exact fun _ hh => Or.inl (hh.mono Subset.rfl (by decide))
  obtain ⟨l,hl,he⟩ := ht.initial.trail
  rcases h.leaf (hs he) with h₁|h₁
  · refine ⟨p::reverseSteps l,by simp; omega,?_⟩
    rw [disp_cons, reverse_disp, ←sub_eq_add_neg]
    simpa [add_sub_right_comm] using h₁.sub_right (disp l)
  · refine ⟨q::reverseSteps l,by simp; omega,?_⟩
    rw [disp_cons, reverse_disp, ←sub_eq_add_neg]
    simpa [add_sub_right_comm] using h₁.sub_right (disp l)

theorem reposition {C : Zone} (hy : Quiet L C 1 (x-m))
    (hv : Quiet L C 1 (v+jump r-m)) (hz : r.1 ∈ ink (mark r s)) :
    Quiet L (C ∪ mark r s) 8 (x-v) := by
  have h₁ := (hy.sub hv).mono (subset_union_left (s₂ := mark r s)) le_rfl
  have h₂ := (Quiet.jump (L := L) r hz).mono (subset_union_right (s₁ := C)) le_rfl
  have hh := (h₁.add h₂).mono Subset.rfl (by decide : 1+1+1 ≤ 8)
  rwa [show x-m-(v+jump r-m)+jump r = x-v by ring] at hh

theorem Frame.relative (h : Frame L A m p q) (hc : 1+t < 2^c)
    (hu : Tree L t (v+jump r) U) (hs : U ⊆ A)
    (hx : Tree L t x S) (ha : S ⊆ A) (s : Step) :
    Quiet L (trio p q r s c t) 8 (x-v) :=
  reposition (h.spread hx ha hc) (h.spread hu hs hc) (by simp [ink_mark])

theorem Meeting.triple (g : Meeting L T z A {d} t v r s U V)
    (h : Frame L A m p q) (hc : 1+t < 2^c) (ht : Tree L T z (A ∪ {d})) :
    Cloud L (T-t) (trio p q r s c t) (trio p q r s c t) (z-v) := by
  apply g.cloud ht
  · exact fun _ _ _ hx hs => h.relative hc g.left g.sideA hx hs s
  · exact fun _ _ _ hx hs => one_relative g.right g.sideB hx hs (by simp [trio,ink_mark])

theorem Meeting.pairs (g : Meeting L T z A B t v r s U V)
    (h : Frame L A m p q) (h' : Frame L B d a b) (hc : 1+t < 2^c)
    (ht : Tree L T z (A ∪ B)) :
    Cloud L (T-t) (trio p q r s c t) (trio a b s r c t) (z-v) := by
  apply g.cloud ht
  · exact fun _ _ _ hx hs => h.relative hc g.left g.sideA hx hs s
  · exact fun _ _ _ hx hs => h'.relative hc g.right g.sideB hx hs r

theorem Meeting.early (g : Meeting L T z A {d} t v r s U V)
    (h : Frame L A m p q) (hc : 1+t < 2^c)
    (hx : Cone T z t x) (ht : Tree L t x S) (hs : S ⊆ A ∪ {d}) :
    Quiet L (trio p q r s c t) 8 (x-v) := by
  rcases g.prior t le_rfl _ _ hx ht hs with h'|h'
  · exact h.relative hc g.left g.sideA ht h' s
  · exact one_relative g.right g.sideB ht h' (by simp [trio,ink_mark])

theorem Meeting.grown (g : Meeting L T z A {d} t v r s U V)
    (h : Frame L A m p q) (hc : u+8 < 2^c) (htu : t ≤ u)
    (hx : Cone T z u x) (ht : Tree L u x S) (hs : S ⊆ A ∪ {d}) :
    Quiet L (grow (trio p q r s c t) (c+(u-t))) 1 (x-v) := by
  have hw : Live (fun y => Quiet L (trio p q r s c t) 8 (y-v)) (u-t) x := by
    apply ht.cut htu
    exact fun _ _ hy hyS hyT => g.early h (by omega) (hx.trans hy) hyT (hyS.trans hs)
  exact hw.spread (fun _ hh => hh) (by omega : 8+(u-t) < 2^c)

theorem mark_flip (p q : Step) : mark p q = mark q p := by
  ext; simp only [mark,mem_insert,mem_singleton]; tauto

theorem trio_card (p q r s : Step) (c t : ℕ) : (trio p q r s c t).card ≤ 4 :=
  (card_union_le _ _).trans (Nat.add_le_add ((grow_card _ _).trans (mark_card _ _)) (mark_card _ _))

theorem trio_len (p q r s : Step) (c t : ℕ) :
    (ink (trio p q r s c t)).card ≤ 2*(c+t+1)+2 := by
  rw [trio,ink_union]
  exact (card_union_le _ _).trans (Nat.add_le_add (grow_len _ _ _) (mark_len _ _))

theorem both_card (p q r s a b : Step) (c t : ℕ) :
    (trio p q r s c t ∪ trio a b s r c t).card ≤ 6 := by
  unfold trio
  rw [mark_flip s r, show ∀ X Y Z : Zone, X ∪ Z ∪ (Y ∪ Z) = X ∪ Y ∪ Z from
    fun X Y Z => by ext; simp only [mem_union]; tauto]
  apply (card_union_le _ _).trans
  apply Nat.add_le_add _ (mark_card _ _)
  exact (card_union_le _ _).trans
    (Nat.add_le_add ((grow_card _ _).trans (mark_card _ _)) ((grow_card _ _).trans (mark_card _ _)))

theorem quartet_card (p q r s a b : Step) (c t u : ℕ) :
    (quartet p q r s a b c t u).card ≤ 6 :=
  (card_union_le _ _).trans (Nat.add_le_add ((grow_card _ _).trans (trio_card ..)) (mark_card _ _))

theorem quartet_len (p q r s a b : Step) (c t u : ℕ) :
    (ink (quartet p q r s a b c t u)).card ≤ 2*(c+t+(c+(u-t))+1)+2*(c+(u-t)+1)+2 := by
  rw [quartet, trio,grow_union,grow_twice,ink_union,ink_union]
  apply (card_union_le _ _).trans
  exact Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (grow_len _ _ _) (grow_len _ _ _))) (mark_len _ _)

end Veto

/- Classifying a four-hit derivation by the order in which its hits first interact. -/
namespace Veto
open Finset

structure Pin where
  m : ℤ
  p : Step
  q : Step
  deriving Inhabited

structure Link where
  t : ℕ
  v : ℤ
  p : Step
  q : Step
  U : Seeds
  V : Seeds
  deriving Inhabited

def Pin.onPair (f : Pin) (L : ℕ) (A : Seeds) := Frame L A f.m f.p f.q
def Link.onCut (g : Link) (L T : ℕ) (z : ℤ) (A B : Seeds) :=
  Meeting L T z A B g.t g.v g.p g.q g.U g.V

def Link.flip (g : Link) : Link := ⟨g.t,g.v,g.q,g.p,g.V,g.U⟩
def Link.sites (g : Link) := g.U ∪ g.V

structure Joint (L : ℕ) (g : Link) : Prop where
  low : g.p.1 < L
  high : g.q.1 < L
  left : Tree L g.t (g.v+jump g.p) g.U
  right : Tree L g.t (g.v+jump g.q) g.V
  apart : Disjoint g.U g.V

variable {L T t c : ℕ} {x z d e : ℤ} {A B S : Seeds} {f f' : Pin} {g h : Link}

theorem Link.onCut.joint (hg : g.onCut L T z A B) (hd : Disjoint A B) : Joint L g :=
  ⟨hg.smallP,hg.smallQ,hg.left,hg.right,hd.mono hg.sideA hg.sideB⟩

theorem Joint.flip (hg : Joint L g) : Joint L g.flip :=
  ⟨hg.high,hg.low,hg.right,hg.left,hg.apart.symm⟩

theorem Tree.link (ht : Tree L T z (A ∪ B)) (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : Disjoint A B) : ∃ g : Link, g.onCut L T z A B := by
  obtain ⟨t,v,p,q,U,V,hh⟩ := ht.meeting ha hb hd
  exact ⟨⟨t,v,p,q,U,V⟩,hh⟩

theorem Close.pin (h : Close L A) : ∃ f : Pin, f.onPair L A := by
  obtain ⟨m,p,q,he⟩ := h
  exact ⟨⟨m,p,q⟩,he⟩

theorem Tree.triple (ht : Tree L T z S) (h3 : S.card = 3) :
    ∃ (A : Seeds) (d : ℤ) (f : Pin) (g : Link),
      S = A ∪ {d} ∧ f.onPair L A ∧ g.onCut L T z A {d} := by
  obtain ⟨A,ha,hc,hp⟩ := ht.pair (by omega)
  obtain ⟨d,hd⟩ := card_eq_one.mp ((card_sdiff_of_subset ha).trans (by omega))
  have he : A ∪ {d} = S := hd ▸ union_sdiff_of_subset ha
  have hdis : Disjoint A ({d}:Seeds) := hd ▸ disjoint_sdiff (t := S)
  obtain ⟨f,hf⟩ := hp.pin
  obtain ⟨g,hg⟩ := (show Tree L T z (A ∪ {d}) from he.symm ▸ ht).link
    (card_pos.mp (by omega)) (singleton_nonempty _) hdis
  exact ⟨A,d,f,g,he.symm,hf,hg⟩

theorem first_restrict (hg : g.onCut L T z (A ∪ {e}) {d})
    (hh : h.onCut L T z (A ∪ {d}) {e}) (hge : g.t ≤ h.t)
    (hde : d ≠ e) (hfar : ¬Close L {d,e}) :
    g.onCut L T z A {d} := by
  have hs : g.U ⊆ (A ∪ {d}) ∪ {e} :=
    hg.sideA.trans (union_subset (subset_union_left.trans subset_union_left) subset_union_right)
  have hu : g.U ⊆ A := by
    rcases hh.prior g.t hge _ _ (hg.loc.child g.p) hg.left hs with h|h
    · intro y hy
      rcases mem_union.mp (h hy) with hy'|hy'
      · exact hy'
      rcases mem_union.mp (hg.sideA hy) with hy''|hy''
      · exact hy''
      exact False.elim (hde ((mem_singleton.mp hy').symm.trans (mem_singleton.mp hy'')))
    · have hp := (hg.left.under_one h).2
      have hq := (hg.right.under_one hg.sideB).2
      apply False.elim
      apply hfar
      refine ⟨g.v,g.q,g.p,hg.smallQ,hg.smallP,?_⟩
      have he := hg.left.reduced e (by rw [(hg.left.under_one h).1];simp)
      have hd := hg.right.reduced d (by rw [(hg.right.under_one hg.sideB).1];simp)
      rw [res_eq hp,res_eq hq,he,hd]
  refine ⟨hg.loc,hg.smallP,hg.smallQ,hg.left,hg.right,hu,hg.sideB,hg.sizeA,hg.sizeB,?_⟩
  intro u hle y D hc ht hd
  have he : D ⊆ (A ∪ {d}) ∪ {e} := hd.trans subset_union_left
  have he' : D ⊆ (A ∪ {e}) ∪ {d} := by rw [union_right_comm];exact he
  rcases hg.prior u hle _ _ hc ht he' with ha|ha
  · refine Or.inl ?_
    intro a hx
    rcases mem_union.mp (ha hx) with hy|hy
    · exact hy
    rcases mem_union.mp (hd hx) with hz|hz
    · exact hz
    exact False.elim (hde ((mem_singleton.mp hz).symm.trans (mem_singleton.mp hy)))
  · exact Or.inr ha

def TwoPairs (L T : ℕ) (z : ℤ) (S : Seeds) : Prop :=
  ∃ (A B : Seeds) (f f' : Pin) (g : Link),
    S = A ∪ B ∧ f.onPair L A ∧ f'.onPair L B ∧ g.onCut L T z A B

def InSeries (L T : ℕ) (z : ℤ) (S : Seeds) : Prop :=
  ∃ (A : Seeds) (d e : ℤ) (f : Pin) (g h : Link),
    S = A ∪ {d} ∪ {e} ∧ f.onPair L A ∧ g.onCut L T z A {d} ∧
    h.onCut L T z (A ∪ {d}) {e} ∧ g.t ≤ h.t

theorem Tree.four (ht : Tree L T z S) (h4 : S.card = 4) :
    TwoPairs L T z S ∨ InSeries L T z S := by
  obtain ⟨A,ha,hc,hp⟩ := ht.pair (by omega)
  have hB : (S \ A).card = 2 := (card_sdiff_of_subset ha).trans (by omega)
  have hA := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨f,hf⟩ := hp.pin
  have he := union_sdiff_of_subset ha
  by_cases hh : Close L (S \ A)
  · obtain ⟨f',hf'⟩ := hh.pin
    have h₁ : Tree L T z (A ∪ S \ A) := by rwa [he]
    obtain ⟨g,hg⟩ := h₁.link hA (card_pos.mp (by omega)) disjoint_sdiff
    exact Or.inl ⟨A,S \ A,f,f',g,he.symm,hf,hf',hg⟩
  right
  obtain ⟨d,e,hne,hd⟩ := card_eq_two.mp hB
  rw [hd] at he hh
  have hd' : d ∉ A := notMem_sdiff_of_mem_right.mt (by rw [hd];simp)
  have he' : e ∉ A := notMem_sdiff_of_mem_right.mt (by rw [hd];simp)
  have hde : A ∪ {d} ∪ {e} = S := by
    rw [union_assoc,union_singleton, pair_comm e d]
    exact he
  have hed : A ∪ {e} ∪ {d} = S := by rw [union_right_comm]; exact hde
  obtain ⟨g,hg⟩ := (show Tree L T z (A ∪ {e} ∪ {d}) by rwa [hed]).link
    (hA.mono subset_union_left) (singleton_nonempty _) (by simp [hd',hne])
  obtain ⟨j,hj⟩ := (show Tree L T z (A ∪ {d} ∪ {e}) by rwa [hde]).link
    (hA.mono subset_union_left) (singleton_nonempty _) (by simp [he',Ne.symm hne])
  rcases le_total g.t j.t with h|h
  · exact ⟨A,d,e,f,g,j,hde.symm,hf,first_restrict hg hj h hne hh,hj,h⟩
  · have h' : ¬Close L {e,d} := by rwa [pair_comm]
    exact ⟨A,e,d,f,j,g,hed.symm,hf,first_restrict hj hg h hne.symm h',hg,h⟩

end Veto

/- Changing base points. Aligning two descriptions at a shared element requires only bounded extra information. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

theorem Link.onCut.series {L T c : ℕ} {z d e : ℤ} {A : Seeds} {f : Pin} {g h : Link}
    (hg : g.onCut L T z A {d}) (hh : h.onCut L T z (A ∪ {d}) {e}) (ht : g.t ≤ h.t)
    (hf : f.onPair L A) (hc : h.t+8 < 2^c) (hs : Tree L T z (A ∪ {d} ∪ {e})) :
    let D := quartet f.p f.q g.p g.q h.p h.q c g.t h.t
    Cloud L (T-h.t) D D (z-h.v) := by
  apply Meeting.cloud hh hs
  · intro x S hx hS hA
    exact reposition (Meeting.grown hg hf hc ht hx hS hA)
      (Meeting.grown hg hf hc ht (hh.loc.child h.p) hh.left hh.sideA) (by simp [ink_mark])
  · exact fun _ _ _ hS hA => one_relative hh.right hh.sideB hS hA (by simp [quartet,ink_mark])

def Around (S : Ω → Seeds) (x : Ω → ℤ) (a : Ω → ℕ) :=
  Cost (fun ω => offsets (width ω.1) (S ω) (x ω)) a

variable {S D : Ω → Seeds} {x y d : Ω → ℤ} {a b : Ω → ℕ}

theorem Around.mono (h : Around S x a) (hle : ∀ᶠ ω in usual.toFilter, a ω ≤ b ω) :
    Around S x b := Cost.mono h hle

theorem Around.relax (h : Around S x a) {k : ℕ}
    (hle : ∀ᶠ ω in usual.toFilter, a ω ≤ b ω + k*(ω.1+1)) : Around S x b :=
  Cost.relax h hle

theorem Around.congr (h : Around S x a) (he : ∀ᶠ ω in usual.toFilter, S ω = D ω) :
    Around D x a := by
  apply Cost.congr h
  filter_upwards [he] with ω h
  rw [h]

theorem Around.union (h : Around S x a) (g : Around D x b) :
    Around (fun ω => S ω ∪ D ω) x (fun ω => a ω + b ω) := by
  apply Cost.congr (Cost.union h g)
  exact Eventually.of_forall fun ω => (image_union ..).symm

theorem Around.move (h : Around S x a)
    (g : Cost (fun ω => residue (width ω.1) (y ω-x ω)) b) :
    Around S y (fun ω => a ω+b ω) := by
  apply Cost.congr (Cost.image₂ h g (fun w u z => offsets (width w) u z))
  apply Eventually.of_forall
  intro ω
  unfold offsets
  rw [image_image]
  apply image_congr
  intro u _
  simp only [Function.comp_apply]
  exact (res_eq ((res_congr _ _).sub (res_congr _ _))).trans (by ring_nf)

theorem Around.select (h : Around S x a) {k : ℕ}
    (hm : ∀ᶠ ω in usual.toFilter, d ω ∈ S ω)
    (hs : ∀ᶠ ω in usual.toFilter, (S ω).card ≤ k) :
    Cost (fun ω => (offsets (width ω.1) (S ω) (x ω), residue (width ω.1) (d ω-x ω))) a := by
  apply Cost.booklet (b := fun _ => 0) h (fun _ s => s.image fun z => (s,z)) (D := 10000*k)
  · filter_upwards [hm] with ω he
    exact mem_image_of_mem _ (mem_image_of_mem _ he)
  · filter_upwards [hs] with ω he
    apply le_trans (b := (2:ℝ)^k)
    · norm_cast
      exact card_image_le.trans (card_image_le.trans (he.trans Nat.lt_two_pow_self.le))
    · exact (pow2_upper k).trans (base_mono (by rw [Nat.mul_succ];omega))

theorem offsets_align (L : ℕ) (A : Seeds) (x y d : ℤ) :
    offsets L (offsets L A x) (residue L (d-x) - residue L (d-y)) = offsets L A y := by
  unfold offsets
  rw [image_image]
  apply image_congr
  intro u _
  simp only [Function.comp_apply]
  exact (res_eq ((res_congr _ _).sub ((res_congr _ _).sub (res_congr _ _)))).trans (by ring_nf)

theorem Around.align (h : Around S x a) (g : Around D y b)
    (hm : ∀ᶠ ω in usual.toFilter,
      (S ω).card ≤ 8 ∧ (D ω).card ≤ 8 ∧ ∃ d, d ∈ S ω ∧ d ∈ D ω) :
    Around S y (fun ω => a ω+b ω) ∧ Around (fun ω => S ω ∪ D ω) y (fun ω => a ω+b ω) := by
  obtain ⟨d,hd⟩ := pick (hm.mono fun _ hh => hh.2.2)
  have hc := h.select (hd.mono fun _ h' => h'.1) (hm.mono fun _ h' => h'.1)
  have hc' := g.select (hd.mono fun _ h' => h'.2) (hm.mono fun _ h' => h'.2.1)
  constructor
  · apply Cost.congr (hc.image₂ hc' (fun w p q => offsets (width w) p.1 (p.2-q.2)))
    exact Eventually.of_forall fun _ => offsets_align ..
  · apply Cost.congr (hc.image₂ hc' (fun w p q => offsets (width w) p.1 (p.2-q.2) ∪ q.1))
    apply Eventually.of_forall
    intro ω
    rw [offsets_align]
    exact (image_union ..).symm

end
end Veto

/- Relative positions of singletons and pairs. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

variable {p q : Ω → Step} {f : Ω → Pin} {g : Ω → Link}
  {A S : Ω → Seeds} {x v d : Ω → ℤ} {t : Ω → ℕ} {a : Ω → ℕ}

theorem cheap_step (h : ∀ᶠ ω in usual.toFilter, (p ω).1 < width ω.1) : Tiny p :=
  (Tiny.index (x := fun ω => (p ω).1) (h.mono fun _ he => he.le)).pair
    (Tiny.bool fun ω => (p ω).2)

theorem cheap_mark (h : Tiny p) (g : Tiny q) : Tiny (fun ω => mark (p ω) (q ω)) :=
  (h.pair g).map (fun _ u => mark u.1 u.2)

theorem Around.shift (h : Around S (fun ω => v ω+jump (p ω)) a)
    (hp : Tiny p) : Around S v a := by
  apply Around.move h (b := fun _ => 0)
  apply Cost.congr (hp.map (fun w p => residue (width w) (-jump p)))
  exact Eventually.of_forall fun _ => by simp

theorem Around.one (h : ∀ᶠ ω in usual.toFilter, Tree (width ω.1) (t ω) (x ω) (S ω))
    (hc : ∀ᶠ ω in usual.toFilter, (S ω).card ≤ 1) :
    Around S x (fun _ => 0) := by
  apply Cost.congr (Tiny.param fun w => ({residue (width w) 0} : Seeds))
  filter_upwards [h,hc] with ω he hk
  rw [he.single_eq hk,offsets,image_singleton]
  have hi := (res_congr (width ω.1) (x ω)).sub_right (x ω)
  rw [res_eq hi,sub_self]

theorem pair_markers (h : ∀ᶠ ω in usual.toFilter, (f ω).onPair (width ω.1) (A ω)) :
    Tiny (fun ω => (f ω).p) ∧ Tiny (fun ω => (f ω).q) :=
  ⟨cheap_step (h.mono fun _ he => he.1),cheap_step (h.mono fun _ he => he.2.1)⟩

theorem Around.frame (h : ∀ᶠ ω in usual.toFilter, (f ω).onPair (width ω.1) (A ω))
    (ht : ∀ᶠ ω in usual.toFilter, t ω ≤ rounds ω.1)
    (hs : ∀ᶠ ω in usual.toFilter, Tree (width ω.1) (t ω) (x ω) (S ω) ∧ S ω ⊆ A ω) :
    Around A x (fun ω => 15240*t ω) := by
  obtain ⟨hp,hq⟩ := pair_markers h
  have hm : Around A (fun ω => (f ω).m) (fun _ => 0) := by
    apply Cost.congr ((hp.pair hq).map (fun w u =>
      ({residue (width w) (jump u.1),residue (width w) (jump u.2)} : Seeds)))
    filter_upwards [h] with ω he
    rw [he.2.2,offsets,image_insert,image_singleton]
    have hv (p : Step) := (res_congr (width ω.1) ((f ω).m+jump p)).sub_right (f ω).m
    rw [res_eq (hv _),res_eq (hv _),add_sub_cancel_left,add_sub_cancel_left]
  apply (hm.move (y := x) (b := fun ω => 15240*t ω) _).mono
  · exact Eventually.of_forall (fun ω => by simp)
  apply price_pair (cheap_mark hp hq) ht
  · filter_upwards [h,hs] with ω he hw
    exact Frame.cloud he hw.1 hw.2
  · exact Eventually.of_forall fun _ => mark_card ..
  · exact Eventually.of_forall fun _ => mark_len ..

theorem Around.two (h : ∀ᶠ ω in usual.toFilter, Tree (width ω.1) (t ω) (x ω) (S ω))
    (ht : ∀ᶠ ω in usual.toFilter, t ω ≤ rounds ω.1)
    (hc : ∀ᶠ ω in usual.toFilter, (S ω).card ≤ 2) :
    Around S x (fun ω => 15240*t ω) := by
  rcases dichotomy (fun ω => (S ω).card ≤ 1) with h'|h'
  · exact (Around.one h h').mono (Eventually.of_forall fun _ => Nat.zero_le _)
  have hh : ∀ᶠ ω in usual.toFilter, ∃ f : Pin, f.onPair (width ω.1) (S ω) := by
    filter_upwards [h,hc,h'] with ω he hl hu
    exact (he.close (by omega)).pin
  obtain ⟨f,hf⟩ := pick hh
  exact Around.frame hf ht (h.mono fun _ he => ⟨he,Subset.rfl⟩)

theorem Around.sole (h : ∀ᶠ ω in usual.toFilter,
    Tree (width ω.1) (t ω) (v ω+jump (p ω)) (S ω) ∧ S ω ⊆ {d ω})
    (hp : Tiny p) : Around (fun ω => {d ω}) v (fun _ => 0) := by
  apply Around.shift (p := p) _ hp
  apply (Around.one (h.mono fun _ he => he.1) _).congr
  · exact h.mono fun _ he => (he.1.under_one he.2).1
  · filter_upwards [h] with ω he
    rw [(he.1.under_one he.2).1,card_singleton]

end
end Veto

/- Cost at a first encounter and the displacement of the root from that encounter. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

variable {T : Ω → ℕ} {f f' : Ω → Pin} {g h : Ω → Link}
    {S A B : Ω → Seeds} {z d e : Ω → ℤ}

def trailZone (w : ℕ) (f : Pin) (g : Link) := trio f.p f.q g.p g.q (cap w) g.t

theorem cut_props (hg : ∀ᶠ ω in usual.toFilter,
    (g ω).onCut (width ω.1) (T ω) (z ω) (A ω) (B ω)) :
    Tiny (fun ω => (g ω).p) ∧ Tiny (fun ω => (g ω).q) ∧
      ∀ᶠ ω in usual.toFilter, (g ω).t ≤ T ω :=
  ⟨cheap_step (hg.mono fun _ he => he.smallP),cheap_step (hg.mono fun _ he => he.smallQ),
    hg.mono fun _ he => Nat.le_of_succ_le he.loc.1⟩

theorem cheap_zone (hf : ∀ᶠ ω in usual.toFilter, (f ω).onPair (width ω.1) (A ω))
    (hp : Tiny (fun ω => (g ω).p)) (hq : Tiny (fun ω => (g ω).q))
    (ht : ∀ᶠ ω in usual.toFilter, (g ω).t ≤ rounds ω.1) :
    Tiny (fun ω => trailZone ω.1 (f ω) (g ω)) := by
  obtain ⟨hr,hs⟩ := pair_markers hf
  exact (((hr.pair hs).pair (hp.pair hq)).pair (Tiny.small ht)).map
    (fun w a => trio a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 (cap w) a.2)

theorem Around.contact (hf : ∀ᶠ ω in usual.toFilter, (f ω).onPair (width ω.1) (A ω))
    (hg : ∀ᶠ ω in usual.toFilter, (g ω).onCut (width ω.1) (T ω) (z ω) (A ω) {d ω})
    (ht : ∀ᶠ ω in usual.toFilter, (g ω).t ≤ rounds ω.1) :
    Around (fun ω => A ω ∪ {d ω}) (fun ω => (g ω).v) (fun ω => 15240*(g ω).t) := by
  obtain ⟨hp,hq,_⟩ := cut_props hg
  have ha := (Around.frame hf ht (hg.mono fun _ he => ⟨he.left,he.sideA⟩)).shift hp
  have hb := Around.sole (d := d) (v := fun ω => (g ω).v) (t := fun ω => (g ω).t)
    (S := fun ω => (g ω).V) (hg.mono fun _ he => ⟨he.right,he.sideB⟩) hq
  exact (ha.union hb).mono (Eventually.of_forall fun ω => by simp only [Nat.add_zero,le_refl])

theorem Around.triad (hf : ∀ᶠ ω in usual.toFilter, (f ω).onPair (width ω.1) (A ω))
    (hg : ∀ᶠ ω in usual.toFilter, (g ω).onCut (width ω.1) (T ω) (z ω) (A ω) {d ω})
    (ht : ∀ᶠ ω in usual.toFilter, T ω ≤ rounds ω.1)
    (hs : ∀ᶠ ω in usual.toFilter, Tree (width ω.1) (T ω) (z ω) (A ω ∪ {d ω})) :
    Around (fun ω => A ω ∪ {d ω}) z (fun ω => 27660*T ω) := by
  obtain ⟨hp,hq,hu⟩ := cut_props hg
  have htg := hu.and ht |>.mono fun _ he => he.1.trans he.2
  have hm := Around.contact hf hg htg
  have hx := cheap_zone hf hp hq htg
  have he : Cost (fun ω => residue (width ω.1) (z ω-(g ω).v))
      (fun ω => 6204*(2*(cap ω.1+(g ω).t+1)+2)+27649*(T ω-(g ω).t)) := by
    apply price_three (t := fun ω => T ω-(g ω).t)
      (r := fun ω => 2*(cap ω.1+(g ω).t+1)+2) hx
    · exact ht.mono fun _ h => (Nat.sub_le ..).trans h
    · filter_upwards [hf,hg,htg,hs] with ω h₁ h₂ h₃ h₄
      have := cap_ok h₃
      exact Meeting.triple h₂ h₁ (by omega) h₄
    · exact Eventually.of_forall fun ω => trio_card ..
    · exact Eventually.of_forall fun ω => trio_len ..
  apply (hm.move he).relax (k := 100000)
  filter_upwards [hu] with ω hle
  unfold cap
  omega

theorem Around.parallel (hf : ∀ᶠ ω in usual.toFilter, (f ω).onPair (width ω.1) (A ω))
    (hf' : ∀ᶠ ω in usual.toFilter, (f' ω).onPair (width ω.1) (B ω))
    (hg : ∀ᶠ ω in usual.toFilter, (g ω).onCut (width ω.1) (T ω) (z ω) (A ω) (B ω))
    (ht : ∀ᶠ ω in usual.toFilter, T ω ≤ rounds ω.1)
    (hs : ∀ᶠ ω in usual.toFilter, Tree (width ω.1) (T ω) (z ω) (A ω ∪ B ω)) :
    Around (fun ω => A ω ∪ B ω) z (fun ω => 39600*T ω) := by
  obtain ⟨hp,hq,hu⟩ := cut_props hg
  have htg := hu.and ht |>.mono fun _ he => he.1.trans he.2
  have ha := (Around.frame hf htg (hg.mono fun _ he => ⟨he.left,he.sideA⟩)).shift hp
  have hb := (Around.frame hf' htg (hg.mono fun _ he => ⟨he.right,he.sideB⟩)).shift hq
  have hx := cheap_zone hf hp hq htg
  have hy := cheap_zone (g := fun ω => (g ω).flip) hf' hq hp htg
  let r := fun ω : Ω => 2*(cap ω.1+(g ω).t+1)+2
  have he : Cost (fun ω => residue (width ω.1) (z ω-(g ω).v))
      (fun ω => 2888*r ω+1586*r ω+39480*(T ω-(g ω).t)) := by
    apply price_four (t := fun ω => T ω-(g ω).t) (r := r) hx hy
    · exact ht.mono fun _ h => (Nat.sub_le ..).trans h
    · filter_upwards [hf,hf',hg,htg,hs] with ω h₁ h₀ h₂ h₃ h₄
      have := cap_ok h₃
      exact Meeting.pairs h₂ h₁ h₀ (by omega) h₄
    · exact Eventually.of_forall fun ω => both_card ..
    · exact Eventually.of_forall fun ω => ⟨trio_len ..,trio_len ..⟩
  apply ((ha.union hb).move he).relax (k := 100000)
  filter_upwards [hu] with ω hle
  dsimp only [r,cap]
  omega

end
end Veto

/- At the last encounter the earlier three sites can be recovered by aligning at any shared site. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

variable {T : Ω → ℕ} {f f' : Ω → Pin} {g h : Ω → Link}
    {S A B : Ω → Seeds} {z d e : Ω → ℤ}

theorem Around.serial (hf : ∀ᶠ ω in usual.toFilter, (f ω).onPair (width ω.1) (A ω))
    (hg : ∀ᶠ ω in usual.toFilter, (g ω).onCut (width ω.1) (T ω) (z ω) (A ω) {d ω})
    (hh : ∀ᶠ ω in usual.toFilter, (h ω).onCut (width ω.1) (T ω) (z ω) (A ω ∪ {d ω}) {e ω})
    (hl : ∀ᶠ ω in usual.toFilter, (g ω).t ≤ (h ω).t)
    (ht : ∀ᶠ ω in usual.toFilter, T ω ≤ rounds ω.1)
    (hs : ∀ᶠ ω in usual.toFilter, Tree (width ω.1) (T ω) (z ω) (A ω ∪ {d ω} ∪ {e ω})) :
    Around (fun ω => A ω ∪ {d ω} ∪ {e ω}) z (fun ω => 39600*T ω) := by
  obtain ⟨hp,hq,hu⟩ := cut_props hh
  obtain ⟨hr,hj,_⟩ := cut_props hg
  have hth := hu.and ht |>.mono fun _ he => he.1.trans he.2
  have htg := hl.and hth |>.mono fun _ he => he.1.trans he.2
  have ha := Around.contact hf hg htg
  have hb := (Around.two (hh.mono fun _ he => he.left) hth (hh.mono fun _ he => he.sizeA)).shift hp
  have hc := Around.sole (d := e) (v := fun ω => (h ω).v) (t := fun ω => (h ω).t)
    (S := fun ω => (h ω).V) (hh.mono fun _ he => ⟨he.right,he.sideB⟩) hq
  have hm : Around (fun ω => A ω ∪ {d ω}) (fun ω => (h ω).v)
      (fun ω => 15240*(g ω).t+15240*(h ω).t) := by
    apply (ha.align hb _).1
    filter_upwards [hf,hh] with ω h₁ h₂
    obtain ⟨a,he⟩ := h₂.left.nonempty
    refine ⟨?_,h₂.sizeA.trans (by decide),a,h₂.sideA he,he⟩
    rw [h₁.2.2]
    exact (card_union_le ..).trans
      (Nat.add_le_add (show _ ≤ 2 from (card_insert_le ..).trans (by simp)) (card_singleton _).le |>.trans (by decide))
  let C := fun ω : Ω => quartet (f ω).p (f ω).q (g ω).p (g ω).q (h ω).p (h ω).q
    (cap ω.1) (g ω).t (h ω).t
  have hx : Tiny C :=
    (((cheap_zone hf hr hj htg).pair ((Tiny.small htg).pair (Tiny.small hth))).pair
      (hp.pair hq)).map (fun w a => grow a.1.1 (cap w+(a.1.2.2-a.1.2.1)) ∪ mark a.2.1 a.2.2)
  let r := fun ω : Ω => 2*(cap ω.1+(g ω).t+(cap ω.1+((h ω).t-(g ω).t))+1)+
    2*(cap ω.1+((h ω).t-(g ω).t)+1)+2
  have he : Cost (fun ω => residue (width ω.1) (z ω-(h ω).v))
      (fun ω => 3466*r ω+37470*(T ω-(h ω).t)) := by
    apply price_last (t := fun ω => T ω-(h ω).t) (r := r) hx
    · exact ht.mono fun _ h => (Nat.sub_le ..).trans h
    · filter_upwards [hf,hg,hh,hl,hth,hs] with ω h₁ h₂ h₃ h₄ h₅ h₆
      exact h₂.series h₃ h₄ h₁ (cap_ok h₅) h₆
    · exact Eventually.of_forall fun ω => quartet_card ..
    · exact Eventually.of_forall fun ω => quartet_len ..
  apply ((hm.union hc).move he).relax (k := 150000)
  filter_upwards [hu,hl] with ω hle hle'
  dsimp only [r,cap]
  omega

end
end Veto

/- Recovering one to four sites from the root of their derivation. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

variable {T : Ω → ℕ} {f f' : Ω → Pin} {g h : Ω → Link}
    {S A B : Ω → Seeds} {z d e : Ω → ℤ}

def fee (i : ℕ) : ℕ := if i ≤ 1 then 0 else if i = 2 then 15240 else if i = 3 then 27660 else 39600

theorem Around.root3 (h : ∀ᶠ ω in usual.toFilter, Tree (width ω.1) (T ω) (z ω) (S ω))
    (ht : ∀ᶠ ω in usual.toFilter, T ω ≤ rounds ω.1)
    (hc : ∀ᶠ ω in usual.toFilter, (S ω).card = 3) :
    Around S z (fun ω => 27660*T ω) := by
  obtain ⟨A,ha⟩ := pick ((h.and hc).mono fun _ hh => hh.1.triple hh.2)
  obtain ⟨d,hd⟩ := pick ha
  obtain ⟨f,hf⟩ := pick hd
  obtain ⟨g,hg⟩ := pick hf
  have he := hg.mono fun _ hh => hh.1
  apply Around.congr _ (he.mono fun _ hh => hh.symm)
  apply Around.triad (hg.mono fun _ hh => hh.2.1) (hg.mono fun _ hh => hh.2.2) ht
  filter_upwards [h,he] with ω h₁ h₂
  rwa [← h₂]

theorem Around.root4 (h : ∀ᶠ ω in usual.toFilter, Tree (width ω.1) (T ω) (z ω) (S ω))
    (ht : ∀ᶠ ω in usual.toFilter, T ω ≤ rounds ω.1)
    (hc : ∀ᶠ ω in usual.toFilter, (S ω).card = 4) :
    Around S z (fun ω => 39600*T ω) := by
  rcases Ultrafilter.eventually_or.mp ((h.and hc).mono fun _ hh => hh.1.four hh.2) with ha|ha
  · unfold TwoPairs at ha
    obtain ⟨A,ha⟩ := pick ha
    obtain ⟨B,hb⟩ := pick ha
    obtain ⟨f,hf⟩ := pick hb
    obtain ⟨f',hf'⟩ := pick hf
    obtain ⟨g,hg⟩ := pick hf'
    have he := hg.mono fun _ hh => hh.1
    apply Around.congr _ (he.mono fun _ hh => hh.symm)
    apply Around.parallel (hg.mono fun _ hh => hh.2.1) (hg.mono fun _ hh => hh.2.2.1)
      (hg.mono fun _ hh => hh.2.2.2) ht
    filter_upwards [h,he] with ω h₁ h₂
    rwa [← h₂]
  · unfold InSeries at ha
    obtain ⟨A,ha⟩ := pick ha
    obtain ⟨d,hd⟩ := pick ha
    obtain ⟨e,he⟩ := pick hd
    obtain ⟨f,hf⟩ := pick he
    obtain ⟨g,hg⟩ := pick hf
    obtain ⟨j,hj⟩ := pick hg
    have hu := hj.mono fun _ hh => hh.1
    apply Around.congr _ (hu.mono fun _ hh => hh.symm)
    apply Around.serial (hj.mono fun _ hh => hh.2.1) (hj.mono fun _ hh => hh.2.2.1)
      (hj.mono fun _ hh => hh.2.2.2.1) (hj.mono fun _ hh => hh.2.2.2.2) ht
    filter_upwards [h,hu] with ω h₁ h₂
    rwa [← h₂]

theorem Around.root {i : ℕ} (hi : i ≤ 4)
    (h : ∀ᶠ ω in usual.toFilter, Tree (width ω.1) (T ω) (z ω) (S ω))
    (ht : ∀ᶠ ω in usual.toFilter, T ω ≤ rounds ω.1)
    (hc : ∀ᶠ ω in usual.toFilter, (S ω).card = i) :
    Around S z (fun ω => fee i*T ω) := by
  rcases (show i ≤ 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with hl|rfl|rfl|rfl
  · exact (Around.one h (hc.mono fun _ hh => hh.le.trans hl)).mono
      (Eventually.of_forall fun _ => Nat.zero_le _)
  · exact Around.two h ht (hc.mono fun _ hh => hh.le)
  · exact Around.root3 h ht hc
  · exact Around.root4 h ht hc

theorem fixed_nat {n : Ω → ℕ} {k : ℕ}
    (h : ∀ᶠ ω in usual.toFilter, n ω ≤ k) :
    ∃ i ≤ k, ∀ᶠ ω in usual.toFilter, n ω = i := by
  induction k with
  | zero => exact ⟨0,le_rfl,h.mono fun _ he => Nat.eq_zero_of_le_zero he⟩
  | succ k ih =>
    rcases dichotomy (fun ω => n ω = k+1) with hh|hh
    · exact ⟨k+1,le_rfl,hh⟩
    obtain ⟨i,hi,he⟩ := ih ((h.and hh).mono fun _ he => Nat.le_of_lt_succ (lt_of_le_of_ne he.1 he.2))
    exact ⟨i,by omega,he⟩

end
end Veto

/- The cost of locating a configuration inside the backward cone. The sparsity criterion is proved separately by sieving. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

def Unsplit (n : ℕ) : Prop := ∀ p, 1 < p → p < n → ¬ p ∣ n

def Hits (ω : Ω) (S : Seeds) : Prop :=
  ∀ a ∈ S, residue (width ω.1) a = a ∧ Unsplit (ω.2-(2*a.toNat+1))

def Sparse : Prop :=
  ∀ (s : ℕ) (S : Ω → Seeds), 1 ≤ s → s ≤ 8 →
    (∀ᶠ ω in usual.toFilter, Hits ω (S ω) ∧ (S ω).card = s) →
    Around S (fun _ => 0) (fun ω => 9997*s*rounds ω.1) → False

theorem Hits.sub {ω : Ω} {S A : Seeds} (h : Hits ω S) (ha : A ⊆ S) : Hits ω A :=
  fun _ h' => h _ (ha h')

theorem Hits.union {ω : Ω} {S A : Seeds} (h : Hits ω S) (g : Hits ω A) : Hits ω (S ∪ A) :=
  fun a he => (mem_union.mp he).elim (h a) (g a)

theorem Hits.recover {ω : Ω} {S : Seeds} (h : Hits ω S) :
    offsets (width ω.1) S 0 = S := by
  unfold offsets
  apply Eq.trans _ image_id'
  apply image_congr
  intro a ha
  simp only [sub_zero]
  exact (h a ha).1

variable {i j a b : ℕ} {t u : Ω → ℕ} {v : Ω → ℤ} {S : Ω → Seeds} {g : Ω → Link}

theorem Around.place (p : Valid a b) (hs : Around S v u)
    (h : ∀ᶠ ω in usual.toFilter, Cone (rounds ω.1) 0 (t ω) (v ω)) :
    Around S (fun _ => 0) (fun ω => u ω + (a*width ω.1+b*(rounds ω.1-t ω))) := by
  apply Around.move hs (b := fun ω => a*width ω.1+b*(rounds ω.1-t ω))
  have ht := Tiny.small (x := fun ω => rounds ω.1-t ω) (Eventually.of_forall fun _ => Nat.sub_le ..)
  apply ht.booklet (D := 20000) (fun w x => book (width w) x)
  · filter_upwards [h] with ω he
    have hl := he.2.neg
    rw [sub_zero] at hl
    rw [zero_sub]
    exact book_mem hl (Int.ModEq.refl _)
  · apply Eventually.of_forall
    intro ω
    apply compressed
    rw [pow_mul,pow_mul]
    apply (book_card p _ _).trans
    have hb := base_pos
    gcongr
    norm_num

theorem Around.anyPoint (v : Ω → ℤ) :
    Around (fun ω => {v ω}) (fun _ => 0) (fun ω => 40000*rounds ω.1) := by
  have hc : Cost (fun ω => residue (width ω.1) (v ω)) (fun ω => 40000*rounds ω.1) := by
    apply direct_book (D := 0) (fun w => Ico (0:ℤ) (2^(width w)))
    · apply Eventually.of_forall
      intro ω
      exact mem_Ico.mpr ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩
    · apply Eventually.of_forall
      intro ω
      rw [Int.card_Ico,sub_zero,Int.toNat_pow_of_nonneg (by decide)]
      simp only [show (2:ℤ).toNat = 2 by decide,Nat.cast_pow,Nat.cast_ofNat]
      apply (pow2_upper _).trans
      exact base_mono (by unfold width; omega)
  apply Cost.congr (hc.map fun _ a => ({a}:Seeds))
  exact Eventually.of_forall fun _ => by simp [offsets]

theorem tariff (hi : 3 ≤ i) (hi' : i ≤ 4) (hj : 1 ≤ j) (hj' : j ≤ 4) :
    ∃ a, Valid a (fee i+fee j) ∧ fee i+fee j+4*a ≤ 9997*(i+j) := by
  rcases (show i = 3 ∨ i = 4 by omega) with rfl|rfl <;>
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl|rfl|rfl|rfl
  · exact ⟨3076,rate27660,by decide⟩
  · exact ⟨1292,rate42900,by decide⟩
  · exact ⟨589,rate55320,by decide⟩
  · exact ⟨268,rate67260,by decide⟩
  · exact ⟨1576,rate39600,by decide⟩
  · exact ⟨608,rate54840,by decide⟩
  · exact ⟨268,rate67260,by decide⟩
  · exact ⟨120,rate79200,by decide⟩

theorem Joint.size {L : ℕ} {j : Link} (h : Joint L j) :
    j.sites.card = j.U.card + j.V.card := card_union_of_disjoint h.apart

theorem Joint.pos {L : ℕ} {j : Link} (h : Joint L j) : 1 ≤ j.U.card ∧ 1 ≤ j.V.card :=
  ⟨card_pos.mpr h.left.nonempty,card_pos.mpr h.right.nonempty⟩

end
end Veto
