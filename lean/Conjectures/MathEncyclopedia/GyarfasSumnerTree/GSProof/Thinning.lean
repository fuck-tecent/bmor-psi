import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.GS
import Mathlib.Data.Finset.Sort

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph
namespace Thinning

section Ramsey
variable {X C : Type} [LinearOrder X]

def inside (S : Finset X) (L : List X) : Prop :=
  L.Pairwise (· < ·) ∧ ∀ x ∈ L, x ∈ S

theorem inside_subset {S T : Finset X} {L : List X} (h : inside S L)
    (sub : S ⊆ T) : inside T L := ⟨h.1,fun x hx => sub (h.2 x hx)⟩

def hom (k : ℕ) (S : Finset X) (c : List X → C) : Prop :=
  ∃ a, ∀ L : List X, L.length = k → inside S L → c L = a

def Arrow (C : Type) (k n m : ℕ) : Prop :=
  ∀ {X : Type} [LinearOrder X] (S : Finset X), m ≤ S.card →
    ∀ c : List X → C, ∃ T ⊆ S, n ≤ T.card ∧ hom k T c

 

theorem leastStep (k : ℕ) (ih : ∀ n, ∃ m, Arrow C k n m) (n : ℕ) :
    ∃ m, ∀ {X : Type} [LinearOrder X] (S : Finset X), m ≤ S.card →
      ∀ c : List X → C, ∃ T ⊆ S, n ≤ T.card ∧
        ∀ x : X, ∃ a : C, x ∈ T → ∀ L : List X, L.length = k → inside T L →
          (∀ y ∈ L, x < y) → c (x::L) = a := by
  classical
  induction n with
  | zero => exact ⟨0,fun S _ c => ⟨∅,Finset.empty_subset _,le_rfl,fun x => ⟨c [],by simp⟩⟩⟩
  | succ n prev =>
    obtain ⟨m,hm⟩ := prev
    obtain ⟨M,hM⟩ := ih m
    refine ⟨M+1,?_⟩
    intro X _ S hs c
    have ne := Finset.card_pos.mp (show 0 < S.card by omega)
    let x := S.min' ne
    have hx : x ∈ S := S.min'_mem ne
    obtain ⟨U,us,hu,a,ha⟩ := hM (S.erase x)
      (by rw [Finset.card_erase_of_mem hx]; omega) (fun L => c (x::L))
    obtain ⟨T,tu,ht,hh⟩ := hm U hu c
    have lt : ∀ y ∈ T, x < y := fun y hy => S.min'_lt_of_mem_erase_min' ne (us (tu hy))
    have nx : x ∉ T := fun he => (lt x he).false
    refine ⟨insert x T,Finset.insert_subset hx (tu.trans (us.trans (Finset.erase_subset _ _))),
      by rw [Finset.card_insert_of_notMem nx]; omega,?_⟩
    intro y
    by_cases e : y = x
    · subst y
      refine ⟨a,fun _ L hL hl big => ha _ hL ⟨hl.1,?_⟩⟩
      exact fun z hz => tu ((Finset.mem_insert.mp (hl.2 z hz)).resolve_left (big z hz).ne')
    obtain ⟨b,hb⟩ := hh y
    refine ⟨b,?_⟩
    intro hy L hL hl big
    have yt := (Finset.mem_insert.mp hy).resolve_left e
    apply hb yt L hL _ big
    exact ⟨hl.1,fun z hz => (Finset.mem_insert.mp (hl.2 z hz)).resolve_left
      ((lt y yt).trans (big z hz)).ne'⟩

theorem finiteRamsey [Fintype C] (k n : ℕ) : ∃ m, Arrow C k n m := by
  classical
  induction k generalizing n with
  | zero =>
    refine ⟨n,fun S h c => ⟨S,Finset.Subset.refl _,h,c [],?_⟩⟩
    intro L len _
    rw [List.length_eq_zero_iff.mp len]
  | succ k ih =>
    obtain ⟨m,hm⟩ := leastStep k ih (Fintype.card C*n + 1)
    refine ⟨m,?_⟩
    intro X _ S large c
    obtain ⟨T,sub,card,h⟩ := hm S large c
    choose g hg using h
    let B := fun a => T.filter fun x => g x = a
    have pigeon : ∃ a, n ≤ (B a).card := by
      by_contra! small
      have cov : T ⊆ Finset.univ.biUnion B :=
        fun x hx => Finset.mem_biUnion.mpr ⟨g x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
      have le : T.card ≤ Fintype.card C*n :=
        (Finset.card_le_card cov).trans (Finset.card_biUnion_le.trans
          ((Finset.sum_le_card_nsmul _ _ _ (fun a _ => (small a).le)).trans (by simp)))
      omega
    obtain ⟨a,ha⟩ := pigeon
    refine ⟨B a,(Finset.filter_subset _ T).trans sub,ha,a,?_⟩
    rintro (_|⟨x,L⟩) len hin
    · simp at len
    obtain ⟨xt,hx⟩ := Finset.mem_filter.mp (hin.2 x (List.mem_cons_self))
    obtain ⟨big,hL⟩ := List.pairwise_cons.mp hin.1
    exact (hg x xt L (by simpa using len) ⟨hL,fun y hy =>
      (Finset.mem_filter.mp (hin.2 y (List.mem_cons_of_mem _ hy))).1⟩ big).trans hx

theorem allLengths [Fintype C] (k n : ℕ) :
    ∃ m, ∀ {X : Type} [LinearOrder X] (S : Finset X), m ≤ S.card →
      ∀ c : List X → C, ∃ T ⊆ S, n ≤ T.card ∧ ∀ j ≤ k, hom j T c := by
  induction k with
  | zero =>
    obtain ⟨m,hm⟩ := finiteRamsey (C := C) 0 n
    refine ⟨m,?_⟩
    intro X _ S hs c
    obtain ⟨T,sub,card,h⟩ := hm S hs c
    exact ⟨T,sub,card,fun j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ h⟩
  | succ k ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨M,hM⟩ := finiteRamsey (C := C) (k+1) m
    refine ⟨M,?_⟩
    intro X _ S hs c
    obtain ⟨U,us,hu,a,ha⟩ := hM S hs c
    obtain ⟨T,tu,ht,hh⟩ := hm U hu c
    refine ⟨T,tu.trans us,ht,?_⟩
    intro j hj
    rcases hj.eq_or_lt with rfl|lt
    · exact ⟨a,fun L len hL => ha L len (inside_subset hL tu)⟩
    · exact hh j (by omega)
end Ramsey

 
structure Lab (d h N : ℕ) (S : Finset (Fin N)) where
  f : List (Fin d) → Fin N
  mem : ∀ a : List (Fin d), a.length ≤ h → f a ∈ S
  lt : ∀ a b : List (Fin d), a.length ≤ h → b.length ≤ h → a < b → f a < f b

variable {d h N : ℕ} {S : Finset (Fin N)}

theorem labelling (d h : ℕ) (size : Nat.card (Addr d h) ≤ S.card) :
    Nonempty (Lab d h N S) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  let A := (Finset.univ : Finset (Addr d h)).image Subtype.val
  have card : A.card = Nat.card (Addr d h) := by
    unfold A
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
      Nat.card_eq_fintype_card]
  obtain ⟨T,sub,eq⟩ := Finset.exists_subset_card_eq (card.le.trans size)
  let g := ((A.orderIsoOfFin rfl).symm.trans (T.orderIsoOfFin eq))
  have mem (a : List (Fin d)) (ha : a.length ≤ h) : a ∈ A :=
    Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,rfl⟩
  let f := fun a : List (Fin d) =>
    (g (if ha : a.length ≤ h then ⟨a,mem _ ha⟩ else ⟨[],mem [] (Nat.zero_le _)⟩)).val
  refine ⟨⟨f,fun a _ => sub (g _).property,?_⟩⟩
  intro a b ha hb ab
  unfold f
  rw [dite_eq_left ha,dite_eq_left hb]
  exact g.strictMono (show (⟨a,mem _ ha⟩ : A) < ⟨b,mem _ hb⟩ from ab)

namespace Lab
variable (L : Lab d h N S)

def down (s : List (Fin d)) : List (Fin d) → List (Fin N)
  | [] => []
  | x :: t => L.f (s ++ [x]) :: down (s ++ [x]) t

theorem len (s t : List (Fin d)) : (L.down s t).length = t.length := by
  induction t generalizing s with
  | nil => rfl
  | cons x t ih => simp [down,ih]

theorem join (s a b : List (Fin d)) :
    L.down s (a ++ b) = L.down s a ++ L.down (s ++ a) b := by
  induction a generalizing s with
  | nil => simp [down]
  | cons x a ih => simp [down,ih]

theorem member {s t : List (Fin d)} {x : Fin N}
    (hx : x ∈ L.down s t) :
    ∃ y u, t = y :: u ∧ ∃ v, x = L.f (s ++ y :: v) ∧ v.length ≤ u.length := by
  induction t generalizing s with
  | nil => simp [down] at hx
  | cons y u ih =>
    refine ⟨y,u,rfl,?_⟩
    rw [down] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨[],rfl,Nat.zero_le _⟩
    obtain ⟨a,b,rfl,v,rfl,hv⟩ := ih hx
    exact ⟨a::v,by simp,by simpa using hv⟩

theorem inside_down (s t : List (Fin d)) (ht : s.length + t.length ≤ h) :
    inside S (L.down s t) := by
  induction t generalizing s with
  | nil => simp [inside,down]
  | cons a t ih =>
    rw [List.length_cons] at ht
    have ha : (s ++ [a]).length ≤ h := by simp; omega
    have it := ih (s ++ [a]) (by simp;omega)
    rw [down]
    refine ⟨List.pairwise_cons.mpr ⟨?_,it.1⟩,List.forall_mem_cons.mpr ⟨L.mem _ ha,it.2⟩⟩
    intro x hx
    obtain ⟨y,u,rfl,v,rfl,hv⟩ := L.member hx
    rw [List.length_cons] at ht
    apply L.lt _ _ ha (by simp;omega)
    exact (List.lt_iff_lex_lt _ _).mpr (by simp)

theorem fork (s t u : List (Fin d)) (a b : Fin d) (ab : a < b)
    (ht : (s ++ a::t).length ≤ h) (hu : (s ++ b::u).length ≤ h) :
    ∀ x ∈ L.down s (a::t), ∀ y ∈ L.down s (b::u), x < y := by
  intro x hx y hy
  obtain ⟨a',t',e,v,rfl,hv⟩ := L.member hx
  obtain ⟨b',u',e',w,rfl,hw⟩ := L.member hy
  cases e
  cases e'
  apply L.lt _ _ (by simp at ht ⊢;omega) (by simp at hu ⊢;omega)
  exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (List.Lex.rel ab) s)

theorem monoDown (s a b : List (Fin d))
    (ha : s.length + a.length ≤ h) (hb : s.length + b.length ≤ h)
    (lt : a < b) : L.down s a < L.down s b := by
  have lex := (List.lt_iff_lex_lt a b).mp lt
  clear lt
  apply (List.lt_iff_lex_lt _ _).mpr
  induction lex generalizing s with
  | nil => simp only [down]; exact List.Lex.nil
  | rel ab =>
    simp only [List.length_cons] at ha hb
    apply List.Lex.rel
    apply L.lt _ _ (by simp;omega) (by simp;omega)
    exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (List.Lex.rel ab) s)
  | cons _ ih =>
    simp only [List.length_cons] at ha hb
    simp only [down]
    apply List.Lex.cons
    exact ih _ (by simp;omega) (by simp;omega)

theorem down_inj (s a b : List (Fin d))
    (ha : s.length + a.length ≤ h) (hb : s.length + b.length ≤ h)
    (e : L.down s a = L.down s b) : a = b := by
  induction a generalizing s b with
  | nil => cases b <;> simp_all [down]
  | cons x a ih =>
    cases b with
    | nil => simp [down] at e
    | cons y b =>
      simp only [List.length_cons] at ha hb
      rw [down,down] at e
      have head := (List.cons.inj e).1
      have eq : s ++ [x] = s ++ [y] := by
        rcases lt_trichotomy (s++[x]) (s++[y]) with lt|eq|gt
        · exact ((L.lt _ _ (by simp;omega) (by simp;omega) lt).ne head).elim
        · exact eq
        · exact ((L.lt _ _ (by simp;omega) (by simp;omega) gt).ne head.symm).elim
      have he : x = y := by simpa using eq
      subst y
      exact congrArg (x::·) (ih (s++[x]) b (by simp;omega) (by simp;omega) (List.cons.inj e).2)

def image (x : Addr d h) : Addr N h :=
  ⟨(L.down [] x.val.reverse).reverse,by simpa [len] using x.property⟩

theorem depth (x : Addr d h) : (L.image x).val.length = x.val.length := by simp [image,len]

theorem image_inj : Function.Injective L.image := by
  intro x y eq
  apply Subtype.ext
  apply List.reverse_injective
  apply L.down_inj [] _ _ (by simpa using x.property) (by simpa using y.property)
  exact List.reverse_injective (congrArg Subtype.val eq)

theorem child (x y : Addr d h) : (∃ i, (L.image x).val = i :: (L.image y).val) ↔
    (∃ j, x.val = j :: y.val) := by
  constructor
  · rintro ⟨i,e⟩
    rcases x with ⟨_ | ⟨a,t⟩,h⟩
    · simp [image,down] at e
    · change (L.down [] (a::t).reverse).reverse = i :: (L.image y).val at e
      rw [List.reverse_cons,L.join] at e
      simp only [down,List.reverse_append,List.reverse_singleton,List.singleton_append] at e
      have ht : t.length ≤ _ := Nat.le_of_succ_le h
      have he : L.image ⟨t,ht⟩ = L.image y := Subtype.ext (List.cons.inj e).2
      exact ⟨a,congrArg (fun z : Addr d _ => a :: z.val) (L.image_inj he)⟩
  · rintro ⟨a,he⟩
    refine ⟨L.f (y.val.reverse ++ [a]),?_⟩
    simp [image,he,L.join,down]

def embedding : Full d h ↪g Full N h :=
  ⟨⟨L.image,L.image_inj⟩,fun {x y} => or_congr (L.child x y) (L.child y x)⟩
end Lab

 


def Before (a b : List (Fin d)) : Prop :=
  a = [] ∨ b = [] ∨ ∃ i j A B, a = i::A ∧ b = j::B ∧ i < j

def Pattern (s a b : List (Fin d)) (x y : Addr d h) : Prop :=
  x.val.reverse = s ++ a ∧ y.val.reverse = s ++ b ∧ Before a b

namespace Lab
variable (L : Lab d h N S)

def triple (s a b : List (Fin d)) := (L.down [] s ++ L.down s a) ++ L.down s b

theorem sorted {s a b : List (Fin d)} {x y : Addr d h} (p : Pattern s a b x y) :
    inside S (L.triple s a b) := by
  obtain ⟨ex,ey,ord⟩ := p
  have ha : (s ++ a).length ≤ h := by rw [← ex,List.length_reverse]; exact x.property
  have hb : (s ++ b).length ≤ h := by rw [← ey,List.length_reverse]; exact y.property
  have i1 := L.inside_down [] (s++a) (by simpa using ha)
  have i2 := L.inside_down [] (s++b) (by simpa using hb)
  rw [L.join,List.nil_append] at i1 i2
  have i := List.pairwise_append.mp i2.1
  unfold triple
  refine ⟨List.pairwise_append.mpr ⟨i1.1,i.2.1,?_⟩,
    List.forall_mem_append.mpr ⟨i1.2,fun u hu => i2.2 u (List.mem_append_right _ hu)⟩⟩
  intro u hu v hv
  rcases List.mem_append.mp hu with hs|hs
  · exact i.2.2 u hs v hv
  rcases ord with rfl|rfl|⟨a,b,t,w,rfl,rfl,ab⟩
  · simp [down] at hs
  · simp [down] at hv
  · exact L.fork s t w a b ab ha hb u hs v hv
end Lab

def address (h : ℕ) (L : List (Fin N)) : Addr N h :=
  if hl : L.length ≤ h then ⟨L.reverse,by simpa using hl⟩ else ⟨[],Nat.zero_le _⟩

variable {C : Type}

def read (c : Addr N h → Addr N h → C) (L : List (Fin N)) (r t : ℕ) : C × C :=
  let x := address h (L.take (r+t))
  let y := address h (L.take r ++ L.drop (r+t))
  (c x y,c y x)

theorem read_block (c : Addr N h → Addr N h → C) (S A B : List (Fin N)) :
    read c ((S ++ A) ++ B) S.length A.length =
      (c (address h (S ++ A)) (address h (S ++ B)),
       c (address h (S ++ B)) (address h (S ++ A))) := by
  have eq : ((S ++ A) ++ B).take S.length = S := by
    rw [List.append_assoc,List.take_left]
  unfold read
  rw [eq,← List.length_append,List.take_left,List.drop_left]

theorem Lab.decode (L : Lab d h N S) (c : Addr N h → Addr N h → C)
    {s a b : List (Fin d)} {x y : Addr d h} (p : Pattern s a b x y) :
    read c (L.triple s a b) s.length a.length =
      (c (L.embedding x) (L.embedding y),c (L.embedding y) (L.embedding x)) := by
  have one (z : Addr d h) (t : List (Fin d)) (e : z.val.reverse = s ++ t) :
      address h (L.down [] s ++ L.down s t) = L.embedding z := by
    have he : L.down [] z.val.reverse = L.down [] s ++ L.down s t := by
      rw [e,L.join,List.nil_append]
    rw [← he,address,dite_eq_left (by simpa [len] using z.property)]
    rfl
  have block := read_block c (L.down [] s) (L.down s a) (L.down s b)
  rw [L.len,L.len,one x a p.1,one y b p.2.1] at block
  exact block

 


def Regular (c : Addr N h → Addr N h → C) (f : Full d h ↪g Full N h) : Prop :=
  ∀ {x y u v : Addr d h} {s a b t A B : List (Fin d)},
    Pattern s a b x y → Pattern t A B u v →
    s.length = t.length → a.length = A.length → b.length = B.length →
    (c (f x) (f y),c (f y) (f x)) = (c (f u) (f v),c (f v) (f u))

 


theorem pairs (C : Type) [Finite C] (d h : ℕ) :
    ∃ M, ∀ N ≥ M, ∀ c : Addr N h → Addr N h → C,
      ∃ f : Full d h ↪g Full N h, (∀ x, (f x).val.length = x.val.length) ∧
        (∀ x y : Addr d h, x.val.reverse < y.val.reverse →
          (f x).val.reverse < (f y).val.reverse) ∧ Regular c f := by
  classical
  let := Fintype.ofFinite C
  obtain ⟨M,hM⟩ := allLengths (C := Fin (h+1) → Fin (h+1) → C × C)
    (2*h) (Nat.card (Addr d h))
  refine ⟨M,?_⟩
  intro N hn c
  let palette := fun L (r t : Fin (h+1)) => read c L r t
  obtain ⟨T,_,card,stable⟩ := hM (Finset.univ : Finset (Fin N)) (by simpa using hn) palette
  obtain ⟨L⟩ := labelling d h card
  refine ⟨L.embedding,L.depth,?_,?_⟩
  · intro x y lt
    change (L.down [] x.val.reverse).reverse.reverse < (L.down [] y.val.reverse).reverse.reverse
    simp only [List.reverse_reverse]
    exact L.monoDown [] _ _ (by simpa using x.property) (by simpa using y.property) lt
  · intro x y u v s a b t A B p q hs ha hb
    have hx : s.length + a.length ≤ h := by
      rw [← List.length_append,← p.1,List.length_reverse]
      exact x.property
    have hy : s.length + b.length ≤ h := by
      rw [← List.length_append,← p.2.1,List.length_reverse]
      exact y.property
    obtain ⟨z,hz⟩ := stable (s.length+a.length+b.length) (by omega)
    have eq := (hz _ (by simp [Lab.triple,Lab.len,Nat.add_assoc]) (L.sorted p)).trans
      (hz _ (by simp [Lab.triple,Lab.len,hs,ha,hb,Nat.add_assoc]) (L.sorted q)).symm
    have e := congrFun (congrFun eq ⟨s.length,by omega⟩) ⟨a.length,by omega⟩
    rw [← L.decode c p,← L.decode c q,← hs,← ha]
    exact e
end Thinning
end GS
