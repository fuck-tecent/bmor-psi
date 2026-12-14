import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Hull
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Perm.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

-- We prove the stronger statement for arbitrary partitions into four blocks.
-- A forest stores both ends of each path. Each step joins distinct paths
-- and removes precisely the partitions hit by the connecting edge.
-- The construction of the final permutation only uses these joins.
noncomputable section
open scoped Classical
namespace Hits
abbrev V := Fin 10
abbrev Part := Finset (Finset V)
def good (F : Part) : Prop := F.card = 4 ∧ ∀ i : V, ∃! B, B ∈ F ∧ i ∈ B
def same (F : Part) (x y : V) : Prop := ∃ B ∈ F, x ∈ B ∧ y ∈ B
def miss (A : Finset Part) (x y : V) := A.filter (fun F => ¬ same F x y)
abbrev Pair := V × V
abbrev Forest := Finset Pair
def tip (p : Pair) (a : Bool) : V := if a then p.2 else p.1
def rest (S : Forest) (p q : Pair) := (S.erase p).erase q
def link (p q : Pair) (a b : Bool) : Pair := (tip p (!a),tip q (!b))
def join (S : Forest) (p q : Pair) (a b : Bool) := insert (link p q a b) (rest S p q)
def start : Forest := Finset.univ.image (fun i : V => (i,i))
inductive Sol : Forest → Finset Part → Prop
  | done (S : Forest) : Sol S ∅
  | step {S : Forest} {A : Finset Part} (p q : Pair) (a b : Bool)
      (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q)
      (h : Sol (join S p q a b) (miss A (tip p a) (tip q b))) : Sol S A
def sep (S : Forest) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ a b, tip p a ≠ tip q b
def live (A : Finset Part) (p : Pair) : Prop := ∀ F ∈ A, ¬ same F p.1 p.2
end Hits
end

open scoped Classical
namespace Hits
open Finset
theorem link_new {S : Forest} {p q : Pair} (hS : sep S) (hp : p ∈ S) (_hq : q ∈ S)
    (_hn : p ≠ q) (a b : Bool) : link p q a b ∉ rest S p q := by
  intro h
  obtain ⟨_,h1,h2⟩ := (show link p q a b ≠ q ∧ link p q a b ≠ p ∧ link p q a b ∈ S from by
    simpa only [rest,mem_erase] using h)
  exact hS _ h2 p hp h1 false (!a) rfl

theorem sep_join {S : Forest} {p q : Pair} (hS : sep S) (hp : p ∈ S) (hq : q ∈ S)
    (_hn : p ≠ q) (a b : Bool) : sep (join S p q a b) := by
  have h (x : Pair) (hx : x ∈ rest S p q) (c d : Bool) :
      tip x c ≠ tip (link p q a b) d := by
    obtain ⟨u,v,w⟩ := (show x ≠ q ∧ x ≠ p ∧ x ∈ S by simpa [rest] using hx)
    cases d
    · exact hS x w p hp v c (!a)
    · exact hS x w q hq u c (!b)
  intro x hx y hy hxy c d
  simp only [join,mem_insert] at hx hy
  rcases hx with rfl|hx <;> rcases hy with rfl|hy
  · exact False.elim (hxy rfl)
  · exact (h _ hy d c).symm
  · exact h _ hx c d
  · exact hS _ (mem_erase.mp (mem_erase.mp hx).2).2 _ (mem_erase.mp (mem_erase.mp hy).2).2 hxy c d

theorem card_join {S : Forest} {p q : Pair} (hS : sep S) (hp : p ∈ S) (hq : q ∈ S)
    (hn : p ≠ q) (a b : Bool) : (join S p q a b).card + 1 = S.card := by
  have h := card_le_card (show ({p,q} : Forest) ⊆ S from by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption)
  simp [hn] at h
  unfold join
  rw [card_insert_of_notMem (link_new hS hp hq hn a b)]
  unfold rest
  rw [card_erase_of_mem (mem_erase.mpr ⟨hn.symm,hq⟩), card_erase_of_mem hp]
  omega

theorem keep {S : Forest} {p q r : Pair} (hr : r ∈ S) (h1 : r ≠ p) (h2 : r ≠ q)
    (a b : Bool) : r ∈ join S p q a b :=
  mem_insert_of_mem (mem_erase.mpr ⟨h2,mem_erase.mpr ⟨h1,hr⟩⟩)

theorem miss_sub (A : Finset Part) (x y : V) : miss A x y ⊆ A := filter_subset _ _

theorem miss_lt {A : Finset Part} {F : Part} {x y : V} (hf : F ∈ A) (he : same F x y) :
    (miss A x y).card < A.card := by
  apply card_lt_card
  exact ⟨miss_sub A x y, fun h => (mem_filter.mp (h hf)).2 he⟩

theorem live_sub {A B : Finset Part} {r : Pair} (h : live A r) (s : B ⊆ A) :
    live B r := fun F hf => h F (s hf)
end Hits

noncomputable section
open scoped Classical
namespace Hits

-- The line through the values at n = 2 and n = 3 lies below n(n-1).
private theorem blockBound (B : Finset V) :
    4 * B.card ≤ B.offDiag.card + 6 := by
  rw [Finset.offDiag_card]
  generalize B.card = n
  by_cases h : 5 ≤ n
  · have := Nat.mul_le_mul_right n h
    omega
  · have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide

theorem partBound (F : Part) (hf : good F) (S : Finset V) :
    4 * S.card ≤ (S.offDiag.filter (fun e => same F e.1 e.2)).card + 24 := by
  let c : V → Finset V := fun x => (hf.2 x).choose
  have hc (x : V) : c x ∈ F ∧ x ∈ c x := (hf.2 x).choose_spec.1
  let g := fun B => S.filter (fun x => c x = B)
  let D := S.offDiag.filter (fun e => same F e.1 e.2)
  have hS : S.card = ∑ B ∈ F, (g B).card :=
    Finset.card_eq_sum_card_fiberwise (s := S) (t := F) (f := c) (fun x _ => (hc x).1)
  have hD : D.card = ∑ B ∈ F, (D.filter (fun e => c e.1 = B)).card :=
    Finset.card_eq_sum_card_fiberwise (s := D) (t := F) (f := fun e : Pair => c e.1)
      (fun e _ => (hc e.1).1)
  have hB (B : Finset V) (hb : B ∈ F) :
      4 * (g B).card ≤ (D.filter (fun e => c e.1 = B)).card + 6 := by
    refine (blockBound (g B)).trans (Nat.add_le_add_right (Finset.card_le_card ?_) 6)
    rintro ⟨x, y⟩ he
    simp only [g, D, Finset.mem_offDiag, Finset.mem_filter] at he ⊢
    obtain ⟨⟨hx, ex⟩, ⟨hy, ey⟩, hxy⟩ := he
    exact ⟨⟨⟨hx, hy, hxy⟩, B, hb, ex ▸ (hc x).2, ey ▸ (hc y).2⟩, ex⟩
  have h := Finset.sum_le_sum hB
  change ∑ B ∈ F, (4 : ℕ) • (g B).card ≤ _ at h
  rw [Finset.sum_nsmul, ← hS, Nat.nsmul_eq_mul, Finset.sum_add_distrib, ← hD,
    Finset.sum_const, Nat.nsmul_eq_mul, hf.1] at h
  exact h

theorem pick (A : Finset Part) (S : Finset V) (hg : ∀ F ∈ A, good F)
    (k m : ℕ) (hs : S.card = 10 ∧ k = 16 ∨ S.card = 8 ∧ k = 8)
    (ha : m * (S.card * (S.card - 1)) < A.card * k) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ (miss A x y).card + (m+1) ≤ A.card := by
  by_contra hn
  have upper (e : Pair) (he : e ∈ S.offDiag) :
      (A.filter (fun F => same F e.1 e.2)).card ≤ m := by
    obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.mp he
    have h : ¬ (miss A e.1 e.2).card + (m+1) ≤ A.card :=
      fun hc => hn ⟨_, hx, _, hy, hxy, hc⟩
    unfold miss at h
    have heq := Finset.card_filter_add_card_filter_not (s := A) (fun F => same F e.1 e.2)
    omega
  have lower (F : Part) (hf : F ∈ A) :
      k ≤ (S.offDiag.filter (fun e => same F e.1 e.2)).card := by
    have := partBound F (hg F hf) S
    omega
  apply ha.not_ge
  calc
    A.card * k = ∑ _ ∈ A, k := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ F ∈ A, (S.offDiag.filter (fun e => same F e.1 e.2)).card :=
      Finset.sum_le_sum lower
    _ = ∑ e ∈ S.offDiag, (A.filter (fun F => same F e.1 e.2)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _ ∈ S.offDiag, m := Finset.sum_le_sum upper
    _ = m * (S.card * (S.card - 1)) := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.offDiag_card, Nat.mul_comm _ m,
        Nat.mul_sub S.card S.card 1, Nat.mul_one]

end Hits
end

noncomputable section
open scoped Classical
namespace Hits

-- Seven partitions give at least 56 incidences on 56 ordered pairs.
-- A live pair has zero incidences, so some other pair occurs twice.
theorem pick8 (A : Finset Part) (S : Finset V) (hg : ∀ F ∈ A, good F)
    (hs : S.card = 8) (t : Pair) (h1 : t.1 ∈ S) (h2 : t.2 ∈ S)
    (ht : live A t) (ha : A.card ≤ 7) (hn : A.Nonempty) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ (miss A i j).card ≤ 5 ∧ (miss A i j).card < A.card := by
  by_cases h : A.card ≤ 6
  · have hp := Finset.card_pos.mpr hn
    obtain ⟨i, hi, j, hj, hij, hm⟩ :=
      pick A S hg 8 0 (.inr ⟨hs,rfl⟩) (by rw [hs]; omega)
    exact ⟨i, hi, j, hj, hij, by omega, by omega⟩
  have h7 : A.card = 7 := by omega
  have hmem : t ∈ S.offDiag := by
    refine Finset.mem_offDiag.mpr ⟨h1,h2,?_⟩
    intro he
    obtain ⟨F,hF⟩ := hn
    obtain ⟨B,⟨hB,hx⟩,_⟩ := (hg F hF).2 t.1
    exact ht F hF ⟨B,hB,hx,he ▸ hx⟩
  have hzero : (A.filter (fun F => same F t.1 t.2)).card < 1 := by
    rw [Finset.filter_eq_empty_iff.mpr ht]
    decide
  by_contra hno
  have upper (e : Pair) (he : e ∈ S.offDiag) :
      (A.filter (fun F => same F e.1 e.2)).card ≤ 1 := by
    obtain ⟨hx,hy,hxy⟩ := Finset.mem_offDiag.mp he
    have heq := Finset.card_filter_add_card_filter_not (s := A) (fun F => same F e.1 e.2)
    by_contra hgt
    apply hno
    refine ⟨_,hx,_,hy,hxy,?_⟩
    unfold miss
    omega
  have lower (F : Part) (hf : F ∈ A) :
      8 ≤ (S.offDiag.filter (fun e => same F e.1 e.2)).card := by
    have := partBound F (hg F hf) S
    omega
  apply (lt_irrefl (56 : ℕ))
  calc
    56 = ∑ _ ∈ A, (8 : ℕ) := by rw [Finset.sum_const,Nat.nsmul_eq_mul,h7]
    _ ≤ ∑ F ∈ A, (S.offDiag.filter (fun e => same F e.1 e.2)).card :=
      Finset.sum_le_sum lower
    _ = ∑ e ∈ S.offDiag, (A.filter (fun F => same F e.1 e.2)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ < ∑ _ ∈ S.offDiag, (1 : ℕ) := Finset.sum_lt_sum upper ⟨t,hmem,hzero⟩
    _ = 56 := by rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.offDiag_card,hs]

end Hits
end

namespace Hits
open scoped Classical

private theorem first_overlap (S : Forest) (F : Part) (hg : good F)
    (D : Finset (Finset V)) (hD : D.card < S.card)
    (hm : ∀ p ∈ S, ∀ B ∈ F, p.1 ∈ B → B ∈ D) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ same F p.1 q.1 := by
  let f := fun p : Pair => (hg.2 p.1).exists.choose
  have hf (p : Pair) : f p ∈ F ∧ p.1 ∈ f p := (hg.2 p.1).exists.choose_spec
  obtain ⟨p,hp,q,hq,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f := f) hD (fun p hp => hm p hp _ (hf p).1 (hf p).2)
  exact ⟨p,hp,q,hq,hne,f p,(hf p).1,(hf p).2,he.symm ▸ (hf q).2⟩

theorem collide (S : Forest) (F : Part) (hg : good F) (hs : 5 ≤ S.card) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ same F p.1 q.1 := by
  exact first_overlap S F hg F (by rw [hg.1]; exact hs) (fun _ _ _ h _ => h)

theorem withExtra (S : Forest) (F : Part) (hg : good F) (hs : 4 ≤ S.card)
    (p : Pair) (hp : p ∈ S) (hl : ¬ same F p.1 p.2) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ a b, same F (tip x a) (tip y b) := by
  obtain ⟨B,hB,hpB⟩ := (hg.2 p.2).exists
  by_cases hx : ∃ x ∈ S, x.1 ∈ B
  · obtain ⟨x,hx,hxB⟩ := hx
    refine ⟨x,hx,p,hp,?_,false,true,B,hB,hxB,hpB⟩
    rintro rfl
    exact hl ⟨B,hB,hxB,hpB⟩
  have hd : (F.erase B).card < S.card := by
    rw [Finset.card_erase_of_mem hB,hg.1]
    exact hs
  have hm : ∀ x ∈ S, ∀ C ∈ F, x.1 ∈ C → C ∈ F.erase B := by
    intro x hxs C hc hxc
    exact Finset.mem_erase.mpr ⟨fun e => hx ⟨x,hxs,e ▸ hxc⟩,hc⟩
  obtain ⟨x,hx,y,hy,hne,h⟩ := first_overlap S F hg _ hd hm
  exact ⟨x,hx,y,hy,hne,false,false,h⟩

theorem last (S : Forest) (A : Finset Part) (_hS : sep S) (hs : 4 ≤ S.card)
    (hg : ∀ F ∈ A, good F) (ha : A.card ≤ 1) (p : Pair) (hp : p ∈ S)
    (hl : live A p) : Sol S A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨F,hF⟩
  · exact Sol.done S
  obtain ⟨x,hx,y,hy,hne,a,b,h⟩ := withExtra S F (hg F hF) hs p hp (hl F hF)
  refine Sol.step x y a b hx hy hne ?_
  have hm : miss A (tip x a) (tip y b) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro G hG
    obtain ⟨hGA,hneg⟩ := Finset.mem_filter.mp hG
    exact hneg ((Finset.card_le_one.mp ha F hF G hGA) ▸ h)
  rw [hm]
  exact Sol.done _

end Hits

namespace Hits
open scoped Classical
open Finset

theorem five_extra (S : Forest) (A : Finset Part) (hS : sep S) (hs : S.card = 5)
    (hg : ∀ F ∈ A, good F) (ha : A.card ≤ 2) (r : Pair) (hr : r ∈ S)
    (hl : live A r) (p : Pair) (hp : p ∈ S) (hn : p ≠ r)
    (F : Part) (hf : F ∈ A) (hd : ¬ same F p.1 p.2) : Sol S A := by
  have hc : 4 ≤ (S.erase r).card := by rw [card_erase_of_mem hr,hs]
  obtain ⟨x,hx,y,hy,hxy,a,b,he⟩ :=
    withExtra (S.erase r) F (hg F hf) hc p (mem_erase.mpr ⟨hn,hp⟩) hd
  obtain ⟨hxr,hxS⟩ := mem_erase.mp hx
  obtain ⟨hyr,hyS⟩ := mem_erase.mp hy
  have hcard := card_join hS hxS hyS hxy a b
  have hlt := miss_lt hf he
  have hsub := miss_sub A (tip x a) (tip y b)
  refine Sol.step x y a b hxS hyS hxy ?_
  exact last _ _ (sep_join hS hxS hyS hxy a b) (by omega)
    (fun G h => hg G (hsub h)) (by omega) r
    (keep hr hxr.symm hyr.symm a b) (live_sub hl hsub)

theorem six (S : Forest) (A : Finset Part) (hS : sep S) (hs : S.card = 6)
    (hg : ∀ F ∈ A, good F) (ha : A.card ≤ 3) (r : Pair) (hr : r ∈ S)
    (hl : live A r) : Sol S A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨F,hf⟩
  · exact Sol.done S
  have hc : 5 ≤ (S.erase r).card := by rw [card_erase_of_mem hr,hs]
  obtain ⟨x,hx,y,hy,hxy,he⟩ := collide (S.erase r) F (hg F hf) hc
  obtain ⟨hxr,hxS⟩ := mem_erase.mp hx
  obtain ⟨hyr,hyS⟩ := mem_erase.mp hy
  have hlt := miss_lt hf he
  by_cases hd : ∃ G ∈ miss A x.1 y.1, ¬ same G x.2 y.2
  · obtain ⟨G,hG,hnot⟩ := hd
    have hcard := card_join hS hxS hyS hxy false false
    have hsub := miss_sub A x.1 y.1
    have hn : link x y false false ≠ r := by
      intro h
      exact hS x hxS r hr hxr true false (congrArg Prod.fst h)
    refine Sol.step x y false false hxS hyS hxy ?_
    exact five_extra _ (miss A x.1 y.1) (sep_join hS hxS hyS hxy false false) (by omega)
      (fun H h => hg H (hsub h)) (by omega) r (keep hr hxr.symm hyr.symm false false)
      (live_sub hl hsub) (link x y false false) (mem_insert_self ..) hn G hG hnot
  by_cases hsmall : (miss A x.1 y.1).card ≤ 1
  · have hcard := card_join hS hxS hyS hxy false false
    have hsub := miss_sub A x.1 y.1
    refine Sol.step x y false false hxS hyS hxy ?_
    exact last _ _ (sep_join hS hxS hyS hxy false false) (by omega)
      (fun H h => hg H (hsub h)) hsmall r (keep hr hxr.symm hyr.symm false false)
      (live_sub hl hsub)
  have hsub := miss_sub A x.2 y.2
  have hdis : Disjoint (miss A x.1 y.1) (miss A x.2 y.2) :=
    disjoint_left.mpr (by intro G h1 h2; exact hd ⟨G,h1,(mem_filter.mp h2).2⟩)
  have htot := card_le_card (union_subset (miss_sub A x.1 y.1) hsub)
  rw [card_union_of_disjoint hdis] at htot
  have hcard := card_join hS hxS hyS hxy true true
  refine Sol.step x y true true hxS hyS hxy ?_
  exact last _ (miss A x.2 y.2) (sep_join hS hxS hyS hxy true true) (by omega)
    (fun H h => hg H (hsub h)) (by omega) r (keep hr hxr.symm hyr.symm true true)
    (live_sub hl hsub)

end Hits

namespace Hits
open scoped Classical

private theorem sparse {ι α : Type} [DecidableEq α] (A : Finset ι) (D : Finset α)
    (p q : ι → α) (hd : D.card = 5) (ha : A.card = 5)
    (he : ∀ i, p i ∈ D ∧ q i ∈ D ∧ p i ≠ q i)
    (hu : ∀ i j, (p i = p j ∧ q i = q j ∨ p i = q j ∧ q i = p j) → i = j)
    (hm : ∀ i j, p i = p j ∨ p i = q j ∨ q i = p j ∨ q i = q j) :
    False := by
  let S (x : α) := A.filter fun i => x = p i ∨ x = q i
  have deg (x : α) (hx : x ∈ D) : (S x).card ≤ 2 := by
    let t (i : ι) := if x = p i then q i else p i
    have hs (i : ι) (hi : i ∈ S x) :
        x = p i ∧ t i = q i ∨ x = q i ∧ t i = p i := by
      have h := (Finset.mem_filter.mp hi).2
      unfold t
      split <;> grind
    have inj : Set.InjOn t ↑(S x) := by
      intro i hi j hj heq
      apply hu
      rcases hs i hi with ⟨_,_⟩ | ⟨_,_⟩ <;>
        rcases hs j hj with ⟨_,_⟩ | ⟨_,_⟩ <;> grind
    have hlt : (S x).card < A.card := by
      have hle : (S x).card ≤ (D.erase x).card := by
        apply Finset.card_le_card_of_injOn t _ inj
        intro i hi
        apply Finset.mem_erase.mpr
        obtain ⟨hp,hq,hne⟩ := he i
        rcases hs i hi with ⟨_,_⟩ | ⟨_,_⟩ <;> grind
      rw [Finset.card_erase_of_mem hx,hd] at hle
      omega
    obtain ⟨j,hj,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hxj : ¬(x = p j ∨ x = q j) := fun h => hout (Finset.mem_filter.mpr ⟨hj,h⟩)
    have hle : (S x).card ≤ ({p j, q j} : Finset α).card := by
      apply Finset.card_le_card_of_injOn t _ inj
      intro i hi
      change t i ∈ ({p j, q j} : Finset α)
      simp only [Finset.mem_insert,Finset.mem_singleton]
      have h := hm i j
      rcases hs i hi with ⟨_,_⟩ | ⟨_,_⟩ <;> grind
    exact hle.trans (Finset.card_le_two)
  obtain ⟨i,_⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hsub : A ⊆ S (p i) ∪ S (q i) := by
    intro j hj
    simp only [S, Finset.mem_union, Finset.mem_filter, hj, true_and]
    exact (or_assoc ..).mpr (hm i j)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hp := deg (p i) (he i).1
  have hq := deg (q i) (he i).2.1
  omega

theorem matching (D : Forest) (A : Finset Part) (hd : D.card = 5) (ha : A.card = 5)
    (hg : ∀ F ∈ A, good F)
    (nod : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ F ∈ A, ∀ G ∈ A,
      same F x.1 y.1 → same G x.1 y.1 → F = G) :
    ∃ p ∈ D, ∃ q ∈ D, p ≠ q ∧ ∃ u ∈ rest D p q, ∃ v ∈ rest D p q,
      u ≠ v ∧ ∃ F ∈ A, ∃ G ∈ A, F ≠ G ∧ same F p.1 q.1 ∧ same G u.1 v.1 := by
  have select (F : A) : ∃ x y : Pair, x ∈ D ∧ y ∈ D ∧ x ≠ y ∧ same F.val x.1 y.1 := by
    obtain ⟨x,hx,y,hy,hne,h⟩ := collide D F.val (hg F.val F.property) hd.ge
    exact ⟨x,y,hx,hy,hne,h⟩
  choose p q he using select
  by_contra bad
  refine sparse A.attach D p q hd (by simpa using ha) ?_ ?_ ?_
  · intro i
    obtain ⟨hp,hq,hne,_⟩ := he i
    exact ⟨hp,hq,hne⟩
  · intro i j h
    obtain ⟨hp,hq,hne,h₁⟩ := he i
    apply Subtype.ext
    apply nod _ hp _ hq hne _ i.property _ j.property h₁
    rcases h with ⟨e,f⟩ | ⟨e,f⟩
    · rw [e,f]
      exact (he j).2.2.2
    · rw [e,f]
      obtain ⟨B,hB,hpB,hqB⟩ := (he j).2.2.2
      exact ⟨B,hB,hqB,hpB⟩
  · intro i j
    by_cases h : i = j
    · exact Or.inl (congrArg p h)
    by_contra hn
    obtain ⟨hp,hq,hne,h₁⟩ := he i
    obtain ⟨hu,hv,hne',h₂⟩ := he j
    refine bad ⟨_,hp,_,hq,hne,p j,?_,q j,?_,hne',_,i.property,_,j.property,
      fun e => h (Subtype.ext e),h₁,h₂⟩
    · exact Finset.mem_erase.mpr ⟨fun e => hn (.inr (.inr (.inl e.symm))),
        Finset.mem_erase.mpr ⟨fun e => hn (.inl e.symm),hu⟩⟩
    · exact Finset.mem_erase.mpr ⟨fun e => hn (.inr (.inr (.inr e.symm))),
        Finset.mem_erase.mpr ⟨fun e => hn (.inr (.inl e.symm)),hv⟩⟩

end Hits

namespace Hits
open scoped Classical
open Finset

theorem sevenFirst (S : Forest) (B : Finset Part) (r : Pair) (D : Forest)
    (hS : sep S) (hs : S.card = 7) (hb : B.card ≤ 5) (hg : ∀ F ∈ B, good F)
    (hr : r ∈ S) (hl : live B r) (hD : D ⊆ S.erase r) (hd : D.card = 5) :
    Sol S B ∨ ∃ p ∈ D, ∃ q ∈ D, p ≠ q ∧ ∃ u ∈ rest D p q, ∃ v ∈ rest D p q,
      u ≠ v ∧ (miss (miss B p.1 q.1) u.1 v.1).card ≤ 3 := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨F,hF⟩
  · exact Or.inl (Sol.done _)
  by_cases small : ∃ p ∈ D, ∃ q ∈ D, p ≠ q ∧ (miss B p.1 q.1).card ≤ 3
  · obtain ⟨p,hp,q,hq,hne,hm⟩ := small
    obtain ⟨hpr,hpS⟩ := mem_erase.mp (hD hp)
    obtain ⟨hqr,hqS⟩ := mem_erase.mp (hD hq)
    have hc := card_join hS hpS hqS hne false false
    have hsub := miss_sub B p.1 q.1
    refine Or.inl (Sol.step p q false false hpS hqS hne ?_)
    exact six _ (miss B p.1 q.1) (sep_join hS hpS hqS hne false false) (by omega)
      (fun G h => hg G (hsub h)) hm r (keep hr hpr.symm hqr.symm false false)
      (live_sub hl hsub)
  have large (x : Pair) (hx : x ∈ D) (y : Pair) (hy : y ∈ D) (hne : x ≠ y) :
      3 < (miss B x.1 y.1).card := lt_of_not_ge (fun h => small ⟨x,hx,y,hy,hne,h⟩)
  have hb5 : B.card = 5 := by
    obtain ⟨x,hx,y,hy,hne,he⟩ := collide D F (hg F hF) hd.ge
    have h₁ := large x hx y hy hne
    have h₂ := miss_lt hF he
    omega
  have nod : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ G ∈ B, ∀ H ∈ B,
      same G x.1 y.1 → same H x.1 y.1 → G = H := by
    intro x hx y hy hne G hG H hH h1 h2
    have hlm := large x hx y hy hne
    have heq := card_filter_add_card_filter_not (s := B) (fun K => same K x.1 y.1)
    have hle : (B.filter (fun K => same K x.1 y.1)).card ≤ 1 := by
      unfold miss at hlm
      omega
    exact card_le_one.mp hle _ (mem_filter.mpr ⟨hG,h1⟩) _ (mem_filter.mpr ⟨hH,h2⟩)
  obtain ⟨p,hp,q,hq,hne,u,hu,v,hv,huv,G,hG,H,hH,hGH,h1,h2⟩ :=
    matching D B hd hb5 hg nod
  have hH' : H ∈ miss B p.1 q.1 :=
    mem_filter.mpr ⟨hH,fun h => hGH (nod p hp q hq hne G hG H hH h1 h)⟩
  have h₁ := miss_lt hH' h2
  have h₂ := miss_lt hG h1
  exact Or.inr ⟨p,hp,q,hq,hne,u,hu,v,hv,huv,by omega⟩

end Hits

namespace Hits
open scoped Classical
open Finset

theorem seven (five : ∀ (S : Forest) (A : Finset Part), sep S → S.card = 5 →
    (∀ F ∈ A, good F) → A.card ≤ 3 → ∀ r e f : Pair, r ∈ S → e ∈ S → f ∈ S →
    r ≠ e → r ≠ f → e ≠ f → live A r → live A e → live A f →
    (A.card = 3 → ∀ i j : V, i ≠ j → ∃ F ∈ A, ¬ same F i j) →
    (∃ x ∈ S, x ≠ r ∧ x ≠ e ∧ x ≠ f ∧ x.1 ≠ x.2) → Sol S A)
    (S : Forest) (B : Finset Part) (hS : sep S) (hs : S.card = 7)
    (hb : B.card ≤ 5) (hg : ∀ F ∈ B, good F)
    (hno : ∀ i j : V, i ≠ j → (B.filter (fun F => same F i j)).card ≤ 2)
    (hyp : ∃ (r : Pair) (D : Forest), r ∈ S ∧ live B r ∧ D ⊆ S.erase r ∧ D.card = 5 ∧
      (((∀ p ∈ D, p.1 = p.2) ∧ (∃ e ∈ (S.erase r) \ D, e.1 ≠ e.2)) ∨
        (∃ e ∈ (S.erase r) \ D, live B e ∧
        ∃ f : Pair, ∀ p ∈ D, p ≠ f → p.1 = p.2))) : Sol S B := by
  obtain ⟨r,D,hr,lr,hD,hd,diag⟩ := hyp
  rcases sevenFirst S B r D hS hs hb hg hr lr hD hd with h |
    ⟨p,hp,q,hq,hpq,u,hu,v,hv,huv,ha⟩
  · exact h
  have memS {x : Pair} (h : x ∈ D) : x ∈ S := (mem_erase.mp (hD h)).2
  have memD {x : Pair} (h : x ∈ rest D p q) : x ∈ D :=
    (mem_erase.mp (mem_erase.mp h).2).2
  have memR {x : Pair} (h : x ∈ rest D p q) : x ∈ rest S p q :=
    mem_erase.mpr ⟨(mem_erase.mp h).1,mem_erase.mpr
      ⟨(mem_erase.mp (mem_erase.mp h).2).1,memS (memD h)⟩⟩
  let P := link p q false false
  let Q := link u v false false
  let M := join S p q false false
  let N := join M u v false false
  let A := miss (miss B p.1 q.1) u.1 v.1
  have huM : u ∈ M := mem_insert_of_mem (memR hu)
  have hvM : v ∈ M := mem_insert_of_mem (memR hv)
  have hM : sep M := sep_join hS (memS hp) (memS hq) hpq false false
  have hN : sep N := sep_join hM huM hvM huv false false
  have hcard : N.card = 5 := by
    have h1 : M.card + 1 = 7 := (card_join hS (memS hp) (memS hq) hpq false false).trans hs
    have h2 : N.card + 1 = M.card := card_join hM huM hvM huv false false
    omega
  have sub : A ⊆ B := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  refine Sol.step p q false false (memS hp) (memS hq) hpq
    (Sol.step u v false false huM hvM huv ?_)
  change Sol N A
  have pnew : P ∉ rest S p q := link_new hS (memS hp) (memS hq) hpq false false
  have qnew : Q ∉ rest M u v := link_new hM huM hvM huv false false
  have pold : P ∈ rest M u v :=
    mem_erase.mpr ⟨ne_of_mem_of_not_mem (memR hv) pnew |>.symm,
      mem_erase.mpr ⟨ne_of_mem_of_not_mem (memR hu) pnew |>.symm,mem_insert_self ..⟩⟩
  have hpN : P ∈ N := mem_insert_of_mem pold
  have hqN : Q ∈ N := mem_insert_self ..
  have carry (x : Pair) (hx : x ∈ S) (hne : x ∉ D) : x ∈ N ∧ x ≠ P ∧ x ≠ Q := by
    have ne {y : Pair} (hy : y ∈ D) : x ≠ y := fun h => hne (h.symm ▸ hy)
    have h1 : x ∈ rest S p q := mem_erase.mpr ⟨ne hq,mem_erase.mpr ⟨ne hp,hx⟩⟩
    have h2 : x ∈ rest M u v := mem_erase.mpr ⟨ne (memD hv),mem_erase.mpr
      ⟨ne (memD hu),mem_insert_of_mem h1⟩⟩
    exact ⟨mem_insert_of_mem h2,ne_of_mem_of_not_mem h1 pnew,ne_of_mem_of_not_mem h2 qnew⟩
  obtain ⟨hrN,hrP,hrQ⟩ := carry r hr (fun h => (mem_erase.mp (hD h)).1 rfl)
  have lp (h1 : p.1 = p.2) (h2 : q.1 = q.2) : live A P := by
    intro F hF
    change ¬ same F p.2 q.2
    rw [← h1,← h2]
    exact (mem_filter.mp (mem_filter.mp hF).1).2
  have lq (h1 : u.1 = u.2) (h2 : v.1 = v.2) : live A Q := by
    intro F hF
    change ¬ same F u.2 v.2
    rw [← h1,← h2]
    exact (mem_filter.mp hF).2
  have hcut (h3 : A.card = 3) (i j : V) (hij : i ≠ j) : ∃ F ∈ A, ¬ same F i j := by
    obtain ⟨F,hF,hn⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (hno i j hij) (show 2 < A.card by omega))
    exact ⟨F,hF,fun h => hn (mem_filter.mpr ⟨sub hF,h⟩)⟩
  have solve := five N A hN hcard (fun F h => hg F (sub h)) ha r
  have hPQ := ne_of_mem_of_not_mem pold qnew
  rcases diag with ⟨h,e,he,hen⟩ | ⟨e,he,le',f,h⟩
  · obtain ⟨heR,heD⟩ := mem_sdiff.mp he
    obtain ⟨her,heS⟩ := mem_erase.mp heR
    obtain ⟨heN,heP,heQ⟩ := carry e heS heD
    exact solve P Q hrN hpN hqN hrP hrQ hPQ (live_sub lr sub)
      (lp (h p hp) (h q hq)) (lq (h u (memD hu)) (h v (memD hv))) hcut
      ⟨e,heN,her,heP,heQ,hen⟩
  obtain ⟨heR,heD⟩ := mem_sdiff.mp he
  obtain ⟨her,heS⟩ := mem_erase.mp heR
  obtain ⟨heN,heP,heQ⟩ := carry e heS heD
  by_cases hf : f ∈ rest D p q
  · obtain ⟨hfq,hfp,_⟩ := (show f ≠ q ∧ f ≠ p ∧ f ∈ D by
      simpa only [rest,mem_erase] using hf)
    exact solve e P hrN heN hpN her.symm hrP heP (live_sub lr sub)
      (live_sub le' sub) (lp (h p hp hfp.symm) (h q hq hfq.symm)) hcut
      ⟨Q,hqN,hrQ.symm,heQ.symm,hPQ.symm,hM u huM v hvM huv true true⟩
  exact solve e Q hrN heN hqN her.symm hrQ heQ (live_sub lr sub) (live_sub le' sub)
    (lq (h u (memD hu) (ne_of_mem_of_not_mem hu hf))
      (h v (memD hv) (ne_of_mem_of_not_mem hv hf))) hcut
    ⟨P,hpN,hrP.symm,heP.symm,hPQ,hS p (memS hp) q (memS hq) hpq true true⟩

end Hits

noncomputable section
open scoped Classical
open Finset
namespace Hits

private theorem early_mem (x : V) : (x,x) ∈ start :=
  mem_image.mpr ⟨x,mem_univ _,rfl⟩

private theorem early_diag {x : Pair} (h : x ∈ start) : x.1 = x.2 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  rfl

private theorem early_cover (S : Forest) (p q : V)
    (h : ∀ i : V, ∃ x ∈ S, ∃ a, tip x a = i) :
    ∀ i : V, ∃ x ∈ join S (p,p) (q,q) false false, ∃ a, tip x a = i := by
  intro i
  obtain ⟨x,hx,a,rfl⟩ := h i
  by_cases hp : x = (p,p)
  · subst x
    exact ⟨(p,q),mem_insert_self ..,false,by cases a <;> rfl⟩
  by_cases hq : x = (q,q)
  · subst x
    exact ⟨(p,q),mem_insert_self ..,true,by cases a <;> rfl⟩
  exact ⟨x,mem_insert_of_mem (mem_erase.mpr ⟨hq,mem_erase.mpr ⟨hp,hx⟩⟩),a,rfl⟩

private theorem early_sep : sep start := by
  intro p hp q hq hn a b
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hq
  exact fun h => hn (by simp_all [tip])

private theorem early_card : start.card = 10 := by
  have hi : Function.Injective (fun i : V => (i,i)) :=
    fun _ _ h => congrArg Prod.fst h
  rw [start,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

-- Eight remaining vertices already supply 8·8 > 8·7 incidences.
private theorem early_second (B : Finset Part) (U : Finset V) (hu : U.card = 8)
    (hg : ∀ F ∈ B, good F) (hb : B.card ≤ 9) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ (miss B x y).card ≤ 7 := by
  by_cases h : 7 < B.card
  · obtain ⟨x,hx,y,hy,hne,hm⟩ := pick B U hg 8 1 (.inr ⟨hu,rfl⟩) (by rw [hu]; omega)
    exact ⟨x,hx,y,hy,hne,by omega⟩
  · obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < U.card by omega)
    exact ⟨x,hx,y,hy,hne,(card_le_card (miss_sub _ _ _)).trans (le_of_not_gt h)⟩

theorem early (A : Finset Part) (ha : A.card = 12) (hg : ∀ F ∈ A, good F)
    (finish : ∀ (S : Forest) (B : Finset Part) (r t : Pair),
      sep S → S.card = 8 → B.card ≤ 7 → (∀ F ∈ B, good F) →
      r ∈ S → t ∈ S → r ≠ t → live B r → live B t →
      (∀ x ∈ S, x ≠ r → x ≠ t → x.1 = x.2) →
      (∀ i : V, ∃ x ∈ S, ∃ a, tip x a = i) → Sol S B) : Sol start A := by
  have hu : (univ : Finset V).card = 10 := by rw [card_univ,Fintype.card_fin]
  obtain ⟨i,_,j,_,hij,hb⟩ := pick A univ hg 16 2 (.inl ⟨hu,rfl⟩)
    (by rw [hu,ha]; decide)
  let U := ((univ : Finset V).erase i).erase j
  have hU : U.card = 8 := by
    unfold U
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),hu]
  have hg' : ∀ F ∈ miss A i j, good F := fun F h => hg F (miss_sub A i j h)
  obtain ⟨x,hx,y,hy,hxy,hd⟩ := early_second _ U hU hg' (by omega)
  let S := join start (i,i) (j,j) false false
  have hdij : (i,i) ≠ (j,j) := fun e => hij (congrArg Prod.fst e)
  have hdxy : (x,x) ≠ (y,y) := fun e => hxy (congrArg Prod.fst e)
  have hs : sep S := sep_join early_sep (early_mem _) (early_mem _) hdij false false
  have memS (v : V) (hv : v ∈ U) : (v,v) ∈ S := by
    obtain ⟨hj,hi,_⟩ := (show v ≠ j ∧ v ≠ i ∧ v ∈ (univ : Finset V) by
      simpa only [U,mem_erase] using hv)
    exact keep (early_mem v) (fun e => hi (congrArg Prod.fst e))
      (fun e => hj (congrArg Prod.fst e)) false false
  refine Sol.step (i,i) (j,j) false false (early_mem _) (early_mem _) hdij ?_
  refine Sol.step (x,x) (y,y) false false (memS x hx) (memS y hy) hdxy ?_
  have hc : S.card + 1 = 10 :=
    (card_join early_sep (early_mem _) (early_mem _) hdij false false).trans early_card
  have hi : i ≠ x := (mem_erase.mp (mem_erase.mp hx).2).1.symm
  have hj : i ≠ y := (mem_erase.mp (mem_erase.mp hy).2).1.symm
  refine finish (join S (x,x) (y,y) false false) (miss (miss A i j) x y) (i,j) (x,y)
    (sep_join hs (memS x hx) (memS y hy) hdxy false false) ?_ hd
    (fun F h => hg' F (miss_sub _ _ _ h)) ?_ (mem_insert_self ..)
    (fun e => hi (congrArg Prod.fst e)) ?_ ?_ ?_ ?_
  · have h := card_join hs (memS x hx) (memS y hy) hdxy false false
    omega
  · exact keep (show (i,j) ∈ S from mem_insert_self ..)
      (fun e => hi (congrArg Prod.fst e)) (fun e => hj (congrArg Prod.fst e)) false false
  · exact fun F h => (mem_filter.mp (mem_filter.mp h).1).2
  · exact fun F h => (mem_filter.mp h).2
  · intro z hz hr ht
    have hz' : z ∈ S := (mem_erase.mp (mem_erase.mp ((mem_insert.mp hz).resolve_left ht)).2).2
    exact early_diag (mem_erase.mp (mem_erase.mp ((mem_insert.mp hz').resolve_left hr)).2).2
  · exact early_cover _ x y (early_cover _ i j (fun v => ⟨(v,v),early_mem v,false,rfl⟩))

end Hits
end

open scoped Classical
namespace Hits
open Finset

theorem smallSeven (S : Forest) (B : Finset Part) (hS : sep S) (hs : S.card = 7)
    (hb : B.card ≤ 4) (hg : ∀ F ∈ B, good F)
    (ht : (∃ r ∈ S, live B r) ∨ 5 ≤ (S.filter (fun p => p.1 = p.2)).card) : Sol S B := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨F,hF⟩
  · exact Sol.done _
  rcases ht with ⟨r,hr,hl⟩ | h
  · have hc : 5 ≤ (S.erase r).card := by rw [card_erase_of_mem hr,hs]; decide
    obtain ⟨x,hx,y,hy,hxy,hit⟩ := collide _ _ (hg F hF) hc
    obtain ⟨nx,mx⟩ := mem_erase.mp hx
    obtain ⟨ny,my⟩ := mem_erase.mp hy
    have hc' := card_join hS mx my hxy false false
    have hm := miss_lt hF hit
    exact Sol.step _ _ false false mx my hxy
      (six _ (miss B x.1 y.1) (sep_join hS mx my hxy false false) (by omega)
        (fun G hh => hg G (mem_filter.mp hh).1) (by omega) r
        (keep hr nx.symm ny.symm false false) (live_sub hl (miss_sub _ _ _)))
  · obtain ⟨x,hx,y,hy,hxy,hit⟩ := collide _ _ (hg F hF) h
    obtain ⟨mx,ex⟩ := mem_filter.mp hx
    obtain ⟨my,ey⟩ := mem_filter.mp hy
    have hc' := card_join hS mx my hxy false false
    have hm := miss_lt hF hit
    refine Sol.step _ _ false false mx my hxy
      (six _ (miss B x.1 y.1) (sep_join hS mx my hxy false false) (by omega)
        (fun G hh => hg G (mem_filter.mp hh).1) (by omega) (link x y false false)
        (mem_insert_self ..) ?_)
    intro G hG
    change ¬ same G x.2 y.2
    rw [← ex,← ey]
    exact (mem_filter.mp hG).2

theorem triple
    (S : Forest) (B : Finset Part) (r t : Pair) (hS : sep S) (hs : S.card = 8)
    (hb : B.card ≤ 7) (hg : ∀ F ∈ B, good F) (hr : r ∈ S) (ht : t ∈ S)
    (hrt : r ≠ t) (hlr : live B r) (hlt : live B t)
    (hi : ∀ x ∈ S, x ≠ r → x ≠ t → x.1 = x.2)
    (cov : ∀ i : V, ∃ x ∈ S, ∃ a, tip x a = i)

    (hbad : ¬ ∀ i j : V, i ≠ j → (B.filter (fun F => same F i j)).card ≤ 2) : Sol S B := by
  obtain ⟨i,h⟩ := not_forall.mp hbad
  obtain ⟨j,h⟩ := not_forall.mp h
  obtain ⟨hne,h⟩ := not_imp.mp h
  have he := card_filter_add_card_filter_not (s := B) (fun F => same F i j)
  have hm : (miss B i j).card + 3 ≤ B.card := by unfold miss; omega
  obtain ⟨p,hp,a,rfl⟩ := cov i
  obtain ⟨q,hq,b,rfl⟩ := cov j
  -- A hit on distinct labels cannot lie inside either surviving live pair.
  have hpq : p ≠ q := by
    rintro rfl
    have hl : live B p := by
      by_cases hpr : p = r
      · exact hpr.symm ▸ hlr
      by_cases hpt : p = t
      · exact hpt.symm ▸ hlt
      exact (hne (by simp [tip,hi p hp hpr hpt])).elim
    have hsub : B ⊆ miss B (tip p a) (tip p b) := by
      intro F hF
      refine mem_filter.mpr ⟨hF,?_⟩
      rintro ⟨D,hD,hiD,hjD⟩
      cases a <;> cases b
      · exact hne rfl
      · exact hl F hF ⟨D,hD,hiD,hjD⟩
      · exact hl F hF ⟨D,hD,hjD,hiD⟩
      · exact hne rfl
    have := card_le_card hsub
    omega
  have hc := card_join hS hp hq hpq a b
  have hsub := miss_sub B (tip p a) (tip q b)
  refine Sol.step p q a b hp hq hpq (smallSeven _ _ (sep_join hS hp hq hpq a b)
    (by omega) (by omega) (fun F hF => hg F (hsub hF)) ?_)
  -- Without a live component, every untouched component is a singleton.
  by_cases h : ∃ x ∈ join S p q a b, live (miss B (tip p a) (tip q b)) x
  · exact Or.inl h
  right
  have hrest : rest S p q ⊆ (join S p q a b).filter (fun x => x.1 = x.2) := by
    intro x hx
    have hj : x ∈ join S p q a b := mem_insert_of_mem hx
    have hxS := (mem_erase.mp (mem_erase.mp hx).2).2
    refine mem_filter.mpr ⟨hj,hi x hxS ?_ ?_⟩
    · rintro rfl
      exact h ⟨x,hj,live_sub hlr hsub⟩
    · rintro rfl
      exact h ⟨x,hj,live_sub hlt hsub⟩
  apply le_trans _ (card_le_card hrest)
  unfold rest
  rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm,hq⟩),card_erase_of_mem hp,hs]
  decide

end Hits

open scoped Classical
namespace Hits
open Finset

theorem thirdPlus (finish : ∀ (S : Forest) (B : Finset Part), sep S → S.card = 7 →
    B.card ≤ 5 → (∀ F ∈ B, good F) →
    (∀ i j : V, i ≠ j → (B.filter (fun F => same F i j)).card ≤ 2) →
    (∃ (r : Pair) (D : Forest), r ∈ S ∧ live B r ∧ D ⊆ S.erase r ∧ D.card = 5 ∧
      (((∀ p ∈ D, p.1 = p.2) ∧ (∃ e ∈ (S.erase r) \ D, e.1 ≠ e.2)) ∨
        (∃ e ∈ (S.erase r) \ D, live B e ∧
        ∃ f : Pair, ∀ p ∈ D, p ≠ f → p.1 = p.2))) → Sol S B)
    (S : Forest) (B : Finset Part) (r t : Pair) (hS : sep S) (hs : S.card = 8)
    (hb : B.card ≤ 7) (hg : ∀ F ∈ B, good F) (hr : r ∈ S) (ht : t ∈ S)
    (hrt : r ≠ t) (hlr : live B r) (hlt : live B t)
    (hi : ∀ x ∈ S, x ≠ r → x ≠ t → x.1 = x.2)
    (cov : ∀ i : V, ∃ x ∈ S, ∃ a, tip x a = i)
    (hno : ∀ i j : V, i ≠ j → (B.filter (fun F => same F i j)).card ≤ 2) : Sol S B := by
  rcases B.eq_empty_or_nonempty with rfl | hn
  · exact Sol.done S
  have hrne : r.1 ≠ r.2 := by
    obtain ⟨F,hF⟩ := hn
    obtain ⟨D,hD,hd⟩ := ((hg F hF).2 r.1).exists
    exact fun h => hlr F hF ⟨D,hD,hd,h ▸ hd⟩
  let U := ((univ : Finset V).erase r.1).erase r.2
  have hu : U.card = 8 := by
    unfold U
    rw [card_erase_of_mem (mem_erase.mpr ⟨hrne.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have tu (b : Bool) : tip t b ∈ U :=
    mem_erase.mpr ⟨hS t ht r hr hrt.symm b true,
      mem_erase.mpr ⟨hS t ht r hr hrt.symm b false,mem_univ _⟩⟩
  have ru (x : Pair) (b : Bool) (hx : tip x b ∈ U) : r ≠ x := by
    rintro rfl
    cases b
    · exact (mem_erase.mp (mem_erase.mp hx).2).1 rfl
    · exact (mem_erase.mp hx).1 rfl
  obtain ⟨i,hiU,j,hjU,hne,hm,hltB⟩ := pick8 B U hg hu t (tu false) (tu true) hlt hb hn
  obtain ⟨p,hp,a,rfl⟩ := cov i
  obtain ⟨q,hq,b,rfl⟩ := cov j
  have hrp := ru p a hiU
  have hrq := ru q b hjU
  have hpq : p ≠ q := by
    rintro rfl
    have hl : live B p := by
      by_cases hpt : p = t
      · exact hpt.symm ▸ hlt
      exact (hne (by simp [tip,hi p hp hrp.symm hpt])).elim
    apply hltB.not_ge
    apply card_le_card
    intro F hF
    refine mem_filter.mpr ⟨hF,?_⟩
    rintro ⟨D,hD,hiD,hjD⟩
    cases a <;> cases b
    · exact hne rfl
    · exact hl F hF ⟨D,hD,hiD,hjD⟩
    · exact hl F hF ⟨D,hD,hjD,hiD⟩
    · exact hne rfl
  let J := join S p q a b
  have hc : J.card = 7 := by
    have h : J.card + 1 = 8 := (card_join hS hp hq hpq a b).trans hs
    omega
  have hsub := miss_sub B (tip p a) (tip q b)
  refine Sol.step p q a b hp hq hpq (finish J _ (sep_join hS hp hq hpq a b)
    hc hm (fun F hF => hg F (hsub hF)) ?_ ?_)
  · intro i j hij
    refine le_trans (card_le_card ?_) (hno i j hij)
    exact fun F h => mem_filter.mpr ⟨hsub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hrJ : r ∈ J := keep hr hrp hrq a b
  have hrR : r ∈ rest S p q := mem_erase.mpr ⟨hrq,mem_erase.mpr ⟨hrp,hr⟩⟩
  have old {x : Pair} (h : x ∈ rest S p q) : x ∈ S :=
    (mem_erase.mp (mem_erase.mp h).2).2
  by_cases htJ : t ∈ J
  · have htE : t ∈ J.erase r := mem_erase.mpr ⟨hrt.symm,htJ⟩
    refine ⟨r,(J.erase r).erase t,hrJ,live_sub hlr hsub,erase_subset _ _,?_,
      Or.inr ⟨t,mem_sdiff.mpr ⟨htE,notMem_erase _ _⟩,live_sub hlt hsub,link p q a b,?_⟩⟩
    · rw [card_erase_of_mem htE,card_erase_of_mem hrJ,hc]
    · intro x hx hxne
      obtain ⟨hxt,hxr,hxJ⟩ := (show x ≠ t ∧ x ≠ r ∧ x ∈ J by
        simpa only [mem_erase] using hx)
      exact hi x (old ((mem_insert.mp hxJ).resolve_left hxne)) hxr hxt
  · refine ⟨r,(rest S p q).erase r,hrJ,live_sub hlr hsub,?_,?_,Or.inl ⟨?_,?_⟩⟩
    · intro x hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_insert_of_mem (mem_erase.mp hx).2⟩
    · rw [card_erase_of_mem hrR]
      unfold rest
      rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm,hq⟩),card_erase_of_mem hp,hs]
    · intro x hx
      obtain ⟨hxr,hxR⟩ := mem_erase.mp hx
      exact hi x (old hxR) hxr (fun h => htJ (h ▸ (show x ∈ J from mem_insert_of_mem hxR)))
    · have n := link_new hS hp hq hpq a b
      refine ⟨link p q a b,mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_,mem_insert_self ..⟩,?_⟩,
        hS p hp q hq hpq (!a) (!b)⟩
      · exact (ne_of_mem_of_not_mem hrR n).symm
      · exact fun h => n (mem_erase.mp h).2

end Hits

noncomputable section
open scoped Classical
namespace Hits

private def buildTouch (F : Part) (l : List V) : Prop :=
  ∃ a b : V, same F a b ∧ ∃ u v : List V, l = u ++ a :: b :: v

private def buildEnds (p : Pair) (l : List V) : Prop :=
  (∃ u, l = p.1 :: u) ∧ (∃ v, l = v ++ [p.2])

private def out (l : List V) (a : Bool) := if a then l else l.reverse

private theorem out_buildEnds {p : Pair} {l : List V} (h : buildEnds p l) (a : Bool) :
    (∃ u, out l a = tip p (!a) :: u) ∧ (∃ v, out l a = v ++ [tip p a]) := by
  rcases h with ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  cases a
  · exact ⟨⟨v.reverse,by simp [out,hv,tip]⟩, ⟨u.reverse,by simp [out,hu,tip]⟩⟩
  · exact ⟨⟨u,hu⟩,⟨v,hv⟩⟩

private theorem out_buildTouch {F : Part} {l : List V} (h : buildTouch F l) (a : Bool) :
    buildTouch F (out l a) := by
  cases a
  · obtain ⟨x,y,⟨B,hB,hx,hy⟩,u,v,hl⟩ := h
    exact ⟨y,x,⟨B,hB,hy,hx⟩,v.reverse,u.reverse,by simp [hl,out,List.append_assoc]⟩
  · exact h

private theorem buildTouch_append {F : Part} {l : List V} (h : buildTouch F l) (s t : List V) :
    buildTouch F (s ++ l ++ t) := by
  obtain ⟨x,y,hxy,u,v,hl⟩ := h
  exact ⟨x,y,hxy,s ++ u,v ++ t, by simp [hl,List.append_assoc]⟩

private theorem flat_weight {ι : Type} (f : ι → List V) (l : List ι) :
    (↑(l.flatMap f) : Multiset V) = (l.map (fun p => (↑(f p) : Multiset V))).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.flatMap_cons,← Multiset.coe_add,List.map_cons,List.sum_cons,ih]

private theorem weight_out (l : List V) (a : Bool) : (↑(out l a) : Multiset V) = ↑l := by
  cases a <;> simp [out]

private theorem weight_start :
    (∑ p ∈ start, (↑[p.1] : Multiset V)) = ↑(List.finRange 10) := by
  unfold start
  rw [Finset.sum_image (by intro i _ j _ h; exact congrArg Prod.fst h)]
  rw [← List.toFinset_finRange 10, List.sum_toFinset _ (List.nodup_finRange _), ← flat_weight]
  simp

private theorem sep_singletons : sep start := by
  intro p hp q hq h a b he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
  simp only [tip,ite_self] at he
  exact h (by rw [he])

private theorem assemble {S : Forest} {A : Finset Part} (hs : Sol S A) :
    sep S → ∀ f : Pair → List V, (∀ p ∈ S, buildEnds p (f p)) →
    ∃ l : List V, (↑l : Multiset V) = ∑ p ∈ S, (↑(f p) : Multiset V) ∧
      ∀ F, (F ∈ A ∨ ∃ p ∈ S, buildTouch F (f p)) → buildTouch F l := by
  induction hs with
  | done S =>
    intro _ f _
    refine ⟨S.toList.flatMap f, ?_, ?_⟩
    · rw [flat_weight, ← List.sum_toFinset _ (Finset.nodup_toList S), Finset.toList_toFinset]
    · rintro F (h | ⟨p,hp,ht⟩)
      · exact False.elim (Finset.notMem_empty _ h)
      · obtain ⟨s,t,he⟩ := List.mem_iff_append.mp (Finset.mem_toList.mpr hp)
        rw [he, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
        exact buildTouch_append ht _ _
  | @step S A p q a b hp hq hn _ ih =>
    intro hd f hf
    let r := link p q a b
    let g (x : Pair) := if x = r then out (f p) a ++ out (f q) (!b) else f x
    have hr : r ∉ rest S p q := link_new hd hp hq hn a b
    have hm : r ∈ join S p q a b := Finset.mem_insert_self _ _
    have he : g r = out (f p) a ++ out (f q) (!b) := ite_eq_left rfl
    have hu {x : Pair} (hx : x ∈ rest S p q) : g x = f x :=
      ite_eq_right (by rintro rfl; exact hr hx)
    have hp' := out_buildEnds (hf p hp) a
    have hq' := out_buildEnds (hf q hq) (!b)
    have hg : ∀ x ∈ join S p q a b, buildEnds x (g x) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxr | hx
      · change x = r at hxr
        rw [hxr, he]
        obtain ⟨u,hu'⟩ := hp'.1
        obtain ⟨v,hv'⟩ := hq'.2
        exact ⟨⟨u ++ out (f q) (!b),by rw [hu',List.cons_append]; rfl⟩,
          ⟨out (f p) a ++ v,by rw [hv',List.append_assoc]; rfl⟩⟩
      · rw [hu hx]
        exact hf x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
    obtain ⟨l,hl,hw⟩ := ih (sep_join hd hp hq hn a b) g hg
    refine ⟨l,?_,?_⟩
    · rw [hl,join,Finset.sum_insert hr]
      have hrest : (∑ x ∈ rest S p q, (↑(g x) : Multiset V)) =
          ∑ x ∈ rest S p q, (↑(f x) : Multiset V) :=
        Finset.sum_congr rfl fun _ hx => congrArg _ (hu hx)
      change (↑(g r) : Multiset V) + _ = _
      rw [he,← Multiset.coe_add,weight_out,weight_out,hrest,add_assoc,rest,
          Finset.add_sum_erase _ (fun x => (↑(f x) : Multiset V)) (Finset.mem_erase.mpr ⟨hn.symm,hq⟩),
          Finset.add_sum_erase _ (fun x => (↑(f x) : Multiset V)) hp]
    · intro F hF
      apply hw F
      rcases hF with hF | ⟨x,hx,ht⟩
      · by_cases hh : same F (tip p a) (tip q b)
        · refine .inr ⟨r,hm,tip p a,tip q b,hh,?_⟩
          obtain ⟨s,hs'⟩ := hp'.2
          obtain ⟨t,ht'⟩ := hq'.1
          exact ⟨s,t,by rw [he,hs',ht']; simp⟩
        · exact .inl (Finset.mem_filter.mpr ⟨hF,hh⟩)
      · right
        by_cases hxp : x = p
        · subst x
          exact ⟨r,hm,by rw [he]; exact buildTouch_append (out_buildTouch ht a) [] _⟩
        by_cases hxq : x = q
        · subst x
          refine ⟨r,hm,?_⟩
          rw [he]
          simpa using buildTouch_append (out_buildTouch ht (!b)) (out (f p) a) []
        have hx' : x ∈ rest S p q :=
          Finset.mem_erase.mpr ⟨hxq,Finset.mem_erase.mpr ⟨hxp,hx⟩⟩
        exact ⟨x,Finset.mem_insert_of_mem hx',by rw [hu hx']; exact ht⟩

theorem build (A : Finset Part) (hs : Sol start A) :
    ∃ l : List V, l.Perm (List.finRange 10) ∧ ∀ F ∈ A, ∃ a b : V, same F a b ∧
      ∃ u v : List V, l = u ++ a :: b :: v := by
  have he : ∀ p ∈ start, buildEnds p [p.1] := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨⟨[],rfl⟩,⟨[],rfl⟩⟩
  obtain ⟨l,hl,hw⟩ := assemble hs sep_singletons (fun p => [p.1]) he
  exact ⟨l, Multiset.coe_eq_coe.mp (hl.trans weight_start), fun F hf => hw F (.inl hf)⟩

end Hits
end

namespace Hits

theorem order (A : Finset Part) (l : List V) (hl : l.Perm (List.finRange 10))
    (ha : ∀ F ∈ A, ∃ a b : V, same F a b ∧ ∃ u v : List V, l = u ++ a :: b :: v) :
    ∃ π : Equiv.Perm (Fin 10), ∀ F ∈ A, ∃ B ∈ F, ∃ k : Fin 9,
      π k.castSucc ∈ B ∧ π k.succ ∈ B := by
  have hd : l.Nodup := hl.nodup_iff.mpr (List.nodup_finRange _)
  have hn : l.length = 10 := hl.length_eq.trans List.length_finRange
  let f (i : Fin 10) := l.get (Fin.cast hn.symm i)
  have hf : Function.Injective f := by
    intro i j h
    have h' := hd.injective_get h
    exact Fin.ext (congrArg (@Fin.val l.length) h')
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  intro F hF
  obtain ⟨a,b,⟨B,hB,hA,hb⟩,u,v,e⟩ := ha F hF
  have hs : u.length + (v.length + 2) = 10 := by
    simpa only [List.length_append,List.length_cons] using (congrArg List.length e).symm.trans hn
  have hp : u.length < 9 := by omega
  refine ⟨B,hB,⟨u.length,hp⟩,?_⟩
  change l[u.length]'(by omega) ∈ B ∧ l[u.length+1]'(by omega) ∈ B
  subst l
  simp [List.getElem_append_right,hA,hb]

end Hits

noncomputable section
namespace Hits
open scoped Classical
open Finset

theorem lastTwo (S : Forest) (A : Finset Part) (hs : S.card = 3)
    (hg : ∀ F ∈ A, good F) (ha : A.card ≤ 1)
    (hl : ∀ F ∈ A, 2 ≤ (S.filter fun x => ¬ same F x.1 x.2).card) : Sol S A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨F,hF⟩
  · exact Sol.done S
  let T := S.filter fun x => ¬ same F x.1 x.2
  let R := S.disjSum T
  let c := fun i : V => ((hg F hF).2 i).exists.choose
  have hc (i : V) : c i ∈ F ∧ i ∈ c i := ((hg F hF).2 i).exists.choose_spec
  let v : Pair ⊕ Pair → V := Sum.elim Prod.fst Prod.snd
  have hd : F.card < R.card := by
    rw [(hg F hF).1,show R = S.disjSum T from rfl,card_disjSum,hs]
    have ht : 2 ≤ T.card := hl F hF
    omega
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun i => c (v i)) hd (fun i _ => (hc (v i)).1)
  have hhit : same F (v x) (v y) := ⟨c (v x),(hc _).1,(hc _).2,he.symm ▸ (hc (v y)).2⟩
  have aux : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ a b, same F (tip p a) (tip q b) → Sol S A := by
    intro p hp q hq hpq a b h
    refine Sol.step p q a b hp hq hpq ?_
    have hm : miss A (tip p a) (tip q b) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro G hG
      obtain ⟨hGA,hneg⟩ := mem_filter.mp hG
      exact hneg ((card_le_one.mp ha F hF G hGA) ▸ h)
    rw [hm]
    exact Sol.done _
  cases x with
  | inl p =>
    have hp := inl_mem_disjSum.mp hx
    cases y with
    | inl q =>
      exact aux p hp q (inl_mem_disjSum.mp hy)
        (fun e => hne (congrArg Sum.inl e)) false false hhit
    | inr q =>
      have hq := mem_filter.mp (inr_mem_disjSum.mp hy)
      exact aux p hp q hq.1 (by rintro rfl; exact hq.2 hhit) false true hhit
  | inr p =>
    have hp := mem_filter.mp (inr_mem_disjSum.mp hx)
    cases y with
    | inl q =>
      refine aux q (inl_mem_disjSum.mp hy) p hp.1 ?_ false true ?_
      · rintro rfl
        obtain ⟨B,hB,h1,h2⟩ := hhit
        exact hp.2 ⟨B,hB,h2,h1⟩
      · obtain ⟨B,hB,h1,h2⟩ := hhit
        exact ⟨B,hB,h2,h1⟩
    | inr q =>
      exact aux p hp.1 q (mem_filter.mp (inr_mem_disjSum.mp hy)).1
        (fun e => hne (congrArg Sum.inr e)) true true hhit

theorem allFour (S : Forest) (A : Finset Part) (hS : sep S) (hs : S.card = 4)
    (hg : ∀ F ∈ A, good F) (ha : A.card ≤ 2) (r : Pair) (hr : r ∈ S) (lr : live A r)
    (F : Part) (hf : F ∈ A) (hl : ∀ p ∈ S, ¬ same F p.1 p.2) : Sol S A := by
  by_cases h : A.card ≤ 1
  · exact last S A hS hs.ge hg h r hr lr
  obtain ⟨G,hG⟩ := card_pos.mp (show 0 < (A.erase F).card by
    rw [card_erase_of_mem hf]; omega)
  obtain ⟨hne,hGA⟩ := mem_erase.mp hG
  obtain ⟨x,hx,y,hy,hxy,a,b,hh⟩ := withExtra S G (hg G hGA) hs.ge r hr (lr G hGA)
  have hc := miss_lt hGA hh
  refine Sol.step x y a b hx hy hxy (lastTwo _ _ ?_ (fun H hH => hg H (miss_sub _ _ _ hH))
    (by omega) ?_)
  · have := card_join hS hx hy hxy a b
    omega
  · intro H hH
    have hmem := mem_filter.mp hH
    have e : H = F := by
      by_contra hn
      have eg : G = H := card_le_one.mp (show (A.erase F).card ≤ 1 by
        rw [card_erase_of_mem hf]; omega) G hG H (mem_erase.mpr ⟨hn,hmem.1⟩)
      exact hmem.2 (eg ▸ hh)
    subst H
    have hrest : rest S x y ⊆ (join S x y a b).filter fun p => ¬ same F p.1 p.2 := by
      intro p hp
      exact mem_filter.mpr ⟨mem_insert_of_mem hp,hl p (mem_erase.mp (mem_erase.mp hp).2).2⟩
    refine le_trans ?_ (card_le_card hrest)
    rw [rest,card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,hy⟩),card_erase_of_mem hx,hs]

theorem xyEnd (S : Forest) (A : Finset Part) (hS : sep S) (hs : S.card = 5)
    (hg : ∀ F ∈ A, good F) (ha : A.card ≤ 3) (r e f : Pair) (hr : r ∈ S)
    (he : e ∈ S) (hf : f ∈ S) (hre : r ≠ e) (hrf : r ≠ f) (hef : e ≠ f)
    (lr : live A r) (le' : live A e) (lf : live A f) (x y : Pair)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hxr : x ≠ r) (hxe : x ≠ e)
    (hxf : x ≠ f) (hyr : y ≠ r) (hye : y ≠ e) (hyf : y ≠ f)
    (a b : Bool) (hit : ∃ F ∈ A, same F (tip x a) (tip y b)) : Sol S A := by
  let B := miss A (tip x a) (tip y b)
  have hm : B ⊆ A := miss_sub _ _ _
  have hb : B.card ≤ 2 := by
    obtain ⟨H,hH,h⟩ := hit
    have hh : B.card < A.card := miss_lt hH h
    omega
  by_cases h : ∃ F ∈ B, ¬ same F (tip x (!a)) (tip y (!b))
  · obtain ⟨F,hF,h'⟩ := h
    refine Sol.step x y a b hx hy hxy (allFour _ B (sep_join hS hx hy hxy a b)
      ?_ (fun G hG => hg G (hm hG)) hb r (keep hr hxr.symm hyr.symm a b)
      (live_sub lr hm) F hF ?_)
    · have := card_join hS hx hy hxy a b
      omega
    · have hed : ({r,e,f} : Forest) = rest S x y := by
        apply eq_of_subset_of_card_le
        · intro p hp
          simp only [mem_insert,mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact mem_erase.mpr ⟨hyr.symm,mem_erase.mpr ⟨hxr.symm,hr⟩⟩
          · exact mem_erase.mpr ⟨hye.symm,mem_erase.mpr ⟨hxe.symm,he⟩⟩
          · exact mem_erase.mpr ⟨hyf.symm,mem_erase.mpr ⟨hxf.symm,hf⟩⟩
        · rw [rest,card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,hy⟩),card_erase_of_mem hx,hs]
          simp [hre,hrf,hef]
      intro p hp
      simp only [join,← hed,mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact h'
      · exact lr F (hm hF)
      · exact le' F (hm hF)
      · exact lf F (hm hF)
  · let D := miss A (tip x (!a)) (tip y (!b))
    have hsD : D ⊆ A := miss_sub _ _ _
    have hD : D.card ≤ 1 ∨ B.card ≤ 1 := by
      have hd : D ⊆ A \ B := by
        intro G hG
        exact mem_sdiff.mpr ⟨hsD hG, fun hGB => h ⟨G,hGB,(mem_filter.mp hG).2⟩⟩
      have hv := card_le_card hd
      rw [card_sdiff_of_subset hm] at hv
      omega
    rcases hD with hd | hd
    · refine Sol.step x y (!a) (!b) hx hy hxy
        (last _ D (sep_join hS hx hy hxy _ _) ?_ (fun G hG => hg G (hsD hG))
          hd r (keep hr hxr.symm hyr.symm _ _) (live_sub lr hsD))
      have := card_join hS hx hy hxy (!a) (!b)
      omega
    · refine Sol.step x y a b hx hy hxy
        (last _ B (sep_join hS hx hy hxy _ _) ?_ (fun G hG => hg G (hm hG))
          hd r (keep hr hxr.symm hyr.symm _ _) (live_sub lr hm))
      have := card_join hS hx hy hxy a b
      omega
end Hits
end

namespace Hits
open scoped Classical
open Finset

theorem doubleMiss (A D : Finset Part) (ha : A.card ≤ 3)
    (F G : Part) (hF : F ∈ A) (hG : G ∈ A) (hne : F ≠ G)
    (sub : D ⊆ A) (nf : F ∉ D) (ng : G ∉ D) : D.card ≤ 1 := by
  have h : D ⊆ (A.erase F).erase G := by
    intro H hH
    exact mem_erase.mpr ⟨fun e => ng (e ▸ hH),mem_erase.mpr ⟨fun e => nf (e ▸ hH),sub hH⟩⟩
  refine le_trans (card_le_card h) ?_
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hG⟩),card_erase_of_mem hF]
  omega

theorem doubleHit (S : Forest) (A : Finset Part) (hS : sep S) (hs : S.card = 5)
    (hg : ∀ F ∈ A, good F) (ha : A.card ≤ 3) (r : Pair) (hr : r ∈ S) (lr : live A r)
    (x y : Pair) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hxr : x ≠ r) (hyr : y ≠ r)
    (a b : Bool) (F G : Part) (hF : F ∈ A) (hG : G ∈ A) (hne : F ≠ G)
    (hitF : same F (tip x a) (tip y b)) (hitG : same G (tip x a) (tip y b)) : Sol S A := by
  have hm := miss_sub A (tip x a) (tip y b)
  refine Sol.step x y a b hx hy hxy
    (last _ _ (sep_join hS hx hy hxy a b) ?_ (fun H hH => hg H (hm hH))
      (doubleMiss A _ ha F G hF hG hne hm
        (fun h => (mem_filter.mp h).2 hitF) (fun h => (mem_filter.mp h).2 hitG))
      r (keep hr hxr.symm hyr.symm a b) (live_sub lr hm))
  have := card_join hS hx hy hxy a b
  omega

theorem common (S : Forest) (A : Finset Part) (hS : sep S) (hs : S.card = 5)
    (hg : ∀ F ∈ A, good F) (ha : A.card ≤ 3) (r e f : Pair) (hr : r ∈ S)
    (he : e ∈ S) (hf : f ∈ S) (hre : r ≠ e) (hrf : r ≠ f) (hef : e ≠ f)
    (lr : live A r) (le' : live A e) (_lf : live A f) (x y : Pair)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hxr : x ≠ r) (hxe : x ≠ e)
    (hxf : x ≠ f) (hyr : y ≠ r) (hye : y ≠ e) (hyf : y ≠ f)
    (a b c : Bool) (F G : Part) (hF : F ∈ A) (hG : G ∈ A) (hne : F ≠ G)
    (hitF : same F (tip x a) (tip f b)) (hitG : same G (tip y c) (tip f (!b))) :
    Sol S A := by
  let z := link x f a b
  let T := join S x f a b
  let B := miss A (tip x a) (tip f b)
  have hT : sep T := sep_join hS hx hf hxf a b
  have hz : z ∈ T := mem_insert_self ..
  have hnot : z ∉ rest S x f := link_new hS hx hf hxf a b
  have neq {u : Pair} (hu : u ∈ S) (hux : u ≠ x) (huf : u ≠ f) : u ≠ z := by
    intro h
    exact hnot (h ▸ (show u ∈ rest S x f from mem_erase.mpr ⟨huf,mem_erase.mpr ⟨hux,hu⟩⟩))
  have hyT : y ∈ T := keep hy hxy.symm hyf a b
  have hyz := neq hy hxy.symm hyf
  let D := miss B (tip y c) (tip z true)
  have hsub : D ⊆ A := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  refine Sol.step x f a b hx hf hxf (Sol.step y z c true hyT hz hyz
    (lastTwo _ D ?_ (fun H hH => hg H (hsub hH))
      (doubleMiss A D ha F G hF hG hne hsub ?_ ?_) ?_))
  · have h1 : T.card + 1 = S.card := card_join hS hx hf hxf a b
    have h2 := card_join hT hyT hz hyz c true
    change (join T y z c true).card = 3
    omega
  · exact fun h => (mem_filter.mp (mem_filter.mp h).1).2 hitF
  · exact fun h => (mem_filter.mp h).2 hitG
  · intro H hH
    apply one_lt_card.mpr
    exact ⟨r,mem_filter.mpr ⟨keep (keep hr hxr.symm hrf a b) hyr.symm
      (neq hr hxr.symm hrf) c true,lr H (hsub hH)⟩,
      e,mem_filter.mpr ⟨keep (keep he hxe.symm hef a b) hye.symm
      (neq he hxe.symm hef) c true,le' H (hsub hH)⟩,hre⟩
end Hits

namespace Hits
open scoped Classical
open Finset

theorem distinct (S : Forest) (A : Finset Part) (hS : sep S) (hs : S.card = 5)
    (hg : ∀ F ∈ A, good F) (ha : A.card ≤ 3) (r e f : Pair) (hr : r ∈ S)
    (he : e ∈ S) (hf : f ∈ S) (hre : r ≠ e) (hrf : r ≠ f) (hef : e ≠ f)
    (lr : live A r) (_le' : live A e) (_lf : live A f) (x y : Pair)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hxr : x ≠ r) (hxe : x ≠ e)
    (hxf : x ≠ f) (hyr : y ≠ r) (hye : y ≠ e) (hyf : y ≠ f)
    (a b c d : Bool) (F G : Part) (hF : F ∈ A) (hG : G ∈ A) (hne : F ≠ G)
    (hitF : same F (tip x a) (tip f b)) (hitG : same G (tip y c) (tip e d)) :
    Sol S A := by
  by_contra bad
  have stall (i j : Bool) (J : Part) (hJ : J ∈ A) (hn : J ≠ G)
      (hitJ : same J (tip x i) (tip f j)) :
      ∃ H ∈ A, ¬ same H (tip x i) (tip f j) ∧ ¬ same H (tip y c) (tip e d) ∧
        same H (tip x (!i)) (tip f (!j)) ∧ same H (tip y (!c)) (tip e (!d)) := by
    let T := join S x f i j
    let U := join T y e c d
    let B := miss A (tip x i) (tip f j)
    let C := miss B (tip y c) (tip e d)
    have sub : C ⊆ A := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
    have hc : C.card ≤ 1 := by
      have ht : C ⊆ A \ {J,G} := by
        intro H h
        obtain ⟨h1,h2⟩ := mem_filter.mp h
        obtain ⟨h3,h4⟩ := mem_filter.mp h1
        refine mem_sdiff.mpr ⟨h3,?_⟩
        simp only [mem_insert,mem_singleton]
        rintro (rfl|rfl)
        · exact h4 hitJ
        · exact h2 hitG
      have hs' := card_le_card ht
      have hs'' : ({J,G} : Finset Part) ⊆ A := by
        intro X h
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl | rfl <;> assumption
      rw [card_sdiff_of_subset hs'',card_pair hn] at hs'
      omega
    have ht : sep T := sep_join hS hx hf hxf i j
    have hy' : y ∈ T := keep hy hxy.symm hyf i j
    have he' : e ∈ T := keep he hxe.symm hef i j
    have hu : U.card = 3 := by
      have h1 : T.card+1 = S.card := card_join hS hx hf hxf i j
      have h2 : U.card+1 = T.card := card_join ht hy' he' hye c d
      omega
    apply Classical.byContradiction
    intro no
    apply bad
    refine Sol.step x f i j hx hf hxf (Sol.step y e c d hy' he' hye
      (lastTwo U C hu (fun H h => hg H (sub h)) hc ?_))
    intro H hH
    obtain ⟨h1,h2⟩ := mem_filter.mp hH
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    have more (p : Pair) (hp : p ∈ U) (hne' : r ≠ p) (hd : ¬ same H p.1 p.2) :
        2 ≤ (U.filter fun z => ¬ same H z.1 z.2).card := by
      have hr' : r ∈ U := keep (keep hr hxr.symm hrf i j) hyr.symm hre c d
      exact one_lt_card.mpr ⟨r,mem_filter.mpr ⟨hr',lr H h3⟩,p,mem_filter.mpr ⟨hp,hd⟩,hne'⟩
    by_cases h : same H (tip x (!i)) (tip f (!j))
    · exact more (link y e c d) (mem_insert_self ..)
        (fun e' => hS r hr y hy hyr.symm false (!c) (congrArg Prod.fst e'))
        (fun h' => no ⟨H,h3,h4,h2,h,h'⟩)
    have hp : link x f i j ∈ U := keep (show link x f i j ∈ T from mem_insert_self ..)
      (fun e' => hS x hx y hy hxy (!i) false (congrArg Prod.fst e'))
      (fun e' => hS x hx e he hxe (!i) false (congrArg Prod.fst e')) c d
    exact more (link x f i j) hp
      (fun e' => hS r hr x hx hxr.symm false (!i) (congrArg Prod.fst e')) h
  obtain ⟨H,hH,_,hm,hx',hy'⟩ := stall a b F hF hne hitF
  have hn : H ≠ G := by rintro rfl; exact hm hitG
  obtain ⟨I,hI,hi,_,_,hy''⟩ := stall (!a) (!b) H hH hn hx'
  have hne' : H ≠ I := by rintro rfl; exact hi hx'
  let D := miss A (tip y (!c)) (tip e (!d))
  have hd : D ⊆ A \ {H,I} := by
    intro X h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    refine mem_sdiff.mpr ⟨h1,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact h2 hy'
    · exact h2 hy''
  have hd' := card_le_card hd
  have hhi : ({H,I} : Finset Part) ⊆ A := by
    intro X h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl <;> assumption
  rw [card_sdiff_of_subset hhi,card_pair hne'] at hd'
  have hc := card_join hS hy he hye (!c) (!d)
  have hsub : D ⊆ A := miss_sub _ _ _
  exact bad (Sol.step y e (!c) (!d) hy he hye
    (last _ D (sep_join hS hy he hye (!c) (!d)) (by omega)
      (fun J h => hg J (hsub h)) (by omega) r (keep hr hyr.symm hre _ _) (live_sub lr hsub)))

end Hits

namespace Hits
open scoped Classical
open Finset

def ends (D : Forest) : Finset V := (D ×ˢ (univ : Finset Bool)).image (fun a => tip a.1 a.2)

theorem mem_ends {D : Forest} {i : V} : i ∈ ends D ↔ ∃ p ∈ D, ∃ a, tip p a = i := by
  simp [ends]

theorem ends_card (D : Forest) (A : Finset Part) (hd : D.card = 3)
    (ha : A.card = 3) (ls : sep D) (lg : ∀ p ∈ D, live A p) (hg : ∀ F ∈ A, good F) :
    (ends D).card = 6 := by
  obtain ⟨F,hF⟩ := card_pos.mp (show 0 < A.card by omega)
  have inj : Set.InjOn (fun a : Pair × Bool => tip a.1 a.2) ↑(D ×ˢ (univ : Finset Bool)) := by
    rintro ⟨p,a⟩ hp ⟨q,b⟩ hq he
    have hp' : p ∈ D := (mem_product.mp hp).1
    have hq' : q ∈ D := (mem_product.mp hq).1
    have e : p = q := by
      by_contra hn
      exact ls p hp' q hq' hn a b he
    subst q
    have ne : p.1 ≠ p.2 := by
      obtain ⟨B,hB,h⟩ := ((hg F hF).2 p.1).exists
      exact fun eq => lg p hp' F hF ⟨B,hB,h,eq ▸ h⟩
    cases a <;> cases b
    · rfl
    · exact (ne he).elim
    · exact (ne he.symm).elim
    · rfl
  rw [ends,card_image_of_injOn inj,card_product,hd,card_univ]
  decide

theorem ends_not {S D : Forest} {p : Pair} (hS : sep S) (sub : D ⊆ S)
    (hp : p ∈ S) (ho : p ∉ D) (a : Bool) : tip p a ∉ ends D := by
  intro h
  obtain ⟨q,hq,b,e⟩ := mem_ends.mp h
  exact hS q (sub hq) p hp (ne_of_mem_of_not_mem hq ho) b a e

theorem no_double (S : Forest) (A : Finset Part) (hS : sep S) (hs : S.card = 5)
    (hg : ∀ F ∈ A, good F) (ha : A.card = 3) (D : Forest) (hd : D.card = 3)
    (sub : D ⊆ S) (lg : ∀ p ∈ D, live A p) (hn : ¬ Sol S A)
    (x y : Pair) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (xo : x ∉ D) (yo : y ∉ D)
    (c d : Bool) :
    ∀ i ∈ insert (tip x c) (insert (tip y d) (ends D)),
    ∀ j ∈ insert (tip x c) (insert (tip y d) (ends D)), i ≠ j → ∀ F ∈ A, ∀ G ∈ A,
      same F i j → same G i j → F = G := by
  have repr (i : V) (hi : i ∈ insert (tip x c) (insert (tip y d) (ends D))) :
      ∃ p ∈ S, ∃ a, tip p a = i ∧ (p = x → a = c) ∧ (p = y → a = d) := by
    simp only [mem_insert,mem_ends] at hi
    rcases hi with rfl | rfl | ⟨p,hp,a,rfl⟩
    · exact ⟨x,hx,c,rfl,fun _ => rfl,fun h => (hxy h).elim⟩
    · exact ⟨y,hy,d,rfl,fun h => (hxy h.symm).elim,fun _ => rfl⟩
    · exact ⟨p,sub hp,a,rfl,fun h => (xo (h ▸ hp)).elim,fun h => (yo (h ▸ hp)).elim⟩
  intro i hi j hj ne F hF G hG u v
  obtain ⟨p,hp,a,rfl,px,py⟩ := repr i hi
  obtain ⟨q,hq,b,rfl,qx,qy⟩ := repr j hj
  by_contra h
  by_cases eq : p = q
  · subst q
    have hD : p ∈ D := by
      simp only [mem_insert,mem_ends] at hi
      rcases hi with h | h | ⟨z,hz,k,h⟩
      · have pe : p = x := by by_contra h'; exact hS p hp x hx h' a c h
        exact (ne (congrArg (tip p) ((px pe).trans (qx pe).symm))).elim
      · have pe : p = y := by by_contra h'; exact hS p hp y hy h' a d h
        exact (ne (congrArg (tip p) ((py pe).trans (qy pe).symm))).elim
      · have pe : z = p := by by_contra h'; exact hS z (sub hz) p hp h' k a h
        exact pe ▸ hz
    cases a <;> cases b
    · exact ne rfl
    · exact lg p hD F hF u
    · obtain ⟨B,hB,h₁,h₂⟩ := u
      exact lg p hD F hF ⟨B,hB,h₂,h₁⟩
    · exact ne rfl
  obtain ⟨r,hr,hout⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p,q} : Forest).card < D.card by rw [hd]; exact lt_of_le_of_lt card_le_two (by decide))
  simp only [mem_insert,mem_singleton,not_or] at hout
  exact hn (doubleHit S A hS hs hg ha.le r (sub hr) (lg r hr) p q hp hq eq
    (Ne.symm hout.1) (Ne.symm hout.2) a b F G hF hG h u v)

theorem cross_hit (S : Forest) (A : Finset Part) (hS : sep S) (hs : S.card = 5)
    (hg : ∀ F ∈ A, good F) (ha : A.card = 3) (D : Forest) (hd : D.card = 3)
    (sub : D ⊆ S) (lg : ∀ p ∈ D, live A p) (hn : ¬ Sol S A)
    (x y : Pair) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (xo : x ∉ D) (yo : y ∉ D)
    (a c : Bool) :
    ∀ i ∈ ends D, ∀ j ∈ ends D, ∀ F ∈ A, ∀ G ∈ A, F ≠ G →
      same F (tip x a) i → same G (tip y c) j → i = j := by
  intro i hi j hj F hF G hG hne u v
  obtain ⟨f,hf,b,rfl⟩ := mem_ends.mp hi
  obtain ⟨e,he,d,rfl⟩ := mem_ends.mp hj
  have xn {p : Pair} (hp : p ∈ D) := (ne_of_mem_of_not_mem hp xo).symm
  have yn {p : Pair} (hp : p ∈ D) := (ne_of_mem_of_not_mem hp yo).symm
  by_cases ef : e = f
  · subst e
    by_cases bd : b = d
    · rw [bd]
    have db : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
    subst d
    obtain ⟨r,hr,e,he,hre⟩ := one_lt_card.mp (show 1 < (D.erase f).card by
      rw [card_erase_of_mem hf,hd]; decide)
    obtain ⟨hrf,hr⟩ := mem_erase.mp hr
    obtain ⟨hef,he⟩ := mem_erase.mp he
    exact (hn (common S A hS hs hg ha.le r e f (sub hr) (sub he) (sub hf)
      hre hrf hef (lg r hr) (lg e he) (lg f hf) x y hx hy hxy (xn hr) (xn he) (xn hf)
      (yn hr) (yn he) (yn hf) a b c F G hF hG hne u v)).elim
  obtain ⟨r,hr,hout⟩ := exists_mem_notMem_of_card_lt_card
    (show ({e,f} : Forest).card < D.card by rw [hd]; exact lt_of_le_of_lt card_le_two (by decide))
  simp only [mem_insert,mem_singleton,not_or] at hout
  exact (hn (distinct S A hS hs hg ha.le r e f (sub hr) (sub he) (sub hf)
    hout.1 hout.2 ef (lg r hr) (lg e he) (lg f hf) x y hx hy hxy (xn hr) (xn he) (xn hf)
    (yn hr) (yn he) (yn hf) a b c d F G hF hG hne u v)).elim

end Hits

namespace Hits
open scoped Classical
open Finset

theorem anti (S : Forest) (A : Finset Part) (hS : sep S) (hs : S.card = 5)
    (hg : ∀ F ∈ A, good F) (ha : A.card = 3) (r e f : Pair)
    (hr : r ∈ S) (he : e ∈ S) (hf : f ∈ S) (hre : r ≠ e) (hrf : r ≠ f)
    (hef : e ≠ f) (lr : live A r) (_le' : live A e) (_lf : live A f)
    (x : Pair) (hx : x ∈ S) (hxr : x ≠ r) (hxe : x ≠ e) (hxf : x ≠ f)
    (a b : Bool) (F G H : Part) (hF : F ∈ A) (hG : G ∈ A) (hH : H ∈ A)
    (hfg : F ≠ G) (hfh : F ≠ H) (hgh : G ≠ H) (hit : same H (tip x a) (tip f b))
    (hitF : ∃ i j, same F (tip r i) (tip e j)) (hitG : ∃ i j, same G (tip r i) (tip e j))
    (hn : ¬ Sol S A) :
    ∃ i j, same F (tip r i) (tip e j) ∧ same G (tip r (!i)) (tip e (!j)) := by
  let T := join S x f a b
  let B := miss A (tip x a) (tip f b)
  have hT : sep T := sep_join hS hx hf hxf a b
  have ht : T.card + 1 = S.card := card_join hS hx hf hxf a b
  have hrT : r ∈ T := keep hr hxr.symm hrf a b
  have heT : e ∈ T := keep he hxe.symm hef a b
  let z := link x f a b
  have hz : z ∈ T := mem_insert_self ..
  have hzr : z ≠ r := fun h => hS x hx r hr hxr (!a) false (congrArg Prod.fst h)
  have hze : z ≠ e := fun h => hS x hx e he hxe (!a) false (congrArg Prod.fst h)
  have force (J K : Part) (hJ : J ∈ A) (hK : K ∈ A) (hjk : J ≠ K)
      (hjh : J ≠ H) (hkh : K ≠ H) (i j : Bool) (hj : same J (tip r i) (tip e j))
      (hk : ¬ same K (tip x (!a)) (tip f (!b))) :
      same K (tip r (!i)) (tip e (!j)) := by
    by_contra hno
    let U := join T r e i j
    let D := miss B (tip r i) (tip e j)
    have hu : U.card + 1 = T.card := card_join hT hrT heT hre i j
    have sub : D ⊆ A := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
    have hcnt := doubleMiss A D ha.le J H hJ hH hjh sub
      (fun h => (mem_filter.mp h).2 hj) (fun h => (mem_filter.mp (mem_filter.mp h).1).2 hit)
    apply hn
    refine Sol.step x f a b hx hf hxf (Sol.step r e i j hrT heT hre
      (lastTwo U D (by omega) (fun L hL => hg L (sub hL)) hcnt ?_))
    intro L hL
    have eq : L = K := by
      have q : ((A.erase H).erase J).card ≤ 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hjh,hJ⟩),card_erase_of_mem hH,ha]
      have lJ : L ≠ J := by rintro rfl; exact (mem_filter.mp hL).2 hj
      have lH : L ≠ H := by rintro rfl; exact (mem_filter.mp (mem_filter.mp hL).1).2 hit
      exact card_le_one.mp q L (mem_erase.mpr ⟨lJ,mem_erase.mpr ⟨lH,sub hL⟩⟩)
        K (mem_erase.mpr ⟨hjk.symm,mem_erase.mpr ⟨hkh,hK⟩⟩)
    subst L
    exact one_lt_card.mpr ⟨z,mem_filter.mpr ⟨keep hz hzr hze i j,hk⟩,
      link r e i j,mem_filter.mpr ⟨mem_insert_self ..,hno⟩,
      fun h => hT z hz r hrT hzr false (!i) (congrArg Prod.fst h)⟩
  by_cases h : same G (tip x (!a)) (tip f (!b))
  · have h' : ¬ same F (tip x (!a)) (tip f (!b)) :=
      fun hh => hn (doubleHit S A hS hs hg ha.le r hr lr x f hx hf hxf hxr hrf.symm
        (!a) (!b) F G hF hG hfg hh h)
    obtain ⟨i,j,hij⟩ := hitG
    exact ⟨!i,!j,force G F hG hF hfg.symm hgh hfh i j hij h',by simpa using hij⟩
  · obtain ⟨i,j,hij⟩ := hitF
    exact ⟨i,j,hij,force F G hF hG hfg hfh hgh i j hij h⟩
end Hits

namespace Hits
open scoped Classical
open Finset

theorem touch (F : Part) (hg : good F) (r e : Pair)
    (hr : ¬ same F r.1 r.2) (he : ¬ same F e.1 e.2)
    (y : V) (hy : ∀ i, ¬ same F y (tip r i)) (hy' : ∀ i, ¬ same F y (tip e i)) :
    ∃ i j, same F (tip r i) (tip e j) := by
  let c := fun z : V => (hg.2 z).exists.choose
  have hc (z : V) : c z ∈ F ∧ z ∈ c z := (hg.2 z).exists.choose_spec
  have ne {z w : V} (h : ¬ same F z w) : c z ≠ c w := by
    intro eq
    exact h ⟨c w,(hc w).1,eq ▸ (hc z).2,(hc w).2⟩
  by_contra hn
  have h (i j : Bool) : c (tip r i) ≠ c (tip e j) :=
    ne (fun eq => hn ⟨i,j,eq⟩)
  have sub : ({c y,c (tip r false),c (tip r true),c (tip e false),c (tip e true)} : Part) ⊆ F := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨(hc _).1,(hc _).1,(hc _).1,(hc _).1,(hc _).1⟩
  have rne : c (tip r false) ≠ c (tip r true) := ne hr
  have ene : c (tip e false) ≠ c (tip e true) := ne he
  have h1 (i : Bool) := ne (hy i)
  have h2 (i : Bool) := ne (hy' i)
  have hcard := card_le_card sub
  simp [card_insert_of_notMem,h1,h2,rne,ene,h,hg.1] at hcard

theorem touchOther (F : Part) (hg : good F) (r : Pair) (hr : ¬ same F r.1 r.2)
    (x : Pair) (hx : ¬ same F x.1 x.2) (y : V) (hy : ∀ i, ¬ same F y (tip x i))
    (hxr : ∀ i j, ¬ same F (tip x i) (tip r j)) : ∃ i, same F y (tip r i) := by
  by_contra hn
  obtain ⟨i,j,eq⟩ := touch F hg x r hx hr y hy (fun i h => hn ⟨i,h⟩)
  exact hxr i j eq

end Hits

namespace Hits
open scoped Classical
open Finset

private theorem unique_tip {G : Part} (hg : good G) {p : Pair} (hp : ¬ same G p.1 p.2)
    {x : V} {i j : Bool} (hi : same G x (tip p i)) (hj : same G x (tip p j)) : i = j := by
  obtain ⟨B,hB,hxB,hiB⟩ := hi
  obtain ⟨C,hC,hxC,hjC⟩ := hj
  have h : B = C := (hg.2 x).unique ⟨hB,hxB⟩ ⟨hC,hxC⟩
  subst C
  cases i <;> cases j
  · rfl
  · exact (hp ⟨B,hB,hiB,hjC⟩).elim
  · exact (hp ⟨B,hB,hjC,hiB⟩).elim
  · rfl

theorem uniqueContact (S : Forest) (A : Finset Part) (hS : sep S) (hs : S.card = 5)
    (hg : ∀ F ∈ A, good F) (ha : A.card = 3) (r e f : Pair)
    (hr : r ∈ S) (he : e ∈ S) (hf : f ∈ S) (hre : r ≠ e) (hrf : r ≠ f)
    (hef : e ≠ f) (lr : live A r) (le' : live A e) (lf : live A f)
    (x : Pair) (hx : x ∈ S) (hxr : x ≠ r) (hxe : x ≠ e) (hxf : x ≠ f)
    (y : V) (hyr : ∀ F ∈ A, ∀ i, ¬ same F y (tip r i))
    (hye : ∀ F ∈ A, ∀ i, ¬ same F y (tip e i))
    (a b c d : Bool) (F H : Part) (hF : F ∈ A) (hH : H ∈ A)
    (hitH : same H (tip x a) (tip f b)) (hitF : same F (tip x c) (tip f d))
    (hn : ¬ Sol S A) : F = H := by
  by_contra nfh
  have hc : 0 < ((A.erase H).erase F).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨nfh,hF⟩),card_erase_of_mem hH,ha]
    decide
  obtain ⟨G,h⟩ := card_pos.mp hc
  obtain ⟨ngf,h⟩ := mem_erase.mp h
  obtain ⟨ngh,hG⟩ := mem_erase.mp h
  have t (J : Part) (hj : J ∈ A) := touch J (hg J hj) r e
    (lr J hj) (le' J hj) y (hyr J hj) (hye J hj)
  have aux := anti S A hS hs hg ha r e f hr he hf hre hrf hef lr le' lf x hx hxr hxe hxf
  obtain ⟨i,j,hg₁,hf₁⟩ := aux a b G F H hG hF hH ngf ngh nfh hitH (t G hG) (t F hF) hn
  obtain ⟨k,l,hg₂,hh₂⟩ := aux c d G H F hG hH hF ngh ngf (Ne.symm nfh) hitF (t G hG) (t H hH) hn
  have dh := doubleHit S A hS hs hg ha.le f hf lf r e hr he hre hrf hef
  by_cases hik : i = k
  · subst k
    have hjl : j = l := unique_tip (hg G hG) (le' G hG) hg₁ hg₂
    subst l
    exact hn (dh (!i) (!j) F H hF hH nfh hf₁ hh₂)
  have hjl : j ≠ l := by
    rintro rfl
    have symm {u v : V} : same G u v → same G v u := by
      rintro ⟨B,hB,h1,h2⟩
      exact ⟨B,hB,h2,h1⟩
    exact hik (unique_tip (hg G hG) (lr G hG) (symm hg₁) (symm hg₂))
  have heq : ∀ u v : Bool, u ≠ v → (!u) = v := by decide
  rw [heq i k hik,heq j l hjl] at hf₁
  exact hn (dh k l G F hG hF ngf hg₂ hf₁)

end Hits

namespace Hits
open scoped Classical
open Finset

theorem hueEnd (A : Finset Part) (hg : ∀ F ∈ A, good F) (ha : A.card = 3)
    (r e : Pair) (lr : live A r) (le' : live A e) (x y : V) (H : Part) (hH : H ∈ A)
    (xy : ∀ F ∈ A, ¬ same F x y)
    (yr : ∀ F ∈ A, ∀ i, ¬ same F y (tip r i))
    (ye : ∀ F ∈ A, ∀ i, ¬ same F y (tip e i))
    (xr : ∀ F ∈ A, F ≠ H → ∀ i, ¬ same F x (tip r i))
    (xe : ∀ F ∈ A, F ≠ H → ∀ i, ¬ same F x (tip e i))
    (hu : ∀ i j, ∀ F ∈ A, ∀ G ∈ A,
      same F (tip r i) (tip e j) → same G (tip r i) (tip e j) → F = G) : False := by
  obtain ⟨i,j,hij⟩ := touch H (hg H hH) r e (lr H hH) (le' H hH) y (yr H hH) (ye H hH)
  have fixed (F : Part) (hF : F ∈ A.erase H) : same F (tip r i) (tip e (!j)) := by
    obtain ⟨hne,hF⟩ := mem_erase.mp hF
    have a (b : Bool) : ¬ same F (tip r i) (tip (x,y) b) := by
      rintro ⟨D,hD,h₁,h₂⟩
      cases b
      · exact xr F hF hne i ⟨D,hD,h₂,h₁⟩
      · exact yr F hF i ⟨D,hD,h₂,h₁⟩
    have b (c d : Bool) : ¬ same F (tip (x,y) c) (tip e d) := by
      cases c
      · exact xe F hF hne d
      · exact ye F hF d
    obtain ⟨k,hk⟩ := touchOther F (hg F hF) e (le' F hF) (x,y) (xy F hF) (tip r i) a b
    have neq : k ≠ j := by
      rintro rfl
      exact hne (hu i k F hF H hH hk hij)
    have eq : k = !j := by cases k <;> cases j <;> first | rfl | contradiction
    exact eq ▸ hk
  obtain ⟨F,hF,G,hG,hne⟩ := one_lt_card.mp (show 1 < (A.erase H).card by
    rw [card_erase_of_mem hH,ha]; decide)
  exact hne (hu i (!j) F (mem_erase.mp hF).2 G (mem_erase.mp hG).2 (fixed F hF) (fixed G hG))

end Hits

namespace Hits
open scoped Classical
open Finset

private theorem isoPair (A : Finset Part) (Q : Finset V) (hq : Q.card = 4)
    (r e f : Pair) (lr : live A r) (le' : live A e) (lf : live A f)
    (hsub : Q ⊆ {r.1,r.2,e.1,e.2,f.1,f.2}) :
    ∃ t : Pair, t.1 ∈ Q ∧ t.2 ∈ Q ∧ live A t := by
  by_contra hn
  let rep (t : Pair) := if t.1 ∈ Q then t.1 else t.2
  have hr (t : Pair) (ht : live A t) (z : V) (hz : z ∈ Q)
      (h : z = t.1 ∨ z = t.2) : z = rep t := by
    rcases h with rfl | rfl
    · exact (ite_eq_left hz).symm
    · exact (ite_eq_right (fun h1 => hn ⟨t,h1,hz,ht⟩)).symm
  have hs : Q ⊆ {rep r, rep e, rep f} := by
    intro z hz
    have h := hsub hz
    simp only [mem_insert, mem_singleton] at h ⊢
    rcases h with h | h | h | h | h | h
    · exact .inl (hr r lr z hz (.inl h))
    · exact .inl (hr r lr z hz (.inr h))
    · exact .inr (.inl (hr e le' z hz (.inl h)))
    · exact .inr (.inl (hr e le' z hz (.inr h)))
    · exact .inr (.inr (hr f lf z hz (.inl h)))
    · exact .inr (.inr (hr f lf z hz (.inr h)))
  have h := (card_le_card hs).trans card_le_three
  omega

-- Of four available blocks, two are occupied by x and y.
-- A live pair occupies the other two, so z must join one of its ends.
private theorem isoColor (F : Part) (hf : good F) (Q : Finset V)
    (t : Pair) (h1 : t.1 ∈ Q) (h2 : t.2 ∈ Q) (ht : ¬ same F t.1 t.2)
    (x y : V) (hxy : ¬ same F x y) (hx : ∀ i ∈ Q, ¬ same F x i)
    (hy : ∀ i ∈ Q, ¬ same F y i) (z : V) (hz : z ∈ Q) :
    same F z t.1 ∨ same F z t.2 := by
  let c := fun i : V => (hf.2 i).choose
  have hc (i : V) : c i ∈ F ∧ i ∈ c i := (hf.2 i).choose_spec.1
  have ne {i j : V} (h : ¬ same F i j) : c i ≠ c j :=
    fun e => h ⟨c j,(hc j).1,e ▸ (hc i).2,(hc j).2⟩
  by_contra hn
  have h : ({c x,c y,c z,c t.1,c t.2} : Part) ⊆ F := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨(hc _).1,(hc _).1,(hc _).1,(hc _).1,(hc _).1⟩
  have hzt : c z ≠ c t.1 := ne (fun hs => hn (.inl hs))
  have hzt' : c z ≠ c t.2 := ne (fun hs => hn (.inr hs))
  have hcard := card_le_card h
  simp [card_insert_of_notMem,ne hxy,ne (hx z hz),ne (hx _ h1),ne (hx _ h2),
    ne (hy z hz),ne (hy _ h1),ne (hy _ h2),hzt,hzt',ne ht,hf.1] at hcard

theorem isoCount (A : Finset Part) (ha : A.card = 3) (hg : ∀ F ∈ A, good F)
    (P : Finset V) (_hp : P.card = 6) (r e f : Pair) (lr : live A r)
    (le' : live A e) (lf : live A f) (hP : P = {r.1,r.2,e.1,e.2,f.1,f.2})
    (hu : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∀ F ∈ A, ∀ G ∈ A,
      same F i j → same G i j → F = G)
    (x y : V) (hxy : ∀ F ∈ A, ¬ same F x y)
    (Q : Finset V) (hsub : Q ⊆ P) (hq : Q.card = 4)
    (hx : ∀ F ∈ A, ∀ i ∈ Q, ¬ same F x i)
    (hy : ∀ F ∈ A, ∀ i ∈ Q, ¬ same F y i) : False := by
  obtain ⟨t,h1,h2,ht⟩ := isoPair A Q hq r e f lr le' lf (hP ▸ hsub)
  have hz : ¬ Q ⊆ ({t.1,t.2} : Finset V) := by
    intro h
    have := (card_le_card h).trans card_le_two
    omega
  obtain ⟨z,hz,hn⟩ := not_subset.mp hz
  simp only [mem_insert,mem_singleton,not_or] at hn
  let B := fun i => A.filter (fun F => same F z i)
  have hb (i : V) (hi : i ∈ Q) (hne : z ≠ i) : (B i).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro F hF G hG
    obtain ⟨hF,hF'⟩ := mem_filter.mp hF
    obtain ⟨hG,hG'⟩ := mem_filter.mp hG
    exact hu z (hsub hz) i (hsub hi) hne F hF G hG hF' hG'
  have hs : A ⊆ B t.1 ∪ B t.2 := by
    intro F hF
    rcases isoColor F (hg F hF) Q t h1 h2 (ht F hF) x y
        (hxy F hF) (hx F hF) (hy F hF) z hz with h | h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hF,h⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hF,h⟩))
  have h := (card_le_card hs).trans (card_union_le _ _)
  have b1 := hb _ h1 hn.1
  have b2 := hb _ h2 hn.2
  omega

end Hits

namespace Hits
open scoped Classical
open Finset

private theorem isoCollide (F : Part) (hg : good F) (Q : Finset V)
    (hq : Q.card = 4) (x : V) (hx : ∀ i ∈ Q, ¬ same F x i) :
    ∃ i ∈ Q, ∃ j ∈ Q, i ≠ j ∧ same F i j := by
  obtain ⟨B,hB,hxB⟩ := (hg.2 x).exists
  let c (i : V) := (hg.2 i).exists.choose
  have hc (i : V) : c i ∈ F ∧ i ∈ c i := (hg.2 i).exists.choose_spec
  have hm (i : V) (hi : i ∈ Q) : c i ∈ F.erase B :=
    mem_erase.mpr ⟨fun h => hx i hi ⟨B,hB,hxB,h ▸ (hc i).2⟩,(hc i).1⟩
  have hlt : (F.erase B).card < Q.card := by rw [card_erase_of_mem hB,hg.1,hq]; decide
  obtain ⟨i,hi,j,hj,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := c) hlt hm
  exact ⟨i,hi,j,hj,hne,c i,(hc i).1,(hc i).2,he.symm ▸ (hc j).2⟩

theorem isoTwo (A : Finset Part) (_ha : A.card = 3) (hg : ∀ F ∈ A, good F)
    (P : Finset V) (_hp : P.card = 6) (r e f : Pair) (_lr : live A r)
    (_le' : live A e) (_lf : live A f) (_hP : P = {r.1,r.2,e.1,e.2,f.1,f.2})
    (hu : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∀ F ∈ A, ∀ G ∈ A, same F i j → same G i j → F = G)
    (x y : V) (hxy : ∀ F ∈ A, ¬ same F x y)
    (F G H : Part) (hf : F ∈ A) (hg' : G ∈ A) (hh : H ∈ A)
    (hfg : F ≠ G) (hfh : F ≠ H) (hgh : G ≠ H) (Q : Finset V)
    (hsub : Q ⊆ P) (hq : Q.card = 4)
    (hQ : ∃ u v : Pair, Q = {u.1,u.2,v.1,v.2} ∧ live A u ∧ live A v)
    (hx : (∀ i ∈ Q, ¬ same F x i) ∨ (∀ i ∈ Q, ¬ same F y i) ∨
      (∃ i ∈ Q, ∃ j ∈ Q, i ≠ j ∧ same F i j))
    (hx' : ∀ Z ∈ A, Z ≠ F → ∀ i ∈ Q, ¬ same Z x i)
    (hy : ∀ Z ∈ A, Z ≠ F → ∀ i ∈ Q, ¬ same Z y i) : False := by
  have hhit : ∃ i ∈ Q, ∃ j ∈ Q, i ≠ j ∧ same F i j := by
    rcases hx with h | h | h
    · exact isoCollide F (hg F hf) Q hq x h
    · exact isoCollide F (hg F hf) Q hq y h
    · exact h
  obtain ⟨i,hi,j,hj,hne,hij⟩ := hhit
  have mate : ∃ k ∈ Q, ∀ Z ∈ A, ¬ same Z j k := by
    obtain ⟨u,v,huv,lu,lv⟩ := hQ
    have flip (p : Pair) (lp : live A p) (Z : Part) (hZ : Z ∈ A) :
        ¬ same Z p.2 p.1 := by
      rintro ⟨B,hB,h1,h2⟩
      exact lp Z hZ ⟨B,hB,h2,h1⟩
    rw [huv] at hj ⊢
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact ⟨u.2,by simp,lu⟩
    · exact ⟨u.1,by simp,flip u lu⟩
    · exact ⟨v.2,by simp,lv⟩
    · exact ⟨v.1,by simp,flip v lv⟩
  obtain ⟨k,hk,hjk⟩ := mate
  have hik : i ≠ k := by
    rintro rfl
    obtain ⟨B,hB,h1,h2⟩ := hij
    exact hjk F hf ⟨B,hB,h2,h1⟩
  have force (Z : Part) (hZ : Z ∈ A) (hneZ : F ≠ Z) : same Z i k := by
    have nx := hx' Z hZ hneZ.symm
    have ny := hy Z hZ hneZ.symm
    have n : ¬ same Z i j :=
      fun h => hneZ (hu i (hsub hi) j (hsub hj) hne F hf Z hZ hij h)
    exact (isoColor Z (hg Z hZ) Q (j,k) hj hk (hjk Z hZ) x y (hxy Z hZ) nx ny i hi).resolve_left n
  exact hgh (hu i (hsub hi) k (hsub hk) hik G hg' H hh (force G hg' hfg) (force H hh hfh))

end Hits

namespace Hits
open Finset
open scoped Classical

private def two (x : Pair) : Finset V := {x.1, x.2}

private theorem unionsQ (P : Finset V) (hp : P.card = 6) (r e f : Pair)
    (hP : P = {r.1,r.2,e.1,e.2,f.1,f.2}) :
    P = two r ∪ two e ∪ two f ∧
    (two r ∪ two e).card = 4 ∧ (two e ∪ two f).card = 4 ∧ (two f ∪ two r).card = 4 ∧
    Disjoint (two r) (two e ∪ two f) ∧ Disjoint (two e) (two f ∪ two r) := by
  have h : P = two r ∪ two e ∪ two f := by
    rw [hP]
    simp only [two,insert_union,singleton_union]
  have h' : P = two e ∪ two f ∪ two r :=
    h.trans (by rw [union_assoc,union_comm])
  have h'' : P = two f ∪ two r ∪ two e :=
    h'.trans (by rw [union_assoc,union_comm])
  have fix (x y z : Pair) (he : P = two x ∪ two y ∪ two z) :
      (two x ∪ two y).card = 4 ∧ Disjoint (two z) (two x ∪ two y) := by
    have hx : (two x).card ≤ 2 := card_le_two
    have hy : (two y).card ≤ 2 := card_le_two
    have hz : (two z).card ≤ 2 := card_le_two
    have hxy := card_union_le (two x) (two y)
    have hxyz := card_union_le (two x ∪ two y) (two z)
    rw [←he] at hxyz
    refine ⟨by omega, Disjoint.symm (card_union_eq_card_add_card.mp ?_)⟩
    rw [←he]
    omega
  exact ⟨h,(fix _ _ _ h).1,(fix _ _ _ h').1,(fix _ _ _ h'').1,
    (fix _ _ _ h').2, (fix _ _ _ h'').2⟩

private theorem two_union_pair (x y : Pair) :
    two x ∪ two y = {x.1,x.2,y.1,y.2} := by
  simp only [two,insert_union,singleton_union]

theorem selectQ (A : Finset Part) (P : Finset V) (hp : P.card = 6) (r e f : Pair)
    (lr : live A r) (le' : live A e) (lf : live A f) (hP : P = {r.1,r.2,e.1,e.2,f.1,f.2})
    (i : V) : ∃ Q ⊆ P, Q.card = 4 ∧ (∃ u v : Pair, Q = {u.1,u.2,v.1,v.2} ∧
      live A u ∧ live A v) ∧ i ∉ Q := by
  obtain ⟨h,hre,hef,hfr,hr,he⟩ := unionsQ P hp r e f hP
  rw [h]
  by_cases hi : i ∈ two r
  · refine ⟨two e ∪ two f,?_,hef,⟨e,f,two_union_pair _ _,le',lf⟩,disjoint_left.mp hr hi⟩
    rw [union_assoc]
    exact subset_union_right
  by_cases hj : i ∈ two e
  · refine ⟨two f ∪ two r,?_,hfr,⟨f,r,two_union_pair _ _,lf,lr⟩,disjoint_left.mp he hj⟩
    rw [union_comm (two r) (two e),union_assoc,union_comm (two f) (two r)]
    exact subset_union_right
  exact ⟨two r ∪ two e,subset_union_left,hre,⟨r,e,two_union_pair _ _,lr,le'⟩,
    fun hmem => (mem_union.mp hmem).elim hi hj⟩

theorem coverQ (A : Finset Part) (P : Finset V) (hp : P.card = 6) (r e f : Pair)
    (lr : live A r) (le' : live A e) (lf : live A f) (hP : P = {r.1,r.2,e.1,e.2,f.1,f.2})
    (i j : V) (hi : i ∈ P) (hj : j ∈ P) :
    ∃ Q ⊆ P, Q.card = 4 ∧ (∃ u v : Pair, Q = {u.1,u.2,v.1,v.2} ∧
      live A u ∧ live A v) ∧ i ∈ Q ∧ j ∈ Q := by
  obtain ⟨h,hre,hef,hfr,_,_⟩ := unionsQ P hp r e f hP
  rw [h] at hi hj ⊢
  by_cases h1 : i ∈ two r ∪ two e ∧ j ∈ two r ∪ two e
  · exact ⟨_,subset_union_left,hre,⟨r,e,two_union_pair _ _,lr,le'⟩,h1⟩
  by_cases h2 : i ∈ two e ∪ two f ∧ j ∈ two e ∪ two f
  · refine ⟨_,?_,hef,⟨e,f,two_union_pair _ _,le',lf⟩,h2⟩
    rw [union_assoc]
    exact subset_union_right
  refine ⟨_,?_,hfr,⟨f,r,two_union_pair _ _,lf,lr⟩,?_⟩
  · rw [union_comm (two r) (two e),union_assoc,union_comm (two f) (two r)]
    exact subset_union_right
  · simp only [mem_union] at hi hj h1 h2 ⊢
    grind
end Hits

namespace Hits
open Finset
open scoped Classical

theorem isolated (A : Finset Part) (ha : A.card = 3) (hg : ∀ F ∈ A, good F)
    (r e f : Pair) (lr : live A r) (le' : live A e) (lf : live A f)
    (x y : V) (hxy : ∀ F ∈ A, ¬ same F x y) (P : Finset V)
    (hP : P = {r.1,r.2,e.1,e.2,f.1,f.2}) (hc : P.card = 6)
    (hx : x ∉ P) (hy : y ∉ P)
    (hu : ∀ i ∈ insert x (insert y P), ∀ j ∈ insert x (insert y P), i ≠ j →
      ∀ F ∈ A, ∀ G ∈ A, same F i j → same G i j → F = G)
    (cross : ∀ i ∈ P, ∀ j ∈ P, ∀ F ∈ A, ∀ G ∈ A, F ≠ G → same F x i → same G y j → i = j) :
    (∀ F ∈ A, ∀ i ∈ P, ¬ same F x i) ∨ (∀ F ∈ A, ∀ i ∈ P, ¬ same F y i) := by
  have ins : P ⊆ insert x (insert y P) := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  have un : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∀ F ∈ A, ∀ G ∈ A,
      same F i j → same G i j → F = G := fun i hi j hj => hu i (ins hi) j (ins hj)
  have third (F G : Part) (hF : F ∈ A) (hG : G ∈ A) (h : F ≠ G) :
      ∃ H ∈ A, F ≠ H ∧ G ≠ H := by
    have hh : ((A.erase F).erase G).Nonempty := card_pos.mp (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨h.symm,hG⟩),card_erase_of_mem hF, ha]
      decide)
    obtain ⟨H,hH⟩ := hh
    simp only [mem_erase] at hH
    exact ⟨H,hH.2.2,hH.2.1.symm,hH.1.symm⟩
  have separate (F G : Part) (hF : F ∈ A) (hG : G ∈ A)
      (i : V) (hi : i ∈ P) (j : V) (hj : j ∈ P)
      (fx : same F x i) (gy : same G y j) : F = G := by
    by_contra hfg
    change F ≠ G at hfg
    obtain rfl := cross i hi j hj F hF G hG hfg fx gy
    obtain ⟨H,hH,hfh,hgh⟩ := third F G hF hG hfg
    have fx' (Z : Part) (hZ : Z ∈ A) (hne : Z ≠ G) (u : V) (hu' : u ∈ P)
        (ht : same Z x u) : u = i ∧ Z = F := by
      obtain rfl : u = i := cross u hu' i hi Z hZ G hG hne ht gy
      exact ⟨rfl,hu _ (mem_insert_self ..) _ (ins hi) (by rintro rfl; contradiction)
        Z hZ F hF ht fx⟩
    have gy' (Z : Part) (hZ : Z ∈ A) (hne : Z ≠ F) (u : V) (hu' : u ∈ P)
        (ht : same Z y u) : u = i ∧ Z = G := by
      obtain rfl : u = i := (cross i hi u hu' F hF Z hZ hne.symm fx ht).symm
      exact ⟨rfl,hu _ (mem_insert_of_mem (mem_insert_self ..)) _ (ins hi)
        (by rintro rfl; contradiction) Z hZ G hG ht gy⟩
    obtain ⟨Q,hq,h4,hpair,hout⟩ := selectQ A P hc r e f lr le' lf hP i
    have ax (Z : Part) (hZ : Z ∈ A) (hn : Z ≠ G) (u : V) (h : u ∈ Q) : ¬ same Z x u :=
      fun ht => hout ((fx' Z hZ hn u (hq h) ht).1 ▸ h)
    have ay (Z : Part) (hZ : Z ∈ A) (hn : Z ≠ F) (u : V) (h : u ∈ Q) : ¬ same Z y u :=
      fun ht => hout ((gy' Z hZ hn u (hq h) ht).1 ▸ h)
    by_cases gx : ∀ u ∈ Q, ¬ same G x u
    · refine isoTwo A ha hg P hc r e f lr le' lf hP un x y hxy F G H hF hG hH
        hfg hfh hgh Q hq h4 hpair (.inl (ax F hF hfg)) ?_ ay
      intro Z hZ _
      by_cases z : Z = G
      · exact z.symm ▸ gx
      · exact ax Z hZ z
    by_cases fy : ∀ u ∈ Q, ¬ same F y u
    · refine isoTwo A ha hg P hc r e f lr le' lf hP un x y hxy G F H hG hF hH
        hfg.symm hgh hfh Q hq h4 hpair (.inr (.inl (ay G hG hfg.symm))) ax ?_
      intro Z hZ _
      by_cases z : Z = F
      · exact z.symm ▸ fy
      · exact ay Z hZ z
    push Not at gx fy
    obtain ⟨u,huq,hux⟩ := gx
    obtain ⟨v,hvq,hvy⟩ := fy
    have hxq := hq huq
    have hyq := hq hvq
    have hc' : 4 ≤ ((P.erase i).erase u).card := by
      have ne : u ≠ i := by rintro rfl; contradiction
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hxq⟩),card_erase_of_mem hi,hc]
    obtain ⟨W,hw,hwc⟩ := exists_subset_card_eq hc'
    have sub : W ⊆ P := fun _ h => (mem_erase.mp (mem_erase.mp (hw h)).2).2
    refine isoCount A ha hg P hc r e f lr le' lf hP un x y hxy W sub hwc ?_ ?_
    · intro Z hZ z hz he
      obtain ⟨a,b⟩ := mem_erase.mp (hw hz)
      by_cases h : Z = G
      · subst Z
        exact a ((cross z (sub hz) v hyq G hG F hF hfg.symm he hvy).trans
          (cross u hxq v hyq G hG F hF hfg.symm hux hvy).symm)
      exact (mem_erase.mp b).1 (fx' Z hZ h z (sub hz) he).1
    · intro Z hZ z hz he
      obtain ⟨a,b⟩ := mem_erase.mp (hw hz)
      by_cases h : Z = F
      · subst Z
        exact a (cross u hxq z (sub hz) G hG F hF hfg.symm hux he).symm
      exact (mem_erase.mp b).1 (gy' Z hZ h z (sub hz) he).1
  by_contra! h
  obtain ⟨⟨F,hF,i,hi,fx⟩,⟨G,hG,j,hj,gy⟩⟩ := h
  obtain rfl := separate F G hF hG i hi j hj fx gy
  have hh : (A.erase F).Nonempty := card_pos.mp (by rw [card_erase_of_mem hF,ha]; decide)
  obtain ⟨G,hG⟩ := hh
  obtain ⟨ng,hg'⟩ := mem_erase.mp hG
  obtain ⟨H,hH,hfh,hgh⟩ := third _ _ hF hg' ng.symm
  let c := fun z => ((hg F hF).2 z).exists.choose
  have cc (z : V) : c z ∈ F ∧ z ∈ c z := ((hg F hF).2 z).exists.choose_spec
  obtain ⟨u,hu',v,hv,hn,hc'⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := P) (t := F) (f := c) (by rw [(hg F hF).1,hc]; decide) (fun z _ => (cc z).1)
  obtain ⟨Q,hq,h4,hpair,h1,h2⟩ := coverQ A P hc r e f lr le' lf hP u v hu' hv
  refine isoTwo A ha hg P hc r e f lr le' lf hP un x y hxy F G H hF hg' hH
    ng.symm hfh hgh Q hq h4 hpair (.inr (.inr ⟨u,h1,v,h2,hn,c u,(cc u).1,
      (cc u).2,hc'.symm ▸ (cc v).2⟩)) ?_ ?_
  · exact fun Z hZ hz z hw he => hz (separate Z F hZ hF z (hq hw) j hj he gy)
  · exact fun Z hZ hz z hw he => hz (separate F Z hF hZ i hi z (hq hw) fx he).symm
end Hits

namespace Hits
open scoped Classical
open Finset

private theorem ends_three (r e f : Pair) :
    ends {r,e,f} = {r.1,r.2,e.1,e.2,f.1,f.2} := by
  ext i
  simp only [mem_ends,mem_insert,mem_singleton]
  constructor
  · rintro ⟨p,h,b,rfl⟩
    rcases h with rfl | rfl | rfl <;> cases b <;> simp [tip]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨r,.inl rfl,false,rfl⟩
    · exact ⟨r,.inl rfl,true,rfl⟩
    · exact ⟨e,.inr (.inl rfl),false,rfl⟩
    · exact ⟨e,.inr (.inl rfl),true,rfl⟩
    · exact ⟨f,.inr (.inr rfl),false,rfl⟩
    · exact ⟨f,.inr (.inr rfl),true,rfl⟩

private theorem flip_ne {F : Part} {i j : V} (h : ¬ same F i j) : ¬ same F j i := by
  rintro ⟨B,hB,hu,hv⟩
  exact h ⟨B,hB,hv,hu⟩

theorem five (S : Forest) (A : Finset Part) (hS : sep S) (hs : S.card = 5)
    (hg : ∀ F ∈ A, good F) (ha : A.card ≤ 3) (r e f : Pair) (hr : r ∈ S)
    (he : e ∈ S) (hf : f ∈ S) (hre : r ≠ e) (hrf : r ≠ f) (hef : e ≠ f)
    (lr : live A r) (le' : live A e) (lf : live A f)
    (hno : A.card = 3 → ∀ i j : V, i ≠ j → ∃ F ∈ A, ¬ same F i j)
    (hex : ∃ x ∈ S, x ≠ r ∧ x ≠ e ∧ x ≠ f ∧ x.1 ≠ x.2) : Sol S A := by
  by_cases hsmall : A.card ≤ 2
  · rcases A.eq_empty_or_nonempty with rfl | ⟨F,hF⟩
    · exact Sol.done _
    exact five_extra S A hS hs hg hsmall r hr lr e he hre.symm F hF (le' F hF)
  have ht : A.card = 3 := by omega
  obtain ⟨x,hx,hxr,hxe,hxf,hxn⟩ := hex
  obtain ⟨H,hH,hxH⟩ := hno ht _ _ hxn
  let D : Forest := {r,e,f}
  have hd : D.card = 3 := by simp [D,hre,hrf,hef]
  have sub : D ⊆ S := by
    simp only [D,insert_subset_iff,singleton_subset_iff]
    exact ⟨hr,he,hf⟩
  have lg : ∀ p ∈ D, live A p := by
    intro p hp
    simp only [D,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have xo : x ∉ D := by simp [D,hxr,hxe,hxf]
  obtain ⟨y,hy,hyout⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert x D).card < S.card by rw [card_insert_of_notMem xo,hd,hs]; decide)
  have hxy : x ≠ y := fun h => hyout (mem_insert.mpr (.inl h.symm))
  have yo : y ∉ D := fun h => hyout (mem_insert_of_mem h)
  have rd : r ∈ D := by simp [D]
  have ed : e ∈ D := by simp [D]
  have fd : f ∈ D := by simp [D]
  have hyr := ne_of_mem_of_not_mem rd yo
  have hye := ne_of_mem_of_not_mem ed yo
  have hyf := ne_of_mem_of_not_mem fd yo
  by_contra hn
  have xy (a b : Bool) (F : Part) (hF : F ∈ A) : ¬ same F (tip x a) (tip y b) :=
    fun h => hn (xyEnd S A hS hs hg ha r e f hr he hf hre hrf hef lr le' lf x y hx hy
      hxy hxr hxe hxf hyr.symm hye.symm hyf.symm a b ⟨F,hF,h⟩)
  have hc := ends_card D A hd ht (fun p hp q hq => hS p (sub hp) q (sub hq)) lg hg
  let Iso := fun v : V => ∀ F ∈ A, ∀ i ∈ ends D, ¬ same F v i
  have one (a : Bool) : Iso (tip x a) ∨ Iso y.1 :=
    isolated A ht hg r e f lr le' lf _ _ (xy a false) (ends D) (ends_three r e f)
      hc (ends_not hS sub hx xo a) (ends_not hS sub hy yo false)
      (no_double S A hS hs hg ht D hd sub lg hn x y hx hy hxy xo yo a false)
      (cross_hit S A hS hs hg ht D hd sub lg hn x y hx hy hxy xo yo a false)
  have endpoint {p : Pair} (hp : p ∈ D) (a : Bool) : tip p a ∈ ends D :=
    mem_ends.mpr ⟨p,hp,a,rfl⟩
  -- If one spare vertex is isolated, and the other component meets r and e
  -- in H, these are its only contacts with either of those components.
  have clash (u : Pair) (hu : u ∈ S) (ur : u ≠ r) (ue : u ≠ e) (uf : u ≠ f)
      (v : V) (iv : Iso v) (uv : ∀ F ∈ A, ¬ same F u.1 v)
      (meet : ∀ p ∈ D, ∃ a b, same H (tip u a) (tip p b)) : False := by
    have iD {p : Pair} (hp : p ∈ D) (F : Part) (hF : F ∈ A) (i : Bool) :
        ¬same F v (tip p i) := iv F hF _ (endpoint hp i)
    refine hueEnd A hg ht r e lr le' u.1 v H hH uv (iD rd) (iD ed) ?_ ?_ ?_
    · intro F hF n i h
      obtain ⟨a,b,hit⟩ := meet r rd
      exact n (uniqueContact S A hS hs hg ht e f r he hf hr hef hre.symm hrf.symm
        le' lf lr u hu ue uf ur v (iD ed) (iD fd) a b false i F H hF hH hit h hn)
    · intro F hF n i h
      obtain ⟨a,b,hit⟩ := meet e ed
      exact n (uniqueContact S A hS hs hg ht r f e hr hf he hrf hre hef.symm
        lr lf le' u hu ur uf ue v (iD rd) (iD fd) a b false i F H hF hH hit h hn)
    · intro i j F hF G hG h1 h2
      by_contra n
      exact hn (doubleHit S A hS hs hg ha f hf lf r e hr he hre hrf hef i j F G hF hG n h1 h2)
  by_cases iy : Iso y.1
  · refine clash x hx hxr hxe hxf y.1 iy (xy false false) ?_
    intro p hp
    exact touch H (hg H hH) x p hxH (lg p hp H hH) y.1
      (fun i => flip_ne (xy i false H hH)) (fun i => iy H hH _ (endpoint hp i))
  · have ix (a : Bool) := (one a).resolve_right iy
    refine clash y hy hyr.symm hye.symm hyf.symm x.1 (ix false)
      (fun F hF => flip_ne (xy false false F hF)) ?_
    intro p hp
    obtain ⟨i,h⟩ := touchOther H (hg H hH) p (lg p hp H hH) x hxH y.1
      (fun i => flip_ne (xy i false H hH)) (fun a b => ix a H hH _ (endpoint hp b))
    exact ⟨false,i,h⟩

end Hits

theorem Conjectures.Goldbach.SierksmaHamiltonianHitsForTwelvePartitions : (by
  classical
  exact
    let valid := fun (P : Fin 10 → ℝ × ℝ) (F : Finset (Finset (Fin 10))) =>
      F.card = 4 ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin 10, ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : ℝ × ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin 10)))
    ∀ P : Fin 10 → ℝ × ℝ, Function.Injective P →
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → P i ∉ affineSpan ℝ ({P j, P k} : Set (ℝ × ℝ))) →
    (∀ σ : Fin 6 → Fin 10, Function.Injective σ →
      ¬ ∃ y : ℝ × ℝ, y ∈ affineSpan ℝ ({P (σ 0), P (σ 1)} : Set (ℝ × ℝ)) ∧
        y ∈ affineSpan ℝ ({P (σ 2), P (σ 3)} : Set (ℝ × ℝ)) ∧
        y ∈ affineSpan ℝ ({P (σ 4), P (σ 5)} : Set (ℝ × ℝ))) →
    ∀ A : Finset (Finset (Finset (Fin 10))), A.card = 12 → (∀ F ∈ A, valid P F) →
      ∃ π : Equiv.Perm (Fin 10), ∀ F ∈ A, ∃ B ∈ F, ∃ k : Fin 9,
        π k.castSucc ∈ B ∧ π k.succ ∈ B) := by
  classical
  intro valid P _ _ _ A ha hv
  have hg : ∀ F ∈ A, Hits.good F := fun F hf =>
    ⟨(hv F hf).1,(hv F hf).2.2.1⟩
  have hs : Hits.Sol Hits.start A := by
    apply Hits.early A ha hg
    intro S B r t hS hs hb hg' hr ht hrt hlr hlt hi cov
    by_cases no : ∀ i j : Hits.V, i ≠ j → (B.filter (fun F => Hits.same F i j)).card ≤ 2
    · exact Hits.thirdPlus (Hits.seven Hits.five) S B r t hS hs hb hg' hr ht hrt hlr hlt hi cov no
    · exact Hits.triple S B r t hS hs hb hg' hr ht hrt hlr hlt hi cov no
  obtain ⟨l,hl,ha'⟩ := Hits.build A hs
  exact Hits.order A l hl ha'
