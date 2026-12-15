import Mathlib
import Conjectures.Erdos.P132.Finite03
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

namespace Erdos132.First
open Finset Matematyka.Erdos132
open scoped Classical
noncomputable section
section
variable {X : Finset Pt} {D s t δ : ℝ} {a b u p q z w : Pt}

section
namespace FourBase
variable (F : FourBase X D s δ a b u p q z w)
include F

lemma cross_square (h : dist b p = dist a q) :
    D*dist z q^2 = s*dist a z^2 + s^2*(D-s) := by
  obtain ⟨hh,ht⟩ := F.symmetric h
  have e := along_eq a b p
  have f := along_eq a b q
  rw [F.ab,F.ap] at e
  rw [F.ab,← h,F.bq] at f
  have hu : along a b p = D^2-dist b p^2/2 := by linarith only [e]
  have hv : along a b q = dist b p^2/2 := by linarith only [f]
  have he := (diam_side F.bp (active_ne_rest F.va F.rz) F.ab F.ap F.zb F.zp).1
  have h₁ := coord_dot a b z p
  have h₂ := coord_dot a b z q
  rw [F.ab,hu,ht,← he,along_swap' a z b] at h₁
  rw [F.ab,hv] at h₂
  have hi : D * along a z q = (D-s)*along a b z := by
    apply mul_left_cancel₀ F.pos.ne'
    linarith only [h₁,h₂,congrArg (fun t => t*along a b z) hh]
  have h₃ := along_eq a z q
  have h₄ := along_eq a b z
  rw [← h,hh] at h₃
  rw [F.ab,dist_comm b z,F.zb] at h₄
  linarith only [hi,congrArg (fun t => D*t) h₃,congrArg (fun t => (D-s)*t) h₄]

lemma symmetric_ranks (h : dist b p = dist a q) (T : Third X D s t) :
    dist a z < dist z q ∧ dist z q < dist b p ∧ dist b p < t := by
  have he := F.cross_square h
  have hh := (F.symmetric h).1
  have hp := F.thin.short
  have hs := F.positive
  have hD := F.pos
  have hlt := F.gap
  have h₁ : dist a z < s := F.less_both.1.trans F.width
  have h₂ : dist b p < t := by
    have hw : 2*dist b p < D := by
      apply (sq_lt_sq₀ (by positivity) hD.le).mp
      linarith only [hh,mul_lt_mul_of_pos_left F.range hD]
    linarith only [hw,F.reach T]
  refine ⟨?_,?_,h₂⟩
  · apply (sq_lt_sq₀ hp.le dist_nonneg).mp
    apply lt_of_mul_lt_mul_left _ hD.le
    linarith only [he,mul_lt_mul_of_pos_left ((sq_lt_sq₀ hp.le hs.le).mpr h₁)
      (sub_pos.mpr hlt)]
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  apply lt_of_mul_lt_mul_left _ hD.le
  have hk : s*dist a z^2 < (D^2-s^2)*(D-s) := by
    linarith only [mul_le_mul_of_nonneg_left F.thin.linear (sub_nonneg.mpr hlt.le),
      mul_lt_mul_of_pos_right (F.thin.slender F.range) (mul_pos hs hp),
      mul_pos (mul_pos hs hp) (sub_pos.mpr hlt),mul_pos (sq_pos_of_pos hp) (sub_pos.mpr hlt)]
  linarith only [hk,he,congrArg (fun v => D*v) hh]

theorem palette_six : 6 ≤ (distSet X).card := by
  by_cases h : dist b p = dist a q
  · obtain ⟨t,T⟩ := F.third_top
    obtain ⟨h₁,h₂,h₃⟩ := F.symmetric_ranks h T
    have hz := rest_sub F.rz
    have m : ({dist a z,dist z q,dist b p,t} : Finset ℝ) ⊆ smaller X D s := by
      simp only [insert_subset_iff,singleton_subset_iff]
      have aux (x y : Pt) (hx : x ∈ X) (hy : y ∈ X) (hn : x ≠ y) (hl : dist x y < s) :
          dist x y ∈ smaller X D s := mem_smaller.mpr ⟨hl.ne,(hl.trans F.gap).ne,realize hx hy hn⟩
      exact ⟨aux a z F.ha hz (active_ne_rest F.va F.rz) (F.less_both.1.trans F.width),
        aux z q hz F.hq (active_ne_rest F.vq F.rz).symm (h₂.trans F.width),
        aux b p F.hb F.hp F.bp F.width,T.third⟩
    have hc := card_le_card m
    simp [h₁.ne,h₂.ne,h₃.ne,(h₁.trans h₂).ne,(h₂.trans h₃).ne,((h₁.trans h₂).trans h₃).ne] at hc
    have := F.smaller_card
    omega
  exact F.asymmetric h

end FourBase

theorem Bridge.palette_six (G : Bridge X D s a b) : 6 ≤ (distSet X).card := by
  obtain ⟨_,_,L⟩ := G.lone
  obtain ⟨_,_,_,_,F⟩ := L.base
  exact F.palette_six

theorem Bridge.thirteen (G : Bridge X D s a b) : 13 ≤ X.card := by
  have := G.palette_six
  have := G.palette
  omega
end
end

section
structure SortedCap (C : Finset Pt) (f : Pt → ℝ) (p : ℕ → Pt) : Prop where
  mem : ∀ i, i < C.card → p i ∈ C
  inc : ∀ i j, i < j → j < C.card → f (p i) < f (p j)
  onto : ∀ x ∈ C, ∃ i < C.card, p i = x

variable {X C W : Finset Pt} {k s e D : ℝ} {x y z : Pt} {f g : Pt → ℝ} {p : ℕ → Pt}

lemma sorted_cap (h : Set.InjOn f (C : Set Pt)) : ∃ p, SortedCap C f p := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hne : C.Nonempty
    · obtain ⟨x,hx,hm⟩ := exists_min_image C f hne
      have he := card_erase_add_one hx
      obtain ⟨q,H⟩ := ih (C.erase x) (erase_ssubset hx) (h.mono (by
        intro a ha; exact erase_subset _ _ ha))
      let p (i : ℕ) : Pt := Nat.casesOn (motive := fun _ => Pt) i x q
      have hp (i : ℕ) : p (i+1) = q i := rfl
      refine ⟨p,?_,?_,?_⟩
      · rintro (_|i) hi
        · exact hx
        exact erase_subset _ _ (H.mem i (by omega))
      · rintro (_|i) (_|j) hij hj
        · omega
        · have hh := H.mem j (by omega)
          obtain ⟨hn,hq⟩ := mem_erase.mp hh
          exact lt_of_le_of_ne (hm _ hq) fun h' => hn (h hq hx h'.symm)
        · omega
        exact H.inc i j (by omega) (by omega)
      intro a ha
      by_cases hh : a = x
      · exact ⟨0,by omega,hh.symm⟩
      obtain ⟨i,hi,hi'⟩ := H.onto _ (mem_erase.mpr ⟨hh,ha⟩)
      exact ⟨i+1,by omega,(hp i).trans hi'⟩
    rw [not_nonempty_iff_eq_empty.mp hne]
    exact ⟨fun _ => 0,by constructor <;> simp⟩

structure BankOrder (X W : Finset Pt) (s : ℝ) (x y : Pt) (e : ℝ) (p : ℕ → Pt) : Prop
    extends Leaf X W s x y, SortedCap (chain W x y e) (along x y) p where
  sign : e^2 = 1

lemma Leaf.order_bank (L : Leaf X W s x y) (he : e^2 = 1) :
    ∃ p, BankOrder X W s x y e p := by
  obtain ⟨p,H⟩ := sorted_cap (L.arch he).inj
  exact ⟨p,L,H,he⟩

namespace BankOrder
variable (A : BankOrder X W s x y e p) {i j : ℕ}
include A

lemma at_chain (hi : i ≤ (bank W x y e).card) : p i ∈ chain W x y e :=
  A.mem _ (by rw [Leaf.chain_card];omega)

lemma at_W (hi : i ≤ (bank W x y e).card) : p i ∈ W :=
  A.chain_sub e (A.at_chain hi)

lemma rise (hij : i < j) (hj : j ≤ (bank W x y e).card) :
    along x y (p i) < along x y (p j) :=
  A.inc _ _ hij (by rw [Leaf.chain_card];omega)

lemma start : p 0 = x := by
  obtain ⟨i,hi,hp⟩ := A.onto x (mem_insert_self _ _)
  by_cases h : i = 0
  · rwa [← h]
  have hk := A.inc 0 i (by omega) hi
  rw [hp,along_first] at hk
  exact (hk.not_ge (inside_along (A.right_le (A.sub (A.at_W (Nat.zero_le _)))))).elim

lemma at_bank (h : 0 < i) (hi : i ≤ (bank W x y e).card) : p i ∈ bank W x y e :=
  (mem_chain.mp (A.at_chain hi)).resolve_left (fun he =>
    (A.rise h hi).ne (congrArg (along x y) (A.start.trans he.symm)))

lemma number (hz : z ∈ bank W x y e) : ∃ i, 0 < i ∧ i ≤ (bank W x y e).card ∧ p i = z := by
  obtain ⟨i,hi,hp⟩ := A.onto _ (mem_insert_of_mem hz)
  rw [Leaf.chain_card] at hi
  have : i ≠ 0 := fun h => bank_ne_left hz (hp.symm.trans (h ▸ A.start : p i = x))
  exact ⟨i,by omega,by omega,hp⟩

end BankOrder
end

section

structure Bowed (P : Finset ℝ) (p : ℕ → Pt) (k : ℕ) (e : ℝ) : Prop where
  sign : e^2 = 1
  side : ∀ {i j l}, i < j → j < l → l ≤ k → e*turn (p i) (p j) (p l) < 0
  color : ∀ {i j}, i < j → j ≤ k → dist (p i) (p j) ∈ P
  extend : ∀ {i j l}, i < j → j < l → l ≤ k → dist (p i) (p j) < dist (p i) (p l)
  widen : ∀ {i j l}, i < j → j < l → l ≤ k → dist (p j) (p l) < dist (p i) (p l)

variable {X W : Finset Pt} {P : Finset ℝ} {x y a b c : Pt} {s e D : ℝ}
    {p : ℕ → Pt} {i j k l h : ℕ}

lemma turn_project (x y a b c : Pt) :
    dist x y^2 * turn a b c =
      (along x y b - along x y a)*(turn x y c - turn x y a) -
      (along x y c - along x y a)*(turn x y b - turn x y a) := by
  simp only [turn,det2,along,inner_pt,PiLp.sub_apply,dist_sq_pt]
  ring

lemma BankOrder.bowed (A : BankOrder X W s x y e p) (T : Top X D s) :
    Bowed (smaller X D s) p (bank W x y e).card e := by
  have H := A.arch A.sign
  refine ⟨A.sign,?_,?_,?_,?_⟩
  · intro i j l hij hjl hl
    have h := H.above (A.at_chain ((hij.trans hjl).le.trans hl)) (A.at_chain (hjl.le.trans hl))
      (A.at_chain hl) (A.rise hij (hjl.le.trans hl)) (A.rise hjl hl)
    apply neg_of_mul_neg_right _ (sq_nonneg (dist x y))
    rw [← mul_assoc,mul_comm (dist x y ^ 2),mul_assoc,turn_project]
    linarith only [h]
  · intro i j hij hj
    exact A.chord T A.sign (A.at_chain (hij.le.trans hj)) (A.at_chain hj)
      (fun h => (A.rise hij hj).ne (congrArg _ h))
  · intro i j l hij hjl hl
    exact H.grow_right (A.at_chain ((hij.trans hjl).le.trans hl)) (A.at_chain (hjl.le.trans hl))
      (A.at_chain hl) (A.rise hij (hjl.le.trans hl)) (A.rise hjl hl)
  intro i j l hij hjl hl
  exact H.grow_left (A.at_chain ((hij.trans hjl).le.trans hl)) (A.at_chain (hjl.le.trans hl))
    (A.at_chain hl) (A.rise hij (hjl.le.trans hl)) (A.rise hjl hl)

def tint (P : Finset ℝ) (p : ℕ → Pt) (i j : ℕ) := rankD P (dist (p i) (p j))

lemma rank_eq {d t : ℝ} (hd : d ∈ P) (ht : t ∈ P) (h : rankD P d = rankD P t) :
    d = t :=
  le_antisymm (le_of_not_gt (fun hx => (rank_step hd hx).ne h.symm))
    (le_of_not_gt (fun hx => (rank_step ht hx).ne h))

namespace Bowed
variable (B : Bowed P p k e)
include B

lemma right (hij : i < j) (hjl : j ≤ l) (hl : l ≤ k) :
    tint P p i j + (l-j) ≤ tint P p i l := by
  induction l, hjl using Nat.le_induction with
  | base => simp
  | succ l h ih =>
    have hh : tint P p i l < tint P p i (l+1) :=
      rank_step (B.color (by omega) hl) (B.extend (by omega) (by omega) hl)
    have := ih (by omega)
    omega

lemma left (hij : i ≤ j) (hjl : j < l) (hl : l ≤ k) :
    tint P p j l + (j-i) ≤ tint P p i l := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have hh : tint P p (j+1) l < tint P p j l :=
      rank_step (B.color (by omega) hl) (B.widen (by omega) hjl hl)
    have := ih (by omega)
    omega

lemma lower (hij : i < j) (hj : j ≤ k) : j-i ≤ tint P p i j := by
  have ha := B.color (i := i) (j := i+1) (by omega) (by omega)
  have hh : 0 < tint P p i (i+1) :=
    card_pos.mpr ⟨_,mem_filter.mpr ⟨ha,le_rfl⟩⟩
  have := B.right (i := i) (j := i+1) (by omega) (by omega) hj
  omega

lemma upper (hij : i < j) (hj : j ≤ k) : tint P p i j + i + (k-j) ≤ P.card := by
  have := B.left (Nat.zero_le _) hij hj
  have := B.right (show 0 < j by omega) hj (le_refl _)
  have : tint P p 0 k ≤ P.card := rank_cap _ _
  omega

lemma one_gap (hk : P.card ≤ k+1) (hij : i < j) (hj : j ≤ k) :
    tint P p i j = j-i ∨ tint P p i j = j-i+1 := by
  have := B.lower hij hj
  have := B.upper hij hj
  omega

lemma block (hh : h+l ≤ k) : Bowed P (fun i => p (h+i)) l e :=
  ⟨B.sign,fun {_ _ _} _ _ _ => B.side (by omega) (by omega) (by omega),
   fun {_ _} _ _ => B.color (by omega) (by omega),
   fun {_ _ _} _ _ _ => B.extend (by omega) (by omega) (by omega),
   fun {_ _ _} _ _ _ => B.widen (by omega) (by omega) (by omega)⟩

end Bowed
end

section
variable {a b c d u v w z : Pt} {e f : ℝ}

section
lemma align_point (he : e^2 = 1) (hf : f^2 = 1) (hab : dist a b = dist u v)
    (hac : dist a c = dist u w) (hbc : dist b c = dist v w)
    (hs : (e*turn a b c < 0 ↔ f*turn u v w < 0)) :
    along a b c = along u v w ∧ e*turn a b c = f*turn u v w := by
  have h := along_eq a b c
  rw [hab,hac,hbc] at h
  have hp : along a b c = along u v w := by linarith only [h,along_eq u v w]
  have hh := oriented_coords he a b c
  rw [hp,hab,hac] at hh
  refine ⟨hp,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (e*turn a b c)^2 = (f*turn u v w)^2 by
    linarith only [hh,oriented_coords hf u v w]) with h|h
  · exact h
  rw [h] at hs ⊢
  by_cases h' : f*turn u v w < 0
  · linarith only [h',hs.mpr h']
  have := mt hs.mp h'
  linarith

lemma hinge (he : e^2 = 1) (hf : f^2 = 1) (hne : a ≠ b) (hab : dist a b = dist u v)
    (hac : dist a c = dist u w) (hbc : dist b c = dist v w)
    (had : dist a d = dist u z) (hbd : dist b d = dist v z)
    (hs : (e*turn a b c < 0 ↔ f*turn u v w < 0))
    (ht : (e*turn a b d < 0 ↔ f*turn u v z < 0)) :
    dist c d = dist w z := by
  obtain ⟨h₁,h₂⟩ := align_point he hf hab hac hbc hs
  obtain ⟨h₃,h₄⟩ := align_point he hf hab had hbd ht
  have hh := oriented_dist he a b c d
  rw [h₁,h₂,h₃,h₄,hab,oriented_dist hf] at hh
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    (mul_left_cancel₀ (sq_pos_of_pos ((dist_pos.mpr hne).trans_eq hab)).ne' hh.symm)

def faceUp (i j l : ℕ) : Bool := decide (i < j ∧ j < l ∨ j < l ∧ l < i ∨ l < i ∧ i < j)

def triangleIn (k i j l : ℕ) : Bool :=
  decide (i ≤ k ∧ j ≤ k ∧ l ≤ k ∧ i ≠ j ∧ j ≠ l ∧ i ≠ l)

def fitsAt (k a b c d u v w z : ℕ) : Bool :=
  triangleIn k a b c && triangleIn k a b d && triangleIn k u v w && triangleIn k u v z &&
  ((faceUp a b c == faceUp u v w) == (faceUp a b d == faceUp u v z))

variable {P : Finset ℝ} {p : ℕ → Pt} {k i j l : ℕ}

namespace Bowed
variable (B : Bowed P p k e)
include B

lemma faces (ht : triangleIn k i j l) : (e*turn (p i) (p j) (p l) < 0 ↔ faceUp i j l) ∧
    ((-e)*turn (p i) (p j) (p l) < 0 ↔ ¬faceUp i j l) := by
  simp only [triangleIn,decide_eq_true_eq] at ht
  simp only [faceUp,decide_eq_true_eq]
  rw [neg_mul,neg_lt_zero]
  rcases lt_or_gt_of_ne ht.2.2.2.1 with h|h
  · by_cases h' : j < l
    · have := B.side h h' ht.2.2.1
      grind
    by_cases hl : i < l
    · rw [turn_swap,mul_neg]
      have := B.side hl (show l < j by omega) ht.2.1
      grind
    rw [← turn_cycle (p l) (p i)]
    have := B.side (show l < i by omega) h ht.2.1
    grind
  by_cases h' : i < l
  · rw [turn_rev,mul_neg]
    have := B.side h h' ht.2.2.1
    grind
  by_cases hl : j < l
  · rw [turn_cycle]
    have := B.side hl (show l < i by omega) ht.1
    grind
  rw [turn_rev,← turn_cycle (p l) (p j),mul_neg]
  have := B.side (show l < j by omega) h ht.1
  grind

end Bowed
end
end

section
abbrev Pigment := ℕ → ℕ → ℕ
abbrev swatch (r : Pigment) (i j : ℕ) := r (min i j) (max i j)

structure ColorLaw (k : ℕ) (r : Pigment) : Prop where
  slot : ∀ i j, i < j ∧ j ≤ k → r i j = j-i ∨ r i j = j-i+1
  sub : ∀ i j u v, u ≤ i ∧ i < j ∧ j ≤ v ∧ v ≤ k → r i j+(i-u)+(v-j) ≤ r u v
  matchPair : ∀ a b c d u v w z, fitsAt k a b c d u v w z →
    swatch r a b = swatch r u v → swatch r a c = swatch r u w →
    swatch r b c = swatch r v w → swatch r a d = swatch r u z →
    swatch r b d = swatch r v z → swatch r c d = swatch r w z

variable {P : Finset ℝ} {p : ℕ → Pt} {e : ℝ} {k h m i j l u v : ℕ} {r : Pigment}

lemma swatch_tint (P : Finset ℝ) (p : ℕ → Pt) (i j : ℕ) :
    swatch (tint P p) i j = rankD P (dist (p i) (p j)) := by
  rcases le_total i j with h|h
  · simp [swatch,tint,min_eq_left h,max_eq_right h]
  simp [swatch,tint,min_eq_right h,max_eq_left h,dist_comm (p i) (p j)]

namespace Bowed
variable (B : Bowed P p k e)
include B

lemma dim (hi : i ≤ k) (hj : j ≤ k) (hne : i ≠ j) : dist (p i) (p j) ∈ P := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact B.color h hj
  rw [dist_comm]
  exact B.color h hi

lemma pigment_ne (ht : triangleIn k i j l) : p i ≠ p j := by
  have h := B.faces ht
  intro he
  rw [he] at h
  simp [turn_cycle (p j) (p j)] at h

lemma pair {a b c d w z : ℕ} (ht : fitsAt k a b c d u v w z)
    (hab : swatch (tint P p) a b = swatch (tint P p) u v)
    (hac : swatch (tint P p) a c = swatch (tint P p) u w)
    (hbc : swatch (tint P p) b c = swatch (tint P p) v w)
    (had : swatch (tint P p) a d = swatch (tint P p) u z)
    (hbd : swatch (tint P p) b d = swatch (tint P p) v z) :
    swatch (tint P p) c d = swatch (tint P p) w z := by
  simp only [swatch_tint] at *
  simp only [fitsAt,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨t₁,t₂⟩,t₃⟩,t₄⟩,he⟩ := ht
  have hne := B.pigment_ne t₁
  have f₁ := B.faces t₁
  have f₂ := B.faces t₂
  have f₃ := B.faces t₃
  have f₄ := B.faces t₄
  simp only [triangleIn,decide_eq_true_eq] at t₁ t₂ t₃ t₄
  have col {x y} (h : x ≤ k ∧ y ≤ k ∧ x ≠ y) := B.dim h.1 h.2.1 h.2.2
  have eq {x y a b} (h : rankD P (dist (p x) (p y)) = rankD P (dist (p a) (p b)))
      (he : (x ≤ k ∧ y ≤ k ∧ x ≠ y) ∧ (a ≤ k ∧ b ≤ k ∧ a ≠ b)) :=
    rank_eq (col he.1) (col he.2) h
  apply congrArg (rankD P)
  have h {g : ℝ} := hinge B.sign (f := g) (a := p a) (b := p b) (c := p c) (d := p d)
    (u := p u) (v := p v) (w := p w) (z := p z)
  by_cases h' : faceUp a b c = faceUp u v w
  · exact h B.sign hne (eq hab (by omega)) (eq hac (by omega)) (eq hbc (by omega))
      (eq had (by omega)) (eq hbd (by omega)) (by rw [f₁.1,f₃.1,h']) (by rw [f₂.1,f₄.1];grind)
  exact h (sign_neg B.sign) hne (eq hab (by omega)) (eq hac (by omega)) (eq hbc (by omega))
    (eq had (by omega)) (eq hbd (by omega)) (by rw [f₁.1,f₃.2];grind) (by rw [f₂.1,f₄.2];grind)

lemma law (hk : P.card ≤ k+1) (hm : m ≤ k) : ColorLaw m (tint P p) := by
  refine ⟨fun _ _ h => B.one_gap hk h.1 (h.2.trans hm),?_,?_⟩
  · intro i j u v hh
    have := B.left hh.1 hh.2.1 (hh.2.2.1.trans (hh.2.2.2.trans hm))
    have := B.right (hh.1.trans_lt hh.2.1) hh.2.2.1 (hh.2.2.2.trans hm)
    omega
  intro a b c d u v w z hh
  apply B.pair
  simp only [fitsAt,Bool.and_eq_true,triangleIn,decide_eq_true_eq] at hh ⊢
  exact ⟨⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩,hh.2⟩

end Bowed

namespace ColorLaw
variable (L : ColorLaw k r)
include L

lemma low (i j u v : ℕ) (h : u ≤ i ∧ i < j ∧ j ≤ v ∧ v ≤ k) (he : r u v = v-u) :
    r i j = j-i := by
  have := L.sub i j u v h
  have := L.slot i j (by omega)
  omega

lemma high (i j u v : ℕ) (h : u ≤ i ∧ i < j ∧ j ≤ v ∧ v ≤ k) (he : r i j = j-i+1) :
    r u v = v-u+1 := by
  have := L.sub i j u v h
  have := L.slot u v (by omega)
  omega

end ColorLaw
end

section

def LevelRow (r : Pigment) (k d : ℕ) : Prop :=
  (∀ i, i < k → r i (i+1) = d) ∧ (∀ i, i+1 < k → r i (i+2) = 3)

def Stroke (r : Pigment) (i : ℕ) : Prop :=
  (r i (i+1) = 1 ∧ r (i+1) (i+2) = 1 ∧ r i (i+2) = 2) ∨
  (r i (i+1) = 1 ∧ r (i+1) (i+2) = 2 ∧ r i (i+2) = 3) ∨
  (r i (i+1) = 2 ∧ r (i+1) (i+2) = 1 ∧ r i (i+2) = 3)

def SteepRow (r : Pigment) (k : ℕ) : Prop :=
  (∃ i, i+3 ≤ k ∧ r i (i+2) = 2 ∧ r (i+1) (i+3) = 2) ∧
  ∀ i, i+1 < k → Stroke r i

lemma mismatch {x y a b : ℕ} {P : Prop}
    (h : x = y) (ha : x = a) (hb : y = b) (hne : a ≠ b) : P :=
  (hne (ha.symm.trans (h.trans hb))).elim

lemma through {a b c : ℕ} (h : a = c) (h' : b = c) : a = b := h.trans h'.symm

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3000 in

theorem ColorLaw.seven {r : Pigment} (L : ColorLaw 7 r) :
    LevelRow r 7 1 ∨ LevelRow r 7 2 ∨ SteepRow r 7 := by
  rcases L.slot 1 3 (by decide) with h13|h13
  · rcases L.slot 1 4 (by decide) with h14|h14
    · rcases L.slot 5 7 (by decide) with h57|h57
      · rcases L.slot 1 5 (by decide) with h15|h15
        · rcases L.slot 0 3 (by decide) with h03|h03
          · rcases L.slot 2 6 (by decide) with h26|h26
            · have h01 : r 0 1 = 1 := L.low 0 1 0 3 (by decide) h03
              have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
              have h45 : r 4 5 = 1 := L.low 4 5 1 5 (by decide) h15
              have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
              have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
              have h02 : r 0 2 = 2 := L.low 0 2 0 3 (by decide) h03
              have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
              have h35 : r 3 5 = 2 := L.low 3 5 1 5 (by decide) h15
              have h46 : r 4 6 = 2 := L.low 4 6 2 6 (by decide) h26
              right; right
              refine ⟨⟨0,by decide,h02,h13⟩,?_⟩
              intro i hi
              have h : i ≤ 5 := by omega
              interval_cases i
              · exact Or.inl ⟨h01,h12,h02⟩
              · exact Or.inl ⟨h12,h23,h13⟩
              · exact Or.inl ⟨h23,h34,h24⟩
              · exact Or.inl ⟨h34,h45,h35⟩
              · exact Or.inl ⟨h45,h56,h46⟩
              · exact Or.inl ⟨h56,h67,h57⟩
            · have h01 : r 0 1 = 1 := L.low 0 1 0 3 (by decide) h03
              have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
              have h02 : r 0 2 = 2 := L.low 0 2 0 3 (by decide) h03
              have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
              have h06 : r 0 6 = 7 := L.high 2 6 0 6 (by decide) h26
              have h17 : r 1 7 = 7 := L.high 2 6 1 7 (by decide) h26
              exact mismatch (L.matchPair 0 1 2 6 7 6 5 1 (by decide)
                (through h01 h67) (through h02 h57) (through h12 h56) (through h06 h17) rfl) h26 h15 (by decide)
          · rcases L.slot 2 6 (by decide) with h26|h26
            · rcases L.slot 3 7 (by decide) with h37|h37
              · rcases L.slot 1 6 (by decide) with h16|h16
                · rcases L.slot 0 1 (by decide) with h01|h01
                  · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                    have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                    have h04 : r 0 4 = 5 := L.high 0 3 0 4 (by decide) h03
                    have h46 : r 4 6 = 2 := L.low 4 6 2 6 (by decide) h26
                    exact mismatch (L.matchPair 1 2 4 6 4 3 1 0 (by decide)
                      (through h12 h34) rfl (through h24 h13) (through h16 h04) (through h26 h03)) h46 h01 (by decide)
                  · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                    have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                    have h45 : r 4 5 = 1 := L.low 4 5 1 5 (by decide) h15
                    have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
                    have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
                    have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                    have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                    have h35 : r 3 5 = 2 := L.low 3 5 1 5 (by decide) h15
                    have h46 : r 4 6 = 2 := L.low 4 6 2 6 (by decide) h26
                    right; right
                    refine ⟨⟨1,by decide,h13,h24⟩,?_⟩
                    intro i hi
                    have h : i ≤ 5 := by omega
                    interval_cases i
                    · exact Or.inr (Or.inr ⟨h01,h12,h02⟩)
                    · exact Or.inl ⟨h12,h23,h13⟩
                    · exact Or.inl ⟨h23,h34,h24⟩
                    · exact Or.inl ⟨h34,h45,h35⟩
                    · exact Or.inl ⟨h45,h56,h46⟩
                    · exact Or.inl ⟨h56,h67,h57⟩
                · have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
                  have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
                  have h05 : r 0 5 = 6 := L.high 0 3 0 5 (by decide) h03
                  have h06 : r 0 6 = 7 := L.high 0 3 0 6 (by decide) h03
                  have h17 : r 1 7 = 7 := L.high 1 6 1 7 (by decide) h16
                  have h35 : r 3 5 = 2 := L.low 3 5 1 5 (by decide) h15
                  have h46 : r 4 6 = 2 := L.low 4 6 2 6 (by decide) h26
                  have h36 : r 3 6 = 3 := L.low 3 6 2 6 (by decide) h26
                  have h47 : r 4 7 = 3 := L.low 4 7 3 7 (by decide) h37
                  exact mismatch (L.matchPair 5 6 0 3 6 7 1 4 (by decide)
                    (through h56 h67) (through h05 h16) (through h06 h17) (through h35 h46) (through h36 h47)) h03 h14 (by decide)
              · have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
                have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                have h46 : r 4 6 = 2 := L.low 4 6 2 6 (by decide) h26
                have h35 : r 3 5 = 2 := L.low 3 5 1 5 (by decide) h15
                exact mismatch (L.matchPair 3 4 2 6 6 5 7 3 (by decide)
                  (through h34 h56) (through h23 h67) (through h24 h57) rfl (through h46 h35)) h26 h37 (by decide)
            · have h45 : r 4 5 = 1 := L.low 4 5 1 5 (by decide) h15
              have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
              have h04 : r 0 4 = 5 := L.high 0 3 0 4 (by decide) h03
              have h05 : r 0 5 = 6 := L.high 0 3 0 5 (by decide) h03
              have h27 : r 2 7 = 6 := L.high 2 6 2 7 (by decide) h26
              have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
              have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
              have h35 : r 3 5 = 2 := L.low 3 5 1 5 (by decide) h15
              have h25 : r 2 5 = 3 := L.low 2 5 1 5 (by decide) h15
              exact mismatch (L.matchPair 4 5 0 3 6 7 2 5 (by decide)
                (through h45 h67) (through h04 h26) (through h05 h27) (through h34 h56) (through h35 h57)) h03 h25 (by decide)
        · rcases L.slot 2 5 (by decide) with h25|h25
          · rcases L.slot 4 7 (by decide) with h47|h47
            · rcases L.slot 0 2 (by decide) with h02|h02
              · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                have h45 : r 4 5 = 1 := L.low 4 5 2 5 (by decide) h25
                have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
                have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
                have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                have h35 : r 3 5 = 2 := L.low 3 5 2 5 (by decide) h25
                have h46 : r 4 6 = 2 := L.low 4 6 4 7 (by decide) h47
                right; right
                refine ⟨⟨0,by decide,h02,h13⟩,?_⟩
                intro i hi
                have h : i ≤ 5 := by omega
                interval_cases i
                · exact Or.inl ⟨h01,h12,h02⟩
                · exact Or.inl ⟨h12,h23,h13⟩
                · exact Or.inl ⟨h23,h34,h24⟩
                · exact Or.inl ⟨h34,h45,h35⟩
                · exact Or.inl ⟨h45,h56,h46⟩
                · exact Or.inl ⟨h56,h67,h57⟩
              · have h45 : r 4 5 = 1 := L.low 4 5 2 5 (by decide) h25
                have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
                have h04 : r 0 4 = 5 := L.high 0 2 0 4 (by decide) h02
                have h05 : r 0 5 = 6 := L.high 1 5 0 5 (by decide) h15
                have h16 : r 1 6 = 6 := L.high 1 5 1 6 (by decide) h15
                have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                have h35 : r 3 5 = 2 := L.low 3 5 2 5 (by decide) h25
                have h46 : r 4 6 = 2 := L.low 4 6 4 7 (by decide) h47
                have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
                exact mismatch (L.matchPair 4 5 0 3 5 6 1 4 (by decide)
                  (through h45 h56) (through h04 h15) (through h05 h16) (through h34 h45) (through h35 h46)) h03 h14 (by decide)
            · have h37 : r 3 7 = 5 := L.high 4 7 3 7 (by decide) h47
              have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
              have h45 : r 4 5 = 1 := L.low 4 5 2 5 (by decide) h25
              exact mismatch (L.matchPair 3 5 1 4 5 3 7 4 (by decide)
                rfl (through h13 h57) (through h15 h37) (through h34 h45) (through h45 h34)) h14 h47 (by decide)
          · rcases L.slot 0 2 (by decide) with h02|h02
            · rcases L.slot 3 5 (by decide) with h35|h35
              · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                exact mismatch (L.matchPair 1 3 2 5 5 3 4 1 (by decide)
                  (through h13 h35) (through h12 h45) (through h23 h34) rfl (through h35 h13)) h25 h14 (by decide)
              · rcases L.slot 4 6 (by decide) with h46|h46
                · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                  have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
                  have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                  have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                  have h26 : r 2 6 = 5 := L.high 2 5 2 6 (by decide) h25
                  have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                  exact mismatch (L.matchPair 1 2 3 6 6 5 4 1 (by decide)
                    (through h12 h56) (through h13 h46) (through h23 h45) rfl (through h26 h15)) h36 h14 (by decide)
                · rcases L.slot 4 5 (by decide) with h45|h45
                  · have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                    have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
                    have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                    have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                    have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                    exact mismatch (L.matchPair 3 5 2 4 5 3 6 4 (by decide)
                      rfl (through h23 h56) (through h25 h36) (through h34 h45) (through h45 h34)) h24 h46 (by decide)
                  · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                    have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                    have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                    have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
                    have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
                    have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                    right; right
                    refine ⟨⟨0,by decide,h02,h13⟩,?_⟩
                    intro i hi
                    have h : i ≤ 5 := by omega
                    interval_cases i
                    · exact Or.inl ⟨h01,h12,h02⟩
                    · exact Or.inl ⟨h12,h23,h13⟩
                    · exact Or.inl ⟨h23,h34,h24⟩
                    · exact Or.inr (Or.inl ⟨h34,h45,h35⟩)
                    · exact Or.inr (Or.inr ⟨h45,h56,h46⟩)
                    · exact Or.inl ⟨h56,h67,h57⟩
            · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
              have h26 : r 2 6 = 5 := L.high 2 5 2 6 (by decide) h25
              have h17 : r 1 7 = 7 := L.high 1 5 1 7 (by decide) h15
              have h06 : r 0 6 = 7 := L.high 1 5 0 6 (by decide) h15
              have h27 : r 2 7 = 6 := L.high 2 5 2 7 (by decide) h25
              have h05 : r 0 5 = 6 := L.high 1 5 0 5 (by decide) h15
              exact mismatch (L.matchPair 1 2 5 7 6 5 2 0 (by decide)
                (through h12 h56) (through h15 h26) rfl (through h17 h06) (through h27 h05)) h57 h02 (by decide)
      · rcases L.slot 6 7 (by decide) with h67|h67
        · rcases L.slot 4 6 (by decide) with h46|h46
          · rcases L.slot 1 5 (by decide) with h15|h15
            · have h47 : r 4 7 = 4 := L.high 5 7 4 7 (by decide) h57
              have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
              have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
              have h35 : r 3 5 = 2 := L.low 3 5 1 5 (by decide) h15
              exact mismatch (L.matchPair 4 5 1 3 5 4 7 6 (by decide)
                rfl (through h14 h57) (through h15 h47) (through h34 h56) (through h35 h46)) h13 h67 (by decide)
            · have h16 : r 1 6 = 6 := L.high 1 5 1 6 (by decide) h15
              have h27 : r 2 7 = 6 := L.high 5 7 2 7 (by decide) h57
              have h37 : r 3 7 = 5 := L.high 5 7 3 7 (by decide) h57
              have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
              have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              exact mismatch (L.matchPair 1 6 5 7 7 2 3 1 (by decide)
                (through h16 h27) (through h15 h37) (through h56 h23) rfl (through h67 h12)) h57 h13 (by decide)
          · rcases L.slot 2 5 (by decide) with h25|h25
            · rcases L.slot 5 6 (by decide) with h56|h56
              · have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                have h47 : r 4 7 = 4 := L.high 5 7 4 7 (by decide) h57
                have h45 : r 4 5 = 1 := L.low 4 5 2 5 (by decide) h25
                have h35 : r 3 5 = 2 := L.low 3 5 2 5 (by decide) h25
                exact mismatch (L.matchPair 4 6 3 5 6 4 7 5 (by decide)
                  rfl (through h34 h67) (through h36 h47) (through h45 h56) (through h56 h45)) h35 h57 (by decide)
              · rcases L.slot 0 3 (by decide) with h03|h03
                · have h01 : r 0 1 = 1 := L.low 0 1 0 3 (by decide) h03
                  have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                  have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                  have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                  have h45 : r 4 5 = 1 := L.low 4 5 2 5 (by decide) h25
                  have h02 : r 0 2 = 2 := L.low 0 2 0 3 (by decide) h03
                  have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                  have h35 : r 3 5 = 2 := L.low 3 5 2 5 (by decide) h25
                  right; right
                  refine ⟨⟨0,by decide,h02,h13⟩,?_⟩
                  intro i hi
                  have h : i ≤ 5 := by omega
                  interval_cases i
                  · exact Or.inl ⟨h01,h12,h02⟩
                  · exact Or.inl ⟨h12,h23,h13⟩
                  · exact Or.inl ⟨h23,h34,h24⟩
                  · exact Or.inl ⟨h34,h45,h35⟩
                  · exact Or.inr (Or.inl ⟨h45,h56,h46⟩)
                  · exact Or.inr (Or.inr ⟨h56,h67,h57⟩)
                · rcases L.slot 1 5 (by decide) with h15|h15
                  · rcases L.slot 0 1 (by decide) with h01|h01
                    · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                      have h45 : r 4 5 = 1 := L.low 4 5 2 5 (by decide) h25
                      have h16 : r 1 6 = 6 := L.high 4 6 1 6 (by decide) h46
                      have h05 : r 0 5 = 6 := L.high 0 3 0 5 (by decide) h03
                      have h26 : r 2 6 = 5 := L.high 4 6 2 6 (by decide) h46
                      have h04 : r 0 4 = 5 := L.high 0 3 0 4 (by decide) h03
                      exact mismatch (L.matchPair 1 2 5 6 5 4 1 0 (by decide)
                        (through h12 h45) rfl (through h25 h14) (through h16 h05) (through h26 h04)) h56 h01 (by decide)
                    · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                      have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                      have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                      have h45 : r 4 5 = 1 := L.low 4 5 2 5 (by decide) h25
                      have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                      have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                      have h35 : r 3 5 = 2 := L.low 3 5 2 5 (by decide) h25
                      right; right
                      refine ⟨⟨1,by decide,h13,h24⟩,?_⟩
                      intro i hi
                      have h : i ≤ 5 := by omega
                      interval_cases i
                      · exact Or.inr (Or.inr ⟨h01,h12,h02⟩)
                      · exact Or.inl ⟨h12,h23,h13⟩
                      · exact Or.inl ⟨h23,h34,h24⟩
                      · exact Or.inl ⟨h34,h45,h35⟩
                      · exact Or.inr (Or.inl ⟨h45,h56,h46⟩)
                      · exact Or.inr (Or.inr ⟨h56,h67,h57⟩)
                  · have h04 : r 0 4 = 5 := L.high 0 3 0 4 (by decide) h03
                    have h06 : r 0 6 = 7 := L.high 4 6 0 6 (by decide) h46
                    have h17 : r 1 7 = 7 := L.high 5 7 1 7 (by decide) h57
                    have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                    have h45 : r 4 5 = 1 := L.low 4 5 2 5 (by decide) h25
                    have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                    have h47 : r 4 7 = 4 := L.high 5 7 4 7 (by decide) h57
                    exact mismatch (L.matchPair 4 6 0 3 5 7 1 4 (by decide)
                      (through h46 h57) (through h04 h15) (through h06 h17) (through h34 h45) (through h36 h47)) h03 h14 (by decide)
            · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h15 : r 1 5 = 5 := L.high 2 5 1 5 (by decide) h25
              have h37 : r 3 7 = 5 := L.high 5 7 3 7 (by decide) h57
              have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
              have h27 : r 2 7 = 6 := L.high 5 7 2 7 (by decide) h57
              have h16 : r 1 6 = 6 := L.high 4 6 1 6 (by decide) h46
              exact mismatch (L.matchPair 1 2 5 7 7 6 3 1 (by decide)
                (through h12 h67) (through h15 h37) (through h25 h36) rfl (through h27 h16)) h57 h13 (by decide)
        · rcases L.slot 4 6 (by decide) with h46|h46
          · rcases L.slot 1 5 (by decide) with h15|h15
            · rcases L.slot 0 3 (by decide) with h03|h03
              · have h01 : r 0 1 = 1 := L.low 0 1 0 3 (by decide) h03
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                have h02 : r 0 2 = 2 := L.low 0 2 0 3 (by decide) h03
                have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                have h35 : r 3 5 = 2 := L.low 3 5 1 5 (by decide) h15
                right; right
                refine ⟨⟨0,by decide,h02,h13⟩,?_⟩
                intro i hi
                have h : i ≤ 5 := by omega
                interval_cases i
                · exact Or.inl ⟨h01,h12,h02⟩
                · exact Or.inl ⟨h12,h23,h13⟩
                · exact Or.inl ⟨h23,h34,h24⟩
                · exact Or.inl ⟨h34,h45,h35⟩
                · exact Or.inl ⟨h45,h56,h46⟩
                · exact Or.inr (Or.inl ⟨h56,h67,h57⟩)
              · rcases L.slot 2 6 (by decide) with h26|h26
                · rcases L.slot 1 6 (by decide) with h16|h16
                  · rcases L.slot 0 1 (by decide) with h01|h01
                    · have h47 : r 4 7 = 4 := L.high 5 7 4 7 (by decide) h57
                      have h06 : r 0 6 = 7 := L.high 0 3 0 6 (by decide) h03
                      have h17 : r 1 7 = 7 := L.high 5 7 1 7 (by decide) h57
                      have h36 : r 3 6 = 3 := L.low 3 6 2 6 (by decide) h26
                      have h37 : r 3 7 = 5 := L.high 5 7 3 7 (by decide) h57
                      have h04 : r 0 4 = 5 := L.high 0 3 0 4 (by decide) h03
                      exact mismatch (L.matchPair 0 3 6 7 7 4 1 0 (by decide)
                        (through h03 h47) (through h06 h17) (through h36 h14) rfl (through h37 h04)) h67 h01 (by decide)
                    · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                      have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                      have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                      have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                      have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                      have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                      have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                      have h35 : r 3 5 = 2 := L.low 3 5 1 5 (by decide) h15
                      right; right
                      refine ⟨⟨1,by decide,h13,h24⟩,?_⟩
                      intro i hi
                      have h : i ≤ 5 := by omega
                      interval_cases i
                      · exact Or.inr (Or.inr ⟨h01,h12,h02⟩)
                      · exact Or.inl ⟨h12,h23,h13⟩
                      · exact Or.inl ⟨h23,h34,h24⟩
                      · exact Or.inl ⟨h34,h45,h35⟩
                      · exact Or.inl ⟨h45,h56,h46⟩
                      · exact Or.inr (Or.inl ⟨h56,h67,h57⟩)
                  · have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                    have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                    have h35 : r 3 5 = 2 := L.low 3 5 1 5 (by decide) h15
                    have h37 : r 3 7 = 5 := L.high 5 7 3 7 (by decide) h57
                    exact mismatch (L.matchPair 3 4 1 6 6 5 7 3 (by decide)
                      (through h34 h56) (through h13 h67) (through h14 h57) rfl (through h46 h35)) h16 h37 (by decide)
                · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                  have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                  have h25 : r 2 5 = 3 := L.low 2 5 1 5 (by decide) h15
                  have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                  have h35 : r 3 5 = 2 := L.low 3 5 1 5 (by decide) h15
                  have h16 : r 1 6 = 6 := L.high 2 6 1 6 (by decide) h26
                  have h27 : r 2 7 = 6 := L.high 5 7 2 7 (by decide) h57
                  have h37 : r 3 7 = 5 := L.high 5 7 3 7 (by decide) h57
                  exact mismatch (L.matchPair 1 2 4 6 2 3 5 7 (by decide)
                    (through h12 h23) (through h14 h25) (through h24 h35) (through h16 h27) (through h26 h37)) h46 h57 (by decide)
            · have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
              have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
              have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
              have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
              have h27 : r 2 7 = 6 := L.high 5 7 2 7 (by decide) h57
              have h16 : r 1 6 = 6 := L.high 1 5 1 6 (by decide) h15
              have h37 : r 3 7 = 5 := L.high 5 7 3 7 (by decide) h57
              have h47 : r 4 7 = 4 := L.high 5 7 4 7 (by decide) h57
              exact mismatch (L.matchPair 2 3 4 7 6 5 4 1 (by decide)
                (through h23 h56) (through h24 h46) (through h34 h45) (through h27 h16) (through h37 h15)) h47 h14 (by decide)
          · rcases L.slot 5 6 (by decide) with h56|h56
            · rcases L.slot 2 5 (by decide) with h25|h25
              · have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                have h45 : r 4 5 = 1 := L.low 4 5 2 5 (by decide) h25
                have h47 : r 4 7 = 4 := L.high 5 7 4 7 (by decide) h57
                have h26 : r 2 6 = 5 := L.high 4 6 2 6 (by decide) h46
                exact mismatch (L.matchPair 2 5 4 7 7 5 6 2 (by decide)
                  (through h25 h57) (through h24 h67) (through h45 h56) rfl (through h57 h25)) h47 h26 (by decide)
              · have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                have h27 : r 2 7 = 6 := L.high 5 7 2 7 (by decide) h57
                have h16 : r 1 6 = 6 := L.high 4 6 1 6 (by decide) h46
                have h37 : r 3 7 = 5 := L.high 5 7 3 7 (by decide) h57
                have h15 : r 1 5 = 5 := L.high 2 5 1 5 (by decide) h25
                exact mismatch (L.matchPair 2 3 5 7 6 5 3 1 (by decide)
                  (through h23 h56) (through h25 h36) rfl (through h27 h16) (through h37 h15)) h57 h13 (by decide)
            · rcases L.slot 2 5 (by decide) with h25|h25
              · have h26 : r 2 6 = 5 := L.high 4 6 2 6 (by decide) h46
                have h37 : r 3 7 = 5 := L.high 5 7 3 7 (by decide) h57
                have h35 : r 3 5 = 2 := L.low 3 5 2 5 (by decide) h25
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                exact mismatch (L.matchPair 2 5 6 7 7 5 3 2 (by decide)
                  (through h25 h57) (through h26 h37) (through h56 h35) rfl (through h57 h25)) h67 h23 (by decide)
              · rcases L.slot 4 5 (by decide) with h45|h45
                · have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                  have h47 : r 4 7 = 4 := L.high 5 7 4 7 (by decide) h57
                  have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                  have h16 : r 1 6 = 6 := L.high 4 6 1 6 (by decide) h46
                  have h27 : r 2 7 = 6 := L.high 5 7 2 7 (by decide) h57
                  have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                  exact mismatch (L.matchPair 3 6 1 4 4 7 2 5 (by decide)
                    (through h36 h47) (through h13 h24) (through h16 h27) (through h34 h45) (through h46 h57)) h14 h25 (by decide)
                · have h35 : r 3 5 = 3 := L.high 4 5 3 5 (by decide) h45
                  have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                  have h47 : r 4 7 = 4 := L.high 5 7 4 7 (by decide) h57
                  have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                  exact mismatch (L.matchPair 3 5 6 7 7 5 4 3 (by decide)
                    (through h35 h57) (through h36 h47) (through h56 h45) rfl (through h57 h35)) h67 h34 (by decide)
    · rcases L.slot 0 2 (by decide) with h02|h02
      · rcases L.slot 4 6 (by decide) with h46|h46
        · rcases L.slot 2 5 (by decide) with h25|h25
          · have h35 : r 3 5 = 2 := L.low 3 5 2 5 (by decide) h25
            have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
            have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
            have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
            have h34 : r 3 4 = 1 := L.low 3 4 2 5 (by decide) h25
            exact mismatch (L.matchPair 1 3 2 5 5 3 4 1 (by decide)
              (through h13 h35) (through h12 h45) (through h23 h34) rfl (through h35 h13)) h25 h14 (by decide)
          · rcases L.slot 5 7 (by decide) with h57|h57
            · rcases L.slot 3 6 (by decide) with h36|h36
              · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                have h26 : r 2 6 = 5 := L.high 2 5 2 6 (by decide) h25
                have h15 : r 1 5 = 5 := L.high 1 4 1 5 (by decide) h14
                exact mismatch (L.matchPair 1 2 3 6 6 5 4 1 (by decide)
                  (through h12 h56) (through h13 h46) (through h23 h45) rfl (through h26 h15)) h36 h14 (by decide)
              · rcases L.slot 0 3 (by decide) with h03|h03
                · rcases L.slot 4 7 (by decide) with h47|h47
                  · rcases L.slot 2 4 (by decide) with h24|h24
                    · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                      have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
                      have h16 : r 1 6 = 6 := L.high 1 4 1 6 (by decide) h14
                      have h27 : r 2 7 = 6 := L.high 2 5 2 7 (by decide) h25
                      exact mismatch (L.matchPair 2 6 1 4 6 2 7 4 (by decide)
                        rfl (through h12 h67) (through h16 h27) (through h24 h46) (through h46 h24)) h14 h47 (by decide)
                    · rcases L.slot 3 4 (by decide) with h34|h34
                      · have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                        have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                        have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                        exact mismatch (L.matchPair 3 5 2 4 5 3 6 4 (by decide)
                          rfl (through h23 h56) (through h25 h36) (through h34 h45) (through h45 h34)) h24 h46 (by decide)
                      · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                        have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                        have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                        have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                        have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                        have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
                        have h35 : r 3 5 = 3 := L.high 3 4 3 5 (by decide) h34
                        right; right
                        refine ⟨⟨0,by decide,h02,h13⟩,?_⟩
                        intro i hi
                        have h : i ≤ 5 := by omega
                        interval_cases i
                        · exact Or.inl ⟨h01,h12,h02⟩
                        · exact Or.inl ⟨h12,h23,h13⟩
                        · exact Or.inr (Or.inl ⟨h23,h34,h24⟩)
                        · exact Or.inr (Or.inr ⟨h34,h45,h35⟩)
                        · exact Or.inl ⟨h45,h56,h46⟩
                        · exact Or.inl ⟨h56,h67,h57⟩
                  · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                    have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
                    have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
                    have h37 : r 3 7 = 5 := L.high 3 6 3 7 (by decide) h36
                    have h17 : r 1 7 = 7 := L.high 1 4 1 7 (by decide) h14
                    have h06 : r 0 6 = 7 := L.high 1 4 0 6 (by decide) h14
                    exact mismatch (L.matchPair 0 1 4 7 7 6 3 0 (by decide)
                      (through h01 h67) (through h04 h37) (through h14 h36) rfl (through h17 h06)) h47 h03 (by decide)
                · rcases L.slot 4 7 (by decide) with h47|h47
                  · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                    have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
                    have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
                    have h37 : r 3 7 = 5 := L.high 3 6 3 7 (by decide) h36
                    have h17 : r 1 7 = 7 := L.high 1 4 1 7 (by decide) h14
                    have h06 : r 0 6 = 7 := L.high 1 4 0 6 (by decide) h14
                    exact mismatch (L.matchPair 0 1 4 7 7 6 3 0 (by decide)
                      (through h01 h67) (through h04 h37) (through h14 h36) rfl (through h17 h06)) h47 h03 (by decide)
                  · rcases L.slot 2 4 (by decide) with h24|h24
                    · rcases L.slot 3 5 (by decide) with h35|h35
                      · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                        have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                        have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                        have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                        have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                        have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                        have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
                        right; right
                        refine ⟨⟨0,by decide,h02,h13⟩,?_⟩
                        intro i hi
                        have h : i ≤ 5 := by omega
                        interval_cases i
                        · exact Or.inl ⟨h01,h12,h02⟩
                        · exact Or.inl ⟨h12,h23,h13⟩
                        · exact Or.inl ⟨h23,h34,h24⟩
                        · exact Or.inl ⟨h34,h45,h35⟩
                        · exact Or.inl ⟨h45,h56,h46⟩
                        · exact Or.inl ⟨h56,h67,h57⟩
                      · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                        have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                        have h16 : r 1 6 = 6 := L.high 1 4 1 6 (by decide) h14
                        have h05 : r 0 5 = 6 := L.high 1 4 0 5 (by decide) h14
                        exact mismatch (L.matchPair 0 6 1 3 6 0 5 3 (by decide)
                          rfl (through h01 h56) (through h16 h05) (through h03 h36) (through h36 h03)) h13 h35 (by decide)
                    · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                      have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
                      have h27 : r 2 7 = 6 := L.high 2 5 2 7 (by decide) h25
                      have h16 : r 1 6 = 6 := L.high 1 4 1 6 (by decide) h14
                      exact mismatch (L.matchPair 1 7 2 4 7 1 6 4 (by decide)
                        rfl (through h12 h67) (through h27 h16) (through h14 h47) (through h47 h14)) h24 h46 (by decide)
            · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
              have h15 : r 1 5 = 5 := L.high 1 4 1 5 (by decide) h14
              have h26 : r 2 6 = 5 := L.high 2 5 2 6 (by decide) h25
              have h17 : r 1 7 = 7 := L.high 1 4 1 7 (by decide) h14
              have h06 : r 0 6 = 7 := L.high 1 4 0 6 (by decide) h14
              have h27 : r 2 7 = 6 := L.high 2 5 2 7 (by decide) h25
              have h05 : r 0 5 = 6 := L.high 1 4 0 5 (by decide) h14
              exact mismatch (L.matchPair 1 2 5 7 6 5 2 0 (by decide)
                (through h12 h56) (through h15 h26) rfl (through h17 h06) (through h27 h05)) h57 h02 (by decide)
        · rcases L.slot 0 3 (by decide) with h03|h03
          · rcases L.slot 2 4 (by decide) with h24|h24
            · have h16 : r 1 6 = 6 := L.high 1 4 1 6 (by decide) h14
              have h27 : r 2 7 = 6 := L.high 4 6 2 7 (by decide) h46
              have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
              have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h06 : r 0 6 = 7 := L.high 1 4 0 6 (by decide) h14
              have h17 : r 1 7 = 7 := L.high 1 4 1 7 (by decide) h14
              have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
              have h47 : r 4 7 = 4 := L.high 4 6 4 7 (by decide) h46
              exact mismatch (L.matchPair 1 6 0 3 2 7 1 4 (by decide)
                (through h16 h27) (through h01 h12) (through h06 h17) (through h13 h24) (through h36 h47)) h03 h14 (by decide)
            · rcases L.slot 3 4 (by decide) with h34|h34
              · have h26 : r 2 6 = 5 := L.high 4 6 2 6 (by decide) h46
                have h37 : r 3 7 = 5 := L.high 4 6 3 7 (by decide) h46
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h16 : r 1 6 = 6 := L.high 1 4 1 6 (by decide) h14
                have h27 : r 2 7 = 6 := L.high 4 6 2 7 (by decide) h46
                have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                have h47 : r 4 7 = 4 := L.high 4 6 4 7 (by decide) h46
                exact mismatch (L.matchPair 2 6 1 3 3 7 2 4 (by decide)
                  (through h26 h37) (through h12 h23) (through h16 h27) (through h23 h34) (through h36 h47)) h13 h24 (by decide)
              · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h05 : r 0 5 = 6 := L.high 1 4 0 5 (by decide) h14
                have h27 : r 2 7 = 6 := L.high 4 6 2 7 (by decide) h46
                have h15 : r 1 5 = 5 := L.high 1 4 1 5 (by decide) h14
                have h37 : r 3 7 = 5 := L.high 4 6 3 7 (by decide) h46
                have h35 : r 3 5 = 3 := L.high 3 4 3 5 (by decide) h34
                have h47 : r 4 7 = 4 := L.high 4 6 4 7 (by decide) h46
                exact mismatch (L.matchPair 0 1 3 5 2 3 4 7 (by decide)
                  (through h01 h23) (through h03 h24) (through h13 h34) (through h05 h27) (through h15 h37)) h35 h47 (by decide)
          · have h47 : r 4 7 = 4 := L.high 4 6 4 7 (by decide) h46
            have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
            have h37 : r 3 7 = 5 := L.high 4 6 3 7 (by decide) h46
            have h06 : r 0 6 = 7 := L.high 1 4 0 6 (by decide) h14
            have h17 : r 1 7 = 7 := L.high 1 4 1 7 (by decide) h14
            have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
            exact mismatch (L.matchPair 0 3 4 6 7 4 3 1 (by decide)
              (through h03 h47) (through h04 h37) rfl (through h06 h17) (through h36 h14)) h46 h13 (by decide)
      · rcases L.slot 4 6 (by decide) with h46|h46
        · rcases L.slot 2 5 (by decide) with h25|h25
          · have h35 : r 3 5 = 2 := L.low 3 5 2 5 (by decide) h25
            have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
            have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
            have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
            have h34 : r 3 4 = 1 := L.low 3 4 2 5 (by decide) h25
            exact mismatch (L.matchPair 1 3 2 5 5 3 4 1 (by decide)
              (through h13 h35) (through h12 h45) (through h23 h34) rfl (through h35 h13)) h25 h14 (by decide)
          · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
            have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
            have h16 : r 1 6 = 6 := L.high 1 4 1 6 (by decide) h14
            have h05 : r 0 5 = 6 := L.high 1 4 0 5 (by decide) h14
            have h26 : r 2 6 = 5 := L.high 2 5 2 6 (by decide) h25
            have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
            exact mismatch (L.matchPair 1 2 4 6 5 4 2 0 (by decide)
              (through h12 h45) (through h14 h25) rfl (through h16 h05) (through h26 h04)) h46 h02 (by decide)
        · have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
          have h47 : r 4 7 = 4 := L.high 4 6 4 7 (by decide) h46
          have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
          have h37 : r 3 7 = 5 := L.high 4 6 3 7 (by decide) h46
          have h06 : r 0 6 = 7 := L.high 1 4 0 6 (by decide) h14
          have h17 : r 1 7 = 7 := L.high 1 4 1 7 (by decide) h14
          have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
          exact mismatch (L.matchPair 0 3 4 6 7 4 3 1 (by decide)
            (through h03 h47) (through h04 h37) rfl (through h06 h17) (through h36 h14)) h46 h13 (by decide)
  · rcases L.slot 3 5 (by decide) with h35|h35
    · rcases L.slot 2 4 (by decide) with h24|h24
      · rcases L.slot 5 7 (by decide) with h57|h57
        · rcases L.slot 4 7 (by decide) with h47|h47
          · rcases L.slot 3 7 (by decide) with h37|h37
            · rcases L.slot 2 6 (by decide) with h26|h26
              · rcases L.slot 2 7 (by decide) with h27|h27
                · rcases L.slot 0 1 (by decide) with h01|h01
                  · rcases L.slot 1 2 (by decide) with h12|h12
                    · have h36 : r 3 6 = 3 := L.low 3 6 3 7 (by decide) h37
                      have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                      have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                      have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
                      have h46 : r 4 6 = 2 := L.low 4 6 4 7 (by decide) h47
                      exact mismatch (L.matchPair 1 3 4 6 6 3 2 1 (by decide)
                        (through h13 h36) (through h14 h26) (through h34 h23) rfl (through h36 h13)) h46 h12 (by decide)
                    · have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
                      have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                      have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                      have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
                      have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
                      have h02 : r 0 2 = 3 := L.high 1 2 0 2 (by decide) h12
                      have h46 : r 4 6 = 2 := L.low 4 6 4 7 (by decide) h47
                      right; right
                      refine ⟨⟨2,by decide,h24,h35⟩,?_⟩
                      intro i hi
                      have h : i ≤ 5 := by omega
                      interval_cases i
                      · exact Or.inr (Or.inl ⟨h01,h12,h02⟩)
                      · exact Or.inr (Or.inr ⟨h12,h23,h13⟩)
                      · exact Or.inl ⟨h23,h34,h24⟩
                      · exact Or.inl ⟨h34,h45,h35⟩
                      · exact Or.inl ⟨h45,h56,h46⟩
                      · exact Or.inl ⟨h56,h67,h57⟩
                  · have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                    have h36 : r 3 6 = 3 := L.low 3 6 3 7 (by decide) h37
                    have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                    have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                    have h25 : r 2 5 = 3 := L.low 2 5 2 6 (by decide) h26
                    have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                    have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
                    exact mismatch (L.matchPair 0 2 5 6 6 3 1 0 (by decide)
                      (through h02 h36) (through h05 h16) (through h25 h13) rfl (through h26 h03)) h56 h01 (by decide)
                · have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                  have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                  have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
                  have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                  exact mismatch (L.matchPair 3 4 1 5 4 3 7 2 (by decide)
                    rfl (through h13 h47) (through h14 h37) (through h35 h24) (through h45 h23)) h15 h27 (by decide)
              · have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
                have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
                have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                have h27 : r 2 7 = 6 := L.high 2 6 2 7 (by decide) h26
                have h46 : r 4 6 = 2 := L.low 4 6 4 7 (by decide) h47
                have h36 : r 3 6 = 3 := L.low 3 6 3 7 (by decide) h37
                exact mismatch (L.matchPair 5 6 1 3 6 7 2 4 (by decide)
                  (through h56 h67) (through h15 h26) (through h16 h27) (through h35 h46) (through h36 h47)) h13 h24 (by decide)
            · have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
              have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
              have h27 : r 2 7 = 6 := L.high 3 7 2 7 (by decide) h37
              have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
              have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
              have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              exact mismatch (L.matchPair 2 3 4 7 5 4 3 0 (by decide)
                (through h23 h45) (through h24 h35) rfl (through h27 h05) (through h37 h04)) h47 h03 (by decide)
          · have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
            have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
            have h37 : r 3 7 = 5 := L.high 4 7 3 7 (by decide) h47
            have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
            have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
            exact mismatch (L.matchPair 1 4 5 7 7 4 3 1 (by decide)
              (through h14 h47) (through h15 h37) (through h45 h34) rfl (through h47 h14)) h57 h13 (by decide)
        · rcases L.slot 6 7 (by decide) with h67|h67
          · rcases L.slot 4 6 (by decide) with h46|h46
            · have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
              have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
              have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
              have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
              have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
              have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
              have h06 : r 0 6 = 7 := L.high 1 3 0 6 (by decide) h13
              have h17 : r 1 7 = 7 := L.high 1 3 1 7 (by decide) h13
              exact mismatch (L.matchPair 0 5 4 6 1 6 5 7 (by decide)
                (through h05 h16) (through h04 h15) (through h45 h56) (through h06 h17) (through h56 h67)) h46 h57 (by decide)
            · rcases L.slot 5 6 (by decide) with h56|h56
              · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                exact mismatch (L.matchPair 0 4 3 5 1 5 4 6 (by decide)
                  (through h04 h15) (through h03 h14) (through h34 h45) (through h05 h16) (through h45 h56)) h35 h46 (by decide)
              · rcases L.slot 2 5 (by decide) with h25|h25
                · rcases L.slot 0 1 (by decide) with h01|h01
                  · rcases L.slot 1 2 (by decide) with h12|h12
                    · have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                      have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                      have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                      have h26 : r 2 6 = 5 := L.high 4 6 2 6 (by decide) h46
                      have h06 : r 0 6 = 7 := L.high 1 3 0 6 (by decide) h13
                      have h17 : r 1 7 = 7 := L.high 1 3 1 7 (by decide) h13
                      have h27 : r 2 7 = 6 := L.high 5 7 2 7 (by decide) h57
                      exact mismatch (L.matchPair 0 1 5 6 1 2 6 7 (by decide)
                        (through h01 h12) (through h05 h16) (through h15 h26) (through h06 h17) (through h16 h27)) h56 h67 (by decide)
                    · have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
                      have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                      have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                      have h02 : r 0 2 = 3 := L.high 1 2 0 2 (by decide) h12
                      right; right
                      refine ⟨⟨2,by decide,h24,h35⟩,?_⟩
                      intro i hi
                      have h : i ≤ 5 := by omega
                      interval_cases i
                      · exact Or.inr (Or.inl ⟨h01,h12,h02⟩)
                      · exact Or.inr (Or.inr ⟨h12,h23,h13⟩)
                      · exact Or.inl ⟨h23,h34,h24⟩
                      · exact Or.inl ⟨h34,h45,h35⟩
                      · exact Or.inr (Or.inl ⟨h45,h56,h46⟩)
                      · exact Or.inr (Or.inr ⟨h56,h67,h57⟩)
                  · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                    have h47 : r 4 7 = 4 := L.high 5 7 4 7 (by decide) h57
                    have h06 : r 0 6 = 7 := L.high 1 3 0 6 (by decide) h13
                    have h17 : r 1 7 = 7 := L.high 1 3 1 7 (by decide) h13
                    have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                    have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                    have h37 : r 3 7 = 5 := L.high 5 7 3 7 (by decide) h57
                    have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                    exact mismatch (L.matchPair 0 3 6 7 7 4 1 0 (by decide)
                      (through h03 h47) (through h06 h17) (through h36 h14) rfl (through h37 h04)) h67 h01 (by decide)
                · have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                  have h37 : r 3 7 = 5 := L.high 5 7 3 7 (by decide) h57
                  have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                  have h27 : r 2 7 = 6 := L.high 5 7 2 7 (by decide) h57
                  have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                  have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
                  exact mismatch (L.matchPair 1 3 5 6 7 5 3 2 (by decide)
                    (through h13 h57) (through h15 h37) rfl (through h16 h27) (through h36 h25)) h56 h23 (by decide)
          · rcases L.slot 4 6 (by decide) with h46|h46
            · rcases L.slot 0 1 (by decide) with h01|h01
              · rcases L.slot 1 2 (by decide) with h12|h12
                · have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                  have h27 : r 2 7 = 6 := L.high 5 7 2 7 (by decide) h57
                  have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                  have h37 : r 3 7 = 5 := L.high 5 7 3 7 (by decide) h57
                  have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                  have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
                  have h06 : r 0 6 = 7 := L.high 1 3 0 6 (by decide) h13
                  have h17 : r 1 7 = 7 := L.high 1 3 1 7 (by decide) h13
                  have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                  exact mismatch (L.matchPair 0 5 4 6 7 2 3 1 (by decide)
                    (through h05 h27) (through h04 h37) (through h45 h23) (through h06 h17) (through h56 h12)) h46 h13 (by decide)
                · have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
                  have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                  have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                  have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                  have h02 : r 0 2 = 3 := L.high 1 2 0 2 (by decide) h12
                  right; right
                  refine ⟨⟨2,by decide,h24,h35⟩,?_⟩
                  intro i hi
                  have h : i ≤ 5 := by omega
                  interval_cases i
                  · exact Or.inr (Or.inl ⟨h01,h12,h02⟩)
                  · exact Or.inr (Or.inr ⟨h12,h23,h13⟩)
                  · exact Or.inl ⟨h23,h34,h24⟩
                  · exact Or.inl ⟨h34,h45,h35⟩
                  · exact Or.inl ⟨h45,h56,h46⟩
                  · exact Or.inr (Or.inl ⟨h56,h67,h57⟩)
              · have h17 : r 1 7 = 7 := L.high 1 3 1 7 (by decide) h13
                have h06 : r 0 6 = 7 := L.high 1 3 0 6 (by decide) h13
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h47 : r 4 7 = 4 := L.high 5 7 4 7 (by decide) h57
                have h37 : r 3 7 = 5 := L.high 5 7 3 7 (by decide) h57
                have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                exact mismatch (L.matchPair 0 7 1 3 7 0 6 4 (by decide)
                  rfl (through h01 h67) (through h17 h06) (through h03 h47) (through h37 h04)) h13 h46 (by decide)
            · rcases L.slot 5 6 (by decide) with h56|h56
              · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                exact mismatch (L.matchPair 0 4 3 5 1 5 4 6 (by decide)
                  (through h04 h15) (through h03 h14) (through h34 h45) (through h05 h16) (through h45 h56)) h35 h46 (by decide)
              · have h06 : r 0 6 = 7 := L.high 1 3 0 6 (by decide) h13
                have h17 : r 1 7 = 7 := L.high 1 3 1 7 (by decide) h13
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                have h47 : r 4 7 = 4 := L.high 5 7 4 7 (by decide) h57
                have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                exact mismatch (L.matchPair 0 6 3 5 1 7 4 6 (by decide)
                  (through h06 h17) (through h03 h14) (through h36 h47) (through h05 h16) (through h56 h67)) h35 h46 (by decide)
      · rcases L.slot 2 3 (by decide) with h23|h23
        · rcases L.slot 1 2 (by decide) with h12|h12
          · have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
            have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
            have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
            have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
            exact mismatch (L.matchPair 2 4 1 3 4 2 5 3 (by decide)
              rfl (through h12 h45) (through h14 h25) (through h23 h34) (through h34 h23)) h13 h35 (by decide)
          · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
            have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
            have h02 : r 0 2 = 3 := L.high 1 2 0 2 (by decide) h12
            have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
            have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
            have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
            have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
            exact mismatch (L.matchPair 0 3 2 4 1 4 3 5 (by decide)
              (through h03 h14) (through h02 h13) (through h23 h34) (through h04 h15) (through h34 h45)) h24 h35 (by decide)
        · rcases L.slot 5 7 (by decide) with h57|h57
          · rcases L.slot 3 6 (by decide) with h36|h36
            · rcases L.slot 0 1 (by decide) with h01|h01
              · rcases L.slot 0 2 (by decide) with h02|h02
                · have h12 : r 1 2 = 1 := L.low 1 2 0 2 (by decide) h02
                  have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                  have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                  have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
                  have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
                  have h46 : r 4 6 = 2 := L.low 4 6 3 6 (by decide) h36
                  right; right
                  refine ⟨⟨3,by decide,h35,h46⟩,?_⟩
                  intro i hi
                  have h : i ≤ 5 := by omega
                  interval_cases i
                  · exact Or.inl ⟨h01,h12,h02⟩
                  · exact Or.inr (Or.inl ⟨h12,h23,h13⟩)
                  · exact Or.inr (Or.inr ⟨h23,h34,h24⟩)
                  · exact Or.inl ⟨h34,h45,h35⟩
                  · exact Or.inl ⟨h45,h56,h46⟩
                  · exact Or.inl ⟨h56,h67,h57⟩
                · have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
                  have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                  have h27 : r 2 7 = 6 := L.high 2 4 2 7 (by decide) h24
                  have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                  have h26 : r 2 6 = 5 := L.high 2 4 2 6 (by decide) h24
                  have h17 : r 1 7 = 7 := L.high 1 3 1 7 (by decide) h13
                  have h06 : r 0 6 = 7 := L.high 1 3 0 6 (by decide) h13
                  exact mismatch (L.matchPair 0 1 5 7 7 6 2 0 (by decide)
                    (through h01 h67) (through h05 h27) (through h15 h26) rfl (through h17 h06)) h57 h02 (by decide)
              · have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                have h26 : r 2 6 = 5 := L.high 2 4 2 6 (by decide) h24
                have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                exact mismatch (L.matchPair 3 4 0 2 5 6 2 3 (by decide)
                  (through h34 h56) (through h03 h25) (through h04 h26) (through h23 h35) (through h24 h36)) h02 h23 (by decide)
            · have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
              have h67 : r 6 7 = 1 := L.low 6 7 5 7 (by decide) h57
              have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
              have h37 : r 3 7 = 5 := L.high 3 6 3 7 (by decide) h36
              have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
              have h56 : r 5 6 = 1 := L.low 5 6 5 7 (by decide) h57
              exact mismatch (L.matchPair 4 5 1 3 6 7 3 5 (by decide)
                (through h45 h67) (through h14 h36) (through h15 h37) (through h34 h56) (through h35 h57)) h13 h35 (by decide)
          · rcases L.slot 0 1 (by decide) with h01|h01
            · rcases L.slot 1 2 (by decide) with h12|h12
              · rcases L.slot 4 6 (by decide) with h46|h46
                · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                  have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                  have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                  have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                  have h06 : r 0 6 = 7 := L.high 1 3 0 6 (by decide) h13
                  have h17 : r 1 7 = 7 := L.high 1 3 1 7 (by decide) h13
                  have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                  have h27 : r 2 7 = 6 := L.high 2 4 2 7 (by decide) h24
                  exact mismatch (L.matchPair 0 1 4 6 1 2 5 7 (by decide)
                    (through h01 h12) (through h04 h15) (through h14 h25) (through h06 h17) (through h16 h27)) h46 h57 (by decide)
                · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                  have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                  have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                  have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                  have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                  have h26 : r 2 6 = 5 := L.high 2 4 2 6 (by decide) h24
                  exact mismatch (L.matchPair 0 1 3 5 1 2 4 6 (by decide)
                    (through h01 h12) (through h03 h14) (through h13 h24) (through h05 h16) (through h15 h26)) h35 h46 (by decide)
              · have h02 : r 0 2 = 3 := L.high 1 2 0 2 (by decide) h12
                have h27 : r 2 7 = 6 := L.high 2 4 2 7 (by decide) h24
                have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                have h37 : r 3 7 = 5 := L.high 5 7 3 7 (by decide) h57
                have h47 : r 4 7 = 4 := L.high 5 7 4 7 (by decide) h57
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                exact mismatch (L.matchPair 0 7 2 4 7 0 5 3 (by decide)
                  rfl (through h02 h57) (through h27 h05) (through h04 h37) (through h47 h03)) h24 h35 (by decide)
            · have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
              have h27 : r 2 7 = 6 := L.high 2 4 2 7 (by decide) h24
              have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
              have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
              have h37 : r 3 7 = 5 := L.high 5 7 3 7 (by decide) h57
              have h47 : r 4 7 = 4 := L.high 5 7 4 7 (by decide) h57
              have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              exact mismatch (L.matchPair 0 7 2 4 7 0 5 3 (by decide)
                rfl (through h02 h57) (through h27 h05) (through h04 h37) (through h47 h03)) h24 h35 (by decide)
    · rcases L.slot 0 1 (by decide) with h01|h01
      · rcases L.slot 6 7 (by decide) with h67|h67
        · rcases L.slot 4 6 (by decide) with h46|h46
          · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
            have h37 : r 3 7 = 5 := L.high 3 5 3 7 (by decide) h35
            have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
            have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
            have h06 : r 0 6 = 7 := L.high 1 3 0 6 (by decide) h13
            have h17 : r 1 7 = 7 := L.high 1 3 1 7 (by decide) h13
            exact mismatch (L.matchPair 0 1 4 6 7 6 3 1 (by decide)
              (through h01 h67) (through h04 h37) (through h14 h36) (through h06 h17) rfl) h46 h13 (by decide)
          · rcases L.slot 5 6 (by decide) with h56|h56
            · rcases L.slot 1 2 (by decide) with h12|h12
              · rcases L.slot 4 5 (by decide) with h45|h45
                · rcases L.slot 0 2 (by decide) with h02|h02
                  · have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                    have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                    have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                    have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                    have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                    have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                    exact mismatch (L.matchPair 1 2 4 6 5 4 2 0 (by decide)
                      (through h12 h45) (through h14 h25) rfl (through h16 h05) (through h26 h04)) h46 h02 (by decide)
                  · rcases L.slot 5 7 (by decide) with h57|h57
                    · have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                      have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                      have h17 : r 1 7 = 7 := L.high 1 3 1 7 (by decide) h13
                      have h06 : r 0 6 = 7 := L.high 1 3 0 6 (by decide) h13
                      have h27 : r 2 7 = 6 := L.high 3 5 2 7 (by decide) h35
                      have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                      exact mismatch (L.matchPair 1 2 5 7 6 5 2 0 (by decide)
                        (through h12 h56) (through h15 h26) rfl (through h17 h06) (through h27 h05)) h57 h02 (by decide)
                    · rcases L.slot 2 3 (by decide) with h23|h23
                      · rcases L.slot 3 4 (by decide) with h34|h34
                        · rcases L.slot 2 4 (by decide) with h24|h24
                          · have h27 : r 2 7 = 6 := L.high 3 5 2 7 (by decide) h35
                            have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                            have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                            have h47 : r 4 7 = 4 := L.high 4 6 4 7 (by decide) h46
                            exact mismatch (L.matchPair 1 7 2 4 7 1 6 4 (by decide)
                              rfl (through h12 h67) (through h27 h16) (through h14 h47) (through h47 h14)) h24 h46 (by decide)
                          · left
                            constructor
                            · intro i hi
                              have h : i ≤ 6 := by omega
                              interval_cases i
                              · exact h01
                              · exact h12
                              · exact h23
                              · exact h34
                              · exact h45
                              · exact h56
                              · exact h67
                            intro i hi
                            have h : i ≤ 5 := by omega
                            interval_cases i
                            · exact h02
                            · exact h13
                            · exact h24
                            · exact h35
                            · exact h46
                            · exact h57
                        · have h06 : r 0 6 = 7 := L.high 1 3 0 6 (by decide) h13
                          have h17 : r 1 7 = 7 := L.high 1 3 1 7 (by decide) h13
                          have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                          have h37 : r 3 7 = 5 := L.high 3 5 3 7 (by decide) h35
                          have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                          have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                          have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                          have h47 : r 4 7 = 4 := L.high 4 6 4 7 (by decide) h46
                          exact mismatch (L.matchPair 0 6 2 3 1 7 3 4 (by decide)
                            (through h06 h17) (through h02 h13) (through h26 h37) (through h03 h14) (through h36 h47)) h23 h34 (by decide)
                      · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                        have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                        have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                        have h27 : r 2 7 = 6 := L.high 3 5 2 7 (by decide) h35
                        have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                        have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                        have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                        have h37 : r 3 7 = 5 := L.high 3 5 3 7 (by decide) h35
                        exact mismatch (L.matchPair 4 5 0 1 6 7 2 3 (by decide)
                          (through h45 h67) (through h04 h26) (through h05 h27) (through h14 h36) (through h15 h37)) h01 h23 (by decide)
                · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                  have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                  have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                  have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                  have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                  have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                  exact mismatch (L.matchPair 0 1 4 5 6 5 2 1 (by decide)
                    (through h01 h56) (through h04 h26) (through h14 h25) (through h05 h16) rfl) h45 h12 (by decide)
              · have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                have h06 : r 0 6 = 7 := L.high 1 3 0 6 (by decide) h13
                have h17 : r 1 7 = 7 := L.high 1 3 1 7 (by decide) h13
                have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                have h27 : r 2 7 = 6 := L.high 3 5 2 7 (by decide) h35
                exact mismatch (L.matchPair 5 6 0 1 6 7 1 2 (by decide)
                  (through h56 h67) (through h05 h16) (through h06 h17) (through h15 h26) (through h16 h27)) h01 h12 (by decide)
            · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
              have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
              have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
              exact mismatch (L.matchPair 0 3 5 6 6 3 1 0 (by decide)
                (through h03 h36) (through h05 h16) (through h35 h13) rfl (through h36 h03)) h56 h01 (by decide)
        · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
          have h47 : r 4 7 = 4 := L.high 6 7 4 7 (by decide) h67
          have h06 : r 0 6 = 7 := L.high 1 3 0 6 (by decide) h13
          have h17 : r 1 7 = 7 := L.high 1 3 1 7 (by decide) h13
          have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
          have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
          have h37 : r 3 7 = 5 := L.high 3 5 3 7 (by decide) h35
          have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
          exact mismatch (L.matchPair 0 3 6 7 7 4 1 0 (by decide)
            (through h03 h47) (through h06 h17) (through h36 h14) rfl (through h37 h04)) h67 h01 (by decide)
      · rcases L.slot 5 6 (by decide) with h56|h56
        · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
          have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
          have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
          have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
          exact mismatch (L.matchPair 0 3 5 6 6 3 1 0 (by decide)
            (through h03 h36) (through h05 h16) (through h35 h13) rfl (through h36 h03)) h56 h01 (by decide)
        · rcases L.slot 1 2 (by decide) with h12|h12
          · have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
            have h57 : r 5 7 = 3 := L.high 5 6 5 7 (by decide) h56
            have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
            have h27 : r 2 7 = 6 := L.high 3 5 2 7 (by decide) h35
            have h06 : r 0 6 = 7 := L.high 1 3 0 6 (by decide) h13
            have h17 : r 1 7 = 7 := L.high 1 3 1 7 (by decide) h13
            have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
            have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
            exact mismatch (L.matchPair 0 2 5 6 7 5 2 1 (by decide)
              (through h02 h57) (through h05 h27) rfl (through h06 h17) (through h26 h15)) h56 h12 (by decide)
          · rcases L.slot 4 5 (by decide) with h45|h45
            · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
              have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
              have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
              have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
              have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
              exact mismatch (L.matchPair 0 1 4 5 6 5 2 1 (by decide)
                (through h01 h56) (through h04 h26) (through h14 h25) (through h05 h16) rfl) h45 h12 (by decide)
            · rcases L.slot 6 7 (by decide) with h67|h67
              · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h47 : r 4 7 = 4 := L.high 5 6 4 7 (by decide) h56
                have h06 : r 0 6 = 7 := L.high 1 3 0 6 (by decide) h13
                have h17 : r 1 7 = 7 := L.high 1 3 1 7 (by decide) h13
                have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                have h37 : r 3 7 = 5 := L.high 3 5 3 7 (by decide) h35
                have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                exact mismatch (L.matchPair 0 3 6 7 7 4 1 0 (by decide)
                  (through h03 h47) (through h06 h17) (through h36 h14) rfl (through h37 h04)) h67 h01 (by decide)
              · rcases L.slot 2 3 (by decide) with h23|h23
                · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                  have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                  have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                  have h27 : r 2 7 = 6 := L.high 3 5 2 7 (by decide) h35
                  have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                  have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                  have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                  have h37 : r 3 7 = 5 := L.high 3 5 3 7 (by decide) h35
                  exact mismatch (L.matchPair 4 5 0 1 6 7 2 3 (by decide)
                    (through h45 h67) (through h04 h26) (through h05 h27) (through h14 h36) (through h15 h37)) h01 h23 (by decide)
                · rcases L.slot 3 4 (by decide) with h34|h34
                  · have h06 : r 0 6 = 7 := L.high 1 3 0 6 (by decide) h13
                    have h17 : r 1 7 = 7 := L.high 1 3 1 7 (by decide) h13
                    have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                    have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                    have h37 : r 3 7 = 5 := L.high 3 5 3 7 (by decide) h35
                    have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                    have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                    have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                    have h47 : r 4 7 = 4 := L.high 5 6 4 7 (by decide) h56
                    exact mismatch (L.matchPair 0 6 2 3 1 7 3 4 (by decide)
                      (through h06 h17) (through h02 h13) (through h26 h37) (through h03 h14) (through h36 h47)) h23 h34 (by decide)
                  · have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                    have h24 : r 2 4 = 3 := L.high 2 3 2 4 (by decide) h23
                    have h46 : r 4 6 = 3 := L.high 5 6 4 6 (by decide) h56
                    have h57 : r 5 7 = 3 := L.high 5 6 5 7 (by decide) h56
                    right; left
                    constructor
                    · intro i hi
                      have h : i ≤ 6 := by omega
                      interval_cases i
                      · exact h01
                      · exact h12
                      · exact h23
                      · exact h34
                      · exact h45
                      · exact h56
                      · exact h67
                    intro i hi
                    have h : i ≤ 5 := by omega
                    interval_cases i
                    · exact h02
                    · exact h13
                    · exact h24
                    · exact h35
                    · exact h46
                    · exact h57
end

section
variable {X : Finset Pt} {a b c d : Pt} {A B C e : ℝ}

section

lemma symmetric_four (ha : dist a b = dist c d) (hb : dist a c = dist b d)
    (hlt : dist a b < dist a c) (hs : 0 < turn a d b * turn a d c) :
    dist a c ^ 2 = dist a b ^ 2 + dist a d * dist b c := by
  have h := along_eq a d b
  have k := along_eq a d c
  rw [dist_comm d b,← hb] at h
  rw [dist_comm d c,← ha] at k
  have ht := coords a d b
  have hu := coords a d c
  have he : along a d b = dist a d ^ 2-along a d c := by linarith only [h,k]
  rw [he] at ht
  have hn : turn a d b = turn a d c := by
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp (show turn a d b^2 = turn a d c^2 by
      linarith only [ht,hu,congrArg (fun x => dist a d^2*x) k])).resolve_right
    intro hx
    rw [hx,neg_mul,neg_pos] at hs
    exact hs.not_ge (mul_self_nonneg _)
  have hi := coords_dist a d b c
  rw [hn,sub_self] at hi
  have ho : (dist a c^2-dist a b^2)^2 = (dist a d * dist b c)^2 := by
    rw [show dist a c^2-dist a b^2 = -(along a d b-along a d c) by linarith only [h,k],neg_sq,
      mul_pow]
    linarith only [hi]
  have h₀ := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hlt.le
  linarith only [(sq_eq_sq₀ (sub_nonneg.mpr h₀) (by positivity)).mp ho]

lemma FirstGap.ceiling (G : FirstGap X A B) : B^2 ≤ (2+rt3)*A^2 := by
  have ha := G.positive
  have hr := rt3_range.1
  by_contra! hh
  have hb : 3*A^2 < B^2 := by
    linarith only [hh,mul_lt_mul_of_pos_right hr (sq_pos_of_pos ha),sq_nonneg A]
  have ht : rt3*A^2 < B^2-2*A^2 := by linarith only [hh]
  have hn : 0 ≤ rt3*A^2 := mul_nonneg (by linarith only [hr]) (sq_nonneg _)
  linarith only [(sq_lt_sq₀ hn (hn.trans ht.le)).mpr ht,G.constraint hb,
    congrArg (fun x => x*(A^2)^2) rt3_sq]

lemma FirstGap.mixed (G : FirstGap X A B) (hl : 0 ≤ C) (hh : A*C ≤ B^2-A^2) :
    C^2 ≤ A^2+B^2+rt3*(A*B) := by
  have ha := G.positive
  have hb := ha.trans G.gap
  have h := G.ceiling
  have hu : B ≤ 2*A := by
    apply (sq_le_sq₀ hb.le (by positivity)).mp
    linarith only [h,mul_le_mul_of_nonneg_right rt3_range.2.le (sq_nonneg A)]
  have hi : (rt3-1)*B ≤ rt3*A := by
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ rt3-1 by linarith [rt3_range.1]),
      mul_le_mul_of_nonneg_right rt3_range.2.le ha.le]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  have ht := mul_nonneg ha.le hl
  linarith only [(sq_le_sq₀ ht (ht.trans hh)).mpr hh,mul_le_mul_of_nonneg_right h (sq_nonneg B),
    mul_le_mul_of_nonneg_left hi (mul_nonneg hb.le (sq_nonneg A))]
end
end

section

def falls (u v : ℝ) : Prop := v < u ∧ 12 ≤ (3+u)*(3-v)

variable {x y a b c : Pt} {D s e k U V W Z : ℝ}

lemma falls.limit (h : falls U V) : -3 < U ∧ V < 3 := by
  have hp : 0 < (3+U)*(3-V) := by linarith only [h.2]
  rcases mul_pos_iff.mp hp with h|hh
  · constructor <;> linarith only [h.1,h.2]
  linarith only [hh.1,hh.2,h.1]

lemma falls.advance (h : falls U V) (hU : U < W) (hZ : 12 = (3+W)*(3-Z)) : V < Z := by
  have hW : 0 < 3+W := by linarith only [hU,h.limit.1]
  apply lt_of_mul_lt_mul_left _ hW.le
  linarith only [h.2,hZ,mul_pos (sub_pos.mpr hU) (sub_pos.mpr h.limit.2)]

lemma turn_budget (v : ℕ → ℝ) (h : ∀ i, i < 6 → falls (v i) (v (i+1))) : False := by
  have h₁ : v 1 < 3 := (h 0 (by decide)).limit.2
  have h₂ : v 2 < 1 := (h 1 (by decide)).advance h₁ (by norm_num)
  have h₃ : v 3 < 0 := (h 2 (by decide)).advance h₂ (by norm_num)
  have h₄ : v 4 < -1 := (h 3 (by decide)).advance h₃ (by norm_num)
  have h₅ : v 5 < -3 := (h 4 (by decide)).advance h₄ (by norm_num)
  exact h₅.not_ge (h 5 (by decide)).limit.1.le

lemma falls_of_coords (hU : 0 < U) (hW : 0 < W)
    (ht : U*Z < V*W) (hh : U*W + V*Z ≤ rt3*(V*W-U*Z)) :
    falls (rt3*V/U) (rt3*Z/W) := by
  have hr : 0 < rt3 := by linarith [rt3_range.1]
  refine ⟨(div_lt_div_iff₀ hW hU).mpr (by linarith only [mul_lt_mul_of_pos_left ht hr]),?_⟩
  field_simp
  linarith only [hh,congrArg (fun t => t*V*Z) rt3_sq]

def slope3 (x y : Pt) (e : ℝ) (a b : Pt) :=
  rt3*(e*turn x y b-e*turn x y a)/(along x y b-along x y a)

lemma falls_of_chord (he : e^2 = 1) (hxy : x ≠ y) (hab : along x y a < along x y b)
    (hbc : along x y b < along x y c) (ht : e*turn a b c < 0)
    (hh : dist a c^2 ≤ dist a b^2+dist b c^2+rt3*(dist a b*dist b c)) :
    falls (slope3 x y e a b) (slope3 x y e b c) := by
  let U := along x y b-along x y a
  let V := e*turn x y b-e*turn x y a
  let W := along x y c-along x y b
  let Z := e*turn x y c-e*turn x y b
  have hk := sq_pos_of_pos (dist_pos.mpr hxy)
  have h₁ : U^2+V^2 = dist x y ^ 2 * dist a b ^ 2 := by
    rw [dist_comm a b];exact oriented_dist he _ _ _ _
  have h₂ : W^2+Z^2 = dist x y ^ 2 * dist b c ^ 2 := by
    rw [dist_comm b c];exact oriented_dist he _ _ _ _
  have h₃ : (U+W)^2+(V+Z)^2 = dist x y ^ 2 * dist a c ^ 2 := by
    rw [dist_comm a c]
    simp only [U,V,W,Z,sub_add_sub_cancel',oriented_dist he]
  have h₄ : U*Z < V*W := by
    have hp := mul_neg_of_pos_of_neg hk ht
    rw [← mul_assoc,mul_comm (dist x y^2),mul_assoc,turn_project] at hp
    unfold U Z V W
    linarith only [hp]
  refine falls_of_coords (sub_pos.mpr hab) (sub_pos.mpr hbc) h₄ ?_
  have hs : 2*(U*W+V*Z) ≤ rt3*(dist x y^2*(dist a b*dist b c)) := by
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hh hk.le]
  have hm : (U*W+V*Z)^2+(V*W-U*Z)^2 = (dist x y^2*(dist a b*dist b c))^2 := by
    rw [show (U*W+V*Z)^2+(V*W-U*Z)^2 = (U^2+V^2)*(W^2+Z^2) by ring,h₁,h₂];ring
  have hr : 0 < rt3 := by linarith [rt3_range.1]
  by_contra! h
  have hn := mul_pos hr (sub_pos.mpr h₄)
  have hp := hn.trans h
  have hq := (sq_lt_sq₀ hn.le hp.le).mpr h
  have hw := (sq_le_sq₀ (by positivity) (by positivity)).mpr hs
  rw [mul_pow,rt3_sq] at hq
  rw [mul_pow 2,mul_pow rt3,rt3_sq] at hw
  linarith only [hq,hw,hm]
end

section
variable {X : Finset Pt} {P : Finset ℝ} {D s e d t z : ℝ} {p : ℕ → Pt} {k i j u v : ℕ}

section
lemma rank_pos (h : d ∈ P) : 0 < rankD P d :=
  card_pos.mpr ⟨d,mem_filter.mpr ⟨h,le_rfl⟩⟩

lemma rank_le_iff (hd : d ∈ P) : rankD P d ≤ rankD P t ↔ d ≤ t :=
  ⟨fun h => le_of_not_gt fun ht => (rank_step hd ht).not_ge h,rank_mono _⟩

lemma Top.first_ranks (T : Top X D s) (hd : d ∈ smaller X D s) (ht : t ∈ smaller X D s)
    (h₁ : rankD (smaller X D s) d = 1) (h₂ : rankD (smaller X D s) t = 2) :
    FirstGap X d t := by
  have hd' := mem_smaller.mp hd
  refine ⟨pos_of_mem_distSet hd'.2.2,?_,?_,T.frequent _ hd'.2.2 hd'.2.1⟩
  · exact lt_of_not_ge (fun h => by have := rank_mono (smaller X D s) h;omega)
  intro x hx y hy hn
  rcases lt_or_ge (dist x y) t with h|h
  · have hl := h.trans (T.below ht)
    have hm : dist x y ∈ smaller X D s :=
      mem_smaller.mpr ⟨hl.ne,(hl.trans T.gap).ne,realize hx hy hn⟩
    exact Or.inl (rank_eq hm hd (by have := rank_step ht h;have := rank_pos hm;omega))
  exact Or.inr h

lemma rank_four {a b c f : Pt} (h₁ : dist a b ∈ P) (h₂ : dist a c ∈ P)
    (h₃ : dist b c ∈ P) (h₄ : dist b f ∈ P) (h₅ : dist c f ∈ P)
    (r₁ : rankD P (dist a b) = 1) (r₂ : rankD P (dist a c) = 2)
    (r₃ : rankD P (dist b c) = 1) (r₄ : rankD P (dist b f) = 2)
    (r₅ : rankD P (dist c f) = 1)
    (hs : 0 < turn a f b * turn a f c) :
    dist a b * dist a f = dist a c^2 - dist a b^2 := by
  have h := symmetric_four (rank_eq h₁ h₅ (r₁.trans r₅.symm)) (rank_eq h₂ h₄ (r₂.trans r₄.symm))
    (lt_of_not_ge fun hh => by have := rank_mono P hh;omega) hs
  rw [rank_eq h₃ h₁ (r₃.trans r₁.symm)] at h
  linarith only [h]

def Mild (P : Finset ℝ) (d t : ℝ) :=
  d ∈ P ∧ t ∈ P ∧ rankD P d = 1 ∧ rankD P t = 2 ∧
    ∀ z ∈ P, rankD P z = 3 → d*z ≤ t^2-d^2

namespace Bowed
variable (B : Bowed P p k e)
include B

lemma low_knot (hi : i+3 ≤ k) (h₁ : tint P p i (i+2) = 2) (h₂ : tint P p (i+1) (i+3) = 2) :
    Mild P (dist (p i) (p (i+1))) (dist (p i) (p (i+2))) := by
  have r₁ : tint P p i (i+1) = 1 := by
    have := B.lower (show i < i+1 by omega) (by omega)
    have := B.right (show i < i+1 by omega) (show i+1 ≤ i+2 by omega) (by omega)
    omega
  have r₂ : tint P p (i+1) (i+2) = 1 := by
    have := B.lower (show i+1 < i+2 by omega) (by omega)
    have := B.left (show i ≤ i+1 by omega) (show i+1 < i+2 by omega) (by omega)
    omega
  have r₃ : tint P p (i+2) (i+3) = 1 := by
    have := B.lower (show i+2 < i+3 by omega) hi
    have := B.left (show i+1 ≤ i+2 by omega) (show i+2 < i+3 by omega) hi
    omega
  have ha := B.color (show i < i+1 by omega) (by omega)
  have hb := B.color (show i < i+2 by omega) (by omega)
  refine ⟨ha,hb,r₁,h₁,?_⟩
  intro z hz hr
  have hs := mul_pos_of_neg_of_neg (B.side (show i < i+1 by omega) (by omega) hi)
    (B.side (show i < i+2 by omega) (by omega) hi)
  rw [mul_mul_mul_comm,← sq,B.sign,one_mul,turn_swap (p i) (p (i+1)),
    turn_swap (p i) (p (i+2)),neg_mul_neg] at hs
  rw [← rank_four ha hb (B.color (show i+1 < i+2 by omega) (by omega))
    (B.color (show i+1 < i+3 by omega) hi) (B.color (show i+2 < i+3 by omega) hi) r₁ h₁ r₂ h₂ r₃ hs]
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  apply (rank_le_iff hz).mp
  have hh : i+3-i ≤ rankD P (dist (p i) (p (i+3))) := B.lower (by omega) hi
  omega

end Bowed
end
end

section
variable {X W : Finset Pt} {P : Finset ℝ} {D s e d t z : ℝ} {p : ℕ → Pt}
    {x y : Pt} {k i j n m : ℕ}

section
lemma stroke_bound {a b c : Pt} (G : FirstGap X d t) (M : Mild P d t)
    (ha : dist a b ∈ P) (hb : dist b c ∈ P) (hc : dist a c ∈ P)
    (hs : (rankD P (dist a b) = 1 ∧ rankD P (dist b c) = 1 ∧ rankD P (dist a c) = 2) ∨
      (rankD P (dist a b) = 1 ∧ rankD P (dist b c) = 2 ∧ rankD P (dist a c) = 3) ∨
      (rankD P (dist a b) = 2 ∧ rankD P (dist b c) = 1 ∧ rankD P (dist a c) = 3)) :
    dist a c^2 ≤ dist a b^2 + dist b c^2 + rt3*(dist a b*dist b c) := by
  obtain ⟨hd,ht,r₁,r₂,h⟩ := M
  rcases hs with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · rw [rank_eq ha hd (h₁.trans r₁.symm),rank_eq hb hd (h₂.trans r₁.symm),
      rank_eq hc ht (h₃.trans r₂.symm)]
    linarith only [G.ceiling]
  · rw [rank_eq ha hd (h₁.trans r₁.symm),rank_eq hb ht (h₂.trans r₂.symm)]
    exact G.mixed dist_nonneg (h _ hc h₃)
  rw [rank_eq ha ht (h₁.trans r₂.symm),rank_eq hb hd (h₂.trans r₁.symm),add_comm (t^2),mul_comm t d]
  exact G.mixed dist_nonneg (h _ hc h₃)

lemma Bowed.not_steep (B : Bowed (smaller X D s) p 7 e) (T : Top X D s)
    (hxy : x ≠ y) (h : ∀ i, i < 7 → along x y (p i) < along x y (p (i+1)))
    (he : SteepRow (tint (smaller X D s) p) 7) : False := by
  obtain ⟨⟨j,hj,h₁,h₂⟩,hm⟩ := he
  have M := B.low_knot hj h₁ h₂
  have G := T.first_ranks M.1 M.2.1 M.2.2.1 M.2.2.2.1
  apply turn_budget (fun i => slope3 x y e (p i) (p (i+1)))
  intro i hi
  apply falls_of_chord B.sign hxy (h i (by omega)) (h _ (by omega))
    (B.side (by omega) (by omega) (by omega))
  exact stroke_bound G M (B.color (by omega) (by omega)) (B.color (by omega) (by omega))
    (B.color (by omega) (by omega)) (hm i (by omega))

lemma Bowed.law_block (B : Bowed P p k e) (hk : P.card ≤ k+1) (hm : n+m ≤ k) :
    ColorLaw m (tint P (fun i => p (n+i))) := by
  have B' := B.block hm
  refine ⟨?_,?_,fun _ _ _ _ _ _ _ _ => B'.pair⟩
  · intro i j hij
    change tint P p (n+i) (n+j) = _ ∨ tint P p (n+i) (n+j) = _
    have := B.one_gap hk (show n+i < n+j by omega) (by omega)
    omega
  intro i j u v hh
  have := B'.left hh.1 hh.2.1 (hh.2.2.1.trans hh.2.2.2)
  have := B'.right (hh.1.trans_lt hh.2.1) hh.2.2.1 hh.2.2.2
  omega

lemma Bowed.seven_step (B : Bowed (smaller X D s) p k e) (T : Top X D s)
    (hk : (smaller X D s).card ≤ k+1) (hxy : x ≠ y)
    (h : ∀ i, i < k → along x y (p i) < along x y (p (i+1))) (hn : n+7 ≤ k) :
    ∃ r, (r = 1 ∨ r = 2) ∧ LevelRow (tint (smaller X D s) (fun i => p (n+i))) 7 r := by
  rcases (B.law_block hk hn).seven with h₁|h₂|h₃
  · exact ⟨1,Or.inl rfl,h₁⟩
  · exact ⟨2,Or.inr rfl,h₂⟩
  exact ((B.block hn).not_steep T hxy (fun i hi => h (n+i) (by omega)) h₃).elim
end
end

section
variable {X W : Finset Pt} {P : Finset ℝ} {D s e a b c : ℝ} {p : ℕ → Pt}
    {x y : Pt} {k i j n m r : ℕ}

section
lemma Bowed.level (B : Bowed (smaller X D s) p k e) (T : Top X D s)
    (hk : (smaller X D s).card ≤ k+1) (hxy : x ≠ y)
    (h : ∀ i, i < k → along x y (p i) < along x y (p (i+1))) (hl : 7 ≤ k) :
    ∃ r, (r = 1 ∨ r = 2) ∧ LevelRow (tint (smaller X D s) p) k r := by
  let R := tint (smaller X D s) p
  have hh (i : ℕ) (hi : i+1 < k) : R i (i+1) = R (i+1) (i+2) ∧ R i (i+2) = 3 := by
    let n := min i (k-7)
    obtain ⟨r,_,H⟩ := B.seven_step T hk hxy h (n := n) (by unfold n;omega)
    have h₁ : i-n+1 < 7 := by unfold n;omega
    have hx : n+(i-n) = i := by unfold n;omega
    have hy : n+(i-n+1) = i+1 := by omega
    have hz : n+(i-n+2) = i+2 := by omega
    have ha : R (n+(i-n)) (n+(i-n+1)) = r := H.1 _ (by omega)
    have hb : R (n+(i-n+1)) (n+(i-n+2)) = r := H.1 _ h₁
    have hc : R (n+(i-n)) (n+(i-n+2)) = 3 := H.2 _ h₁
    rw [hx,hy] at ha
    rw [hy,hz] at hb
    rw [hx,hz] at hc
    exact ⟨ha.trans hb.symm,hc⟩
  refine ⟨R 0 1,B.one_gap hk (show 0 < 1 by decide) (by omega),?_,fun i hi => (hh i hi).2⟩
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih => exact (hh _ hi).1.symm.trans (ih (by omega))

structure Pace (P : Finset ℝ) (a b : ℝ) : Prop where
  pos : 0 < a
  two : b ∈ P
  two_rank : rankD P b = 3
  three : ∃ c ∈ P, rankD P c = 4 ∧ 0 < c ∧ b^2 = a^2 + c*a

theorem Pace.unique {a' b' : ℝ} (H : Pace P a b) (K : Pace P a' b') : a = a' ∧ b = b' := by
  have he := rank_eq H.two K.two (H.two_rank.trans K.two_rank.symm)
  obtain ⟨c,hc,hr,hp,hb⟩ := H.three
  obtain ⟨d,hd,hr',_,hb'⟩ := K.three
  rw [← rank_eq hc hd (hr.trans hr'.symm),← he] at hb'
  exact ⟨mul_left_cancel₀ (show a+a'+c ≠ 0 by linarith only [H.pos,K.pos,hp])
    (by linarith only [hb,hb']),he⟩

def March (p : ℕ → Pt) (k : ℕ) (a b : ℝ) :=
  (∀ i, i < k → dist (p i) (p (i+1)) = a) ∧ (∀ i, i+1 < k → dist (p i) (p (i+2)) = b)

namespace Bowed
variable (B : Bowed P p k e)
include B

lemma pace (hk : P.card ≤ k+1) (hl : 3 ≤ k) (hr : LevelRow (tint P p) k r)
    (hpos : ∀ d ∈ P, 0 < d) :
    P.card = k+1 ∧ ∃ a b, Pace P a b ∧ March p k a b := by
  have hm : tint P p 0 2 = 3 := hr.2 0 (by omega)
  have hw := B.upper (show 0 < 2 by decide) (by omega)
  have h₁ := B.color (show 0 < 1 by decide) (by omega)
  have h₂ := B.color (show 0 < 2 by decide) (by omega)
  have h₃ := B.color (show 0 < 3 by decide) hl
  have H : March p k (dist (p 0) (p 1)) (dist (p 0) (p 2)) := by
    refine ⟨fun i hi => rank_eq (B.color (by omega) (by omega)) h₁
      ((hr.1 i hi).trans (hr.1 0 (by omega)).symm),fun i hi =>
        rank_eq (B.color (by omega) (by omega)) h₂ ((hr.2 i hi).trans hm.symm)⟩
  refine ⟨by omega,_,_,⟨hpos _ h₁,h₂,hm,_,h₃,?_,hpos _ h₃,?_⟩,H⟩
  · change tint P p 0 3 = 4
    have := B.upper (show 0 < 3 by decide) hl
    have := B.right (show 0 < 2 by decide) (show 2 ≤ 3 by decide) hl
    omega
  have hs := mul_pos_of_neg_of_neg (B.side (show 0 < 1 by decide) (by omega) hl)
    (B.side (show 0 < 2 by decide) (by omega) hl)
  rw [mul_mul_mul_comm,← sq,B.sign,one_mul,turn_swap (p 0) (p 1),
    turn_swap (p 0) (p 2),neg_mul_neg] at hs
  have hh := symmetric_four (H.1 2 (by omega)).symm (H.2 1 (by omega)).symm
    (B.extend (by decide) (by decide) (by omega)) hs
  rwa [H.1 1 (by omega)] at hh

end Bowed
end
end

section
variable {X W : Finset Pt} {P : Finset ℝ} {D s e a b : ℝ} {p : ℕ → Pt}
    {x y z : Pt} {k i j m : ℕ}

section

structure Balanced (X W : Finset Pt) (D s : ℝ) (m : ℕ) : Prop extends Top X D s where
  held : Held W
  num : W.card = 2*m
  large : 4 ≤ m
  row : ∀ {x y e p}, BankOrder X W s x y e p →
    (bank W x y e).card+1 = m ∧ ∃ a b, Pace (smaller X D s) a b ∧ March p (m-1) a b

lemma Leaf.under (L : Leaf X W s x y) (T : Top X D s) (he : e^2 = 1)
    (hm : 7 ≤ (smaller X D s).card) :
    (bank W x y e).card < (smaller X D s).card := by
  apply lt_of_le_of_ne (L.bank_count T he)
  intro hh
  obtain ⟨p,A⟩ := L.order_bank he
  have B := A.bowed T
  obtain ⟨r,_,R⟩ := B.level T (by omega) A.ne (fun _ hi => A.rise (by omega) hi) (by omega)
  have := (B.pace (by omega) (by omega) R (fun _ hd => pos_of_mem_distSet
    (mem_smaller.mp hd).2.2)).1
  omega

lemma Leaf.equal_banks (L : Leaf X W s x y) (T : Top X D s) (he : e^2 = 1)
    (hm : 7 ≤ (smaller X D s).card) (hw : 2*(smaller X D s).card ≤ W.card) :
    (bank W x y e).card+1 = (smaller X D s).card ∧ W.card = 2*(smaller X D s).card := by
  have := L.under T he hm
  have := L.under T (sign_neg he) hm
  have := L.partition he
  omega

lemma Leaf.balanced (L : Leaf X W s x y) (T : Top X D s) (H : Held W)
    (hm : 8 ≤ (smaller X D s).card) (hw : 2*(smaller X D s).card ≤ W.card) :
    Balanced X W D s (smaller X D s).card := by
  refine ⟨T,H,(L.equal_banks T (by norm_num : (1:ℝ)^2 = 1) (by omega) hw).2,by omega,?_⟩
  intro x y e p A
  have h := (A.equal_banks T A.sign (by omega) hw).1
  refine ⟨h,?_⟩
  obtain ⟨r,_,R⟩ := (A.bowed T).level T (by omega) A.ne
    (fun _ hi => A.rise (by omega) hi) (by omega)
  obtain ⟨_,a,b,H,K⟩ := (A.bowed T).pace (by omega) (by omega) R
    (fun _ hd => pos_of_mem_distSet (mem_smaller.mp hd).2.2)
  exact ⟨a,b,H,by rwa [show (smaller X D s).card-1 = (bank W x y e).card by omega]⟩

lemma index_lock (f : ℕ → ℕ) (h : ∀ i, 0 < i → i < m → 0 < f i ∧ f i < m)
    (hh : ∀ i j, 0 < i → i < j → j < m → f i < f j)
    (hi : 0 < i) (hi' : i < m) : f i = i := by
  have d (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b < m) : f a + (b-a) ≤ f b := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have := hh b (b+1) (by omega) (by omega) hb
      have := ih (by omega)
      omega
  have := d 1 i (by omega) (by omega) hi'
  have := d i (m-1) hi (by omega) (by omega)
  have := h 1 (by omega) (by omega)
  have := h (m-1) (by omega) (by omega)
  omega

namespace Balanced
variable (H : Balanced X W D s m)
include H

lemma half (L : Leaf X W s x y) : steps W x y = m := by
  obtain ⟨_,A⟩ := L.order_bank (by norm_num : (-1:ℝ)^2 = 1)
  exact (H.row A).1

lemma front (A : BankOrder X W s x y (-1) p) (hi : 0 < i) (hi' : i < m) :
    steps W x (p i) = i := by
  have hk := (H.row A).1
  refine index_lock (fun i => steps W x (p i)) ?_ ?_ hi hi'
  · intro j hj hj'
    rw [← H.half A.toLeaf] at hj' ⊢
    have := H.half A.toLeaf
    have hx : p j ∈ arc W x y := A.at_bank hj (by omega)
    exact ⟨steps_pos _ _ _,H.held.steps_lt A.left (arc_sub hx) A.right (mem_arc.mp hx).2⟩
  intro j l hj hl hl'
  have hh := (A.bowed H.toTop).side hj hl (by omega)
  rw [A.start,neg_one_mul,neg_lt_zero] at hh
  exact H.held.steps_lt A.left (A.at_W (by omega)) (A.at_W (by omega)) hh

lemma back (A : BankOrder X W s x y 1 p) (hi : 0 < i) (hi' : i < m) :
    steps W (p i) x = i := by
  have hk := (H.row A).1
  have hxy : steps W y x = m := by
    have := H.held.complement A.left A.right A.ne
    have := H.half A.toLeaf
    have := H.num
    omega
  refine index_lock (fun i => steps W (p i) x) ?_ ?_ hi hi'
  · intro j hj hj'
    have hx := A.at_bank hj (by omega)
    rw [bank_flip] at hx
    have := H.held.steps_add A.right A.left (arc_sub hx) (mem_arc.mp hx).2
    have := steps_pos W y (p j)
    exact ⟨steps_pos _ _ _,by omega⟩
  intro j l hj hl hl'
  have hh := (A.bowed H.toTop).side hj hl (by omega)
  rw [A.start,one_mul] at hh
  have := H.held.steps_add (A.at_W (i := l) (by omega)) A.left
    (A.at_W (i := j) (by omega)) (next_turn (next_turn (turn_of_neg hh)))
  have := steps_pos W (p l) (p j)
  omega

end Balanced
end
end

section
variable {W : Finset Pt} {a b : ℝ} {p : ℕ → Pt} {k i j n l : ℕ}

section
lemma March.by_span (M : March p k a b)
    (ho : ∀ i j l, i < j → j < l → l ≤ k → 0 < turn (p i) (p j) (p l))
    (hi : i+n ≤ k) (hj : j+n ≤ k) :
    dist (p i) (p (i+n)) = dist (p j) (p (j+n)) := by
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases h₁ : n = 1
    · subst n
      exact (M.1 _ (by omega)).trans (M.1 _ (by omega)).symm
    by_cases h₂ : n = 2
    · subst n
      exact (M.2 _ (by omega)).trans (M.2 _ (by omega)).symm
    have ht (u) (hu : u+n ≤ k) : 0 < turn (p (u+1)) (p (u+2)) (p u) :=
      next_turn (ho _ _ _ (by omega) (by omega) (by omega))
    have hu (u) (h : u+n ≤ k) : 0 < turn (p (u+1)) (p (u+2)) (p (u+n)) :=
      ho _ _ _ (by omega) (by omega) h
    have he (d) (hd : d ≤ 2) (hp : 0 < d) :
        dist (p (i+d)) (p (i+n)) = dist (p (j+d)) (p (j+n)) := by
      have hh := ih (n-d) (by omega) (i := i+d) (j := j+d) (by omega) (by omega)
      rwa [show i+d+(n-d) = i+n by omega,show j+d+(n-d) = j+n by omega] at hh
    apply hinge (by norm_num : (-1:ℝ)^2 = 1) (by norm_num : (-1:ℝ)^2 = 1)
      (positive_turn_ne (ht i hi)).1
      (show dist (p (i+1)) (p (i+2)) = dist (p (j+1)) (p (j+2)) from
        (M.1 _ (by omega)).trans (M.1 _ (by omega)).symm)
    · rw [dist_comm,dist_comm _ (p j)]
      exact (M.1 _ (by omega)).trans (M.1 _ (by omega)).symm
    · rw [dist_comm,dist_comm _ (p j)]
      exact (M.2 _ (by omega)).trans (M.2 _ (by omega)).symm
    · exact he 1 (by decide) (by decide)
    · exact he 2 (by decide) (by decide)
    · simpa only [neg_one_mul,neg_lt_zero] using iff_of_true (ht i hi) (ht j hj)
    simpa only [neg_one_mul,neg_lt_zero] using iff_of_true (hu i hi) (hu j hj)

lemma Walk.shift_span (A : Walk W p) (M : March (fun i => p (i+1)) k a b)
    (hk : k < W.card) (hp : 0 < i) (hq : 0 < j)
    (hi : i+n ≤ k+1) (hj : j+n ≤ k+1) :
    dist (p i) (p (i+n)) = dist (p j) (p (j+n)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [show i.succ+n=i+n+1 by omega,show j.succ+n=j+n+1 by omega]
  exact M.by_span (fun _ _ _ _ _ _ => A.order (by omega) (by omega) (by omega))
    (i := i) (j := j) (n := n) (by omega) (by omega)

lemma Walk.find (A : Walk W p) {x : Pt} (hx : x ∈ W)
    (hn : p i ≠ x) (hij : i < j) (hw : j < i + W.card)
    (he : steps W (p i) x = j-i) : p j = x := by
  obtain ⟨h,h'⟩ := A.step hij hw
  exact A.held.step_injective (A.mem i) (A.mem j) hx h hn (h'.trans he.symm)

lemma Walk.behind (A : Walk W p) {x : Pt} (hx : x ∈ W)
    (hn : p j ≠ x) (hij : i < j) (hw : j < i + W.card)
    (he : steps W x (p j) = j-i) : p i = x := by
  obtain ⟨h,h'⟩ := A.step hij hw
  have := A.held.complement (A.mem i) (A.mem j) h
  have := A.held.complement hx (A.mem j) hn.symm
  exact A.held.step_injective (A.mem j) (A.mem i) hx h.symm hn (by omega)
end
end

section
variable {X W : Finset Pt} {D s e a b : ℝ} {p q : ℕ → Pt}
    {x y z : Pt} {k i j m l h : ℕ}

section
lemma March.small (M : March q k a b) (hij : i < j) (hj : j ≤ k) (hh : j ≤ i+2) :
    dist (q i) (q j) = if j = i+1 then a else b := by
  split
  · subst j
    exact M.1 i hj
  rw [show j = i+2 by omega]
  exact M.2 i (by omega)

namespace Balanced
variable (H : Balanced X W D s m)
include H

lemma choose_pace (L : Leaf X W s x y) : ∃ a b, Pace (smaller X D s) a b := by
  obtain ⟨_,A⟩ := L.order_bank (by norm_num : (-1:ℝ)^2 = 1)
  obtain ⟨a,b,K,_⟩ := (H.row A).2
  exact ⟨a,b,K⟩

lemma march (K : Pace (smaller X D s) a b) (B : BankOrder X W s x y e q) :
    March q (m-1) a b := by
  obtain ⟨u,v,K',M⟩ := (H.row B).2
  obtain ⟨rfl,rfl⟩ := K.unique K'
  exact M

lemma half_chord (A : Walk W p) (K : Pace (smaller X D s) a b)
    (L : Leaf X W s (p h) y) (hi : i < j) (hj : j ≤ i+2)
    (hb : (h ≤ i ∧ j < h+m) ∨ (j ≤ h ∧ h < i+m)) :
    dist (p i) (p j) = if j = i+1 then a else b := by
  have hn := H.num
  rcases hb with hh|hh
  · obtain ⟨q,B⟩ := L.order_bank (by norm_num : (-1:ℝ)^2 = 1)
    have hk := (H.row B).1
    have eq (t) (ht : h ≤ t) (ht' : t < h+m) : p t = q (t-h) := by
      rcases ht.eq_or_lt with ht|ht
      · rw [← ht,Nat.sub_self,B.start]
      have hl := B.at_bank (i := t-h) (by omega) (by omega)
      exact A.find (bank_sub hl) (bank_ne_left hl).symm ht (by omega)
        (H.front B (by omega) (by omega))
    rw [eq _ hh.1 (by omega),eq _ (by omega) hh.2,(H.march K B).small (by omega) (by omega)
      (by omega)]
    split_ifs <;> first | rfl | omega
  obtain ⟨q,B⟩ := L.order_bank (by norm_num : (1:ℝ)^2 = 1)
  have hk := (H.row B).1
  have eq (t) (ht : t ≤ h) (ht' : h < t+m) : p t = q (h-t) := by
    rcases ht.eq_or_lt with ht|ht
    · rw [ht,Nat.sub_self,B.start]
    have hl := B.at_bank (i := h-t) (by omega) (by omega)
    exact A.behind (bank_sub hl) (bank_ne_left hl).symm ht (by omega)
      (H.back B (by omega) (by omega))
  rw [dist_comm,eq _ hh.1 (by omega),eq _ (by omega) hh.2,(H.march K B).small (by omega)
    (by omega) (by omega)]
  split_ifs <;> first | rfl | omega

lemma splice (A : Walk W p) (K : Pace (smaller X D s) a b)
    (L : Leaf X W s (p m) (p 0)) (L' : Leaf X W s (p h) z)
    (hh : (2 ≤ h ∧ h+2 ≤ m) ∨ (m+2 ≤ h ∧ h+2 ≤ 2*m)) :
    March (fun i => p (i+1)) (2*m-2) a b := by
  have h₀ := H.large
  constructor
  · intro i hi
    simpa using H.half_chord A K L (show i+1 < i+1+1 by omega) (by omega) (by omega)
  intro i hi
  by_cases h : i+2 = m
  · simpa [show i+2+1 ≠ i+1+1 by omega] using H.half_chord A K L'
      (show i+1 < i+2+1 by omega) (by omega) (by omega)
  simpa [show i+2+1 ≠ i+1+1 by omega] using H.half_chord A K L
    (show i+1 < i+2+1 by omega) (by omega) (by omega)

end Balanced
end
end

section
variable {X W : Finset Pt} {D s a b : ℝ} {p : ℕ → Pt}
    {x y z u v : Pt} {m h i : ℕ}

section

def SeparatedPairs (m r : ℕ) : Prop :=
  (2 ≤ r ∧ r+2 ≤ m) ∨ (m+2 ≤ r ∧ r+2 ≤ 2*m)

namespace Balanced
variable (H : Balanced X W D s m)
include H

lemma opposite (L : Leaf X W s x y) : steps W y x = m := by
  have := H.half L
  have := H.held.complement L.left L.right L.ne
  have := H.num
  omega

lemma antipodes (A : Walk W p) (L : Leaf X W s (p m) (p 0))
    (L' : Leaf X W s (p h) v) (hh : SeparatedPairs m h) (hi : i < m) :
    dist (p i) (p (i+m)) = s := by
  by_cases hi' : i = 0
  · simpa [hi',dist_comm] using L.base
  obtain ⟨a,b,K⟩ := H.choose_pace L
  have M := H.splice A K L L' hh
  have hw := H.num
  have hl := H.large
  rcases hh with h'|h'
  · have he := A.find L'.right L'.ne (show h < h+m by omega) (by omega)
      ((H.half L').trans (by omega))
    rw [A.shift_span M (by omega) (by omega) (j := h) (by omega) (by omega) (by omega),he,L'.base]
  have he := A.behind L'.right L'.ne (show h-m < h by omega) (by omega)
    ((H.opposite L').trans (by omega))
  rw [A.shift_span M (by omega) (by omega) (j := h-m) (by omega) (by omega) (by omega),he,
    Nat.sub_add_cancel (by omega),dist_comm,L'.base]

theorem cover_ends (L : Leaf X W s x y) (L' : Leaf X W s u v) (hne : x ≠ u)
    (h : SeparatedPairs m (steps W x u)) (hz : z ∈ W) : ∃ w ∈ W, dist z w = s := by
  have hw := H.num
  have hl := H.large
  obtain ⟨p,A,rfl⟩ := H.held.walk (by omega) L.right
  have hm : p m = x := A.find L.left L.ne.symm (by omega) (by omega)
    (by simpa using H.opposite L)
  subst x
  obtain ⟨j,_,hj,rfl⟩ := A.onto 0 L'.left
  have hj' : SeparatedPairs m j := by
    unfold SeparatedPairs at h ⊢
    rcases lt_trichotomy j m with h'|h'|h'
    · have := (A.step h' (by omega)).2
      have := H.held.complement L.left L'.left hne
      omega
    · exact (hne (congrArg _ h'.symm)).elim
    have := (A.step h' (by omega)).2
    omega
  obtain ⟨i,_,hi,rfl⟩ := A.onto 0 hz
  by_cases h' : i < m
  · exact ⟨_,A.mem _,H.antipodes A L L' hj' h'⟩
  have he := H.antipodes A L L' hj' (show i-m < m by omega)
  rw [Nat.sub_add_cancel (by omega)] at he
  exact ⟨_,A.mem _,(dist_comm _ _).trans he⟩

lemma close (L : Leaf X W s x y) (L' : Leaf X W s u v) (hne : x ≠ u)
    (hz : z ∈ W) (hd : ∀ w ∈ W, dist z w ≠ s) : ¬ SeparatedPairs m (steps W x u) := by
  intro h
  obtain ⟨w,hw,he⟩ := H.cover_ends L L' hne h hz
  exact hd _ hw he

end Balanced
end
end

end
end Erdos132.First
