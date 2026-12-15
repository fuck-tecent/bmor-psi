import Mathlib
import Conjectures.Erdos.P132.Finite04
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

namespace Erdos132.First
open Finset Matematyka.Erdos132
open scoped Classical
noncomputable section
section

structure Rails (X : Finset Pt) (D s : ℝ) (z w : Pt) : Prop extends Top X D s where
  hz : z ∈ singleEnd X D s
  hw : w ∈ singleEnd X D s
  ne : z ≠ w
  cross : ∀ {x y}, x ∈ innerEnds X D s → y ∈ innerEnds X D s → dist x y = s →
    turn z w x * turn z w y < 0

variable {X : Finset Pt} {D s δ : ℝ} {z w a b x y u v : Pt}

lemma Single_free (hz : z ∈ singleEnd X D s) (hy : y ∈ rim X D s) : dist z y ≠ s :=
  fun h => (mem_sdiff.mp hz).2 (mem_pin (rim_sub (single_sub hz)) (rim_sub hy) h)

lemma Top.rails (T : Top X D s) (hz : z ∈ singleEnd X D s) (hw : w ∈ singleEnd X D s)
    (ha : a ∈ active X D) (hb : b ∈ active X D)
    (hza : dist z a = s) (hwb : dist w b = s) (hab : s ≤ dist a b)
    (hu : (innerEnds X D s).Nonempty) :
    Rails X D s z w := by
  have sep (x y) (hx : x ∈ innerEnds X D s) (hy : y ∈ innerEnds X D s)
      (he : dist x y = s) : turn z w x * turn z w y < 0 := by
    have L := T.rim_lens (inner_rest hx) (inner_rest hy) he
    have cut (u v) (hu : u ∈ singleEnd X D s) (hv : v ∈ active X D)
        (he : dist u v = s) : turn x y u * turn x y v < 0 := by
      have h := L.cut (by norm_num : (1:ℝ)^2 = 1) (rim_subset (single_sub hu)) (active_sub hv)
        (single_ne_inner hu hx) (single_ne_inner hu hy) (active_ne_inner hv hx) (active_ne_inner hv hy) he.ge
      simp only [one_mul] at h
      exact mul_neg_iff.mpr h
    have hh := L.cut (by norm_num : (1:ℝ)^2 = 1) (active_sub ha) (active_sub hb)
      (active_ne_inner ha hx) (active_ne_inner ha hy) (active_ne_inner hb hx) (active_ne_inner hb hy) hab
    simp only [one_mul] at hh
    have h₁ := cut _ _ hz ha hza
    have h₂ := cut _ _ hw hb hwb
    have opp (p q) (hp : p ∈ singleEnd X D s) (hq : q ∈ singleEnd X D s)
        (h : 0 < turn x y p) (h' : turn x y q < 0) : turn p q x * turn p q y < 0 := by
      have ht := L.flip.opposite (rim_subset (single_sub hq)) (rim_subset (single_sub hp))
        (single_ne_inner hq hy) (single_ne_inner hp hy)
        (by rwa [turn_rev,neg_pos]) (by rwa [turn_rev,neg_lt_zero])
      rw [turn_rev q,neg_lt_zero] at ht
      exact mul_neg_of_neg_of_pos (L.opposite (rim_subset (single_sub hp)) (rim_subset (single_sub hq))
        (single_ne_inner hp hx) (single_ne_inner hq hx) h h') ht
    rcases hh with h|h
    · rw [turn_rev,turn_rev z w y,neg_mul_neg]
      exact opp _ _ hw hz (pos_of_mul_neg_left h₂ h.2.le) (neg_of_mul_neg_left h₁ h.1.le)
    exact opp _ _ hz hw (pos_of_mul_neg_left h₁ h.1.le) (neg_of_mul_neg_left h₂ h.2.le)
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy,he⟩ := active_support hx
  refine ⟨T,hz,hw,?_,fun {_ _} => sep _ _⟩
  intro h
  have := sep _ _ hx hy he
  simp [h,turn_cycle w w] at this

abbrev place (X : Finset Pt) (D s : ℝ) (z : Pt) := steps (rim X D s) z

structure Rung (X : Finset Pt) (D s : ℝ) (z x y : Pt) : Prop where
  left : x ∈ innerEnds X D s
  right : y ∈ innerEnds X D s
  edge : dist x y = s
  lt : place X D s z x < place X D s z y

namespace Rails
variable (G : Rails X D s z w)
include G

lemma inj (hx : x ∈ innerEnds X D s) (hy : y ∈ innerEnds X D s)
    (he : place X D s z x = place X D s z y) : x = y :=
  G.rim_held.step_injective (single_sub G.hz) (inner_sub hx) (inner_sub hy)
    (single_ne_inner G.hz hx) (single_ne_inner G.hz hy) he

lemma orient (hx : x ∈ innerEnds X D s) (hy : y ∈ innerEnds X D s) (he : dist x y = s) :
    Rung X D s z x y ∨ Rung X D s z y x := by
  rcases lt_or_gt_of_ne (show place X D s z x ≠ place X D s z y from fun h =>
      ne_of_length he G.positive (G.inj hx hy h)) with h|h
  · exact Or.inl ⟨hx,hy,he,h⟩
  exact Or.inr ⟨hy,hx,(dist_comm _ _).trans he,h⟩

lemma split (E : Rung X D s z x y) :
    place X D s z x < place X D s z w ∧ place X D s z w < place X D s z y := by
  have h := G.cross E.left E.right E.edge
  have hz := single_sub G.hz
  have hw := single_sub G.hw
  rcases mul_neg_iff.mp h with h|h
  · have h₁ := G.rim_held.steps_lt hz hw (inner_sub E.left) h.1
    have h₂ := G.rim_held.steps_lt hz (inner_sub E.right) hw (by rw [turn_swap,neg_pos];exact h.2)
    exact (E.lt.not_ge (h₂.trans h₁).le).elim
  exact ⟨G.rim_held.steps_lt hz (inner_sub E.left) hw (by rw [turn_swap,neg_pos];exact h.1),
    G.rim_held.steps_lt hz hw (inner_sub E.right) h.2⟩

lemma monotone (E : Rung X D s z x y) (F : Rung X D s z u v)
    (h : place X D s z x < place X D s z u) : place X D s z y ≤ place X D s z v := by
  by_contra! h'
  have ht := G.rim_held.monge_steps (single_sub G.hz) (inner_sub E.left) (inner_sub F.left)
    (inner_sub F.right) (inner_sub E.right) (single_ne_inner G.hz E.left)
    (single_ne_inner G.hz F.left) (single_ne_inner G.hz F.right) (single_ne_inner G.hz E.right)
    h F.lt h'
  rw [F.edge,dist_comm y x,E.edge] at ht
  linarith only [ht,G.rest_limit (inner_rest E.left) (inner_X F.right),
    G.rest_limit (inner_rest F.left) (inner_X E.right)]

end Rails
end

section
variable {X : Finset Pt} {D s : ℝ} {z w a b x y u v : Pt} {m : ℕ}

section
def leads (X : Finset Pt) (D s : ℝ) (z x y u v : Pt) :=
  place X D s z x ≤ place X D s z u ∧ place X D s z y ≤ place X D s z v

def bookend (X : Finset Pt) (D s : ℝ) (z x y : Pt) :=
  (∀ {u v}, Rung X D s z u v → leads X D s z x y u v) ∨
  (∀ {u v}, Rung X D s z u v → leads X D s z u v x y)

def rungs (X : Finset Pt) (D s : ℝ) (z : Pt) :=
  (links (innerEnds X D s) (innerEnds X D s) s).filter
    fun e => place X D s z e.1 < place X D s z e.2

lemma mem_rungs : (x,y) ∈ rungs X D s z ↔ Rung X D s z x y := by
  simp only [rungs,mem_filter,mem_links]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩,fun h => ⟨⟨h.left,h.right,h.edge⟩,h.lt⟩⟩

namespace Rails
variable (G : Rails X D s z w)
include G

lemma follows (E : Rung X D s z x y) (F : Rung X D s z u v)
    (h : place X D s z x + place X D s z y ≤ place X D s z u + place X D s z v) :
    leads X D s z x y u v := by
  unfold leads
  rcases lt_trichotomy (place X D s z x) (place X D s z u) with hl|hl|hl
  · exact ⟨hl.le,G.monotone E F hl⟩
  · omega
  have := G.monotone F E hl
  omega

set_option maxHeartbeats 600000 in
lemma bounds (hr : (innerEnds X D s).Nonempty) :
    ∃ a b x y, Rung X D s z a b ∧ Rung X D s z x y ∧
      ∀ {u v}, Rung X D s z u v → leads X D s z a b u v ∧ leads X D s z u v x y := by
  have hm : (rungs X D s z).Nonempty := by
    obtain ⟨x,hx⟩ := hr
    obtain ⟨y,hy,hxy⟩ := active_support hx
    rcases G.orient hx hy hxy with h|h
    · exact ⟨(x,y),mem_rungs.mpr h⟩
    exact ⟨(y,x),mem_rungs.mpr h⟩
  let r (p : Pt × Pt) := place X D s z p.1 + place X D s z p.2
  obtain ⟨⟨a,b⟩,ha,hmin⟩ := exists_min_image _ r hm
  obtain ⟨⟨x,y⟩,hx,hmax⟩ := exists_max_image _ r hm
  have A := mem_rungs.mp ha
  have B := mem_rungs.mp hx
  refine ⟨a,b,x,y,A,B,?_⟩
  intro u v E
  have h₁ := hmin (u,v) (mem_rungs.mpr E)
  have h₂ := hmax (u,v) (mem_rungs.mpr E)
  exact ⟨G.follows A E h₁,G.follows E B h₂⟩

lemma end_leaf (E : Rung X D s z x y) (h : bookend X D s z x y) :
    Leaf X (rim X D s) s x y ∨ Leaf X (rim X D s) s y x := by
  have L := G.rim_lens (inner_rest E.left) (inner_rest E.right) E.edge
  by_cases hl : ∀ q ∈ rim X D s, dist x q = s → q = y
  · exact Or.inl ⟨L,hl⟩
  push Not at hl
  obtain ⟨v,hv,he,hn⟩ := hl
  have hv' := mem_pin' (inner_rest E.left) (rim_sub hv) he
  have F := (G.orient E.left hv' he).resolve_right (fun H =>
    ((G.split H).2.not_ge (G.split E).1.le))
  have kv : place X D s z v ≠ place X D s z y := fun hh => hn (G.inj F.right E.right hh)
  refine Or.inr ⟨L.flip,?_⟩
  intro u hu h'
  have hu' := mem_pin' (inner_rest E.right) (rim_sub hu) h'
  have J := (G.orient E.right hu' h').resolve_left (fun H =>
    ((G.split E).2.not_ge (G.split H).1.le))
  by_contra hn'
  have ku : place X D s z u ≠ place X D s z x := fun hh => hn' (G.inj J.left E.left hh)
  rcases h with h|h
  · have ht := G.monotone F J (lt_of_le_of_ne (h J).1 (Ne.symm ku))
    exact kv (le_antisymm ht (h F).2)
  have ht := G.monotone J F (lt_of_le_of_ne (h J).1 ku)
  exact kv (le_antisymm (h F).2 ht)

lemma index_lt (hu : u ∈ innerEnds X D s) : place X D s z u < (rim X D s).card := by
  have := G.rim_held.complement (single_sub G.hz) (inner_sub hu) (single_ne_inner G.hz hu)
  have := steps_pos (rim X D s) u z
  unfold place
  omega

lemma index_gap (E : Rung X D s z x y) :
    place X D s z x + steps (rim X D s) x y = place X D s z y :=
  G.rim_held.steps_add (single_sub G.hz) (inner_sub E.right) (inner_sub E.left)
    ((G.rim_held.turn_steps (single_sub G.hz) (inner_sub E.left) (inner_sub E.right)
      (single_ne_inner G.hz E.left) (single_ne_inner G.hz E.right)).mpr E.lt)

lemma end_match (H : Balanced X (rim X D s) D s m)
    (E : Rung X D s z x y) (h : bookend X D s z x y) :
    place X D s z y = place X D s z x + m := by
  have hh := G.index_gap E
  rcases G.end_leaf E h with L|L
  · rw [H.half L] at hh
    exact hh.symm
  rw [H.opposite L] at hh
  exact hh.symm

end Rails
end
end

section
variable {X : Finset Pt} {D s : ℝ} {z w a b x y u v c d : Pt} {m : ℕ}

section
namespace Rails
variable (G : Rails X D s z w) (H : Balanced X (rim X D s) D s m)
include G H

lemma short_span (ha : a ∈ innerEnds X D s) (hx : x ∈ innerEnds X D s)
    (L : Leaf X (rim X D s) s a b) (L' : Leaf X (rim X D s) s x y)
    (i j : ℕ) (_hi : i ≤ j) (hj : j+2 ≤ i+m)
    (h₁ : place X D s z a = i ∨ place X D s z a = i+m)
    (h₂ : place X D s z x = j ∨ place X D s z x = j+m) : j ≤ i+1 := by
  by_contra! h
  have hne : a ≠ x := by
    intro he
    rw [he] at h₁
    omega
  have ht := G.rim_held.steps_mod (single_sub G.hz) (inner_sub ha) (inner_sub hx)
    (single_ne_inner G.hz ha) (single_ne_inner G.hz hx) hne
  have hu := G.rim_held.complement (inner_sub ha) (inner_sub hx) hne
  have := steps_pos (rim X D s) a x
  have := steps_pos (rim X D s) x a
  have := H.num
  apply H.close L L' hne (single_sub G.hz) (fun _ ht => Single_free G.hz ht)
  unfold SeparatedPairs
  unfold place at h₁ h₂
  omega

lemma narrow (A : Rung X D s z a b) (B : Rung X D s z x y)
    (hA : bookend X D s z a b) (hB : bookend X D s z x y) (hle : leads X D s z a b x y) :
    place X D s z x ≤ place X D s z a+1 ∧ place X D s z y ≤ place X D s z b+1 := by
  have h₁ := G.end_match H A hA
  have h₂ := G.end_match H B hB
  have hh : place X D s z x+2 ≤ place X D s z a+m := by
    have h₀ : 0 < place X D s z a := steps_pos _ _ _
    have := G.index_lt B.right
    have := H.num
    omega
  suffices hs : place X D s z x ≤ place X D s z a+1 by omega
  rcases G.end_leaf A hA with L|L <;> rcases G.end_leaf B hB with L'|L'
  · exact G.short_span H A.left B.left L L' _ _ hle.1 hh (Or.inl rfl) (Or.inl rfl)
  · exact G.short_span H A.left B.right L L' _ _ hle.1 hh (Or.inl rfl) (Or.inr h₂)
  · exact G.short_span H A.right B.left L L' _ _ hle.1 hh (Or.inr h₁) (Or.inl rfl)
  exact G.short_span H A.right B.right L L' _ _ hle.1 hh (Or.inr h₁) (Or.inr h₂)

lemma restrict (hr : (innerEnds X D s).Nonempty) :
    ∃ a b x y, Rung X D s z a b ∧ Rung X D s z x y ∧
    bookend X D s z a b ∧ leads X D s z a b x y ∧
    place X D s z b = place X D s z a+m ∧ place X D s z y = place X D s z x+m ∧
    innerEnds X D s ⊆ {a,b,x,y} := by
  obtain ⟨a,b,x,y,A,B,F⟩ := G.bounds hr
  have hA : bookend X D s z a b := Or.inl (fun {_ _} E => (F E).1)
  have hB : bookend X D s z x y := Or.inr (fun {_ _} E => (F E).2)
  have hh := (F B).1
  obtain ⟨hu,hv⟩ := G.narrow H A B hA hB hh
  refine ⟨a,b,x,y,A,B,hA,hh,G.end_match H A hA,G.end_match H B hB,?_⟩
  intro c hc
  obtain ⟨d,hd,he⟩ := active_support hc
  simp only [mem_insert,mem_singleton]
  rcases G.orient hc hd he with E|E
  · obtain ⟨⟨h₁,_⟩,h₂,_⟩ := F E
    have hh : place X D s z c = place X D s z a ∨ place X D s z c = place X D s z x := by omega
    exact hh.elim (fun h => Or.inl (G.inj hc A.left h)) (fun h => Or.inr (Or.inr (Or.inl (G.inj hc B.left h))))
  obtain ⟨⟨_,h₁⟩,_,h₂⟩ := F E
  have hh : place X D s z c = place X D s z b ∨ place X D s z c = place X D s z y := by omega
  exact Or.inr (hh.elim (fun h => Or.inl (G.inj hc A.right h))
    (fun h => Or.inr (Or.inr (G.inj hc B.right h))))

theorem four (hr : (innerEnds X D s).Nonempty) : (innerEnds X D s).card ≤ 4 := by
  obtain ⟨a,b,x,y,_,_,_,_,_,_,h⟩ := G.restrict H hr
  refine (card_le_card h).trans ?_
  have := card_insert_le a ({b,x,y} : Finset Pt)
  have := card_insert_le b ({x,y} : Finset Pt)
  have := card_insert_le x ({y} : Finset Pt)
  have := card_singleton y
  omega

end Rails
end
end

section
variable {X W : Finset Pt} {P : Finset ℝ} {D s a b e : ℝ} {p : ℕ → Pt}
    {x y z u v : Pt} {k i j m : ℕ}

section
lemma March.echo (M : March p k a b) (B : Bowed P p k e)
    (h : i+3 ≤ k) (he : dist v (p (i+1)) = dist v (p (i+2))) :
    dist v (p i) = dist v (p (i+3)) := by
  have h₁ := B.side (show i < i+1 by omega) (show i+1 < i+2 by omega) (by omega)
  rw [turn_cycle] at h₁
  have h₂ := B.side (show i+1 < i+2 by omega) (by omega) h
  have hn : p (i+1) ≠ p (i+2) := by
    intro eq
    rw [eq] at h₁
    simp [turn_cycle (p (i+2)) (p (i+2))] at h₁
  apply hinge B.sign (sign_neg B.sign) hn (dist_comm _ _)
  · rw [dist_comm,he,dist_comm]
  · rw [dist_comm,← he,dist_comm]
  · rw [dist_comm]
    exact (M.1 _ (by omega)).trans (M.1 _ (by omega)).symm
  · rw [dist_comm]
    exact (M.2 _ (by omega)).trans (M.2 _ (by omega)).symm
  · rw [turn_rev (p (i+2)) (p (i+1)),neg_mul_neg]
  rw [turn_rev (p (i+2)) (p (i+1)),neg_mul_neg]
  exact iff_of_true h₁ h₂

lemma propagate_three {F : ℕ → ℝ} (h : i+2 ≤ k)
    (hh : ∀ j, j+3 ≤ k → F (j+1) = F (j+2) → F j = F (j+3))
    (hm : F i = s ∧ F (i+1) = s ∧ F (i+2) = s)
    (hj : j ≤ k) : F j = s := by
  let C (j : ℕ) := F j = s ∧ F (j+1) = s ∧ F (j+2) = s
  have start : C 0 := by
    change C i at hm
    clear hj
    induction i with
    | zero => exact hm
    | succ i ih =>
      exact ih (by omega) ⟨(hh i (by omega) (hm.1.trans hm.2.1.symm)).trans hm.2.2,hm.1,hm.2.1⟩
  have all' (l : ℕ) (hl : l+2 ≤ k) : C l := by
    induction l with
    | zero => exact start
    | succ l ih =>
      have hg := ih (by omega)
      exact ⟨hg.2.1,hg.2.2,(hh _ hl (hg.2.1.trans hg.2.2.symm)).symm.trans hg.1⟩
  rcases j with _|_|j
  · exact start.1
  · exact start.2.1
  exact (all' _ hj).2.2

namespace BankOrder
variable (B : BankOrder X W s x y e p)
include B

lemma idx (hz : z ∈ chain W x y e) : ∃ i ≤ (bank W x y e).card, p i = z := by
  obtain ⟨i,hi,he⟩ := B.onto z hz
  rw [Leaf.chain_card] at hi
  exact ⟨i,by omega,he⟩

lemma reflect_lt (hi : i ≤ (bank W x y e).card) (_hj : j ≤ (bank W x y e).card)
    (h : along x y (p i) < along x y (p j)) : i < j := by
  rcases lt_trichotomy i j with h'|h'|h'
  · exact h'
  · exact (h.ne (congrArg (fun q => along x y (p q)) h')).elim
  exact (h.not_ge (B.rise h' hi).le).elim

lemma contact_all (T : Top X D s) (M : March p (bank W x y e).card a b)
    (hv : v ∈ X) (ht : e*turn x y v ≤ 0) (hh : 2 < (shell (chain W x y e) v s).card)
    (hz : z ∈ chain W x y e) : dist v z = s := by
  obtain ⟨u,hu,r,hr,q,hq,h₁,h₂,huv,hrv,hqv,hm⟩ :=
    (B.arch B.sign).consecutive ht (fun _ hc => B.bound _ (B.chain_sub e hc) _ hv) hh
  obtain ⟨i,hi,rfl⟩ := B.idx hu
  obtain ⟨j,hj,rfl⟩ := B.idx hr
  obtain ⟨l,hl,rfl⟩ := B.idx hq
  have h₁' := B.reflect_lt hi hj h₁
  have h₂' := B.reflect_lt hj hl h₂
  have hll : l = i+2 := by
    by_contra! he
    have ha (t) (h : i < t) (h' : t < l) : p t = p j :=
      hm _ (B.at_chain (by omega)) (B.rise h (by omega)) (B.rise h' hl)
    have he₁ := ha (i+1) (by omega) (by omega)
    have he₂ := ha (i+2) (by omega) (by omega)
    exact (B.rise (show i+1 < i+2 by omega) (by omega)).ne (congrArg _ (he₁.trans he₂.symm))
  subst l
  have he : j = i+1 := by omega
  subst j
  obtain ⟨t,ht,rfl⟩ := B.idx hz
  rw [dist_comm] at huv
  rw [dist_comm] at hrv hqv
  exact propagate_three (F := fun i => dist v (p i)) hl
    (fun _ h => M.echo (B.bowed T) h) ⟨huv,hrv,hqv⟩ ht

end BankOrder
end
end

section
variable {X W : Finset Pt} {D s e : ℝ} {m : ℕ} {x y v u z : Pt}

section
lemma bank_reverse (x y : Pt) (e : ℝ) (W : Finset Pt) :
    bank W y x (-e) = bank W x y e := by
  ext z
  simp only [mem_bank,turn_rev y x,neg_mul_neg]

namespace Balanced
variable (H : Balanced X W D s m)
include H

lemma all_on_bank (L : Leaf X W s x y) (he : e^2 = 1) (hv : v ∈ X)
    (ht : e*turn x y v ≤ 0) (hh : 2 < (shell (chain W x y e) v s).card)
    (hz : z ∈ chain W x y e) : dist v z = s := by
  obtain ⟨_,A⟩ := L.order_bank he
  obtain ⟨hk,_,_,_,M⟩ := H.row A
  rw [← hk,Nat.add_sub_cancel] at M
  exact A.contact_all H.toTop M hv ht hh hz

lemma reverse_leaf (L : Leaf X W s x y) (he : e^2 = 1)
    (hn : ∀ a ∈ bank W x y e, ∀ b ∈ W, dist a b ≠ s) :
    Leaf X W s y x := by
  refine ⟨L.flip,?_⟩
  intro u hu hyu
  by_contra hne
  have huy := (ne_of_length hyu L.positive).symm
  have hu' := fun h : u ∈ bank W x y e => hn _ h y L.right ((dist_comm _ _).trans hyu)
  have hu₀ : e*turn x y u ≤ 0 := le_of_not_gt fun h => hu' (mem_bank.mpr ⟨hu,h⟩)
  have U : Leaf X W s u y := by
    refine ⟨⟨L.positive,L.sub,hu,L.right,(dist_comm _ _).trans hyu,L.bound,L.support⟩,?_⟩
    intro z hz huz
    by_contra hnz
    have hzx : z ≠ x := by
      rintro rfl
      exact huy (L.unique _ hu ((dist_comm _ _).trans huz))
    have ht := L.cut_aux (sign_neg he) (L.sub hu) (L.sub hz) hne huy hzx hnz huz.ge
      (by rwa [neg_mul,neg_nonneg])
    rw [neg_mul,neg_lt_zero] at ht
    exact hn _ (mem_bank.mpr ⟨hz,ht⟩) u hu ((dist_comm _ _).trans huz)
  exact hne (H.held.step_injective L.right hu L.left huy.symm L.ne.symm
    ((H.opposite U).trans (H.opposite L).symm))

lemma lose_one (L : Leaf X W s x y) (he : e^2 = 1) (hv : v ∈ X) (ht : e*turn x y v ≤ 0)
    (hs : ∀ a ∈ W, dist v a = s → ∀ b ∈ W, dist a b = s → a = x ∨ dist v x ≠ s) :
    (shell (chain W x y e) v s).card ≤ 2 := by
  by_contra! hh
  have hf {t : Pt} := H.all_on_bank L he hv ht hh (z := t)
  have hx : dist v x = s := hf (mem_insert_self _ _)
  have R := H.reverse_leaf L he (by
    intro a ha b hb he'
    exact (hs a (bank_sub ha) (hf (mem_insert_of_mem ha)) b hb he').elim
      (bank_ne_left ha) (fun h => h hx))
  have hc : 2 < (shell (chain W y x (-e)) v s).card := by
    have hk := (H.row (L.order_bank he).choose_spec).1
    have hsub : bank W x y e ⊆ shell (chain W y x (-e)) v s := by
      intro a ha
      exact mem_shell.mpr ⟨mem_chain.mpr (Or.inr (by rwa [bank_reverse])),hf (mem_insert_of_mem ha)⟩
    have := card_le_card hsub
    have := H.large
    omega
  have hy := H.all_on_bank R (sign_neg he) hv (by rwa [turn_rev,neg_mul_neg]) hc
    (mem_insert_self _ _)
  exact (hs y L.right hy x L.left R.base).elim L.ne.symm (fun h => h hx)

lemma outer_limit (L : Leaf X W s x y) (hv : v ∈ X) (hv' : v ∉ W)
    (hs : ∀ a ∈ W, dist v a = s → ∀ b ∈ W, dist a b = s → a = x ∨ dist v x ≠ s) :
    (shell W v s).card ≤ 3 := by
  obtain ⟨e,he,ht⟩ : ∃ e : ℝ, e^2=1 ∧ e*turn x y v ≤ 0 := by
    rcases le_total (turn x y v) 0 with hl|hl
    · exact ⟨1,by norm_num,by simpa⟩
    exact ⟨-1,by norm_num,by simpa⟩
  have hsub : shell W v s ⊆ insert y (shell (chain W x y e) v s) := by
    intro z hz
    obtain ⟨hz,hvz⟩ := mem_shell.mp hz
    by_cases hy : z = y
    · exact mem_insert.mpr (Or.inl hy)
    refine mem_insert_of_mem (mem_shell.mpr ⟨mem_chain.mpr ?_,hvz⟩)
    by_cases hx : z = x
    · exact Or.inl hx
    have hk := L.cut_aux (sign_neg he) hv (L.sub hz) (fun h => hv' (h ▸ L.left))
      (fun h => hv' (h ▸ L.right)) hx hy hvz.ge (by rwa [neg_mul,neg_nonneg])
    rw [neg_mul,neg_lt_zero] at hk
    exact Or.inr (mem_bank.mpr ⟨hz,hk⟩)
  have := H.lose_one L he hv ht hs
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))

end Balanced
end
end

section
variable {X : Finset Pt} {D s : ℝ} {a b x y : Pt} {m : ℕ}

section
namespace Bridge
variable (G : Bridge X D s a b)
include G

lemma max_rim : 2*(smaller X D s).card ≤ (rim X D s).card := by
  have := G.exact_five
  have := G.smaller_card
  have := G.palette
  omega

lemma rails_exist : ∃ z w, Rails X D s z w := by
  obtain ⟨z,hz,_,_,_,_,_,hzb,_⟩ := G.fan_data
  obtain ⟨w,hw,_,_,_,_,_,hwa,_⟩ := G.swap.fan_data
  exact ⟨z,w,G.rails hz hw G.vb G.va hzb hwa (G.gap.le.trans_eq G.swap.ab.symm) G.active_edge⟩

lemma balanced_cap (H : Balanced X (rim X D s) D s m) : X.card ≤ 15 := by
  obtain ⟨x,y,L⟩ := G.inner_leaf G.not_dry
  have hx : x ∈ innerEnds X D s := mem_pin (rim_sub L.left) (rim_sub L.right) L.base
  have h (v) (hv : v ∈ centers X D s) : (shell (rim X D s) v s).card ≤ 3 := by
    have hv' := centers_sub hv
    refine H.outer_limit L (active_sub hv') (active_rim_out hv') ?_
    intro z hz hvz w hw hzw
    by_cases he : dist v x = s
    · exact Or.inl (card_le_one.mp (G.inner_one hv') _
        (mem_shell.mpr ⟨mem_pin (rim_sub hz) (rim_sub hw) hzw,hvz⟩) _
        (mem_shell.mpr ⟨hx,he⟩))
    exact Or.inr he
  obtain ⟨z,w,R⟩ := G.rails_exist
  have hr := R.four H G.active_edge
  have hi : distMult (rest X D) s < (innerEnds X D s).card := by
    rw [← active_eq (rest X D) s]
    exact G.forest Subset.rfl G.active_edge
  have := G.split_s
  have := G.four_centers
  have := bound_between h
  have := G.few
  have := G.many
  omega

theorem finite_palette : (smaller X D s).card ≤ 7 := by
  by_contra! h
  obtain ⟨x,y,L⟩ := G.inner_leaf G.not_dry
  have H := L.balanced G.toTop G.rim_held h G.max_rim
  have := G.balanced_cap H
  have := G.smaller_card
  have := G.palette
  omega

theorem finite_range : 13 ≤ X.card ∧ X.card ≤ 19 := by
  obtain ⟨x,y,L⟩ := G.inner_leaf G.not_dry
  have hd := G.exact_five
  have := G.finite_palette
  have := G.max_rim
  refine ⟨G.thirteen,?_⟩
  by_cases hm : 7 ≤ (smaller X D s).card
  · have := (L.equal_banks G.toTop (by norm_num : (1:ℝ)^2=1) hm G.max_rim).2
    omega
  have hp : (1:ℝ)^2 = 1 := by norm_num
  have := L.partition hp
  have := L.bank_count G.toTop hp
  have := L.bank_count G.toTop (sign_neg hp)
  omega

end Bridge
end
end

section
variable {X : Finset Pt} {D s δ t b c : ℝ} {x y z w a f u p q : Pt}

section
lemma Minimal.of_rank (T : Top X D s) (h : δ ∈ smaller X D s)
    (h₁ : rankD (smaller X D s) δ = 1) : Minimal X δ := by
  refine ⟨(mem_smaller.mp h).2.2,?_⟩
  intro d hd
  by_contra! hl
  have hs := hl.trans (T.below h)
  have h' : d ∈ smaller X D s := mem_smaller.mpr ⟨hs.ne,(hs.trans T.gap).ne,hd⟩
  have := rank_step h hl
  have := rank_pos h'
  omega

lemma Top.third_rank (T : Top X D s) (ht : t ∈ smaller X D s)
    (hr : rankD (smaller X D s) t = (smaller X D s).card) :
    Third X D s t :=
  ⟨T,ht,fun _ h => (rank_le_iff h).mp ((rank_cap _ _).trans_eq hr.symm)⟩

namespace FourBase
variable (F : FourBase X D s δ a f u p q z w)
include F

lemma first_fan (G : FirstGap X δ b) (h : 3*s ≤ 8*b) : dist a z = δ :=
  (G.cover a F.ha z (rest_sub F.rz) (active_ne_rest F.va F.rz)).resolve_right
    (fun hh => by linarith only [hh,h,F.thin.tiny F.range])

lemma rank_three (T : Third X D s t) (G : FirstGap X δ b) (h : 3*s ≤ 8*b)
    (hc : c ∈ smaller X D s) (hr : rankD (smaller X D s) c = 3) :
    c^2 ≤ (t+2*δ)*δ := by
  have hh := F.first_fan G h
  have he := F.same_width (hh.trans (F.rev.first_fan G h).symm)
  obtain ⟨h₁,h₂,h₃⟩ := F.symmetric_ranks he T
  have hm : dist a z ∈ smaller X D s :=
    mem_smaller.mpr ⟨(h₁.trans (h₂.trans F.width)).ne,(h₁.trans (h₂.trans (F.width.trans F.gap))).ne,
      realize F.ha (rest_sub F.rz) (active_ne_rest F.va F.rz)⟩
  have hn : dist z q ∈ smaller X D s :=
    mem_smaller.mpr ⟨(h₂.trans F.width).ne,(h₂.trans (F.width.trans F.gap)).ne,
      realize (rest_sub F.rz) F.hq (active_ne_rest F.vq F.rz).symm⟩
  have hp : dist f p ∈ smaller X D s :=
    mem_smaller.mpr ⟨F.width.ne,(F.width.trans F.gap).ne,realize F.hb F.hp F.bp⟩
  have hl : c ≤ dist f p := (rank_le_iff hc).mp (by
    have := rank_pos hm
    have := rank_step hn h₁
    have := rank_step hp h₂
    omega)
  have hk : D ≤ δ+s := by
    linarith only [dist_triangle a z f,F.ab,F.zb,hh]
  have hD : D ≤ t+2*δ := by linarith only [F.runner_bound T,hk]
  calc
    c^2 ≤ dist f p^2 :=
      (sq_le_sq₀ (pos_of_mem_distSet (mem_smaller.mp hc).2.2).le dist_nonneg).mpr hl
    _ = D*(D-s) := (F.symmetric he).1
    _ ≤ (t+2*δ)*δ := mul_le_mul hD (by linarith only [hk]) (sub_nonneg.mpr F.gap.le)
      (F.pos.le.trans hD)

end FourBase

lemma Bridge.hole (G : Bridge X D s a f) (T : Third X D s t)
    (hd : δ ∈ smaller X D s) (hb : b ∈ smaller X D s) (hc : c ∈ smaller X D s)
    (h₁ : rankD (smaller X D s) δ = 1) (h₂ : rankD (smaller X D s) b = 2)
    (h₃ : rankD (smaller X D s) c = 3) :
    8*b < 3*(t+δ) ∨ c^2 ≤ (t+2*δ)*δ := by
  obtain ⟨u,hu⟩ := G.missing
  have L : Lone X D s δ a f u := ⟨G,Minimal.of_rank G.toTop hd h₁,hu⟩
  obtain ⟨_,_,_,_,F⟩ := L.base
  by_cases hh : 3*s ≤ 8*b
  · exact Or.inr (F.rank_three T (T.first_ranks hd hb h₁ h₂) hh hc h₃)
  exact Or.inl (by linarith only [hh,L.runner_bound T])
end
end

section
variable {b c d f g t : ℝ}

section

structure Ladder (b c d : ℝ) : Prop where
  start : 1 < b
  inc : b < c
  last : c < d
  ceiling : b^2 ≤ 2+rt3
  two : b^2 = 1+c
  three : c^2 = 1+b*d

namespace Ladder
variable (L : Ladder b c d)
include L

lemma left : 0 < b := by linarith only [L.start]
lemma right : 0 < c := L.left.trans L.inc
lemma b_lt : b < 2 := by nlinarith only [L.ceiling,rt3_range.2]
lemma c_lt : c < 3 := by linarith only [L.ceiling,rt3_range.2,L.two]

lemma square : c*(c-2) ≤ 2 := by
  have he : c-1 ≤ rt3 := by linarith only [L.ceiling,L.two]
  have hl : 0 ≤ c-1 := by linarith only [L.start,L.inc]
  linarith only [(sq_le_sq₀ hl (hl.trans he)).mpr he,rt3_sq]

lemma fourth : d = b*(c-1) := by
  apply mul_left_cancel₀ L.left.ne'
  linarith only [L.three,congrArg (fun t => t*(c-1)) L.two]

lemma c_gt : 2 < c := by
  linarith only [L.fourth,L.last,mul_lt_mul_of_pos_right L.b_lt
    (show 0 < c-1 by linarith only [L.start,L.inc])]

lemma fifth (h : d^2 = 1+c*f) : f = c^2-c-1 := by
  apply mul_left_cancel₀ L.right.ne'
  rw [L.fourth] at h
  linarith only [h,congrArg (fun t => t*(c-1)^2) L.two]

lemma sixth (h : d^2 = 1+c*f) (j : f^2 = 1+d*g) : g = b*(c*(c-2)) := by
  apply mul_left_cancel₀ (L.right.trans L.last).ne'
  rw [L.fifth h,L.fourth] at j
  rw [L.fourth]
  linarith only [j,congrArg (fun t => t*(c-1)*c*(c-2)) L.two]

lemma check (ht : t ≤ 2*b) (hs : t+2 < c^2) :
    ¬(8*b < 3*(t+1) ∨ c^2 ≤ t+2) := by
  have hb : 3/2 < b := by nlinarith only [L.two,L.c_gt,L.left]
  exact not_or.mpr ⟨by linarith only [ht,hb],hs.not_ge⟩

lemma not_four : ¬(8*b < 3*(d+1) ∨ c^2 ≤ d+2) := by
  apply L.check
  · linarith only [L.fourth,mul_lt_mul_of_pos_left L.c_lt L.left]
  linarith only [L.fourth,mul_lt_mul_of_pos_right L.b_lt (show 0 < c-1 by linarith [L.c_gt]),
    mul_lt_mul_of_pos_left L.c_gt L.right]

lemma not_five (h : d^2 = 1+c*f) : ¬(8*b < 3*(f+1) ∨ c^2 ≤ f+2) := by
  apply L.check
  · linarith only [L.fifth h,L.square,L.two,mul_lt_mul_of_pos_left L.b_lt L.left]
  linarith only [L.fifth h,L.c_gt]

lemma not_six (h : d^2 = 1+c*f) (j : f^2 = 1+d*g) :
    ¬(8*b < 3*(g+1) ∨ c^2 ≤ g+2) := by
  apply L.check
  · linarith only [L.sixth h j,mul_le_mul_of_nonneg_left L.square L.left.le]
  linarith only [L.sixth h j,mul_lt_mul_of_pos_right L.b_lt (mul_pos L.right (sub_pos.mpr L.c_gt)),
    mul_neg_of_pos_of_neg (sub_pos.mpr L.c_gt) (show c-3 < 0 by linarith only [L.c_lt]),L.c_lt]

end Ladder
end
end

section
variable {X W : Finset Pt} {P : Finset ℝ} {D s e : ℝ} {p : ℕ → Pt} {k i j : ℕ} {a b x y : Pt}

section
def chord (p : ℕ → Pt) (i : ℕ) : ℝ := dist (p 0) (p i)

def unitChord (p : ℕ → Pt) (i : ℕ) : ℝ := chord p i / chord p 1

structure FullRow (X : Finset Pt) (D s : ℝ) (p : ℕ → Pt) (k : ℕ) (e : ℝ) : Prop
    extends Bowed (smaller X D s) p k e, Top X D s where
  full : (smaller X D s).card = k
  long : 4 ≤ k

namespace FullRow
variable (B : FullRow X D s p k e)
include B

lemma member (h : 0 < i) (hi : i ≤ k) : chord p i ∈ smaller X D s := B.color h hi

lemma index (h : i < j) (hj : j ≤ k) : tint (smaller X D s) p i j = j-i := by
  have := B.upper h hj
  have := B.lower h hj
  have := B.full
  omega

lemma initial (h : 0 < i) (hi : i ≤ k) : rankD (smaller X D s) (chord p i) = i :=
  B.index h hi

lemma shift (h : i < j) (hj : j ≤ k) : dist (p i) (p j) = chord p (j-i) :=
  rank_eq (B.color h hj) (B.member (by omega) (by omega))
    ((B.index h hj).trans (B.initial (by omega) (by omega)).symm)

lemma start_pos : 0 < chord p 1 :=
  pos_of_mem_distSet (mem_smaller.mp (B.member (by decide) (by have := B.long;omega))).2.2

lemma recurrence (hi : 2 ≤ i) (hh : i+1 ≤ k) :
    unitChord p i ^ 2 = 1 + unitChord p (i-1)*unitChord p (i+1) := by
  have hs := mul_pos_of_neg_of_neg (B.side (show 0 < 1 by decide) (by omega) hh)
    (B.side (show 0 < i by omega) (by omega) hh)
  rw [mul_mul_mul_comm,← sq,B.sign,one_mul,turn_swap (p 0) (p 1),
    turn_swap (p 0) (p i),neg_mul_neg] at hs
  have h₁ : dist (p i) (p (i+1)) = chord p 1 := by
    rw [B.shift (by omega) hh, Nat.add_sub_cancel_left]
  have h₂ : dist (p 1) (p (i+1)) = chord p i := by
    rw [B.shift (by omega) hh,Nat.add_sub_cancel]
  have hh' := symmetric_four h₁.symm h₂.symm
    (B.extend (by decide) (by omega) (by omega)) hs
  rw [B.shift (show 1 < i by omega) (by omega)] at hh'
  change chord p i ^ 2 = chord p 1 ^ 2 + chord p (i+1) * chord p (i-1) at hh'
  have hp := B.start_pos
  unfold unitChord
  field_simp
  linarith only [hh']

lemma ladder : Ladder (unitChord p 2) (unitChord p 3) (unitChord p 4) := by
  have hl := B.long
  have hp := B.start_pos
  have h (i j : ℕ) (hi : 0 < i) (hij : i < j) (hj : j ≤ k) :
      unitChord p i < unitChord p j := div_lt_div_of_pos_right (B.extend hi hij hj) hp
  have he : unitChord p 1 = 1 := div_self hp.ne'
  refine ⟨he ▸ h 1 2 (by decide) (by decide) (by omega), h 2 3 (by decide) (by decide) (by omega),
    h 3 4 (by decide) (by decide) hl, ?_, ?_, B.recurrence (i := 3) (by decide) hl⟩
  · have G := B.first_ranks (B.member (show 0 < 1 by decide) (by omega))
      (B.member (show 0 < 2 by decide) (by omega)) (B.initial (by decide) (by omega))
      (B.initial (by decide) (by omega))
    rw [unitChord,div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos hp)).mpr G.ceiling
  have H := B.recurrence (i := 2) (by decide) (by omega)
  change unitChord p 2 ^ 2 = 1 + unitChord p 1 * unitChord p 3 at H
  rwa [he,one_mul] at H

lemma hole (G : Bridge X D s a b) :
    8*unitChord p 2 < 3*(unitChord p k+1) ∨ unitChord p 3 ^ 2 ≤ unitChord p k+2 := by
  have hl := B.long
  have hp := B.start_pos
  have H := B.third_rank (B.member (show 0 < k by omega) le_rfl)
    ((B.initial (by omega) le_rfl).trans B.full.symm)
  have hh := G.hole H (B.member (show 0 < 1 by decide) (by omega))
    (B.member (show 0 < 2 by decide) (by omega)) (B.member (show 0 < 3 by decide) (by omega))
    (B.initial (by decide) (by omega)) (B.initial (by decide) (by omega))
    (B.initial (by decide) (by omega))
  unfold unitChord
  rcases hh with hh | hh
  · left; field_simp; linarith only [hh]
  right; field_simp; linarith only [hh]

lemma impossible (G : Bridge X D s a b) (hk : k ≤ 6) : False := by
  have h := B.hole G
  have L := B.ladder
  have hl := B.long
  rcases (show k = 4 ∨ k = 5 ∨ k = 6 by omega) with rfl|rfl|rfl
  · exact L.not_four h
  · exact L.not_five (B.recurrence (i := 4) (by decide) (by decide)) h
  exact L.not_six (B.recurrence (i := 4) (by decide) (by decide))
    (B.recurrence (i := 5) (by decide) (by decide)) h

end FullRow

lemma Leaf.less (L : Leaf X W s x y) (G : Bridge X D s a b) (he : e^2=1) :
    (bank W x y e).card < (smaller X D s).card := by
  by_cases h : 7 ≤ (smaller X D s).card
  · exact L.under G.toTop he h
  apply lt_of_le_of_ne (L.bank_count G.toTop he)
  intro hh
  obtain ⟨p,A⟩ := L.order_bank he
  have := G.smaller_card
  have := G.palette_six
  exact FullRow.impossible ⟨A.bowed G.toTop,G.toTop,hh.symm,by omega⟩ G (by omega)

lemma Bridge.banks (G : Bridge X D s a b) (L : Leaf X (rim X D s) s x y) (he : e^2=1) :
    (bank (rim X D s) x y e).card+1 = (smaller X D s).card ∧
      (rim X D s).card = 2*(smaller X D s).card := by
  have := L.less G he
  have := L.less G (sign_neg he)
  have := L.partition he
  have := G.max_rim
  omega

theorem Bridge.odd_size (G : Bridge X D s a b) : X.card = 2*(smaller X D s).card+5 := by
  obtain ⟨_,_,L⟩ := G.inner_leaf G.not_dry
  have := (G.banks L (by norm_num : (1:ℝ)^2=1)).2
  have := G.exact_five
  omega
end
end

section
variable {s D A B d k U V R L : ℝ} {a b p z x y : Pt}

section
lemma corner_restrict (hs : 0 < s) (hd : 0 < d) (ha : 0 < A)
    (hb : 3*A^2 < B^2) (hc : s^2*(4*A^2-B^2) ≤ 4*(A^2)^2)
    (h₀ : U < 0) (h₁ : U^2+V^2=d^2*s^2) (h₂ : 4*V^2=d^2*k^2)
    (h₃ : R^2+L^2=d^2*A^2) (h₄ : (2*R)^2 ≤ d^2*(4*A^2-B^2))
    (h₅ : d^2*A^2 ≤ 2*(U*R+V*L)) (h₆ : d^2*A^2 ≤ 2*(U*R-V*L)) :
    3*k^2 < 4*A^2 ∧ R < 0 ∧ -2*R < d*A := by
  have hp := mul_pos (sq_pos_of_pos hd) (sq_pos_of_pos ha)
  have hr : R < 0 := neg_of_mul_pos_right (by linarith only [h₅,h₆,hp] : 0 < U*R) h₀.le
  have hx : 4*R^2 < d^2*A^2 := by
    linarith only [h₄,mul_lt_mul_of_pos_left hb (sq_pos_of_pos hd)]
  have hy : 2*(U*R) ≤ 2*(d^2*A^2) := by
    apply (sq_le_sq₀ (by linarith only [h₅,h₆,hp]) (by positivity)).mp
    have hw := mul_le_mul (show U^2 ≤ d^2*s^2 by linarith only [h₁,sq_nonneg V])
      h₄ (sq_nonneg _) (by positivity)
    linarith only [hw,mul_le_mul_of_nonneg_left hc (sq_nonneg (d^2))]
  have hz : 4*V^2 * L^2 ≤ (d^2*A^2)^2 := by
    linarith only [mul_nonneg
      (show 0 ≤ d^2*A^2-2*V*L by linarith only [hy,h₆])
      (show 0 ≤ d^2*A^2+2*V*L by linarith only [hy,h₅])]
  refine ⟨?_,hr,(sq_lt_sq₀ (by linarith only [hr]) (by positivity)).mp (by
    rw [mul_pow d A];linarith only [hx])⟩
  have hv : 3*(d^2*A^2) < 4*L^2 := by linarith only [hx,h₃]
  rw [h₂] at hz
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ d^2*(d^2*A^2) by positivity)
  by_cases hk : k=0
  · rw [hk]; linarith only [sq_pos_of_pos ha,mul_pos (sq_pos_of_pos hd) hp,
      mul_pos (mul_pos (sq_pos_of_pos hd) hp) (sq_pos_of_pos ha)]
  linarith only [hz,mul_lt_mul_of_pos_left hv (mul_pos (sq_pos_of_pos hd) (sq_pos_of_ne_zero hk))]

lemma corner_geometry (hs : 0 < s) (ha : 0 < A)
    (hb : 3*A^2 < B^2) (hc : s^2*(4*A^2-B^2) ≤ 4*(A^2)^2)
    (hbp : b ≠ p) (hza : z ≠ a) (hab : dist a b = D) (hap : dist a p = D)
    (hzb : dist z b = s) (hzp : dist z p = s) (hne : dist z a^2 < D^2-s^2)
    (hzx : dist z x = A) (hzy : dist z y = A) (hxy : dist x y = B)
    (hxb : dist x b ≤ s) (hxp : dist x p ≤ s) (hr : along z a y ≤ along z a x) :
    3*dist b p^2 < 4*A^2 ∧ dist z a^2 + A^2 < dist a x^2 ∧
      dist a x^2 < dist z a^2 + A^2 + dist z a*A := by
  have hd := dist_pos.mpr hza
  obtain ⟨he,hf⟩ := diam_side hbp hza hzb hzp hab hap
  have hv := symmetric_chord hbp hza hzb hzp hab hap
  have hh := along_eq z a b
  rw [hzb,hab] at hh
  have h₀ : along z a b < 0 := by linarith only [hh,hne]
  have h₁ := coords z a b
  have h₃ := coords z a x
  rw [hzb] at h₁
  rw [hzx] at h₃
  have dot (v) (hzv : dist z v = s) (hxv : dist x v ≤ s) :
      dist z a^2 * A^2 ≤ 2*(along z a v * along z a x + turn z a v * turn z a x) := by
    rw [coord_dot]
    have hi := along_eq z v x
    rw [hzv,hzx,dist_comm v x] at hi
    linarith only [mul_le_mul_of_nonneg_left
      (show A^2 ≤ 2*along z v x by linarith only [hi,sq_cap hxv]) (sq_nonneg (dist z a))]
  have h₅ := dot b hzb hxb
  have h₆ := dot p hzp hxp
  rw [← he,← neg_eq_iff_eq_neg.mpr hf,neg_mul,← sub_eq_add_neg] at h₆
  have hn : along z a x < 0 :=
    neg_of_mul_pos_right (by linarith only [h₅,h₆,mul_pos (sq_pos_of_pos hd) (sq_pos_of_pos ha)] :
      0 < along z a b * along z a x) h₀.le
  have h₄ := cone_sq (b := a) rfl hzx hzy
  rw [hxy] at h₄
  have hl : (2*along z a x)^2 ≤ dist z a^2*(4*A^2-B^2) := by
    linarith only [h₄,mul_nonneg (sub_nonneg.mpr hr)
      (show 0 ≤ -3*along z a x-along z a y by linarith only [hr,hn])]
  have hi := along_eq z a x
  rw [hzx] at hi
  obtain ⟨h,_,h'⟩ := corner_restrict hs hd ha hb hc h₀ h₁ hv h₃ hl h₅ h₆
  exact ⟨h,by linarith only [hn,hi],by linarith only [hi,h']⟩
end
end

section
variable {X : Finset Pt} {D s δ A B : ℝ} {a b u p q z w x y : Pt}

section
lemma rank_forbid {P : Finset ℝ} {d h t : ℝ}
    (hd : d ∈ P) (hh : h ∈ P) (ht : t ∈ P) (ha : A ∈ P) (hb : B ∈ P)
    (hr : rankD P B ≤ 3) (hp : 0 < d) (hm : 0 < A) (htpos : 0 < t)
    (he : d < h) (hl : A < B) (hu : 3*A^2 < B^2)
    (hh' : 3*h^2 < 4*A^2) (h₁ : d^2+A^2 < t^2) (h₂ : t^2 < d^2+A^2+d*A) : False := by
  have hn : h < B := by nlinarith only [hu,hh',sq_pos_of_pos hm,hm,hl,hp,he]
  have hdr : rankD P d = 1 := by
    have := rank_pos hd
    have := rank_step hb hn
    have := rank_step hh he
    omega
  have hda := (rank_le_iff hd).mp (show rankD P d ≤ rankD P A by
    have := rank_pos ha
    omega)
  have htb : rankD P t < rankD P B := by
    apply rank_step hb
    nlinarith only [h₂,hu,hl,hm,hp,hda,mul_le_mul_of_nonneg_left hda hm.le]
  have hdt : rankD P d < rankD P t := by
    by_contra! h
    have ht' := (rank_le_iff ht).mp h
    linarith only [h₁,(sq_le_sq₀ htpos.le hp.le).mpr ht',sq_pos_of_pos hm]
  have hht : h = t := rank_eq hh ht (by
    have := rank_step hb hn
    have := rank_step hh he
    omega)
  have hta : rankD P A < rankD P t := rank_step ht (by
    rw [← hht] at h₁ ⊢
    nlinarith only [h₁,hm,hp,he])
  have : d = A := rank_eq hd ha (by have := rank_pos ha; omega)
  rw [this,← hht] at h₁
  linarith only [hh',h₁,sq_pos_of_pos hm]

namespace FourBase
variable (F : FourBase X D s δ a b u p q z w)
include F

lemma block_corner (ha : A ∈ smaller X D s) (hb : B ∈ smaller X D s)
    (hr : rankD (smaller X D s) B ≤ 3)
    (hu : 3*A^2 < B^2) (hc : s^2*(4*A^2-B^2) ≤ 4*(A^2)^2)
    (hx : x ∈ rim X D s) (_hy : y ∈ rim X D s)
    (hzx : dist z x = A) (hzy : dist z y = A) (hxy : dist x y = B)
    (hd : along z a y ≤ along z a x) : False := by
  have hp := pos_of_mem_distSet (mem_smaller.mp ha).2.2
  have hb' := pos_of_mem_distSet (mem_smaller.mp hb).2.2
  have hg := F.thin.short
  have hne : dist z a^2 < D^2-s^2 := by
    rw [dist_comm]
    linarith only [F.thin.linear,mul_pos F.positive hg]
  obtain ⟨h,h₁,h₂⟩ := corner_geometry F.positive hp hu hc F.bp
    (active_ne_rest F.va F.rz).symm F.ab F.ap F.zb F.zp hne hzx hzy hxy
    (F.rest_limit (rim_sub hx) F.hb) (F.rest_limit (rim_sub hx) F.hp) hd
  rw [dist_comm z a] at h₁ h₂
  have hl := F.less_both.1
  have ht : dist a x < s := by
    have hl' : dist b p < B := by nlinarith only [hu,h,hb',sq_pos_of_pos hp]
    by_cases hk : dist a z ≤ A
    · have hv : dist a x < B := by
        nlinarith only [h₂,hu,hb',hp,hg,hk,mul_le_mul_of_nonneg_right hk hp.le]
      exact hv.trans (F.below hb)
    have h₀ : dist a z ∈ smaller X D s := mem_smaller.mpr
      ⟨(hl.trans F.width).ne,(hl.trans (F.width.trans F.gap)).ne,
       realize F.ha (rest_sub F.rz) (active_ne_rest F.va F.rz)⟩
    have hh : dist b p ∈ smaller X D s := mem_smaller.mpr
      ⟨F.width.ne,(F.width.trans F.gap).ne,realize F.hb F.hp F.bp⟩
    have := rank_step h₀ (lt_of_not_ge hk)
    have := rank_step hh hl
    have := rank_step hb hl'
    have := rank_pos ha
    omega
  exact rank_forbid (mem_smaller.mpr ⟨(hl.trans F.width).ne,(hl.trans (F.width.trans F.gap)).ne,
    realize F.ha (rest_sub F.rz) (active_ne_rest F.va F.rz)⟩)
    (mem_smaller.mpr ⟨F.width.ne,(F.width.trans F.gap).ne,realize F.hb F.hp F.bp⟩)
    (mem_smaller.mpr ⟨ht.ne,(ht.trans F.gap).ne,
      realize F.ha (rim_subset hx) (active_ne_rest F.va (rim_sub hx))⟩)
    ha hb hr hg hp (dist_pos.mpr (active_ne_rest F.va (rim_sub hx))) hl
    (by nlinarith only [hu,hb',hp]) hu h h₁ h₂

theorem no_flat_corner (ha : A ∈ smaller X D s) (hb : B ∈ smaller X D s)
    (hr : rankD (smaller X D s) B ≤ 3)
    (hu : 3*A^2 < B^2) (hc : s^2*(4*A^2-B^2) ≤ 4*(A^2)^2)
    (hx : x ∈ rim X D s) (hy : y ∈ rim X D s)
    (hzx : dist z x = A) (hzy : dist z y = A) (hxy : dist x y = B) : False := by
  rcases le_total (along z a y) (along z a x) with h|h
  · exact F.block_corner ha hb hr hu hc hx hy hzx hzy hxy h
  exact F.block_corner ha hb hr hu hc hy hx hzy hzx ((dist_comm _ _).trans hxy) h

end FourBase
end
end

section

structure CleanArc (X W : Finset Pt) (s : ℝ) (x y : Pt) : Prop extends Lens X W s x y where
  free : ∀ v ∈ arc W x y, dist x v ≠ s ∧ dist y v ≠ s

variable {X W : Finset Pt} {s D : ℝ} {x y z w u v : Pt} {m : ℕ}

namespace Rails
variable (R : Rails X D s z w)
include R

lemma end_free (E : Rung X D s z x y) (h : ∀ {u v}, Rung X D s z u v → leads X D s z x y u v) :
    (CleanArc X (rim X D s) s x y ∧ w ∈ arc (rim X D s) x y) ∨
    (CleanArc X (rim X D s) s y x ∧ z ∈ arc (rim X D s) y x) := by
  have hz := single_sub R.hz
  have hw := single_sub R.hw
  have hx := inner_sub E.left
  have hy := inner_sub E.right
  have H := R.rim_held
  have ht := (H.turn_steps hz hx hy (single_ne_inner R.hz E.left)
    (single_ne_inner R.hz E.right)).mpr E.lt
  have ht' := (H.turn_steps hz hx hw (single_ne_inner R.hz E.left) R.ne).mpr (R.split E).1
  have ht'' := (H.turn_steps hz hw hy R.ne (single_ne_inner R.hz E.right)).mpr (R.split E).2
  rcases R.end_leaf E (Or.inl h) with L|L
  · right
    refine ⟨⟨L.flip,?_⟩,mem_arc.mpr ⟨hz,next_turn (next_turn ht)⟩⟩
    intro v hv
    have hm := arc_sub hv
    refine ⟨?_,fun e => (mem_arc_ne hv).1 (L.unique _ hm e)⟩
    intro he
    have hv' := mem_pin' (inner_rest E.right) (rim_sub hm) he
    have J := (R.orient E.right hv' he).resolve_left
      (fun F => (R.split E).2.not_ge (R.split F).1.le)
    have hg := lt_of_le_of_ne (h J).1 (fun i => (mem_arc_ne hv).2 (R.inj E.left J.left i).symm)
    have h₁ := (H.turn_steps hz hx hm (single_ne_inner R.hz E.left)
      (single_ne_inner R.hz J.left)).mpr hg
    have h₂ := (H.turn_steps hz hm hy (single_ne_inner R.hz J.left)
      (single_ne_inner R.hz E.right)).mpr J.lt
    have h₃ := H.trans hm hy hz hx (next_turn h₂) (next_turn (next_turn h₁))
    exact (rev_turn (mem_arc.mp hv).2).not_ge h₃.le
  left
  refine ⟨⟨L.flip,?_⟩,mem_arc.mpr ⟨hw,next_turn (next_turn (H.trans hw hy hz hx (next_turn ht'') (next_turn (next_turn ht'))))⟩⟩
  intro v hv
  have hm := arc_sub hv
  refine ⟨?_,fun e => (mem_arc_ne hv).1 (L.unique _ hm e)⟩
  intro he
  have hv' := mem_pin' (inner_rest E.left) (rim_sub hm) he
  have J := (R.orient E.left hv' he).resolve_right
    (fun F => (R.split E).1.not_ge (R.split F).2.le)
  have hg := lt_of_le_of_ne (h J).2 (fun i => (mem_arc_ne hv).2 (R.inj E.right J.right i).symm)
  have h₁ := (H.turn_steps hz hy hm (single_ne_inner R.hz E.right)
    (single_ne_inner R.hz J.right)).mpr hg
  have h₃ := next_turn (H.trans hy hm hz hx (next_turn h₁) (next_turn (next_turn ht)))
  exact (rev_turn (mem_arc.mp hv).2).not_ge h₃.le

lemma clean (G : Bridge X D s u v) :
    ∃ x y, CleanArc X (rim X D s) s x y ∧
      (z ∈ arc (rim X D s) x y ∨ w ∈ arc (rim X D s) x y) ∧
      steps (rim X D s) x y = (smaller X D s).card := by
  obtain ⟨x,y,_,_,E,_,H⟩ := R.bounds G.active_edge
  have h : ∀ {u v}, Rung X D s z u v → leads X D s z x y u v :=
    fun {_ _} F => (H F).1
  have hs : steps (rim X D s) x y = (smaller X D s).card ∧
      steps (rim X D s) y x = (smaller X D s).card := by
    have ht := R.rim_held.complement (inner_sub E.left) (inner_sub E.right)
      (ne_of_length E.edge R.positive)
    rcases R.end_leaf E (Or.inl h) with L|L
    · obtain ⟨h₁,h₂⟩ := G.banks L (by norm_num : (-1:ℝ)^2 = 1)
      change steps (rim X D s) x y = _ at h₁
      omega
    obtain ⟨h₁,h₂⟩ := G.banks L (by norm_num : (-1:ℝ)^2 = 1)
    change steps (rim X D s) y x = _ at h₁
    omega
  rcases R.end_free E h with hh|hh
  · exact ⟨x,y,hh.1,Or.inr hh.2,hs.1⟩
  exact ⟨y,x,hh.1,Or.inl hh.2,hs.2⟩

end Rails
end

section
variable {X W : Finset Pt} {s D : ℝ} {x y z : Pt} {p : ℕ → Pt} {i j m : ℕ}

section
def closedArc (W : Finset Pt) (x y : Pt) := insert x (insert y (arc W x y))

namespace CleanArc
variable (C : CleanArc X W s x y)
include C

lemma closed_sub : closedArc W x y ⊆ W :=
  insert_subset_iff.mpr ⟨C.left,insert_subset_iff.mpr ⟨C.right,arc_sub⟩⟩

lemma front_leaf : Leaf X (closedArc W x y) s x y := by
  refine ⟨⟨C.positive,C.closed_sub.trans C.sub,mem_insert_self _ _,
    mem_insert_of_mem (mem_insert_self _ _),C.base,
    fun _ hz => C.bound _ (C.closed_sub hz),fun _ hz => C.support _ (C.closed_sub hz)⟩,?_⟩
  intro t ht h
  rcases mem_insert.mp ht with rfl|hh
  · exact (ne_of_length h C.positive rfl).elim
  exact (mem_insert.mp hh).resolve_right (fun ht' => (C.free t ht').1 h)

lemma back_leaf : Leaf X (closedArc W x y) s y x := by
  refine ⟨C.front_leaf.flip,?_⟩
  intro t ht h
  refine (mem_insert.mp ht).resolve_right ?_
  intro hh
  rcases mem_insert.mp hh with rfl|hh
  · exact ne_of_length h C.positive rfl
  exact (C.free t hh).2 h

omit C in
lemma closed_mem (h : z ∈ arc W x y) : z ∈ arc (closedArc W x y) x y :=
  mem_arc.mpr ⟨mem_insert_of_mem (mem_insert_of_mem h),(mem_arc.mp h).2⟩

lemma rising (T : Top X D s) {u v : Pt} (hu : u ∈ arc W x y) (hv : v ∈ arc W x y)
    (ht : 0 < turn x u v) : along x y u < along x y v := by
  obtain ⟨q,A⟩ := C.front_leaf.order_bank (by norm_num : (-1:ℝ)^2=1)
  obtain ⟨i,hi,hi',rfl⟩ := A.number (closed_mem hu)
  obtain ⟨j,hj,hj',rfl⟩ := A.number (closed_mem hv)
  apply A.rise _ hj'
  rcases lt_trichotomy i j with h|h|h
  · exact h
  · subst j
    simp at ht
  have hh := (A.bowed T).side hj h hi'
  rw [A.start,neg_one_mul,neg_lt_zero] at hh
  exact ((rev_turn (next_turn hh)).not_ge (next_turn ht).le).elim

end CleanArc

structure ArcWalk (X W : Finset Pt) (D s : ℝ) (p : ℕ → Pt) (m : ℕ) : Prop
    extends Walk W p, CleanArc X W s (p 0) (p m) where
  top : Top X D s
  width : m < W.card

namespace ArcWalk
variable (A : ArcWalk X W D s p m)
include A

lemma mid (hi : 0 < i) (hi' : i < m) : p i ∈ arc W (p 0) (p m) :=
  mem_arc.mpr ⟨A.toWalk.mem _,A.order hi hi' (by have := A.width;omega)⟩

lemma locate (hz : z ∈ arc W (p 0) (p m)) : ∃ i, 0 < i ∧ i < m ∧ p i = z := by
  have h := A.held.steps_lt (A.toWalk.mem _) (arc_sub hz) (A.toWalk.mem _) (mem_arc.mp hz).2
  obtain ⟨i,hi,hi',rfl⟩ := A.onto 0 (arc_sub hz)
  have h₁ : 0 < i := Nat.pos_of_ne_zero fun e => (mem_arc_ne hz).1 (congrArg _ e)
  have h₂ : 0 < m := Nat.pos_of_ne_zero fun e => A.ne (congrArg _ e.symm)
  rw [(A.step h₁ hi').2,(A.step h₂ (by have := A.width;omega)).2] at h
  exact ⟨i,h₁,by omega,rfl⟩

lemma rise (hij : i < j) (hj : j ≤ m) : along (p 0) (p m) (p i) < along (p 0) (p m) (p j) := by
  have hw := A.width
  rcases hj.eq_or_lt with rfl|hj
  · rw [along_last]
    exact strict_along_right (A.left_le (A.sub (A.toWalk.mem _))) (A.step hij (by omega)).1.symm
  by_cases hi : i = 0
  · subst i
    rw [along_first]
    exact strict_along (A.right_le (A.sub (A.toWalk.mem _))) (A.step hij (by omega)).1
  exact A.rising A.top (A.mid (by omega) (by omega)) (A.mid (by omega) hj)
    (A.order (by omega) hij (by omega))

end ArcWalk
end

section
abbrev subPalette (X : Finset Pt) (D : ℝ) := (distSet X).erase D

lemma Top.sub_card (T : Top X D s) :
    (subPalette X D).card = (smaller X D s).card+1 :=
  (card_erase_add_one (mem_erase.mpr ⟨T.gap.ne,T.runner⟩)).symm

lemma Top.kept (T : Top X D s) {d : ℝ} (hd : d ∈ subPalette X D)
    (hl : rankD (subPalette X D) d < (subPalette X D).card) :
    d ∈ smaller X D s ∧ rankD (smaller X D s) d = rankD (subPalette X D) d := by
  have h : d < s := by
    by_contra! he
    have ht : (subPalette X D).filter (· ≤ d) = subPalette X D := by
      apply filter_true_of_mem
      intro r hr
      by_cases h' : r=s
      · rwa [h']
      exact ((T.below (mem_erase.mpr ⟨h',hr⟩)).trans_le he).le
    rw [rankD,ht] at hl
    omega
  refine ⟨mem_erase.mpr ⟨h.ne,hd⟩,?_⟩
  unfold rankD
  congr 1
  ext r
  simp only [mem_filter,smaller,mem_erase,subPalette]
  grind

namespace ArcWalk
variable (A : ArcWalk X W D s p m)
include A

lemma front_mem (hi : i < m) :
    p i ∈ chain (closedArc W (p 0) (p m)) (p 0) (p m) (-1) := by
  by_cases h : i=0
  · exact mem_chain.mpr (Or.inl (congrArg _ h))
  exact mem_insert_of_mem (CleanArc.closed_mem (A.mid (by omega) hi))

lemma back_mem (hi : 0 < i) (hi' : i ≤ m) :
    p i ∈ chain (closedArc W (p 0) (p m)) (p m) (p 0) 1 := by
  rcases hi'.eq_or_lt with h|h
  · exact mem_chain.mpr (Or.inl (congrArg _ h))
  exact mem_insert_of_mem (by rw [bank_flip];exact CleanArc.closed_mem (A.mid hi h))

lemma fall (hij : i < j) (hj : j ≤ m) :
    along (p m) (p 0) (p j) < along (p m) (p 0) (p i) := by
  rw [along_rev (p 0),along_rev (p 0)]
  exact sub_lt_sub_left (A.rise hij hj) _

lemma bowed : Bowed (subPalette X D) p m (-1) := by
  have H := A.front_leaf.arch (by norm_num : (-1:ℝ)^2=1)
  have K := A.back_leaf.arch (by norm_num : (1:ℝ)^2=1)
  have hw := A.width
  have hxy := A.base
  refine ⟨by norm_num,?_,?_,?_,?_⟩
  · intro i j k hij hjk hk
    rw [neg_one_mul,neg_lt_zero]
    exact A.order hij hjk (by omega)
  · intro i j hij hj
    refine mem_erase.mpr ⟨((A.bound _ (A.mem i) _ (A.sub (A.mem j))).trans_lt A.top.gap).ne,
      realize (A.sub (A.mem _)) (A.sub (A.mem _)) (A.step hij (by omega)).1⟩
  · intro i j k hij hjk hk
    by_cases hi : i=0
    · subst i
      rcases hk.eq_or_lt with rfl|hk
      · rw [A.base]
        exact lt_of_le_of_ne (A.bound _ A.left _ (A.sub (A.mem j))) (A.free _ (A.mid hij hjk)).1
      exact H.grow_right (A.front_mem (by omega)) (A.front_mem (by omega)) (A.front_mem hk)
        (A.rise hij (by omega)) (A.rise hjk hk.le)
    rw [dist_comm (p i),dist_comm (p i)]
    exact K.grow_left (A.back_mem (by omega) hk) (A.back_mem (by omega) (by omega))
      (A.back_mem (by omega) (by omega)) (A.fall hjk hk) (A.fall hij (by omega))
  intro i j k hij hjk hk
  rcases hk.eq_or_lt with rfl|hk
  · by_cases hi : i=0
    · subst i
      rw [A.base,dist_comm]
      exact lt_of_le_of_ne (A.bound _ A.right _ (A.sub (A.mem j))) (A.free _ (A.mid hij hjk)).2
    rw [dist_comm (p j),dist_comm (p i)]
    exact K.grow_right (A.back_mem (by omega) le_rfl) (A.back_mem (by omega) (by omega))
      (A.back_mem (by omega) (by omega)) (A.fall hjk le_rfl) (A.fall hij (by omega))
  exact H.grow_left (A.front_mem (by omega)) (A.front_mem (by omega)) (A.front_mem hk)
    (A.rise hij (by omega)) (A.rise hjk hk.le)

end ArcWalk
end
end

section
variable {A B s D C E : ℝ} {p : ℕ → Pt} {k i : ℕ} {P : Finset ℝ}

section
lemma hinge_invariant (h : 0 < C) (h₁ : A*(C^2+E^2) = A^3+B*C*E)
    (h₂ : E^2 = A^2+C*s) : A*(E^2+s^2) = A^3+B*E*s := by
  apply mul_left_cancel₀ h.ne'
  linarith only [congrArg (fun v => s*v) h₁,congrArg (fun v => A*(C-s)*v) h₂]

lemma regular_bend (ha : 0 < A) (hab : A < B) (hac : A < C) (hh : B < 2*A)
    (h₁ : B^2 = A^2+A*C) (h₂ : C^2 = A^2+B*E) (he : C < E) : 3*A^2 < B^2 := by
  have hb := ha.trans hab
  have hid : A*E = B*(C-A) := by
    apply mul_left_cancel₀ hb.ne'
    linarith only [congrArg (fun v => v*(C-A)) h₁,congrArg (fun v => A*v) h₂]
  have h := hac.le
  linarith only [hid,h₁,mul_lt_mul_of_pos_left he ha,mul_le_mul_of_nonneg_right hh.le
      (sub_nonneg.mpr h)]

namespace March
variable (M : March p k A B) (H : Bowed P p k (-1))
include M H

lemma series (hi : 2 ≤ i) (hk : i+1 ≤ k) :
    chord p i ^ 2 = A^2+chord p (i-1)*chord p (i+1) := by
  have ho (u v w) (h : u<v) (h' : v<w) (hw : w ≤ k) : 0 < turn (p u) (p v) (p w) := by
    simpa only [neg_one_mul,neg_lt_zero] using H.side h h' hw
  have h₁ := M.by_span ho (i := 0) (j := 1) (n := i) (by omega) (by omega)
  rw [Nat.zero_add,Nat.add_comm 1] at h₁
  have h₂ := M.by_span ho (i := 1) (j := 0) (n := i-1) (by omega) (by omega)
  rw [show 1+(i-1) = i by omega,Nat.zero_add] at h₂
  have h := symmetric_four ((M.1 0 (by omega)).trans (M.1 i hk).symm) h₁
    (H.extend (by decide) (by omega) (by omega))
    (mul_pos_of_neg_of_neg (by rw [turn_swap];exact neg_neg_of_pos (ho _ _ _ (by decide) (by omega) hk))
      (by rw [turn_swap];exact neg_neg_of_pos (ho _ _ _ (by omega) (by omega) hk)))
  unfold chord
  rw [h,h₂,M.1 0 (by omega),mul_comm (dist (p 0) (p (i+1)))]

lemma invariant (ha : 0 < A) (hi : 1 ≤ i) (hk : i+1 ≤ k) :
    A*(chord p i ^ 2 + chord p (i+1)^2) = A^3+B*chord p i*chord p (i+1) := by
  have h1 : chord p 1 = A := M.1 0 (by omega)
  induction i, hi using Nat.le_induction with
  | base =>
    have h2 : chord p 2 = B := M.2 0 (by omega)
    rw [h1,show (1:ℕ)+1=2 by decide,h2]
    ring
  | succ i hi ih =>
    have hp : 0 < chord p i := by
      rcases hi.eq_or_lt with rfl|h
      · rwa [h1]
      exact ha.trans (h1.symm.trans_lt (H.extend (by decide) h (by omega)))
    exact hinge_invariant hp (ih (by omega)) (M.series H (i := i+1) (by omega) hk)

theorem bend (ha : 0 < A) (hk : 4 ≤ k) (he : chord p k = s) :
    3*A^2 < B^2 ∧ s^2*(4*A^2-B^2) ≤ 4*(A^2)^2 := by
  have h1 : chord p 1 = A := M.1 0 (by omega)
  have h2 : chord p 2 = B := M.2 0 (by omega)
  have hb := h1.symm.trans_lt ((H.extend (show 0 < 1 by decide)
    (show 1<2 by decide) (by omega)).trans_eq h2)
  have hh : B < 2*A := by
    have ht := H.side (show 0<1 by decide) (show 1<2 by decide) (by omega)
    have hs := strict_triangle (show turn (p 0) (p 2) (p 1) ≠ 0 from (show turn (p 0) (p 2) (p 1) < 0 by rwa [turn_swap,← neg_one_mul]).ne)
    change chord p 2 < _ at hs
    rw [h2,M.1 0 (by omega),M.1 1 (by omega)] at hs
    linarith only [hs]
  have h₁ : chord p 2 ^2=A^2+chord p 1*chord p 3 := M.series H (by decide) (by omega)
  have h₂ : chord p 3 ^2=A^2+chord p 2*chord p 4 := M.series H (by decide) hk
  rw [h1,h2] at h₁
  rw [h2] at h₂
  refine ⟨regular_bend ha hb (h1.symm.trans_lt (H.extend (by decide) (by decide) (by omega))) hh h₁ h₂ (H.extend (by decide) (by decide) hk),?_⟩
  have hh' := M.invariant H ha (i := k-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega),he] at hh'
  linarith only [congrArg (fun v => 4*A*v) hh',sq_nonneg (2*A*chord p (k-1)-B*s)]

end March
end
end

section

structure MarkedRow (X : Finset Pt) (D s : ℝ) (p : ℕ → Pt) (m : ℕ) : Prop
    extends ArcWalk X (rim X D s) D s p m where
  long : 4 ≤ m
  exact_size : (smaller X D s).card = m
  mark : ∃ δ a b u v q z w, FourBase X D s δ a b u v q z w ∧
    z ∈ arc (rim X D s) (p 0) (p m)

variable {X : Finset Pt} {D s A B δ : ℝ} {a b u v q z w : Pt} {p : ℕ → Pt} {m i j r : ℕ}

lemma Bridge.marked (G : Bridge X D s a b) :
    ∃ p, MarkedRow X D s p (smaller X D s).card := by
  obtain ⟨δ,u,L⟩ := G.lone
  obtain ⟨v,q,z,w,F⟩ := L.base
  have R := G.rails F.hz F.hw G.vb G.va F.zb F.wa (G.gap.le.trans_eq G.swap.ab.symm) G.active_edge
  obtain ⟨x,y,C,hm,hs⟩ := R.clean G
  have hl : 4 ≤ (smaller X D s).card := by have := G.smaller_card; have := G.palette_six;omega
  have hw := G.max_rim
  obtain ⟨p,H,hp⟩ := G.rim_held.walk (by omega) C.left
  have he := H.find C.right (i := 0) (j := (smaller X D s).card)
    (hp.symm ▸ C.ne) (by omega) (by omega) (by rw [hp,hs,Nat.sub_zero])
  refine ⟨p,⟨H,by rwa [hp,he],G.toTop,by omega⟩,hl,rfl,?_⟩
  rw [hp,he]
  rcases hm with h|h
  · exact ⟨_,_,_,_,_,_,_,_,F,h⟩
  exact ⟨_,_,_,_,_,_,_,_,F.rev,h⟩

namespace MarkedRow
variable (M : MarkedRow X D s p m)
include M

lemma card : (subPalette X D).card = m+1 := M.top.sub_card.trans (by rw [M.exact_size])

lemma law : ColorLaw m (tint (subPalette X D) p) := by
  simpa using M.bowed.law_block M.card.le (n := 0) (m := m) (by omega)

lemma gap {t : ℝ} (hd : δ ∈ subPalette X D) (ht : t ∈ subPalette X D)
    (h₁ : rankD (subPalette X D) δ = 1) (h₂ : rankD (subPalette X D) t = 2) :
    FirstGap X δ t := by
  have := M.card
  have := M.long
  obtain ⟨hd,ed⟩ := M.top.kept hd (by omega)
  obtain ⟨ht,et⟩ := M.top.kept ht (by omega)
  exact M.top.first_ranks hd ht (ed.trans h₁) (et.trans h₂)

theorem nonuniform (H : March p m A B) : False := by
  have hl := M.long
  have hh := M.card
  have h₁ := M.bowed.upper (show 0 < 1 by decide) (by omega)
  have h₂ := M.bowed.upper (show 0 < 2 by decide) (by omega)
  have ha := M.bowed.color (show 0 < 1 by decide) (by omega)
  have hb := M.bowed.color (show 0 < 2 by decide) (by omega)
  have e₁ : dist (p 0) (p 1) = A := H.1 0 (by omega)
  have e₂ : dist (p 0) (p 2) = B := H.2 0 (by omega)
  unfold tint at h₁ h₂
  rw [e₁] at ha h₁
  rw [e₂] at hb h₂
  obtain ⟨ha,_⟩ := M.top.kept ha (by omega)
  obtain ⟨hb,hr⟩ := M.top.kept hb (by omega)
  obtain ⟨hu,hc⟩ := H.bend M.bowed (pos_of_mem_distSet (mem_smaller.mp ha).2.2) hl M.base
  obtain ⟨_,_,_,_,_,_,z,_,F,hz⟩ := M.mark
  obtain ⟨i,hi,hi',rfl⟩ := M.locate hz
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact F.no_flat_corner ha hb (by omega) hu hc (M.mem i) (M.mem (i+2))
    ((dist_comm _ _).trans (H.1 _ (by omega))) (H.1 _ hi') (H.2 _ hi')

lemma unlevel (hr : LevelRow (tint (subPalette X D) p) m r) : False := by
  obtain ⟨_,_,_,_,H⟩ := M.bowed.pace M.card.le (by have := M.long;omega) hr
    (fun _ h => pos_of_mem_distSet (mem_erase.mp h).2)
  exact M.nonuniform H

lemma stroke (H : SteepRow (tint (subPalette X D) p) m)
    (hi : i+1 < m) : falls (slope3 (p 0) (p m) (-1) (p i) (p (i+1)))
      (slope3 (p 0) (p m) (-1) (p (i+1)) (p (i+2))) := by
  obtain ⟨j,hj,h₁,h₂⟩ := H.1
  have K := M.bowed.low_knot hj h₁ h₂
  have G := M.gap K.1 K.2.1 K.2.2.1 K.2.2.2.1
  apply falls_of_chord M.bowed.sign M.ne (M.rise (by omega) (by omega)) (M.rise (by omega) (by omega))
    (M.bowed.side (by omega) (by omega) (by omega))
  exact stroke_bound G K (M.bowed.color (by omega) (by omega)) (M.bowed.color (by omega) (by omega))
    (M.bowed.color (by omega) (by omega)) (H.2 i hi)

lemma seven (h : m = 7) : False := by
  subst m
  rcases M.law.seven with h|h|h
  · exact M.unlevel h
  · exact M.unlevel h
  exact turn_budget (fun i => slope3 (p 0) (p 7) (-1) (p i) (p (i+1))) (fun i hi => M.stroke h (by omega))

end MarkedRow

theorem Bridge.seventeen (G : Bridge X D s a b) :
    X.card = 13 ∨ X.card = 15 ∨ X.card = 17 := by
  obtain ⟨_,H⟩ := G.marked
  have := H.long
  have : (smaller X D s).card ≠ 7 := H.seven
  have := G.odd_size
  have := G.finite_palette
  omega
end

section

structure Rolling (a b g : ℝ) : Prop where
  pos : 0 < a
  twice : 2*a ≤ b
  four : b < 4*a
  root : 0 < g
  sq : g^2 = b*(4*a-b)

variable {a b g P T : ℝ}

namespace Rolling
variable (R : Rolling a b g)
include R

lemma larger : 0 < b := by linarith only [R.pos,R.twice]

lemma low_low (h : P^2 + T^2 = a*a) (hP : 2*P ≤ b-2*a) :
    g*T ≤ b*a-b*P := by
  have ha := R.pos
  have hb := R.larger
  have hp : 0 < a-P := by linarith only [hP,R.four]
  have he : (g*T)^2 ≤ (b*a-b*P)^2 := by
    rw [mul_pow,R.sq]
    linarith only [congrArg (fun v => b*(4*a-b)*v) h,
      mul_nonneg (show 0 ≤ 2*a*b*(a-P) by positivity)
        (show 0 ≤ b-2*a-2*P by linarith only [hP])]
  have hh : 0 ≤ b*a-b*P := by rw [← mul_sub];positivity
  exact le_of_not_gt fun ht => ((sq_lt_sq₀ hh (hh.trans ht.le)).mpr ht).not_ge he

lemma mixed (h : P^2+T^2 = a*b) (hP : 2*a*P ≤ b*(b-3*a)) :
    g*T ≤ b*a-(b-2*a)*P ∧ g*T ≤ (b-2*a)*b-b*P := by
  have ha := R.pos
  have hb := R.larger
  have hh : 0 ≤ b-2*a := by linarith only [R.twice]
  have hp : 0 < b-2*P := by
    apply pos_of_mul_pos_right _ ha.le
    linarith only [hP,mul_pos hb (sub_pos.mpr R.four)]
  have hq : 0 ≤ (b-2*P)*(b*(b-3*a)-2*a*P) :=
    mul_nonneg hp.le (sub_nonneg.mpr hP)
  have hc := mul_pos (mul_pos hb (show 0 < b-a by linarith only [ha,R.twice])) (sub_pos.mpr R.four)
  have h₁ : 0 < b*a-(b-2*a)*P := by
    apply pos_of_mul_pos_right _ ha.le
    linarith only [hc,mul_le_mul_of_nonneg_left hP hh]
  have h₂ : 0 < (b-2*a)*b-b*P := by
    apply pos_of_mul_pos_right _ ha.le
    linarith only [hc,mul_le_mul_of_nonneg_left hP hb.le]
  constructor
  · by_contra! ht
    have he := (sq_lt_sq₀ h₁.le (h₁.trans ht).le).mpr ht
    rw [mul_pow,R.sq] at he
    linarith only [he,congrArg (fun v => b*(4*a-b)*v) h,mul_nonneg ha.le hq]
  by_contra! ht
  have he := (sq_lt_sq₀ h₂.le (h₂.trans ht).le).mpr ht
  rw [mul_pow,R.sq] at he
  linarith only [he,congrArg (fun v => b*(4*a-b)*v) h,mul_nonneg hb.le hq]

def coeff (a b L : ℝ) : ℝ := if L = a then b else b-2*a

omit R in
lemma small : coeff a b a = b := if_pos rfl
lemma big : coeff a b b = b-2*a := if_neg (by linarith only [R.pos,R.twice])

lemma size {L : ℝ} (h : L=a ∨ L=b) : (g^2 + coeff a b L ^ 2)*L = 4*a^2*b := by
  rcases h with rfl|rfl
  · rw [R.sq,small];ring
  rw [R.sq,R.big];ring

end Rolling
end

section
variable {a b g L K C P T : ℝ} {x y u v w : Pt}

section
namespace Rolling

def compatible (a b L K C : ℝ) : Prop :=
  (L=a ∧ K=a ∧ C=b) ∨ (((L=a ∧ K=b) ∨ (L=b ∧ K=a)) ∧ a*C ≤ (b-a)^2)

lemma compatible.sides (h : compatible a b L K C) : (L=a ∨ L=b) ∧ (K=a ∨ K=b) := by
  rcases h with ⟨h,h',_⟩|⟨h|h,_⟩ <;> grind

def dx (x y u v : Pt) := along x y v - along x y u
def dy (x y u v : Pt) := turn x y v - turn x y u
def shift (a b : ℝ) (x y u v : Pt) := coeff a b (dist u v^2) * dy x y u v

lemma dev (x y u v w : Pt) :
    turn u v w * dy x y u v =
      dx x y u v * (-along v u w) - dx x y v w * dist u v^2 ∧
    turn u v w * dy x y v w =
      dx x y u v * dist v w^2 - dx x y v w * (-along v u w) := by
  simp only [dx,dy,turn,det2,along,inner_pt,PiLp.sub_apply,dist_sq_pt]
  constructor <;> ring

variable (R : Rolling a b g)
include R

lemma coeff_bound (h : compatible a b L K C) (hP : P^2+T^2 = L*K) (hc : 2*P = C-L-K) :
    g*T ≤ coeff a b L*L-coeff a b K*P ∧ g*T ≤ coeff a b K*K-coeff a b L*P := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨⟨e,f⟩|⟨e,f⟩,h⟩
  · rw [small]
    exact ⟨R.low_low hP (by linarith only [hc]),R.low_low hP (by linarith only [hc])⟩
  · subst L K
    rw [small,R.big]
    exact R.mixed hP (by linarith only [h,congrArg (fun v => a*v) hc])
  subst L K
  rw [small,R.big]
  rw [mul_comm b a] at hP
  exact (R.mixed hP (by linarith only [h,congrArg (fun v => a*v) hc])).symm

lemma adjacent (h : compatible a b (dist u v^2) (dist v w^2) (dist u w^2))
    (ht : 0 < turn u v w) (h₁ : 0 < dx x y u v) (h₂ : 0 < dx x y v w) :
    g*(dx x y u v + dx x y v w) ≤ shift a b x y v w - shift a b x y u v := by
  have hk := coords v u w
  rw [dist_comm v u,turn_rev v u,neg_sq] at hk
  have hp := along_eq v u w
  rw [dist_comm v u] at hp
  obtain ⟨hl,hr⟩ := R.coeff_bound h (T := turn u v w) (P := -along v u w)
    (by rwa [neg_sq]) (by linarith only [hp])
  apply le_of_mul_le_mul_left _ ht
  unfold shift
  obtain ⟨hx,hy⟩ := dev x y u v w
  linarith only [mul_le_mul_of_nonneg_left hl h₂.le,mul_le_mul_of_nonneg_left hr h₁.le,
    congrArg (fun z => coeff a b (dist u v^2)*z) hx,congrArg (fun z => coeff a b (dist v w^2)*z) hy]

lemma single (h : dist u v ^2 = a ∨ dist u v^2 = b) (x y : Pt) :
    (g*dx x y u v + shift a b x y u v)^2 ≤ 4*a^2*b*dist x y^2 ∧
    (g*dx x y u v - shift a b x y u v)^2 ≤ 4*a^2*b*dist x y^2 := by
  have he : (g^2 + coeff a b (dist u v^2)^2)*(dx x y u v ^ 2 + dy x y u v ^ 2)
      = 4*a^2*b*dist x y^2 := by
    unfold dx dy
    rw [coords_dist, dist_comm v u,← mul_assoc,mul_right_comm,R.size h]
  unfold shift
  constructor
  · linarith only [he,sq_nonneg (g*dy x y u v-coeff a b (dist u v^2)*dx x y u v)]
  linarith only [he,sq_nonneg (g*dy x y u v+coeff a b (dist u v^2)*dx x y u v)]

end Rolling
end
end

section
variable {X : Finset Pt} {D s a b g L K C : ℝ} {p : ℕ → Pt} {m : ℕ}

section
namespace Rolling

lemma collect {u v : ℕ → ℝ} (h : ∀ i, i < m → g*(u (i+1)-u i + (u (i+2)-u (i+1))) ≤
    v (i+1)-v i) :
    2*g*(u (m+1)-u 0) ≤ (g*(u 1-u 0)-v 0) + (g*(u (m+1)-u m)+v m) := by
  induction m with
  | zero => linarith
  | succ m ih =>
    linarith only [ih (fun i hi => h i (by omega)),h m (by omega)]

lemma finish (R : Rolling a b g) (hs : 0 < s)
    (h₁ : L^2 ≤ 4*a^2*b*s^2) (h₂ : K^2 ≤ 4*a^2*b*s^2)
    (h : 2*g*s^2 ≤ L+K) : s^2*(4*a-b) ≤ 4*a^2 := by
  have hg := R.root
  have hp : 0 ≤ 2*g*s^2 := by positivity
  have he := (sq_le_sq₀ hp (hp.trans h)).mpr h
  rw [mul_pow,mul_pow,R.sq] at he
  apply le_of_mul_le_mul_left _ (mul_pos R.larger (sq_pos_of_pos hs))
  linarith only [he,h₁,h₂,sq_nonneg (L-K)]

theorem width (R : Rolling a b g) (M : MarkedRow X D s p m)
    (h : ∀ i, i+1 < m → compatible a b (dist (p i) (p (i+1))^2)
      (dist (p (i+1)) (p (i+2))^2) (dist (p i) (p (i+2))^2)) :
    s^2*(4*a-b) ≤ 4*a^2 := by
  have hl := M.long
  have hw := M.width
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  let x := p 0
  let y := p (m+1)
  have ht : dist x y = s := M.base
  have h₁ := (R.single (h 0 (by omega)).sides.1 x y).2
  have h₂ := (R.single (h (m-1) (by omega)).sides.2 x y).1
  rw [show m-1+1=m by omega,show m-1+2=m+1 by omega] at h₂
  rw [ht] at h₁ h₂
  have hh := collect (m := m) (g := g) (u := fun i => along x y (p i))
    (v := fun i => shift a b x y (p i) (p (i+1))) (fun i hi =>
      R.adjacent (h i (by omega)) (M.order (by omega) (by omega) (by omega))
        (sub_pos.mpr (M.rise (by omega) (by omega))) (sub_pos.mpr (M.rise (by omega) (by omega))))
  have he : along x y (p (m+1)) = s^2 := (along_last x y).trans (congrArg (·^2) ht)
  have hf : along x y (p 0) = 0 := along_first x y
  refine R.finish M.positive h₁ h₂ ?_
  unfold dx
  rw [he,hf] at hh ⊢
  linarith only [hh]

end Rolling
end
end

section
variable {a b c d : ℝ} {x y z u v : Pt}

section
lemma joined_triangles (h₁ : dist x y = a) (h₂ : dist y z = a) (h₃ : dist z u = b)
    (h₄ : dist x z = b) (h₅ : dist y u = c) (h₆ : dist x u = d)
    (ht : c^2 = a^2+b*d) (hb : 0 < b) (ha : 0 < a) (hl : a < c)
    (hd : d < 2*b) (hd' : 0 < d) : a*c = b^2-a^2 := by
  have hxy := along_eq x z y
  have hxu := along_eq x z u
  have hyu := along_eq x y u
  rw [h₁,h₄,dist_comm z y,h₂] at hxy
  rw [h₄,h₆,h₃] at hxu
  rw [h₁,h₆,h₅,ht] at hyu
  have hx : along x z y = b^2/2 := by linarith only [hxy]
  have hv : along x z u = d^2/2 := by linarith only [hxu]
  have he : along x y u = (d^2-b*d)/2 := by linarith only [hyu]
  have A := coords x z y
  have B := coords x z u
  have C := coord_dot x z y u
  rw [h₄,h₁,hx] at A
  rw [h₄,h₆,hv] at B
  rw [h₄,hx,hv,he] at C
  have U : turn x z y^2 = b^2*a^2-b^4/4 := by linarith only [A]
  have V : turn x z u^2 = b^2*d^2-d^4/4 := by linarith only [B]
  have W : turn x z y * turn x z u = b^2*d*(d-2*b)/4 := by linarith only [C]
  have E := (mul_pow (turn x z y) (turn x z u) 2)
  rw [U,V,W] at E
  have h : 2*a^2*b + a^2*d = b^3 := by
    apply mul_left_cancel₀ (mul_pos (mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos hd'))
      (sub_pos.mpr hd)).ne'
    linarith only [E]
  have hf : 0 ≤ b^2-a^2 := by
    apply nonneg_of_mul_nonneg_left _ hb
    linarith only [h,mul_pos (sq_pos_of_pos ha) hd',mul_pos (sq_pos_of_pos ha) hb]
  apply (sq_eq_sq₀ (mul_pos ha (ha.trans hl)).le hf).mp
  rw [mul_pow,ht]
  linarith only [congrArg (fun v => v*b) h]

lemma mixed_span (h₁ : dist x y = a) (h₂ : dist y z = a)
    (h₃ : dist z u = b) (h₄ : dist u v = a) (h₅ : dist x z = b)
    (h₆ : dist y u = c) (h₇ : dist z v = c) (h₈ : dist x u = d)
    (h₉ : dist y v = d) (ht : turn x z u ≠ 0)
    (hv : 0 < turn y z v * turn y u v)
    (ha : 0 < a) (hb : 0 < b) (hl : a < c) (hd : 0 < d) :
    a*c = b^2-a^2 := by
  have h := symmetric_four (h₂.trans h₄.symm) (h₆.trans h₇.symm)
    (by rwa [h₂,h₆]) (by rwa [turn_swap y v z,turn_swap y v u,neg_mul_neg])
  rw [h₆,h₂,h₉,h₃,mul_comm d b] at h
  have hk := strict_triangle (show turn x u z ≠ 0 by rwa [turn_swap,neg_ne_zero])
  rw [h₈,h₅,h₃] at hk
  exact joined_triangles h₁ h₂ h₃ h₅ h₆ h₈ h hb ha hl (by linarith only [hk]) hd
end
end

section
variable {X : Finset Pt} {D s a b c d t : ℝ} {p : ℕ → Pt} {i j k m : ℕ} {P : Finset ℝ}

section
lemma rank_all (hi : 0 < i) (hi' : i ≤ P.card) : ∃ a ∈ P, rankD P a = i := by
  have H : Set.InjOn (rankD P) (P : Set ℝ) := fun _ hx _ hy he => rank_eq hx hy he
  have h : P.image (rankD P) ⊆ Ico 1 (P.card+1) := by
    intro n hn
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hn
    exact mem_Ico.mpr ⟨rank_pos hr,Nat.lt_succ_of_le (rank_cap _ _)⟩
  have he := eq_of_subset_of_card_le h (by rw [card_image_of_injOn H,Nat.card_Ico];omega)
  exact mem_image.mp (he.symm ▸ (mem_Ico.mpr ⟨hi,Nat.lt_succ_of_le hi'⟩ : i ∈ Ico 1 (P.card+1)))

structure FourRanks (X : Finset Pt) (D s : ℝ) (p : ℕ → Pt) (m : ℕ) (a b c d : ℝ) : Prop
    extends MarkedRow X D s p m where
  a_mem : a ∈ subPalette X D
  b_mem : b ∈ subPalette X D
  c_mem : c ∈ subPalette X D
  d_mem : d ∈ subPalette X D
  ra : rankD (subPalette X D) a = 1
  rb : rankD (subPalette X D) b = 2
  rc : rankD (subPalette X D) c = 3
  rd : rankD (subPalette X D) d = 4

lemma MarkedRow.colors (M : MarkedRow X D s p m) : ∃ a b c d, FourRanks X D s p m a b c d := by
  have := M.card
  have := M.long
  obtain ⟨a,ha,ra⟩ := rank_all (P := subPalette X D) (show 0 < 1 by decide) (by omega)
  obtain ⟨b,hb,rb⟩ := rank_all (P := subPalette X D) (show 0 < 2 by decide) (by omega)
  obtain ⟨c,hc,rc⟩ := rank_all (P := subPalette X D) (show 0 < 3 by decide) (by omega)
  obtain ⟨d,hd,rd⟩ := rank_all (P := subPalette X D) (show 0 < 4 by decide) (by omega)
  exact ⟨a,b,c,d,M,ha,hb,hc,hd,ra,rb,rc,rd⟩

namespace FourRanks
variable (F : FourRanks X D s p m a b c d)
include F

lemma gap₁ : FirstGap X a b := F.gap F.a_mem F.b_mem F.ra F.rb
lemma pos : 0 < a := F.gap₁.positive
lemma ab : a < b := F.gap₁.gap
lemma bc : b < c := lt_of_not_ge fun h =>
  (by have := rank_mono (subPalette X D) h;have := F.rb;have := F.rc;omega)
lemma cd : c < d := lt_of_not_ge fun h =>
  (by have := rank_mono (subPalette X D) h;have := F.rc;have := F.rd;omega)

lemma small {r : ℕ} (h : t ∈ subPalette X D) (hr : rankD (subPalette X D) t = r) (hl : r ≤ 4) :
    t ∈ smaller X D s ∧ rankD (smaller X D s) t = r := by
  obtain ⟨hh,he⟩ := F.top.kept h (by have := F.card;have := F.long;omega)
  exact ⟨hh,he.trans hr⟩

lemma least : Minimal X a := by
  have h := F.small F.a_mem F.ra (by decide)
  exact Minimal.of_rank F.top h.1 h.2

lemma base_four : ∃ u v x y z q w, FourBase X D s a u v x y q z w ∧
    z ∈ arc (rim X D s) (p 0) (p m) := by
  obtain ⟨δ,u,v,x,y,q,z,w,B,h⟩ := F.mark
  have he : δ = a := le_antisymm (B.minD.first _ F.least.occurs) (F.least.first _ B.minD.occurs)
  exact ⟨_,_,_,_,_,_,_,he ▸ B,h⟩

lemma tiny : 8*a < 3*s := by
  obtain ⟨_,_,_,_,_,_,_,B,_⟩ := F.base_four
  exact B.tiny

lemma value (hij : i < j) (hj : j ≤ m) (h : t ∈ subPalette X D)
    (hr : tint (subPalette X D) p i j = rankD (subPalette X D) t) : dist (p i) (p j) = t :=
  rank_eq (F.bowed.color hij hj) h hr

lemma at_a (hij : i < j) (hj : j ≤ m) (hr : tint (subPalette X D) p i j = 1) :
    dist (p i) (p j) = a := F.value hij hj F.a_mem (hr.trans F.ra.symm)

lemma at_b (hij : i < j) (hj : j ≤ m) (hr : tint (subPalette X D) p i j = 2) :
    dist (p i) (p j) = b := F.value hij hj F.b_mem (hr.trans F.rb.symm)

lemma at_c (hij : i < j) (hj : j ≤ m) (hr : tint (subPalette X D) p i j = 3) :
    dist (p i) (p j) = c := F.value hij hj F.c_mem (hr.trans F.rc.symm)

lemma at_d (hij : i < j) (hj : j ≤ m) (hr : tint (subPalette X D) p i j = 4) :
    dist (p i) (p j) = d := F.value hij hj F.d_mem (hr.trans F.rd.symm)

end FourRanks
end
end

section
variable {X : Finset Pt} {D s a b c d : ℝ} {p : ℕ → Pt} {m i j : ℕ}

section
def Strokes (r : Pigment) (m : ℕ) := ∀ i, i+1 < m → Stroke r i

lemma rolling_numerics (G : FirstGap X a b) (ht : 8*a < 3*s)
    (h : s^2*(4*a^2-b^2) ≤ 4*(a^2)^2) :
    55*a^2 < 16*b^2 ∧ 10*s < 39*a ∧ 3*s ≤ 8*b := by
  have ha := G.positive
  have hb := ha.trans G.gap
  have hs : 0 < s := by linarith only [ht,ha]
  have hr : rt3 < 26/15 := by nlinarith only [rt3_sq]
  have hh : 4/15*a^2 < 4*a^2-b^2 := by
    linarith only [G.ceiling,mul_lt_mul_of_pos_right hr (sq_pos_of_pos ha)]
  have hh' : 0 < 4*a^2-b^2 := lt_trans (by positivity) hh
  have h₁ : 55*a^2 < 16*b^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
    linarith only [h,mul_lt_mul_of_pos_right
      ((sq_lt_sq₀ (by positivity) (by positivity)).mpr ht) hh']
  have h₂ : 10*s < 39*a := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
    linarith only [h,mul_lt_mul_of_pos_left hh (sq_pos_of_pos hs),sq_pos_of_pos (sq_pos_of_pos ha)]
  exact ⟨h₁,h₂,by nlinarith only [h₁,h₂,ha,hb]⟩

namespace FourRanks
variable (F : FourRanks X D s p m a b c d)
include F

lemma rolling (he : a*c ≤ b^2-a^2) :
    Rolling (a^2) (b^2) (Real.sqrt (b^2*(4*a^2-b^2))) := by
  have ha := F.pos
  have hb := ha.trans F.ab
  have hl : b^2 < 4*a^2 := by
    linarith only [F.gap₁.ceiling,mul_lt_mul_of_pos_right rt3_range.2 (sq_pos_of_pos ha)]
  have ht := mul_pos (sq_pos_of_pos hb) (sub_pos.mpr hl)
  exact ⟨sq_pos_of_pos ha,by linarith only [he,mul_lt_mul_of_pos_left (F.ab.trans F.bc) ha],
    hl,Real.sqrt_pos.mpr ht,Real.sq_sqrt ht.le⟩

lemma step_type (he : a*c ≤ b^2-a^2)
    (S : Strokes (tint (subPalette X D) p) m) (hi : i+1 < m) :
    Rolling.compatible (a^2) (b^2) (dist (p i) (p (i+1))^2)
      (dist (p (i+1)) (p (i+2))^2) (dist (p i) (p (i+2))^2) := by
  have hu : a^2*c^2 ≤ (b^2-a^2)^2 := by
    rw [← mul_pow]
    have ht := mul_pos F.pos (F.pos.trans (F.ab.trans F.bc))
    exact (sq_le_sq₀ ht.le (ht.le.trans he)).mpr he
  rcases S i hi with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · rw [F.at_a (by omega) (by omega) h₁,F.at_a (by omega) (by omega) h₂,
      F.at_b (by omega) (by omega) h₃]
    exact Or.inl ⟨rfl,rfl,rfl⟩
  · rw [F.at_a (by omega) (by omega) h₁,F.at_b (by omega) (by omega) h₂,
      F.at_c (by omega) (by omega) h₃]
    exact Or.inr ⟨Or.inl ⟨rfl,rfl⟩,hu⟩
  rw [F.at_b (by omega) (by omega) h₁,F.at_a (by omega) (by omega) h₂,
    F.at_c (by omega) (by omega) h₃]
  exact Or.inr ⟨Or.inr ⟨rfl,rfl⟩,hu⟩

lemma near_ceiling (h : 3*s ≤ 8*b) : c^2 ≤ (s+2*a)*a := by
  obtain ⟨_,_,_,_,_,_,_,B,_⟩ := F.base_four
  obtain ⟨t,T⟩ := B.third_top
  have hc := F.small F.c_mem F.rc (by decide)
  have hr := B.rank_three T F.gap₁ h hc.1 hc.2
  exact hr.trans (mul_le_mul_of_nonneg_right (by linarith only [T.lt]) F.pos.le)

lemma no_strokes (he : a*c = b^2-a^2) (S : Strokes (tint (subPalette X D) p) m) : False := by
  have h := (F.rolling he.le).width F.toMarkedRow (fun _ hi => F.step_type he.le S hi)
  obtain ⟨h₁,h₂,h₃⟩ := rolling_numerics F.gap₁ F.tiny h
  have ha := F.pos
  have hc : 39*a < 16*c := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [he,h₁]
  have hv := F.near_ceiling h₃
  linarith only [hv,(sq_lt_sq₀ (by positivity) (by linarith only [ha,hc])).mpr hc,
    mul_lt_mul_of_pos_right h₂ ha,sq_pos_of_pos ha]

end FourRanks
end
end

section
variable {X : Finset Pt} {D s a b c d : ℝ} {p : ℕ → Pt} {m i j k l t r : ℕ}

section

def LowRun (R : Pigment) (m r : ℕ) : Prop :=
  ∃ i, i+3 ≤ m ∧ R i (i+1) = 1 ∧ R (i+1) (i+2) = 1 ∧ R (i+2) (i+3) = 1 ∧
    R i (i+2) = 2 ∧ R (i+1) (i+3) = 2 ∧ R i (i+3) = r

def MixedRun (R : Pigment) (m : ℕ) : Prop :=
  ∃ i j k l t, (i < j ∧ j < k ∧ k < l ∧ l < t ∧ t ≤ m ∨ t < l ∧ l < k ∧ k < j ∧ j < i ∧ i ≤ m) ∧
    swatch R i j = 1 ∧ swatch R j k = 1 ∧ swatch R k l = 2 ∧ swatch R l t = 1 ∧
    swatch R i k = 2 ∧ swatch R j l = 3 ∧ swatch R k t = 3 ∧
    swatch R i l = 4 ∧ swatch R j t = 4

def RigidRun (R : Pigment) (m : ℕ) :=
  (LowRun R m 3 ∨ MixedRun R m) ∧ Strokes R m

namespace FourRanks
variable (F : FourRanks X D s p m a b c d)
include F

lemma order4 (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l ≤ m) :
    0 < turn (p i) (p l) (p j) * turn (p i) (p l) (p k) := by
  have := F.width
  rw [turn_swap (p i) (p l) (p j),turn_swap (p i) (p l) (p k),neg_mul_neg]
  exact mul_pos (F.order hij (by omega) (by omega)) (F.order (by omega) hkl (by omega))

lemma low {x : ℝ} (hx : x ∈ subPalette X D)
    (H : LowRun (tint (subPalette X D) p) m (rankD (subPalette X D) x)) :
    a*x = b^2-a^2 := by
  obtain ⟨i,hi,h₁,h₂,h₃,h₄,h₅,h₆⟩ := H
  have k₁ := F.at_a (by omega) (by omega) h₁
  have k₂ := F.at_a (by omega) (by omega) h₂
  have k₃ := F.at_a (by omega) (by omega) h₃
  have k₄ := F.at_b (by omega) (by omega) h₄
  have k₅ := F.at_b (by omega) (by omega) h₅
  have k₆ := F.value (by omega) (by omega) hx h₆
  have h := symmetric_four (k₁.trans k₃.symm) (k₄.trans k₅.symm)
    (by rw [k₁,k₄];exact F.ab) (F.order4 (by omega) (by omega) (by omega) hi)
  rw [k₁,k₂,k₄,k₆] at h
  linarith only [h]

lemma pick {x : ℝ} (hne : i ≠ j) (hi : i ≤ m) (hj : j ≤ m) (hx : x ∈ subPalette X D)
    (hr : swatch (tint (subPalette X D) p) i j = rankD (subPalette X D) x) :
    dist (p i) (p j) = x := by
  rw [swatch_tint] at hr
  refine rank_eq ?_ hx hr
  rcases hne.lt_or_gt with h|h
  · exact F.bowed.color h hj
  rw [dist_comm];exact F.bowed.color h hi

set_option maxHeartbeats 600000 in
lemma mixed (H : MixedRun (tint (subPalette X D) p) m) :
    a*c = b^2-a^2 := by
  obtain ⟨i,j,k,l,t,h,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := H
  have hw := F.width
  have hu : turn (p i) (p k) (p l) ≠ 0 := by
    rcases h with h|h
    · exact (F.order (by omega) (by omega) (by omega)).ne'
    rw [turn_rev,neg_ne_zero,← turn_cycle (p l)]
    exact (F.order (by omega) (by omega) (by omega)).ne'
  have hv : 0 < turn (p j) (p k) (p t) * turn (p j) (p l) (p t) := by
    rcases h with h|h
    · exact mul_pos (F.order (by omega) (by omega) (by omega)) (F.order (by omega) (by omega) (by omega))
    rw [turn_rev,turn_rev (p j),neg_mul_neg,← turn_cycle (p t) (p k),← turn_cycle (p t) (p l)]
    exact mul_pos (F.order (by omega) (by omega) (by omega)) (F.order (by omega) (by omega) (by omega))
  exact mixed_span
    (F.pick (by omega) (by omega) (by omega) F.a_mem (h₁.trans F.ra.symm))
    (F.pick (by omega) (by omega) (by omega) F.a_mem (h₂.trans F.ra.symm))
    (F.pick (by omega) (by omega) (by omega) F.b_mem (h₃.trans F.rb.symm))
    (F.pick (by omega) (by omega) (by omega) F.a_mem (h₄.trans F.ra.symm))
    (F.pick (by omega) (by omega) (by omega) F.b_mem (h₅.trans F.rb.symm))
    (F.pick (by omega) (by omega) (by omega) F.c_mem (h₆.trans F.rc.symm))
    (F.pick (by omega) (by omega) (by omega) F.c_mem (h₇.trans F.rc.symm))
    (F.pick (by omega) (by omega) (by omega) F.d_mem (h₈.trans F.rd.symm))
    (F.pick (by omega) (by omega) (by omega) F.d_mem (h₉.trans F.rd.symm))
    hu hv F.pos (F.pos.trans F.ab) (F.ab.trans F.bc) ((F.pos.trans F.ab).trans (F.bc.trans F.cd))

lemma rigid (H : RigidRun (tint (subPalette X D) p) m) : False := by
  apply F.no_strokes _ H.2
  rcases H.1 with h|h
  · exact F.low F.c_mem (by rwa [F.rc])
  exact F.mixed h

end FourRanks
end
end

end
end Erdos132.First
