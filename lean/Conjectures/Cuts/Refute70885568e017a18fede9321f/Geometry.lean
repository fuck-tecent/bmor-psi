import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

-- Affine inequalities, dyadic chord trees, and concatenation of rows.

-- The geometric construction is adapted from Jeck Lim, Everywhere unbalanced
-- point sets in the plane, Hexagon 2612.02568v1, Sections 2 through 7.
-- We only need existence at each width, so we do not optimize the size.
noncomputable section
namespace Kup
open Finset
open scoped Classical

abbrev Pt := ℝ × ℝ
abbrev Wire := ℝ × ℝ
def atX (l : Wire) (x : ℝ) : ℝ := l.1*x+l.2
def gap (l : Wire) (p : Pt) : ℝ := atX l p.1 - p.2
def sec (p q : Pt) : ℝ := (q.2-p.2)/(q.1-p.1)
def thru (p : Pt) (m : ℝ) : Wire := (m,p.2-m*p.1)
def link (p q : Pt) : Wire := thru p (sec p q)
def H (x : ℝ) : Pt := (x,x)
def topLine : Wire := (1,0)

def Chain (V : Finset Pt) : Prop := Set.InjOn Prod.fst (↑V : Set Pt)
def Bend (V : Finset Pt) (lo hi : ℝ) : Prop :=
  Chain V ∧
  (∀ p ∈ V, ∀ q ∈ V, p.1 < q.1 → lo < sec p q ∧ sec p q < hi) ∧
  (∀ p ∈ V, ∀ q ∈ V, ∀ r ∈ V, p.1 < q.1 → q.1 < r.1 → sec q r < sec p q)

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {u v w z : Pt} {l m : Wire} {a b x : ℝ}

theorem thru_fst (p : Pt) (a : ℝ) : (thru p a).1 = a := rfl
theorem link_fst (p q : Pt) : (link p q).1 = sec p q := rfl
theorem sec_flip (p q : Pt) : sec p q = sec q p := by
  unfold sec
  rw [← neg_sub q.2,← neg_sub q.1,neg_div_neg_eq]

theorem eq_sec (h : u.1 ≠ v.1) : sec u v * (v.1 - u.1) = v.2 - u.2 :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)

theorem gap_zero (p : Pt) (a : ℝ) : gap (thru p a) p = 0 := by
  simp only [gap,atX,thru]
  ring

theorem gap_link_l (p q : Pt) : gap (link p q) p = 0 := gap_zero _ _
theorem gap_link_r (h : u.1 ≠ v.1) : gap (link u v) v = 0 := by
  simp only [gap,atX,link,thru]
  linarith [eq_sec h]

theorem gap_inc (l : Wire) (h : u.1 ≠ v.1) :
    gap l v - gap l u = (l.1-sec u v)*(v.1-u.1) := by
  unfold gap atX
  linarith [eq_sec h]

theorem gap_cmp (l : Wire) (h : u.1 < v.1) :
    (gap l u < gap l v ↔ sec u v < l.1) ∧
    (gap l v < gap l u ↔ l.1 < sec u v) ∧
    (gap l u = gap l v ↔ l.1 = sec u v) := by
  have hp : 0 < v.1-u.1 := by linarith
  have hg := gap_inc l h.ne
  constructor
  · rw [← sub_pos, hg, mul_pos_iff_of_pos_right hp, sub_pos]
  constructor
  · rw [← sub_neg, hg, ← neg_pos,← neg_mul, mul_pos_iff_of_pos_right hp, neg_pos, sub_neg]
  · rw [eq_comm,← sub_eq_zero,hg,mul_eq_zero,or_iff_left hp.ne',sub_eq_zero]

theorem gap_up (h : u.1 < v.1) (hm : sec u v < l.1) : gap l u < gap l v :=
  (gap_cmp l h).1.mpr hm

theorem gap_down (h : u.1 < v.1) (hm : l.1 < sec u v) : gap l v < gap l u :=
  (gap_cmp l h).2.1.mpr hm

theorem gap_thru_ext (h : gap l u = 0) : thru u l.1 = l := by
  refine Prod.ext rfl ?_
  change u.2 - l.1*u.1 = l.2
  unfold gap atX at h
  linarith

theorem link_eq (h : u.1 < v.1) (hu : gap l u = 0) (hv : gap l v = 0) :
    link u v = l := by
  have he := (gap_cmp l h).2.2.mp (hu.trans hv.symm)
  rw [link,← he,gap_thru_ext hu]

theorem gap_ext (h : u.1 < v.1) (ha : gap l u = gap m u) (hb : gap l v = gap m v) :
    l = m := by
  have hh : (l.1-m.1)*(v.1-u.1) = 0 := by unfold gap atX at *; linarith
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by linarith))
  refine Prod.ext he ?_
  unfold gap atX at ha
  rw [he] at ha
  linarith

theorem gap_of_sec (h : u.1 < v.1) (hh : gap l u = 0) : gap l v = 0 ↔ l.1 = sec u v := by
  rw [← (gap_cmp l h).2.2,hh,eq_comm]

theorem sec_lt (h : u.1 < v.1) : sec u v < a ↔ v.2 - u.2 < a * (v.1-u.1) :=
  div_lt_iff₀ (by linarith)

theorem lt_sec (h : u.1 < v.1) : a < sec u v ↔ a * (v.1-u.1) < v.2 - u.2 :=
  lt_div_iff₀ (by linarith)

theorem sec_le (h : u.1 < v.1) : sec u v ≤ a ↔ v.2 - u.2 ≤ a * (v.1-u.1) :=
  div_le_iff₀ (by linarith)

theorem le_sec (h : u.1 < v.1) : a ≤ sec u v ↔ a * (v.1-u.1) ≤ v.2 - u.2 :=
  le_div_iff₀ (by linarith)

theorem sec_join_lt (hu : u.1 < v.1) (hv : v.1 < w.1)
    (h : sec u v < a) (h' : sec v w < a) : sec u w < a := by
  rw [sec_lt (hu.trans hv)]
  linarith [(sec_lt hu).mp h,(sec_lt hv).mp h']

theorem lt_sec_join (hu : u.1 < v.1) (hv : v.1 < w.1)
    (h : a < sec u v) (h' : a < sec v w) : a < sec u w := by
  rw [lt_sec (hu.trans hv)]
  linarith [(lt_sec hu).mp h,(lt_sec hv).mp h']

theorem sec_fall (hu : u.1 < v.1) (hv : v.1 < w.1) (h : sec v w < sec u v) :
    sec v w < sec u w ∧ sec u w < sec u v := by
  constructor
  · rw [lt_sec (hu.trans hv)]
    linarith [(lt_sec hu).mp h,eq_sec hv.ne]
  · rw [sec_lt (hu.trans hv)]
    linarith [(sec_lt hv).mp h,eq_sec hu.ne]

theorem sec_rise (hu : u.1 < v.1) (hv : v.1 < w.1) (h : sec u v < sec v w) :
    sec u v < sec u w ∧ sec u w < sec v w := by
  constructor
  · rw [lt_sec (hu.trans hv)]
    linarith [(lt_sec hv).mp h,eq_sec hu.ne]
  · rw [sec_lt (hu.trans hv)]
    linarith [(sec_lt hu).mp h,eq_sec hv.ne]

theorem atX_between (ha : atX l a ≤ atX m a) (hb : atX l b ≤ atX m b)
    (hx : a ≤ x) (hy : x ≤ b) : atX l x ≤ atX m x := by
  unfold atX at *
  rcases le_total l.1 m.1 with hl | hl
  · linarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hx)]
  · linarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hy)]

theorem atX_between_lt (ha : atX l a ≤ atX m a) (hb : atX l b ≤ atX m b)
    (hne : l ≠ m) (hx : a < x) (hy : x < b) : atX l x < atX m x := by
  unfold atX at *
  rcases lt_trichotomy l.1 m.1 with hl|hl|hl
  · linarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hx)]
  · have h : l.2 ≠ m.2 := fun h => hne (Prod.ext hl h)
    rw [hl] at ha ⊢
    linarith [lt_of_le_of_ne (by linarith : l.2 ≤ m.2) h]
  · linarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hy)]

theorem hit_between (hu : gap l u < gap m u) (hv : gap m v < gap l v) (ht : u.1 < v.1) :
    ∃ p : Pt, u.1 < p.1 ∧ p.1 < v.1 ∧ gap l p = 0 ∧ gap m p = 0 := by
  have h : Continuous (fun x => atX l x - atX m x) := by unfold atX; fun_prop
  unfold gap at hu hv
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo ht.le h.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (atX l u.1-atX m u.1) (atX l v.1-atX m v.1)
       from ⟨by linarith,by linarith⟩)
  exact ⟨(x,atX l x),hx.1,hx.2,sub_self _,sub_eq_zero.mpr (sub_eq_zero.mp he).symm⟩

theorem split_sec (ht : u.1 < v.1) (ha : sec u v < a) (hb : b < sec u v) :
    ∃ p : Pt, u.1 < p.1 ∧ p.1 < v.1 ∧ sec u p = a ∧ sec p v = b := by
  have h₁ := gap_down (l:=thru v b) ht hb
  have h₂ := gap_up (l:=thru u a) ht ha
  rw [gap_zero] at h₁ h₂
  obtain ⟨p,hp,hp',hl,hr⟩ := hit_between ((gap_zero u a).trans_lt h₁)
    (lt_of_eq_of_lt (gap_zero v b) h₂) ht
  exact ⟨p,hp,hp',((gap_cmp (thru u a) hp).2.2.mp ((gap_zero u a).trans hl.symm)).symm,
    ((gap_cmp (thru v b) hp').2.2.mp (hr.trans (gap_zero v b).symm)).symm⟩

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

abbrev Chord := Pt × Pt
def wire (e : Chord) : Wire := link e.1 e.2
def weight (k : ℕ) := 2^k - 1
def carries (V : Finset Pt) (p q : Pt) : Finset Pt :=
  V.filter fun v => p.1 ≤ v.1 ∧ v.1 ≤ q.1
def inside (E : Finset Chord) (p q : Pt) : Finset Chord :=
  E.filter fun e => p.1 ≤ e.1.1 ∧ e.2.1 ≤ q.1
def Next (V : Finset Pt) (p q : Pt) : Prop :=
  p ∈ V ∧ q ∈ V ∧ p.1 < q.1 ∧ ∀ r ∈ V, p.1 < r.1 → r.1 < q.1 → False

-- Each full block has two subtrees and the chord of the entire interval.
inductive Tree : ℕ → Pt → Pt → Finset Pt → Finset Chord → Prop
  | leaf {u v : Pt} (h : u.1 < v.1) : Tree 1 u v {u,v} {(u,v)}
  | split {k : ℕ} {u v w : Pt} {V U : Finset Pt} {A B : Finset Chord}
      (l : Tree k u v V A) (r : Tree k v w U B) :
      Tree (k+1) u w (V ∪ U) (insert (u,w) (A ∪ B))

-- An outside line must have constant strict sign on the open part.
def Clear (l : Wire) (p q : Pt) (V : Finset Pt) : Prop :=
  (∀ v ∈ V, 0 ≤ gap l v ∧ (p.1 < v.1 → v.1 < q.1 → 0 < gap l v)) ∨
  (∀ v ∈ V, gap l v ≤ 0 ∧ (p.1 < v.1 → v.1 < q.1 → gap l v < 0))

def Upper (V : Finset Pt) : Prop :=
  ∀ p ∈ V, ∀ q ∈ V, ∀ r ∈ V, p.1 < q.1 → q.1 < r.1 → sec q r < sec p q
def Lower (V : Finset Pt) : Prop :=
  ∀ p ∈ V, ∀ q ∈ V, ∀ r ∈ V, p.1 < q.1 → q.1 < r.1 → sec p q < sec q r

def JoinOK (E : Finset Chord) (p : Pt) : Prop :=
  (∀ e ∈ E, ∀ f ∈ E, e.2 = p → f.1 = p → (wire e).1 < (wire f).1) ∨
  (∀ e ∈ E, ∀ f ∈ E, e.2 = p → f.1 = p → (wire f).1 < (wire e).1)

variable {k : ℕ} {u v w z : Pt} {V U : Finset Pt} {E A B : Finset Chord} {e : Chord}
theorem weight_succ (k : ℕ) : weight (k+1) = weight k + weight k + 1 := by
  have h : 1 ≤ 2^k := Nat.one_le_pow k 2 (by decide)
  unfold weight
  rw [pow_succ]
  omega

theorem Tree.left (T : Tree k u v V E) : u ∈ V := by
  induction T with
  | leaf _ => simp
  | split _ _ h _ => exact mem_union_left _ h
theorem Tree.right (T : Tree k u v V E) : v ∈ V := by
  induction T with
  | leaf _ => simp
  | split _ _ _ h => exact mem_union_right _ h
theorem Tree.lt (T : Tree k u v V E) : u.1 < v.1 := by
  induction T with
  | leaf h => exact h
  | split _ _ h g => exact h.trans g
theorem Tree.root (T : Tree k u v V E) : (u,v) ∈ E := by
  cases T <;> simp
theorem Tree.box (T : Tree k u v V E) (hz : z ∈ V) : u.1 ≤ z.1 ∧ z.1 ≤ v.1 := by
  induction T with
  | leaf h =>
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> exact ⟨by linarith,by linarith⟩
  | split l r hl hr =>
    rcases mem_union.mp hz with h|h
    · exact ⟨(hl h).1,(hl h).2.trans r.lt.le⟩
    · exact ⟨l.lt.le.trans (hr h).1,(hr h).2⟩

theorem Tree.edge (T : Tree k u v V E) (he : e ∈ E) :
    e.1 ∈ V ∧ e.2 ∈ V ∧ e.1.1 < e.2.1 := by
  induction T with
  | leaf h =>
    rw [mem_singleton] at he
    subst e
    exact ⟨by simp,by simp,h⟩
  | split l r hl hr =>
    rcases mem_insert.mp he with rfl|h
    · exact ⟨mem_union_left _ l.left,mem_union_right _ r.right,l.lt.trans r.lt⟩
    rcases mem_union.mp h with a|a
    · exact ⟨mem_union_left _ (hl a).1,mem_union_left _ (hl a).2.1,(hl a).2.2⟩
    · exact ⟨mem_union_right _ (hr a).1,mem_union_right _ (hr a).2.1,(hr a).2.2⟩

theorem Tree.chain (T : Tree k u v V E) : Chain V := by
  induction T with
  | leaf h =>
    intro a ha b hb hab
    simp only [mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | rfl | exfalso; linarith
  | @split k u v w V U A B l r hl hr =>
    have cross {a b : Pt} (ha : a ∈ V) (hb : b ∈ U) (he : a.1 = b.1) : a = b := by
      have hg := (l.box ha).2
      have hh := (r.box hb).1
      exact (hl ha l.right (by linarith)).trans (hr r.left hb (by linarith))
    intro a ha b hb hab
    simp only [mem_coe,mem_union] at ha hb
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact hl ha hb hab
    · exact cross ha hb hab
    · exact (cross hb ha hab.symm).symm
    · exact hr ha hb hab

theorem Tree.in_box (T : Tree k u v V E) (he : e ∈ E) :
    u.1 ≤ e.1.1 ∧ e.1.1 < e.2.1 ∧ e.2.1 ≤ v.1 :=
  ⟨(T.box (T.edge he).1).1,(T.edge he).2.2,(T.box (T.edge he).2.1).2⟩

theorem Tree.separate (l : Tree k u v V A) (r : Tree k v w U B) : Disjoint A B := by
  apply disjoint_left.mpr
  intro e h g
  have ha := l.in_box h
  have hb := r.in_box g
  linarith

theorem Tree.outside (l : Tree k u v V A) (r : Tree k v w U B) : (u,w) ∉ A ∪ B := by
  intro h
  rcases mem_union.mp h with a|a
  · exact r.lt.not_ge (l.in_box a).2.2
  · exact l.lt.not_ge (r.in_box a).1

theorem Tree.size (T : Tree k u v V E) : E.card = weight k := by
  induction T with
  | leaf _ => simp [weight]
  | split l r hl hr =>
    rw [card_insert_of_notMem (l.outside r),card_union_of_disjoint (l.separate r),
      hl,hr,weight_succ]

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {u v w p q r : Pt} {V U : Finset Pt} {k : ℕ} {E : Finset Chord} {e : Chord}

@[simp] theorem mem_carries : r ∈ carries V u v ↔ r ∈ V ∧ u.1 ≤ r.1 ∧ r.1 ≤ v.1 :=
  mem_filter
@[simp] theorem mem_inside : e ∈ inside E u v ↔ e ∈ E ∧ u.1 ≤ e.1.1 ∧ e.2.1 ≤ v.1 :=
  mem_filter

theorem Chain.eq (h : Chain V) (hu : u ∈ V) (hv : v ∈ V) (e : u.1 = v.1) : u = v :=
  h hu hv e
theorem Chain.sub (h : Chain V) (hs : U ⊆ V) : Chain U :=
  fun _ ha _ hb he => h (hs ha) (hs hb) he

theorem Next.none (h : Next V u v) (hr : r ∈ V) : r.1 ≤ u.1 ∨ v.1 ≤ r.1 :=
  or_iff_not_imp_left.mpr fun hr' => le_of_not_gt (h.2.2.2 r hr (not_le.mp hr'))

theorem Next.lm (h : Next V u v) : u ∈ V := h.1
theorem Next.rm (h : Next V u v) : v ∈ V := h.2.1
theorem Next.lt (h : Next V u v) : u.1 < v.1 := h.2.2.1

theorem Next.mono (h : Next V u v) (hs : U ⊆ V) (hu : u ∈ U) (hv : v ∈ U) : Next U u v :=
  ⟨hu,hv,h.lt,fun w hw => h.2.2.2 w (hs hw)⟩

theorem step_after (hu : u ∈ V) (hv : v ∈ V) (hlt : u.1 < v.1) :
    ∃ p, Next V u p ∧ p.1 ≤ v.1 := by
  let S := V.filter (fun p => u.1 < p.1)
  have h : v ∈ S := mem_filter.mpr ⟨hv,hlt⟩
  obtain ⟨p,hp,hmin⟩ := exists_min_image S Prod.fst ⟨v,h⟩
  have e := mem_filter.mp hp
  exact ⟨p,⟨hu,e.1,e.2,fun w hw h₁ h₂ => (hmin _ (mem_filter.mpr ⟨hw,h₁⟩)).not_gt h₂⟩,hmin v h⟩

theorem step_before (hu : u ∈ V) (hv : v ∈ V) (hlt : u.1 < v.1) :
    ∃ p, Next V p v ∧ u.1 ≤ p.1 := by
  let S := V.filter (fun p => p.1 < v.1)
  have h : u ∈ S := mem_filter.mpr ⟨hu,hlt⟩
  obtain ⟨p,hp,hmax⟩ := exists_max_image S Prod.fst ⟨u,h⟩
  have e := mem_filter.mp hp
  exact ⟨p,⟨e.1,hv,e.2,fun w hw h₁ h₂ => (hmax _ (mem_filter.mpr ⟨hw,h₂⟩)).not_gt h₁⟩,hmax u h⟩

-- It suffices to check a transitive inequality between neighbours.
theorem walk (P : Pt → Pt → Prop) (h : Chain V)
    (base : ∀ x y, Next V x y → P x y)
    (join : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x.1 < y.1 → y.1 < z.1 → P x y → P y z → P x z)
    (hu : u ∈ V) (hv : v ∈ V) (hlt : u.1 < v.1) : P u v := by
  suffices aux : ∀ n : ℕ, ∀ v ∈ V, u.1 < v.1 → (V.filter fun x => x.1 < v.1).card ≤ n → P u v from
    aux _ v hv hlt le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hlt hn
    obtain ⟨y,hy,huy⟩ := step_before hu hz hlt
    rcases huy.eq_or_lt with he|he
    · rw [h.eq hu hy.lm he]
      exact base y z hy
    have hss : V.filter (fun x => x.1 < y.1) ⊂ V.filter (fun x => x.1 < z.1) := by
      refine ⟨fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, ((mem_filter.mp hi).2).trans hy.lt⟩,?_⟩
      intro hh
      have hm := (mem_filter.mp (hh (mem_filter.mpr ⟨hy.lm,hy.lt⟩))).2
      exact lt_irrefl _ hm
    exact join _ hu _ hy.lm _ hz he hy.lt
      (ih _ ((card_lt_card hss).trans_le hn) _ hy.lm he le_rfl) (base y z hy)

theorem Tree.neighbours (T : Tree k u v V E) (h : Next V p q) : (p,q) ∈ E := by
  induction T with
  | leaf hl =>
    have hp := h.lm
    have hq := h.rm
    have he := h.lt
    simp only [mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> first | simp; done | exfalso; linarith
  | @split k u v w V U A B l r hl hr =>
    have ht := (Tree.split l r).chain
    have hv : v ∈ V ∪ U := mem_union_left _ l.right
    have left (x : Pt) (hx : x ∈ V ∪ U) (h : x.1 ≤ v.1) : x ∈ V := by
      rcases mem_union.mp hx with hx|hx
      · exact hx
      · exact (ht.eq (mem_union_right _ hx) hv (h.antisymm (r.box hx).1)).symm ▸ l.right
    have right (x : Pt) (hx : x ∈ V ∪ U) (h : v.1 ≤ x.1) : x ∈ U := by
      rcases mem_union.mp hx with hx|hx
      · exact (ht.eq (mem_union_left _ hx) hv ((l.box hx).2.antisymm h)).symm ▸ r.left
      · exact hx
    apply mem_insert_of_mem
    rcases h.none hv with he|he
    · exact mem_union_right _ (hr (h.mono subset_union_right (right _ h.lm he)
        (right _ h.rm (he.trans h.lt.le))))
    · exact mem_union_left _ (hl (h.mono subset_union_left (left _ h.lm (h.lt.le.trans he))
        (left _ h.rm he)))

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

-- The vertices of a drawing include the endpoints of its chords.
-- J records just the junctions where an entire group of lines is replaced.
structure Row where
  a : Pt
  b : Pt
  V : Finset Pt
  J : Finset Pt
  E : Finset Chord

def cat (P Q : Row) : Row := ⟨P.a,Q.b,P.V ∪ Q.V,P.J ∪ Q.J,P.E ∪ Q.E⟩

def oneRow (p q : Pt) (V : Finset Pt) (E : Finset Chord) : Row := ⟨p,q,V,{p,q},E⟩

structure Shape (k : ℕ) (P : Row) : Prop where
  chain : Chain P.V
  sub : P.J ⊆ P.V
  first : P.a ∈ P.J
  last : P.b ∈ P.J
  lt : P.a.1 < P.b.1
  bounds : ∀ v ∈ P.V, P.a.1 ≤ v.1 ∧ v.1 ≤ P.b.1
  edges : ∀ e ∈ P.E, e.1 ∈ P.V ∧ e.2 ∈ P.V ∧ e.1.1 < e.2.1
  tree : ∀ p q, Next P.J p q → Tree k p q (carries P.V p q) (inside P.E p q)
  housed : ∀ e ∈ P.E, ∃ p q, Next P.J p q ∧ e ∈ inside P.E p q

variable {P Q : Row} {k : ℕ} {p q r : Pt} {V T : Finset Pt} {E : Finset Chord} {e : Chord}

theorem Shape.fst (h : Shape k P) : P.a ∈ P.V := h.sub h.first
theorem Shape.snd (h : Shape k P) : P.b ∈ P.V := h.sub h.last
theorem Shape.ch (h : Shape k P) : Chain P.J := h.chain.sub h.sub
theorem Shape.box (h : Shape k P) (he : e ∈ P.E) : P.a.1 ≤ e.1.1 ∧ e.2.1 ≤ P.b.1 :=
  ⟨(h.bounds _ (h.edges _ he).1).1,(h.bounds _ (h.edges _ he).2.1).2⟩

theorem Shape.one (h : Tree k p q V E) : Shape k (oneRow p q V E) := by
  have he : carries V p q = V := filter_true_of_mem fun _ hm => h.box hm
  have hf : inside E p q = E :=
    filter_true_of_mem fun _ hm => ⟨(h.in_box hm).1,(h.in_box hm).2.2⟩
  have hg : Next {p,q} p q := by
    refine ⟨by simp,by simp,h.lt,?_⟩
    intro z hz h₁ h₂
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> linarith
  refine ⟨h.chain,?_,hg.lm,hg.rm,h.lt,fun _ => h.box,fun _ => h.edge,?_,?_⟩
  · change ({p,q} : Finset Pt) ⊆ V
    exact insert_subset h.left (singleton_subset_iff.mpr h.right)
  · intro u v hn
    have hu : u ∈ ({p,q} : Finset Pt) := hn.lm
    have hv : v ∈ ({p,q} : Finset Pt) := hn.rm
    have hh := hn.lt
    have hl := h.lt
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> try linarith
    simpa only [oneRow,he,hf] using h
  · exact fun e hmem => ⟨p,q,hg,by simpa only [oneRow,hf] using hmem⟩

theorem Shape.next_l (h : Shape k P) (g : Shape k Q) (hjoin : P.b = Q.a)
    (hn : Next P.J p q) : Next (cat P Q).J p q := by
  refine ⟨mem_union_left _ hn.lm,mem_union_left _ hn.rm,hn.lt,?_⟩
  intro z hz h₁ h₂
  rcases mem_union.mp hz with hz|hz
  · exact hn.2.2.2 _ hz h₁ h₂
  have hl := (h.bounds _ (h.sub hn.rm)).2
  rw [hjoin] at hl
  exact h₂.not_ge (hl.trans (g.bounds _ (g.sub hz)).1)

theorem Shape.next_r (h : Shape k P) (g : Shape k Q) (hjoin : P.b = Q.a)
    (hn : Next Q.J p q) : Next (cat P Q).J p q := by
  refine ⟨mem_union_right _ hn.lm,mem_union_right _ hn.rm,hn.lt,?_⟩
  intro z hz h₁ h₂
  rcases mem_union.mp hz with hz|hz
  · have hl := (h.bounds _ (h.sub hz)).2
    rw [hjoin] at hl
    exact h₁.not_ge (hl.trans (g.bounds _ (g.sub hn.lm)).1)
  · exact hn.2.2.2 _ hz h₁ h₂

theorem Shape.next_or (h : Shape k P) (g : Shape k Q) (hjoin : P.b = Q.a)
    (hn : Next (cat P Q).J p q) : Next P.J p q ∨ Next Q.J p q := by
  have hm : P.b ∈ (cat P Q).J := mem_union_left _ h.last
  rcases hn.none hm with he|he
  · right
    rw [hjoin] at he
    have ht (z) (hz : z ∈ (cat P Q).J) (hw : Q.a.1 ≤ z.1) : z ∈ Q.J := by
      rcases mem_union.mp hz with hl|hl
      · rw [← hjoin] at hw
        rw [h.ch.eq hl h.last (((h.bounds _ (h.sub hl)).2).antisymm hw),hjoin]
        exact g.first
      · exact hl
    exact hn.mono subset_union_right (ht _ hn.lm he) (ht _ hn.rm (he.trans hn.lt.le))
  · left
    have ht (z) (hz : z ∈ (cat P Q).J) (hw : z.1 ≤ P.b.1) : z ∈ P.J := by
      rcases mem_union.mp hz with hl|hl
      · exact hl
      · rw [hjoin] at hw
        rw [g.ch.eq hl g.first (hw.antisymm (g.bounds _ (g.sub hl)).1),← hjoin]
        exact h.last
    exact hn.mono subset_union_left (ht _ hn.lm (hn.lt.le.trans he)) (ht _ hn.rm he)

theorem Shape.frame_l (h : Shape k P) (g : Shape k Q) (hjoin : P.b = Q.a)
    (hn : Next P.J p q) :
    carries (cat P Q).V p q = carries P.V p q ∧ inside (cat P Q).E p q = inside P.E p q := by
  have hl := (h.bounds _ (h.sub hn.rm)).2
  rw [hjoin] at hl
  constructor
  · ext z
    simp only [mem_carries,cat,mem_union]
    refine ⟨fun hz => ⟨?_,hz.2⟩,fun hz => ⟨Or.inl hz.1,hz.2⟩⟩
    rcases hz.1 with hm|hm
    · exact hm
    · rw [g.chain.eq hm g.fst ((hz.2.2.trans hl).antisymm (g.bounds _ hm).1),← hjoin]
      exact h.snd
  · ext e
    simp only [mem_inside,cat,mem_union]
    refine ⟨fun he => ⟨?_,he.2⟩,fun he => ⟨Or.inl he.1,he.2⟩⟩
    rcases he.1 with hm|hm
    · exact hm
    · exact False.elim ((g.edges _ hm).2.2.not_ge ((he.2.2.trans hl).trans (g.box hm).1))

theorem Shape.frame_r (h : Shape k P) (g : Shape k Q) (hjoin : P.b = Q.a)
    (hn : Next Q.J p q) :
    carries (cat P Q).V p q = carries Q.V p q ∧ inside (cat P Q).E p q = inside Q.E p q := by
  have hl := (g.bounds _ (g.sub hn.lm)).1
  rw [← hjoin] at hl
  constructor
  · ext z
    simp only [mem_carries,cat,mem_union]
    refine ⟨fun hz => ⟨?_,hz.2⟩,fun hz => ⟨Or.inr hz.1,hz.2⟩⟩
    rcases hz.1 with hm|hm
    · rw [h.chain.eq hm h.snd ((h.bounds _ hm).2.antisymm (hl.trans hz.2.1)),hjoin]
      exact g.fst
    · exact hm
  · ext e
    simp only [mem_inside,cat,mem_union]
    refine ⟨fun he => ⟨?_,he.2⟩,fun he => ⟨Or.inr he.1,he.2⟩⟩
    rcases he.1 with hm|hm
    · exact False.elim ((h.edges _ hm).2.2.not_ge ((h.box hm).2.trans (hl.trans he.2.1)))
    · exact hm

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {k : ℕ} {P Q : Row} {p q : Pt} {l : Wire}
    {V U : Finset Pt} {E : Finset Chord}

theorem union_chain (hV : Chain V) (hU : Chain U) (hp : p ∈ V) (hp' : p ∈ U)
    (hx : ∀ v ∈ V, v.1 ≤ p.1) (hy : ∀ u ∈ U, p.1 ≤ u.1) : Chain (V ∪ U) := by
  have eq {u v : Pt} (hu : u ∈ V) (hv : v ∈ U) (he : u.1 = v.1) : u = v :=
    (hV.eq hu hp ((hx u hu).antisymm ((hy v hv).trans_eq he.symm))).trans
      (hU.eq hp' hv ((hy v hv).antisymm (he ▸ hx u hu)))
  intro u hu v hv he
  rcases mem_union.mp hu with h|h <;> rcases mem_union.mp hv with g|g
  · exact hV.eq h g he
  · exact eq h g he
  · exact (eq g h he.symm).symm
  · exact hU.eq h g he

theorem Shape.append (h : Shape k P) (g : Shape k Q) (e : P.b = Q.a) : Shape k (cat P Q) := by
  have hl : P.b.1 < Q.b.1 := e.symm ▸ g.lt
  have hr : P.a.1 < Q.a.1 := e ▸ h.lt
  refine ⟨union_chain h.chain g.chain h.snd (by rw [e];exact g.fst)
    (fun _ hx => (h.bounds _ hx).2) (fun x hx => by rw [e];exact (g.bounds _ hx).1),
    union_subset_union h.sub g.sub,mem_union_left _ h.first,mem_union_right _ g.last,
    h.lt.trans hl,?_,?_,?_,?_⟩
  · intro v hv
    rcases mem_union.mp hv with a|a
    · exact ⟨(h.bounds _ a).1,((h.bounds _ a).2).trans hl.le⟩
    · exact ⟨hr.le.trans (g.bounds _ a).1,(g.bounds _ a).2⟩
  · intro f hf
    rcases mem_union.mp hf with a|a
    · obtain ⟨ha,hb,hc⟩ := h.edges _ a
      exact ⟨mem_union_left _ ha,mem_union_left _ hb,hc⟩
    · obtain ⟨ha,hb,hc⟩ := g.edges _ a
      exact ⟨mem_union_right _ ha,mem_union_right _ hb,hc⟩
  · intro p q hn
    rcases h.next_or g e hn with a|a
    · rw [(h.frame_l g e a).1,(h.frame_l g e a).2]
      exact h.tree _ _ a
    · rw [(h.frame_r g e a).1,(h.frame_r g e a).2]
      exact g.tree _ _ a
  · intro f hf
    rcases mem_union.mp hf with a|a
    · obtain ⟨p,q,hp,hf⟩ := h.housed _ a
      exact ⟨p,q,h.next_l g e hp,by rw [(h.frame_l g e hp).2]; exact hf⟩
    · obtain ⟨p,q,hp,hf⟩ := g.housed _ a
      exact ⟨p,q,h.next_r g e hp,by rw [(h.frame_r g e hp).2]; exact hf⟩

theorem Shape.each (h : Shape k P) (g : Shape k Q) (e : P.b = Q.a)
    (F : Pt → Pt → Finset Pt → Finset Chord → Prop)
    (f : ∀ p q, Next P.J p q → F p q (carries P.V p q) (inside P.E p q))
    (f' : ∀ p q, Next Q.J p q → F p q (carries Q.V p q) (inside Q.E p q)) :
    ∀ p q, Next (cat P Q).J p q → F p q (carries (cat P Q).V p q) (inside (cat P Q).E p q) := by
  intro p q hn
  rcases h.next_or g e hn with hp|hp
  · rw [(h.frame_l g e hp).1,(h.frame_l g e hp).2]
    exact f _ _ hp
  · rw [(h.frame_r g e hp).1,(h.frame_r g e hp).2]
    exact f' _ _ hp

theorem Shape.neighbours (h : Shape k P) (hn : Next P.V p q) : (p,q) ∈ P.E := by
  let F := P.J.filter fun z => z.1 ≤ p.1
  let G := P.J.filter fun z => q.1 ≤ z.1
  obtain ⟨a,ha,ha'⟩ := exists_max_image F Prod.fst
    ⟨P.a,mem_filter.mpr ⟨h.first,(h.bounds _ hn.lm).1⟩⟩
  obtain ⟨b,hb,hb'⟩ := exists_min_image G Prod.fst
    ⟨P.b,mem_filter.mpr ⟨h.last,(h.bounds _ hn.rm).2⟩⟩
  obtain ⟨hal,har⟩ := mem_filter.mp ha
  obtain ⟨hbl,hbr⟩ := mem_filter.mp hb
  have hh : Next P.J a b := by
    refine ⟨hal,hbl,lt_of_le_of_lt har (hn.lt.trans_le hbr),?_⟩
    intro z hz ht hu
    rcases hn.none (h.sub hz) with hh|hh
    · exact ht.not_ge (ha' z (mem_filter.mpr ⟨hz,hh⟩))
    · exact hu.not_ge (hb' z (mem_filter.mpr ⟨hz,hh⟩))
  have hi : Next (carries P.V a b) p q :=
    hn.mono (filter_subset _ _)
      (mem_carries.mpr ⟨hn.lm,har,hn.lt.le.trans hbr⟩)
      (mem_carries.mpr ⟨hn.rm,har.trans hn.lt.le,hbr⟩)
  exact (mem_inside.mp ((h.tree _ _ hh).neighbours hi)).1

def Tracks (P : Row) (l : Wire) : Prop :=
  ∀ p q, Next P.J p q → l ∈ (inside P.E p q).image wire ∨ Clear l p q (carries P.V p q)

theorem Tracks.append (h : Shape k P) (g : Shape k Q) (e : P.b = Q.a)
    (h₁ : Tracks P l) (h₂ : Tracks Q l) : Tracks (cat P Q) l :=
  h.each g e (fun p q V E => l ∈ E.image wire ∨ Clear l p q V) h₁ h₂

theorem Tracks.over (h : Shape k P)
    (hp : ∀ x ∈ P.V, 0 ≤ gap l x ∧ (P.a.1 < x.1 → x.1 < P.b.1 → 0 < gap l x)) :
    Tracks P l := by
  intro p q hn
  right
  left
  intro x hx
  obtain ⟨hx,_,_⟩ := mem_carries.mp hx
  exact ⟨(hp x hx).1,fun g g' => (hp x hx).2 (lt_of_le_of_lt (h.bounds _ (h.sub hn.lm)).1 g)
    (g'.trans_le (h.bounds _ (h.sub hn.rm)).2)⟩

theorem Tracks.under (h : Shape k P)
    (hp : ∀ x ∈ P.V, gap l x ≤ 0 ∧ (P.a.1 < x.1 → x.1 < P.b.1 → gap l x < 0)) :
    Tracks P l := by
  intro p q hn
  right
  right
  intro x hx
  obtain ⟨hx,_,_⟩ := mem_carries.mp hx
  exact ⟨(hp x hx).1,fun g g' => (hp x hx).2 (lt_of_le_of_lt (h.bounds _ (h.sub hn.lm)).1 g)
    (g'.trans_le (h.bounds _ (h.sub hn.rm)).2)⟩

theorem Tracks.above (h : Shape k P) (hp : ∀ x ∈ P.V, 0 < gap l x) : Tracks P l :=
  Tracks.over h fun x hx => ⟨(hp x hx).le,fun _ _ => hp x hx⟩
theorem Tracks.below (h : Shape k P) (hp : ∀ x ∈ P.V, gap l x < 0) : Tracks P l :=
  Tracks.under h fun x hx => ⟨(hp x hx).le,fun _ _ => hp x hx⟩

theorem Tracks.fall (hj : p ∈ P.J) (he : gap l p = 0)
    (hl : ∀ v ∈ P.V, v.1 < p.1 → 0 < gap l v)
    (hr : ∀ v ∈ P.V, p.1 < v.1 → gap l v < 0) (h : Shape k P) : Tracks P l := by
  intro x y hn
  right
  rcases hn.none hj with hp|hp
  · right
    intro v hv
    obtain ⟨hv,hx,_⟩ := mem_carries.mp hv
    refine ⟨?_,fun e _ => hr v hv (lt_of_le_of_lt hp e)⟩
    rcases (hp.trans hx).eq_or_lt with h'|h'
    · rw [h.chain.eq hv (h.sub hj) h'.symm,he]
    exact (hr v hv h').le
  · left
    intro v hv
    obtain ⟨hv,_,hy⟩ := mem_carries.mp hv
    refine ⟨?_,fun _ e => hl v hv (e.trans_le hp)⟩
    rcases (hy.trans hp).eq_or_lt with h'|h'
    · rw [h.chain.eq hv (h.sub hj) h',he]
    exact (hl v hv h').le

theorem Tracks.rise (hj : p ∈ P.J) (he : gap l p = 0)
    (hl : ∀ v ∈ P.V, v.1 < p.1 → gap l v < 0)
    (hr : ∀ v ∈ P.V, p.1 < v.1 → 0 < gap l v) (h : Shape k P) : Tracks P l := by
  intro x y hn
  right
  rcases hn.none hj with hp|hp
  · left
    intro v hv
    obtain ⟨hv,hx,_⟩ := mem_carries.mp hv
    refine ⟨?_,fun e _ => hr v hv (lt_of_le_of_lt hp e)⟩
    rcases (hp.trans hx).eq_or_lt with h'|h'
    · rw [h.chain.eq hv (h.sub hj) h'.symm,he]
    exact (hr v hv h').le
  · right
    intro v hv
    obtain ⟨hv,_,hy⟩ := mem_carries.mp hv
    refine ⟨?_,fun _ e => hl v hv (e.trans_le hp)⟩
    rcases (hy.trans hp).eq_or_lt with h'|h'
    · rw [h.chain.eq hv (h.sub hj) h',he]
    exact (hl v hv h').le

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

def OnH (p : Pt) : Prop := p.2 = p.1
def Flat (e : Chord) : Prop := OnH e.1 ∧ OnH e.2
def Soft (d : Bool) (e : Chord) : Prop := d = true ∧ Flat e

def Wires (d : Bool) (P : Row) := (P.E.filter fun e => ¬ Soft d e).image wire

def JoinDown (d : Bool) (e f : Chord) : Prop :=
  (wire f).1 < (wire e).1 ∨ (Soft d e ∧ Soft d f)

def Corner (d : Bool) (E : Finset Chord) (p : Pt) : Prop :=
  (∀ e ∈ E, ∀ f ∈ E, e.2 = p → f.1 = p → (wire e).1 < (wire f).1) ∨
  (∀ e ∈ E, ∀ f ∈ E, e.2 = p → f.1 = p → JoinDown d e f)

def Arc (d : Bool) (V : Finset Pt) : Prop :=
  (∀ p q r, Next V p q → Next V q r → JoinDown d (p,q) (q,r)) ∨
  (∀ p q r, Next V p q → Next V q r → sec p q < sec q r)

-- In the intermediate drawings only chords on the diagonal are missing.
structure Built (d : Bool) (k : ℕ) (P : Row) : Prop extends Shape k P where
  arc : ∀ p q, Next P.J p q → Arc d (carries P.V p q)
  corner : ∀ p ∈ P.J, Corner d P.E p
  track : ∀ l ∈ Wires d P, Tracks P l

variable {k : ℕ} {d : Bool} {P Q : Row} {p q r : Pt} {l : Wire} {V U : Finset Pt}
    {e f : Chord}

theorem wire_mk (p q : Pt) : (wire (p,q)).1 = sec p q := rfl
theorem wire_left (e : Chord) : gap (wire e) e.1 = 0 := gap_link_l _ _
theorem wire_right (h : e.1.1 < e.2.1) : gap (wire e) e.2 = 0 := gap_link_r h.ne

theorem Wires.mem : l ∈ Wires d P ↔ ∃ e ∈ P.E, ¬ Soft d e ∧ wire e = l := by
  simp only [Wires,mem_image,mem_filter]
  exact ⟨fun ⟨e,hE,he⟩ => ⟨e,hE.1,hE.2,he⟩,fun ⟨e,hE,hf,he⟩ => ⟨e,⟨hE,hf⟩,he⟩⟩

theorem Wires.edge (he : e ∈ P.E) (h : ¬ Soft d e) : wire e ∈ Wires d P :=
  Wires.mem.mpr ⟨e,he,h,rfl⟩

theorem Wires.cat_eq (d : Bool) (P Q : Row) :
    Wires d (cat P Q) = Wires d P ∪ Wires d Q := by
  simp only [Wires,cat,filter_union,image_union]

theorem Wires.strict (P : Row) : Wires false P = P.E.image wire := by
  simp [Wires,Soft]

theorem Corner.strict {E : Finset Chord} (h : Corner false E p) : JoinOK E p := by
  simpa only [Corner,JoinOK,JoinDown,Soft,Bool.false_eq_true,false_and,or_false] using h

theorem Shape.begins (h : Shape k P) (hp : p ∈ P.J) (h₁ : p.1 < P.b.1) :
    ∃ e ∈ P.E, e.1 = p := by
  obtain ⟨q,hn,-⟩ := step_after hp h.last h₁
  exact ⟨(p,q),(mem_inside.mp (h.tree _ _ hn).root).1,rfl⟩
theorem Shape.ends (h : Shape k P) (hp : p ∈ P.J) (h₁ : P.a.1 < p.1) :
    ∃ e ∈ P.E, e.2 = p := by
  obtain ⟨q,hn,-⟩ := step_before h.first hp h₁
  exact ⟨(q,p),(mem_inside.mp (h.tree _ _ hn).root).1,rfl⟩

def Seam (d : Bool) (P Q : Row) : Prop :=
  (∀ e ∈ P.E, ∀ f ∈ Q.E, e.2 = P.b → f.1 = Q.a → (wire e).1 < (wire f).1) ∨
  (∀ e ∈ P.E, ∀ f ∈ Q.E, e.2 = P.b → f.1 = Q.a → JoinDown d e f)

theorem Built.append (b : Built d k P) (c : Built d k Q) (h : P.b = Q.a)
    (hj : Seam d P Q) (hf : ∀ l ∈ Wires d P, Tracks Q l)
    (hg : ∀ l ∈ Wires d Q, Tracks P l) : Built d k (cat P Q) := by
  have u := b.toShape
  have v := c.toShape
  refine ⟨u.append v h,u.each v h (fun _ _ V _ => Arc d V) b.arc c.arc,?_,?_⟩
  · intro p hp
    have he {R : Chord → Chord → Prop}
        (hl : p.1 < P.b.1)
        (hR : ∀ e ∈ P.E, ∀ f ∈ P.E, e.2 = p → f.1 = p → R e f) :
        ∀ e ∈ (cat P Q).E, ∀ f ∈ (cat P Q).E, e.2 = p → f.1 = p → R e f := by
      rw [h] at hl
      intro e he f hf a b'
      apply hR e _ f _ a b'
      · rcases mem_union.mp he with z|z
        · exact z
        · exact False.elim (hl.not_ge (((v.box z).1.trans (v.edges _ z).2.2.le).trans_eq
            (congrArg Prod.fst a)))
      · rcases mem_union.mp hf with z|z
        · exact z
        · exact False.elim (hl.not_ge ((v.box z).1.trans_eq (congrArg Prod.fst b')))
    have he' {R : Chord → Chord → Prop}
        (hl : P.b.1 < p.1)
        (hR : ∀ e ∈ Q.E, ∀ f ∈ Q.E, e.2 = p → f.1 = p → R e f) :
        ∀ e ∈ (cat P Q).E, ∀ f ∈ (cat P Q).E, e.2 = p → f.1 = p → R e f := by
      intro e he f hf a b'
      apply hR e _ f _ a b'
      · rcases mem_union.mp he with z|z
        · exact False.elim (hl.not_ge ((congrArg Prod.fst a.symm).trans_le (u.box z).2))
        · exact z
      · rcases mem_union.mp hf with z|z
        · exact False.elim (hl.not_ge ((congrArg Prod.fst b'.symm).trans_le
            ((u.edges _ z).2.2.le.trans (u.box z).2)))
        · exact z
    rcases lt_trichotomy p.1 P.b.1 with hl|hl|hl
    · have hp' : p ∈ P.J := by
        rcases mem_union.mp hp with hp|hp
        · exact hp
        · rw [h] at hl
          exact False.elim (hl.not_ge (v.bounds _ (v.sub hp)).1)
      exact (b.corner _ hp').imp (he hl) (he hl)
    · have hpe := (u.append v h).ch.eq hp (mem_union_left _ u.last) hl
      subst p
      have hi {R : Chord → Chord → Prop}
          (hR : ∀ e ∈ P.E, ∀ f ∈ Q.E, e.2 = P.b → f.1 = Q.a → R e f) :
          ∀ e ∈ (cat P Q).E, ∀ f ∈ (cat P Q).E, e.2 = P.b → f.1 = P.b → R e f := by
        intro e he f hf a b'
        apply hR e _ f _ a (b'.trans h)
        · rcases mem_union.mp he with z|z
          · exact z
          · exact False.elim ((v.edges _ z).2.2.not_ge
              ((congrArg Prod.fst (a.trans h)).trans_le (v.box z).1))
        · rcases mem_union.mp hf with z|z
          · exact False.elim ((u.edges _ z).2.2.not_ge
              ((u.box z).2.trans_eq (congrArg Prod.fst b'.symm)))
          · exact z
      exact hj.imp hi hi
    · have hp' : p ∈ Q.J := by
        rcases mem_union.mp hp with hp|hp
        · exact False.elim (hl.not_ge (u.bounds _ (u.sub hp)).2)
        · exact hp
      exact (c.corner _ hp').imp (he' hl) (he' hl)
  · intro l hl
    rw [Wires.cat_eq] at hl
    rcases mem_union.mp hl with hl|hl
    · exact Tracks.append u v h (b.track _ hl) (hf _ hl)
    · exact Tracks.append u v h (hg _ hl) (c.track _ hl)

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {V U : Finset Pt} {u v w p q : Pt} {k : ℕ} {P : Row} {d : Bool}

theorem Chain.consecutive (h : Chain V) (s : Pt → Pt → ℝ)
    (between : ∀ a b c : Pt, a.1 < b.1 → b.1 < c.1 → s b c < s a b →
      s b c < s a c ∧ s a c < s a b)
    (localStep : ∀ p q r, Next V p q → Next V q r → s q r < s p q) :
    ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a.1 < b.1 → b.1 < c.1 → s b c < s a b := by
  let Z (a : Pt) := V.filter (fun v => a.1 < v.1)
  have shrink {x y : Pt} (hy : y ∈ V) (he : x.1 < y.1) : (Z y).card < (Z x).card := by
    apply card_lt_card
    refine ⟨fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,he.trans (mem_filter.mp hi).2⟩,?_⟩
    intro hh
    exact lt_irrefl y.1 (mem_filter.mp (hh (mem_filter.mpr ⟨hy,he⟩))).2
  suffices h' : ∀ n : ℕ, ∀ a ∈ V, (Z a).card ≤ n →
      ∀ b ∈ V, ∀ c ∈ V, a.1 < b.1 → b.1 < c.1 → s b c < s a b from
    fun a ha => h' _ a ha le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha hn b hb c hc hab hbc
    have first (x) (hx : Next V a x) (y) (hy : y ∈ V) (hxy : x.1 < y.1) :
        s x y < s a x := by
      obtain ⟨z,hz,he⟩ := step_after hx.rm hy hxy
      have ht := localStep a x z hx hz
      rcases he.eq_or_lt with he|he
      · rw [h.eq hy hz.rm he.symm]
        exact ht
      have hl := ih _ ((shrink hx.rm hx.lt).trans_le hn) x hx.rm le_rfl
        z hz.rm y hy hz.lt he
      exact (between _ _ _ hz.lt he hl).2.trans ht
    obtain ⟨z,hz,he⟩ := step_after ha hb hab
    rcases he.eq_or_lt with he|he
    · rw [h.eq hz.rm hb he] at hz
      exact first b hz c hc hbc
    have hr := ih _ ((shrink hz.rm hz.lt).trans_le hn) z hz.rm le_rfl b hb c hc he hbc
    exact hr.trans (between _ _ _ hz.lt he (first z hz b hb he)).1

theorem Upper.local_iff (h : Chain V) :
    Upper V ↔ ∀ p q r, Next V p q → Next V q r → sec q r < sec p q :=
  ⟨fun hu _ _ _ a b => hu _ a.lm _ a.rm _ b.rm a.lt b.lt,
    h.consecutive sec (fun _ _ _ => sec_fall)⟩

theorem Lower.local_iff (h : Chain V) :
    Lower V ↔ ∀ p q r, Next V p q → Next V q r → sec p q < sec q r := by
  refine ⟨fun hu _ _ _ a b => hu _ a.lm _ a.rm _ b.rm a.lt b.lt,?_⟩
  intro hl
  have hh := h.consecutive (fun p q => -sec p q)
    (fun p q r a b hc => by
      obtain ⟨h₁,h₂⟩ := sec_rise a b (neg_lt_neg_iff.mp hc)
      exact ⟨neg_lt_neg h₂,neg_lt_neg h₁⟩)
    (fun p q r a b => neg_lt_neg (hl p q r a b))
  exact fun p hp q hq r hr a b => neg_lt_neg_iff.mp (hh p hp q hq r hr a b)

theorem Arc.strict (h : Chain V) (ha : Arc false V) : Upper V ∨ Lower V := by
  rw [Upper.local_iff h,Lower.local_iff h]
  simpa only [Arc,JoinDown,Soft,Bool.false_eq_true,false_and,or_false,wire_mk] using ha

theorem Upper.sub (hu : Upper V) (hs : U ⊆ V) : Upper U :=
  fun _ x _ y _ z => hu _ (hs x) _ (hs y) _ (hs z)

theorem Lower.sub (hu : Lower V) (hs : U ⊆ V) : Lower U :=
  fun _ x _ y _ z => hu _ (hs x) _ (hs y) _ (hs z)

theorem Upper.outside (h : Upper V) (hp : p ∈ V) (hq : q ∈ V)
    (hpq : p.1 < q.1) (hu : u ∈ V) (ht : u.1 < p.1 ∨ q.1 < u.1) :
    0 < gap (link p q) u := by
  rcases ht with ht|ht
  · exact (gap_link_l p q).symm.trans_lt (gap_down ht (h u hu p hp q hq ht hpq))
  · exact (gap_link_r hpq.ne).symm.trans_lt (gap_up ht (h p hp q hq u hu hpq ht))

theorem Lower.outside (h : Lower V) (hp : p ∈ V) (hq : q ∈ V)
    (hpq : p.1 < q.1) (hu : u ∈ V) (ht : u.1 < p.1 ∨ q.1 < u.1) :
    gap (link p q) u < 0 := by
  rcases ht with ht|ht
  · exact (gap_up (l:=link p q) ht (h u hu p hp q hq ht hpq)).trans_eq (gap_link_l p q)
  · exact (gap_down (l:=link p q) ht (h p hp q hq u hu hpq ht)).trans_eq (gap_link_r hpq.ne)

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {k : ℕ} {P Q : Row} {p q u v : Pt} {V : Finset Pt} {e : Chord} {d : Bool}

theorem Shape.frame_or (h : Shape k P) (hn : Next P.J p q) (he : e ∈ P.E) :
    e ∈ inside P.E p q ∨ e.2.1 ≤ p.1 ∨ q.1 ≤ e.1.1 := by
  obtain ⟨a,b,hab,hm⟩ := h.housed _ he
  obtain ⟨-,hl,hr⟩ := mem_inside.mp hm
  by_cases h₁ : b.1 ≤ p.1
  · exact Or.inr (.inl (hr.trans h₁))
  by_cases h₂ : q.1 ≤ a.1
  · exact Or.inr (.inr (h₂.trans hl))
  exact Or.inl (mem_inside.mpr ⟨he,((hab.none hn.lm).resolve_right h₁).trans hl,
    hr.trans ((hab.none hn.rm).resolve_left h₂)⟩)

theorem Shape.traverse (h : Shape k P) (he : e ∈ P.E)
    (hgap : ∀ z ∈ P.V, z.1 < e.1.1 ∨ e.2.1 < z.1 → 0 < gap (wire e) z) :
    Tracks P (wire e) := by
  intro p q hn
  rcases h.frame_or hn he with h'|h'|h'
  · exact .inl (mem_image_of_mem wire h')
  · right; left
    intro z hz
    obtain ⟨h₁,h₂,-⟩ := mem_carries.mp hz
    refine ⟨?_,fun hp _ => hgap z h₁ (.inr (lt_of_le_of_lt h' hp))⟩
    rcases (h'.trans h₂).eq_or_lt with hh|hh
    · rw [h.chain.eq h₁ (h.edges _ he).2.1 hh.symm,wire_right (h.edges _ he).2.2]
    exact (hgap z h₁ (.inr hh)).le
  · right; left
    intro z hz
    obtain ⟨h₁,-,h₂⟩ := mem_carries.mp hz
    refine ⟨?_,fun _ hq => hgap z h₁ (.inl (hq.trans_le h'))⟩
    rcases (h₂.trans h').eq_or_lt with hh|hh
    · rw [h.chain.eq h₁ (h.edges _ he).1 hh,wire_left]
    exact (hgap z h₁ (.inl hh)).le

theorem Shape.traverse_neg (h : Shape k P) (he : e ∈ P.E)
    (hgap : ∀ z ∈ P.V, z.1 < e.1.1 ∨ e.2.1 < z.1 → gap (wire e) z < 0) :
    Tracks P (wire e) := by
  intro p q hn
  rcases h.frame_or hn he with h'|h'|h'
  · exact .inl (mem_image_of_mem wire h')
  · right; right
    intro z hz
    obtain ⟨h₁,h₂,-⟩ := mem_carries.mp hz
    refine ⟨?_,fun hp _ => hgap z h₁ (.inr (lt_of_le_of_lt h' hp))⟩
    rcases (h'.trans h₂).eq_or_lt with hh|hh
    · rw [h.chain.eq h₁ (h.edges _ he).2.1 hh.symm,wire_right (h.edges _ he).2.2]
    exact (hgap z h₁ (.inr hh)).le
  · right; right
    intro z hz
    obtain ⟨h₁,-,h₂⟩ := mem_carries.mp hz
    refine ⟨?_,fun _ hq => hgap z h₁ (.inl (hq.trans_le h'))⟩
    rcases (h₂.trans h').eq_or_lt with hh|hh
    · rw [h.chain.eq h₁ (h.edges _ he).1 hh,wire_left]
    exact (hgap z h₁ (.inl hh)).le

theorem Shape.upper (h : Shape k P) (ha : Upper P.V) : Built d k P := by
  refine ⟨h,?_,?_,?_⟩
  · intro p q _
    left
    intro u v w x y
    have hb := ha.sub (show carries P.V p q ⊆ P.V from filter_subset _ _)
    exact Or.inl (hb _ x.lm _ x.rm _ y.rm x.lt y.lt)
  · intro j _
    right
    intro e he f hf a b
    have hh := h.edges _ he
    have hg := h.edges _ hf
    left
    change sec f.1 f.2 < sec e.1 e.2
    rw [b,← a]
    exact ha _ hh.1 _ hh.2.1 _ hg.2.1 hh.2.2 (by rw [a,← b];exact hg.2.2)
  · intro l hl
    obtain ⟨e,he,-,rfl⟩ := Wires.mem.mp hl
    obtain ⟨hv,hw,ht⟩ := h.edges _ he
    exact h.traverse he fun _ hz h' => ha.outside hv hw ht hz h'

theorem Shape.lower (h : Shape k P) (ha : Lower P.V) : Built d k P := by
  refine ⟨h,?_,?_,?_⟩
  · intro p q _
    right
    intro u v w x y
    have hb := ha.sub (show carries P.V p q ⊆ P.V from filter_subset _ _)
    exact hb _ x.lm _ x.rm _ y.rm x.lt y.lt
  · intro j _
    left
    intro e he f hf a b
    have hh := h.edges _ he
    have hg := h.edges _ hf
    change sec e.1 e.2 < sec f.1 f.2
    rw [b,← a]
    exact ha _ hh.1 _ hh.2.1 _ hg.2.1 hh.2.2 (by rw [a,← b];exact hg.2.2)
  · intro l hl
    obtain ⟨e,he,-,rfl⟩ := Wires.mem.mp hl
    obtain ⟨hv,hw,ht⟩ := h.edges _ he
    exact h.traverse_neg he fun _ hz h' => ha.outside hv hw ht hz h'

theorem Built.solid (h : Built false k P) : Built true k P := by
  refine ⟨h.toShape,?_,?_,?_⟩
  · intro p q hn
    exact (h.arc p q hn).imp (fun a x y z b c => Or.inl (by
      simpa [JoinDown,Soft] using a x y z b c)) id
  · intro p hp
    exact (h.corner p hp).imp id (fun a e he f hf x y =>
      Or.inl (by simpa [JoinDown,Soft] using a e he f hf x y))
  · intro l hl
    obtain ⟨e,he,-,rfl⟩ := Wires.mem.mp hl
    exact h.track _ (Wires.edge he (by simp [Soft]))

theorem Shape.gap_high (h : Shape k P) {l : Wire} (ha : ∀ e ∈ P.E, (wire e).1 < l.1)
    {x y : Pt} (hx : x ∈ P.V) (hy : y ∈ P.V) (hlt : x.1 < y.1) :
    gap l x < gap l y :=
  walk (fun a b => gap l a < gap l b) h.chain
    (fun _ _ hn => gap_up hn.lt (ha _ (h.neighbours hn)))
    (fun _ _ _ _ _ _ _ _ h g => h.trans g) hx hy hlt

theorem Shape.gap_low (h : Shape k P) {l : Wire} (ha : ∀ e ∈ P.E, l.1 < (wire e).1)
    {x y : Pt} (hx : x ∈ P.V) (hy : y ∈ P.V) (hlt : x.1 < y.1) :
    gap l y < gap l x :=
  walk (fun a b => gap l b < gap l a) h.chain
    (fun _ _ hn => gap_down hn.lt (ha _ (h.neighbours hn)))
    (fun _ _ _ _ _ _ _ _ h g => g.trans h) hx hy hlt

theorem Shape.slope_lb (h : Shape k P) {m : ℝ} (ha : ∀ e ∈ P.E, m < (wire e).1)
    {x y : Pt} (hx : x ∈ P.V) (hy : y ∈ P.V) (hlt : x.1 < y.1) : m < sec x y :=
  (gap_cmp (m,0) hlt).2.1.mp (h.gap_low ha hx hy hlt)
theorem Shape.slope_ub (h : Shape k P) {m : ℝ} (ha : ∀ e ∈ P.E, (wire e).1 < m)
    {x y : Pt} (hx : x ∈ P.V) (hy : y ∈ P.V) (hlt : x.1 < y.1) : sec x y < m :=
  (gap_cmp (m,0) hlt).1.mp (h.gap_high ha hx hy hlt)

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

def sources (P : Row) : Finset Pt := P.J.filter fun v => v.2 < v.1
def deferE (P : Row) : Finset Chord := P.E.filter Flat
def lowW (α : ℝ) (P : Row) := (Wires true P).filter fun l => |l.1| < α
def highW (L : ℝ) (P : Row) := (Wires true P).filter fun l => L < l.1
def pushChord (F : Pt → Pt) (e : Chord) : Chord := (F e.1,F e.2)
def relabel (F : Pt → Pt) (P : Row) : Row :=
  ⟨F P.a,F P.b,P.V.image F,P.J.image F,P.E.image (pushChord F)⟩

def Anchored (P : Row) : Prop :=
  ∀ v ∈ P.V, OnH v → ∀ l ∈ Wires true P, ∀ m ∈ Wires true P,
    gap l v = 0 → gap m v = 0 → l = m

structure Stage (k : ℕ) (α L : ℝ) (P : Row) : Prop where
  built : Built true k P
  start : OnH P.a
  finish : OnH P.b
  hemi : ∀ v ∈ P.V, v.2 ≤ v.1
  anchor : Anchored P
  sides : ∀ l ∈ Wires true P, (|l.1| < α ∧ 0 ≤ gap l P.a ∧ gap l P.b ≤ 0) ∨
    (L < l.1 ∧ gap l P.a ≤ 0 ∧ 0 ≤ gap l P.b)

structure Moved (P : Row) (F : Pt → Pt) (f : Wire → Wire) : Prop where
  order : ∀ v ∈ P.V, ∀ w ∈ P.V, v.1 < w.1 → (F v).1 < (F w).1
  fixed : ∀ v ∈ P.V, v.2 = v.1 → (F v).2 = (F v).1
  below : ∀ v ∈ P.V, v.2 < v.1 → (F v).2 < (F v).1
  signs : ∀ l ∈ Wires true P, ∀ v ∈ P.V,
    (0 < gap (f l) (F v) ↔ 0 < gap l v) ∧ (gap (f l) (F v) < 0 ↔ gap l v < 0)

structure Transported (k : ℕ) (δ B : ℝ) (P : Row) (F : Pt → Pt) (f : Wire → Wire) : Prop where
  stage : Stage k δ B (relabel F P)
  wires : Wires true (relabel F P) = (Wires true P).image f
  src : (sources (relabel F P)).card = (sources P).card
  count : (deferE (relabel F P)).card ≤ (deferE P).card

structure Bent (k : ℕ) (P : Row) (δ : ℝ) (U : Finset Wire) (F : Pt → Pt) : Prop where
  built : Built false k (relabel F P)
  start : F P.a = P.a
  rigid : ∀ v ∈ P.V, v.2 < v.1 → F v = v
  near : ∀ v ∈ P.V, |(F v).1 - v.1| < δ ∧ |(F v).2 - v.2| < δ
  signs : ∀ l ∈ U, ∀ v ∈ P.V,
    (0 < gap l v → 0 < gap l (F v)) ∧ (gap l v < 0 → gap l (F v) < 0)
  sub : Wires true P ⊆ Wires false (relabel F P)
  approx : ∀ l ∈ Wires false (relabel F P) \ Wires true P, |l.1-1| < δ ∧ |l.2| < δ
  count : (Wires false (relabel F P) \ Wires true P).card ≤ (deferE P).card

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {P Q : Row} {k k' : ℕ} {u v w p q : Pt} {V U : Finset Pt}
    {l : Wire} {E B : Finset Chord} {x y : ℝ}

theorem split_inc (ht : u.1 < v.1) (ha : x < sec u v) (hb : sec u v < y) :
    ∃ p : Pt, u.1 < p.1 ∧ p.1 < v.1 ∧ sec u p = x ∧ sec p v = y := by
  have h₁ := gap_up (l:=thru v y) ht hb
  have h₂ := gap_down (l:=thru u x) ht ha
  rw [gap_zero] at h₁ h₂
  obtain ⟨p,hp,hp',hr,hl⟩ := hit_between (h₁.trans_eq (gap_zero u x).symm)
    (h₂.trans_eq (gap_zero v y).symm) ht
  exact ⟨p,hp,hp',((gap_cmp (thru u x) hp).2.2.mp ((gap_zero u x).trans hl.symm)).symm,
    ((gap_cmp (thru v y) hp').2.2.mp (hr.trans (gap_zero v y).symm)).symm⟩

theorem couple (ht : u.1 < v.1) (R : Pt → Pt → Pt → Prop) :
    ∀ p ∈ ({u,v} : Finset Pt), ∀ q ∈ ({u,v} : Finset Pt), ∀ r ∈ ({u,v} : Finset Pt),
      p.1 < q.1 → q.1 < r.1 → R p q r := by
  intro p hp q hq r hr a b
  simp only [mem_insert,mem_singleton] at hp hq hr
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> rcases hr with rfl|rfl <;> exfalso <;> linarith

theorem Lower.pair (ht : u.1 < v.1) : Lower {u,v} :=
  couple ht (fun a b c => sec a b < sec b c)
theorem Upper.pair (ht : u.1 < v.1) : Upper {u,v} :=
  couple ht (fun a b c => sec b c < sec a b)

theorem Shape.join_chain (h : Shape k P) (g : Shape k' Q) (he : P.b = Q.a) :
    Chain (P.V ∪ Q.V) :=
  union_chain h.chain g.chain h.snd (by rw [he];exact g.fst)
    (fun _ hx => (h.bounds _ hx).2) (fun _ hx => by rw [he];exact (g.bounds _ hx).1)

theorem Shape.join_relation (h : Shape k P) (g : Shape k' Q) (he : P.b = Q.a)
    (R : Chord → Chord → Prop)
    (hl : ∀ a b c, Next P.V a b → Next P.V b c → R (a,b) (b,c))
    (hr : ∀ a b c, Next Q.V a b → Next Q.V b c → R (a,b) (b,c))
    (hm : ∀ e ∈ P.E, ∀ f ∈ Q.E, e.2 = P.b → f.1 = Q.a → R e f) :
    ∀ a b c, Next (P.V ∪ Q.V) a b → Next (P.V ∪ Q.V) b c → R (a,b) (b,c) := by
  have hc := h.join_chain g he
  have left (v : Pt) (hv : v ∈ P.V ∪ Q.V) (hx : v.1 ≤ P.b.1) : v ∈ P.V := by
    rcases mem_union.mp hv with z|z
    · exact z
    · have hb := (g.bounds _ z).1
      rw [← he] at hb
      rw [hc.eq hv (mem_union_left _ h.snd) (hx.antisymm hb)]
      exact h.snd
  have right (v : Pt) (hv : v ∈ P.V ∪ Q.V) (hx : P.b.1 ≤ v.1) : v ∈ Q.V := by
    rcases mem_union.mp hv with z|z
    · rw [hc.eq hv (mem_union_left _ h.snd) ((h.bounds _ z).2.antisymm hx),he]
      exact g.fst
    exact z
  have nl {a b} (hn : Next (P.V ∪ Q.V) a b) (hx : b.1 ≤ P.b.1) : Next P.V a b :=
    hn.mono subset_union_left (left _ hn.lm (hn.lt.le.trans hx)) (left _ hn.rm hx)
  have nr {a b} (hn : Next (P.V ∪ Q.V) a b) (hx : P.b.1 ≤ a.1) : Next Q.V a b :=
    hn.mono subset_union_right (right _ hn.lm hx) (right _ hn.rm (hx.trans hn.lt.le))
  intro a b c hab hbc
  have h₀ : P.b ∈ P.V ∪ Q.V := mem_union_left _ h.snd
  rcases lt_trichotomy b.1 P.b.1 with ht|ht|ht
  · exact hl _ _ _ (nl hab ht.le) (nl hbc ((hbc.none h₀).resolve_left ht.not_ge))
  · have hz := hc.eq hab.rm h₀ ht
    exact hm _ (h.neighbours (nl hab ht.le)) _ (g.neighbours (nr hbc ht.ge)) hz (hz.trans he)
  exact hr _ _ _ (nr hab ((hab.none h₀).resolve_right ht.not_ge)) (nr hbc ht.le)

theorem Lower.glue (h : Shape k P) (g : Shape k' Q) (he : P.b = Q.a)
    (hl : Lower P.V) (hr : Lower Q.V)
    (hm : ∀ e ∈ P.E, ∀ f ∈ Q.E, e.2 = P.b → f.1 = Q.a → (wire e).1 < (wire f).1) :
    Lower (P.V ∪ Q.V) :=
  (Lower.local_iff (h.join_chain g he)).mpr <|
    h.join_relation g he (fun e f => (wire e).1 < (wire f).1)
      ((Lower.local_iff h.chain).mp hl) ((Lower.local_iff g.chain).mp hr) hm

theorem Upper.glue (h : Shape k P) (g : Shape k' Q) (he : P.b = Q.a)
    (hl : Upper P.V) (hr : Upper Q.V)
    (hm : ∀ e ∈ P.E, ∀ f ∈ Q.E, e.2 = P.b → f.1 = Q.a → (wire f).1 < (wire e).1) :
    Upper (P.V ∪ Q.V) :=
  (Upper.local_iff (h.join_chain g he)).mpr <|
    h.join_relation g he (fun e f => (wire f).1 < (wire e).1)
      ((Upper.local_iff h.chain).mp hl) ((Upper.local_iff g.chain).mp hr) hm

theorem Lower.above (h : Shape k P) (ha : Lower P.V) (hl : 0 ≤ gap l P.a)
    (hr : 0 ≤ gap l P.b) : Tracks P l := by
  have strict (z) (hz : z ∈ P.V) (a : P.a.1 < z.1) (b : z.1 < P.b.1) : 0 < gap l z := by
    by_contra! hn
    have hl' := (gap_cmp l a).1
    have hr' := (gap_cmp l b).2.1
    exact ((not_lt.mp (mt hr'.mpr (hn.trans hr).not_gt)).trans
      (not_lt.mp (mt hl'.mpr (hn.trans hl).not_gt))).not_gt (ha _ h.fst _ hz _ h.snd a b)
  apply Tracks.over h
  intro x hx
  refine ⟨?_,strict x hx⟩
  rcases (h.bounds x hx).1.eq_or_lt with hb|hb
  · rwa [h.chain.eq hx h.fst hb.symm]
  rcases (h.bounds x hx).2.eq_or_lt with hc|hc
  · rwa [h.chain.eq hx h.snd hc]
  exact (strict x hx hb hc).le

theorem Upper.below (h : Shape k P) (ha : Upper P.V) (hl : gap l P.a ≤ 0)
    (hr : gap l P.b ≤ 0) : Tracks P l := by
  have strict (z) (hz : z ∈ P.V) (a : P.a.1 < z.1) (b : z.1 < P.b.1) : gap l z < 0 := by
    by_contra! hn
    have hl' := (gap_cmp l a).2.1
    have hr' := (gap_cmp l b).1
    exact ((not_lt.mp (mt hl'.mpr (hl.trans hn).not_gt)).trans
      (not_lt.mp (mt hr'.mpr (hr.trans hn).not_gt))).not_gt (ha _ h.fst _ hz _ h.snd a b)
  apply Tracks.under h
  intro x hx
  refine ⟨?_,strict x hx⟩
  rcases (h.bounds x hx).1.eq_or_lt with hb|hb
  · rwa [h.chain.eq hx h.fst hb.symm]
  rcases (h.bounds x hx).2.eq_or_lt with hc|hc
  · rwa [h.chain.eq hx h.snd hc]
  exact (strict x hx hb hc).le

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {u v w z : Pt} {k : ℕ} {P Q : Row} {V : Finset Pt} {E : Finset Chord}
    {e : Chord} {l : Wire} {a b : ℝ} {d : Bool}

theorem OnH.secant (h : OnH u) (g : OnH v) (ht : u.1 < v.1) : sec u v = 1 := by
  unfold sec
  rw [show v.2 = v.1 from g,show u.2 = u.1 from h,div_self (sub_ne_zero.mpr ht.ne')]

theorem Flat.slope (h : Flat e) (ht : e.1.1 < e.2.1) : (wire e).1 = 1 :=
  h.1.secant h.2 ht

theorem OnH.before (h : OnH u) (ht : u.1 < v.1) (hv : v.2 < v.1) : sec u v < 1 := by
  rw [sec_lt ht]
  unfold OnH at h
  linarith

theorem OnH.after (h : OnH v) (ht : u.1 < v.1) (hu : u.2 < u.1) : 1 < sec u v := by
  rw [lt_sec ht]
  unfold OnH at h
  linarith

theorem diag_tree (hk : 0 < k) (ht : u.1 < v.1) (hu : OnH u) (hv : OnH v) :
    ∃ V E, Tree k u v V E ∧ ∀ x ∈ V, OnH x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction n generalizing u v with
  | zero => exact ⟨_,_,Tree.leaf ht,by simp [hu,hv]⟩
  | succ n ih =>
    obtain ⟨a,ha,hb⟩ := exists_between ht
    obtain ⟨_,_,hl,hl'⟩ := ih (v:=H a) ha hu rfl
    obtain ⟨_,_,hr,hr'⟩ := ih (u:=H a) hb rfl hv
    exact ⟨_,_,hl.split hr,fun x h => (mem_union.mp h).elim (hl' x) (hr' x)⟩

theorem Tree.soft (h : Tree k u v V E) (hh : ∀ p ∈ V, p.2 ≤ p.1)
    (hmid : ∀ p ∈ V, u.1 < p.1 → p.1 < v.1 → OnH p) :
    Built true k (oneRow u v V E) := by
  have hr := Shape.one h
  have hnext {p q} (hn : Next (oneRow u v V E).J p q) : p = u ∧ q = v := by
    have hx := hn.lm
    have hy := hn.rm
    have ha := hn.lt
    have hb := h.lt
    simp only [oneRow,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | exact ⟨rfl,rfl⟩ | exfalso;linarith
  refine ⟨hr,?_,?_,?_⟩
  · intro p q _
    left
    intro x y z hxy hyz
    have hx : x ∈ V := (mem_carries.mp hxy.lm).1
    have hy : y ∈ V := (mem_carries.mp hxy.rm).1
    have hz : z ∈ V := (mem_carries.mp hyz.rm).1
    have hm := hmid _ hy ((h.box hx).1.trans_lt hxy.lt) (hyz.lt.trans_le (h.box hz).2)
    rcases (hh _ hx).eq_or_lt with hx'|hx'
    · rcases (hh _ hz).eq_or_lt with hz'|hz'
      · exact Or.inr ⟨⟨rfl,hx',hm⟩,⟨rfl,hm,hz'⟩⟩
      · exact Or.inl ((hm.before hyz.lt hz').trans_eq (OnH.secant hx' hm hxy.lt).symm)
    · have hh' := hm.after hxy.lt hx'
      have hle : sec y z ≤ 1 := by
        rw [sec_le hyz.lt]
        unfold OnH at hm
        linarith [hh _ hz]
      exact .inl (hle.trans_lt hh')
  · intro p hp
    left
    intro e he f hf a b
    have ht := h.in_box he
    have ht' := h.in_box hf
    rw [a] at ht
    rw [b] at ht'
    simp only [oneRow,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> exfalso <;> linarith
  · intro l hl p q hn
    left
    obtain ⟨rfl,rfl⟩ := hnext hn
    obtain ⟨e,he,-,rfl⟩ := Wires.mem.mp hl
    exact mem_image_of_mem _ (mem_inside.mpr ⟨he,(h.in_box he).1,(h.in_box he).2.2⟩)

structure Blank (k : ℕ) (P : Row) : Prop where
  built : Built true k P
  diag : ∀ x ∈ P.V, OnH x
  size : P.E.card = weight k

theorem blank (hk : 0 < k) (ht : u.1 < v.1) (hu : OnH u) (hv : OnH v) :
    ∃ P, Blank k P ∧ P.a = u ∧ P.b = v := by
  obtain ⟨V,E,hT,hV⟩ := diag_tree hk ht hu hv
  exact ⟨_,⟨hT.soft (fun x hx => (hV x hx).le) (fun x hx _ _ => hV x hx),hV,hT.size⟩,rfl,rfl⟩

theorem Blank.flat (h : Blank k P) (he : e ∈ P.E) : Flat e :=
  ⟨h.diag _ (h.built.edges _ he).1,h.diag _ (h.built.edges _ he).2.1⟩

theorem Blank.none (h : Blank k P) (hl : l ∈ Wires true P) : False := by
  obtain ⟨e,he,hf,-⟩ := Wires.mem.mp hl
  exact hf ⟨rfl,h.flat he⟩

theorem Wires.count (d : Bool) (P : Row) : (Wires d P).card ≤ P.E.card :=
  card_image_le.trans (card_filter_le _ _)

theorem deferE.count (P : Row) : (deferE P).card ≤ P.E.card := card_filter_le _ _
theorem deferE.cat_le (P Q : Row) :
    (deferE (cat P Q)).card ≤ (deferE P).card + (deferE Q).card := by
  unfold deferE
  rw [show (cat P Q).E = P.E ∪ Q.E from rfl,filter_union]
  exact card_union_le _ _

theorem Wires.cat_le (d : Bool) (P Q : Row) :
    (Wires d (cat P Q)).card ≤ (Wires d P).card + (Wires d Q).card := by
  rw [Wires.cat_eq]
  exact card_union_le _ _

theorem sources.cat_eq (P Q : Row) : sources (cat P Q) = sources P ∪ sources Q :=
  filter_union _ _ _

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {k : ℕ} {u v p q : Pt} {a b : ℝ} {l : Wire} {P Q : Row}

-- A downward departure from the diagonal and its upward counterpart.
theorem depart_tree (hk : 0 < k) (ht : u.1 < v.1) (hu : OnH u)
    (hv : v.2 < v.1) (ha : a < sec u v) :
    ∃ V E, Tree k u v V E ∧ (∀ p ∈ V, p = v ∨ OnH p) ∧
      ∀ e ∈ E, ¬ Flat e → e.2 = v ∧ a < (wire e).1 ∧ (wire e).1 ≤ sec u v := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction n generalizing u with
  | zero =>
    refine ⟨_,_,Tree.leaf ht,by simp [hu],?_⟩
    intro e he _
    rw [mem_singleton] at he
    subst e
    exact ⟨rfl,ha,le_rfl⟩
  | succ n ih =>
    obtain ⟨y,hy,hy'⟩ := exists_between ha
    obtain ⟨p,hp,hp',hx,hx'⟩ := split_sec ht (hu.before ht hv) hy'
    have hd : OnH p := by
      have h₀ := eq_sec hp.ne
      rw [hx] at h₀
      unfold OnH at *
      linarith
    obtain ⟨V,A,hA,hV⟩ := diag_tree (Nat.succ_pos n) hp hu hd
    obtain ⟨U,B,hB,hU,hE⟩ := ih hp' hd (hy.trans_eq hx'.symm)
    refine ⟨_,_,hA.split hB,?_,?_⟩
    · intro z hz
      exact (mem_union.mp hz).elim (fun h => .inr (hV z h)) (hU z)
    · intro e he hf
      rcases mem_insert.mp he with rfl|he
      · exact ⟨rfl,ha,le_rfl⟩
      rcases mem_union.mp he with h|h
      · exact (hf ⟨hV _ (hA.edge h).1,hV _ (hA.edge h).2.1⟩).elim
      · obtain ⟨h₁,h₂,h₃⟩ := hE _ h hf
        exact ⟨h₁,h₂,h₃.trans (hx'.trans_lt hy').le⟩

theorem return_tree (hk : 0 < k) (ht : u.1 < v.1) (hu : u.2 < u.1)
    (hv : OnH v) (ha : sec u v < b) :
    ∃ V E, Tree k u v V E ∧ (∀ p ∈ V, p = u ∨ OnH p) ∧
      ∀ e ∈ E, ¬ Flat e → e.1 = u ∧ sec u v ≤ (wire e).1 ∧ (wire e).1 < b := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction n generalizing v with
  | zero =>
    refine ⟨_,_,Tree.leaf ht,by simp [hv],?_⟩
    intro e he _
    rw [mem_singleton] at he
    subst e
    exact ⟨rfl,le_rfl,ha⟩
  | succ n ih =>
    obtain ⟨y,hy,hy'⟩ := exists_between ha
    obtain ⟨p,hp,hp',hx,hx'⟩ := split_sec ht hy (hv.after ht hu)
    have hd : OnH p := by
      have h₀ := eq_sec hp'.ne
      rw [hx'] at h₀
      unfold OnH at *
      linarith
    obtain ⟨V,A,hA,hV,hE⟩ := ih hp hd (hx.trans_lt hy')
    obtain ⟨U,B,hB,hU⟩ := diag_tree (Nat.succ_pos n) hp' hd hv
    refine ⟨_,_,hA.split hB,?_,?_⟩
    · intro z hz
      exact (mem_union.mp hz).elim (hV z) (fun h => .inr (hU z h))
    · intro e he hf
      rcases mem_insert.mp he with rfl|he
      · exact ⟨rfl,le_rfl,ha⟩
      rcases mem_union.mp he with h|h
      · obtain ⟨h₁,h₂,h₃⟩ := hE _ h hf
        exact ⟨h₁,(hy.trans_eq hx.symm).le.trans h₂,h₃⟩
      · exact (hf ⟨hU _ (hB.edge h).1,hU _ (hB.edge h).2.1⟩).elim

structure OutWing (k : ℕ) (a b : ℝ) (v : Pt) (P : Row) : Prop where
  built : Built true k P
  start : OnH P.a
  last : P.b = v
  low : v.2 < v.1
  diag : ∀ p ∈ P.V, p = v ∨ OnH p
  lines : ∀ l ∈ Wires true P, gap l v = 0 ∧ a < l.1 ∧ l.1 < b
  size : P.E.card = weight k

structure InWing (k : ℕ) (a b : ℝ) (u : Pt) (P : Row) : Prop where
  built : Built true k P
  first : P.a = u
  finish : OnH P.b
  low : u.2 < u.1
  diag : ∀ p ∈ P.V, p = u ∨ OnH p
  lines : ∀ l ∈ Wires true P, gap l u = 0 ∧ a < l.1 ∧ l.1 < b
  size : P.E.card = weight k

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {k : ℕ} {u v p q : Pt} {a b x : ℝ} {l : Wire} {P Q : Row}

theorem depart_full {a b : ℝ} (hk : 0 < k) (ha : a < b) (hb : b < 1) (hv : v.2 < v.1) :
    ∃ P, OutWing k a b v P ∧ (P.a,P.b) ∈ P.E := by
  obtain ⟨m,h₁,h₂⟩ := exists_between ha
  let u := H ((v.2-m*v.1)/(1-m))
  have ht : u.1 < v.1 := by
    apply (div_lt_iff₀ (show 0 < 1-m by linarith)).mpr
    linarith
  have hu : OnH u := rfl
  have hs : sec u v = m := by
    have he : u.1*(1-m) = v.2-m*v.1 := div_mul_cancel₀ _ (by linarith)
    rw [sec,div_eq_iff (by linarith : v.1-u.1 ≠ 0)]
    rw [show u.2 = u.1 from hu]
    linarith
  obtain ⟨V,E,hT,hV,hE⟩ := depart_tree hk ht hu hv (h₁.trans_eq hs.symm)
  refine ⟨oneRow u v V E,⟨?_,hu,rfl,hv,hV,?_,hT.size⟩,hT.root⟩
  · apply hT.soft
    · intro p hp
      rcases hV p hp with rfl|h
      · exact hv.le
      exact h.le
    · exact fun p hp _ h => (hV p hp).resolve_left (fun e => h.ne (congrArg Prod.fst e))
  · intro l hl
    obtain ⟨e,he,hf,rfl⟩ := Wires.mem.mp hl
    obtain ⟨h,h₃,h₄⟩ := hE _ he (fun h => hf ⟨rfl,h⟩)
    exact ⟨by rw [← h];exact wire_right (hT.edge he).2.2,h₃,h₄.trans_lt (hs.trans_lt h₂)⟩

theorem depart (hk : 0 < k) (ha : a < b) (hb : b < 1) (hv : v.2 < v.1) :
    ∃ P, OutWing k a b v P := by
  obtain ⟨P,h,-⟩ := depart_full hk ha hb hv
  exact ⟨P,h⟩

theorem arrive (hk : 0 < k) (ha : a < b) (hb : 1 < a) (hu : u.2 < u.1) :
    ∃ P, InWing k a b u P := by
  obtain ⟨m,h₁,h₂⟩ := exists_between ha
  let v := H ((m*u.1-u.2)/(m-1))
  have ht : u.1 < v.1 := by
    apply (lt_div_iff₀ (show 0 < m-1 by linarith)).mpr
    linarith
  have hv : OnH v := rfl
  have hs : sec u v = m := by
    have he : v.1*(m-1) = m*u.1-u.2 := div_mul_cancel₀ _ (by linarith)
    rw [sec,div_eq_iff (by linarith : v.1-u.1 ≠ 0)]
    rw [show v.2 = v.1 from hv]
    linarith
  obtain ⟨V,E,hT,hV,hE⟩ := return_tree hk ht hu hv (hs.trans_lt h₂)
  refine ⟨oneRow u v V E,?_,rfl,hv,hu,hV,?_,hT.size⟩
  · apply hT.soft
    · intro p hp
      rcases hV p hp with rfl|h
      · exact hu.le
      exact h.le
    · exact fun p hp h _ => (hV p hp).resolve_left (fun e => h.ne (congrArg Prod.fst e.symm))
  · intro l hl
    obtain ⟨e,he,hf,rfl⟩ := Wires.mem.mp hl
    obtain ⟨h,h₃,h₄⟩ := hE _ he (fun h => hf ⟨rfl,h⟩)
    exact ⟨by rw [← h];exact wire_left _,(h₁.trans_eq hs.symm).trans_le h₃,h₄⟩

theorem OutWing.gap_start (h : OutWing k a b v P) (hb : b < 1) (hl : l ∈ Wires true P) :
    0 ≤ gap l P.a := by
  obtain ⟨e,he,hf,rfl⟩ := Wires.mem.mp hl
  have hp := (h.built.edges _ he).2.2
  have hm : OnH e.1 := (h.diag _ (h.built.edges _ he).1).resolve_left fun hh =>
    hp.not_ge ((h.built.box he).2.trans_eq (congrArg Prod.fst (h.last.trans hh.symm)))
  rcases (h.built.box he).1.eq_or_lt with ht|ht
  · rw [h.built.chain.eq h.built.fst (h.built.edges _ he).1 ht,wire_left]
  exact ((wire_left e).symm.trans_lt (gap_down ht
    (((h.lines _ (Wires.edge he hf)).2.2.trans hb).trans_eq (h.start.secant hm ht).symm))).le

theorem InWing.gap_finish (h : InWing k a b u P) (ha : 1 < a) (hl : l ∈ Wires true P) :
    0 ≤ gap l P.b := by
  obtain ⟨e,he,hf,rfl⟩ := Wires.mem.mp hl
  have hp := (h.built.edges _ he).2.2
  have hm : OnH e.2 := (h.diag _ (h.built.edges _ he).2.1).resolve_left fun hh =>
    hp.not_ge ((congrArg Prod.fst (hh.trans h.first.symm)).trans_le (h.built.box he).1)
  rcases (h.built.box he).2.eq_or_lt with ht|ht
  · rw [h.built.chain.eq h.built.snd (h.built.edges _ he).2.1 ht.symm,wire_right hp]
  exact ((wire_right hp).symm.trans_lt (gap_up ht
    ((hm.secant h.finish ht).trans_lt (ha.trans (h.lines _ (Wires.edge he hf)).2.1)))).le

theorem OutWing.anchor (h : OutWing k a b v P) : Anchored P := by
  intro p hp hh l hl m hm hz hz'
  have ht : p.1 < v.1 := lt_of_le_of_ne
    (((h.built.bounds _ hp).2).trans_eq (congrArg Prod.fst h.last)) fun he => by
      have he' := h.built.chain.eq hp h.built.snd (he.trans (congrArg Prod.fst h.last.symm))
      rw [he',h.last] at hh
      exact h.low.ne hh
  exact gap_ext ht (hz.trans hz'.symm) ((h.lines _ hl).1.trans (h.lines _ hm).1.symm)

theorem InWing.anchor (h : InWing k a b u P) : Anchored P := by
  intro p hp hh l hl m hm hz hz'
  have ht : u.1 < p.1 := lt_of_le_of_ne
    ((congrArg Prod.fst h.first.symm).trans_le (h.built.bounds _ hp).1) fun he => by
      have he' := h.built.chain.eq hp h.built.fst (he.symm.trans (congrArg Prod.fst h.first.symm))
      rw [he',h.first] at hh
      exact h.low.ne hh
  exact gap_ext ht ((h.lines _ hl).1.trans (h.lines _ hm).1.symm) (hz.trans hz'.symm)

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {k : ℕ} {d : Bool} {P Q : Row} {a b : ℝ} {l : Wire} {e : Chord}
    {x y : Pt}

theorem Shape.right_under (h : Shape k P) (h₀ : gap l P.a ≤ 0)
    (hs : ∀ e ∈ P.E, l.1 < (wire e).1) : Tracks P l := by
  apply Tracks.under h
  intro p hp
  have hn := fun ht => (h.gap_low hs h.fst hp ht).trans_le h₀
  refine ⟨?_,fun a _ => hn a⟩
  rcases (h.bounds _ hp).1.eq_or_lt with h'|h'
  · rwa [h.chain.eq hp h.fst h'.symm]
  exact (hn h').le

theorem Shape.right_over (h : Shape k P) (h₀ : 0 ≤ gap l P.a)
    (hs : ∀ e ∈ P.E, (wire e).1 < l.1) : Tracks P l := by
  apply Tracks.over h
  intro p hp
  have hn := fun ht => h₀.trans_lt (h.gap_high hs h.fst hp ht)
  refine ⟨?_,fun a _ => hn a⟩
  rcases (h.bounds _ hp).1.eq_or_lt with h'|h'
  · rwa [h.chain.eq hp h.fst h'.symm]
  exact (hn h').le

theorem Shape.left_under (h : Shape k P) (h₀ : gap l P.b ≤ 0)
    (hs : ∀ e ∈ P.E, (wire e).1 < l.1) : Tracks P l := by
  apply Tracks.under h
  intro p hp
  have hn := fun ht => (h.gap_high hs hp h.snd ht).trans_le h₀
  refine ⟨?_,fun _ a => hn a⟩
  rcases (h.bounds _ hp).2.eq_or_lt with h'|h'
  · rwa [h.chain.eq hp h.snd h']
  exact (hn h').le

theorem Shape.left_over (h : Shape k P) (h₀ : 0 ≤ gap l P.b)
    (hs : ∀ e ∈ P.E, l.1 < (wire e).1) : Tracks P l := by
  apply Tracks.over h
  intro p hp
  have hn := fun ht => h₀.trans_lt (h.gap_low hs hp h.snd ht)
  refine ⟨?_,fun _ a => hn a⟩
  rcases (h.bounds _ hp).2.eq_or_lt with h'|h'
  · rwa [h.chain.eq hp h.snd h']
  exact (hn h').le

theorem Shape.complete (h : Shape k P) (he : e ∈ P.E) :
    wire e ∈ Wires true P ∨ (wire e).1 = 1 := by
  by_cases hh : Flat e
  · exact .inr (hh.slope (h.edges _ he).2.2)
  · exact .inl (Wires.edge he fun hs => hh hs.2)

theorem Shape.locate (h : Shape k P) (hl : l ∈ Wires d P) :
    ∃ p ∈ P.V, gap l p = 0 := by
  obtain ⟨e,he,_,rfl⟩ := Wires.mem.mp hl
  exact ⟨_,(h.edges _ he).1,wire_left e⟩

theorem Shape.before_all (h : Shape k P) (hs : ∀ e ∈ P.E, a < (wire e).1)
    (ht : l.1 ≤ a) (h₀ : gap l P.a < 0) (hp : x ∈ P.V) : gap l x < 0 := by
  rcases (h.bounds _ hp).1.eq_or_lt with h'|h'
  · rwa [h.chain.eq hp h.fst h'.symm]
  exact (h.gap_low (fun f hf => ht.trans_lt (hs f hf)) h.fst hp h').trans h₀

theorem Anchored.cat (ha : Anchored P) (hb : Anchored Q)
    (hl : ∀ p ∈ P.V, OnH p → ∀ l ∈ Wires true Q, gap l p ≠ 0)
    (hr : ∀ p ∈ Q.V, OnH p → ∀ l ∈ Wires true P, gap l p ≠ 0) :
    Anchored (cat P Q) := by
  unfold Anchored
  rw [Wires.cat_eq]
  intro p hp h l hl' m hm' hx hy
  rcases mem_union.mp hp with h'|h'
  · exact ha _ h' h _ ((mem_union.mp hl').resolve_right fun hv => hl p h' h _ hv hx)
      _ ((mem_union.mp hm').resolve_right fun hv => hl p h' h _ hv hy) hx hy
  · exact hb _ h' h _ ((mem_union.mp hl').resolve_left fun hv => hr p h' h _ hv hx)
      _ ((mem_union.mp hm').resolve_left fun hv => hr p h' h _ hv hy) hx hy

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {k : ℕ} {α L a b : ℝ} {u : Pt} {P Q : Row} {f : Chord} {l : Wire}

theorem OutWing.hemi (h : OutWing k a b u P) (p) (hp : p ∈ P.V) : p.2 ≤ p.1 := by
  rcases h.diag _ hp with rfl|hh
  · exact h.low.le
  exact hh.le

theorem InWing.hemi (h : InWing k a b u P) (p) (hp : p ∈ P.V) : p.2 ≤ p.1 := by
  rcases h.diag _ hp with rfl|hh
  · exact h.low.le
  exact hh.le

theorem OutWing.exit (h : OutWing k a b u P) (hf : f ∈ P.E) (he : f.2 = P.b) :
    wire f ∈ Wires true P := by
  apply Wires.edge hf
  intro hs
  exact h.low.ne (by rw [← h.last,← he];exact hs.2.2)

theorem InWing.enter (h : InWing k a b u P) (hf : f ∈ P.E) (he : f.1 = P.a) :
    wire f ∈ Wires true P := by
  apply Wires.edge hf
  intro hs
  exact h.low.ne (by rw [← h.first,← he];exact hs.2.1)

-- Two wings suffice to start the induction. Only their common tip is needed
-- as a target for the next stage.
theorem seed_stage (h : OutWing k (-α) 0 u P) (g : InWing k L (L+1) u Q)
    (ha : 0 < α) (hL : 2 < L) : Stage k α L (cat P Q) := by
  have ht := h.built.toShape
  have hg := g.built.toShape
  have hb (l) (hl : l ∈ Wires true P) : gap l Q.a = 0 := by
    rw [g.first];exact (h.lines _ hl).1
  have hc (l) (hl : l ∈ Wires true Q) : gap l P.b = 0 := by
    rw [h.last];exact (g.lines _ hl).1
  have left (l) (hl : l ∈ Wires true P) (f) (hf : f ∈ Q.E) : l.1 < (wire f).1 := by
    have hl' := (h.lines _ hl).2.2
    rcases hg.complete hf with hh|hh
    · linarith [(g.lines _ hh).2.1]
    · linarith
  have right (l) (hl : l ∈ Wires true Q) (f) (hf : f ∈ P.E) : (wire f).1 < l.1 := by
    have hl' := (g.lines _ hl).2.1
    rcases ht.complete hf with hh|hh
    · linarith [(h.lines _ hh).2.2]
    · linarith
  refine ⟨h.built.append g.built (h.last.trans g.first.symm)
      (.inl fun e he f hf he' _ => left _ (h.exit he he') f hf)
      (fun l hl => hg.right_under (hb l hl).le (left l hl))
      (fun l hl => ht.left_under (hc l hl).le (right l hl)),
    h.start,g.finish,fun p hp => (mem_union.mp hp).elim (h.hemi p) (g.hemi p),
    h.anchor.cat g.anchor ?_ ?_,?_⟩
  · intro p hp hh l hl
    have hlt : p.1 < P.b.1 := lt_of_le_of_ne (ht.bounds _ hp).2 (fun he => h.low.ne (by
      rw [← h.last,← ht.chain.eq hp ht.snd he];exact hh))
    exact ((ht.gap_high (right l hl) hp ht.snd hlt).trans_eq (hc l hl)).ne
  · intro p hp hh l hl
    have hlt : Q.a.1 < p.1 := lt_of_le_of_ne (hg.bounds _ hp).1 (fun he => g.low.ne (by
      rw [← g.first,← hg.chain.eq hp hg.fst he.symm];exact hh))
    exact ((hg.gap_low (left l hl) hg.fst hp hlt).trans_eq (hb l hl)).ne
  · rw [Wires.cat_eq]
    intro l hl
    rcases mem_union.mp hl with hl|hl
    · exact .inl ⟨abs_lt.mpr ⟨(h.lines _ hl).2.1,(h.lines _ hl).2.2.trans ha⟩,
        h.gap_start (by norm_num) hl,
        (hg.gap_low (left l hl) hg.fst hg.snd hg.lt).le.trans_eq (hb l hl)⟩
    · exact .inr ⟨(g.lines _ hl).2.1,
        (ht.gap_high (right l hl) ht.fst ht.snd ht.lt).le.trans_eq (hc l hl),
        g.gap_finish (by linarith) hl⟩

theorem seed (hk : 0 < k) (ha : 0 < α) (hL : 2 < L) :
    ∃ P, Stage k α L P ∧ 1 ≤ (sources P).card ∧ (Wires true P).card ≤ 2 * weight k ∧
      (deferE P).card ≤ 2 * weight k := by
  have hu : ((1,0) : Pt).2 < ((1,0) : Pt).1 := by norm_num
  obtain ⟨P,h⟩ := depart (v:=(1,0)) hk (neg_lt_zero.mpr ha) (by norm_num) hu
  obtain ⟨Q,g⟩ := arrive (u:=(1,0)) hk (show L < L+1 by linarith) (by linarith) hu
  have hh : (1,0) ∈ sources (cat P Q) := by
    refine mem_filter.mpr ⟨mem_union_left _ ?_,hu⟩
    rw [← h.last]
    exact h.built.last
  have hs : (cat P Q).E.card ≤ 2*weight k := by
    apply (card_union_le P.E Q.E).trans
    rw [h.size,g.size,two_mul]
  exact ⟨_,seed_stage h g ha hL,card_pos.mpr ⟨_,hh⟩,(Wires.count _ _).trans hs,
    (deferE.count _).trans hs⟩

end Kup
end
