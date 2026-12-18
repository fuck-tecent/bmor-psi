import Conjectures.Cuts.Refute70885568e017a18fede9321f.Geometry

-- Rank jumps, compensation at junctions, projective charts, and duality.

noncomputable section
namespace Kup
open Finset
open scoped Classical

def net (W : Finset Wire) (p : Pt) : ℤ :=
  ((W.filter (fun l => 0 < gap l p)).card : ℤ) - (W.filter (fun l => gap l p < 0)).card

def slNet (W : Finset Wire) (s : ℝ) : ℤ :=
  ((W.filter (fun l => s < l.1)).card : ℤ) - (W.filter (fun l => l.1 < s)).card

def Off (J : Finset Pt) (x : ℝ) : Prop := ∀ j ∈ J, x ≠ j.1

structure RankCert (k : ℕ) (J : Finset Pt) (W : Finset Wire) (s : ℝ)
    (c : ℝ → ℤ) : Prop where
  nonempty : J.Nonempty
  chain : Chain J
  parallel : (W.filter (fun l => l.1 = s)).card = 2*k
  left : ∀ x : ℝ, (∀ j ∈ J, x < j.1) → c x = (k : ℤ) - slNet W s
  right : ∀ x : ℝ, (∀ j ∈ J, j.1 < x) → c x = slNet W s - k
  flat : ∀ x y : ℝ, x ≤ y → (∀ j ∈ J, j.1 < x ∨ y < j.1) → c x = c y
  incident : ∀ j ∈ J, 2*k ≤ (W.filter (fun l => gap l j = 0)).card
  jump : ∀ j ∈ J, ∀ x y : ℝ, x < j.1 → j.1 < y →
    (∀ z ∈ J, x ≤ z.1 → z.1 ≤ y → z = j) →
    2*(k : ℤ) ≤ |c x + c y - 2*net W j| ∧ Even (c x - c y) ∧
    |c x + c y - 2*net W j| + 2*(k : ℤ) ≤ 2*((W.filter (fun l => gap l j = 0)).card : ℤ)
  cross : ∀ p : Pt, Off J p.1 → 2 ≤ (W.filter (fun l => gap l p = 0)).card →
    (k : ℤ) ≤ |net W p - c p.1|
  steep : ∃ B : ℝ, ∀ j ∈ J, ∀ l : Wire, B < |l.1| → gap l j = 0 →
    ∀ x : ℝ, Off J x →
    (0 < l.1*(x-j.1) → net W (x, atX l x) ≤ c x - k) ∧
    (l.1*(x-j.1) < 0 → c x + k ≤ net W (x, atX l x))

def Unbalanced (k : ℕ) (X : Finset Pt) : Prop :=
  2 ≤ X.card ∧ ∀ p ∈ X, ∀ q ∈ X, p ≠ q →
    let D := fun x : Pt => (q.1-p.1)*(x.2-p.2)-(q.2-p.2)*(x.1-p.1)
    (k : ℤ) ≤ |((X.filter (fun x => 0 < D x)).card : ℤ) -
      ((X.filter (fun x => D x < 0)).card : ℤ)|

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

def projL (u : Pt) (l : Wire) : Wire := (atX l u.1 + l.1, -l.1)
def projR (v : Pt) (l : Wire) : Wire := (l.1 - atX l v.1, atX l v.1)

structure Panel (k : ℕ) (W : Finset Wire) (p q : Pt) (V : Finset Pt)
    (E : Finset Chord) : Prop where
  tree : Tree k p q V E
  curve : Upper V ∨ Lower V
  mem : ∀ e ∈ E, wire e ∈ W
  clear : ∀ l ∈ W, l ∉ E.image wire → Clear l p q V

structure Panels (k : ℕ) (W : Finset Wire) (s : ℝ) (J V : Finset Pt)
    (E : Finset Chord) (u v : Pt) (VL VR : Finset Pt)
    (EL ER : Finset Chord) : Prop where
  chain : Chain J
  first : u ∈ J
  last : v ∈ J
  lt : u.1 < v.1
  bounds : ∀ z ∈ J, u.1 ≤ z.1 ∧ z.1 ≤ v.1
  parallel : (W.filter (fun l => l.1 = s)).card = 2*k
  middle : ∀ p q : Pt, Next J p q → Panel k W p q (carries V p q) (inside E p q)
  join : ∀ j ∈ J, u.1 < j.1 → j.1 < v.1 → JoinOK E j
  left : Panel k (W.image (projL u)) (0,-s) (1,u.2) VL EL
  right : Panel k (W.image (projR v)) (0,v.2) (1,s) VR ER
  left_parallel : ∀ l ∈ W, ∀ m ∈ W, l.1 = s → m.1 = s →
    projL u l ∈ EL.image wire → projL u m ∉ EL.image wire → l.2 < m.2
  right_parallel : ∀ l ∈ W, ∀ m ∈ W, l.1 = s → m.1 = s →
    projR v l ∈ ER.image wire → projR v m ∉ ER.image wire → m.2 < l.2
  left_join : ∀ l ∈ W, projL u l ∈ EL.image wire → gap l u = 0 →
    ∀ e ∈ E, e.1 = u → (wire e).1 < l.1
  right_join : ∀ l ∈ W, projR v l ∈ ER.image wire → gap l v = 0 →
    ∀ e ∈ E, e.2 = v → l.1 < (wire e).1

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

namespace Rank

def sg (z : ℝ) : ℤ := (if 0 < z then 1 else 0) - (if z < 0 then 1 else 0)

lemma sg_pos {z : ℝ} (h : 0 < z) : sg z = 1 := by simp [sg, h, not_lt.mpr h.le]
lemma sg_neg {z : ℝ} (h : z < 0) : sg z = -1 := by simp [sg, h, not_lt.mpr h.le]
@[simp] lemma sg_zero : sg 0 = 0 := by simp [sg]
lemma sg_le (z : ℝ) : sg z ≤ 1 := by unfold sg; split_ifs <;> omega
lemma le_sg (z : ℝ) : -1 ≤ sg z := by unfold sg; split_ifs <;> omega

lemma sg_step {x y : ℝ} (h : x < y) :
    sg x + (if x = 0 then 1 else 0) ≤ sg y ∧
    sg x + (if y = 0 then 1 else 0) ≤ sg y := by
  unfold sg
  split_ifs <;> first | omega | linarith

lemma net_sum (W : Finset Wire) (p : Pt) : net W p = ∑ l ∈ W, sg (gap l p) := by
  simp [net, sg, sum_sub_distrib]

lemma sl_sum (W : Finset Wire) (s : ℝ) : slNet W s = ∑ l ∈ W, sg (l.1 - s) := by
  simp [slNet, sg, sum_sub_distrib, sub_pos, sub_neg]

lemma net_lower (W : Finset Wire) {p q : Pt} (hx : p.1 = q.1) (hy : p.2 < q.2) :
    net W q + ((W.filter (fun l => gap l p = 0)).card : ℤ) ≤ net W p ∧
    net W q + ((W.filter (fun l => gap l q = 0)).card : ℤ) ≤ net W p := by
  have h (l : Wire) := sg_step (show gap l q < gap l p by unfold gap; rw [hx]; linarith)
  constructor
  · simpa [net_sum, sum_add_distrib, ← sum_filter] using sum_le_sum (s := W) (fun l _ => (h l).2)
  · simpa [net_sum, sum_add_distrib, ← sum_filter] using sum_le_sum (s := W) (fun l _ => (h l).1)

lemma parallel_lower {W : Finset Wire} {s : ℝ} {k : ℕ}
    (h : slNet W s = (k : ℤ)) (hm : (W.filter (fun l => l.1 = s)).card = 2*k)
    (t : ℝ) : (k : ℤ) ≤ |slNet W t| := by
  rcases lt_trichotomy s t with hst | rfl | hst
  · have hh : slNet W t + ((W.filter (fun l => l.1 = s)).card : ℤ) ≤ slNet W s := by
      simpa [sl_sum, sum_add_distrib, ← sum_filter, sub_eq_zero] using
        sum_le_sum (s := W) (fun l _ => (sg_step (show l.1-t < l.1-s by linarith)).2)
    rw [hm] at hh
    exact le_trans (by omega : (k : ℤ) ≤ -slNet W t) (neg_le_abs _)
  · exact h.symm.le.trans (le_abs_self _)
  · have hh : slNet W s + ((W.filter (fun l => l.1 = s)).card : ℤ) ≤ slNet W t := by
      simpa [sl_sum, sum_add_distrib, ← sum_filter, sub_eq_zero] using
        sum_le_sum (s := W) (fun l _ => (sg_step (show l.1-s < l.1-t by linarith)).1)
    exact le_trans (by omega : (k : ℤ) ≤ slNet W t) (le_abs_self _)

lemma mul_rank (W : Finset Wire) (D f : Wire → ℝ) {a : ℝ}
    (ha : a ≠ 0) (he : ∀ l, D l = a * f l) :
    |((W.filter (fun l => 0 < D l)).card : ℤ) - (W.filter (fun l => D l < 0)).card| =
      |∑ l ∈ W, sg (f l)| := by
  have e : ((W.filter (fun l => 0 < D l)).card : ℤ) -
      (W.filter (fun l => D l < 0)).card = ∑ l ∈ W, sg (D l) := by
    simp [sg, sum_sub_distrib]
  rw [e]
  rcases lt_or_gt_of_ne ha with hl | hl
  · have hh (l : Wire) : sg (D l) = -sg (f l) := by
      rw [he]
      rcases lt_trichotomy (f l) 0 with ht | ht | ht
      · rw [sg_pos (mul_pos_of_neg_of_neg hl ht), sg_neg ht]; norm_num
      · simp [ht]
      · rw [sg_neg (mul_neg_of_neg_of_pos hl ht), sg_pos ht]
    simp_rw [hh, sum_neg_distrib, abs_neg]
  · have hh (l : Wire) : sg (D l) = sg (f l) := by
      rw [he]
      rcases lt_trichotomy (f l) 0 with ht | ht | ht
      · rw [sg_neg (mul_neg_of_pos_of_neg hl ht), sg_neg ht]
      · simp [ht]
      · rw [sg_pos (mul_pos hl ht), sg_pos ht]
    simp_rw [hh]

theorem dual {W : Finset Wire} {k : ℕ} {s : ℝ} (hk : 3 ≤ k)
    (h : slNet W s = (k : ℤ)) (hm : (W.filter (fun l => l.1 = s)).card = 2*k)
    (hf : ∀ p : Pt, 2 ≤ (W.filter (fun l => gap l p = 0)).card → (k : ℤ) ≤ |net W p|) :
    Unbalanced k W := by
  refine ⟨?_, ?_⟩
  · have := card_filter_le W (fun l => l.1 = s)
    omega
  intro u hu v hv hne D
  by_cases hx : v.1 = u.1
  · have hy : -(v.2-u.2) ≠ 0 := by
      rw [neg_ne_zero, sub_ne_zero]
      exact fun e => hne (Prod.ext hx.symm e.symm)
    rw [mul_rank W D (fun l => l.1-u.1) hy (by intro l; unfold D; rw [hx]; ring),
      ← sl_sum]
    exact parallel_lower h hm _
  · let p : Pt := (-sec u v, atX u (-sec u v))
    have eq (l : Wire) : D l = (v.1-u.1)*gap l p := by
      dsimp [D, gap, p, atX, sec]
      field_simp [sub_ne_zero.mpr hx]
      ring
    have hg : gap v p = 0 := by
      apply (mul_eq_zero.mp (show (v.1-u.1)*gap v p = 0 by rw [← eq]; unfold D; ring)).resolve_left
      exact sub_ne_zero.mpr hx
    rw [mul_rank W D (fun l => gap l p) (sub_ne_zero.mpr hx) eq, ← net_sum]
    apply hf
    have hs : ({u, v} : Finset Wire) ⊆ W.filter (fun l => gap l p = 0) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨hu, sub_self _⟩
      · exact mem_filter.mpr ⟨hv, hg⟩
    simpa [hne] using card_le_card hs

end Rank
end Kup
end

noncomputable section
namespace Kup.Rank
open Finset
open scoped Classical

variable {u v w p q : Pt} {a : ℝ} {k : ℕ} {V U : Finset Pt} {E A : Finset Chord}
variable {e f : Chord} {l m : Wire}

def Curved (a : ℝ) (V : Finset Pt) :=
  ∀ u ∈ V, ∀ v ∈ V, ∀ w ∈ V, u.1 < v.1 → v.1 < w.1 →
    0 < a * (sec u v - sec v w)

lemma Curved.sub (h : Curved a V) (hs : U ⊆ V) : Curved a U :=
  fun u hu v hv w hw => h u (hs hu) v (hs hv) w (hs hw)

lemma oriented (h : Upper V ∨ Lower V) :
    ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ Curved a V := by
  rcases h with h|h
  · refine ⟨1,Or.inl rfl,?_⟩
    intro u hu v hv w hw h₁ h₂
    simpa using sub_pos.mpr (h u hu v hv w hw h₁ h₂)
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro u hu v hv w hw h₁ h₂
    simpa using sub_pos.mpr (h u hu v hv w hw h₁ h₂)

def d (a : ℝ) (l : Wire) (p : Pt) := a * gap l p
def Above (a : ℝ) (l : Wire) (u v : Pt) (V : Finset Pt) :=
  ∀ z ∈ V, 0 ≤ d a l z ∧ (u.1 < z.1 → z.1 < v.1 → 0 < d a l z)
def High (a : ℝ) (E : Finset Chord) (p : Pt) :=
  ∀ e ∈ E, e.1.1 ≤ p.1 → p.1 ≤ e.2.1 → d a (wire e) p < 0

lemma edge_left (e : Chord) : gap (wire e) e.1 = 0 := gap_link_l ..
lemma edge_right (he : e.1.1 < e.2.1) : gap (wire e) e.2 = 0 := gap_link_r he.ne

lemma outL (h : Curved a V) (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V)
    (h₁ : u.1 < v.1) (h₂ : v.1 < w.1) : 0 < d a (link v w) u := by
  have hp := mul_pos (h u hu v hv w hw h₁ h₂) (sub_pos.mpr h₁)
  have hi := gap_inc (link v w) h₁.ne
  rw [gap_link_l,link_fst] at hi
  unfold d
  linear_combination hp + a * hi

lemma outR (h : Curved a V) (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V)
    (h₁ : u.1 < v.1) (h₂ : v.1 < w.1) : 0 < d a (link u v) w := by
  have hp := mul_pos (h u hu v hv w hw h₁ h₂) (sub_pos.mpr h₂)
  have hi := gap_inc (link u v) h₂.ne
  rw [gap_link_r h₁.ne,link_fst] at hi
  unfold d
  linear_combination hp - a * hi

lemma end_sign (T : Tree k u v V E) (h : Curved a V) (he : e ∈ E) :
    (e.1 ≠ u → 0 < d a (wire e) u) ∧ (e.2 ≠ v → 0 < d a (wire e) v) := by
  obtain ⟨hs,ht,hl⟩ := T.edge he
  obtain ⟨h₁,_,h₂⟩ := T.in_box he
  exact ⟨fun ne => outL h T.left hs ht (h₁.lt_of_ne (fun ee => ne (T.chain hs T.left ee.symm))) hl,
    fun ne => outR h hs ht T.right hl (h₂.lt_of_ne (fun ee => ne (T.chain ht T.right ee)))⟩

lemma endpoint (T : Tree k u v V E) (h : Curved a V) (he : e ∈ E) :
    (0 ≤ d a (wire e) u ∧ (gap (wire e) u = 0 ↔ e.1 = u)) ∧
    (0 ≤ d a (wire e) v ∧ (gap (wire e) v = 0 ↔ e.2 = v)) := by
  obtain ⟨hl,hr⟩ := end_sign T h he
  constructor
  · by_cases h₁ : e.1 = u
    · rw [← h₁, d, edge_left]; simp
    · have hn : gap (wire e) u ≠ 0 := fun hg => (hl h₁).ne' (by rw [d,hg,mul_zero])
      exact ⟨(hl h₁).le,iff_of_false hn h₁⟩
  · by_cases h₂ : e.2 = v
    · rw [← h₂, d, edge_right (T.edge he).2.2]; simp
    · have hn : gap (wire e) v ≠ 0 := fun hg => (hr h₂).ne' (by rw [d,hg,mul_zero])
      exact ⟨(hr h₂).le,iff_of_false hn h₂⟩

lemma inject_wire (T : Tree k u v V E) (h : Curved a V) :
    Set.InjOn wire (↑E : Set Chord) := by
  have aux {e f : Chord} (he : e ∈ E) (hf : f ∈ E) (eq : wire e = wire f) :
      f.1.1 ≤ e.1.1 ∧ e.2.1 ≤ f.2.1 := by
    obtain ⟨hs,ht,hl⟩ := T.edge he
    obtain ⟨hm,hn,hp⟩ := T.edge hf
    constructor
    · by_contra! hx
      have hh : 0 < d a (wire f) e.1 := outL h hs hm hn hx hp
      rw [← eq,d,edge_left,mul_zero] at hh; exact lt_irrefl _ hh
    · by_contra! hx
      have hh : 0 < d a (wire f) e.2 := outR h hm hn ht hp hx
      rw [← eq,d,edge_right hl,mul_zero] at hh; exact lt_irrefl _ hh
  intro e he f hf eq
  obtain ⟨h₁,h₂⟩ := aux he hf eq
  obtain ⟨h₃,h₄⟩ := aux hf he eq.symm
  exact Prod.ext (T.chain (T.edge he).1 (T.edge hf).1 (le_antisymm h₃ h₁))
    (T.chain (T.edge he).2.1 (T.edge hf).2.1 (le_antisymm h₂ h₄))

lemma strict_pos (h : 0 < a) (hne : l ≠ m)
    (hu : d a l u ≤ d a m u) (hv : d a l v ≤ d a m v)
    (hl : u.1 < p.1) (hr : p.1 < v.1) : d a l p < d a m p := by
  · apply (mul_lt_mul_iff_right₀ h).mpr
    have h₁ := (mul_le_mul_iff_right₀ h).mp hu
    have h₂ := (mul_le_mul_iff_right₀ h).mp hv
    unfold gap at h₁ h₂ ⊢
    linarith [atX_between_lt (show atX l u.1 ≤ atX m u.1 by linarith)
      (show atX l v.1 ≤ atX m v.1 by linarith) hne hl hr]

lemma strict_between (ha : a ≠ 0) (hne : l ≠ m)
    (hu : d a l u ≤ d a m u) (hv : d a l v ≤ d a m v)
    (hl : u.1 < p.1) (hr : p.1 < v.1) : d a l p < d a m p := by
  rcases lt_or_gt_of_ne ha with h|h
  · have h₁ : d (-a) m u ≤ d (-a) l u := by simpa [d] using hu
    have h₂ : d (-a) m v ≤ d (-a) l v := by simpa [d] using hv
    simpa [d] using strict_pos (neg_pos.mpr h) hne.symm h₁ h₂ hl hr
  · exact strict_pos h hne hu hv hl hr

lemma root_min (T : Tree k u v V E) (h : Curved a V) (ha : a ≠ 0) (he : e ∈ E)
    (hne : e ≠ (u,v)) (hl : u.1 < p.1) (hr : p.1 < v.1) :
    d a (link u v) p < d a (wire e) p := by
  have hh := endpoint T h he
  apply strict_between ha _ _ _ hl hr
  · exact fun eq => hne (inject_wire T h he T.root eq.symm)
  · rw [d,gap_link_l,mul_zero]; exact hh.1.1
  · rw [d,gap_link_r T.lt.ne,mul_zero]; exact hh.2.1

lemma high (T : Tree k u v V E) (ha : a ≠ 0) (hp : Above a l u v V)
    (hne : l ∉ E.image wire) (hl : u.1 < p.1) (hr : p.1 < v.1)
    (h₀ : d a l p ≤ 0) : High a E p := by
  intro e he hs ht
  obtain ⟨h₁,h₂,he'⟩ := T.edge he
  have hn : wire e ≠ l := fun eq => hne (mem_image.mpr ⟨e,he,eq⟩)
  apply lt_of_lt_of_le _ h₀
  rcases hs.eq_or_lt with r|r
  · have hp' := (hp _ h₁).2 (by rw [r]; exact hl) (by rw [r]; exact hr)
    unfold d gap at hp' ⊢
    rw [← r]
    have h' := edge_left e
    unfold gap at h'
    linarith [congrArg (a * ·) h']
  rcases ht.eq_or_lt with t|t
  · have hp' := (hp _ h₂).2 (by rw [← t]; exact hl) (by rw [← t]; exact hr)
    unfold d gap at hp' ⊢
    rw [t]
    have h' := edge_right he'
    unfold gap at h'
    linarith [congrArg (a * ·) h']
  apply strict_between ha hn _ _ r t
  · rw [d, edge_left, mul_zero]; exact (hp _ h₁).1
  · rw [d, edge_right he', mul_zero]; exact (hp _ h₂).1

lemma endpoint_cards (T : Tree k u v V E) :
    (E.filter (fun e => e.1 = u)).card = k ∧ (E.filter (fun e => e.2 = v)).card = k := by
  induction T with
  | @leaf u v _ =>
    constructor
    · rw [filter_true_of_mem (by intro e he; rw [mem_singleton.mp he]), card_singleton]
    · rw [filter_true_of_mem (by intro e he; rw [mem_singleton.mp he]), card_singleton]
  | @split k u v w V U A B l r hl hr =>
    have hL : B.filter (fun e => e.1 = u) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e he h
      have hm := (r.in_box he).1
      rw [h] at hm
      exact l.lt.not_ge hm
    have hR : A.filter (fun e => e.2 = w) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e he h
      have hm := (l.in_box he).2.2
      rw [h] at hm
      exact r.lt.not_ge hm
    have hne (P : Chord → Prop) [DecidablePred P] : (u,w) ∉ (A ∪ B).filter P :=
      fun hin => l.outside r (mem_filter.mp hin).1
    constructor
    · rw [filter_insert,ite_eq_left rfl,card_insert_of_notMem (hne _),filter_union,hL,union_empty,hl.1]
    · rw [filter_insert,ite_eq_left rfl,card_insert_of_notMem (hne _),filter_union,hR,empty_union,hr.2]

end Kup.Rank
end

noncomputable section
namespace Kup.Rank
open Finset
open scoped Classical

variable {u v w p q : Pt} {a : ℝ} {k : ℕ} {V U : Finset Pt} {E A B : Finset Chord}
variable {e f : Chord} {l m : Wire}

def cost (a : ℝ) (E : Finset Chord) (p : Pt) : ℤ :=
  ∑ e ∈ E, (1 - sg (d a (wire e) p))

def Busy (a : ℝ) (E : Finset Chord) (p : Pt) :=
  High a E p ∨ 2 ≤ (E.filter (fun e => gap (wire e) p = 0)).card

lemma cost_nonneg (a : ℝ) (E : Finset Chord) (p : Pt) : 0 ≤ cost a E p :=
  sum_nonneg (fun _ _ => sub_nonneg.mpr (sg_le _))

lemma cost_ends (T : Tree k u v V E) (h : Curved a V) : cost a E u = k ∧ cost a E v = k := by
  constructor
  · have h₁ : cost a E u = ∑ e ∈ E, if e.1 = u then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro e he
      by_cases h₀ : e.1 = u
      · simp [← h₀, d, edge_left]
      · simp [h₀, sg_pos ((end_sign T h he).1 h₀)]
    simpa [(endpoint_cards T).1] using h₁
  · have h₂ : cost a E v = ∑ e ∈ E, if e.2 = v then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro e he
      by_cases h₀ : e.2 = v
      · simp [← h₀, d, edge_right (T.edge he).2.2]
      · simp [h₀, sg_pos ((end_sign T h he).2 h₀)]
    simpa [(endpoint_cards T).2] using h₂

lemma root_lt (T : Tree k u v V E) (h : Curved a V) (ha : a ≠ 0)
    (hl : u.1 < p.1) (hr : p.1 < v.1) (hb : Busy a E p) : d a (link u v) p < 0 := by
  rcases hb with ho|ho
  · exact ho (u,v) T.root hl.le hr.le
  by_contra! hn
  have hs : E.filter (fun e => gap (wire e) p = 0) ⊆ {(u,v)} := by
    intro e he
    obtain ⟨he,hg⟩ := mem_filter.mp he
    apply mem_singleton.mpr
    by_contra hne
    have ht := hn.trans_lt (root_min T h ha he hne hl hr)
    rw [d,hg,mul_zero] at ht
    exact lt_irrefl _ ht
  have := ho.trans (card_le_card hs)
  simp at this

lemma above_left (l : Tree k u v V A) (r : Tree k v w U B) (h : Curved a (V ∪ U))
    (he : e ∈ B) : Above a (wire e) u v V := by
  intro z hz
  obtain ⟨h₁,h₂,ht⟩ := r.edge he
  have hh := (l.box hz).2.trans (r.in_box he).1
  rcases hh.eq_or_lt with eq|lt
  · have heq := (l.split r).chain (mem_union_left _ hz) (mem_union_right _ h₁) eq
    rw [heq,d,edge_left,mul_zero]
    exact ⟨le_rfl,fun _ hv => ((r.in_box he).1.not_gt hv).elim⟩
  have hh' := outL h (mem_union_left _ hz) (mem_union_right _ h₁) (mem_union_right _ h₂) lt ht
  exact ⟨hh'.le,fun _ _ => hh'⟩

lemma above_right (l : Tree k u v V A) (r : Tree k v w U B) (h : Curved a (V ∪ U))
    (he : e ∈ A) : Above a (wire e) v w U := by
  intro z hz
  obtain ⟨h₁,h₂,ht⟩ := l.edge he
  have hh := (l.in_box he).2.2.trans (r.box hz).1
  rcases hh.eq_or_lt with eq|lt
  · have heq := (l.split r).chain (mem_union_left _ h₂) (mem_union_right _ hz) eq
    rw [← heq,d,edge_right ht,mul_zero]
    exact ⟨le_rfl,fun hv _ => ((l.in_box he).2.2.not_gt hv).elim⟩
  have hh' := outR h (mem_union_left _ h₁) (mem_union_left _ h₂) (mem_union_right _ hz) ht lt
  exact ⟨hh'.le,fun _ _ => hh'⟩

lemma separated (l : Tree k u v V A) (r : Tree k v w U B) (h : Curved a (V ∪ U)) :
    Disjoint (A.image wire) (B.image wire) := by
  apply disjoint_left.mpr
  intro m h₁ h₂
  obtain ⟨e,he,rfl⟩ := mem_image.mp h₁
  obtain ⟨f,hf,eq⟩ := mem_image.mp h₂
  have eq' : f = e := inject_wire (l.split r) h
    (mem_insert_of_mem (mem_union_right _ hf)) (mem_insert_of_mem (mem_union_left _ he)) eq
  exact disjoint_left.mp (l.separate r) he (eq' ▸ hf)

lemma busy_child (T : Tree k u v V A) (h : Busy a (insert f (A ∪ B)) p)
    (ha : a ≠ 0) (hl : u.1 < p.1) (hr : p.1 < v.1)
    (hf : d a (wire f) p < 0) (hb : ∀ e ∈ B, Above a (wire e) u v V)
    (hd : Disjoint (A.image wire) (B.image wire)) : Busy a A p := by
  rcases h with h|h
  · exact Or.inl fun e he => h e (mem_insert_of_mem (mem_union_left _ he))
  by_cases hx : ∃ e ∈ B, gap (wire e) p = 0
  · obtain ⟨e,he,hg⟩ := hx
    exact Or.inl (high T ha (hb e he)
      (fun m => disjoint_left.mp hd m (mem_image_of_mem wire he))
      hl hr (by rw [d,hg,mul_zero]))
  right
  refine h.trans (card_le_card ?_)
  intro e he
  obtain ⟨he,hg⟩ := mem_filter.mp he
  rcases mem_insert.mp he with rfl|h₁
  · rw [d,hg,mul_zero] at hf
    exact (lt_irrefl _ hf).elim
  exact mem_filter.mpr ⟨(mem_union.mp h₁).resolve_right (fun t => hx ⟨e,t,hg⟩),hg⟩

theorem cost_lower (T : Tree k u v V E) (h : Curved a V) (ha : a ≠ 0)
    (hl : u.1 < p.1) (hr : p.1 < v.1) (hb : Busy a E p) :
    2*(k : ℤ) ≤ cost a E p := by
  induction T with
  | @leaf u v lt =>
    have hn : d a (wire (u,v)) p < 0 := root_lt (.leaf lt) h ha hl hr hb
    simp [cost,sg_neg hn]
  | @split k u v w V U A B l r ih jh =>
    have hn : d a (wire (u,w)) p < 0 := root_lt (l.split r) h ha hl hr hb
    have hA := h.sub (show V ⊆ V ∪ U from subset_union_left)
    have hB := h.sub (show U ⊆ V ∪ U from subset_union_right)
    have eq : cost a (insert (u,w) (A ∪ B)) p = 2 + (cost a A p + cost a B p) := by
      unfold cost
      rw [sum_insert (l.outside r),sum_union (l.separate r),sg_neg hn]
      ring
    rw [eq]
    rcases lt_trichotomy p.1 v.1 with hx|hx|hx
    · have e := ih hA hl hx (busy_child l hb ha hl hx hn
        (fun _ he => above_left l r h he) (separated l r h))
      have := cost_nonneg a B p
      omega
    · have he : a * p.2 ≥ a * v.2 := by
        by_contra! hq
        have hu {e : Chord} (he : e ∈ A ∪ B) : 0 < d a (wire e) p := by
          have hh : 0 ≤ d a (wire e) v := by
            rcases mem_union.mp he with he|he
            · exact (endpoint l hA he).2.1
            · exact (endpoint r hB he).1.1
          unfold d gap at hh ⊢
          rw [hx]
          linarith
        rcases hb with hb|hb
        · exact (hu (mem_union_left B l.root)).not_ge
            (hb (u,v) (mem_insert_of_mem (mem_union_left _ l.root)) hl.le hx.le).le
        have hes : (insert (u,w) (A ∪ B)).filter (fun e => gap (wire e) p = 0) ⊆ {(u,w)} := by
          intro e he
          obtain ⟨he,hg⟩ := mem_filter.mp he
          rcases mem_insert.mp he with h'|h'
          · exact mem_singleton.mpr h'
          have hp := hu h'
          rw [d,hg,mul_zero] at hp
          exact (lt_irrefl _ hp).elim
        have := hb.trans (card_le_card hes)
        simp at this
      have aux (F : Finset Chord) : cost a F v ≤ cost a F p := by
        apply sum_le_sum
        intro e _
        have ht : d a (wire e) p ≤ d a (wire e) v := by
          unfold d gap; rw [hx]; linarith
        rcases ht.eq_or_lt with hm|hm
        · rw [hm]
        have hs := (sg_step hm).1
        split_ifs at hs <;> omega
      have e₁ := (cost_ends l hA).2
      have e₂ := (cost_ends r hB).1
      have := aux A
      have hm := aux B
      omega
    · rw [union_comm] at hb
      have e := jh hB hx hr (busy_child r hb ha hx hr hn
        (fun _ he => above_right l r h he) (separated l r h).symm)
      have := cost_nonneg a A p
      omega

end Kup.Rank
end

noncomputable section
namespace Kup.Rank
open Finset
open scoped Classical

variable {J : Finset Pt} {j : Pt} {x y : ℝ}
variable {k : ℕ} {W : Finset Wire} {s : ℝ} {c : ℝ → ℤ}

structure Alone (J : Finset Pt) (j : Pt) (x y : ℝ) : Prop where
  lt : x < j.1
  gt : j.1 < y
  only : ∀ z ∈ J, x ≤ z.1 → z.1 ≤ y → z = j

lemma Alone.avoid (a : Alone J j x y) {z : Pt} (hz : z ∈ J) (hne : z ≠ j) :
    z.1 < x ∨ y < z.1 := by
  by_contra! h
  exact hne (a.only z hz h.1 h.2)

lemma Alone.off (a : Alone J j x y) : Off J x ∧ Off J y := by
  have h := a.lt.trans a.gt
  constructor
  · intro z hz e
    have := a.only z hz e.le (e.symm.le.trans h.le)
    subst z
    exact a.lt.ne e
  · intro z hz e
    have := a.only z hz (h.le.trans e.le) e.symm.le
    subst z
    exact a.gt.ne e.symm

lemma isolated (hc : Chain J) (hj : j ∈ J) : ∃ x y, Alone J j x y := by
  let V := insert 1 ((J.erase j).image (fun z => |z.1-j.1|))
  have hv : V.Nonempty := ⟨1, mem_insert_self ..⟩
  have hpos : 0 < V.min' hv := by
    rcases mem_insert.mp (V.min'_mem hv) with e|e
    · rw [e]; norm_num
    obtain ⟨z,hz,h⟩ := mem_image.mp e
    rw [← h]
    exact abs_pos.mpr (sub_ne_zero.mpr (fun he =>
      (mem_erase.mp hz).1 (hc (mem_erase.mp hz).2 hj he)))
  refine ⟨j.1 - V.min' hv / 2, j.1 + V.min' hv / 2, ⟨by linarith, by linarith, ?_⟩⟩
  intro z hz h1 h2
  by_contra he
  have h : V.min' hv ≤ |z.1-j.1| := min'_le V _ (mem_insert_of_mem
    (mem_image_of_mem _ (mem_erase.mpr ⟨he,hz⟩)))
  rw [abs_eq_max_neg] at h
  rcases le_max_iff.mp h with h|h <;> linarith

lemma propagate (hc : Chain J) (f : ℝ → ℤ)
    (flat : ∀ x y : ℝ, x ≤ y → (∀ j ∈ J, j.1 < x ∨ y < j.1) → f x = f y)
    (step : ∀ j ∈ J, ∀ x y, Alone J j x y → f x = f y)
    (hx : Off J x) (hy : Off J y) : f x = f y := by
  let T (u v : ℝ) := J.filter (fun z => u ≤ z.1 ∧ z.1 ≤ v)
  suffices ∀ n : ℕ, ∀ u v, u ≤ v → Off J u → Off J v → (T u v).card ≤ n → f u = f v by
    rcases le_total x y with h|h
    · exact this _ x y h hx hy le_rfl
    · exact (this _ y x h hy hx le_rfl).symm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v huv hu hv hn
    by_cases h : (T u v).Nonempty
    · obtain ⟨j,hj⟩ := h
      obtain ⟨hz,hl,hr⟩ := mem_filter.mp hj
      obtain ⟨a,b,ha⟩ := isolated hc hz
      have hmid : Alone J j (max u a) (min v b) :=
        ⟨max_lt (lt_of_le_of_ne hl (hu j hz)) ha.lt,
         lt_min (lt_of_le_of_ne hr (hv j hz).symm) ha.gt,
         fun z hzg h₁ h₂ => ha.only z hzg ((le_max_right ..).trans h₁)
           (h₂.trans (min_le_right ..))⟩
      have lsub : T u (max u a) ⊂ T u v := by
        refine ⟨?_, fun h' => hmid.lt.not_ge (mem_filter.mp (h' hj)).2.2⟩
        intro z h'
        obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp h'
        exact mem_filter.mpr ⟨h₀,h₁,h₂.trans (hmid.lt.le.trans hr)⟩
      have rsub : T (min v b) v ⊂ T u v := by
        refine ⟨?_, fun h' => hmid.gt.not_ge (mem_filter.mp (h' hj)).2.1⟩
        intro z h'
        obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp h'
        exact mem_filter.mpr ⟨h₀,hl.trans (hmid.gt.le.trans h₁),h₂⟩
      exact (ih _ ((card_lt_card lsub).trans_le hn) _ _ (le_max_left ..)
        hu hmid.off.1 le_rfl).trans ((step j hz _ _ hmid).trans
        (ih _ ((card_lt_card rsub).trans_le hn) _ _ (min_le_left ..) hmid.off.2 hv le_rfl))
    · apply flat u v huv
      intro j hj
      by_contra! hh
      exact h ⟨j, mem_filter.mpr ⟨hj,hh⟩⟩

lemma left_const (h : RankCert k J W s c) {u v : ℝ}
    (a : Alone J j x y) (b : Alone J j u v) : c x = c u ∧ c y = c v := by
  constructor
  · rcases le_total x u with hxu|hxu
    · refine h.flat x u hxu ?_
      intro z hz
      by_contra! ho
      have := a.only z hz ho.1 (ho.2.trans (b.lt.le.trans a.gt.le))
      subst z; exact b.lt.not_ge ho.2
    · refine (h.flat u x hxu ?_).symm
      intro z hz
      by_contra! ho
      have := b.only z hz ho.1 (ho.2.trans (a.lt.le.trans b.gt.le))
      subst z; exact a.lt.not_ge ho.2
  · rcases le_total y v with hyv|hyv
    · refine h.flat y v hyv ?_
      intro z hz
      by_contra! ho
      have := b.only z hz (b.lt.le.trans (a.gt.le.trans ho.1)) ho.2
      subst z; exact a.gt.not_ge ho.1
    · refine (h.flat v y hyv ?_).symm
      intro z hz
      by_contra! ho
      have := a.only z hz (a.lt.le.trans (b.gt.le.trans ho.1)) ho.2
      subst z; exact b.gt.not_ge ho.1

def shift (J : Finset Pt) (β : Pt → ℤ) (x : ℝ) :=
  ∑ z ∈ J, sg (x-z.1) * β z

lemma shift_step (β : Pt → ℤ) (hj : j ∈ J) (a : Alone J j x y) :
    shift J β x = shift J β j.1 - β j ∧ shift J β y = shift J β j.1 + β j := by
  have e {t : ℝ} (hl : x ≤ t) (hr : t ≤ y) :
      shift J β t = sg (t-j.1)*β j + ∑ z ∈ J.erase j, sg (j.1-z.1)*β z := by
    unfold shift
    rw [← add_sum_erase J _ hj]
    congr 1
    apply sum_congr rfl
    intro z hz
    rcases a.avoid (mem_erase.mp hz).2 (mem_erase.mp hz).1 with h|h
    · rw [sg_pos (sub_pos.mpr (h.trans_le hl)), sg_pos (sub_pos.mpr (h.trans a.lt))]
    · rw [sg_neg (sub_neg.mpr (hr.trans_lt h)), sg_neg (sub_neg.mpr (a.gt.trans h))]
  rw [e le_rfl (a.lt.trans a.gt).le, e a.lt.le a.gt.le, e (a.lt.trans a.gt).le le_rfl,
    sub_self, sg_zero, sg_neg (sub_neg.mpr a.lt), sg_pos (sub_pos.mpr a.gt)]
  constructor <;> ring

theorem shift_exists (h : RankCert k J W s c) : ∃ β : Pt → ℤ,
    slNet W s + ∑ j ∈ J, β j = (k : ℤ) ∧
    (∀ t, Off J t → c t + shift J β t = 0) ∧
    (∀ j ∈ J, (k : ℤ) ≤ |net W j + shift J β j.1| ∧
      |net W j + shift J β j.1| + k ≤ (W.filter (fun l => gap l j = 0)).card) := by
  have jumps (j : Pt) : ∃ b : ℤ, j ∈ J → ∀ x y, Alone J j x y → c x - c y = 2*b := by
    by_cases hj : j ∈ J
    · obtain ⟨u,v,a⟩ := isolated h.chain hj
      obtain ⟨t, e⟩ := (h.jump j hj u v a.lt a.gt a.only).2.1
      refine ⟨t, fun _ x y ha => ?_⟩
      obtain ⟨r,t⟩ := left_const h ha a
      rw [r,t]
      omega
    · exact ⟨0, fun hh => (hj hh).elim⟩
  choose β hβ using jumps
  have const {u v : ℝ} (hu : Off J u) (hv : Off J v) :
      c u + shift J β u = c v + shift J β v := by
    apply propagate h.chain (fun t => c t + shift J β t) _ _ hu hv
    · intro x y hxy hno
      rw [h.flat x y hxy hno]
      congr 1
      apply sum_congr rfl
      intro j hj
      rcases hno j hj with hl|hr
      · rw [sg_pos (sub_pos.mpr hl), sg_pos (sub_pos.mpr (hl.trans_le hxy))]
      · rw [sg_neg (sub_neg.mpr (hxy.trans_lt hr)), sg_neg (sub_neg.mpr hr)]
    · intro j hj x y a
      have b := hβ j hj x y a
      obtain ⟨r,t⟩ := shift_step β hj a
      omega
  obtain ⟨u,_,hu⟩ := J.exists_min_image Prod.fst h.nonempty
  obtain ⟨v,_,hv⟩ := J.exists_max_image Prod.fst h.nonempty
  have hl (j : Pt) (hj : j ∈ J) : u.1-1 < j.1 := by linarith [hu j hj]
  have hr (j : Pt) (hj : j ∈ J) : j.1 < v.1+1 := by linarith [hv j hj]
  have ol : Off J (u.1-1) := fun j hj => (hl j hj).ne
  have orr : Off J (v.1+1) := fun j hj => (hr j hj).ne'
  have el : shift J β (u.1-1) = -(∑ j ∈ J, β j) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j hj => by simp [sg_neg (sub_neg.mpr (hl j hj))]
  have er : shift J β (v.1+1) = ∑ j ∈ J, β j := by
    exact sum_congr rfl fun j hj => by simp [sg_pos (sub_pos.mpr (hr j hj))]
  have h₁ := h.left _ hl
  have h₂ := h.right _ hr
  have e := const ol orr
  have hz (t : ℝ) (ht : Off J t) : c t + shift J β t = 0 := by
    rw [const ht ol]; omega
  refine ⟨β, by omega, hz, ?_⟩
  intro j hj
  obtain ⟨x,y,a⟩ := isolated h.chain hj
  obtain ⟨ex,ey⟩ := shift_step β hj a
  have hx := hz x a.off.1
  have hy := hz y a.off.2
  obtain ⟨hh, _, hw⟩ := h.jump j hj x y a.lt a.gt a.only
  rw [abs_eq_max_neg] at hh hw ⊢
  omega

end Kup.Rank
end

noncomputable section
namespace Kup.Rank
open Finset
open scoped Classical

lemma sg_mul (x y : ℝ) : sg (x*y) = sg x * sg y := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rcases lt_trichotomy y 0 with hy|hy|hy
    · rw [sg_pos (mul_pos_of_neg_of_neg hx hy), sg_neg hx, sg_neg hy]; norm_num
    · simp [hy]
    · rw [sg_neg (mul_neg_of_neg_of_pos hx hy), sg_neg hx, sg_pos hy]; norm_num
  · simp [hx]
  · rcases lt_trichotomy y 0 with hy|hy|hy
    · rw [sg_neg (mul_neg_of_pos_of_neg hx hy), sg_pos hx, sg_neg hy]; norm_num
    · simp [hy]
    · rw [sg_pos (mul_pos hx hy), sg_pos hx, sg_pos hy]; norm_num

lemma sg_far {m t : ℝ} (h : |t| < |m|) : sg (m-t) = sg m := by
  rcases lt_or_ge m 0 with hm|hm
  · rw [abs_of_neg hm] at h
    rw [sg_neg hm, sg_neg (by linarith [neg_le_abs t])]
  · rw [abs_of_nonneg hm] at h
    rw [sg_pos (show 0 < m by linarith [abs_nonneg t]), sg_pos (by linarith [le_abs_self t])]

lemma bundle (j : Pt) (b : ℤ) {B : ℝ} (hb : 0 ≤ B) :
    ∃ V : Finset Wire, (∀ l ∈ V, B < |l.1| ∧ gap l j = 0) ∧ ∑ l ∈ V, sg l.1 = b := by
  let m := fun i : ℕ => B + 1 + i
  have hm (i : ℕ) : B < m i := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hmi : Function.Injective m := fun i i' he => by
    dsimp [m] at he
    exact_mod_cast add_left_cancel he
  rcases le_total 0 b with h|h
  · let f := fun i => thru j (m i)
    have hi : Function.Injective f := fun i i' he => hmi (congrArg Prod.fst he)
    refine ⟨(range b.natAbs).image f, ?_, ?_⟩
    · intro l hl
      obtain ⟨i,_,rfl⟩ := mem_image.mp hl
      exact ⟨(hm i).trans_le (le_abs_self _), gap_zero ..⟩
    · rw [sum_image hi.injOn]
      have he (i : ℕ) : sg (f i).1 = 1 := sg_pos (hb.trans_lt (hm i))
      simp_rw [he]
      simp; omega
  · let f := fun i => thru j (-m i)
    have hi : Function.Injective f := fun i i' he => hmi (neg_injective (congrArg Prod.fst he))
    refine ⟨(range b.natAbs).image f, ?_, ?_⟩
    · intro l hl
      obtain ⟨i,_,rfl⟩ := mem_image.mp hl
      refine ⟨?_, gap_zero ..⟩
      change B < |-m i|
      rw [abs_neg]
      exact (hm i).trans_le (le_abs_self _)
    · rw [sum_image hi.injOn]
      have he (i : ℕ) : sg (f i).1 = -1 := sg_neg (neg_neg_of_pos (hb.trans_lt (hm i)))
      simp_rw [he]
      simp [abs_of_nonpos h]

variable {J : Finset Pt} {W : Finset Wire} {s B : ℝ} {β : Pt → ℤ}
variable {V : Pt → Finset Wire}

structure Widen (J : Finset Pt) (W : Finset Wire) (s B : ℝ) (β : Pt → ℤ)
    (V : Pt → Finset Wire) : Prop where
  chain : Chain J
  height : ∀ j ∈ J, ∀ l ∈ V j, B < |l.1| ∧ |s| < |l.1| ∧ gap l j = 0
  disj : Disjoint W (J.biUnion V)
  amount : ∀ j ∈ J, ∑ l ∈ V j, sg l.1 = β j
  top : ∀ j ∈ J, ∀ l ∈ V j, ∀ z ∈ J, |sec j z| < |l.1|

lemma widen_exists (hc : Chain J) (W : Finset Wire) (s B : ℝ) (β : Pt → ℤ) :
    ∃ V, Widen J W s B β V := by
  let F := insert B (insert |s| (W.image (fun l => |l.1|) ∪
    (J ×ˢ J).image (fun p => |sec p.1 p.2|)))
  have hf : F.Nonempty := ⟨B, mem_insert_self ..⟩
  have hs : |s| ≤ F.max' hf := le_max' _ _ (by simp [F])
  choose V hv hn using fun j => bundle j (β j) ((abs_nonneg _).trans hs)
  refine ⟨V, hc, ?_, ?_, fun j _ => hn j, ?_⟩
  · intro j _ l hl
    have h := hv j l hl
    exact ⟨lt_of_le_of_lt (le_max' F _ (mem_insert_self ..)) h.1, hs.trans_lt h.1, h.2⟩
  · apply disjoint_left.mpr
    intro l hl hm
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hm
    apply (hv j l hj).1.not_ge
    exact le_max' F _ (mem_insert_of_mem (mem_insert_of_mem
      (mem_union_left _ (mem_image_of_mem _ hl))))
  · intro j hj l hl z hz
    apply lt_of_le_of_lt _ (hv j l hl).1
    exact le_max' F _ (mem_insert_of_mem (mem_insert_of_mem
      (mem_union_right _ (mem_image_of_mem (fun p : Pt × Pt => |sec p.1 p.2|)
        (show (j,z) ∈ J ×ˢ J from mem_product.mpr ⟨hj,hz⟩)))))

namespace Widen

lemma exact_at (a : Widen J W s B β V) {j z : Pt} (hj : j ∈ J) (hz : z ∈ J)
    {l : Wire} (hl : l ∈ V j) :
    sg (gap l z) = sg (z.1-j.1) * sg l.1 := by
  have he := (a.height j hj l hl).2.2
  by_cases e : z = j
  · simp [e,he]
  have hne : j.1 ≠ z.1 := fun eq => e (a.chain hz hj eq.symm)
  have inc := gap_inc l hne
  rw [he, sub_zero] at inc
  rw [inc, sg_mul, sg_far (a.top j hj l hl z hz), mul_comm]

lemma pairwise (a : Widen J W s B β V) : Set.PairwiseDisjoint (↑J : Set Pt) V := by
  intro j hj z hz hne
  apply disjoint_left.mpr
  intro l hl h
  have hne' : j.1 ≠ z.1 := fun eq => hne (a.chain hj hz eq)
  have inc := gap_inc l hne'
  rw [(a.height j hj l hl).2.2, (a.height z hz l h).2.2, sub_self,
    eq_comm, mul_eq_zero] at inc
  have em := sub_eq_zero.mp (inc.resolve_right (sub_ne_zero.mpr hne'.symm))
  exact (a.top j hj l hl z hz).ne (congrArg abs em.symm)

lemma net_node (a : Widen J W s B β V) {z : Pt} (hz : z ∈ J) :
    net (J.biUnion V) z = shift J β z.1 := by
  rw [net_sum, sum_biUnion a.pairwise]
  apply sum_congr rfl
  intro j hj
  rw [← a.amount j hj, mul_sum]
  exact sum_congr rfl fun l hl => a.exact_at hj hz hl

lemma slope (a : Widen J W s B β V) : slNet (J.biUnion V) s = ∑ j ∈ J, β j := by
  rw [sl_sum, sum_biUnion a.pairwise]
  apply sum_congr rfl
  intro j hj
  rw [← a.amount j hj]
  exact sum_congr rfl fun l hl => sg_far (a.height j hj l hl).2.1

lemma no_slope (a : Widen J W s B β V) :
    ((W ∪ J.biUnion V).filter (fun l => l.1 = s)) = W.filter (fun l => l.1 = s) := by
  ext l
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨h|h, e⟩
    · exact ⟨h,e⟩
    obtain ⟨j,hj,hl⟩ := mem_biUnion.mp h
    exact ((a.height j hj l hl).2.1.ne (congrArg abs e.symm)).elim
  · exact fun h => ⟨Or.inl h.1,h.2⟩

end Widen
end Kup.Rank
end

noncomputable section
namespace Kup.Rank
open Finset
open scoped Classical

variable {u v p : Pt} {a : ℝ} {k : ℕ} {V : Finset Pt} {E : Finset Chord}
variable {W : Finset Wire} {l : Wire}

def edgeScore (W : Finset Wire) (E : Finset Chord) (u v : Pt) :=
  net (E.image wire) u + ∑ l ∈ W \ E.image wire, sg (gap l u + gap l v)

lemma ws (h : Panel k W u v V E) : E.image wire ⊆ W :=
  image_subset_iff.mpr h.mem

lemma cost_formula (T : Tree k u v V E) (hc : Curved a V) (p : Pt) :
    sg a * net (E.image wire) p = (E.card : ℤ) - cost a E p := by
  rw [net_sum, sum_image (inject_wire T hc), mul_sum, cost, sum_sub_distrib]
  simp [d, sg_mul]

lemma score_formula (h : Panel k W u v V E) (hc : Curved a V) (p : Pt) :
    sg a * (net W p - edgeScore W E u v) = (k : ℤ) - cost a E p +
      ∑ l ∈ W \ E.image wire, (sg (d a l p) - sg (d a l u + d a l v)) := by
  have he : net W p = net (W \ E.image wire) p + net (E.image wire) p := by
    simp only [net_sum, sum_sdiff (ws h)]
  rw [he, edgeScore, mul_sub, mul_add, mul_add, cost_formula h.tree hc,
    cost_formula h.tree hc, (cost_ends h.tree hc).1, net_sum, sum_sub_distrib,
    mul_sum, mul_sum]
  simp only [d, ← mul_add]
  simp only [sg_mul]
  ring

lemma above_pos (T : Tree k u v V E) (hm : l ∉ E.image wire)
    (ha : a ≠ 0) (h : Above a l u v V) : 0 < d a l u + d a l v := by
  have hl := (h u T.left).1
  have hr := (h v T.right).1
  by_contra! he
  have e₁ : gap l u = 0 := (mul_eq_zero.mp (show a * gap l u = 0 from
    show d a l u = 0 by linarith)).resolve_left ha
  have e₂ : gap l v = 0 := (mul_eq_zero.mp (show a * gap l v = 0 from
    show d a l v = 0 by linarith)).resolve_left ha
  exact hm (mem_image.mpr ⟨(u,v),T.root,link_eq T.lt e₁ e₂⟩)

lemma above_root (T : Tree k u v V E) (hm : l ∉ E.image wire)
    (ha : a ≠ 0) (h : Above a l u v V) (hl : u.1 < p.1) (hr : p.1 < v.1) :
    d a (link u v) p < d a l p := by
  apply strict_between ha _ _ _ hl hr
  · exact fun e => hm (mem_image.mpr ⟨(u,v),T.root,e⟩)
  · rw [d,gap_link_l,mul_zero]; exact (h u T.left).1
  · rw [d,gap_link_r T.lt.ne,mul_zero]; exact (h v T.right).1

lemma clear_cases (h : Clear l u v V) (ha : a = 1 ∨ a = -1) :
    Above a l u v V ∨ Above (-a) l u v V := by
  rcases h with h|h <;> rcases ha with rfl|rfl
  · left; simpa [Above,d] using h
  · right; simpa [Above,d] using h
  · right; simpa [Above,d] using h
  · left; simpa [Above,d] using h

lemma band_hi (h : Panel k W u v V E) (hc : Curved a V) (ha : a = 1 ∨ a = -1)
    (hl : u.1 < p.1) (hr : p.1 < v.1) (hb : Busy a E p) :
    sg a * (net W p - edgeScore W E u v) ≤ -(k : ℤ) := by
  have hn : a ≠ 0 := by rcases ha with rfl|rfl <;> norm_num
  have he := root_lt h.tree hc hn hl hr hb
  have hcost := cost_lower h.tree hc hn hl hr hb
  rw [score_formula h hc]
  refine (add_le_of_nonpos_right (sum_nonpos ?_)).trans (by omega)
  intro l hm
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hm
  apply sub_nonpos.mpr
  rcases clear_cases (h.clear l h₁ h₂) ha with hp|hp
  · rw [sg_pos (above_pos h.tree h₂ hn hp)]
    exact sg_le _
  · have hs := above_root h.tree h₂ (neg_ne_zero.mpr hn) hp hl hr
    have ht : d a l p < 0 := by unfold d at hs he ⊢; linarith
    rw [sg_neg ht]; exact le_sg _

lemma band_lo (h : Panel k W u v V E) (hc : Curved a V) (ha : a = 1 ∨ a = -1)
    (hl : u.1 < p.1) (hr : p.1 < v.1) (hp : 0 < d a (link u v) p) :
    (k : ℤ) ≤ sg a * (net W p - edgeScore W E u v) := by
  have hn : a ≠ 0 := by rcases ha with rfl|rfl <;> norm_num
  have he : cost a E p = 0 := by
    apply sum_eq_zero
    intro e he
    have ht : 0 < d a (wire e) p := by
      by_cases eq : e = (u,v)
      · exact eq.symm ▸ (show 0 < d a (wire (u,v)) p from hp)
      exact hp.trans (root_min h.tree hc hn he eq hl hr)
    rw [sg_pos ht, sub_self]
  rw [score_formula h hc, he, sub_zero]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro l hm
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hm
  apply sub_nonneg.mpr
  rcases clear_cases (h.clear l h₁ h₂) ha with hs|hs
  · rw [sg_pos (hp.trans (above_root h.tree h₂ hn hs hl hr))]
    exact sg_le _
  · have ht := above_pos h.tree h₂ (neg_ne_zero.mpr hn) hs
    rw [sg_neg (show d a l u + d a l v < 0 by unfold d at ht ⊢; linarith)]
    exact le_sg _

lemma band_cross (h : Panel k W u v V E) (hl : u.1 < p.1) (hr : p.1 < v.1)
    (hb : 2 ≤ (W.filter (fun l => gap l p = 0)).card) :
    (k : ℤ) ≤ |net W p - edgeScore W E u v| := by
  obtain ⟨a,ha,hc⟩ := oriented h.curve
  have hn : a ≠ 0 := by rcases ha with rfl|rfl <;> norm_num
  have hs : |sg a| = 1 := by rcases ha with rfl|rfl <;> norm_num [sg]
  rw [← one_mul |net W p - _|, ← hs, ← abs_mul]
  by_cases hp : 0 < d a (link u v) p
  · exact (band_lo h hc ha hl hr hp).trans (le_abs_self _)
  suffices Busy a E p by
    have he := band_hi h hc ha hl hr this
    exact le_trans (by omega) (neg_le_abs _)
  by_cases hh : ∃ l ∈ W \ E.image wire, gap l p = 0
  · obtain ⟨l,hm,hg⟩ := hh
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hm
    rcases clear_cases (h.clear l h₁ h₂) ha with ht|ht
    · exact Or.inl (high h.tree hn ht h₂ hl hr (by rw [d,hg,mul_zero]))
    · have he := above_root h.tree h₂ (neg_ne_zero.mpr hn) ht hl hr
      unfold d at he hp
      rw [hg,mul_zero] at he
      exfalso; apply hp; linarith
  right
  refine hb.trans (le_trans ?_ (card_image_le (f := wire)))
  apply card_le_card
  intro l hm
  obtain ⟨hw,hg⟩ := mem_filter.mp hm
  have he : l ∈ E.image wire := by
    by_contra ht
    exact hh ⟨l,mem_sdiff.mpr ⟨hw,ht⟩,hg⟩
  obtain ⟨e,he₁,rfl⟩ := mem_image.mp he
  exact mem_image_of_mem _ (mem_filter.mpr ⟨he₁,hg⟩)

lemma band_out (h : Panel k W u v V E) (hl : u.1 < p.1) (hr : p.1 < v.1)
    (hg : gap l p = 0) (hm : l ∉ E.image wire) :
    (Above 1 l u v V → net W p ≤ edgeScore W E u v - k) ∧
    (Above (-1) l u v V → edgeScore W E u v + k ≤ net W p) := by
  obtain ⟨a,ha,hc⟩ := oriented h.curve
  have hn : a ≠ 0 := by rcases ha with rfl|rfl <;> norm_num
  have h₁ (hs : Above a l u v V) :=
    band_hi h hc ha hl hr (Or.inl (high h.tree hn hs hm hl hr (by rw [d,hg,mul_zero])))
  have h₂ (hs : Above (-a) l u v V) : (k : ℤ) ≤ sg a * (net W p - edgeScore W E u v) := by
    apply band_lo h hc ha hl hr
    have he := above_root h.tree hm (neg_ne_zero.mpr hn) hs hl hr
    unfold d at he ⊢
    rw [hg,mul_zero] at he
    linarith
  rcases ha with rfl|rfl
  · constructor
    · intro hs; have := h₁ hs; norm_num [sg] at this; omega
    · intro hs; have := h₂ hs; norm_num [sg] at this; omega
  · constructor
    · intro hs; have := h₂ (by simpa); norm_num [sg] at this; omega
    · intro hs; have := h₁ hs; norm_num [sg] at this; omega

end Kup.Rank
end

noncomputable section
namespace Kup.Rank
open Finset
open scoped Classical

variable {u v p : Pt} {a : ℝ} {k : ℕ} {V : Finset Pt} {E : Finset Chord}
variable {W S Q : Finset Wire} {l : Wire}

def rays (W : Finset Wire) (p : Pt) := W.filter fun l => gap l p = 0

structure Face (k : ℕ) (Q S : Finset Wire) (b : ℤ) : Prop where
  sub : S ⊆ Q
  size : S.card = k
  value : ∃ r ∈ S, b = ∑ l ∈ Q \ S, sg (l.1-r.1)

lemma mem_rays : l ∈ rays W p ↔ l ∈ W ∧ gap l p = 0 := mem_filter
lemma rays_sub (h : S ⊆ W) (p : Pt) : rays S p ⊆ rays W p :=
  filter_subset_filter _ h

lemma rays_eq (h : Panel k W u v V E) :
    rays (E.image wire) u = (E.filter (fun e => e.1 = u)).image wire ∧
    rays (E.image wire) v = (E.filter (fun e => e.2 = v)).image wire := by
  obtain ⟨a,_,hc⟩ := oriented h.curve
  unfold rays
  rw [filter_image,filter_image]
  constructor
  · congr 1
    exact filter_congr fun e he => (endpoint h.tree hc he).1.2
  · congr 1
    exact filter_congr fun e he => (endpoint h.tree hc he).2.2

lemma rays_cards (h : Panel k W u v V E) :
    (rays (E.image wire) u).card = k ∧ (rays (E.image wire) v).card = k := by
  obtain ⟨a,_,hc⟩ := oriented h.curve
  have hi := inject_wire h.tree hc
  rw [(rays_eq h).1,(rays_eq h).2,card_image_of_injOn (hi.mono (filter_subset _ _)),
    card_image_of_injOn (hi.mono (filter_subset _ _))]
  exact endpoint_cards h.tree

lemma sg_add {x y : ℝ} (h : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) :
    sg (x+y) = sg x + (if x = 0 then sg y else 0) := by
  rcases lt_trichotomy x 0 with e|e|e
  · have hh : x+y < 0 := by rcases h with h|h <;> linarith
    simp [sg_neg e,sg_neg hh,e.ne]
  · simp [e]
  · have hh : 0 < x+y := by rcases h with h|h <;> linarith
    simp [sg_pos e,sg_pos hh,e.ne']

lemma score_aux (h : E.image wire ⊆ W)
    (he : ∀ l ∈ W \ E.image wire,
      (0 ≤ gap l u ∧ 0 ≤ gap l v) ∨ (gap l u ≤ 0 ∧ gap l v ≤ 0)) :
    edgeScore W E u v - net W u = ∑ l ∈ rays W u \ rays (E.image wire) u, sg (gap l v) := by
  have eq : rays W u \ rays (E.image wire) u =
      (W \ E.image wire).filter (fun l => gap l u = 0) := by
    ext m; simp only [mem_sdiff,mem_rays,mem_filter]; tauto
  have hn : net W u = net (W \ E.image wire) u + net (E.image wire) u := by
    simp only [net_sum, sum_sdiff h]
  rw [eq, sum_filter, edgeScore, hn, net_sum (W \ E.image wire)]
  have hh := sum_congr (s₁ := W \ E.image wire) rfl (fun l hl => sg_add (he l hl))
  rw [hh, sum_add_distrib]
  ring

lemma edge_flip (h : Panel k W u v V E) : edgeScore W E u v = edgeScore W E v u := by
  obtain ⟨a,ha,hc⟩ := oriented h.curve
  have he : net (E.image wire) u = net (E.image wire) v := by
    have hh : sg a ≠ 0 := by rcases ha with rfl|rfl <;> norm_num [sg]
    apply mul_left_cancel₀ hh
    rw [cost_formula h.tree hc, cost_formula h.tree hc, (cost_ends h.tree hc).1,
      (cost_ends h.tree hc).2]
  unfold edgeScore
  rw [he]
  congr 1
  exact sum_congr rfl fun l _ => by rw [add_comm]

lemma face_left (h : Panel k W u v V E) :
    Face k (rays W u) (rays (E.image wire) u) (edgeScore W E u v - net W u) := by
  refine ⟨rays_sub (ws h) u, (rays_cards h).1, link u v, mem_rays.mpr
    ⟨mem_image_of_mem wire h.tree.root,gap_link_l ..⟩, ?_⟩
  rw [score_aux (ws h)]
  · apply sum_congr rfl
    intro l hl
    have hg := (mem_rays.mp (mem_sdiff.mp hl).1).2
    have he := gap_inc l h.tree.lt.ne
    rw [hg,sub_zero] at he
    rw [he,sg_mul,sg_pos (sub_pos.mpr h.tree.lt),mul_one,link_fst]
  intro l hl
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hl
  rcases h.clear l hm hn with hi|hi
  · exact Or.inl ⟨(hi u h.tree.left).1,(hi v h.tree.right).1⟩
  · exact Or.inr ⟨(hi u h.tree.left).1,(hi v h.tree.right).1⟩

lemma face_right (h : Panel k W u v V E) :
    Face k (rays W v) (rays (E.image wire) v) (net W v - edgeScore W E u v) := by
  refine ⟨rays_sub (ws h) v, (rays_cards h).2, link u v, mem_rays.mpr
    ⟨mem_image_of_mem wire h.tree.root,gap_link_r h.tree.lt.ne⟩, ?_⟩
  rw [edge_flip h, ← neg_sub, score_aux (ws h), ← sum_neg_distrib]
  · apply sum_congr rfl
    intro l hl
    have hg := (mem_rays.mp (mem_sdiff.mp hl).1).2
    have he := gap_inc l h.tree.lt.ne
    rw [hg,zero_sub] at he
    have e : -sg (gap l u) = sg (-gap l u) := by simp [sg]
    rw [e,he,sg_mul,sg_pos (sub_pos.mpr h.tree.lt),mul_one,link_fst]
  intro l hl
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hl
  rcases h.clear l hm hn with hi|hi
  · exact Or.inl ⟨(hi v h.tree.right).1,(hi u h.tree.left).1⟩
  · exact Or.inr ⟨(hi v h.tree.right).1,(hi u h.tree.left).1⟩

lemma Face.pull {b : ℤ} {f : Wire → Wire} (h : Face k (Q.image f) S b)
    (hi : Function.Injective f)
    (hs : ∀ l ∈ Q, ∀ r ∈ Q, (f l).1 - (f r).1 = l.1 - r.1) :
    Face k Q (Q.filter (fun l => f l ∈ S)) b := by
  let T := Q.filter fun l => f l ∈ S
  have ht : T.image f = S := by
    ext m
    constructor
    · intro hm
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hm
      exact (mem_filter.mp hl).2
    intro hm
    obtain ⟨l,hl,rfl⟩ := mem_image.mp (h.sub hm)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hl,hm⟩)
  obtain ⟨r,hr,he⟩ := h.value
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (h.sub hr)
  refine ⟨filter_subset .., ?_, z, mem_filter.mpr ⟨hz,hr⟩, ?_⟩
  · change T.card = k
    rw [← card_image_of_injective T hi, ht, h.size]
  · change b = ∑ l ∈ Q \ T, sg (l.1-z.1)
    rw [he,← ht, ← image_sdiff _ _ hi, sum_image hi.injOn]
    exact sum_congr rfl fun l hl => congrArg sg (hs l (mem_sdiff.mp hl).1 z hz)

lemma Face.tail {b : ℤ} (h : Face k Q S b) (hm : Q.card = 2*k)
    (hs : ∀ r ∈ S, ∀ l ∈ Q \ S, r.1 < l.1) : b = (k : ℤ) := by
  obtain ⟨r,hr,he⟩ := h.value
  have hh : (Q \ S).card = k := by rw [card_sdiff_of_subset h.sub, hm, h.size]; omega
  rw [he, sum_congr rfl (fun l hl => sg_pos (sub_pos.mpr (hs r hr l hl)))]
  simp [hh]

end Kup.Rank
end

noncomputable section
namespace Kup.Rank
open Finset
open scoped Classical

variable {W Q L R : Finset Wire} {b g : ℤ} {k : ℕ} {p : Pt}

def Before (L R : Finset Wire) := ∀ l ∈ L, ∀ r ∈ R, l.1 < r.1

lemma decomp (h : L ⊆ Q) (hd : Disjoint L R) :
    Q \ R = L ∪ (Q \ (L ∪ R)) := by
  ext l
  simp only [mem_union,mem_sdiff]
  constructor
  · rintro ⟨hl,hn⟩
    by_cases hh : l ∈ L
    · exact Or.inl hh
    exact Or.inr ⟨hl,not_or.mpr ⟨hh,hn⟩⟩
  · rintro (h₀|⟨h₀,h₁⟩)
    · exact ⟨h h₀,disjoint_left.mp hd h₀⟩
    · exact ⟨h₀,fun hr => h₁ (Or.inr hr)⟩

lemma score_diff (hf : Face k Q L b) (hg : Face k Q R g) (ho : Before L R)
    (hi : Set.InjOn Prod.fst (↑Q : Set Wire)) :
    2*k ≤ Q.card ∧ 2*(k : ℤ) ≤ b-g ∧ Even (b-g) ∧
    b-g + 2*(k : ℤ) ≤ 2*(Q.card : ℤ) := by
  obtain ⟨x,hx,he⟩ := hf.value
  obtain ⟨y,hy,hu⟩ := hg.value
  let T := Q \ (L ∪ R)
  have hd : Disjoint L R := disjoint_left.mpr fun l h h' => (ho l h l h').false
  have dl : Disjoint L T := disjoint_left.mpr fun l h h' =>
    (mem_sdiff.mp h').2 (mem_union_left _ h)
  have dr : Disjoint R T := disjoint_left.mpr fun l h h' =>
    (mem_sdiff.mp h').2 (mem_union_right _ h)
  have card : Q.card = k+k+T.card := by
    have hs := union_subset hf.sub hg.sub
    have hc : (L ∪ R).card = k+k := by rw [card_union_of_disjoint hd,hf.size,hg.size]
    have h₁ : T.card = Q.card - (L ∪ R).card := card_sdiff_of_subset hs
    have := card_le_card hs
    omega
  have ex : b = k + ∑ l ∈ T, sg (l.1-x.1) := by
    rw [he, decomp hg.sub hd.symm, union_comm R L, sum_union dr]
    have e : (∑ l ∈ R, sg (l.1-x.1)) = (k : ℤ) := by
      rw [sum_congr rfl (fun l hl => sg_pos (sub_pos.mpr (ho x hx l hl)))]
      simp [hg.size]
    rw [e]
  have ey : g = -(k : ℤ) + ∑ l ∈ T, sg (l.1-y.1) := by
    rw [hu, decomp hf.sub hd, sum_union dl]
    have e : (∑ l ∈ L, sg (l.1-y.1)) = -(k : ℤ) := by
      rw [sum_congr rfl (fun l hl => sg_neg (sub_neg.mpr (ho l hl y hy)))]
      simp [hf.size]
    rw [e]
  let I := T.filter (fun l => x.1 < l.1 ∧ l.1 < y.1)
  have sum_eq : ∑ l ∈ T, (sg (l.1-x.1)-sg (l.1-y.1)) = 2*(I.card : ℤ) := by
    calc
      _ = ∑ l ∈ T, if x.1 < l.1 ∧ l.1 < y.1 then (2 : ℤ) else 0 := by
        apply sum_congr rfl
        intro l hl
        obtain ⟨hq,hn⟩ := mem_sdiff.mp hl
        have h₁ : l.1 ≠ x.1 := by
          intro he'
          have e : l = x := hi hq (hf.sub hx) he'
          exact hn (mem_union_left _ (e.symm ▸ hx))
        have h₂ : l.1 ≠ y.1 := by
          intro he'
          have e : l = y := hi hq (hg.sub hy) he'
          exact hn (mem_union_right _ (e.symm ▸ hy))
        have hxy := ho x hx y hy
        rcases lt_or_gt_of_ne h₁ with hx'|hx'
        · simp [sg_neg (sub_neg.mpr hx'),sg_neg (sub_neg.mpr (hx'.trans hxy)),hx'.not_gt]
        rcases lt_or_gt_of_ne h₂ with hy'|hy'
        · norm_num [sg_pos (sub_pos.mpr hx'),sg_neg (sub_neg.mpr hy'),hx',hy']
        · simp [sg_pos (sub_pos.mpr hx'),sg_pos (sub_pos.mpr hy'),hy'.not_gt]
      _ = _ := by rw [← sum_filter,sum_const]; simp [I,mul_comm]
  rw [sum_sub_distrib] at sum_eq
  have hI : I.card ≤ T.card := card_filter_le _ _
  exact ⟨by omega,by omega,⟨(k : ℤ)+I.card, by omega⟩,by omega⟩

lemma join (hL : Face k (rays W p) L (net W p - b))
    (hR : Face k (rays W p) R (g - net W p))
    (ho : Before L R ∨ Before R L) :
    2*k ≤ (rays W p).card ∧ 2*(k : ℤ) ≤ |b+g-2*net W p| ∧ Even (b-g) ∧
    |b+g-2*net W p| + 2*(k : ℤ) ≤ 2*((rays W p).card : ℤ) := by
  have hi : Set.InjOn Prod.fst (↑(rays W p) : Set Wire) := by
    intro x hx y hy he
    rw [← gap_thru_ext (mem_rays.mp hx).2,← gap_thru_ext (mem_rays.mp hy).2,he]
  rw [abs_eq_max_neg]
  rcases ho with ho|ho
  · obtain ⟨hh,h₁,⟨z,hz⟩,h₂⟩ := score_diff hL hR ho hi
    exact ⟨hh,by omega,⟨b-net W p+z,by omega⟩,by omega⟩
  · obtain ⟨hh,h₁,⟨z,hz⟩,h₂⟩ := score_diff hR hL ho hi
    exact ⟨hh,by omega,⟨b-net W p-z,by omega⟩,by omega⟩

end Kup.Rank
end

noncomputable section
namespace Kup.Rank
open Finset
open scoped Classical

variable {W : Finset Wire} {p q u v : Pt} {s : ℝ} {k : ℕ}
variable {J V VL VR : Finset Pt} {E EL ER : Finset Chord}

lemma rays_map (W : Finset Wire) {f : Wire → Wire} {p : Pt}
    (he : ∀ l : Wire, gap (f l) q = 0 ↔ gap l p = 0) :
    rays (W.image f) q = (rays W p).image f := by
  unfold rays
  rw [filter_image]
  congr 1
  exact filter_congr (fun l _ => he l)

lemma net_map (W : Finset Wire) {f : Wire → Wire} (hi : Function.Injective f)
    (he : ∀ l : Wire, sg (gap (f l) q) = sg (gap l p)) :
    net (W.image f) q = net W p := by
  rw [net_sum, net_sum, sum_image hi.injOn]
  exact sum_congr rfl (fun l _ => he l)

lemma projL_inj (u : Pt) : Function.Injective (projL u) := by
  intro l r h
  simp only [projL, atX, Prod.mk.injEq, neg_inj] at h
  exact Prod.ext h.2 (by rw [h.2] at h; linarith [h.1])

lemma projR_inj (v : Pt) : Function.Injective (projR v) := by
  intro l r h
  simp only [projR, atX, Prod.mk.injEq] at h
  have h₁ : l.1 = r.1 := by linarith [h.1,h.2]
  exact Prod.ext h₁ (by rw [h₁] at h; linarith [h.2])

def edgeL (W : Finset Wire) (u : Pt) (s : ℝ) (EL : Finset Chord) :=
  edgeScore (W.image (projL u)) EL (0,-s) (1,u.2)
def edgeR (W : Finset Wire) (v : Pt) (s : ℝ) (ER : Finset Chord) :=
  edgeScore (W.image (projR v)) ER (0,v.2) (1,s)

lemma start_face (h : Panels k W s J V E u v VL VR EL ER) :
    Face k (rays W u) ((rays W u).filter (fun l => projL u l ∈ EL.image wire))
      (net W u - edgeL W u s EL) := by
  have hg (l : Wire) : gap (projL u l) (1,u.2) = gap l u := by simp [gap,atX,projL]
  have hh := face_right h.left
  rw [rays_map W (p := u) (fun l => by rw [hg]),
    net_map W (p := u) (projL_inj u) (fun l => by rw [hg])] at hh
  have hs : ∀ l ∈ rays W u, ∀ r ∈ rays W u,
      (projL u l).1 - (projL u r).1 = l.1 - r.1 := by
    intro l hl r hr
    have h₁ := sub_eq_zero.mp (mem_rays.mp hl).2
    have h₂ := sub_eq_zero.mp (mem_rays.mp hr).2
    simp [projL,h₁,h₂]
  have hd := hh.pull (projL_inj u) hs
  have eq : (rays W u).filter (fun l => projL u l ∈ rays (EL.image wire) (1,u.2)) =
      (rays W u).filter (fun l => projL u l ∈ EL.image wire) :=
    filter_congr fun l hl => by simp [mem_rays,hg,(mem_rays.mp hl).2]
  rw [eq] at hd
  exact hd

lemma end_face (h : Panels k W s J V E u v VL VR EL ER) :
    Face k (rays W v) ((rays W v).filter (fun l => projR v l ∈ ER.image wire))
      (edgeR W v s ER - net W v) := by
  have hg (l : Wire) : gap (projR v l) (0,v.2) = gap l v := by simp [gap,atX,projR]
  have hh := face_left h.right
  rw [rays_map W (p := v) (fun l => by rw [hg]),
    net_map W (p := v) (projR_inj v) (fun l => by rw [hg])] at hh
  have hs : ∀ l ∈ rays W v, ∀ r ∈ rays W v,
      (projR v l).1 - (projR v r).1 = l.1 - r.1 := by
    intro l hl r hr
    have h₁ := sub_eq_zero.mp (mem_rays.mp hl).2
    have h₂ := sub_eq_zero.mp (mem_rays.mp hr).2
    simp [projR,h₁,h₂]
  have hd := hh.pull (projR_inj v) hs
  have eq : (rays W v).filter (fun l => projR v l ∈ rays (ER.image wire) (0,v.2)) =
      (rays W v).filter (fun l => projR v l ∈ ER.image wire) :=
    filter_congr fun l hl => by simp [mem_rays,hg,(mem_rays.mp hl).2]
  rw [eq] at hd
  exact hd

lemma left_value (h : Panels k W s J V E u v VL VR EL ER) :
    edgeL W u s EL = (k : ℤ) - slNet W s := by
  have he (l : Wire) : gap (projL u l) (0,-s) = -(l.1-s) := by
    simp [gap,atX,projL]; ring
  have hn : net (W.image (projL u)) (0,-s) = -slNet W s := by
    rw [net_sum,sl_sum,sum_image (projL_inj u).injOn,← sum_neg_distrib]
    exact sum_congr rfl fun l _ => by simp [he,sg]
  have hs : (rays (W.image (projL u)) (0,-s)).card = 2*k := by
    unfold rays
    rw [filter_image,card_image_of_injective _ (projL_inj u)]
    simpa only [he,neg_eq_zero,sub_eq_zero] using h.parallel
  have ho : ∀ r ∈ rays (EL.image wire) (0,-s), ∀ l ∈ rays (W.image (projL u)) (0,-s) \
      rays (EL.image wire) (0,-s), r.1 < l.1 := by
    intro r hr l hl
    obtain ⟨h₁,h₂⟩ := mem_rays.mp hr
    obtain ⟨h₃,h₄⟩ := mem_sdiff.mp hl
    obtain ⟨h₅,h₆⟩ := mem_rays.mp h₃
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (ws h.left h₁)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h₅
    have ex : x.1 = s := by simpa only [he,neg_eq_zero,sub_eq_zero] using h₂
    have ey : y.1 = s := by simpa only [he,neg_eq_zero,sub_eq_zero] using h₆
    have lt := h.left_parallel x hx y hy ex ey h₁
      (fun q => h₄ (mem_rays.mpr ⟨q,h₆⟩))
    simp [projL,atX,ex,ey,lt]
  have hv := (face_left h.left).tail hs ho
  change edgeL W u s EL - _ = _ at hv
  rw [hn] at hv
  omega

lemma right_value (h : Panels k W s J V E u v VL VR EL ER) :
    edgeR W v s ER = slNet W s - k := by
  have he (l : Wire) : gap (projR v l) (1,s) = l.1-s := by
    simp [gap,atX,projR]
  have hn : net (W.image (projR v)) (1,s) = slNet W s := by
    rw [net_sum,sl_sum,sum_image (projR_inj v).injOn]
    exact sum_congr rfl fun l _ => by rw [he]
  have hs : (rays (W.image (projR v)) (1,s)).card = 2*k := by
    unfold rays
    rw [filter_image,card_image_of_injective _ (projR_inj v)]
    simpa [he,sub_eq_zero] using h.parallel
  have ho : ∀ r ∈ rays (ER.image wire) (1,s), ∀ l ∈ rays (W.image (projR v)) (1,s) \
      rays (ER.image wire) (1,s), r.1 < l.1 := by
    intro r hr l hl
    obtain ⟨h₁,h₂⟩ := mem_rays.mp hr
    obtain ⟨h₃,h₄⟩ := mem_sdiff.mp hl
    obtain ⟨h₅,h₆⟩ := mem_rays.mp h₃
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (ws h.right h₁)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h₅
    have ex : x.1 = s := by simpa [he,sub_eq_zero] using h₂
    have ey : y.1 = s := by simpa [he,sub_eq_zero] using h₆
    have lt := h.right_parallel x hx y hy ex ey h₁
      (fun q => h₄ (mem_rays.mpr ⟨q,h₆⟩))
    simp [projR,atX,ex,ey,lt]
  have hv := (face_right h.right).tail hs ho
  change _ - edgeR W v s ER = _ at hv
  rw [hn] at hv
  omega

end Kup.Rank
end

noncomputable section
namespace Kup.Rank
open Finset
open scoped Classical

variable {W : Finset Wire} {p q u v j : Pt} {x t B μ : ℝ} {k : ℕ}
variable {J V VL VR : Finset Pt} {E EL ER : Finset Chord} {l : Wire}

structure Valid (k : ℕ) (W : Finset Wire) (J : Finset Pt) (B x : ℝ) (b : ℤ) : Prop where
  cross : ∀ y : ℝ, 2 ≤ (rays W (x,y)).card → (k : ℤ) ≤ |net W (x,y) - b|
  steep : ∀ j ∈ J, ∀ l : Wire, B < |l.1| → gap l j = 0 →
    (0 < l.1*(x-j.1) → net W (x, atX l x) ≤ b - k) ∧
    (l.1*(x-j.1) < 0 → b + k ≤ net W (x, atX l x))

lemma chart {f : Wire → Wire} (h : Panel k (W.image f) u v V E) (hi : Function.Injective f)
    (hμ : 0 < μ) (ht : u.1 < t) (ht' : t < v.1)
    (he : ∀ l, atX (f l) t = μ * atX l x)
    (hb : ∀ l ∈ W, |l.1| ≤ B)
    (hs : ∀ j ∈ J, ∀ l : Wire, B < |l.1| → gap l j = 0 →
      (0 < l.1*(x-j.1) → Above 1 (f l) u v V) ∧
      (l.1*(x-j.1) < 0 → Above (-1) (f l) u v V)) :
    Valid k W J B x (edgeScore (W.image f) E u v) := by
  have hg (y : ℝ) (l : Wire) : gap (f l) (t,μ*y) = μ * gap l (x,y) := by
    simp only [gap, he,mul_sub]
  have hn (y : ℝ) : net (W.image f) (t,μ*y) = net W (x,y) :=
    net_map W hi fun l => by rw [hg,sg_mul,sg_pos hμ,one_mul]
  constructor
  · intro y hc
    rw [← hn]
    apply band_cross h ht ht'
    change 2 ≤ (rays (W.image f) (t,μ*y)).card
    rw [rays_map W (p := (x,y)) (fun l => by simp [hg,hμ.ne']),
      card_image_of_injective _ hi]
    exact hc
  · intro j hj l hl ho
    have hm : f l ∉ E.image wire := by
      intro hh
      obtain ⟨z,hz,eq⟩ := mem_image.mp (ws h hh)
      exact hl.not_ge (hb l (hi eq ▸ hz))
    have h₀ : gap (f l) (t,μ*atX l x) = 0 := by
      rw [hg]; simp [gap]
    have hd := band_out h (p := (t,μ*atX l x)) ht ht' h₀ hm
    rw [← hn]
    exact ⟨hd.1 ∘ (hs j hj l hl ho).1,hd.2 ∘ (hs j hj l hl ho).2⟩

def large (A D : Pt → Pt → ℝ) (J V : Finset Pt) (B : ℝ) : Prop :=
  ∀ j ∈ J, ∀ z ∈ V, |D j z| / |A j z| ≤ B

lemma large_exists (A D : Pt → Pt → ℝ) (J V : Finset Pt) : ∃ B, large A D J V B := by
  let F := insert 0 ((J ×ˢ V).image (fun q => |D q.1 q.2| / |A q.1 q.2|))
  have hf : F.Nonempty := ⟨0,mem_insert_self ..⟩
  refine ⟨F.max' hf, ?_⟩
  intro j hj z hz
  exact le_max' F _ (mem_insert_of_mem
    (mem_image_of_mem (fun q : Pt × Pt => |D q.1 q.2| / |A q.1 q.2|)
      (show (j,z) ∈ J ×ˢ V from mem_product.mpr ⟨hj,hz⟩)))

lemma dominate {a b m t : ℝ} (hs : 0 < t*a) (hd : |b|/|a| < |m|) :
    (0 < m*t → 0 < m*a+b) ∧ (m*t < 0 → m*a+b < 0) := by
  have hn : a ≠ 0 := right_ne_zero_of_mul hs.ne'
  have hb : |b| < |m*a| := by rw [abs_mul]; exact (div_lt_iff₀ (abs_pos.mpr hn)).mp hd
  have hm := abs_pos.mp ((abs_nonneg _).trans_lt hb)
  have hp : 0 < m*t*(m*a) := by
    rw [show m*t*(m*a) = m^2*(t*a) by ring]
    exact mul_pos (sq_pos_of_ne_zero (left_ne_zero_of_mul hm)) hs
  rcases mul_pos_iff.mp hp with h|h
  · rw [abs_of_pos h.2] at hb
    exact ⟨fun _ => by linarith [neg_le_abs b],fun e => (h.1.not_gt e).elim⟩
  · rw [abs_of_neg h.2] at hb
    exact ⟨fun e => (h.1.not_gt e).elim,fun _ => by linarith [le_abs_self b]⟩

lemma strong {A D : Pt → Pt → ℝ} {f : Wire → Wire}
    (hB : large A D J V B) (hj : j ∈ J) (hl : B < |l.1|)
    (hs : ∀ z ∈ V, gap (f l) z = l.1 * A j z + D j z)
    (hh : ∀ z ∈ V, 0 < (x-j.1)*A j z ∨
      (A j z = 0 ∧ D j z = 0 ∧ (z.1 = u.1 ∨ z.1 = v.1))) :
    (0 < l.1*(x-j.1) → Above 1 (f l) u v V) ∧
    (l.1*(x-j.1) < 0 → Above (-1) (f l) u v V) := by
  constructor
  · intro h z hz
    rw [d,one_mul,hs z hz]
    rcases hh z hz with he|⟨ha,hd,he⟩
    · have ht := (dominate he ((hB j hj z hz).trans_lt hl)).1 h
      exact ⟨ht.le,fun _ _ => ht⟩
    rw [ha,hd,mul_zero,add_zero]
    exact ⟨le_rfl,fun h₁ h₂ => (he.elim h₁.ne' h₂.ne).elim⟩
  · intro h z hz
    rw [d,neg_one_mul,hs z hz]
    rcases hh z hz with he|⟨ha,hd,he⟩
    · have ht := neg_pos.mpr ((dominate he ((hB j hj z hz).trans_lt hl)).2 h)
      exact ⟨ht.le,fun _ _ => ht⟩
    rw [ha,hd,mul_zero,add_zero,neg_zero]
    exact ⟨le_rfl,fun h₁ h₂ => (he.elim h₁.ne' h₂.ne).elim⟩

def aL (u j z : Pt) := (u.1-j.1)*z.1 + z.1 - 1
def dL (j z : Pt) := j.2*z.1 - z.2
def aR (v j z : Pt) := (v.1-j.1)*(1-z.1)+z.1
def dR (j z : Pt) := j.2*(1-z.1)-z.2

structure Wide (W : Finset Wire) (J V VL VR : Finset Pt) (u v : Pt) (B : ℝ) : Prop where
  wires : ∀ l ∈ W, |l.1| ≤ B
  mid : large (fun j z => z.1-j.1) (fun j z => j.2-z.2) J V B
  left : large (aL u) dL J VL B
  right : large (aR v) dR J VR B

lemma wide_exists (W : Finset Wire) (J V VL VR : Finset Pt) (u v : Pt) :
    ∃ B, Wide W J V VL VR u v B := by
  obtain ⟨b,hb⟩ := large_exists (fun j z => z.1-j.1) (fun j z => j.2-z.2) J V
  obtain ⟨c,hc⟩ := large_exists (aL u) dL J VL
  obtain ⟨d,hd⟩ := large_exists (aR v) dR J VR
  let F := insert b (insert c (insert d (W.image (fun l => |l.1|))))
  have hf : F.Nonempty := ⟨b,mem_insert_self ..⟩
  refine ⟨F.max' hf, ?_, ?_, ?_, ?_⟩
  · intro l hl
    exact le_max' F _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_image_of_mem _ hl))))
  · exact fun j hj z hz => (hb j hj z hz).trans (le_max' F b (by simp [F]))
  · exact fun j hj z hz => (hc j hj z hz).trans (le_max' F c (by simp [F]))
  · exact fun j hj z hz => (hd j hj z hz).trans (le_max' F d (by simp [F]))

end Kup.Rank
end

noncomputable section
namespace Kup.Rank
open Finset
open scoped Classical

variable {W : Finset Wire} {u v p q : Pt} {x B s : ℝ} {k : ℕ}
variable {J V VL VR : Finset Pt} {E EL ER : Finset Chord}
variable (h : Panels k W s J V E u v VL VR EL ER) (hb : Wide W J V VL VR u v B)

include h hb

lemma valid_mid (hn : Next J p q) (hx : p.1 < x) (hy : x < q.1) :
    Valid k W J B x (edgeScore W (inside E p q) p q) := by
  have ht := chart (J := J) (x := x) (t := x) (μ := 1)
    (W := W) (f := id) (by simpa using h.middle p q hn :
      Panel k (W.image id) p q (carries V p q) (inside E p q))
    Function.injective_id zero_lt_one hx hy (fun l => by simp) hb.wires
  have hd : large (fun j z => z.1-j.1) (fun j z => j.2-z.2) J (carries V p q) B :=
    fun j hj z hz => hb.mid j hj z (mem_carries.mp hz).1
  rw [image_id] at ht
  apply ht
  intro j hj l hl he
  apply strong (f := id) hd hj hl
  · intro z _
    simp only [id_eq,gap,atX]
    unfold gap atX at he
    linarith
  intro z hz
  obtain ⟨_,hz₁,hz₂⟩ := mem_carries.mp hz
  rcases hn.none hj with h₁|h₁
  · rcases (h₁.trans hz₁).eq_or_lt with he|he
    · have eq : j = p := h.chain.eq hj hn.lm (by linarith)
      have eq' : z = p :=
        (h.middle p q hn).tree.chain.eq hz (h.middle p q hn).tree.left (by linarith)
      subst j; subst z; simp
    exact Or.inl (mul_pos (sub_pos.mpr (h₁.trans_lt hx)) (sub_pos.mpr he))
  · rcases (hz₂.trans h₁).eq_or_lt with he|he
    · have eq : j = q := h.chain.eq hj hn.rm (by linarith)
      have eq' : z = q :=
        (h.middle p q hn).tree.chain.eq hz (h.middle p q hn).tree.right (by linarith)
      subst j; subst z; simp
    exact Or.inl (mul_pos_of_neg_of_neg (sub_neg.mpr (hy.trans_le h₁)) (sub_neg.mpr he))

lemma valid_left (hx : x < u.1) : Valid k W J B x (edgeL W u s EL) := by
  let t := 1/(1+u.1-x)
  have ha : 0 < 1+u.1-x := by linarith
  have ht : 0 < t := div_pos zero_lt_one ha
  have ht' : t < 1 := (div_lt_iff₀ ha).mpr (by linarith)
  apply chart h.left (projL_inj u) ht ht ht' _ hb.wires
  · intro j hj l hl he
    apply strong (f := projL u) hb.left hj hl
    · intro z _
      unfold gap atX at he
      dsimp only [gap,atX,projL,aL,dL]
      linear_combination z.1 * he
    intro z hz
    have hz₀ : 0 ≤ z.1 := (h.left.tree.box hz).1
    have hz₁ : z.1 ≤ 1 := (h.left.tree.box hz).2
    have hu := (h.bounds j hj).1
    rcases hz₁.eq_or_lt with eq|lt
    · have ez : z = (1,u.2) := h.left.tree.chain.eq hz h.left.tree.right eq
      subst z
      rcases hu.eq_or_lt with hj'|hj'
      · have ej : j = u := h.chain.eq hj h.first hj'.symm
        subst j
        simp [aL,dL]
      apply Or.inl
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx.trans_le hu))
        (by simp [aL,hj'])
    · apply Or.inl
      refine mul_pos_of_neg_of_neg (sub_neg.mpr (hx.trans_le hu)) ?_
      unfold aL
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hz₀]
  · intro l
    dsimp only [atX,projL,t]
    field_simp
    ring

lemma valid_right (hx : v.1 < x) : Valid k W J B x (edgeR W v s ER) := by
  let t := (x-v.1)/(1+x-v.1)
  have ha : 0 < 1+x-v.1 := by linarith
  have ht : 0 < t := div_pos (sub_pos.mpr hx) ha
  have ht' : t < 1 := (div_lt_iff₀ ha).mpr (by linarith)
  apply chart h.right (projR_inj v) (sub_pos.mpr ht') ht ht' _ hb.wires
  · intro j hj l hl he
    apply strong (f := projR v) hb.right hj hl
    · intro z _
      unfold gap atX at he
      dsimp only [gap,atX,projR,aR,dR]
      linear_combination (1-z.1) * he
    intro z hz
    have hz₀ : 0 ≤ z.1 := (h.right.tree.box hz).1
    have hz₁ : z.1 ≤ 1 := (h.right.tree.box hz).2
    have hv := (h.bounds j hj).2
    rcases hz₀.eq_or_lt with eq|lt
    · have ez : z = (0,v.2) := h.right.tree.chain.eq hz h.right.tree.left eq.symm
      subst z
      rcases hv.eq_or_lt with hj'|hj'
      · have ej : j = v := h.chain.eq hj h.last hj'
        subst j
        simp [aR,dR]
      apply Or.inl
      exact mul_pos (sub_pos.mpr (hv.trans_lt hx)) (by simp [aR,hj'])
    · apply Or.inl
      refine mul_pos (sub_pos.mpr (hv.trans_lt hx)) ?_
      unfold aR
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hz₁)) lt
  · intro l
    dsimp only [atX,projR,t]
    field_simp
    ring

end Kup.Rank
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

namespace Rank
variable {J : Finset Pt} {W : Finset Wire} {s B : ℝ} {β : Pt → ℤ}
variable {V : Pt → Finset Wire}
variable {k : ℕ} {c : ℝ → ℤ}

lemma below {p q : Pt} (he : p.1 = q.1) (h : net W q < net W p) : p.2 < q.2 := by
  rcases lt_trichotomy p.2 q.2 with e|e|e
  · exact e
  · exact (h.ne (congrArg _ (Prod.ext he e).symm)).elim
  · have ht := (net_lower W he.symm e).1
    omega

lemma net_join (a : Widen J W s B β V) (p : Pt) :
    net (W ∪ J.biUnion V) p = net W p + net (J.biUnion V) p := by
  simp only [net_sum, sum_union a.disj]

lemma node_bound (a : Widen J W s B β V)
    {j p : Pt} (hj : j ∈ J) (he : p.1 = j.1)
    (hh : (k : ℤ) ≤ |net W j + shift J β j.1| ∧
      |net W j + shift J β j.1| + k ≤ (W.filter (fun l => gap l j = 0)).card) :
    (k : ℤ) ≤ |net (W ∪ J.biUnion V) p| := by
  rw [← a.net_node hj, ← net_join a] at hh
  have hb := card_le_card (filter_subset_filter (fun l => gap l j = 0)
    (subset_union_left (s₁ := W) (s₂ := J.biUnion V)))
  rcases lt_trichotomy p.2 j.2 with hl|hl|hl
  · have hm := (net_lower (W ∪ J.biUnion V) he hl).2
    have := le_abs_self (net (W ∪ J.biUnion V) j)
    have := neg_le_abs (net (W ∪ J.biUnion V) j)
    exact le_trans (by omega) (le_abs_self _)
  · rw [Prod.ext he hl]; exact hh.1
  · have hm := (net_lower (W ∪ J.biUnion V) he.symm hl).1
    have := le_abs_self (net (W ∪ J.biUnion V) j)
    exact le_trans (by omega) (neg_le_abs _)

def Tilt (J : Finset Pt) (W : Finset Wire) (c : ℝ → ℤ) (k : ℕ) (B : ℝ) :=
  ∀ j ∈ J, ∀ l : Wire, B < |l.1| → gap l j = 0 → ∀ x : ℝ, Off J x →
    (0 < l.1*(x-j.1) → net W (x, atX l x) ≤ c x - k) ∧
    (l.1*(x-j.1) < 0 → c x + k ≤ net W (x, atX l x))

lemma off_bound (h : RankCert k J W s c) (hk : 3 ≤ k)
    (a : Widen J W s B β V) (ht : Tilt J W c k B)
    {p : Pt} (ho : Off J p.1) (hc : c p.1 + shift J β p.1 = 0)
    (he : 2 ≤ ((W ∪ J.biUnion V).filter (fun l => gap l p = 0)).card) :
    (k : ℤ) ≤ |net (W ∪ J.biUnion V) p| := by
  have alt {j : Pt} (hj : j ∈ J) {l : Wire} (hl : l ∈ V j) :
      (0 < l.1*(p.1-j.1) ∧ net W (p.1, atX l p.1) ≤ c p.1 - k) ∨
      (l.1*(p.1-j.1) < 0 ∧ c p.1 + k ≤ net W (p.1, atX l p.1)) := by
    obtain ⟨hB,hL,hg⟩ := a.height j hj l hl
    obtain ⟨hr,hs⟩ := ht j hj l hB hg p.1 ho
    have hn := mul_ne_zero (abs_pos.mp ((abs_nonneg s).trans_lt hL))
      (sub_ne_zero.mpr (ho j hj))
    rcases lt_or_gt_of_ne hn with e|e
    · exact Or.inr ⟨e,hs e⟩
    · exact Or.inl ⟨e,hr e⟩
  have cross : (k : ℤ) ≤ |net W p - c p.1| := by
    by_cases hh : ∃ l ∈ J.biUnion V, gap l p = 0
    · obtain ⟨l,hl,hp⟩ := hh
      have e : (p.1,atX l p.1) = p := Prod.ext rfl (sub_eq_zero.mp hp)
      obtain ⟨j,hj,hm⟩ := mem_biUnion.mp hl
      rcases alt hj hm with ⟨_,d⟩|⟨_,d⟩
      · rw [e] at d; exact le_trans (by omega) (neg_le_abs _)
      · rw [e] at d; exact le_trans (by omega) (le_abs_self _)
    · apply h.cross p ho
      refine he.trans (card_le_card ?_)
      intro l hl
      obtain ⟨hl,hp⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨(mem_union.mp hl).resolve_right (fun e => hh ⟨l,e,hp⟩),hp⟩
  rw [net_join a]
  rw [abs_eq_max_neg,le_max_iff] at cross
  rcases cross with hh|hh
  · have hv : shift J β p.1 ≤ net (J.biUnion V) p := by
      rw [net_sum, sum_biUnion a.pairwise]
      apply sum_le_sum
      intro j hj
      rw [← a.amount j hj, mul_sum]
      apply sum_le_sum
      intro l hl
      rw [← sg_mul,mul_comm]
      rcases alt hj hl with ⟨h₁,h₂⟩|⟨h₁,_⟩
      · have hlt : p.2 < atX l p.1 := below (W := W) (q := (p.1,atX l p.1))
          (p := p) rfl (by omega)
        rw [sg_pos h₁,sg_pos (show 0 < gap l p from sub_pos.mpr hlt)]
      · rw [sg_neg h₁]; exact le_sg _
    exact le_trans (by omega) (le_abs_self _)
  · have hv : net (J.biUnion V) p ≤ shift J β p.1 := by
      rw [net_sum, sum_biUnion a.pairwise]
      apply sum_le_sum
      intro j hj
      rw [← a.amount j hj, mul_sum]
      apply sum_le_sum
      intro l hl
      rw [← sg_mul,mul_comm]
      rcases alt hj hl with ⟨h₁,_⟩|⟨h₁,h₂⟩
      · rw [sg_pos h₁]; exact sg_le _
      · have hlt : atX l p.1 < p.2 := below (W := W) (p := (p.1,atX l p.1))
          (q := p) rfl (by omega)
        rw [sg_neg h₁,sg_neg (show gap l p < 0 from sub_neg.mpr hlt)]
    exact le_trans (by omega) (neg_le_abs _)

end Rank

open Rank in
theorem unbalanced {k : ℕ} {J : Finset Pt} {W : Finset Wire} {s : ℝ} {c : ℝ → ℤ}
    (hk : 3 ≤ k) (h : RankCert k J W s c) : ∃ X : Finset Pt, Unbalanced k X := by
  obtain ⟨β,hβ,hc,hn⟩ := shift_exists h
  obtain ⟨B,hB⟩ := h.steep
  obtain ⟨V,a⟩ := widen_exists h.chain W s B β
  refine ⟨W ∪ J.biUnion V, dual (s := s) hk ?_ ?_ ?_⟩
  · rw [sl_sum, sum_union a.disj, ← sl_sum, ← sl_sum, a.slope]
    exact hβ
  · rw [a.no_slope, h.parallel]
  intro p hp
  by_cases ho : Off J p.1
  · exact off_bound h hk a hB ho (hc p.1 ho) hp
  unfold Off at ho
  push Not at ho
  obtain ⟨j,hj,he⟩ := ho
  exact node_bound a hj he (hn j hj)

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical
namespace Rank

variable {W : Finset Wire} {u v p q : Pt} {x y B s : ℝ} {k : ℕ}
variable {J V VL VR : Finset Pt} {E EL ER : Finset Chord}

lemma bracket (h : Panels k W s J V E u v VL VR EL ER) (hx : Off J x) :
    x < u.1 ∨ v.1 < x ∨ ∃ p q, Next J p q ∧ p.1 < x ∧ x < q.1 := by
  rcases lt_or_gt_of_ne (hx u h.first) with hu|hu
  · exact Or.inl hu
  rcases lt_or_gt_of_ne (hx v h.last) with hv|hv
  · let Q := J.filter fun z => x < z.1
    have hh : v ∈ Q := mem_filter.mpr ⟨h.last,hv⟩
    obtain ⟨q,hq,hmin⟩ := Q.exists_min_image Prod.fst ⟨v,hh⟩
    obtain ⟨hq',ht⟩ := mem_filter.mp hq
    obtain ⟨p,hn,_⟩ := step_before h.first hq' (hu.trans ht)
    refine Or.inr (Or.inr ⟨p,q,hn,?_,ht⟩)
    rcases lt_or_gt_of_ne (hx p hn.lm) with hp|hp
    · exact (hn.lt.not_ge (hmin p (mem_filter.mpr ⟨hn.lm,hp⟩))).elim
    exact hp
  · exact Or.inr (Or.inl hv)

structure Placement (W : Finset Wire) (s : ℝ) (J : Finset Pt) (E : Finset Chord)
    (u v : Pt) (EL ER : Finset Chord) (c : ℝ → ℤ) : Prop where
  left : ∀ x, x < u.1 → c x = edgeL W u s EL
  right : ∀ x, v.1 < x → c x = edgeR W v s ER
  segment : ∀ p q, Next J p q → ∀ x, p.1 < x → x < q.1 →
    c x = edgeScore W (inside E p q) p q

lemma placement (h : Panels k W s J V E u v VL VR EL ER) :
    ∃ c, Placement W s J E u v EL ER c := by
  have hh (x : ℝ) : ∃ b : ℤ, (x < u.1 → b = edgeL W u s EL) ∧
      (v.1 < x → b = edgeR W v s ER) ∧
      (∀ p q, Next J p q → p.1 < x → x < q.1 → b = edgeScore W (inside E p q) p q) := by
    by_cases hl : x < u.1
    · refine ⟨edgeL W u s EL, fun _ => rfl,fun hr => ?_,?_⟩
      · exact ((hl.trans h.lt).not_gt hr).elim
      intro p q hn hp _
      exact (hl.not_ge ((h.bounds p hn.lm).1.trans hp.le)).elim
    by_cases hr : v.1 < x
    · refine ⟨edgeR W v s ER,fun he => (hl he).elim, fun _ => rfl,?_⟩
      intro p q hn _ hq
      exact (hr.not_ge (hq.le.trans (h.bounds q hn.rm).2)).elim
    by_cases ho : Off J x
    · obtain ⟨p,q,hn,hp,hq⟩ := ((bracket h ho).resolve_left hl).resolve_left hr
      refine ⟨edgeScore W (inside E p q) p q,fun he => (hl he).elim,fun he => (hr he).elim,?_⟩
      intro p' q' hn' hp' hq'
      have ep : p = p' := h.chain.eq hn.lm hn'.lm (le_antisymm
        ((hn'.none hn.lm).resolve_right (hp.trans hq').not_ge)
        ((hn.none hn'.lm).resolve_right (hp'.trans hq).not_ge))
      have eq : q = q' := h.chain.eq hn.rm hn'.rm (le_antisymm
        ((hn.none hn'.rm).resolve_left (hp.trans hq').not_ge)
        ((hn'.none hn.rm).resolve_left (hp'.trans hq).not_ge))
      rw [ep,eq]
    · refine ⟨0,fun he => (hl he).elim,fun he => (hr he).elim,?_⟩
      intro p q hn hp hq
      exact (ho (fun j hj eq => hn.2.2.2 j hj (hp.trans_eq eq) (eq.symm.trans_lt hq))).elim
  choose c hc using hh
  exact ⟨c,fun x => (hc x).1,fun x => (hc x).2.1,
    fun p q hn x => (hc x).2.2 p q hn⟩

variable {c : ℝ → ℤ}
variable (h : Panels k W s J V E u v VL VR EL ER)
  (hc : Placement W s J E u v EL ER c)
include h hc

lemma flat_eq (hxy : x ≤ y) (he : ∀ j ∈ J, j.1 < x ∨ y < j.1) : c x = c y := by
  have ho : Off J x := fun j hj hh => (he j hj).elim (fun a => a.ne hh.symm)
    (fun a => (hxy.trans_lt a).ne hh)
  rcases bracket h ho with hl|hr|⟨p,q,hn,hp,hq⟩
  · rw [hc.left x hl,hc.left y ((he u h.first).resolve_left hl.not_gt)]
  · rw [hc.right x hr,hc.right y (hr.trans_le hxy)]
  · rw [hc.segment p q hn x hp hq,hc.segment p q hn y (hp.trans_le hxy)
      ((he q hn.rm).resolve_left hq.not_gt)]

lemma cert_valid (hb : Wide W J V VL VR u v B) (ho : Off J x) : Valid k W J B x (c x) := by
  rcases bracket h ho with hl|hr|⟨p,q,hn,hp,hq⟩
  · rw [hc.left x hl]
    exact valid_left h hb hl
  · rw [hc.right x hr]
    exact valid_right h hb hr
  · rw [hc.segment p q hn x hp hq]
    exact valid_mid h hb hn hp hq

omit h hc in
lemma endpoint_l {F : Finset Chord} {m : Wire} (hp : Panel k W p q V (inside F p q))
    (hm : m ∈ rays ((inside F p q).image wire) p) :
    ∃ e ∈ F, e.1 = p ∧ wire e = m := by
  rw [(rays_eq hp).1] at hm
  obtain ⟨e,he,eq⟩ := mem_image.mp hm
  exact ⟨e,(mem_inside.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2,eq⟩

omit h hc in
lemma endpoint_r {F : Finset Chord} {m : Wire} (hp : Panel k W p q V (inside F p q))
    (hm : m ∈ rays ((inside F p q).image wire) q) :
    ∃ e ∈ F, e.2 = q ∧ wire e = m := by
  rw [(rays_eq hp).2] at hm
  obtain ⟨e,he,eq⟩ := mem_image.mp hm
  exact ⟨e,(mem_inside.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2,eq⟩

lemma joined {j : Pt} (hj : j ∈ J) (a : Alone J j x y) :
    2*k ≤ (rays W j).card ∧
    2*(k : ℤ) ≤ |c x + c y - 2*net W j| ∧ Even (c x - c y) ∧
    |c x + c y - 2*net W j| + 2*(k : ℤ) ≤ 2*((rays W j).card : ℤ) := by
  obtain ⟨hj₁,hj₂⟩ := h.bounds j hj
  have hp {p : Pt} (hn : Next J p j) : p.1 < x :=
    (a.avoid hn.lm (fun e => hn.lt.ne (congrArg Prod.fst e))).resolve_right
      (hn.lt.trans a.gt).not_gt
  have hq {q : Pt} (hn : Next J j q) : y < q.1 :=
    (a.avoid hn.rm (fun e => hn.lt.ne (congrArg Prod.fst e.symm))).resolve_left
      (a.lt.trans hn.lt).not_gt
  rcases hj₁.eq_or_lt with hj'|hu
  · have e : j = u := h.chain.eq hj h.first hj'.symm
    subst j
    obtain ⟨q,hn,_⟩ := step_after h.first h.last h.lt
    rw [hc.left x a.lt,hc.segment u q hn y a.gt (hq hn)]
    apply join (start_face h) (face_left (h.middle u q hn))
    right
    intro l hl r hr
    obtain ⟨e,he,ho,rfl⟩ := endpoint_l (h.middle u q hn) hl
    obtain ⟨hr,hp'⟩ := mem_filter.mp hr
    obtain ⟨hm,hg⟩ := mem_rays.mp hr
    exact h.left_join r hm hp' hg e he ho
  obtain ⟨p,hn,_⟩ := step_before h.first hj hu
  rw [hc.segment p j hn x (hp hn) a.lt]
  rcases hj₂.eq_or_lt with hj'|hv
  · have e : j = v := h.chain.eq hj h.last hj'
    subst j
    rw [hc.right y a.gt]
    apply join (face_right (h.middle p v hn)) (end_face h)
    right
    intro r hr l hl
    obtain ⟨e,he,ho,rfl⟩ := endpoint_r (h.middle p v hn) hl
    obtain ⟨hr,hp'⟩ := mem_filter.mp hr
    obtain ⟨hm,hg⟩ := mem_rays.mp hr
    exact h.right_join r hm hp' hg e he ho
  obtain ⟨q,hn',_⟩ := step_after hj h.last hv
  rw [hc.segment j q hn' y a.gt (hq hn')]
  apply join (face_right (h.middle p j hn)) (face_left (h.middle j q hn'))
  rcases h.join j hj hu hv with hs|hs
  · left
    intro l hl r hr
    obtain ⟨e,he,ho,rfl⟩ := endpoint_r (h.middle p j hn) hl
    obtain ⟨f,hf,hf',rfl⟩ := endpoint_l (h.middle j q hn') hr
    exact hs e he f hf ho hf'
  · right
    intro r hr l hl
    obtain ⟨e,he,ho,rfl⟩ := endpoint_r (h.middle p j hn) hl
    obtain ⟨f,hf,hf',rfl⟩ := endpoint_l (h.middle j q hn') hr
    exact hs e he f hf ho hf'

lemma cert : RankCert k J W s c := by
  obtain ⟨B,hb⟩ := wide_exists W J V VL VR u v
  refine ⟨⟨u,h.first⟩,h.chain,h.parallel,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun z hz => (hc.left z (hz u h.first)).trans (left_value h)
  · exact fun z hz => (hc.right z (hz v h.last)).trans (right_value h)
  · exact fun _ _ => flat_eq h hc
  · intro j hj
    obtain ⟨_,_,a⟩ := isolated h.chain hj
    exact (joined h hc hj a).1
  · exact fun _ hj _ _ hl hr ho => (joined h hc hj ⟨hl,hr,ho⟩).2
  · exact fun p hp => (cert_valid h hc hb hp).cross p.2
  · exact ⟨B,fun j hj l hl he z hz => (cert_valid h hc hb hz).steep j hj l hl he⟩

end Rank

theorem panels_unbalanced {k : ℕ} {W : Finset Wire} {s : ℝ} {J V : Finset Pt}
    {E : Finset Chord} {u v : Pt} {VL VR : Finset Pt} {EL ER : Finset Chord}
    (hk : 3 ≤ k) (h : Panels k W s J V E u v VL VR EL ER) :
    ∃ X : Finset Pt, Unbalanced k X := by
  obtain ⟨c,hc⟩ := Rank.placement h
  exact unbalanced hk (Rank.cert h hc)

end Kup
end
