import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Regular
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Switching
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Approx

section

/-! Conditions propagated with a node of the Buchstab decomposition. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open WuChen.Ideal (plus minus plus_small minus_first)
open scoped Classical
namespace Compressed.Price
open Compressed.Switch (Marked cost)
variable {g : Grid} {m n j k i d : ℕ} {xs : List ℕ} {R z l ε δ C E K : ℝ}
  {f : Mode} {F : ℕ → ℝ}

structure Node (n : ℕ) (xs : List ℕ) (R z : ℝ) : Prop where
  marks : Marked n xs
  hz : Edge n z
  low : bottom ≤ z
  up : z ≤ 0.21
  sep : ∀ i ∈ xs, z ≤ bot n i
  space : bottom ≤ R
  room : R ≤ 0.583
  budget : cost n xs + R ≤ 0.62459
  can : Can id (xs.map (top n)) R

lemma charge_next (n i : ℕ) (xs : List ℕ) :
    cost n (xs++[i]) = cost n xs + top n i := by simp [cost]

namespace Node
variable (p : Node n xs R z) {T : ℝ}

include p

lemma rp : 0 < R := bottom_pos.trans_le p.space
lemma cap : R ≤ 1 := p.room.trans (by norm_num)

lemma extend (hbot : bottom ≤ bot n i) (ht : top n i ≤ z) : Marked n (xs++[i]) := by
  have hn : i ∉ xs := fun h => (bot_lt n i).not_ge (ht.trans (p.sep i h))
  refine ⟨?_,?_,?_,?_⟩
  · simp [List.nodup_append,p.marks.hn]
    exact fun a ha he => hn (he ▸ ha)
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact p.marks.hx _ h
    · obtain rfl := List.mem_singleton.mp h
      exact hbot
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact p.marks.ht _ h
    · obtain rfl := List.mem_singleton.mp h
      exact ht.trans (p.up.trans (by norm_num))
  · obtain ⟨j,hj,hb⟩ := p.marks.mid
    exact ⟨j,List.mem_append_left _ hj,hb⟩

lemma next (hi : 0 < i) (hbot : bottom ≤ bot n i) (ht : top n i ≤ z)
    (ht₁ : bottom ≤ T) (ht₂ : T ≤ R - top n i)
    (hc : Can id ((xs.map (top n))++[top n i]) T) :
    Node n (xs++[i]) T (bot n i) := by
  have he := (bot_lt n i).le.trans ht
  refine ⟨p.extend hbot ht,edge_bot hi,hbot,he.trans p.up,?_,ht₁,?_,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact he.trans (p.sep a h)
    · obtain rfl := List.mem_singleton.mp h
      exact le_rfl
  · linarith only [p.room,ht₂,top_nonneg n i]
  · rw [charge_next]
    linarith only [p.budget,ht₂]
  · simpa only [List.map_append,List.map_singleton] using hc

lemma follow (hi : 0 < i) (hbot : bottom ≤ bot n i) (ht : top n i ≤ z)
    (ht₁ : bottom ≤ T) (ht₂ : T ≤ R - top n i)
    (hc : 2.75 * top n i ≤ R) (ht₃ : T ≤ 2*R - 4*top n i) :
    Node n (xs++[i]) T (bot n i) :=
  p.next hi hbot ht ht₁ ht₂ (p.can.append (top_nonneg n i) hc ht₂ ht₃)

lemma leaf (hn : Precise n) (hb : 1/100000 ≤ l) (hl : l ≤ bottom)
    (hr : 2*l ≤ R) : Leaf n xs R l :=
  ⟨hn.fine,⟨p.budget,Or.inr ⟨hl,p.can⟩⟩,p.marks.hn,
    fun i hi => hl.trans (p.marks.hx _ hi),p.marks.one,hb,hl.trans (by norm_num [bottom]),hr,p.room⟩

lemma at_bottom (hn : Precise n) (hr : 2*bottom ≤ R) : Leaf n xs R bottom :=
  p.leaf hn (by norm_num [bottom]) le_rfl hr

lemma small (hn : Precise n) (hr : R ≤ 3*bottom) :
    Bound n xs true z 0 (plus R z) := by
  let u := min bottom (R/2)
  have hu : 1/100000 ≤ u := by
    have hh := p.space
    unfold u
    apply le_min (by norm_num [bottom])
    unfold bottom at hh
    linarith
  have h₂ : 2*u ≤ R := by linarith only [show u ≤ R/2 from min_le_right bottom (R/2)]
  have h₃ : R ≤ 3*u := by
    unfold u
    rcases le_total bottom (R/2) with h|h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      linarith only [p.rp]
  have h := (p.leaf hn hu (min_le_left _ _) h₂).up.smaller
    ((min_le_left bottom (R/2)).trans p.low)
  rw [plus_small h₃] at h
  rwa [plus_small (show R ≤ 3*z by linarith only [p.low,hr])]

end Node
end Compressed.Price

end
end

section

/-! A step of the signed recursion. We retain optional extra costs at
each child and a separate adjustment at the initial cutoff. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open WuChen.Ideal (plus minus plus_small minus_first)
open scoped Classical
namespace Compressed.Price
open Compressed.Switch (Marked cost)
variable {g : Grid} {m n j k i d : ℕ} {xs : List ℕ} {R z l ε δ C E K : ℝ}
  {f : Mode} {F : ℕ → ℝ}

def plusCharge (g : Grid) (f : Mode) (j : ℕ) (R z : ℝ) :=
  plus R z + 4/R * charge g f j

def minusCharge (g : Grid) (f : Mode) (j : ℕ) (R z : ℝ) :=
  minus R z + 4/R * charge g f j

def plusTerm (g : Grid) (m : ℕ) (f : Mode) (n : ℕ) (R : ℝ) (i : ℕ) :=
  plus (R-top n i) (bot n i) + excessCost g m f n R i

def minusTerm (g : Grid) (m : ℕ) (f : Mode) (n : ℕ) (R : ℝ) (i : ℕ) :=
  minus (R-top n i) (bot n i) + excessCost g m f n R i

structure Fit (n : ℕ) (ε : ℝ) : Prop where
  pos : 0 < ε
  thin : Precise n
  up : ∀ R z : ℝ, 3*bottom ≤ R → R ≤ 1 → bottom ≤ z → z ≤ 1 →
    plus R bottom + (∑ i ∈ cells n bottom (min z (R/3)), wt n i *
      minus (R - top n i) (bot n i)) ≤ plus R z + ε
  down : ∀ R z l : ℝ, Edge n l → bottom ≤ l → 2*z ≤ R → R ≤ 1 → l ≤ z → z ≤ 1 →
    minus R l + (∑ i ∈ cells n l z, wt n i *
      plus (R - top n i) (bot n i)) ≤ minus R z + ε

lemma fit (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, Fit n ε := by
  filter_upwards [precise,Approx.plus_step_grid he,Approx.minus_step_grid he] with n hn h₁ h₂
  refine ⟨he,hn,?_,?_⟩
  · intro R z ha hb hc hd
    linarith only [(abs_le.mp (h₁ R z ha hb hc hd)).2]
  · intro R z l hl h₀ ha hb hc hd
    linarith only [(abs_le.mp (h₂ R z l hl h₀ ha hb hc hd)).2]

lemma lower_cell (hn : Precise n) (hl : Edge n l) (h₀ : bottom ≤ l)
    (hR : 2*z ≤ R) (h₁ : R ≤ 1) (hj : level g j ≤ R/z) (hi : i ∈ cells n l z) :
    Cell n i R ∧ level g j ≤ R / top n i := by
  obtain ⟨_,_,ht,hu⟩ := mem_cells.mp hi
  have hp := (bottom_pos.trans_le h₀).trans ht
  have hr : 0 < R := by linarith
  exact ⟨⟨hn,h₀.trans (bot_ge hl hi),hr,h₁⟩,hj.trans (div_le_div_of_nonneg_left hr.le hp hu)⟩

lemma upper_cell (hn : Precise n) (h₁ : R ≤ 1) (hj : level g j ≤ max 3 (R/z))
    (hi : i ∈ cells n bottom (min z (R/3))) :
    Cell n i R ∧ level g j ≤ R / top n i := by
  obtain ⟨_,_,ht,hu⟩ := mem_cells.mp hi
  obtain ⟨ht',hu'⟩ := le_min_iff.mp hu
  have hp := bottom_pos.trans ht
  have hr : 0 < R := by linarith
  exact ⟨⟨hn,bot_ge (edge_bottom n) hi,hr,h₁⟩,hj.trans (max_le
    ((le_div_iff₀ hp).mpr (by linarith)) (div_le_div_of_nonneg_left hr.le hp ht'))⟩

lemma Fit.lower (hn : Fit n ε) (hg : Sound g m)
    (hx : ∀ i ∈ xs, bottom ≤ bot n i) (hl : Edge n l) (hz : Edge n z)
    (h₀ : bottom ≤ l) (h₁ : l ≤ z) (h₂ : z ≤ 0.21) (hR : 2*z ≤ R) (hr : R ≤ 1)
    (hj : j ≤ m) (hj' : level g j ≤ R/z) (hc : 0 ≤ C)
    (hp : Bound n xs false l 0 (minus R l + E))
    (hs : ∀ i ∈ cells n l z, Bound n (xs++[i]) true (bot n i) C
      (plusTerm g m f n R i + F i + ε)) :
    Bound n xs false z (20000*C+1) (minusCharge g f j R z + E +
      (∑ i ∈ cells n l z, wt n i * F i) + 20001*ε) := by
  have hzu : z ≤ WuChen.a := h₂.trans (by norm_num [WuChen.a])
  have h1 := hzu.trans a_one.le
  have hR' : 0 < R := by linarith only [hR,h₀,h₁,bottom_pos]
  have hh (i) (hi : i ∈ cells n l z) := lower_cell hn.thin hl h₀ hR hr hj' hi
  have hgrid := weighted_charge hg f hj hR' (fun i hi => (hh i hi).1) (fun i hi => (hh i hi).2)
  have hcap := mul_le_mul_of_nonneg_right (Approx.grid_weight_cap hl h₀ h₁ h1) hn.pos.le
  rw [show 1/bottom = 20000 by norm_num [bottom]] at hcap
  refine (from_lower hl hz h₀ h₁ hzu hc hp hs).relax hx (by linarith) ?_
  simp only [plusTerm,minusCharge,mul_add,sum_add_distrib,← sum_mul]
  linarith only [hgrid,hcap,hn.down R z l hl h₀ hR hr h₁ h1]

lemma Fit.upper (hn : Fit n ε) (hg : Sound g m)
    (hx : ∀ i ∈ xs, bottom ≤ bot n i) (h₀ : bottom ≤ z) (h₁ : z ≤ 0.21)
    (hR : 3*bottom ≤ R) (hr : R ≤ 1) (hj : j ≤ m)
    (hj' : level g j ≤ max 3 (R/z)) (hc : 0 ≤ C)
    (hp : Bound n xs true bottom 0 (plus R bottom))
    (hs : ∀ i ∈ cells n bottom (min z (R/3)), Bound n (xs++[i]) false (bot n i) C
      (minusTerm g m f n R i + F i + ε)) :
    Bound n xs true z (20000*C+1) (plusCharge g f j R z +
      (∑ i ∈ cells n bottom (min z (R/3)), wt n i * F i) + 20001*ε) := by
  have hzu : z ≤ WuChen.a := h₁.trans (by norm_num [WuChen.a])
  have h1 := hzu.trans a_one.le
  have hR' : 0 < R := by linarith only [hR,bottom_pos]
  have hh (i) (hi : i ∈ cells n bottom (min z (R/3))) := upper_cell hn.thin hr hj' hi
  have hgrid := weighted_charge hg f hj hR' (fun i hi => (hh i hi).1) (fun i hi => (hh i hi).2)
  have hcap := mul_le_mul_of_nonneg_right (Approx.grid_weight_cap (edge_bottom n) le_rfl
    (le_min h₀ (by linarith : bottom ≤ R/3)) ((min_le_left _ _).trans h1)) hn.pos.le
  rw [show 1/bottom = 20000 by norm_num [bottom]] at hcap
  refine (from_upper ((min_le_left z (R/3)).trans hzu) (min_le_left _ _) h₀ hc hp hs).relax
    hx le_rfl ?_
  simp only [minusTerm,plusCharge,mul_add,sum_add_distrib,← sum_mul]
  linarith only [hgrid,hcap,hn.up R z hR hr h₀ h1]

end Compressed.Price

end
end

section

/-! Transition bounds for arbitrary depth, including the two possible
shortenings of the level after a lower node. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open WuChen.Ideal (plus minus plus_small minus_first)
open scoped Classical
namespace Compressed.Price
open Compressed.Switch (Marked cost)
variable {g : Grid} {m n j k i d : ℕ} {xs : List ℕ} {R z l ε δ C E K : ℝ}
  {f : Mode} {F : ℕ → ℝ}

lemma Located.back_lt {s : ℕ} (h : Located g k n i R) (hk : k ∈ Ico s m) :
    (g k).back ≤ m := h.row.back.trans (mem_Ico.mp hk).2.le

lemma Located.debit (h : Located g (which g m n R i) n i R)
    (ht : 3*top n i ≤ R) (hf : f = .laterUpper ∨ f = .first)
    (hx : ∀ j ∈ xs, bottom ≤ bot n j) (hc : 0 ≤ C) (he : 0 ≤ E)
    (hb : Bound n xs false (bot n i) C
      (minusCharge g (nextMode f) (g (which g m n R i)).back (R-top n i) (bot n i) + E)) :
    Bound n xs false (bot n i) C (minusTerm g m f n R i + E) := by
  have ha : min 0 (minusCharge g (nextMode f) (g (which g m n R i)).back
      (R-top n i) (bot n i)) ≤ minusTerm g m f n R i := h.upper ht hf
  rcases le_total 0 (minusCharge g (nextMode f) (g (which g m n R i)).back
      (R-top n i) (bot n i)) with hz|hz
  · rw [min_eq_left hz] at ha
    exact (Bound.empty n xs (bot n i)).relax hx hc (add_nonneg ha he)
  · rw [min_eq_right hz] at ha
    exact hb.relax hx le_rfl (add_le_add_left ha E)

lemma Located.credit (h : Located g (which g m n R i) n i R)
    (hf : f = .second ∨ f = .initial ∨ f = .laterLower ∧ 3*top n i ≤ R)
    (hx : ∀ j ∈ xs, bottom ≤ bot n j)
    (hb : Bound n xs true (bot n i) C
      (plusCharge g (nextMode f) (g (which g m n R i)).back (R-top n i) (bot n i) + E)) :
    Bound n xs true (bot n i) C (plusTerm g m f n R i + E) := by
  exact hb.relax hx le_rfl (add_le_add_left (add_le_add_right (h.regular hf) _) _)

structure Later (g : Grid) (m n d : ℕ) (C ε : ℝ) : Prop where
  down : ∀ {xs R z j}, Node n xs R z → R ≤ (d:ℝ)*bottom → 2*z ≤ R →
    j ≤ m → level g j ≤ R/z →
    Bound n xs false z C (minusCharge g .laterLower j R z + ε)
  up : ∀ {xs R z j}, Node n xs R z → R ≤ (d:ℝ)*bottom →
    j ≤ m → level g j ≤ max 3 (R/z) →
    Bound n xs true z C (plusCharge g .laterUpper j R z + ε)

lemma drops {T : ℝ} (hd : R ≤ ((d+1:ℕ):ℝ)*bottom) (hb : bottom ≤ bot n i)
    (ht : T ≤ R-top n i) : T ≤ (d:ℝ)*bottom := by
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hd
  linarith only [hd,hb,ht,bot_lt n i]

lemma Later.to_lower (q : Later g m n d C ε) (hg : Sound g m) (hn : Fit n ε)
    (hc : 0 ≤ C) (p : Node n xs R z) (hd : R ≤ ((d+1:ℕ):ℝ)*bottom)
    (hj : j ≤ m) (hv : level g j ≤ max 3 (R/z))
    (hi : i ∈ cells n bottom (min z (R/3))) :
    Bound n (xs++[i]) false (bot n i) C (minusTerm g m .laterUpper n R i + ε) := by
  obtain ⟨hh,hl⟩ := upper_cell hn.thin p.cap hv hi
  obtain ⟨hk,h⟩ := hh.locate hg hj hl
  obtain ⟨hi',_,_,hu⟩ := mem_cells.mp hi
  obtain ⟨ht,hr⟩ := le_min_iff.mp hu
  have ht₃ : 3*top n i ≤ R := by linarith
  have ht₂ : 2*bot n i ≤ R-top n i := by linarith only [ht₃,bot_lt n i]
  have p' := p.follow hi' hh.low ht (show bottom ≤ R-top n i by
    linarith only [ht₂,hh.low,hh.bp]) le_rfl (by linarith [hh.tp]) (by linarith)
  exact h.debit ht₃ (.inl rfl) p'.marks.hx hc hn.pos.le
    (q.down p' (drops hd hh.low le_rfl) ht₂ (h.back_lt hk) (h.child_index ht₃))

lemma Node.flip (p : Node n xs R z) (hb : bottom ≤ bot n i)
    (ht : top n i ≤ z) (hl : 2*top n i ≤ R) :
    Bound n (xs++[i]) true (bot n i) 0 (3.861/bot n i) := by
  apply (p.extend hb ht).switch hb
  rw [charge_next]
  linarith only [p.budget,hl,bot_lt n i,ht,p.up]

lemma Later.to_upper (q : Later g m n d C ε) (hg : Sound g m) (hn : Fit n ε)
    (hc : 0 ≤ C) (p : Node n xs R z) (hd : R ≤ ((d+1:ℕ):ℝ)*bottom)
    (hR : 2*z ≤ R) (hj : j ≤ m) (hv : level g j ≤ R/z)
    (hi : i ∈ cells n bottom z) :
    Bound n (xs++[i]) true (bot n i) C (plusTerm g m .laterLower n R i + ε) := by
  obtain ⟨hh,hl⟩ := lower_cell hn.thin (edge_bottom n) le_rfl hR p.cap hv hi
  obtain ⟨hk,h⟩ := hh.locate hg hj hl
  obtain ⟨hi',_,_,ht⟩ := mem_cells.mp hi
  have hp := hh.low.trans (bot_lt n i).le
  rcases lt_or_ge R (2.75*top n i) with hu|hu
  · exact (p.flip hh.low ht h.lower).relax (p.extend hh.low ht).hx hc
      (le_add_of_le_of_nonneg (h.switched hu) hn.pos.le)
  rcases lt_or_ge R (3*top n i) with hv'|hv'
  · have p' := p.follow hi' hh.low ht (show bottom ≤ 2*R-4*top n i by
      linarith only [hp,hu,hh.tp]) (by linarith) hu le_rfl
    have hb := q.up p' (drops hd hh.low (by linarith)) (Nat.zero_le m)
      (by rw [hg.zero]; exact le_max_of_le_left (by norm_num))
    exact hb.relax p'.marks.hx le_rfl (add_le_add_left (h.trimmed hv' hu) ε)
  · have p' := p.follow hi' hh.low ht (show bottom ≤ R-top n i by
      linarith only [hp,h.lower]) le_rfl hu (by linarith)
    exact h.credit (.inr (.inr ⟨rfl,hv'⟩)) p'.marks.hx
      (q.up p' (drops hd hh.low le_rfl) (h.back_lt hk) (h.child_upper hg))

end Compressed.Price

end
end

section

/-! The total number of non-tiny factors is bounded uniformly in the
mesh.  We can therefore choose the mesh approximation after the depth. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open WuChen.Ideal (plus minus plus_small minus_first)
open scoped Classical
namespace Compressed.Price
open Compressed.Switch (Marked cost)
variable {g : Grid} {m n j k i d : ℕ} {xs : List ℕ} {R z l ε δ C E K : ℝ}
  {f : Mode} {F : ℕ → ℝ}

lemma advance_depth (hg : Sound g m) (q : Later g m n d C ε)
    (hc : 0 ≤ C) (hn : Fit n ε) : Later g m n (d+1) (20000*C+1) (20001*ε) := by
  constructor
  · intro xs R z j p hd hr hj hv
    have hs := (p.at_bottom hn.thin (by linarith [p.low])).down
    have hb := hn.lower (f := .laterLower) (E := 0) (F := fun _ => 0)
      hg p.marks.hx (edge_bottom n) p.hz le_rfl p.low p.up hr p.cap hj hv hc
      (by simpa only [add_zero] using hs)
      (fun i hi => by simpa only [add_zero] using q.to_upper hg hn hc p hd hr hj hv hi)
    simpa only [mul_zero,sum_const_zero,add_zero] using hb
  · intro xs R z j p hd hj hv
    rcases le_total R (3*bottom) with hr|hr
    · refine (p.small hn.thin hr).relax p.marks.hx (by positivity) ?_
      exact le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (mul_nonneg (div_nonneg (by norm_num) p.rp.le)
          (charge_nn _ _ _))) (mul_nonneg (by norm_num) hn.pos.le)
    have hs := (p.at_bottom hn.thin (by linarith [bottom_pos])).up
    have hb := hn.upper (f := .laterUpper) (F := fun _ => 0)
      hg p.marks.hx p.low p.up hr p.cap hj hv hc hs
      (fun i hi => by simpa only [add_zero] using q.to_lower hg hn hc p hd hj hv hi)
    simpa only [mul_zero,sum_const_zero,add_zero] using hb

theorem uniform (hg : Sound g m) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Later g m n d C ε := by
  induction d with
  | zero =>
    refine ⟨0,le_rfl,fun ε _ => Eventually.of_forall fun n => ⟨?_,?_⟩⟩
    · intro xs R z j p hd
      exact False.elim (p.rp.not_ge (by simpa using hd))
    · intro xs R z j p hd
      exact False.elim (p.rp.not_ge (by simpa using hd))
  | succ d ih =>
    obtain ⟨C,hc,h⟩ := ih
    refine ⟨20000*C+1,by positivity,?_⟩
    intro ε he
    have hp : 0 < ε/20001 := by positivity
    filter_upwards [fit hp,h _ hp] with n hn q
    simpa only [show 20001*(ε/20001) = ε by ring] using advance_depth hg q hc hn

end Compressed.Price

end
end
