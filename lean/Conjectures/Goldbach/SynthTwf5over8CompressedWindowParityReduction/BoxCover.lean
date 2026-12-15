import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.TreeCost
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Numbers

section

/-! Bounding sums on the fine prime mesh by overlapping closed
intervals on a coarser mesh. The one-unit enlargement pays for the
lower endpoint of every possible fine cell. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open scoped Classical
namespace Compressed.Price.Box
variable {S J : Finset ℕ} {n i s t j k x y l u d : ℕ} {a b c r Q : ℝ} {f : Bool}

def point (d : ℕ) : ℝ := (d:ℝ)/9600000

def cover (l u : ℕ) (a : ℝ) : Prop := point l ≤ a ∧ a ≤ point u

def amount (l u : ℕ) := ((u:ℝ)-l+1)/((l:ℝ)-1)

lemma amount_pos (hl : 1 < l) (hu : l ≤ u) : 0 < amount l u := by
  have h₁ : (1:ℝ) < l := by exact_mod_cast hl
  have h₂ : (l:ℝ) ≤ u := by exact_mod_cast hu
  exact div_pos (by linarith) (by linarith)

lemma sum_cover (hn : Precise n) (hl : 1 < l) (hu : l ≤ u)
    (hs : ∀ i ∈ S, cover l u (top n i)) :
    ∑ i ∈ S, wt n i ≤ amount l u := by
  let lo := point l-1/9600000
  have hp : 0 < lo := by
    unfold lo point
    linarith only [show (1:ℝ) < l by exact_mod_cast hl]
  have h₁ : lo ≤ point u := by
    unfold lo point
    linarith only [show (l:ℝ) ≤ u by exact_mod_cast hu]
  have hh (i) (hi : i ∈ S) : lo ≤ bot n i := by
    unfold bot lo
    have h : step n ≤ 1/9600000 := le_trans hn (by norm_num)
    linarith only [h,(hs _ hi).1]
  calc
    _ ≤ ∑ i ∈ S, (top n i - bot n i)/lo := by
      refine sum_le_sum fun i hi => ?_
      have hb := hh i hi
      refine (wt_le (hp.trans_le hb)).trans ?_
      rw [show top n i-bot n i = step n by unfold bot; ring]
      exact div_le_div_of_nonneg_left (step_pos n).le hp hb
    _ ≤ (point u-lo)/lo := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right
        (lengths (bot n) (top n) h₁
          (fun i hi => ⟨hh i hi,(bot_lt n i).le,(hs i hi).2⟩)
          (fun _ _ _ _ hik => top_gap hik)) hp.le
    _ = amount l u := by
      rw [show point u-lo = ((u:ℝ)-l+1)/9600000 by unfold lo point; ring,
        show lo = ((l:ℝ)-1)/9600000 by unfold lo point; ring,amount]
      exact div_div_div_cancel_right₀ (by norm_num : (9600000:ℝ) ≠ 0) _ _

lemma group (hn : Precise n) (hq : 0 ≤ Q) (F : ℕ → ℝ) (lo hi : ℕ → ℕ) (W : ℕ → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ wt n i) (hj : ∀ j ∈ J, 1 < lo j ∧ lo j ≤ hi j ∧ 0 ≤ W j)
    (hc : ∀ i ∈ S, 0 < F i → ∃ j ∈ J,
      cover (lo j) (hi j) (top n i) ∧ Q * amount (lo j) (hi j) * F i ≤ W j) :
    Q * (∑ i ∈ S, wt n i * F i) ≤ ∑ j ∈ J, W j := by
  let A j := amount (lo j) (hi j)
  let G i j := if cover (lo j) (hi j) (top n i) then wt n i * (W j/A j) else 0
  have ha (j) (h : j ∈ J) : 0 < A j := amount_pos (hj j h).1 (hj j h).2.1
  have hgn (i) (hi' : i ∈ S) (j) (hj' : j ∈ J) : 0 ≤ G i j :=
    ite_nonneg (mul_nonneg (hw i hi') (div_nonneg (hj _ hj').2.2 (ha j hj').le)) le_rfl
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ J, G i j := by
      refine sum_le_sum fun i hi' => ?_
      rw [mul_left_comm]
      rcases le_or_gt (F i) 0 with h|h
      · exact (mul_nonpos_of_nonneg_of_nonpos (hw i hi')
          (mul_nonpos_of_nonneg_of_nonpos hq h)).trans (sum_nonneg (hgn i hi'))
      obtain ⟨j,hj',ht,hz⟩ := hc i hi' h
      refine le_trans ?_ (single_le_sum (hgn i hi') hj')
      rw [show G i j = wt n i * (W j/A j) by simp only [G,ite_eq_left ht]]
      apply mul_le_mul_of_nonneg_left _ (hw i hi')
      rw [le_div_iff₀ (ha j hj'),mul_right_comm]
      exact hz
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun j hj' => ?_
      simp only [G,← sum_filter,← sum_mul]
      have h₀ := hj j hj'
      have hs := sum_cover (S := S.filter (fun i => cover (lo j) (hi j) (top n i)))
        hn h₀.1 h₀.2.1 (fun i hi' => (mem_filter.mp hi').2)
      exact (mul_le_mul_of_nonneg_right hs
        (div_nonneg h₀.2.2 (ha _ hj').le)).trans_eq (mul_div_cancel₀ _ (ha _ hj').ne')

end Compressed.Price.Box

end
end

section

/-! Projection onto the two outer coordinates of the integer sum. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open scoped Classical
namespace Compressed.Price.Box
variable {S J : Finset ℕ} {n i s t j k x y l u d : ℕ} {a b c r Q : ℝ} {f : Bool}

def coord (x : ℕ) := point (axis x)
def slot (x : ℕ) (a : ℝ) := cover (axis x) (axis (x+1)) a
def mass (x : ℕ) := amount (axis x) (axis (x+1))

lemma coord_eq (x : ℕ) : coord x = (x:ℝ)/1000 := by
  unfold coord point axis
  push_cast
  ring

lemma slot_left (h : slot x a) : coord x ≤ a := h.1
lemma slot_right (h : slot x a) : a ≤ coord (x+1) := h.2

lemma axis_size (hx : 120 ≤ x) : 1 < axis x ∧ axis x ≤ axis (x+1) := by
  unfold axis
  omega

lemma mass_pos (hx : 120 ≤ x) : 0 < mass x :=
  amount_pos (axis_size hx).1 (axis_size hx).2

lemma interval (v : ℕ → ℕ) (l u : ℕ) (h : l < u)
    (hl : point (v l) ≤ a) (hu : a ≤ point (v u)) :
    ∃ j ∈ Ico l u, cover (v j) (v (j+1)) a := by
  induction u with
  | zero => omega
  | succ u ih =>
    rcases le_or_gt (point (v u)) a with hv|hv
    · exact ⟨u,mem_Ico.mpr ⟨by omega,by omega⟩,hv,hu⟩
    have he : l ≠ u := by rintro rfl; exact hv.not_ge hl
    obtain ⟨i,hi,h₀⟩ := ih (by omega) hv.le
    exact ⟨i,mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans (Nat.lt_succ_self u)⟩,h₀⟩

lemma xslot (ha : 0.12 ≤ a) (ha' : a ≤ 0.21) : ∃ x ∈ Ico 120 210, slot x a :=
  interval axis 120 210 (by decide)
    (by change coord 120 ≤ _; norm_num [coord_eq]; linarith only [ha])
    (by change _ ≤ coord 210; norm_num [coord_eq]; linarith only [ha'])

lemma yslot (hb : 0.12 ≤ b) (hb' : b ≤ 0.1561475) : ∃ y ∈ Ico 120 157, slot y b :=
  interval axis 120 157 (by decide)
    (by change coord 120 ≤ _; norm_num [coord_eq]; linarith only [hb])
    (by change _ ≤ coord 157; norm_num [coord_eq]; linarith only [hb'])

structure Pair (x y : ℕ) : Prop where
  x₀ : 120 ≤ x
  x₁ : x < 210
  y₀ : 120 ≤ y
  y₁ : y < 157
  order : y ≤ x
  room : x+3*y ≤ 624

lemma pair_of_mem (hs : s ∈ outer n) (ht : t ∈ middle n s)
    (hx : x ∈ Ico 120 210) (hy : y ∈ Ico 120 157)
    (hsa : slot x (top n s)) (htb : slot y (top n t)) : Pair x y := by
  refine ⟨(mem_Ico.mp hx).1,(mem_Ico.mp hx).2,(mem_Ico.mp hy).1,(mem_Ico.mp hy).2,?_,?_⟩
  · have hh : coord y < coord (x+1) :=
      (slot_left htb).trans_lt (((le_min_iff.mp (mem_cells.mp ht).2.2.2).1.trans_lt
        (bot_lt n s)).trans_le (slot_right hsa))
    rw [coord_eq,coord_eq,div_lt_div_iff_of_pos_right (by norm_num)] at hh
    exact Nat.le_of_lt_succ (by exact_mod_cast hh)
  · have hh : coord x+3*coord y ≤ 0.62459 := by
      linarith only [slot_left hsa,slot_left htb,(middle_constraints hs ht).2.2]
    rw [coord_eq,coord_eq] at hh
    have ht' : (x:ℝ) + 3*y < 625 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast ht')

end Compressed.Price.Box

end
end

section

/-! Exact endpoint formulae for the two variable inner bands. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open scoped Classical
namespace Compressed.Price.Box
variable {S J : Finset ℕ} {n i s t j k x y l u d : ℕ} {a b c r Q : ℝ} {f : Bool}

def Active (f : Bool) (a b c : ℝ) :=
  if f then allowance a < b+2*c else b+2*c ≤ allowance a ∧ 0.37506 < b+2*c

def part (f : Bool) (a b c : ℝ) :=
  if Active f a b c then (if f then flipCost a b c else trimCost a b c) else 0

lemma split_cost (a b c : ℝ) : extra a b c = part false a b c + part true a b c := by
  by_cases h : allowance a < b+2*c
  · simp [extra,h,part,Active,h.not_ge]
  · simp [extra,h,part,Active,le_of_not_gt h]

lemma part_active (h : 0 < part f a b c) : Active f a b c := by
  by_contra hn
  simp [part,hn] at h

lemma point_mono : Monotone point := fun _ _ h =>
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

lemma point_le : point l ≤ point u ↔ l ≤ u := by
  rw [point,point,div_le_div_iff_of_pos_right (by norm_num),Nat.cast_le]

lemma point_min (l u : ℕ) : point (8*min l u) = min (point (8*l)) (point (8*u)) := by
  rcases le_total l u with h|h
  · rw [min_eq_left h,min_eq_left (point_mono (Nat.mul_le_mul_left _ h))]
  · rw [min_eq_right h,min_eq_right (point_mono (Nat.mul_le_mul_left _ h))]

lemma barrier_eq (hx : x ≤ 210) (hy : y ≤ 157) :
    point (8*barrier x y) = (allowance (coord x)-coord y)/2 := by
  rw [barrier,point_min,coord_eq,coord_eq,allowance]
  unfold point
  rw [Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega : 200*y ≤ 99965-100*x),
    Nat.cast_sub (by omega : 100*x ≤ 99965),
    Nat.cast_mul (α:=ℝ) 8 (6*_),
    Nat.cast_mul (α:=ℝ) 6 _,
    Nat.cast_sub (by omega : 100*y ≤ 99430-300*x),
    Nat.cast_sub (by omega : 300*x ≤ 99430)]
  push_cast
  rcases le_total ((0.99965-(x:ℝ)/1000)/2) (0.9943-3*((x:ℝ)/1000)) with h|h
  · rw [min_eq_left h,min_eq_left (by linarith)]
    ring
  · rw [min_eq_right h,min_eq_right (by linarith)]
    ring

lemma Pair.cap_eq (p : Pair x y) :
    point (8*cap x y) = min (coord (y+1)) ((0.62459-coord x)/3) := by
  have h := p.x₁
  rw [cap,point_min,coord_eq,coord_eq]
  unfold point
  push_cast [Nat.cast_sub (by omega : 100*x ≤ 62459)]
  congr 1 <;> ring

lemma Pair.low_eq (p : Pair x y) :
    point (8*low false x y) = (0.37506 - coord (y+1))/2 := by
  have h := p.y₁
  simp only [low,Bool.false_eq_true,ite_false,coord_eq,point]
  push_cast [Nat.cast_sub (by omega : 100*(y+1) ≤ 37506)]
  ring

lemma Pair.band (p : Pair x y) (hx : slot x a) (hy : slot y b) (h : Triangle a b c)
    (hf : Active f a b c) :
    point (8*low f x y) ≤ c ∧ c ≤ point (8*high f x y) := by
  have hu : c ≤ point (8*cap x y) := by
    rw [p.cap_eq]
    exact le_min (h.cb.trans (slot_right hy))
      (by linarith only [h.room,h.cb,slot_left hx])
  cases f with
  | false =>
    change b+2*c ≤ allowance a ∧ 0.37506 < b+2*c at hf
    rw [p.low_eq]
    change _ ∧ c ≤ point (8*min (cap x y) (barrier x y))
    rw [point_min,barrier_eq p.x₁.le p.y₁.le]
    exact ⟨by linarith only [hf.2,slot_right hy],le_min hu
      (by linarith only [hf.1,slot_left hy,allowance_anti (slot_left hx)])⟩
  | true =>
    change allowance a < b+2*c at hf
    simp only [low,high,ite_true]
    rw [barrier_eq (x:=x+1) (y:=y+1) p.x₁ p.y₁]
    exact ⟨by linarith only [hf,slot_right hy,allowance_anti (slot_right hx)],hu⟩

lemma Pair.ordered (p : Pair x y) (hx : slot x a) (hy : slot y b) (h : Triangle a b c)
    (hf : Active f a b c) : low f x y ≤ high f x y := by
  obtain ⟨hh,hh'⟩ := p.band hx hy h hf
  have := point_le.mp (hh.trans hh')
  omega

lemma Pair.choose (p : Pair x y) (hx : slot x a) (hy : slot y b) (h : Triangle a b c)
    (hf : Active f a b c) :
    ∃ j ∈ range 8, cover (divPt f x y j) (divPt f x y (j+1)) c := by
  obtain ⟨hh,hh'⟩ := p.band hx hy h hf
  rw [← Nat.Ico_zero_eq_range]
  apply interval (divPt f x y) 0 8 (by decide)
  · simpa [divPt] using hh
  · simpa [divPt] using hh'

end Compressed.Price.Box

end
end

section

/-! Positivity of the integer denominators on each of the
subintervals that enters the sum. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open scoped Classical
namespace Compressed.Price.Box
variable {S J : Finset ℕ} {n i s t j k x y l u d : ℕ} {a b c r Q : ℝ} {f : Bool}

structure Tile (x y l u : ℕ) : Prop extends Pair x y where
  pos : 1 < l
  asc : l ≤ u
  endpt : u ≤ axis (y+1)

lemma Pair.divisions (p : Pair x y) (ho : low f x y ≤ high f x y)
    (hj : j ∈ range 8) :
    Tile x y (divPt f x y j) (divPt f x y (j+1)) := by
  have h₁ := p.x₁
  have h₂ := p.y₁
  have h₃ : 1 < 8*low f x y := by
    cases f <;> simp only [low,barrier,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have h₄ : 8*high f x y ≤ axis (y+1) := by
    cases f <;> simp only [high,cap,axis,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have hm (k) (hk : k ≤ 8) : divPt f x y k =
      8*low f x y+k*(high f x y-low f x y) := by
    unfold divPt
    rw [show 8*low f x y = (8-k)*low f x y+k*low f x y by
      rw [← add_mul,Nat.sub_add_cancel hk],add_assoc,← mul_add,Nat.add_sub_of_le ho]
  have hj' := mem_range.mp hj
  refine ⟨p,?_,?_,?_⟩
  · rw [hm j hj'.le]
    exact lt_of_lt_of_le h₃ (Nat.le_add_right ..)
  · rw [hm j hj'.le,hm (j+1) hj']
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
  · rw [hm (j+1) hj']
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj') _)
      (by rwa [← mul_add,Nat.add_sub_of_le ho])

namespace Tile
variable (p : Tile x y l u)
include p

lemma edge : axis (x+1)+axis (y+1)+u < 5996064 ∧
    axis (x+1)+2*axis (y+1)+3*u < 9596640 := by
  have ha := p.x₁
  have hb := p.y₁
  have hu := p.endpt
  unfold axis at *
  omega

lemma base : axis x+axis y+l < 5996064 := by
  have h := p.edge.1
  have hh := p.asc
  unfold axis at *
  omega

lemma valid (f : Bool) : 0 < denom f x y l u := by
  have h := p.base
  have h₁ := p.edge.1
  have h₂ := p.edge.2
  cases f <;> simp only [denom,Bool.false_eq_true,ite_false,ite_true]
  · exact Nat.mul_pos (by omega : 0 < 5996064-axis (x+1)-axis (y+1)-u)
      (by omega : 0 < 9596640-axis (x+1)-2*axis (y+1)-3*u)
  · exact Nat.mul_pos (by linarith [p.pos] : 0 < l) (by omega : 0 < 5996064-axis x-axis y-l)

end Tile
end Compressed.Price.Box

end
end

section

/-! Exact soundness of the rounding to units of one trillionth. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open scoped Classical
namespace Compressed.Price.Box
variable {S J : Finset ℕ} {n i s t j k x y l u d : ℕ} {a b c r Q : ℝ} {f : Bool}

def realCost (v : ℕ) : ℝ := (v:ℝ)/1000000000000

lemma cost_nn (v : ℕ) : 0 ≤ realCost v := by unfold realCost; positivity

lemma cost_add (v w : ℕ) : realCost (v+w) = realCost v + realCost w := by
  rw [realCost,realCost,realCost,Nat.cast_add,add_div]

lemma cost_sum (v : ℕ → ℕ) (S : Finset ℕ) :
    realCost (∑ j ∈ S, v j) = ∑ j ∈ S, realCost (v j) := by
  simp only [realCost,Nat.cast_sum,sum_div]

def rate (f : Bool) (x y l u : ℕ) : ℝ :=
  9600000*(numer f x y l u:ℝ)/(1000*(denom f x y l u:ℝ))

lemma ceiling (A B : ℕ) (h : 0 < B) :
    (A:ℝ)/B ≤ ((1+A/B:ℕ):ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast h : (0:ℝ) < B)]
  have hh : A < (1+A/B)*B := (Nat.div_lt_iff_lt_mul h).mp (by omega)
  exact_mod_cast hh.le

lemma mass_eq (x : ℕ) : mass x = 9601/((axis x:ℝ)-1) := by
  unfold mass amount
  rw [show axis (x+1) = axis x+9600 by unfold axis; ring]
  push_cast
  ring

lemma Tile.round (p : Tile x y l u) (f : Bool) :
    mass x * mass y * amount l u * rate f x y l u ≤ realCost (invoice f x y l u) := by
  have ha := (axis_size p.x₀).1
  have hb := (axis_size p.y₀).1
  have hc := p.pos
  have hp : 0 < 1000*(axis x-1)*(axis y-1)*(l-1)*denom f x y l u :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
      (by omega)) (by omega)) (p.valid f)
  rw [realCost,invoice,le_div_iff₀ (by norm_num)]
  refine le_trans (le_of_eq ?_) (ceiling _ _ hp)
  rw [mass_eq,mass_eq,amount,rate]
  push_cast [Nat.cast_sub p.asc,Nat.cast_sub ha.le,Nat.cast_sub hb.le,Nat.cast_sub hc.le]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Compressed.Price.Box

end
end
