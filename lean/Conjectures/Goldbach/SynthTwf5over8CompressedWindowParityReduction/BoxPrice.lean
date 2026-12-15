import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.BoxCover

section

/-! Converting the two rational rates on a subinterval back to the
formulae for loss of level and for switching. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open scoped Classical
namespace Compressed.Price.Box
variable {S J : Finset ℕ} {n i s t j k x y l u d : ℕ} {a b c r Q : ℝ} {f : Bool}

lemma real_sub_le (i j : ℕ) : (i:ℝ)-j ≤ ((i-j:ℕ):ℝ) := by
  rcases le_total i j with h|h
  · exact (sub_nonpos.mpr (by exact_mod_cast h)).trans (Nat.cast_nonneg _)
  · exact (Nat.cast_sub h).symm.le

lemma full_scale (h : axis x+axis y+l < 5996064) :
    ((5996064-axis x-axis y-l : ℕ):ℝ) =
      9600000*full (coord x) (coord y) (point l) := by
  rw [Nat.cast_sub (by omega : l ≤ 5996064-axis x-axis y),
    Nat.cast_sub (by omega : axis y ≤ 5996064-axis x),
    Nat.cast_sub (by omega : axis x ≤ 5996064)]
  unfold full coord point
  norm_num
  ring

lemma short_scale (h : axis x+2*axis y+3*u < 9596640) :
    ((9596640-axis x-2*axis y-3*u : ℕ):ℝ) =
      9600000*short (coord x) (coord y) (point u) := by
  rw [Nat.cast_sub (by omega : 3*u ≤ 9596640-axis x-2*axis y),
    Nat.cast_sub (by omega : 2*axis y ≤ 9596640-axis x),
    Nat.cast_sub (by omega : axis x ≤ 9596640)]
  unfold short coord point
  push_cast
  ring

lemma full_positive (h : axis x+axis y+l < 5996064) :
    0 < full (coord x) (coord y) (point l) := by
  have hp : 0 < 5996064-axis x-axis y-l := by omega
  have hn : (0:ℝ) < ((5996064-axis x-axis y-l:ℕ):ℝ) := by exact_mod_cast hp
  rw [full_scale h] at hn
  linarith

lemma short_positive (h : axis x+2*axis y+3*u < 9596640) :
    0 < short (coord x) (coord y) (point u) := by
  have hp : 0 < 9596640-axis x-2*axis y-3*u := by omega
  have hn : (0:ℝ) < ((9596640-axis x-2*axis y-3*u:ℕ):ℝ) := by exact_mod_cast hp
  rw [short_scale h] at hn
  linarith

lemma rate_nn (f : Bool) (x y l u : ℕ) : 0 ≤ rate f x y l u := by
  unfold rate
  positivity

namespace Tile
variable (p : Tile x y l u)
include p

lemma flip :
    flipCost (coord x) (coord y) (point l) ≤ rate true x y l u := by
  refine max_le (rate_nn ..) ?_
  have hn : 3862 * (9600000 * full (coord x) (coord y) (point l)) - 4180*l ≤
      (numer true x y l u : ℝ) := by
    have h := real_sub_le (3862*(5996064-axis x-axis y-l)) (4180*l)
    rw [Nat.cast_mul,Nat.cast_mul,full_scale p.base] at h
    simpa only [numer,ite_true,Nat.cast_ofNat] using h
  have hd : (denom true x y l u:ℝ) =
      l * (9600000 * full (coord x) (coord y) (point l)) := by
    simp only [denom,ite_true,Nat.cast_mul,full_scale p.base]
  have hh := full_positive p.base
  have hl : (0:ℝ) < l := by exact_mod_cast (zero_lt_one.trans p.pos)
  rw [rate,hd,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 9600000))
  generalize full (coord x) (coord y) (point l) = R at *
  unfold point
  field_simp
  ring

lemma trim :
    trimCost (coord (x+1)) (coord (y+1)) (point u) ≤ rate false x y l u := by
  refine max_le (rate_nn ..) ?_
  have hn : 4196 * (9600000*(coord (y+1)+2*point u-0.37506)) ≤
      (numer false x y l u : ℝ) := by
    simp only [numer,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (real_sub_le _ _)) (by norm_num)
    unfold coord point
    push_cast
    ring
  have hd : (denom false x y l u:ℝ) =
      (9600000 * full (coord (x+1)) (coord (y+1)) (point u)) *
      (9600000 * short (coord (x+1)) (coord (y+1)) (point u)) := by
    simp only [denom,Bool.false_eq_true,ite_false,Nat.cast_mul,full_scale p.edge.1,
      short_scale p.edge.2]
  rw [rate,hd]
  have hh := full_positive p.edge.1
  have hu := short_positive p.edge.2
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 9600000)) (by positivity))
  field_simp
  ring

end Tile
end Compressed.Price.Box

end
end

section

/-! For one inner interval the shortening loss increases with the
three coordinates, while the switching loss decreases with them. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open scoped Classical
namespace Compressed.Price.Box
variable {S J : Finset ℕ} {n i s t j k x y l u d : ℕ} {a b c r Q : ℝ} {f : Bool}

namespace Tile
variable (p : Tile x y l u)
include p

lemma flip_le (hx : slot x a) (hy : slot y b) (hc : cover l u c) (h : Triangle a b c) :
    flipCost a b c ≤ rate true x y l u := by
  have hl : 0 < point l := by
    have hp := p.pos
    unfold point
    positivity
  refine le_trans ?_ p.flip
  unfold flipCost
  refine max_le_max le_rfl (sub_le_sub ?_ ?_)
  · exact div_le_div_of_nonneg_left (by norm_num) hl hc.1
  · apply div_le_div_of_nonneg_left (by norm_num) h.fp
    unfold full
    linarith only [slot_left hx,slot_left hy,hc.1]

lemma trim_le (hx : slot x a) (hy : slot y b) (hc : cover l u c)
    (h : Triangle a b c) (hf : 0.37506 < b+2*c) :
    trimCost a b c ≤ rate false x y l u := by
  have hu := hc.2
  have hs := short_positive p.edge.2
  have ht := full_positive p.edge.1
  have h₁ : full (coord (x+1)) (coord (y+1)) (point u) ≤ full a b c := by
    unfold full
    linarith only [hu,slot_right hx,slot_right hy]
  have h₂ : short (coord (x+1)) (coord (y+1)) (point u) ≤ short a b c := by
    unfold short
    linarith only [hu,slot_right hx,slot_right hy]
  refine le_trans ?_ p.trim
  unfold trimCost
  refine max_le_max le_rfl (le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show b+2*c-0.37506 ≤ coord (y+1)+2*point u-0.37506 by
      linarith only [hu,slot_right hy]) (by norm_num : (0:ℝ) ≤ 4.196)) (mul_pos ht hs).le))
  · exact div_le_div_of_nonneg_left (by linarith only [hf]) (mul_pos ht hs)
      (mul_le_mul h₁ h₂ hs.le h.fp.le)

lemma charge_le (hx : slot x a) (hy : slot y b) (hc : cover l u c)
    (h : Triangle a b c) (hf : 0 < part f a b c) :
    mass x * mass y * amount l u * part f a b c ≤ realCost (invoice f x y l u) := by
  have hv := part_active hf
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg
    (mul_nonneg (mass_pos p.x₀).le (mass_pos p.y₀).le) (amount_pos p.pos p.asc).le)) (p.round f)
  rw [part,ite_eq_left hv]
  cases f
  · have hv' : b+2*c ≤ allowance a ∧ 0.37506 < b+2*c := hv
    simpa only [Bool.false_eq_true,ite_false] using p.trim_le hx hy hc h hv'.2
  · simpa only [ite_true] using p.flip_le hx hy hc h

end Tile

lemma third_part (hn : Precise n) (hs : s ∈ outer n) (ht : t ∈ middle n s)
    (p : Pair x y) (hx : slot x (top n s)) (hy : slot y (top n t)) (f : Bool) :
    mass x * mass y *
        (∑ i ∈ inner n t, wt n i * part f (top n s) (top n t) (top n i)) ≤
      realCost (innerSum f x y) := by
  have hp := mul_nonneg (mass_pos p.x₀).le (mass_pos p.y₀).le
  have hw (i) (hi : i ∈ inner n t) := (wt_pos bottom_pos (edge_bottom n) hi).le
  rw [innerSum]
  split
  next ho =>
    rw [tally_eq,cost_sum]
    refine group hn hp _ (divPt f x y) (fun j => divPt f x y (j+1)) _ hw ?_ ?_
    · intro j hj
      have t₀ := p.divisions ho hj
      exact ⟨t₀.pos,t₀.asc,cost_nn _⟩
    · intro i hi hf
      have h := triangle hs ht hi
      obtain ⟨j,hj,hc⟩ := p.choose hx hy h (part_active hf)
      exact ⟨j,hj,hc,(p.divisions ho hj).charge_le hx hy hc h hf⟩
  next ho =>
    refine le_trans (mul_nonpos_of_nonneg_of_nonpos hp (sum_nonpos ?_)) (cost_nn _)
    intro i hi
    refine mul_nonpos_of_nonneg_of_nonpos (hw i hi) (le_of_not_gt fun h => ?_)
    exact ho (p.ordered hx hy (triangle hs ht hi) (part_active h))

lemma third_le (hn : Precise n) (hs : s ∈ outer n) (ht : t ∈ middle n s)
    (p : Pair x y) (hx : slot x (top n s)) (hy : slot y (top n t)) :
    mass x * mass y * thirdFee n s t ≤ realCost (column x y) := by
  rw [column,ite_eq_left p.order,ite_eq_left p.room,cost_add]
  simp only [thirdFee,split_cost,mul_add,sum_add_distrib]
  exact add_le_add (third_part hn hs ht p hx hy false) (third_part hn hs ht p hx hy true)

end Compressed.Price.Box

end
end
