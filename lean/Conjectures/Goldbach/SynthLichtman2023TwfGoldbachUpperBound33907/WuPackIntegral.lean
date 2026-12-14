import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPackPrice

/- Integration of the fourth-step cover. -/

noncomputable section
namespace WuChen.Pack.Grid

open MeasureTheory Set
open scoped ENNReal

variable {p r l L c : ℕ} {x y z : ℝ} {b : Region}

def atom (b : Region) (p r l L c : ℕ) : Majorant :=
  prism (2*val (inner b p r l L)/(angleDen (sLo r l L) l c * val l))
    (val l) (val L)
    (val (ordinate (sLo r l L) l c)) (val (upperY (sHi p l))/2)
    (3+val p) (3+val r) WuChen.D

theorem atom_meas (b : Region) (p r l L c : ℕ) : Meas (atom b p r l L c) :=
  prism_meas ..

theorem atom_lower (h : Cover p r l L x y z) (a : Input x y z)
    (hc : 0 < c) (hx : x ≤ val c) (b : Region) :
    ENNReal.ofReal (2*val (inner b p r l L)/(x*y*z^2)) ≤ atom b p r l L c x y z := by
  have he := denominator_pos h.toBox hc
  have hz := a.pos
  have hl := h.toBox.lpos
  unfold atom prism
  rw [ite_eq_left ⟨⟨h.low,h.top⟩,h.y_window a hx,h.x_window a⟩]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_mul_eq_div_div]
  apply div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (val_nonneg _))
    (mul_pos (mul_pos he hl) hz)
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (h.xy_floor a hx) h.low hl.le (he.le.trans (h.xy_floor a hx))) hz.le

theorem atom_upper (h : Box p r l L) (hc : 0 < c) (b : Region) :
    tri (atom b p r l L c) ≤ ENNReal.ofReal
      (4*(val r-val p)*(val L-val l)*val (angle (sLo r l L) (sHi p l) l c)*
        val (inner b p r l L)/val l) := by
  let q := val (inner b p r l L)
  let g := angleDen (sLo r l L) l c
  have hg : 0 < g := denominator_pos h hc
  have hq : 0 ≤ q := val_nonneg _
  have hl := h.lpos
  have hm : 0 ≤ 2*q/(g*val l) := by positivity
  have hp : 0 ≤ val r-val p := sub_nonneg.mpr (val_le.mpr h.pr)
  have hz : 0 ≤ val L-val l := sub_nonneg.mpr (val_le.mpr h.zz)
  unfold atom
  rw [prism_mass hm hl,add_sub_add_left_eq_sub]
  let W := val (width (sLo r l L) (sHi p l) l c)
  let F := val (angle (sLo r l L) (sHi p l) l c)
  have hw : 0 ≤ W := val_nonneg _
  apply le_trans (mul_le_mul_left (mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (width_estimate (sLo r l L) (sHi p l) l c)) _) _)
  rw [← ENNReal.ofReal_mul (mul_nonneg hm hp),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hm hp) (div_nonneg hw (by norm_num : (0:ℝ) ≤ 2)))]
  apply ENNReal.ofReal_le_ofReal
  change (2*q/(g*val l)*(val r-val p)*(W/2))*(val L-val l) ≤
    4*(val r-val p)*(val L-val l)*F*q/val l
  have hb : W ≤ 4*g*F := angle_estimate h hc
  have hm' := mul_le_mul_of_nonneg_right hb (mul_nonneg hp (mul_nonneg hz hq))
  field_simp
  linarith only [hm']

def pair (b : Region) (p r l L : ℕ) : Majorant :=
  fun x y z => atom b p r l L A x y z + atom b p r l L B x y z

theorem pair_meas (b : Region) (p r l L : ℕ) : Meas (pair b p r l L) := by
  exact (show Meas (atom b p r l L A) from atom_meas ..).add
    (show Meas (atom b p r l L B) from atom_meas ..)

theorem pair_lower (h : Cover p r l L x y z) (a : Input x y z) (b : Region) :
    ENNReal.ofReal (firstWeight x * 4 * val (inner b p r l L)/(x*y*z^2)) ≤
      pair b p r l L x y z := by
  have hA : x ≤ val A := a.xa.trans (by norm_num [WuChen.a,A,val])
  have h₁ := atom_lower h a (show 0 < A by decide) hA b
  unfold firstWeight pair
  split
  · rename_i hx
    have hB : x ≤ val B := hx.trans (by norm_num [WuChen.b,B,val])
    have h₂ := atom_lower h a (show 0 < B by decide) hB b
    refine le_trans ?_ (add_le_add h₁ h₂)
    apply le_trans _ ENNReal.ofReal_add_le
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  apply le_trans _ (le_add_of_le_of_nonneg h₁ (zero_le))
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem pair_upper (h : Box p r l L) (b : Region) :
    tri (pair b p r l L) ≤ ENNReal.ofReal ((bill b p r l L : ℝ)/T) := by
  have hA := atom_upper h (show 0 < A by decide) b
  have hB := atom_upper h (show 0 < B by decide) b
  have hp : 0 ≤ val r-val p := sub_nonneg.mpr (val_le.mpr h.pr)
  have hz : 0 ≤ val L-val l := sub_nonneg.mpr (val_le.mpr h.zz)
  have hl := h.lpos
  unfold pair
  rw [tri_add (atom_meas ..) (atom_meas ..)]
  apply le_trans (add_le_add hA hB)
  have hg (c : ℕ) : 0 ≤ 4*(val r-val p)*(val L-val l)*val (angle (sLo r l L)
      (sHi p l) l c)*val (inner b p r l L)/val l := by
    have hf := val_nonneg (angle (sLo r l L) (sHi p l) l c)
    have hq := val_nonneg (inner b p r l L)
    positivity
  rw [← ENNReal.ofReal_add (hg A) (hg B)]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (bill_estimate h b)
  unfold both
  rw [val_add]
  exact le_of_eq (by ring)


theorem scaled_sum (f : ℕ → ℕ) (n : ℕ) :
    ENNReal.ofReal ((aggregate f n : ℝ)/T) =
      ∑ i ∈ Finset.range n, ENNReal.ofReal ((f i:ℝ)/T) := by
  rw [aggregate_eq,Nat.cast_sum,Finset.sum_div,ENNReal.ofReal_sum_of_nonneg]
  exact fun i _ => by positivity

def display (b : Region) (i j : ℕ) : Majorant :=
  let p := edge b i
  let r := edge b (i+1)
  pair b p r (line b p r j) (line b p r (j+1))

def gallery (b : Region) : Majorant :=
  fun x y z => ∑ i ∈ Finset.range (rows b), ∑ j ∈ Finset.range (cols b), display b i j x y z

theorem display_meas (b : Region) (i j : ℕ) : Meas (display b i j) :=
  pair_meas ..

theorem gallery_meas (b : Region) : Meas (gallery b) :=
  meas_sum (fun i _ => meas_sum (fun j _ => display_meas b i j))

theorem gallery_upper (b : Region) :
    tri (gallery b) ≤ ENNReal.ofReal ((total b : ℝ)/T) := by
  have hrow (i : ℕ) (_ : i ∈ Finset.range (rows b)) :
      Meas (fun x y z => ∑ j ∈ Finset.range (cols b), display b i j x y z) :=
    meas_sum (fun j _ => display_meas b i j)
  unfold gallery total
  rw [tri_sum hrow,scaled_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hdis (j : ℕ) (_ : j ∈ Finset.range (cols b)) := display_meas b i j
  unfold row
  dsimp only
  rw [tri_sum hdis,scaled_sum]
  exact Finset.sum_le_sum fun j hj =>
    pair_upper (cell_valid (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)) b

theorem pair_le_gallery {i j : ℕ} (hi : i < rows b) (hj : j < cols b) (x y z : ℝ) :
    display b i j x y z ≤ gallery b x y z := by
  unfold gallery
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr hi))
  exact Finset.single_le_sum (f := fun j => display b i j x y z)
    (fun _ _ => zero_le) (Finset.mem_range.mpr hj)

end WuChen.Pack.Grid
end

/- Uniform bounds for the integral in the fourth variable.
   Each member of a cover is used throughout that integral. -/

noncomputable section
namespace WuChen.Pack.Grid
open MeasureTheory Set
open scoped ENNReal

variable {p r l L j k : ℕ} {b : Region} {x y z t : ℝ}

theorem val_sum (f : ℕ → ℕ) (n : ℕ) :
    val (aggregate f n) = ∑ i ∈ Finset.range n, val (f i) := by
  induction n with
  | zero => simp [aggregate,val]
  | succ n ih => rw [aggregate,val_add,ih,Finset.sum_range_succ]

theorem weight_nonneg (x : ℝ) : 0 ≤ firstWeight x := by
  unfold firstWeight
  split <;> norm_num

def factor (x y z : ℝ) : ℝ := firstWeight x * 4/(x*y*z^2)

theorem Input.factor_nonneg (a : Input x y z) : 0 ≤ factor x y z := by
  have hz := a.pos
  have hy := hz.trans_le a.zy
  have hx := hy.trans_le a.yx
  have hw := weight_nonneg x
  unfold factor
  positivity

def partCost (b : Region) (x y z t : ℝ) : ℝ :=
  match b with
  | .high => highCost x y z t
  | .low => lowCost x y z t
  | .cut => 0

def part (b : Region) (x y z t : ℝ) : ℝ :=
  firstWeight x * partCost b x y z t / (x*y*z*t)

theorem part_zero (hn : ¬ Hit b x y z t) : part b x y z t = 0 := by
  cases b <;> simp only [Hit] at hn <;>
    simp only [part,partCost,highCost,lowCost,ite_eq_right hn,mul_zero,zero_div]

theorem part_price (h : Cover p r l L x y z) (a : Input x y z) (ht : 0 < t)
    (hh : Hit b x y z t) (hj : val j ≤ hCoord z t) :
    part b x y z t ≤ factor x y z * val (fee b p L j) / t := by
  have hy := a.pos.trans_le a.zy
  have hx := hy.trans_le a.yx
  have hz := a.pos
  have hb : partCost b x y z t ≤ 4*val (fee b p L j)/z := by
    cases b with
    | high =>
      simp only [Hit] at hh
      simp only [partCost,highCost,ite_eq_left hh]
      exact high_price h a hj rfl
    | low =>
      simp only [Hit] at hh
      simp only [partCost,lowCost,ite_eq_left hh]
      exact low_price h a hj rfl
    | cut =>
      exact div_nonneg (mul_nonneg (by norm_num) (val_nonneg _)) hz.le
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (weight_nonneg x))
    (show 0 ≤ x*y*z*t by positivity))
  unfold factor
  exact le_of_eq (by simp only [div_mul_eq_div_div,sq]; ring)

def slab (b : Region) (p L j k : ℕ) (x y z : ℝ) : ℝ → ℝ≥0∞ :=
  (Icc (z*(1-val k)) (z*(1-val j))).indicator
    fun _ => ENNReal.ofReal (factor x y z * val (fee b p L j)/(z*(1-val k)))

theorem slab_meas (b : Region) (p L j k : ℕ) (x y z : ℝ) :
    Measurable (slab b p L j k x y z) :=
  measurable_const.indicator measurableSet_Icc

theorem one_sub_pos_of_small (hk : k ≤ 2000000) : 0 < 1-val k :=
  sub_pos.mpr ((val_le.mpr hk).trans_lt (by norm_num [val]))

theorem slab_lower (h : Cover p r l L x y z) (a : Input x y z) (ht : 0 < t)
    (hh : Hit b x y z t) (hj : val j ≤ hCoord z t)
    (htk : hCoord z t ≤ val k) (hk : k ≤ 2000000) :
    ENNReal.ofReal (part b x y z t) ≤ slab b p L j k x y z t := by
  have hi : t ∈ Icc (z*(1-val k)) (z*(1-val j)) := by
    constructor
    · linarith only [a.hz t,mul_le_mul_of_nonneg_right htk a.pos.le]
    · linarith only [a.hz t,mul_le_mul_of_nonneg_right hj a.pos.le]
  rw [slab,indicator_of_mem hi]
  exact ENNReal.ofReal_le_ofReal ((part_price h a ht hh hj).trans
    (div_le_div_of_nonneg_left (mul_nonneg a.factor_nonneg (val_nonneg _))
      (mul_pos a.pos (one_sub_pos_of_small hk)) hi.1))

theorem slab_upper (a : Input x y z) (b : Region) (p L : ℕ)
    (hj : j ≤ k) (hk : k ≤ 2000000) :
    (∫⁻ t, slab b p L j k x y z t) ≤
      ENNReal.ofReal (factor x y z * val (panel b p L j k)) := by
  have hz := a.pos
  have hu := one_sub_pos_of_small hk
  have hq := a.factor_nonneg
  have hc := val_nonneg (fee b p L j)
  rw [slab,lintegral_indicator_const measurableSet_Icc,Real.volume_Icc,
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hq hc) (mul_pos hz hu).le)]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (mul_le_mul_of_nonneg_left (panel_estimate b p L hj hk) hq)
  exact le_of_eq (by field_simp; ring)

def panes (b : Region) (p l L : ℕ) (x y z : ℝ) : ℝ → ℝ≥0∞ :=
  let H := cap b p l L
  fun t => ∑ i ∈ Finset.range 16, slab b p L (H*i/16) (H*(i+1)/16) x y z t

theorem panes_meas (b : Region) (p l L : ℕ) (x y z : ℝ) :
    Measurable (panes b p l L x y z) :=
  Finset.measurable_fun_sum _ (fun _ _ => slab_meas ..)

theorem panes_lower (h : Cover p r l L x y z) (a : Input x y z) (hne : b ≠ .cut)
    (ht : 0 < t) (hle : t ≤ z) :
    ENNReal.ofReal (part b x y z t) ≤ panes b p l L x y z t := by
  by_cases hh : Hit b x y z t
  · let H := cap b p l L
    have h₀ : val (H*0/16) ≤ hCoord z t := by
      rw [Nat.mul_zero,Nat.zero_div,show val 0 = 0 by norm_num [val],hCoord]
      exact div_nonneg (sub_nonneg.mpr hle) a.pos.le
    have h₁ : hCoord z t ≤ val (H*16/16) := by
      rw [Nat.mul_div_cancel _ (by decide : (0:ℕ)<16)]
      exact h.h_cap a hh hne hle
    obtain ⟨i,hi,hl,hu⟩ := locate (by decide : (0:ℕ)<16)
      (fun i => val (H*i/16)) h₀ h₁
    have hk : H*(i+1)/16 ≤ 2000000 := by
      apply le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left H (show i+1 ≤ 16 from hi)))
      rw [Nat.mul_div_cancel _ (by decide : (0:ℕ)<16)]
      exact cap_small b p l L
    unfold panes
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr hi))
    exact slab_lower h a ht hh hl hu hk
  rw [part_zero hh,ENNReal.ofReal_zero]
  exact zero_le

theorem panes_upper (a : Input x y z) (p r l L : ℕ) (hne : b ≠ .cut) :
    (∫⁻ t, panes b p l L x y z t) ≤
      ENNReal.ofReal (factor x y z * val (inner b p r l L)) := by
  let H := cap b p l L
  have hi : inner b p r l L =
      aggregate (fun i => panel b p L (H*i/16) (H*(i+1)/16)) 16 := by
    cases b with
    | high | low => rfl
    | cut => exact False.elim (hne rfl)
  have hm (i : ℕ) (_ : i ∈ Finset.range 16) :=
    slab_meas b p L (H*i/16) (H*(i+1)/16) x y z
  unfold panes
  rw [lintegral_finsetSum _ hm,hi,val_sum,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_le_sum (fun i hi => ?_)
    have hk : H*(i+1)/16 ≤ 2000000 := by
      have hh : i+1 ≤ 16 := Finset.mem_range.mp hi
      apply le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left H hh))
      rw [Nat.mul_div_cancel _ (by decide : (0:ℕ)<16)]
      exact cap_small b p l L
    exact slab_upper a b p L (Nat.div_le_div_right (Nat.mul_le_mul_left H (Nat.le_succ i))) hk
  exact fun i hi => mul_nonneg a.factor_nonneg (val_nonneg _)

end WuChen.Pack.Grid
end

/- The simultaneous bound for the two local correction integrals. -/

noncomputable section
namespace WuChen.Pack.Grid

open MeasureTheory Set
open scoped ENNReal

variable {x y z : ℝ} {b : Region}

theorem slice_bound (a : Input x y z) (hne : b ≠ .cut) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∫⁻ t, g t) ≤ gallery b x y z ∧
      ∀ t ∈ Icc (8/10000 : ℝ) z, ENNReal.ofReal (part b x y z t) ≤ g t := by
  by_cases hn : ∃ t ≤ z, Hit b x y z t
  · obtain ⟨t,ht,hh⟩ := hn
    obtain ⟨i,hi,j,hj,h⟩ := a.locate ht hh
    let p := edge b i
    let r := edge b (i+1)
    let l := line b p r j
    let L := line b p r (j+1)
    refine ⟨panes b p l L x y z, panes_meas ..,?_,?_⟩
    · apply le_trans (panes_upper a p r l L hne)
      apply le_trans _ (pair_le_gallery hi hj x y z)
      apply le_trans _ (pair_lower h a b)
      rw [factor,div_mul_eq_mul_div]
    exact fun t ht => panes_lower h a hne (lt_of_lt_of_le (by norm_num) ht.1) ht.2
  refine ⟨fun _ => 0,measurable_const,?_,?_⟩
  · rw [lintegral_zero]
    exact zero_le
  intro t ht
  rw [part_zero (fun hh => hn ⟨t,ht.2,hh⟩),ENNReal.ofReal_zero]

theorem upper_four (a : Input x y z) :
    ENNReal.ofReal (∫ t in Icc (8/10000 : ℝ) z, kernel_four x y z t) ≤
      gallery .high x y z + gallery .low x y z := by
  obtain ⟨g,hg,h₁,hg'⟩ := slice_bound a (b := .high) (by decide)
  obtain ⟨f,_,h₂,hf'⟩ := slice_bound a (b := .low) (by decide)
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← lintegral_add_left hg]
  apply real_le_mass
  intro t ht
  have he : kernel_four x y z t = part .high x y z t + part .low x y z t := by
    simp only [kernel_four,cost_four,part,partCost,mul_add,add_div]
  rw [he]
  exact ENNReal.ofReal_add_le.trans (add_le_add (hg' t ht) (hf' t ht))

theorem upper_three (a : Input x y z) :
    ENNReal.ofReal (kernel_three x y z) ≤ gallery .cut x y z := by
  by_cases hh : Hit .cut x y z z
  · obtain ⟨i,hi,j,hj,h⟩ := a.locate le_rfl hh
    apply le_trans _ (pair_le_gallery hi hj x y z)
    apply le_trans _ (pair_lower h a .cut)
    apply ENNReal.ofReal_le_ofReal
    have hz := a.pos
    have hy := hz.trans_le a.zy
    have hx := hy.trans_le a.yx
    unfold kernel_three
    apply le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cut_price h a) (weight_nonneg x))
      (show 0 ≤ x*y*z by positivity))
    exact le_of_eq (by simp only [div_mul_eq_div_div,sq]; ring)
  simp only [Hit] at hh
  simp only [kernel_three,cost_three,ite_eq_right hh,mul_zero,zero_div,ENNReal.ofReal_zero]
  exact zero_le

theorem input_mem (hx : x ∈ Icc (8/10000 : ℝ) WuChen.a)
    (hy : y ∈ Icc (8/10000 : ℝ) (min x WuChen.b))
    (hz : z ∈ Icc (8/10000 : ℝ) (min y ((WuChen.D-x-y)/3))) :
    Input x y z := by
  obtain ⟨hzy,hh⟩ := le_min_iff.mp hz.2
  obtain ⟨hyx,hyb⟩ := le_min_iff.mp hy.2
  exact ⟨lt_of_lt_of_le (by norm_num) hz.1,hzy,hyx,hx.2,hyb,by linarith only [hh]⟩

theorem integral_three_le :
    ENNReal.ofReal integral_three ≤ ENNReal.ofReal ((total .cut : ℝ)/T) := by
  refine le_trans ?_ (gallery_upper .cut)
  unfold integral_three tri
  exact real_le_mass fun _ hx => real_le_mass fun _ hy =>
    real_le_mass fun _ hz => upper_three (input_mem hx hy hz)

theorem integral_four_le :
    ENNReal.ofReal integral_four ≤
      ENNReal.ofReal ((total .high : ℝ)/T) + ENNReal.ofReal ((total .low : ℝ)/T) := by
  refine le_trans ?_ (add_le_add (gallery_upper .high) (gallery_upper .low))
  rw [← tri_add (gallery_meas .high) (gallery_meas .low)]
  unfold integral_four tri
  exact real_le_mass fun _ hx => real_le_mass fun _ hy =>
    real_le_mass fun _ hz => upper_four (input_mem hx hy hz)

theorem total_integral : integral_three + integral_four ≤ 59/10000 := by
  have h (b : Region) : 0 ≤ (total b : ℝ)/T := by positivity
  have ht := ENNReal.ofReal_add_le.trans (add_le_add integral_three_le integral_four_le)
  rw [← ENNReal.ofReal_add (h .high) (h .low),
    ← ENNReal.ofReal_add (h .cut) (add_nonneg (h .high) (h .low))] at ht
  apply le_trans ((ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (h .cut) (add_nonneg (h .high) (h .low)))).mp ht)
  have htotal : (total .high:ℝ) + total .low + total .cut ≤ 59000000000 := by
    exact_mod_cast grand_total
  unfold T
  push_cast
  linarith only [htotal]

end WuChen.Pack.Grid
end
