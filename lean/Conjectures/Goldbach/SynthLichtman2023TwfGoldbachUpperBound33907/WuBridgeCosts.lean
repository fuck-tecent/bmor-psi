import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuBridgeStep
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPackFour

/-!
SPDX-License-Identifier: Apache-2.0
Closed supports ensure that an approach to a boundary cannot increase the
price in the limit. The two charges on their common face are both retained.
-/
noncomputable section

namespace WuChen.Bridge

open Filter Set WuChen.Mesh
open WuChen.Pack (baseLevel lowLevel highLevel lowLevel_pos highLevel_pos)
open WuChen.Pack.Grid (firstWeight cost_three cost_four highCost lowCost)
open scoped Topology Classical

variable {X : Type*} [TopologicalSpace X]

private theorem first_nonneg (x : ℝ) : 0 ≤ firstWeight x := by
  unfold firstWeight
  split <;> norm_num

private theorem weighted_closed (s : Set X) (x f : X → ℝ) (hs : IsClosed s)
    (hx : Continuous x) (hc : ∀ p ∈ s, ContinuousAt f p) (hf : ∀ p ∈ s, 0 ≤ f p) :
    (∀ p, 0 ≤ s.indicator (fun q => firstWeight (x q) * f q) p) ∧
      UpperSemicontinuous (s.indicator fun q => firstWeight (x q) * f q) := by
  constructor
  · intro p
    by_cases hp : p ∈ s
    · rw [indicator_of_mem hp]
      exact mul_nonneg (first_nonneg _) (hf p hp)
    · rw [indicator_of_notMem hp]
  intro p r hr
  by_cases hp : p ∈ s
  · rw [indicator_of_mem hp] at hr
    have hr0 := (mul_nonneg (first_nonneg _) (hf p hp)).trans_lt hr
    have hw : ∀ᶠ q in 𝓝 p, firstWeight (x q) ≤ firstWeight (x p) := by
      by_cases hxp : x p ≤ b
      · refine Eventually.of_forall fun q => ?_
        by_cases hq : x q ≤ b <;> norm_num [firstWeight, hxp, hq]
      · filter_upwards [hx.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hxp))] with q hq
        simp [firstWeight, hxp, not_le.mpr hq]
    have ht : ContinuousAt (fun q => firstWeight (x p) * f q) p :=
      continuousAt_const.mul (hc p hp)
    filter_upwards [hw, ht.eventually (gt_mem_nhds hr)] with q hwq hq
    by_cases hq' : q ∈ s
    · rw [indicator_of_mem hq']
      exact (mul_le_mul_of_nonneg_right hwq (hf q hq')).trans_lt hq
    · rw [indicator_of_notMem hq']
      exact hr0
  · rw [indicator_of_notMem hp] at hr
    filter_upwards [hs.isOpen_compl.mem_nhds hp] with q hq
    rw [indicator_of_notMem hq]
    exact hr

private theorem fixed_approx [MeasurableSpace X] [OpensMeasurableSpace X]
    (g : X → ℝ) (s : Set X) (hs : IsCompact s) (hf : UpperSemicontinuous g)
    (h0 : ∀ p, 0 ≤ g p) (hoff : ∀ p ∉ s, g p = 0) : Approx (fun _ => g) g := by
  obtain ⟨c, hc⟩ := (hf.upperSemicontinuousOn s).bddAbove_of_isCompact hs
  have hb (p) : g p ∈ Icc 0 (max c 0) := by
    refine ⟨h0 p, ?_⟩
    by_cases hp : p ∈ s
    · exact (hc (mem_image_of_mem g hp)).trans (le_max_left _ _)
    · rw [hoff p hp]
      exact le_max_right _ _
  exact ⟨hf.measurable, ⟨max c 0, le_max_right _ _, fun _ => hb, hb⟩,
    fun p u hu r hr => hu.eventually (hf p r hr)⟩

abbrev Trio := (ℝ × ℝ) × ℝ
abbrev Quad := Trio × ℝ

def dom3 (x y z : ℝ) : Prop :=
  x ∈ Icc h a ∧ y ∈ Icc h (min x b) ∧ z ∈ Icc h (min y ((D-x-y)/3))

def dom4 (x y z t : ℝ) : Prop := dom3 x y z ∧ t ∈ Icc h z

def box3 : Set Trio := (Icc h a ×ˢ Icc h a) ×ˢ Icc h a

def box4 : Set Quad := box3 ×ˢ Icc h a

private theorem dom3_box {x y z : ℝ} (hp : dom3 x y z) : ((x,y),z) ∈ box3 := by
  obtain ⟨hx, hy, hz⟩ := hp
  have hy' := (le_min_iff.mp hy.2).1.trans hx.2
  exact ⟨⟨hx, hy.1, hy'⟩, hz.1, (le_min_iff.mp hz.2).1.trans hy'⟩

private theorem dom4_box {x y z t : ℝ} (hp : dom4 x y z t) : (((x,y),z),t) ∈ box4 :=
  ⟨dom3_box hp.1, hp.2.1, hp.2.2.trans (dom3_box hp.1).2.2⟩

private def zone3 : Set Trio := {p |
  dom3 p.1.1 p.1.2 p.2 ∧ p.2 ≤ 8305/100000 ∧
  499835/1000000 ≤ p.1.1+p.1.2+2*p.2 ∧ D ≤ p.1.1+p.1.2+3065/1000*p.2}

private def raw3 (p : Trio) : ℝ :=
  4 / (D - (p.1.1+p.1.2+p.2)) * Real.log ((D-(p.1.1+p.1.2))/p.2-2)

def tri : Trio → ℝ := zone3.indicator fun p => firstWeight p.1.1 * raw3 p

theorem tri_eq {x y z : ℝ} (hd : dom3 x y z) :
    tri ((x,y),z) = firstWeight x * cost_three x y z := by
  simp [tri, Set.indicator, zone3, raw3, hd, cost_three, mul_ite]

theorem tri_off {x y z : ℝ} (hd : ¬ dom3 x y z) : tri ((x,y),z) = 0 :=
  indicator_of_notMem (s := zone3) (fun hp => hd hp.1) _

private theorem raw3_ok (p : Trio) (hp : p ∈ zone3) :
    ContinuousAt raw3 p ∧ 0 ≤ raw3 p := by
  have hz : 0 < p.2 := h_pos.trans_le hp.1.2.2.1
  have hcap := (le_min_iff.mp hp.1.2.2.2).2
  have hR : 0 < D - (p.1.1+p.1.2+p.2) := by linarith only [hz,hcap]
  have ht : 1 ≤ (D-(p.1.1+p.1.2))/p.2-2 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hz]
    linarith only [hcap]
  constructor
  · unfold raw3
    have he := (zero_lt_one.trans_le ht).ne'
    have hr := hR.ne'
    have hez := hz.ne'
    fun_prop (disch := assumption)
  · exact mul_nonneg (div_nonneg (by norm_num) hR.le) (Real.log_nonneg ht)

theorem tri_approx : Approx (fun _ => tri) tri := by
  have hs : IsClosed zone3 := by
    simp only [zone3, dom3, mem_Icc, ofPred_and]
    repeat' first | apply IsClosed.inter | exact isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨h0, hu⟩ := weighted_closed zone3 (fun p => p.1.1) raw3 hs (by fun_prop)
    (fun p hp => (raw3_ok p hp).1) (fun p hp => (raw3_ok p hp).2)
  refine fixed_approx tri box3 ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
    hu h0 fun p hp => ?_
  exact tri_off (fun hd => hp (dom3_box hd))

private def total4 (p : Quad) : ℝ := p.1.1.1+p.1.1.2+p.1.2+p.2
private def rem4 (p : Quad) : ℝ := D - total4 p

private def zoneH : Set Quad := {p |
  dom4 p.1.1.1 p.1.1.2 p.1.2 p.2 ∧ 582885/1000000 ≤ total4 p + 3/2*p.2 ∧
    8305/100000 ≤ p.2 ∧ 499835/1000000 ≤ total4 p + p.1.2/2}

private def zoneL : Set Quad := {p |
  dom4 p.1.1.1 p.1.1.2 p.1.2 p.2 ∧ 582885/1000000 ≤ total4 p + 3/2*p.2 ∧
    p.1.2 ≤ 8305/100000 ∧ 499835/1000000 ≤ total4 p ∧
    p.1.1.1+p.1.1.2+3065/1000*p.1.2 ≤ D}

private def rawH (p : Quad) : ℝ := 4/highLevel (rem4 p) p.1.2 p.2 - 4/rem4 p
private def rawL (p : Quad) : ℝ := 4/lowLevel (rem4 p) p.2 - 4/rem4 p

def quad (p : Quad) : ℝ :=
  zoneH.indicator (fun q => firstWeight q.1.1.1 * rawH q) p +
  zoneL.indicator (fun q => firstWeight q.1.1.1 * rawL q) p

theorem quad_eq {x y z t : ℝ} (hd : dom4 x y z t) :
    quad (((x,y),z),t) = firstWeight x * cost_four x y z t := by
  simp [quad, Set.indicator, zoneH, zoneL, total4, rem4, rawH, rawL, hd,
    cost_four, highCost, lowCost, mul_add, mul_ite]

theorem quad_off {x y z t : ℝ} (hd : ¬ dom4 x y z t) :
    quad (((x,y),z),t) = 0 := by
  simp [quad, Set.indicator, zoneH, zoneL, hd]

private theorem levels (p : Quad) (hp : dom4 p.1.1.1 p.1.1.2 p.1.2 p.2) :
    0 < rem4 p ∧ 0 < highLevel (rem4 p) p.1.2 p.2 ∧ 0 < lowLevel (rem4 p) p.2 := by
  have hxy := (le_min_iff.mp hp.1.2.1.2).1
  obtain ⟨hyz, hc⟩ := le_min_iff.mp hp.1.2.2.2
  have ht := h_pos.trans_le hp.2.1
  have hzt := hp.2.2
  have hr : p.1.2 ≤ rem4 p := by
    unfold rem4 total4
    linarith only [hc, hzt]
  have hz : p.1.2 ≤ 11650/100000 := by
    unfold D at hc
    linarith only [hxy, hyz, hc]
  exact ⟨ht.trans_le (hzt.trans hr), highLevel_pos hr hzt ht hz, lowLevel_pos ht (hzt.trans hr)⟩

private theorem rawH_ok (p : Quad) (hp : p ∈ zoneH) :
    ContinuousAt rawH p ∧ 0 ≤ rawH p := by
  obtain ⟨hr, hh, _⟩ := levels p hp.1
  have h₁ : Continuous rem4 := by unfold rem4 total4; fun_prop
  have h₂ : Continuous (fun q : Quad => highLevel (rem4 q) q.1.2 q.2) := by
    unfold highLevel baseLevel
    fun_prop
  exact ⟨(continuousAt_const.div h₂.continuousAt hh.ne').sub
    (continuousAt_const.div h₁.continuousAt hr.ne'), sub_nonneg.mpr
    (div_le_div_of_nonneg_left (by norm_num) hh ((min_le_left _ _).trans (min_le_left _ _)))⟩

private theorem rawL_ok (p : Quad) (hp : p ∈ zoneL) :
    ContinuousAt rawL p ∧ 0 ≤ rawL p := by
  obtain ⟨hr, _, hl⟩ := levels p hp.1
  have h₁ : Continuous rem4 := by unfold rem4 total4; fun_prop
  have h₂ : Continuous (fun q : Quad => lowLevel (rem4 q) q.2) := by
    unfold lowLevel baseLevel
    fun_prop
  exact ⟨(continuousAt_const.div h₂.continuousAt hl.ne').sub
    (continuousAt_const.div h₁.continuousAt hr.ne'), sub_nonneg.mpr
    (div_le_div_of_nonneg_left (by norm_num) hl ((min_le_left _ _).trans (min_le_left _ _)))⟩

theorem quad_approx : Approx (fun _ => quad) quad := by
  have hsH : IsClosed zoneH := by
    simp only [zoneH, dom4, dom3, total4, mem_Icc, ofPred_and]
    repeat' first | apply IsClosed.inter | exact isClosed_le (by fun_prop) (by fun_prop)
  have hsL : IsClosed zoneL := by
    simp only [zoneL, dom4, dom3, total4, mem_Icc, ofPred_and]
    repeat' first | apply IsClosed.inter | exact isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨hH, gH⟩ := weighted_closed zoneH (fun p => p.1.1.1) rawH hsH (by fun_prop)
    (fun p hp => (rawH_ok p hp).1) (fun p hp => (rawH_ok p hp).2)
  obtain ⟨hL, gL⟩ := weighted_closed zoneL (fun p => p.1.1.1) rawL hsL (by fun_prop)
    (fun p hp => (rawL_ok p hp).1) (fun p hp => (rawL_ok p hp).2)
  refine fixed_approx quad box4
    (((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc)
    (gH.add gL) (fun p => add_nonneg (hH p) (hL p)) fun p hp => ?_
  exact quad_off (fun hd => hp (dom4_box hd))


theorem cost_three_nonneg {x y z : ℝ} (hd : dom3 x y z) : 0 ≤ cost_three x y z := by
  unfold cost_three
  split
  · rename_i hc
    exact (raw3_ok ((x,y),z) ⟨hd,hc⟩).2
  · exact le_rfl

theorem highCost_nonneg {x y z t : ℝ} (hd : dom4 x y z t) : 0 ≤ highCost x y z t := by
  unfold highCost
  dsimp only
  split
  · rename_i hc
    exact (rawH_ok (((x,y),z),t) ⟨hd,hc⟩).2
  · exact le_rfl

theorem lowCost_nonneg {x y z t : ℝ} (hd : dom4 x y z t) : 0 ≤ lowCost x y z t := by
  unfold lowCost
  dsimp only
  split
  · rename_i hc
    exact (rawL_ok (((x,y),z),t) ⟨hd,hc⟩).2
  · exact le_rfl

end WuChen.Bridge

end
