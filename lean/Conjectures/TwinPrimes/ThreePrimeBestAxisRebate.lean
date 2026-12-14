import Mathlib

namespace TPRebate

open Real MeasureTheory Set Filter

noncomputable section

def a0 : ℝ := 53 / 200

def R0 (t : ℝ) : ℝ := min (1 - t) ((2 + 3 * t) / 5)

def w0 (t : ℝ) : ℝ := 10 / 3 - min (10 / 3) (2 / R0 t)

def F0 (x y : ℝ) : ℝ :=
  (10 / 3 - min (10 / 3) (2 / max (R0 x) (max (R0 y) (R0 (1 - x - y))))) /
    (6 * x * y * (1 - x - y))

def F1 (x y : ℝ) : ℝ :=
  if x + y ≤ 1 - a0 ∧ R0 y < R0 x ∧ R0 (1 - x - y) < R0 x then
    w0 x / (6 * x * y * (1 - x - y))
  else 0

def F2 (x y : ℝ) : ℝ :=
  if x + y ≤ 1 - a0 ∧ R0 x < R0 y ∧ R0 (1 - x - y) < R0 y then
    w0 y / (6 * x * y * (1 - x - y))
  else 0

def F3 (x y : ℝ) : ℝ :=
  if x + y ≤ 1 - a0 ∧ R0 x < R0 (1 - x - y) ∧ R0 y < R0 (1 - x - y) then
    w0 (1 - x - y) / (6 * x * y * (1 - x - y))
  else 0

def H0 (t : ℝ) : ℝ :=
  let A := max a0 (R0 t - t)
  let J := 1 - t - (5 * R0 t - 2) / 3
  (10 / 3 - 2 / R0 t) / (t * (1 - t)) * (Real.log ((1 - t - a0) / a0) -
    max 0 (Real.log (J * (1 - t - A) / (A * (1 - t - J)))))

lemma R0_pos {t : ℝ} (ht : t ∈ Icc a0 (1 - 2 * a0)) : 0 < R0 t := by
  unfold R0 a0 at *
  have h1 : t ≥ 53 / 200 := ht.1
  have h2 : t ≤ 47 / 100 := by linarith [ht.2]
  exact lt_min (by linarith) (by linarith)

lemma R0_gt_iff {t : ℝ} : 3 / 5 < R0 t ↔ 1 / 3 < t ∧ t < 2 / 5 := by
  unfold R0
  rw [lt_min_iff]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · intro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

lemma R0_le_iff {t : ℝ} : R0 t ≤ 3 / 5 ↔ t ≤ 1 / 3 ∨ 2 / 5 ≤ t := by
  rw [← not_lt, R0_gt_iff]
  push Not
  constructor
  · intro h
    by_cases ht : 1 / 3 < t
    · exact Or.inr (h ht)
    · exact Or.inl (le_of_not_gt ht)
  · intro h ht
    rcases h with h1 | h2
    · linarith
    · exact h2

lemma w0_nonneg {t : ℝ} : 0 ≤ w0 t := by
  unfold w0
  linarith [min_le_left (10 / 3 : ℝ) (2 / R0 t)]

lemma w0_le {t : ℝ} (ht : t ∈ Icc a0 (1 - 2 * a0)) : w0 t ≤ 10 / 3 := by
  unfold w0
  have hR := R0_pos ht
  have : 0 ≤ min (10 / 3 : ℝ) (2 / R0 t) := le_min (by norm_num) (by positivity)
  linarith

lemma w0_eq_zero {t : ℝ} (ht : t ∈ Icc a0 (1 - 2 * a0)) (h : t ≤ 1 / 3 ∨ 2 / 5 ≤ t) :
    w0 t = 0 := by
  unfold w0
  have hR := R0_pos ht
  have hle : R0 t ≤ 3 / 5 := R0_le_iff.mpr h
  have hdiv : 10 / 3 ≤ 2 / R0 t := by
    rw [le_div_iff₀ hR]
    linarith
  rw [min_eq_left hdiv]
  ring

lemma w0_eq_pos {t : ℝ} (h1 : 1 / 3 ≤ t) (h2 : t ≤ 2 / 5) :
    w0 t = 10 / 3 - 2 / R0 t := by
  unfold w0
  have hR : 3 / 5 ≤ R0 t := le_min (by linarith) (by linarith)
  have hRp : 0 < R0 t := by linarith
  have hdiv : 2 / R0 t ≤ 10 / 3 := by
    rw [div_le_iff₀ hRp]
    linarith
  rw [min_eq_right hdiv]

lemma F1_eq_F2_symm (x y : ℝ) : F2 x y = F1 y x := by
  unfold F1 F2
  have h1 : x + y = y + x := add_comm x y
  have h2 : 1 - x - y = 1 - y - x := by ring
  rw [h1, h2]
  have h3 : 6 * x * y * (1 - y - x) = 6 * y * x * (1 - y - x) := by ring
  rw [h3]

lemma F3_eq_F2_sub {x y : ℝ} (hxy : x + y ≤ 1 - a0) (hy : a0 ≤ y) :
    F3 x (1 - x - y) = F2 x y := by
  unfold F3 F2
  have h1 : 1 - x - (1 - x - y) = y := by ring
  have h2 : x + (1 - x - y) ≤ 1 - a0 := by linarith
  rw [h1]
  have h3 : 6 * x * (1 - x - y) * y = 6 * x * y * (1 - x - y) := by ring
  rw [h3]
  by_cases h : R0 x < R0 y ∧ R0 (1 - x - y) < R0 y <;> simp [h, hxy, h2]

lemma continuous_R0 : Continuous R0 :=
  (continuous_const.sub continuous_id).min
    ((continuous_const.add (continuous_const.mul continuous_id)).div_const 5)

lemma measurable_F1 : Measurable (Function.uncurry F1) := by
  unfold Function.uncurry F1
  have hc1 : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ 1 - a0} :=
    measurableSet_le (continuous_fst.add continuous_snd).measurable measurable_const
  have hc2 : MeasurableSet {p : ℝ × ℝ | R0 p.2 < R0 p.1} :=
    measurableSet_lt (continuous_R0.comp continuous_snd).measurable
      (continuous_R0.comp continuous_fst).measurable
  have hc3 : MeasurableSet {p : ℝ × ℝ | R0 (1 - p.1 - p.2) < R0 p.1} :=
    measurableSet_lt
      (continuous_R0.comp ((continuous_const.sub continuous_fst).sub continuous_snd)).measurable
      (continuous_R0.comp continuous_fst).measurable
  have hm : Measurable (fun p : ℝ × ℝ => w0 p.1 / (6 * p.1 * p.2 * (1 - p.1 - p.2))) := by
    have h103 : Measurable (fun _ : ℝ × ℝ => (10 / 3 : ℝ)) := measurable_const
    have h2div : Measurable (fun p : ℝ × ℝ => (2 : ℝ) / R0 p.1) :=
      measurable_const.div (continuous_R0.comp continuous_fst).measurable
    have hw : Measurable (fun p : ℝ × ℝ => w0 p.1) :=
      h103.sub (h103.min h2div)
    exact hw.div ((((measurable_const.mul continuous_fst.measurable).mul
      continuous_snd.measurable).mul
      ((measurable_const.sub continuous_fst.measurable).sub continuous_snd.measurable)))
  exact Measurable.ite (hc1.inter (hc2.inter hc3)) hm measurable_const

lemma measurable_F2 : Measurable (Function.uncurry F2) := by
  have : Function.uncurry F2 = (Function.uncurry F1) ∘ Prod.swap := by
    ext ⟨x, y⟩
    exact F1_eq_F2_symm x y
  rw [this]
  exact measurable_F1.comp measurable_swap

lemma measurable_F3 : Measurable (Function.uncurry F3) := by
  unfold Function.uncurry F3
  have hc1 : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ 1 - a0} :=
    measurableSet_le (continuous_fst.add continuous_snd).measurable measurable_const
  have hz : Continuous (fun p : ℝ × ℝ => 1 - p.1 - p.2) :=
    (continuous_const.sub continuous_fst).sub continuous_snd
  have hc2 : MeasurableSet {p : ℝ × ℝ | R0 p.1 < R0 (1 - p.1 - p.2)} :=
    measurableSet_lt (continuous_R0.comp continuous_fst).measurable
      (continuous_R0.comp hz).measurable
  have hc3 : MeasurableSet {p : ℝ × ℝ | R0 p.2 < R0 (1 - p.1 - p.2)} :=
    measurableSet_lt (continuous_R0.comp continuous_snd).measurable
      (continuous_R0.comp hz).measurable
  have hm : Measurable (fun p : ℝ × ℝ => w0 (1 - p.1 - p.2) / (6 * p.1 * p.2 * (1 - p.1 - p.2))) := by
    have h103 : Measurable (fun _ : ℝ × ℝ => (10 / 3 : ℝ)) := measurable_const
    have h2div : Measurable (fun p : ℝ × ℝ => (2 : ℝ) / R0 (1 - p.1 - p.2)) :=
      measurable_const.div (continuous_R0.comp hz).measurable
    have hw : Measurable (fun p : ℝ × ℝ => w0 (1 - p.1 - p.2)) :=
      h103.sub (h103.min h2div)
    exact hw.div ((((measurable_const.mul continuous_fst.measurable).mul
      continuous_snd.measurable).mul hz.measurable))
  exact Measurable.ite (hc1.inter (hc2.inter hc3)) hm measurable_const

lemma F1_bound {x y : ℝ} (hx : a0 ≤ x) (hy : a0 ≤ y) :
    ‖F1 x y‖ ≤ (10 / 3) / (6 * a0 ^ 3) := by
  unfold F1
  split_ifs with h
  · have hxle : x ≤ 1 - 2 * a0 := by linarith [h.1]
    have hz : a0 ≤ 1 - x - y := by linarith [h.1]
    have ha : 0 < a0 := by unfold a0; norm_num
    have hx_pos : 0 < x := ha.trans_le hx
    have hy_pos : 0 < y := ha.trans_le hy
    have hz_pos : 0 < 1 - x - y := ha.trans_le hz
    have hw0 : 0 ≤ w0 x := w0_nonneg
    have hw1 : w0 x ≤ 10 / 3 := w0_le ⟨hx, hxle⟩
    have hxy : a0 ^ 2 ≤ x * y := by nlinarith
    have hden : 6 * a0 ^ 3 ≤ 6 * x * y * (1 - x - y) := by
      have : a0 ^ 3 ≤ x * y * (1 - x - y) := by nlinarith
      linarith
    have hden_pos : 0 < 6 * a0 ^ 3 := by positivity
    have hval_nonneg : 0 ≤ w0 x / (6 * x * y * (1 - x - y)) := by positivity
    rw [Real.norm_of_nonneg hval_nonneg]
    calc
      w0 x / (6 * x * y * (1 - x - y)) ≤ (10 / 3) / (6 * x * y * (1 - x - y)) :=
        div_le_div_of_nonneg_right hw1 (by positivity)
      _ ≤ (10 / 3) / (6 * a0 ^ 3) :=
        div_le_div_of_nonneg_left (by norm_num) hden_pos hden
  · simp only [norm_zero]
    unfold a0
    positivity

lemma F2_bound {x y : ℝ} (hx : a0 ≤ x) (hy : a0 ≤ y) :
    ‖F2 x y‖ ≤ (10 / 3) / (6 * a0 ^ 3) := by
  rw [F1_eq_F2_symm]
  exact F1_bound hy hx

lemma F3_bound {x y : ℝ} (hx : a0 ≤ x) (hy : a0 ≤ y) :
    ‖F3 x y‖ ≤ (10 / 3) / (6 * a0 ^ 3) := by
  unfold F3
  split_ifs with h
  · have hz : a0 ≤ 1 - x - y := by linarith [h.1]
    have hzle : 1 - x - y ≤ 1 - 2 * a0 := by linarith
    have ha : 0 < a0 := by unfold a0; norm_num
    have hx_pos : 0 < x := ha.trans_le hx
    have hy_pos : 0 < y := ha.trans_le hy
    have hz_pos : 0 < 1 - x - y := ha.trans_le hz
    have hw0 : 0 ≤ w0 (1 - x - y) := w0_nonneg
    have hw1 : w0 (1 - x - y) ≤ 10 / 3 := w0_le ⟨hz, hzle⟩
    have hxy : a0 ^ 2 ≤ x * y := by nlinarith
    have hden : 6 * a0 ^ 3 ≤ 6 * x * y * (1 - x - y) := by
      have : a0 ^ 3 ≤ x * y * (1 - x - y) := by nlinarith
      linarith
    have hden_pos : 0 < 6 * a0 ^ 3 := by positivity
    have hval_nonneg : 0 ≤ w0 (1 - x - y) / (6 * x * y * (1 - x - y)) := by positivity
    rw [Real.norm_of_nonneg hval_nonneg]
    calc
      w0 (1 - x - y) / (6 * x * y * (1 - x - y)) ≤ (10 / 3) / (6 * x * y * (1 - x - y)) :=
        div_le_div_of_nonneg_right hw1 (by positivity)
      _ ≤ (10 / 3) / (6 * a0 ^ 3) :=
        div_le_div_of_nonneg_left (by norm_num) hden_pos hden
  · simp only [norm_zero]
    unfold a0
    positivity

lemma integrableOn_F1_box :
    IntegrableOn (Function.uncurry F1) (uIoc a0 (1 - 2 * a0) ×ˢ uIoc a0 (1 - 2 * a0)) := by
  have hle : a0 ≤ 1 - 2 * a0 := by unfold a0; norm_num
  have hfin : volume (uIoc a0 (1 - 2 * a0) ×ˢ uIoc a0 (1 - 2 * a0)) < ⊤ := by
    rw [uIoc_of_le hle, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  have : IsFiniteMeasure (volume.restrict (uIoc a0 (1 - 2 * a0) ×ˢ uIoc a0 (1 - 2 * a0))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  refine Integrable.of_bound measurable_F1.aestronglyMeasurable ((10 / 3) / (6 * a0 ^ 3)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)] with p hp
  rw [uIoc_of_le hle] at hp
  exact F1_bound hp.1.1.le hp.2.1.le

lemma integrableOn_F2_box :
    IntegrableOn (Function.uncurry F2) (uIoc a0 (1 - 2 * a0) ×ˢ uIoc a0 (1 - 2 * a0)) := by
  have hle : a0 ≤ 1 - 2 * a0 := by unfold a0; norm_num
  have hfin : volume (uIoc a0 (1 - 2 * a0) ×ˢ uIoc a0 (1 - 2 * a0)) < ⊤ := by
    rw [uIoc_of_le hle, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  have : IsFiniteMeasure (volume.restrict (uIoc a0 (1 - 2 * a0) ×ˢ uIoc a0 (1 - 2 * a0))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  refine Integrable.of_bound measurable_F2.aestronglyMeasurable ((10 / 3) / (6 * a0 ^ 3)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)] with p hp
  rw [uIoc_of_le hle] at hp
  exact F2_bound hp.1.1.le hp.2.1.le

lemma intervalIntegrable_piece {x : ℝ} (hx : x ∈ Icc a0 (1 - 2 * a0)) (G : ℝ → ℝ → ℝ)
    (hG : Measurable (G x))
    (hb : ∀ y ∈ Icc a0 (1 - x - a0), ‖G x y‖ ≤ (10 / 3) / (6 * a0 ^ 3)) :
    IntervalIntegrable (G x) volume a0 (1 - x - a0) := by
  have hle : a0 ≤ 1 - x - a0 := by linarith [hx.2]
  have hfin : volume (uIoc a0 (1 - x - a0)) < ⊤ := by
    rw [uIoc_of_le hle]
    exact measure_Ioc_lt_top
  have : IsFiniteMeasure (volume.restrict (uIoc a0 (1 - x - a0))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  refine Integrable.of_bound hG.aestronglyMeasurable ((10 / 3) / (6 * a0 ^ 3)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact hb y ⟨hy.1.le, hy.2⟩

lemma R0_eq_roots (x y : ℝ)
    (h : R0 x = R0 y ∨ R0 x = R0 (1 - x - y) ∨ R0 y = R0 (1 - x - y)) :
    y ∈ ({1 - R0 x, (5 * R0 x - 2) / 3, R0 x - x, 1 - x - (5 * R0 x - 2) / 3,
      (1 - x) / 2, 3 * x / 2, 1 - 5 * x / 2} : Set ℝ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hr (z : ℝ) : R0 z = 1 - z ∨ R0 z = (2 + 3 * z) / 5 := min_choice _ _
  rcases h with h1 | h2 | h3
  · rcases hr y with hy | hy
    · left; linarith
    · right; left; linarith
  · rcases hr (1 - x - y) with hz | hz
    · right; right; left; linarith
    · right; right; right; left; linarith
  · rcases hr y with hy | hy <;> rcases hr (1 - x - y) with hz | hz
    · right; right; right; right; left; linarith
    · right; right; right; right; right; left; linarith
    · right; right; right; right; right; right; linarith
    · right; right; right; right; left; linarith

lemma F0_eq_sum_off_ties {x y : ℝ} (hxy : x + y ≤ 1 - a0)
    (hne1 : R0 x ≠ R0 y) (hne2 : R0 x ≠ R0 (1 - x - y)) (hne3 : R0 y ≠ R0 (1 - x - y)) :
    F0 x y = F1 x y + F2 x y + F3 x y := by
  unfold F0 F1 F2 F3 w0
  rcases lt_or_gt_of_ne hne1 with hxy' | hxy' <;>
    rcases lt_or_gt_of_ne hne2 with hxz' | hxz' <;>
      rcases lt_or_gt_of_ne hne3 with hyz' | hyz'
  · have hmax : max (R0 x) (max (R0 y) (R0 (1 - x - y))) = R0 (1 - x - y) := by
      rw [max_eq_right hyz'.le, max_eq_right hxz'.le]
    simp only [hxy, true_and, hmax]
    rw [if_neg (fun h => hxy'.not_gt h.1), if_neg (fun h => hyz'.not_gt h.2), if_pos ⟨hxz', hyz'⟩]
    ring
  · have hmax : max (R0 x) (max (R0 y) (R0 (1 - x - y))) = R0 y := by
      rw [max_eq_left hyz'.le, max_eq_right hxy'.le]
    simp only [hxy, true_and, hmax]
    rw [if_neg (fun h => hxy'.not_gt h.1), if_pos ⟨hxy', hyz'⟩, if_neg (fun h => hyz'.not_gt h.2)]
    ring
  · linarith
  · have hmax : max (R0 x) (max (R0 y) (R0 (1 - x - y))) = R0 y := by
      rw [max_eq_left hyz'.le, max_eq_right hxy'.le]
    simp only [hxy, true_and, hmax]
    rw [if_neg (fun h => hxy'.not_gt h.1), if_pos ⟨hxy', hyz'⟩, if_neg (fun h => hyz'.not_gt h.2)]
    ring
  · have hmax : max (R0 x) (max (R0 y) (R0 (1 - x - y))) = R0 (1 - x - y) := by
      rw [max_eq_right hyz'.le, max_eq_right hxz'.le]
    simp only [hxy, true_and, hmax]
    rw [if_neg (fun h => hxz'.not_gt h.2), if_neg (fun h => hyz'.not_gt h.2), if_pos ⟨hxz', hyz'⟩]
    ring
  · linarith
  · have hmax' : max (R0 x) (max (R0 y) (R0 (1 - x - y))) = R0 x :=
      max_eq_left (max_le hxy'.le hxz'.le)
    simp only [hxy, true_and, hmax']
    rw [if_pos ⟨hxy', hxz'⟩, if_neg (fun h => hxy'.not_gt h.1), if_neg (fun h => hxz'.not_gt h.1)]
    ring
  · have hmax' : max (R0 x) (max (R0 y) (R0 (1 - x - y))) = R0 x :=
      max_eq_left (max_le hxy'.le hxz'.le)
    simp only [hxy, true_and, hmax']
    rw [if_pos ⟨hxy', hxz'⟩, if_neg (fun h => hxy'.not_gt h.1), if_neg (fun h => hxz'.not_gt h.1)]
    ring

lemma integral_F0_split {x : ℝ} (hx : x ∈ Icc a0 (1 - 2 * a0)) :
    ∫ y in a0..(1 - x - a0), F0 x y =
      (∫ y in a0..(1 - x - a0), F1 x y) +
      (∫ y in a0..(1 - x - a0), F2 x y) +
      (∫ y in a0..(1 - x - a0), F3 x y) := by
  have hle : a0 ≤ 1 - x - a0 := by linarith [hx.2]
  have hmF1 : Measurable (F1 x) := measurable_F1.comp (measurable_const.prodMk measurable_id)
  have hmF2 : Measurable (F2 x) := measurable_F2.comp (measurable_const.prodMk measurable_id)
  have hmF3 : Measurable (F3 x) := measurable_F3.comp (measurable_const.prodMk measurable_id)
  have hi1 : IntervalIntegrable (F1 x) volume a0 (1 - x - a0) :=
    intervalIntegrable_piece hx F1 hmF1 (fun y hy => F1_bound hx.1 hy.1)
  have hi2 : IntervalIntegrable (F2 x) volume a0 (1 - x - a0) :=
    intervalIntegrable_piece hx F2 hmF2 (fun y hy => F2_bound hx.1 hy.1)
  have hi3 : IntervalIntegrable (F3 x) volume a0 (1 - x - a0) :=
    intervalIntegrable_piece hx F3 hmF3 (fun y hy => F3_bound hx.1 hy.1)
  have hbad_fin : Set.Finite ({1 - R0 x, (5 * R0 x - 2) / 3, R0 x - x, 1 - x - (5 * R0 x - 2) / 3,
      (1 - x) / 2, 3 * x / 2, 1 - 5 * x / 2} : Set ℝ) := by
    simp
  have hae : ∀ᵐ y ∂volume, y ∉ ({1 - R0 x, (5 * R0 x - 2) / 3, R0 x - x,
      1 - x - (5 * R0 x - 2) / 3, (1 - x) / 2, 3 * x / 2, 1 - 5 * x / 2} : Set ℝ) :=
    compl_mem_ae_iff.mpr (hbad_fin.measure_zero volume)
  have hcongr : ∫ y in a0..(1 - x - a0), F0 x y =
      ∫ y in a0..(1 - x - a0), (F1 x y + F2 x y + F3 x y) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with y hybad hyI
    rw [uIoc_of_le hle] at hyI
    have hxy : x + y ≤ 1 - a0 := by linarith [hyI.2]
    have hties : ¬ (R0 x = R0 y ∨ R0 x = R0 (1 - x - y) ∨ R0 y = R0 (1 - x - y)) :=
      fun h => hybad (R0_eq_roots x y h)
    push Not at hties
    exact F0_eq_sum_off_ties hxy hties.1 hties.2.1 hties.2.2
  rw [hcongr, intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]

lemma integral_F3_eq_F2 {x : ℝ} (hx : x ∈ Icc a0 (1 - 2 * a0)) :
    ∫ y in a0..(1 - x - a0), F3 x y = ∫ y in a0..(1 - x - a0), F2 x y := by
  have hle : a0 ≤ 1 - x - a0 := by linarith [hx.2]
  have h1 : ∀ y ∈ uIcc a0 (1 - x - a0), F3 x y = F2 x (1 - x - y) := fun y hy => by
    rw [uIcc_of_le hle] at hy
    rw [← F3_eq_F2_sub (x := x) (y := 1 - x - y) (by linarith [hy.1]) (by linarith [hy.2])]
    congr 1; ring
  rw [intervalIntegral.integral_congr h1]
  rw [intervalIntegral.integral_comp_sub_left (fun y => F2 x y) (1 - x)]
  congr 1 <;> ring

lemma integral_piece_extend (G : ℝ → ℝ → ℝ) (hzero : ∀ x y, ¬ (x + y ≤ 1 - a0) → G x y = 0)
    (hi : ∀ x ∈ Icc a0 (1 - 2 * a0), IntervalIntegrable (G x) volume a0 (1 - x - a0))
    {x : ℝ} (hx : x ∈ Icc a0 (1 - 2 * a0)) :
    ∫ y in a0..(1 - x - a0), G x y = ∫ y in a0..(1 - 2 * a0), G x y := by
  have h2 : 1 - x - a0 ≤ 1 - 2 * a0 := by linarith [hx.1]
  have hz : ∀ y ∈ Ioc (1 - x - a0) (1 - 2 * a0), G x y = 0 := fun y hy =>
    hzero x y (by linarith [hy.1])
  have hi2 : IntervalIntegrable (G x) volume (1 - x - a0) (1 - 2 * a0) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2]
    exact (integrableOn_zero (μ := volume) (s := Ioc (1 - x - a0) (1 - 2 * a0))).congr_fun
      (fun y hy => (hz y hy).symm) measurableSet_Ioc
  have h0 : ∫ y in (1 - x - a0)..(1 - 2 * a0), G x y = 0 := by
    rw [← intervalIntegral.integral_zero (a := 1 - x - a0) (b := 1 - 2 * a0)]
    exact intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => by rw [uIoc_of_le h2] at hy; exact hz y hy)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi x hx) hi2, h0, add_zero]

lemma integral_F1_extend {x : ℝ} (hx : x ∈ Icc a0 (1 - 2 * a0)) :
    ∫ y in a0..(1 - x - a0), F1 x y = ∫ y in a0..(1 - 2 * a0), F1 x y :=
  integral_piece_extend F1 (fun x y h => by simp [F1, h]) (fun x hx =>
    intervalIntegrable_piece hx F1 (measurable_F1.comp (measurable_const.prodMk measurable_id))
      (fun y hy => F1_bound hx.1 hy.1)) hx

lemma integral_F2_extend {x : ℝ} (hx : x ∈ Icc a0 (1 - 2 * a0)) :
    ∫ y in a0..(1 - x - a0), F2 x y = ∫ y in a0..(1 - 2 * a0), F2 x y :=
  integral_piece_extend F2 (fun x y h => by simp [F2, h]) (fun x hx =>
    intervalIntegrable_piece hx F2 (measurable_F2.comp (measurable_const.prodMk measurable_id))
      (fun y hy => F2_bound hx.1 hy.1)) hx

lemma intervalIntegrable_outer_F1 :
    IntervalIntegrable (fun x => ∫ y in a0..(1 - x - a0), F1 x y) volume a0 (1 - 2 * a0) := by
  have hle : a0 ≤ 1 - 2 * a0 := by unfold a0; norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  have hcongr : IntegrableOn (fun x => ∫ y in a0..(1 - 2 * a0), F1 x y) (Ioc a0 (1 - 2 * a0)) := by
    have hprod := integrableOn_F1_box
    rw [IntegrableOn, uIoc_of_le hle, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
    have hint_prod : IntegrableOn (fun x => ∫ y in Ioc a0 (1 - 2 * a0), Function.uncurry F1 (x, y))
        (Ioc a0 (1 - 2 * a0)) := Integrable.integral_prod_left hprod
    refine IntegrableOn.congr_fun hint_prod (fun x _ => ?_) measurableSet_Ioc
    rw [intervalIntegral.integral_of_le hle]
    rfl
  refine hcongr.congr_fun (fun x hx => ?_) measurableSet_Ioc
  exact (integral_F1_extend ⟨hx.1.le, hx.2⟩).symm

lemma intervalIntegrable_outer_F2 :
    IntervalIntegrable (fun x => ∫ y in a0..(1 - x - a0), F2 x y) volume a0 (1 - 2 * a0) := by
  have hle : a0 ≤ 1 - 2 * a0 := by unfold a0; norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  have hcongr : IntegrableOn (fun x => ∫ y in a0..(1 - 2 * a0), F2 x y) (Ioc a0 (1 - 2 * a0)) := by
    have hprod := integrableOn_F2_box
    rw [IntegrableOn, uIoc_of_le hle, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
    have hint_prod : IntegrableOn (fun x => ∫ y in Ioc a0 (1 - 2 * a0), Function.uncurry F2 (x, y))
        (Ioc a0 (1 - 2 * a0)) := Integrable.integral_prod_left hprod
    refine IntegrableOn.congr_fun hint_prod (fun x _ => ?_) measurableSet_Ioc
    rw [intervalIntegral.integral_of_le hle]
    rfl
  refine hcongr.congr_fun (fun x hx => ?_) measurableSet_Ioc
  exact (integral_F2_extend ⟨hx.1.le, hx.2⟩).symm

lemma outer_F2_eq_F1 :
    (∫ x in a0..(1 - 2 * a0), ∫ y in a0..(1 - x - a0), F2 x y) =
      ∫ x in a0..(1 - 2 * a0), ∫ y in a0..(1 - x - a0), F1 x y := by
  have hle : a0 ≤ 1 - 2 * a0 := by unfold a0; norm_num
  have hL : (∫ x in a0..(1 - 2 * a0), ∫ y in a0..(1 - x - a0), F2 x y) =
      ∫ x in a0..(1 - 2 * a0), ∫ y in a0..(1 - 2 * a0), F2 x y := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hle] at hx
    exact integral_F2_extend hx
  have hR : (∫ x in a0..(1 - 2 * a0), ∫ y in a0..(1 - x - a0), F1 x y) =
      ∫ x in a0..(1 - 2 * a0), ∫ y in a0..(1 - 2 * a0), F1 x y := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hle] at hx
    exact integral_F1_extend hx
  rw [hL, hR]
  rw [intervalIntegral_intervalIntegral_swap integrableOn_F2_box]
  refine intervalIntegral.integral_congr fun y _ => ?_
  refine intervalIntegral.integral_congr fun x _ => ?_
  exact F1_eq_F2_symm x y

lemma g_eq_three_F1 :
    (∫ x in a0..(1 - 2 * a0), ∫ y in a0..(1 - x - a0), F0 x y) =
      3 * ∫ x in a0..(1 - 2 * a0), ∫ y in a0..(1 - x - a0), F1 x y := by
  have hle : a0 ≤ 1 - 2 * a0 := by unfold a0; norm_num
  have hsplit : (∫ x in a0..(1 - 2 * a0), ∫ y in a0..(1 - x - a0), F0 x y) =
      ∫ x in a0..(1 - 2 * a0), ((∫ y in a0..(1 - x - a0), F1 x y) +
        (∫ y in a0..(1 - x - a0), F2 x y) + (∫ y in a0..(1 - x - a0), F3 x y)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hle] at hx
    exact integral_F0_split hx
  have h32 : (∫ x in a0..(1 - 2 * a0), ∫ y in a0..(1 - x - a0), F3 x y) =
      ∫ x in a0..(1 - 2 * a0), ∫ y in a0..(1 - x - a0), F2 x y := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hle] at hx
    exact integral_F3_eq_F2 hx
  have hi1 := intervalIntegrable_outer_F1
  have hi2 := intervalIntegrable_outer_F2
  have hi3 : IntervalIntegrable (fun x => ∫ y in a0..(1 - x - a0), F3 x y) volume a0 (1 - 2 * a0) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hi2).congr_fun
      (fun x hx => (integral_F3_eq_F2 ⟨hx.1.le, hx.2⟩).symm) measurableSet_Ioc
  rw [hsplit, intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2, h32, outer_F2_eq_F1]
  ring

lemma integral_inv_mul_sub {c u v : ℝ} (hu : 0 < u) (hv : v < c) (huv : u ≤ v) :
    ∫ y in u..v, (y * (c - y))⁻¹ = Real.log (v * (c - u) / (u * (c - v))) / c := by
  have hc : 0 < c := by linarith
  let G := fun y : ℝ => (Real.log y - Real.log (c - y)) / c
  have hderiv : ∀ y ∈ uIcc u v, HasDerivAt G ((y * (c - y))⁻¹) y := by
    intro y hy
    rw [uIcc_of_le huv] at hy
    have hy0 : y ≠ 0 := (hu.trans_le hy.1).ne'
    have hcy0 : c - y ≠ 0 := by linarith [hy.2]
    have hd1 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy0
    have hd2 : HasDerivAt (fun x => Real.log (c - x)) ((c - y)⁻¹ * (-1)) y := by
      have hsub : HasDerivAt (fun x => c - x) (-1) y := (hasDerivAt_id y).const_sub c
      exact (Real.hasDerivAt_log hcy0).comp y hsub
    have hsubd := (hd1.sub hd2).div_const c
    convert hsubd using 1
    field_simp [hy0, hcy0, hc.ne']
    ring
  have hcont : ContinuousOn (fun y : ℝ => (y * (c - y))⁻¹) (uIcc u v) := by
    rw [uIcc_of_le huv]
    refine ContinuousOn.inv₀ (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
    intro y hy
    have hy0 : 0 < y := hu.trans_le hy.1
    have hcy0 : 0 < c - y := by linarith [hy.2]
    exact (mul_pos hy0 hcy0).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hcu : 0 < c - u := by linarith
  have hcv : 0 < c - v := by linarith
  have hv0 : 0 < v := by linarith
  dsimp only [G]
  rw [sub_div, ← sub_div, Real.log_div (mul_pos hv0 hcu).ne' (mul_pos hu hcv).ne',
    Real.log_mul hv0.ne' hcu.ne', Real.log_mul hu.ne' hcv.ne']
  ring

def invPFn (t y : ℝ) : ℝ := (y * (1 - t - y))⁻¹

def gFn (t y : ℝ) : ℝ :=
  if y ≤ 1 - t - a0 ∧ R0 y < R0 t ∧ R0 (1 - t - y) < R0 t then invPFn t y else 0

lemma inner_F1_eval {t : ℝ} (ht : t ∈ Ioo (1 / 3 : ℝ) (2 / 5)) :
    3 * ∫ y in a0..(1 - t - a0), F1 t y = H0 t := by
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  have hta : t ∈ Icc a0 (1 - 2 * a0) := by
    unfold a0
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hR_pos : 0 < R0 t := R0_pos hta
  have hw : w0 t = 10 / 3 - 2 / R0 t := w0_eq_pos ht.1.le ht.2.le
  have hla : a0 ≤ 1 - t - a0 := by unfold a0; linarith [ht.2]
  let A := max a0 (R0 t - t)
  let J := 1 - t - (5 * R0 t - 2) / 3
  have hR_lt_one_sub : R0 t ≤ 1 - t := min_le_left _ _
  have hRt_le_J : R0 t - t ≤ J := by
    dsimp [J]; unfold R0
    rcases min_cases (1 - t) ((2 + 3 * t) / 5) with ⟨hR, hle⟩ | ⟨hR, hlt⟩
    · rw [hR]; linarith
    · rw [hR]; linarith
  have hJ_lt_mid : J < 1 - t - J := by
    dsimp [J]; unfold R0
    rcases min_cases (1 - t) ((2 + 3 * t) / 5) with ⟨hR, hle⟩ | ⟨hR, hlt⟩
    · rw [hR]; linarith [ht.2]
    · rw [hR]; linarith [ht.1]
  have hA_pos : 0 < A := by
    have : 0 < a0 := by unfold a0; norm_num
    exact lt_max_of_lt_left this
  have hA_le_la : A ≤ 1 - t - a0 := by
    dsimp [A]; unfold a0
    refine max_le (by linarith [ht.2]) ?_
    have hRle : R0 t ≤ 1 - t := hR_lt_one_sub
    have ha_lt_t : 53 / 200 ≤ t := by linarith [ht.1]
    linarith
  have hJ_pos : 0 < J := by
    dsimp [J]; unfold R0
    rcases min_cases (1 - t) ((2 + 3 * t) / 5) with ⟨hR, _⟩ | ⟨hR, _⟩
    · rw [hR]; linarith [ht.1]
    · rw [hR]; linarith [ht.2]
  have hJ_lt_la : J < 1 - t - a0 := by
    dsimp [J]; unfold a0 R0
    rcases min_cases (1 - t) ((2 + 3 * t) / 5) with ⟨hR, _⟩ | ⟨hR, _⟩
    · rw [hR]; linarith [ht.2]
    · rw [hR]; linarith [ht.1]
  have ha_pos : 0 < a0 := by unfold a0; norm_num
  have hR_lt_iff (y : ℝ) : R0 y < R0 t ↔ y < 1 - t - J ∨ 1 - t - (R0 t - t) < y := by
    dsimp [J]; unfold R0 at *; rw [min_lt_iff]
    constructor <;> rintro (h | h)
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith
  have hR_sub_lt_iff (y : ℝ) : R0 (1 - t - y) < R0 t ↔ y < R0 t - t ∨ J < y := by
    rw [hR_lt_iff]
    constructor <;> rintro (h | h)
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith
  let invP := invPFn t
  let gfn := gFn t
  have hinv_int {u v : ℝ} (hu : 0 < u) (hv : v < 1 - t) (huv : u ≤ v) :
      IntervalIntegrable invP volume u v := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le huv]
    refine ContinuousOn.inv₀ (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
    intro y hy
    have h1 : 0 < y := hu.trans_le hy.1
    have h2 : 0 < 1 - t - y := by linarith [hy.2]
    exact (mul_pos h1 h2).ne'
  have hF1_eq (y : ℝ) : F1 t y = (w0 t / (6 * t)) * gfn y := by
    unfold F1
    change (if t + y ≤ 1 - a0 ∧ R0 y < R0 t ∧ R0 (1 - t - y) < R0 t then w0 t / (6 * t * y * (1 - t - y)) else 0) =
      w0 t / (6 * t) * gFn t y
    unfold gFn invPFn
    by_cases h1 : t + y ≤ 1 - a0 ∧ R0 y < R0 t ∧ R0 (1 - t - y) < R0 t
    · have h2 : y ≤ 1 - t - a0 ∧ R0 y < R0 t ∧ R0 (1 - t - y) < R0 t :=
        ⟨by linarith [h1.1], h1.2.1, h1.2.2⟩
      rw [if_pos h1, if_pos h2]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    · have nh2 : ¬ (y ≤ 1 - t - a0 ∧ R0 y < R0 t ∧ R0 (1 - t - y) < R0 t) :=
        fun h => h1 ⟨by linarith [h.1], h.2.1, h.2.2⟩
      rw [if_neg h1, if_neg nh2, mul_zero]
  simp_rw [hF1_eq, intervalIntegral.integral_const_mul]
  have h_full_int : ∫ y in a0..(1 - t - a0), invP y =
      2 * Real.log ((1 - t - a0) / a0) / (1 - t) := by
    change ∫ y in a0..(1 - t - a0), (y * (1 - t - y))⁻¹ = _
    rw [integral_inv_mul_sub ha_pos (by linarith [ha_pos]) hla]
    have hrat : (1 - t - a0) * (1 - t - a0) / (a0 * (1 - t - (1 - t - a0))) =
        ((1 - t - a0) / a0) ^ 2 := by
      have ha0 : a0 ≠ 0 := ha_pos.ne'
      have hs : 1 - t - (1 - t - a0) = a0 := by ring
      rw [hs]
      field_simp [ha0]
    rw [hrat, Real.log_pow, Nat.cast_ofNat]
  have hae_fin : ∀ p : ℝ, ∀ᵐ y ∂volume, y ≠ p :=
    fun p => compl_mem_ae_iff.mpr ((Set.finite_singleton p).measure_zero volume)
  by_cases hJA : J ≤ A
  · have hJ_le_a : J ≤ a0 := by
      dsimp [A] at hJA
      by_cases hRa : R0 t - t ≤ a0
      · rw [max_eq_left hRa] at hJA; exact hJA
      · have hRa' : a0 < R0 t - t := lt_of_not_ge hRa
        have ht38 : t < 3 / 8 := by
          have : a0 < (1 - t) - t := lt_of_lt_of_le hRa' (sub_le_sub_right hR_lt_one_sub t)
          unfold a0 at this; linarith
        have hR23 : R0 t = (2 + 3 * t) / 5 := by
          unfold R0; exact min_eq_right (by linarith)
        have hlt : R0 t - t < J := by dsimp [J]; rw [hR23]; linarith
        rw [max_eq_right hRa'.le] at hJA
        linarith
    have hae : ∀ᵐ y ∂volume, y ∈ uIoc a0 (1 - t - a0) → gfn y = invP y := by
      filter_upwards [hae_fin (1 - t - a0)] with y hyne hy
      rw [uIoc_of_le hla] at hy
      have hc1 : y ≤ 1 - t - a0 := hy.2
      have hylt : y < 1 - t - a0 := lt_of_le_of_ne hy.2 hyne
      have hc2 : R0 y < R0 t := (hR_lt_iff y).mpr (Or.inl (by linarith [hylt, hJ_le_a]))
      have hc3 : R0 (1 - t - y) < R0 t := (hR_sub_lt_iff y).mpr (Or.inr (by linarith [hy.1, hJ_le_a]))
      dsimp only [gfn, gFn, invP]
      exact if_pos ⟨hc1, hc2, hc3⟩
    rw [intervalIntegral.integral_congr_ae hae, h_full_int]
    have hratio_le : J * (1 - t - A) / (A * (1 - t - J)) ≤ 1 := by
      have h1tJ : 0 < 1 - t - J := by linarith
      rw [div_le_one (by positivity)]
      nlinarith [hJA, ht1]
    have hratio_pos : 0 < J * (1 - t - A) / (A * (1 - t - J)) := by
      have h1tA : 0 < 1 - t - A := by linarith [hA_le_la, ha_pos]
      have h1tJ : 0 < 1 - t - J := by linarith
      positivity
    have hlog_le : Real.log (J * (1 - t - A) / (A * (1 - t - J))) ≤ 0 :=
      Real.log_nonpos hratio_pos.le hratio_le
    unfold H0
    dsimp only
    change 3 * (w0 t / (6 * t) * (2 * Real.log ((1 - t - a0) / a0) / (1 - t))) =
      (10 / 3 - 2 / R0 t) / (t * (1 - t)) * (Real.log ((1 - t - a0) / a0) -
        max 0 (Real.log (J * (1 - t - A) / (A * (1 - t - J)))))
    rw [max_eq_left hlog_le, sub_zero, hw]
    field_simp [ht0.ne', ht1.ne', hR_pos.ne']
    ring
  · have hAJ : A < J := lt_of_not_ge hJA
    have haA : a0 ≤ A := le_max_left _ _
    have hRtA : R0 t - t ≤ A := le_max_right _ _
    have hc1 : A < 1 - t := by linarith [hA_le_la, ha_pos]
    have hc2 : J < 1 - t := by linarith [hJ_lt_la, ha_pos]
    have hc3 : 1 - t - J < 1 - t - A := by linarith
    have hc4 : 1 - t - A ≤ 1 - t - a0 := by linarith [haA]
    have h1tJ_pos : 0 < 1 - t - J := by linarith
    have h1tA_pos : 0 < 1 - t - A := by linarith
    have hgfn_int {u v : ℝ} (hu : a0 ≤ u) (hv : v ≤ 1 - t - a0) (huv : u ≤ v) :
        IntervalIntegrable gfn volume u v := by
      have hmeas : Measurable gfn := by
        have hm1 : MeasurableSet {y : ℝ | y ≤ 1 - t - a0} := measurableSet_le measurable_id measurable_const
        have hm2 : MeasurableSet {y : ℝ | R0 y < R0 t} := measurableSet_lt continuous_R0.measurable measurable_const
        have hm3 : MeasurableSet {y : ℝ | R0 (1 - t - y) < R0 t} :=
          measurableSet_lt (continuous_R0.comp (continuous_const.sub continuous_id)).measurable measurable_const
        have hmi : Measurable invP := (measurable_id.mul (measurable_const.sub measurable_id)).inv
        have hEq : gfn = fun y => if y ≤ 1 - t - a0 ∧ R0 y < R0 t ∧ R0 (1 - t - y) < R0 t then invP y else 0 := rfl
        rw [hEq]
        exact Measurable.ite (hm1.inter (hm2.inter hm3)) hmi measurable_const
      have hfin : volume (uIoc u v) < ⊤ := by
        rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top
      have hfm : IsFiniteMeasure (volume.restrict (uIoc u v)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
      refine Integrable.of_bound hmeas.aestronglyMeasurable (a0 ^ 2)⁻¹ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      dsimp only [gfn, gFn]
      split_ifs with h
      · have h1 : a0 ≤ y := hu.trans hy.1.le
        have h2 : a0 ≤ 1 - t - y := by linarith [h.1]
        have hpos : 0 < invP y := inv_pos.mpr (mul_pos (ha_pos.trans_le h1) (ha_pos.trans_le h2))
        rw [Real.norm_of_nonneg hpos.le]
        dsimp only [invP, invPFn]
        exact inv_anti₀ (pow_pos ha_pos 2) (by nlinarith)
      · rw [norm_zero]; positivity
    have hint1 := hgfn_int (u := a0) (v := A) le_rfl hA_le_la haA
    have hint2 := hgfn_int (u := A) (v := J) haA hJ_lt_la.le hAJ.le
    have hint3 := hgfn_int (u := J) (v := 1 - t - J) (by linarith) (by linarith [hJ_lt_mid, hAJ]) hJ_lt_mid.le
    have hint4 := hgfn_int (u := 1 - t - J) (v := 1 - t - A) (by linarith) hc4 hc3.le
    have hint5 := hgfn_int (u := 1 - t - A) (v := 1 - t - a0) (by linarith) le_rfl hc4
    have hsplit : ∫ y in a0..(1 - t - a0), gfn y =
        (∫ y in a0..A, gfn y) + (∫ y in A..J, gfn y) + (∫ y in J..(1 - t - J), gfn y) +
        (∫ y in (1 - t - J)..(1 - t - A), gfn y) + (∫ y in (1 - t - A)..(1 - t - a0), gfn y) := by
      have s12 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have s123 := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
      have s1234 := intervalIntegral.integral_add_adjacent_intervals ((hint1.trans hint2).trans hint3) hint4
      have s12345 := intervalIntegral.integral_add_adjacent_intervals (((hint1.trans hint2).trans hint3).trans hint4) hint5
      linarith
    have h_p1 : ∫ y in a0..A, gfn y = ∫ y in a0..A, invP y := by
      rcases haA.eq_or_lt with hEq | hLt
      · rw [← hEq, intervalIntegral.integral_same, intervalIntegral.integral_same]
      · refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hae_fin A] with y hyne hy
        rw [uIoc_of_le haA] at hy
        have hyA_lt : y < A := lt_of_le_of_ne hy.2 hyne
        have hc1' : y ≤ 1 - t - a0 := hy.2.trans hA_le_la
        have hc2' : R0 y < R0 t := (hR_lt_iff y).mpr (Or.inl (by linarith [hy.2, hAJ, hJ_lt_mid]))
        have hc3' : R0 (1 - t - y) < R0 t := (hR_sub_lt_iff y).mpr (Or.inl (by
          rcases max_cases a0 (R0 t - t) with ⟨hmax, _⟩ | ⟨hmax, _⟩
          · exfalso; linarith [hLt, hmax]
          · linarith [hyA_lt, hmax]))
        dsimp only [gfn, gFn, invP]; exact if_pos ⟨hc1', hc2', hc3'⟩
    have h_p2 : ∫ y in A..J, gfn y = 0 := by
      trans ∫ _ in A..J, (0 : ℝ)
      · refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => ?_)
        rw [uIoc_of_le hAJ.le] at hy
        have hnot : ¬ (y ≤ 1 - t - a0 ∧ R0 y < R0 t ∧ R0 (1 - t - y) < R0 t) := fun h => by
          have : ¬ R0 (1 - t - y) < R0 t := by
            rw [hR_sub_lt_iff]; push Not
            exact ⟨hRtA.trans hy.1.le, hy.2⟩
          exact this h.2.2
        dsimp only [gfn, gFn]; exact if_neg hnot
      · exact intervalIntegral.integral_zero
    have h_p3 : ∫ y in J..(1 - t - J), gfn y = ∫ y in J..(1 - t - J), invP y := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_fin (1 - t - J)] with y hyne hy
      rw [uIoc_of_le hJ_lt_mid.le] at hy
      have hy_lt : y < 1 - t - J := lt_of_le_of_ne hy.2 hyne
      have hc1' : y ≤ 1 - t - a0 := by linarith [hy.2, hc3, hc4]
      have hc2' : R0 y < R0 t := (hR_lt_iff y).mpr (Or.inl hy_lt)
      have hc3' : R0 (1 - t - y) < R0 t := (hR_sub_lt_iff y).mpr (Or.inr hy.1)
      dsimp only [gfn, gFn, invP]; exact if_pos ⟨hc1', hc2', hc3'⟩
    have h_p4 : ∫ y in (1 - t - J)..(1 - t - A), gfn y = 0 := by
      rw [← intervalIntegral.integral_zero (a := 1 - t - J) (b := 1 - t - A)]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => ?_)
      rw [uIoc_of_le hc3.le] at hy
      have hnot : ¬ (y ≤ 1 - t - a0 ∧ R0 y < R0 t ∧ R0 (1 - t - y) < R0 t) := fun h => by
        have : ¬ R0 y < R0 t := by
          rw [hR_lt_iff]; push Not
          exact ⟨hy.1.le, by linarith [hy.2, hRtA]⟩
        exact this h.2.1
      dsimp only [gfn, gFn]; exact if_neg hnot
    have h_p5 : ∫ y in (1 - t - A)..(1 - t - a0), gfn y = ∫ y in (1 - t - A)..(1 - t - a0), invP y := by
      rcases haA.eq_or_lt with hEq | hLt
      · rw [← hEq, intervalIntegral.integral_same, intervalIntegral.integral_same]
      · refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => ?_)
        rw [uIoc_of_le hc4] at hy
        have hc1' : y ≤ 1 - t - a0 := hy.2
        have hc2' : R0 y < R0 t := (hR_lt_iff y).mpr (Or.inr (by
          rcases max_cases a0 (R0 t - t) with ⟨hmax, _⟩ | ⟨hmax, _⟩
          · exfalso; linarith [hLt, hmax]
          · linarith [hy.1, hmax]))
        have hc3' : R0 (1 - t - y) < R0 t := (hR_sub_lt_iff y).mpr (Or.inr (by linarith [hy.1, hc3, hJ_lt_mid]))
        dsimp only [gfn, gFn, invP]; exact if_pos ⟨hc1', hc2', hc3'⟩
    have hi_inv1 := hinv_int (u := a0) (v := A) ha_pos (by linarith [hA_le_la, ha_pos]) haA
    have hi_inv2 := hinv_int (u := A) (v := J) hA_pos (by linarith [hJ_lt_la, ha_pos]) hAJ.le
    have hi_inv3 := hinv_int (u := J) (v := 1 - t - J) hJ_pos (by linarith [hJ_lt_mid, hJ_lt_la, ha_pos]) hJ_lt_mid.le
    have hi_inv4 := hinv_int (u := 1 - t - J) (v := 1 - t - A) h1tJ_pos (by linarith [hc4, ha_pos]) hc3.le
    have hi_inv5 := hinv_int (u := 1 - t - A) (v := 1 - t - a0) h1tA_pos (by linarith [ha_pos]) hc4
    have h_full_split : ∫ y in a0..(1 - t - a0), invP y =
        (∫ y in a0..A, invP y) + (∫ y in A..J, invP y) + (∫ y in J..(1 - t - J), invP y) +
        (∫ y in (1 - t - J)..(1 - t - A), invP y) + (∫ y in (1 - t - A)..(1 - t - a0), invP y) := by
      have s12 := intervalIntegral.integral_add_adjacent_intervals hi_inv1 hi_inv2
      have s34 := intervalIntegral.integral_add_adjacent_intervals hi_inv3 hi_inv4
      have s1234 := intervalIntegral.integral_add_adjacent_intervals (hi_inv1.trans hi_inv2) (hi_inv3.trans hi_inv4)
      have s12345 := intervalIntegral.integral_add_adjacent_intervals ((hi_inv1.trans hi_inv2).trans (hi_inv3.trans hi_inv4)) hi_inv5
      linarith
    have h_sub1 : ∫ y in A..J, invP y =
        Real.log (J * (1 - t - A) / (A * (1 - t - J))) / (1 - t) :=
      integral_inv_mul_sub hA_pos (by linarith [hJ_lt_la, ha_pos]) hAJ.le
    have h_sub2 : ∫ y in (1 - t - J)..(1 - t - A), invP y =
        Real.log (J * (1 - t - A) / (A * (1 - t - J))) / (1 - t) := by
      change ∫ y in (1 - t - J)..(1 - t - A), (y * (1 - t - y))⁻¹ = _
      rw [integral_inv_mul_sub h1tJ_pos (by linarith [hc4, ha_pos]) hc3.le]
      congr 2
      have hs1 : 1 - t - (1 - t - J) = J := by ring
      have hs2 : 1 - t - (1 - t - A) = A := by ring
      rw [hs1, hs2]
      ring
    have h_eval : ∫ y in a0..(1 - t - a0), gfn y =
        2 / (1 - t) * (Real.log ((1 - t - a0) / a0) -
          Real.log (J * (1 - t - A) / (A * (1 - t - J)))) := by
      have hlin : ∫ y in a0..(1 - t - a0), gfn y =
          (∫ y in a0..(1 - t - a0), invP y) -
            2 * (Real.log (J * (1 - t - A) / (A * (1 - t - J))) / (1 - t)) := by
        linarith [hsplit, h_p1, h_p2, h_p3, h_p4, h_p5, h_full_split, h_sub1, h_sub2]
      rw [hlin, h_full_int]
      ring
    have hratio_gt : 1 < J * (1 - t - A) / (A * (1 - t - J)) := by
      rw [one_lt_div (by positivity)]
      nlinarith [hAJ, ht1]
    have hlog_pos : 0 ≤ Real.log (J * (1 - t - A) / (A * (1 - t - J))) :=
      (Real.log_pos hratio_gt).le
    rw [h_eval]
    unfold H0
    dsimp only
    change 3 * (w0 t / (6 * t) * (2 / (1 - t) * (Real.log ((1 - t - a0) / a0) -
        Real.log (J * (1 - t - A) / (A * (1 - t - J)))))) =
      (10 / 3 - 2 / R0 t) / (t * (1 - t)) * (Real.log ((1 - t - a0) / a0) -
        max 0 (Real.log (J * (1 - t - A) / (A * (1 - t - J)))))
    rw [max_eq_right hlog_pos, hw]
    field_simp [ht0.ne', ht1.ne', hR_pos.ne']
    ring

lemma partA_identity :
    (∫ x in a0..(1 - 2 * a0), ∫ y in a0..(1 - x - a0), F0 x y) =
      ∫ t in (1 / 3 : ℝ)..(2 / 5 : ℝ), H0 t := by
  rw [g_eq_three_F1]
  have h1 : a0 ≤ (1 / 3 : ℝ) := by unfold a0; norm_num
  have h2 : (1 / 3 : ℝ) ≤ (2 / 5 : ℝ) := by norm_num
  have h3 : (2 / 5 : ℝ) ≤ 1 - 2 * a0 := by unfold a0; norm_num
  have hi_full := intervalIntegrable_outer_F1
  have hi12 : IntervalIntegrable (fun x => ∫ y in a0..(1 - x - a0), F1 x y) volume a0 (2 / 5) :=
    hi_full.mono_set (by rw [uIcc_of_le (h1.trans (h2.trans h3)), uIcc_of_le (h1.trans h2)]; exact Icc_subset_Icc le_rfl h3)
  have hi1 : IntervalIntegrable (fun x => ∫ y in a0..(1 - x - a0), F1 x y) volume a0 (1 / 3) :=
    hi_full.mono_set (by rw [uIcc_of_le (h1.trans (h2.trans h3)), uIcc_of_le h1]; exact Icc_subset_Icc le_rfl (h2.trans h3))
  have hi2 : IntervalIntegrable (fun x => ∫ y in a0..(1 - x - a0), F1 x y) volume (1 / 3) (2 / 5) :=
    hi_full.mono_set (by rw [uIcc_of_le (h1.trans (h2.trans h3)), uIcc_of_le h2]; exact Icc_subset_Icc h1 h3)
  have hi3 : IntervalIntegrable (fun x => ∫ y in a0..(1 - x - a0), F1 x y) volume (2 / 5) (1 - 2 * a0) :=
    hi_full.mono_set (by rw [uIcc_of_le (h1.trans (h2.trans h3)), uIcc_of_le h3]; exact Icc_subset_Icc (h1.trans h2) le_rfl)
  have hz1 : ∫ x in a0..(1 / 3 : ℝ), ∫ y in a0..(1 - x - a0), F1 x y = 0 := by
    rw [← intervalIntegral.integral_zero (a := a0) (b := (1 / 3 : ℝ))]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h1] at hx
    have hw : w0 x = 0 := w0_eq_zero ⟨hx.1, hx.2.trans (h2.trans h3)⟩ (Or.inl hx.2)
    have hf : ∀ y, F1 x y = 0 := fun y => by simp [F1, hw]
    simp_rw [hf, intervalIntegral.integral_zero]
  have hz3 : ∫ x in (2 / 5 : ℝ)..(1 - 2 * a0), ∫ y in a0..(1 - x - a0), F1 x y = 0 := by
    rw [← intervalIntegral.integral_zero (a := (2 / 5 : ℝ)) (b := 1 - 2 * a0)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h3] at hx
    have hw : w0 x = 0 := w0_eq_zero ⟨(h1.trans h2).trans hx.1, hx.2⟩ (Or.inr hx.1)
    have hf : ∀ y, F1 x y = 0 := fun y => by simp [F1, hw]
    simp_rw [hf, intervalIntegral.integral_zero]
  have hsplit : (∫ x in a0..(1 - 2 * a0), ∫ y in a0..(1 - x - a0), F1 x y) =
      ∫ x in (1 / 3 : ℝ)..(2 / 5 : ℝ), ∫ y in a0..(1 - x - a0), F1 x y := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals hi12 hi3
    have s2 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linarith
  rw [hsplit, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hbad : Set.Finite ({(1 / 3 : ℝ), (2 / 5 : ℝ)} : Set ℝ) := by simp
  filter_upwards [compl_mem_ae_iff.mpr (hbad.measure_zero volume)] with t hne ht
  rw [uIoc_of_le h2] at ht
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  exact inner_F1_eval ⟨ht.1, lt_of_le_of_ne ht.2 hne.2⟩

-- Part B: Rational lower bound and certified 960-cell Riemann sum

def logLB (x : ℝ) : ℝ :=
  let u := (x - 1) / (x + 1)
  2 * u + 2 / 3 * u ^ 3

lemma logLB_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ logLB x := by
  unfold logLB
  have hu : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) (by linarith)
  positivity

lemma logLB_le_log {x : ℝ} (hx : 1 ≤ x) : logLB x ≤ Real.log x := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp [logLB]
  let g := fun y : ℝ => Real.log y - logLB y
  have hderiv : ∀ y ∈ Ioo (1 : ℝ) x, HasDerivAt g ((y - 1) ^ 4 / (y * (y + 1) ^ 4)) y := by
    intro y hy
    have hy0 : (y : ℝ) ≠ 0 := (by linarith [hy.1] : (0 : ℝ) < y).ne'
    have hy1 : y + 1 ≠ 0 := by linarith [hy.1]
    have hd_log : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy0
    have hd_u : HasDerivAt (fun z : ℝ => (z - 1) / (z + 1)) (2 / (y + 1) ^ 2) y := by
      have h := ((hasDerivAt_id' y).sub_const 1).div ((hasDerivAt_id' y).add_const 1) hy1
      convert h using 1
      field_simp [hy1]
      ring
    have hd_u3 : HasDerivAt (fun z : ℝ => ((z - 1) / (z + 1)) ^ 3)
        (3 * ((y - 1) / (y + 1)) ^ 2 * (2 / (y + 1) ^ 2)) y :=
      hd_u.pow 3
    have hd_lb : HasDerivAt logLB
        (2 * (2 / (y + 1) ^ 2) + 2 / 3 * (3 * ((y - 1) / (y + 1)) ^ 2 * (2 / (y + 1) ^ 2))) y :=
      (hd_u.const_mul 2).add (hd_u3.const_mul (2 / 3))
    have hsub := hd_log.sub hd_lb
    convert hsub using 1
    field_simp [hy0, hy1]
    ring
  have hcont : ContinuousOn g (Icc 1 x) := by
    have hc : ContinuousOn (fun y : ℝ => (y - 1) / (y + 1)) (Icc 1 x) :=
      (continuousOn_id.sub continuousOn_const).div (continuousOn_id.add continuousOn_const)
        (fun y hy => (by linarith [hy.1] : (0 : ℝ) < y + 1).ne')
    have hclb : ContinuousOn logLB (Icc 1 x) := by
      have hEq : logLB = fun y : ℝ => 2 * ((y - 1) / (y + 1)) + 2 / 3 * ((y - 1) / (y + 1)) ^ 3 := rfl
      rw [hEq]
      exact (continuousOn_const.mul hc).add (continuousOn_const.mul (hc.pow 3))
    exact (continuousOn_log.mono (fun y hy => (by linarith [hy.1] : (0 : ℝ) < y).ne')).sub hclb
  have hmono : MonotoneOn g (Icc 1 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 x) hcont ?_ ?_
    · rw [interior_Icc]
      exact fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [(hderiv y hy).deriv]
      have hy0 : 0 < y := by linarith [hy.1]
      positivity
  have h0 := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  have hg1 : g 1 = 0 := by simp [g, logLB]
  linarith

lemma logLB_mono : MonotoneOn logLB (Ici (1 : ℝ)) := by
  intro x hx y hy hxy
  unfold logLB
  have hx1 : 0 < x + 1 := by linarith [mem_Ici.mp hx]
  have hy1 : 0 < y + 1 := by linarith [mem_Ici.mp hy]
  have hu_le : (x - 1) / (x + 1) ≤ (y - 1) / (y + 1) := by
    rw [div_le_div_iff₀ hx1 hy1]
    nlinarith
  have hu_nonneg : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith [mem_Ici.mp hx]) hx1.le
  have hpow : ((x - 1) / (x + 1)) ^ 3 ≤ ((y - 1) / (y + 1)) ^ 3 :=
    pow_le_pow_left₀ hu_nonneg hu_le 3
  linarith

def P1 (t : ℝ) : ℝ := (10 / 3 - 10 / (2 + 3 * t)) / (t * (1 - t))
def P2 (t : ℝ) : ℝ := (10 / 3 - 2 / (1 - t)) / (t * (1 - t))
def Q1 (t : ℝ) : ℝ := 2 * t * (1 - t - a0) / (3 * a0 * (1 - 2 * t))
def Q2 (t : ℝ) : ℝ := t / (1 - 2 * t)
def Q3 (t : ℝ) : ℝ := (1 - t - a0) / a0
def Q5 (t : ℝ) : ℝ := (3 - 5 * t) / (2 * t)

lemma P1_nonneg {t : ℝ} (ht : t ∈ Icc (1 / 3 : ℝ) (3 / 8 : ℝ)) : 0 ≤ P1 t := by
  unfold P1
  have h1 : 0 < t := by linarith [ht.1]
  have h2 : 0 < 1 - t := by linarith [ht.2]
  have h3 : 10 / (2 + 3 * t) ≤ 10 / 3 := by
    rw [div_le_div_iff₀ (by linarith [ht.1]) (by norm_num)]
    linarith [ht.1]
  exact div_nonneg (sub_nonneg.mpr h3) (mul_pos h1 h2).le

lemma P2_nonneg {t : ℝ} (ht : t ∈ Icc (3 / 8 : ℝ) (2 / 5 : ℝ)) : 0 ≤ P2 t := by
  unfold P2
  have h1 : 0 < t := by linarith [ht.1]
  have h2 : 0 < 1 - t := by linarith [ht.2]
  have h3 : 2 / (1 - t) ≤ 10 / 3 := by
    rw [div_le_div_iff₀ h2 (by norm_num)]
    linarith [ht.2]
  exact div_nonneg (sub_nonneg.mpr h3) (mul_pos h1 h2).le

lemma P1_mono : MonotoneOn P1 (Icc (1 / 3 : ℝ) (3 / 8 : ℝ)) := by
  have hcont : ContinuousOn P1 (Icc (1 / 3 : ℝ) (3 / 8 : ℝ)) := by
    unfold P1
    refine ContinuousOn.div (ContinuousOn.sub continuousOn_const (ContinuousOn.div continuousOn_const
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun t ht => (by linarith [ht.1] : (0 : ℝ) < 2 + 3 * t).ne')))
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      (fun t ht => mul_ne_zero (by linarith [ht.1] : (0 : ℝ) < t).ne'
        (by linarith [ht.2] : (0 : ℝ) < 1 - t).ne')
  have hderiv : ∀ t ∈ Ioo (1 / 3 : ℝ) (3 / 8 : ℝ),
      HasDerivAt P1 (10 * (2 + 2 * t - 12 * t ^ 2 + 18 * t ^ 3) /
        (3 * (2 + 3 * t) ^ 2 * t ^ 2 * (1 - t) ^ 2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h23t : 2 + 3 * t ≠ 0 := by linarith [ht.1]
    have hd0 : HasDerivAt (fun z : ℝ => 2 + 3 * z) 3 t :=
      (((hasDerivAt_id' t).const_mul 3).const_add 2).congr_deriv (by ring)
    have hd_num : HasDerivAt (fun z : ℝ => 10 / 3 - 10 / (2 + 3 * z))
        (30 / (2 + 3 * t) ^ 2) t := by
      have hd_div := (hasDerivAt_const t (10 : ℝ)).div hd0 h23t
      have hsub := (hasDerivAt_const t (10 / 3 : ℝ)).sub hd_div
      exact hsub.congr_deriv (by field_simp [h23t]; ring)
    have hd_den : HasDerivAt (fun z : ℝ => z * (1 - z)) (1 - 2 * t) t := by
      have h := (hasDerivAt_id' t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))
      exact h.congr_deriv (by simp; ring)
    have hP1_eq : P1 = (fun z : ℝ => 10 / 3 - 10 / (2 + 3 * z)) / fun z : ℝ => z * (1 - z) := by
      ext z; rfl
    rw [hP1_eq]
    exact (hd_num.div hd_den (mul_ne_zero ht0 ht1)).congr_deriv
      (by field_simp [ht0, ht1, h23t]; ring)
  refine monotoneOn_of_deriv_nonneg (convex_Icc (1 / 3) (3 / 8)) hcont ?_ ?_
  · rw [interior_Icc]
    exact fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hderiv t ht).deriv]
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h2 : t ^ 2 ≤ 9 / 64 := by nlinarith [ht.1, ht.2]
    have hnum : 0 ≤ 2 + 2 * t - 12 * t ^ 2 + 18 * t ^ 3 := by
      have : 0 ≤ t ^ 3 := by positivity
      linarith
    positivity

lemma P2_anti : AntitoneOn P2 (Icc (3 / 8 : ℝ) (2 / 5 : ℝ)) := by
  have hcont : ContinuousOn (fun z => -P2 z) (Icc (3 / 8 : ℝ) (2 / 5 : ℝ)) := by
    unfold P2
    refine ContinuousOn.neg ?_
    refine ContinuousOn.div (ContinuousOn.sub continuousOn_const (ContinuousOn.div continuousOn_const
      (continuousOn_const.sub continuousOn_id) (fun t ht => (by linarith [ht.2] : (0 : ℝ) < 1 - t).ne')))
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      (fun t ht => mul_ne_zero (by linarith [ht.1] : (0 : ℝ) < t).ne'
        (by linarith [ht.2] : (0 : ℝ) < 1 - t).ne')
  have hderiv : ∀ t ∈ Ioo (3 / 8 : ℝ) (2 / 5 : ℝ),
      HasDerivAt (fun z => -P2 z) (4 * (5 * t ^ 2 - 3 * t + 1) / (3 * t ^ 2 * (1 - t) ^ 3)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd0 : HasDerivAt (fun z : ℝ => 1 - z) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hd_num : HasDerivAt (fun z : ℝ => 10 / 3 - 2 / (1 - z))
        (-2 / (1 - t) ^ 2) t := by
      have hd_div := (hasDerivAt_const t (2 : ℝ)).div hd0 ht1
      have hsub := (hasDerivAt_const t (10 / 3 : ℝ)).sub hd_div
      exact hsub.congr_deriv (by field_simp [ht1]; ring)
    have hd_den : HasDerivAt (fun z : ℝ => z * (1 - z)) (1 - 2 * t) t := by
      have h := (hasDerivAt_id' t).mul hd0
      exact h.congr_deriv (by ring)
    have hP2_eq : (fun z : ℝ => -P2 z) =
        -((fun z : ℝ => 10 / 3 - 2 / (1 - z)) / fun z : ℝ => z * (1 - z)) := by
      ext z; rfl
    rw [hP2_eq]
    exact (hd_num.div hd_den (mul_ne_zero ht0 ht1)).neg.congr_deriv
      (by field_simp [ht0, ht1]; ring)
  have hmono : MonotoneOn (fun z => -P2 z) (Icc (3 / 8 : ℝ) (2 / 5 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (3 / 8) (2 / 5)) hcont ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hderiv t ht).deriv]
      have ht0 : 0 < t := by linarith [ht.1]
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      have hsq : 0 ≤ 5 * t ^ 2 - 3 * t + 1 := by nlinarith
      positivity
  intro x hx y hy hxy
  exact neg_le_neg_iff.mp (hmono hx hy hxy)

lemma Q1_mono : MonotoneOn Q1 (Icc (1 / 3 : ℝ) (27 / 80 : ℝ)) := by
  intro u hu v hv huv
  unfold Q1 a0
  have hu2 : 0 < 1 - 2 * u := by linarith [hu.2]
  have hv2 : 0 < 1 - 2 * v := by linarith [hv.2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0 ≤ (v - u) * (147 / 200 - u - v + 2 * u * v) := by
    have hpos : 0 ≤ 147 / 200 - u - v + 2 * u * v := by nlinarith [hu.2, hv.2]
    exact mul_nonneg (sub_nonneg.mpr huv) hpos
  linarith

lemma Q1_ge_one {t : ℝ} (ht : t ∈ Icc (1 / 3 : ℝ) (27 / 80 : ℝ)) : 1 ≤ Q1 t := by
  unfold Q1 a0
  have h2t : 0 < 1 - 2 * t := by linarith [ht.2]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [ht.1, ht.2]

lemma Q2_mono : MonotoneOn Q2 (Icc (27 / 80 : ℝ) (147 / 400 : ℝ)) := by
  intro u hu v hv huv
  unfold Q2
  rw [div_le_div_iff₀ (by linarith [hu.2]) (by linarith [hv.2])]
  nlinarith

lemma Q2_ge_one {t : ℝ} (ht : t ∈ Icc (27 / 80 : ℝ) (147 / 400 : ℝ)) : 1 ≤ Q2 t := by
  unfold Q2
  rw [le_div_iff₀ (by linarith [ht.2])]
  linarith [ht.1]

lemma Q3_anti : AntitoneOn Q3 (Icc (147 / 400 : ℝ) (159 / 400 : ℝ)) := by
  intro u hu v hv huv
  unfold Q3 a0
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  linarith

lemma Q3_ge_one {t : ℝ} (ht : t ∈ Icc (147 / 400 : ℝ) (159 / 400 : ℝ)) : 1 ≤ Q3 t := by
  unfold Q3 a0
  rw [le_div_iff₀ (by norm_num)]
  linarith [ht.2]

lemma Q5_anti : AntitoneOn Q5 (Icc (159 / 400 : ℝ) (2 / 5 : ℝ)) := by
  intro u hu v hv huv
  unfold Q5
  rw [div_le_div_iff₀ (by linarith [hv.1]) (by linarith [hu.1])]
  nlinarith

lemma Q5_ge_one {t : ℝ} (ht : t ∈ Icc (159 / 400 : ℝ) (2 / 5 : ℝ)) : 1 ≤ Q5 t := by
  unfold Q5
  rw [le_div_iff₀ (by linarith [ht.1])]
  linarith [ht.2]

lemma H0_seg1 {t : ℝ} (ht : t ∈ Icc (1 / 3 : ℝ) (27 / 80 : ℝ)) :
    H0 t = P1 t * Real.log (Q1 t) := by
  have hR : R0 t = (2 + 3 * t) / 5 := min_eq_right (by linarith [ht.2])
  unfold H0 P1 Q1
  dsimp only
  rw [hR]
  have h10 : 10 / 3 - 2 / ((2 + 3 * t) / 5) = 10 / 3 - 10 / (2 + 3 * t) := by
    have h23 : 2 + 3 * t ≠ 0 := by linarith [ht.1]
    field_simp [h23]; ring
  have hA : max a0 ((2 + 3 * t) / 5 - t) = (2 + 3 * t) / 5 - t := by
    unfold a0; exact max_eq_right (by linarith [ht.2])
  have hJ : 1 - t - (5 * ((2 + 3 * t) / 5) - 2) / 3 = 1 - 2 * t := by ring
  rw [h10, hA, hJ]
  have hgt : 1 ≤ (1 - 2 * t) * (1 - t - ((2 + 3 * t) / 5 - t)) /
      (((2 + 3 * t) / 5 - t) * (1 - t - (1 - 2 * t))) := by
    have ht0 : 0 < t := by linarith [ht.1]
    have hden : 0 < (2 + 3 * t) / 5 - t := by linarith [ht.2]
    have hsub : 0 < 1 - t - (1 - 2 * t) := by linarith [ht.1]
    rw [le_div_iff₀ (mul_pos hden hsub)]
    nlinarith [ht.2]
  have hlog0 : 0 ≤ Real.log ((1 - 2 * t) * (1 - t - ((2 + 3 * t) / 5 - t)) /
      (((2 + 3 * t) / 5 - t) * (1 - t - (1 - 2 * t)))) := Real.log_nonneg hgt
  rw [max_eq_right hlog0]
  have ha0 : a0 ≠ 0 := by unfold a0; norm_num
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have h12t : 0 < 1 - 2 * t := by linarith [ht.2]
  have h1ta : 0 < 1 - t - a0 := by unfold a0; linarith [ht.2]
  have hfrac : (1 - 2 * t) * (1 - t - ((2 + 3 * t) / 5 - t)) /
      (((2 + 3 * t) / 5 - t) * (1 - t - (1 - 2 * t))) = 3 * (1 - 2 * t) / (2 * t) := by
    rw [show 1 - t - ((2 + 3 * t) / 5 - t) = (3 - 3 * t) / 5 by ring,
      show (2 + 3 * t) / 5 - t = (2 - 2 * t) / 5 by ring,
      show 1 - t - (1 - 2 * t) = t by ring]
    field_simp [ht0, show (1 - t : ℝ) ≠ 0 by linarith [ht.2]]
  rw [hfrac, ← Real.log_div (by positivity) (by positivity)]
  congr 1
  congr 1
  field_simp [ha0, ht0, h12t.ne']

lemma H0_seg2 {t : ℝ} (ht : t ∈ Icc (27 / 80 : ℝ) (147 / 400 : ℝ)) :
    H0 t = P1 t * Real.log (Q2 t) := by
  have hR : R0 t = (2 + 3 * t) / 5 := min_eq_right (by linarith [ht.2])
  unfold H0 P1 Q2
  dsimp only
  rw [hR]
  have h10 : 10 / 3 - 2 / ((2 + 3 * t) / 5) = 10 / 3 - 10 / (2 + 3 * t) := by
    have h23 : 2 + 3 * t ≠ 0 := by linarith [ht.1]
    field_simp [h23]; ring
  have hA : max a0 ((2 + 3 * t) / 5 - t) = a0 := by
    unfold a0; exact max_eq_left (by linarith [ht.1])
  have hJ : 1 - t - (5 * ((2 + 3 * t) / 5) - 2) / 3 = 1 - 2 * t := by ring
  rw [h10, hA, hJ]
  have hgt : 1 ≤ (1 - 2 * t) * (1 - t - a0) / (a0 * (1 - t - (1 - 2 * t))) := by
    have ht0 : 0 < t := by linarith [ht.1]
    have ha0 : 0 < a0 := by unfold a0; norm_num
    have hsub : 0 < 1 - t - (1 - 2 * t) := by linarith [ht.1]
    rw [le_div_iff₀ (mul_pos ha0 hsub)]
    unfold a0; nlinarith [ht.2]
  have hlog0 : 0 ≤ Real.log ((1 - 2 * t) * (1 - t - a0) / (a0 * (1 - t - (1 - 2 * t)))) :=
    Real.log_nonneg hgt
  rw [max_eq_right hlog0]
  have ha0 : 0 < a0 := by unfold a0; norm_num
  have ht0 : 0 < t := by linarith [ht.1]
  have h12t : 0 < 1 - 2 * t := by linarith [ht.2]
  have h1ta : 0 < 1 - t - a0 := by unfold a0; linarith [ht.2]
  have hfrac : (1 - 2 * t) * (1 - t - a0) / (a0 * (1 - t - (1 - 2 * t))) =
      (1 - 2 * t) * (1 - t - a0) / (a0 * t) := by ring
  rw [hfrac, ← Real.log_div (by positivity) (by positivity)]
  congr 1
  congr 1
  field_simp [ha0.ne', ht0.ne', h12t.ne', h1ta.ne']

lemma H0_seg3 {t : ℝ} (ht : t ∈ Icc (147 / 400 : ℝ) (3 / 8 : ℝ)) :
    H0 t = P1 t * Real.log (Q3 t) := by
  have hR : R0 t = (2 + 3 * t) / 5 := min_eq_right (by linarith [ht.2])
  unfold H0 P1 Q3
  dsimp only
  rw [hR]
  have h10 : 10 / 3 - 2 / ((2 + 3 * t) / 5) = 10 / 3 - 10 / (2 + 3 * t) := by
    have h23 : 2 + 3 * t ≠ 0 := by linarith [ht.1]
    field_simp [h23]; ring
  have hA : max a0 ((2 + 3 * t) / 5 - t) = a0 := by
    unfold a0; exact max_eq_left (by linarith [ht.1])
  have hJ : 1 - t - (5 * ((2 + 3 * t) / 5) - 2) / 3 = 1 - 2 * t := by ring
  rw [h10, hA, hJ]
  have hle : (1 - 2 * t) * (1 - t - a0) / (a0 * (1 - t - (1 - 2 * t))) ≤ 1 := by
    have ht0 : 0 < t := by linarith [ht.1]
    have ha0 : 0 < a0 := by unfold a0; norm_num
    have hsub : 0 < 1 - t - (1 - 2 * t) := by linarith [ht.1]
    rw [div_le_one (mul_pos ha0 hsub)]
    unfold a0
    rw [show 1 - t - (1 - 2 * t) = t by ring]
    exact mul_le_mul (by linarith [ht.1]) (by linarith [ht.1]) (by linarith [ht.2]) (by norm_num)
  have hpos : 0 < (1 - 2 * t) * (1 - t - a0) / (a0 * (1 - t - (1 - 2 * t))) := by
    have ht0 : 0 < t := by linarith [ht.1]
    have ha0 : 0 < a0 := by unfold a0; norm_num
    have h12t : 0 < 1 - 2 * t := by linarith [ht.2]
    have h1ta : 0 < 1 - t - a0 := by unfold a0; linarith [ht.2]
    have hs : 1 - t - (1 - 2 * t) = t := by ring
    rw [hs]; positivity
  rw [max_eq_left (Real.log_nonpos hpos.le hle), sub_zero]

lemma H0_seg4 {t : ℝ} (ht : t ∈ Icc (3 / 8 : ℝ) (159 / 400 : ℝ)) :
    H0 t = P2 t * Real.log (Q3 t) := by
  have hR : R0 t = 1 - t := min_eq_left (by linarith [ht.1])
  unfold H0 P2 Q3
  dsimp only
  rw [hR]
  have hA : max a0 (1 - t - t) = a0 := by
    unfold a0; exact max_eq_left (by linarith [ht.1])
  have hJ : 1 - t - (5 * (1 - t) - 2) / 3 = 2 * t / 3 := by ring
  rw [hA, hJ]
  have hle : 2 * t / 3 * (1 - t - a0) / (a0 * (1 - t - 2 * t / 3)) ≤ 1 := by
    have ha0 : 0 < a0 := by unfold a0; norm_num
    have hden : 0 < 1 - t - 2 * t / 3 := by linarith [ht.2]
    rw [div_le_one (by positivity)]
    unfold a0; nlinarith [ht.2]
  have hpos : 0 < 2 * t / 3 * (1 - t - a0) / (a0 * (1 - t - 2 * t / 3)) := by
    have ha0 : 0 < a0 := by unfold a0; norm_num
    have ht0 : 0 < t := by linarith [ht.1]
    have h1ta : 0 < 1 - t - a0 := by unfold a0; linarith [ht.2]
    have hden : 0 < 1 - t - 2 * t / 3 := by linarith [ht.2]
    positivity
  rw [max_eq_left (Real.log_nonpos hpos.le hle), sub_zero]

lemma H0_seg5 {t : ℝ} (ht : t ∈ Icc (159 / 400 : ℝ) (2 / 5 : ℝ)) :
    H0 t = P2 t * Real.log (Q5 t) := by
  have hR : R0 t = 1 - t := min_eq_left (by linarith [ht.1])
  unfold H0 P2 Q5
  dsimp only
  rw [hR]
  have hA : max a0 (1 - t - t) = a0 := by
    unfold a0; exact max_eq_left (by linarith [ht.1])
  have hJ : 1 - t - (5 * (1 - t) - 2) / 3 = 2 * t / 3 := by ring
  rw [hA, hJ]
  have hge : 1 ≤ 2 * t / 3 * (1 - t - a0) / (a0 * (1 - t - 2 * t / 3)) := by
    have ha0 : 0 < a0 := by unfold a0; norm_num
    have hden : 0 < 1 - t - 2 * t / 3 := by linarith [ht.2]
    rw [le_div_iff₀ (by positivity)]
    unfold a0; nlinarith [ht.1]
  rw [max_eq_right (Real.log_nonneg hge)]
  have ha0 : 0 < a0 := by unfold a0; norm_num
  have ht0 : 0 < t := by linarith [ht.1]
  have h1ta : 0 < 1 - t - a0 := by unfold a0; linarith [ht.2]
  have hden : 0 < 1 - t - 2 * t / 3 := by linarith [ht.2]
  have hpos : 0 < 2 * t / 3 * (1 - t - a0) / (a0 * (1 - t - 2 * t / 3)) := by positivity
  rw [← Real.log_div (by positivity) hpos.ne']
  congr 1
  congr 1
  field_simp [ha0.ne', ht0.ne', h1ta.ne']
  ring

lemma continuousOn_H0 : ContinuousOn H0 (Icc (1 / 3 : ℝ) (2 / 5 : ℝ)) := by
  have hcont_max : ∀ {f g : ℝ → ℝ} {s : Set ℝ}, ContinuousOn f s → ContinuousOn g s →
      ContinuousOn (fun x => max (f x) (g x)) s := by
    intro f g s hf hg
    have hEq : (fun x => max (f x) (g x)) = fun x => (f x + g x + ‖f x - g x‖) / 2 := by
      ext x
      rw [Real.norm_eq_abs]
      rcases le_total (f x) (g x) with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    rw [hEq]
    exact ((hf.add hg).add (hf.sub hg).norm).div_const 2
  have hR : ContinuousOn R0 (Icc (1 / 3 : ℝ) (2 / 5 : ℝ)) := continuous_R0.continuousOn
  have h1 : ContinuousOn (fun t : ℝ => (10 / 3 - 2 / R0 t) / (t * (1 - t))) (Icc (1 / 3 : ℝ) (2 / 5 : ℝ)) := by
    refine ContinuousOn.div ?_ (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
    · refine ContinuousOn.sub continuousOn_const (ContinuousOn.div continuousOn_const hR ?_)
      intro t ht
      have := R0_pos (show t ∈ Icc a0 (1 - 2 * a0) by unfold a0; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact this.ne'
    · intro t ht
      exact mul_ne_zero (by linarith [ht.1] : (0 : ℝ) < t).ne'
        (by linarith [ht.2] : (0 : ℝ) < 1 - t).ne'
  have h2 : ContinuousOn (fun t : ℝ => Real.log ((1 - t - a0) / a0)) (Icc (1 / 3 : ℝ) (2 / 5 : ℝ)) := by
    refine ContinuousOn.log ?_ ?_
    · exact ((continuousOn_const.sub continuousOn_id).sub continuousOn_const).div_const a0
    · intro t ht
      have ha : 0 < a0 := by unfold a0; norm_num
      have h1ta : 0 < 1 - t - a0 := by unfold a0; linarith [ht.2]
      exact (div_pos h1ta ha).ne'
  let Afn := fun t : ℝ => max a0 (R0 t - t)
  let Jfn := fun t : ℝ => 1 - t - (5 * R0 t - 2) / 3
  have hA : ContinuousOn Afn (Icc (1 / 3 : ℝ) (2 / 5 : ℝ)) :=
    hcont_max continuousOn_const (hR.sub continuousOn_id)
  have hJ : ContinuousOn Jfn (Icc (1 / 3 : ℝ) (2 / 5 : ℝ)) :=
    (continuousOn_const.sub continuousOn_id).sub
      (((continuousOn_const.mul hR).sub continuousOn_const).div_const 3)
  have hlog_arg : ContinuousOn (fun t : ℝ => Real.log (Jfn t * (1 - t - Afn t) / (Afn t * (1 - t - Jfn t))))
      (Icc (1 / 3 : ℝ) (2 / 5 : ℝ)) := by
    refine ContinuousOn.log ?_ ?_
    · refine ContinuousOn.div (hJ.mul ((continuousOn_const.sub continuousOn_id).sub hA))
        (hA.mul ((continuousOn_const.sub continuousOn_id).sub hJ)) ?_
      intro t ht
      have hRle : R0 t ≤ 1 - t := min_le_left _ _
      have hA_pos : 0 < Afn t := lt_max_of_lt_left (by unfold a0; norm_num)
      have h1tJ : 0 < 1 - t - Jfn t := by
        dsimp [Jfn]
        have hRge : 3 / 5 ≤ R0 t := le_min (by linarith [ht.2]) (by linarith [ht.1])
        linarith
      exact (mul_pos hA_pos h1tJ).ne'
    · intro t ht
      have ha : 0 < a0 := by unfold a0; norm_num
      have hRle : R0 t ≤ 1 - t := min_le_left _ _
      have hRge : 3 / 5 ≤ R0 t := le_min (by linarith [ht.2]) (by linarith [ht.1])
      have hRle2 : R0 t ≤ (2 + 3 * t) / 5 := min_le_right _ _
      have hJv : 0 < Jfn t := by
        dsimp [Jfn]; unfold R0
        rcases min_cases (1 - t) ((2 + 3 * t) / 5) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; linarith [ht.1]
        · rw [h]; linarith [ht.2]
      have h1tA : 0 < 1 - t - Afn t := by
        dsimp [Afn]; unfold a0
        rcases max_cases (53 / 200 : ℝ) (R0 t - t) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; linarith [ht.2]
        · rw [h]; linarith [hRle, ht.1]
      have hA_pos : 0 < Afn t := lt_max_of_lt_left ha
      have h1tJ : 0 < 1 - t - Jfn t := by dsimp [Jfn]; linarith
      exact (div_pos (mul_pos hJv h1tA) (mul_pos hA_pos h1tJ)).ne'
  have hmax_cont : ContinuousOn (fun t : ℝ => max (0 : ℝ)
      (Real.log (Jfn t * (1 - t - Afn t) / (Afn t * (1 - t - Jfn t))))) (Icc (1 / 3 : ℝ) (2 / 5 : ℝ)) :=
    hcont_max continuousOn_const hlog_arg
  have hEqH0 : H0 = fun t : ℝ => (10 / 3 - 2 / R0 t) / (t * (1 - t)) *
      (Real.log ((1 - t - a0) / a0) -
        max 0 (Real.log (Jfn t * (1 - t - Afn t) / (Afn t * (1 - t - Jfn t))))) := by
    ext t; rfl
  rw [hEqH0]
  exact h1.mul (h2.sub hmax_cont)

lemma integral_steps_lower {f : ℝ → ℝ} (lo d : ℝ) (hd : 0 ≤ d) (c : ℕ → ℝ) :
    ∀ k : ℕ, IntervalIntegrable f volume lo (lo + d * k) →
      (∀ i < k, ∀ t ∈ Icc (lo + d * i) (lo + d * (i + 1)), c i ≤ f t) →
      d * (∑ i ∈ Finset.range k, c i) ≤ ∫ t in lo..(lo + d * k), f t
  | 0, _, _ => by simp
  | k + 1, hf, hc => by
    have hk_le : lo ≤ lo + d * k := by
      have : 0 ≤ d * (k : ℝ) := mul_nonneg hd (Nat.cast_nonneg k)
      linarith
    have hstep_le : lo + d * (k : ℝ) ≤ lo + d * ((k + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hf1 : IntervalIntegrable f volume lo (lo + d * k) :=
      hf.mono_set (by
        rw [uIcc_of_le (hk_le.trans hstep_le), uIcc_of_le hk_le]
        exact Icc_subset_Icc le_rfl hstep_le)
    have hf2 : IntervalIntegrable f volume (lo + d * k) (lo + d * ((k + 1 : ℕ) : ℝ)) :=
      hf.mono_set (by
        rw [uIcc_of_le (hk_le.trans hstep_le), uIcc_of_le hstep_le]
        exact Icc_subset_Icc hk_le le_rfl)
    have ih := integral_steps_lower lo d hd c k hf1 (fun i hi t ht => hc i (Nat.lt_succ_of_lt hi) t ht)
    have hlast : d * c k ≤ ∫ t in (lo + d * k)..(lo + d * ((k + 1 : ℕ) : ℝ)), f t := by
      have hconst : ∫ _ in (lo + d * k)..(lo + d * ((k + 1 : ℕ) : ℝ)), c k = d * c k := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        push_cast; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hstep_le intervalIntegrable_const hf2 ?_
      intro t ht
      apply hc k (Nat.lt_succ_self k) t
      push_cast at ht ⊢
      exact ht
    rw [Finset.sum_range_succ, mul_add,
      ← intervalIntegral.integral_add_adjacent_intervals hf1 hf2]
    exact add_le_add ih hlast

-- Pure integer cell evaluation (q = 14400, S = 1000000)

def scaleS : ℕ := 1000000
def gridQ : ℕ := 14400

def P1Nat (p : ℕ) : ℕ × ℕ :=
  (10 * (3 * p - gridQ) * gridQ * gridQ, 3 * (2 * gridQ + 3 * p) * p * (gridQ - p))

def P2Nat (p : ℕ) : ℕ × ℕ :=
  (2 * (2 * gridQ - 5 * p) * gridQ * gridQ, 3 * p * (gridQ - p) * (gridQ - p))

def Q1Nat (p : ℕ) : ℕ × ℕ :=
  (2 * p * (147 * gridQ - 200 * p), 159 * gridQ * (gridQ - 2 * p))

def Q2Nat (p : ℕ) : ℕ × ℕ :=
  (p, gridQ - 2 * p)

def Q3Nat (p : ℕ) : ℕ × ℕ :=
  (147 * gridQ - 200 * p, 53 * gridQ)

def Q5Nat (p : ℕ) : ℕ × ℕ :=
  (3 * gridQ - 5 * p, 2 * p)

def logLBNat (qn qd : ℕ) : ℕ :=
  let a := qn - qd
  let b := qn + qd
  (2 * a * (3 * b * b + a * a) * scaleS) / (3 * b * b * b)

def cellNat (i : ℕ) : ℕ :=
  let idx := 4800 + i
  let pair :=
    if idx < 4860 then (P1Nat idx, Q1Nat idx)
    else if idx < 5292 then (P1Nat idx, Q2Nat idx)
    else if idx < 5400 then (P1Nat idx, Q3Nat (idx + 1))
    else if idx < 5724 then (P2Nat (idx + 1), Q3Nat (idx + 1))
    else (P2Nat (idx + 1), Q5Nat (idx + 1))
  let pVal := (pair.1.1 * scaleS) / pair.1.2
  let lVal := logLBNat pair.2.1 pair.2.2
  pVal * lVal

lemma nat_div_cast_le (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

lemma P1Nat_eq {p : ℕ} (hp1 : 4800 ≤ p) (hp2 : p ≤ 5400) :
    ((P1Nat p).1 : ℝ) / ((P1Nat p).2 : ℝ) = P1 ((p : ℝ) / gridQ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_pos : (0 : ℝ) < (gridQ : ℝ) := by norm_num [gridQ]
  have h3p : gridQ ≤ 3 * p := by dsimp [gridQ]; omega
  have hqp : p ≤ gridQ := by dsimp [gridQ]; omega
  have hqmp : (0 : ℝ) < (gridQ - p : ℕ) := by exact_mod_cast (by dsimp [gridQ]; omega : 0 < gridQ - p)
  unfold P1Nat P1
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub h3p, Nat.cast_sub hqp]
  push_cast
  have hden1 : (2 : ℝ) + 3 * ((p : ℝ) / gridQ) ≠ 0 := by positivity
  have hden2 : (1 : ℝ) - (p : ℝ) / gridQ ≠ 0 := by
    have : (p : ℝ) < gridQ := by exact_mod_cast (by dsimp [gridQ]; omega : p < gridQ)
    rw [sub_ne_zero]; exact (div_lt_one hq_pos).mpr this |>.ne'
  field_simp [hq_pos.ne', hp_pos.ne', hden1, hden2]
  ring

lemma P2Nat_eq {p : ℕ} (hp1 : 5400 ≤ p) (hp2 : p ≤ 5760) :
    ((P2Nat p).1 : ℝ) / ((P2Nat p).2 : ℝ) = P2 ((p : ℝ) / gridQ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_pos : (0 : ℝ) < (gridQ : ℝ) := by norm_num [gridQ]
  have h2q : 5 * p ≤ 2 * gridQ := by dsimp [gridQ]; omega
  have hqp : p ≤ gridQ := by dsimp [gridQ]; omega
  have hqmp : (gridQ : ℝ) - p ≠ 0 := by
    have : (0 : ℝ) < (gridQ - p : ℕ) := by exact_mod_cast (by dsimp [gridQ]; omega : 0 < gridQ - p)
    rw [Nat.cast_sub hqp] at this
    exact this.ne'
  unfold P2Nat P2
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub h2q, Nat.cast_sub hqp]
  push_cast
  have hden2 : (1 : ℝ) - (p : ℝ) / gridQ ≠ 0 := by
    have : (p : ℝ) < gridQ := by exact_mod_cast (by dsimp [gridQ]; omega : p < gridQ)
    rw [sub_ne_zero]; exact (div_lt_one hq_pos).mpr this |>.ne'
  field_simp [hq_pos.ne', hp_pos.ne', hden2, hqmp]
  ring

lemma Q1Nat_eq {p : ℕ} (hp1 : 4800 ≤ p) (hp2 : p ≤ 4860) :
    ((Q1Nat p).1 : ℝ) / ((Q1Nat p).2 : ℝ) = Q1 ((p : ℝ) / gridQ) := by
  have hq_pos : (0 : ℝ) < (gridQ : ℝ) := by norm_num [gridQ]
  have h147 : 200 * p ≤ 147 * gridQ := by dsimp [gridQ]; omega
  have h2p : 2 * p ≤ gridQ := by dsimp [gridQ]; omega
  unfold Q1Nat Q1 a0
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h147, Nat.cast_sub h2p]
  push_cast
  have hden1 : (1 : ℝ) - 2 * ((p : ℝ) / gridQ) ≠ 0 := by
    have hlt : 2 * (p : ℝ) < gridQ := by exact_mod_cast (by dsimp [gridQ]; omega : 2 * p < gridQ)
    rw [← mul_div_assoc]
    exact sub_ne_zero.mpr ((div_lt_one hq_pos).mpr hlt).ne'
  have hq2p : (gridQ : ℝ) - 2 * p ≠ 0 := by
    have : (0 : ℝ) < (gridQ - 2 * p : ℕ) := by exact_mod_cast (by dsimp [gridQ]; omega : 0 < gridQ - 2 * p)
    rw [Nat.cast_sub h2p] at this
    push_cast at this
    exact this.ne'
  field_simp [hq_pos.ne', hden1, hq2p]
  ring

lemma Q2Nat_eq {p : ℕ} (hp1 : 4860 ≤ p) (hp2 : p ≤ 5292) :
    ((Q2Nat p).1 : ℝ) / ((Q2Nat p).2 : ℝ) = Q2 ((p : ℝ) / gridQ) := by
  have hq_pos : (0 : ℝ) < (gridQ : ℝ) := by norm_num [gridQ]
  have h2p : 2 * p ≤ gridQ := by dsimp [gridQ]; omega
  unfold Q2Nat Q2
  rw [Nat.cast_sub h2p]
  push_cast
  have hden1 : (1 : ℝ) - 2 * ((p : ℝ) / gridQ) ≠ 0 := by
    have hlt : 2 * (p : ℝ) < gridQ := by exact_mod_cast (by dsimp [gridQ]; omega : 2 * p < gridQ)
    rw [← mul_div_assoc]
    exact sub_ne_zero.mpr ((div_lt_one hq_pos).mpr hlt).ne'
  have hq2p : (gridQ : ℝ) - 2 * p ≠ 0 := by
    have : (0 : ℝ) < (gridQ - 2 * p : ℕ) := by exact_mod_cast (by dsimp [gridQ]; omega : 0 < gridQ - 2 * p)
    rw [Nat.cast_sub h2p] at this
    push_cast at this
    exact this.ne'
  field_simp [hq_pos.ne', hden1, hq2p]

lemma Q3Nat_eq {p : ℕ} (hp1 : 5292 ≤ p) (hp2 : p ≤ 5724) :
    ((Q3Nat p).1 : ℝ) / ((Q3Nat p).2 : ℝ) = Q3 ((p : ℝ) / gridQ) := by
  have hq_pos : (0 : ℝ) < (gridQ : ℝ) := by norm_num [gridQ]
  have h147 : 200 * p ≤ 147 * gridQ := by simp [gridQ]; omega
  unfold Q3Nat Q3 a0
  rw [Nat.cast_sub h147]
  push_cast
  field_simp [hq_pos.ne']
  ring

lemma Q5Nat_eq {p : ℕ} (hp1 : 5724 ≤ p) (hp2 : p ≤ 5760) :
    ((Q5Nat p).1 : ℝ) / ((Q5Nat p).2 : ℝ) = Q5 ((p : ℝ) / gridQ) := by
  have hq_pos : (0 : ℝ) < (gridQ : ℝ) := by norm_num [gridQ]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h5p : 5 * p ≤ 3 * gridQ := by simp [gridQ]; omega
  unfold Q5Nat Q5
  rw [Nat.cast_sub h5p]
  push_cast
  field_simp [hq_pos.ne', hp_pos.ne']

lemma logLBNat_le {qn qd : ℕ} (hqd : 0 < qd) (hle : qd ≤ qn) :
    (logLBNat qn qd : ℝ) / scaleS ≤ logLB ((qn : ℝ) / qd) := by
  unfold logLBNat
  have hqdR : (0 : ℝ) < (qd : ℝ) := by exact_mod_cast hqd
  have hqnR : (qd : ℝ) ≤ (qn : ℝ) := by exact_mod_cast hle
  have hb_pos : 0 < 3 * (qn + qd) * (qn + qd) * (qn + qd) := by positivity
  have hdiv := nat_div_cast_le (2 * (qn - qd) * (3 * (qn + qd) * (qn + qd) + (qn - qd) * (qn - qd)) * scaleS)
    (3 * (qn + qd) * (qn + qd) * (qn + qd)) hb_pos
  have hS_pos : (0 : ℝ) < (scaleS : ℝ) := by norm_num [scaleS]
  have h1 : (logLBNat qn qd : ℝ) / scaleS ≤
      ((2 * (qn - qd) * (3 * (qn + qd) * (qn + qd) + (qn - qd) * (qn - qd)) * scaleS : ℕ) : ℝ) /
        ((3 * (qn + qd) * (qn + qd) * (qn + qd) : ℕ) : ℝ) / scaleS := by
    exact div_le_div_of_nonneg_right hdiv hS_pos.le
  refine h1.trans_eq ?_
  unfold logLB
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hle]
  push_cast
  have hden : (qn : ℝ) / qd + 1 ≠ 0 := by positivity
  have hbden : (qn : ℝ) + qd ≠ 0 := by positivity
  field_simp [hqdR.ne', hS_pos.ne', hden, hbden]

lemma cellNat_le {i : ℕ} (hi : i < 960) {t : ℝ}
    (ht : t ∈ Icc (1 / 3 + (1 : ℝ) / gridQ * i) (1 / 3 + (1 : ℝ) / gridQ * (i + 1))) :
    (cellNat i : ℝ) / (scaleS * scaleS : ℝ) ≤ H0 t := by
  have ht_bounds : t ∈ Icc ((4800 + i : ℕ) / (gridQ : ℝ)) ((4800 + i + 1 : ℕ) / (gridQ : ℝ)) := by
    have hq1 : (1 / 3 : ℝ) + 1 / (gridQ : ℝ) * i = ((4800 + i : ℕ) : ℝ) / gridQ := by
      push_cast [gridQ]; ring
    have hq2 : (1 / 3 : ℝ) + 1 / (gridQ : ℝ) * (i + 1) = ((4800 + i + 1 : ℕ) : ℝ) / gridQ := by
      push_cast [gridQ]; ring
    rwa [← hq1, ← hq2]
  have hS_pos : (0 : ℝ) < scaleS := by norm_num [scaleS]
  have hq_pos : (0 : ℝ) < gridQ := by norm_num [gridQ]
  let idx := 4800 + i
  have hpair_prod (pn pd qn qd : ℕ) (hpd : 0 < pd) (hqd : 0 < qd) (hle : qd ≤ qn)
      (Pval Qval : ℝ) (hP : (pn : ℝ) / pd ≤ Pval) (hQ1 : 1 ≤ Qval) (hQ2 : (qn : ℝ) / qd ≤ Qval)
      (hP0 : 0 ≤ (pn : ℝ) / pd) :
      ((pn * scaleS / pd * logLBNat qn qd : ℕ) : ℝ) / (scaleS * scaleS : ℝ) ≤
        Pval * Real.log Qval := by
    have hp_le : ((pn * scaleS / pd : ℕ) : ℝ) / scaleS ≤ Pval := by
      have h := div_le_div_of_nonneg_right (nat_div_cast_le (pn * scaleS) pd hpd) hS_pos.le
      refine h.trans ?_
      rw [Nat.cast_mul]
      calc (pn : ℝ) * scaleS / pd / scaleS = (pn : ℝ) / pd := by field_simp [hS_pos.ne']
        _ ≤ Pval := hP
    have hl_le : (logLBNat qn qd : ℝ) / scaleS ≤ Real.log Qval := by
      refine (logLBNat_le hqd hle).trans ?_
      have hmono := logLB_mono (mem_Ici.mpr ((one_le_div (by exact_mod_cast hqd)).mpr (by exact_mod_cast hle)))
        (mem_Ici.mpr hQ1) hQ2
      exact hmono.trans (logLB_le_log hQ1)
    have h1 : 0 ≤ ((pn * scaleS / pd : ℕ) : ℝ) / scaleS := by positivity
    have h2 : 0 ≤ (logLBNat qn qd : ℝ) / scaleS := by positivity
    have hprod := mul_le_mul hp_le hl_le h2 (h1.trans hp_le)
    refine le_of_eq_of_le ?_ hprod
    rw [Nat.cast_mul]
    ring
  have hp_ge : (idx : ℝ) / gridQ ≤ t := ht_bounds.1
  have hp_le : t ≤ ((idx + 1 : ℕ) : ℝ) / gridQ := ht_bounds.2
  by_cases h1 : idx < 4860
  · have ht_seg : t ∈ Icc (1 / 3 : ℝ) (27 / 80 : ℝ) := by
      have hlo : (1 / 3 : ℝ) ≤ (idx : ℝ) / gridQ := by
        rw [div_le_div_iff₀ (by norm_num) hq_pos]; norm_num [gridQ]
        exact_mod_cast (show 14400 ≤ idx * 3 by omega)
      have hhi : ((idx + 1 : ℕ) : ℝ) / gridQ ≤ 27 / 80 := by
        rw [div_le_div_iff₀ hq_pos (by norm_num)]; norm_num [gridQ]
        exact_mod_cast (show (idx + 1) * 80 ≤ 388800 by omega)
      exact ⟨hlo.trans hp_ge, hp_le.trans hhi⟩
    have hidx_seg : (idx : ℝ) / gridQ ∈ Icc (1 / 3 : ℝ) (27 / 80 : ℝ) := by
      constructor
      · rw [div_le_div_iff₀ (by norm_num) hq_pos]; norm_num [gridQ]; exact_mod_cast (show 14400 ≤ idx * 3 by omega)
      · rw [div_le_div_iff₀ hq_pos (by norm_num)]; norm_num [gridQ]; exact_mod_cast (show idx * 80 ≤ 388800 by omega)
    have hP := P1_mono ⟨hidx_seg.1, hidx_seg.2.trans (by norm_num)⟩ ⟨ht_seg.1, ht_seg.2.trans (by norm_num)⟩ hp_ge
    have hQ := Q1_mono hidx_seg ht_seg hp_ge
    have hQge := Q1_ge_one ht_seg
    have hcell : cellNat i = ((P1Nat idx).1 * scaleS / (P1Nat idx).2) * logLBNat (Q1Nat idx).1 (Q1Nat idx).2 := by
      simp [cellNat, idx, h1]
    have hqd_pos : 0 < (Q1Nat idx).2 := by unfold Q1Nat gridQ; exact Nat.mul_pos (by norm_num) (by omega)
    have hqd_le : (Q1Nat idx).2 ≤ (Q1Nat idx).1 := by
      have hge1 : 1 ≤ ((Q1Nat idx).1 : ℝ) / (Q1Nat idx).2 := by
        rw [Q1Nat_eq (by omega) (by omega)]; exact Q1_ge_one hidx_seg
      exact_mod_cast (one_le_div (by exact_mod_cast hqd_pos)).mp hge1
    rw [hcell, H0_seg1 ht_seg]
    refine hpair_prod (P1Nat idx).1 (P1Nat idx).2 (Q1Nat idx).1 (Q1Nat idx).2 ?_ hqd_pos hqd_le (P1 t) (Q1 t) ?_ hQge ?_ (by positivity)
    · unfold P1Nat gridQ; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by omega)
    · rw [P1Nat_eq (by omega) (by omega)]; exact hP
    · rw [Q1Nat_eq (by omega) (by omega)]; exact hQ
  · by_cases h2 : idx < 5292
    · have ht_seg : t ∈ Icc (27 / 80 : ℝ) (147 / 400 : ℝ) := by
        have hlo : (27 / 80 : ℝ) ≤ (idx : ℝ) / gridQ := by
          rw [div_le_div_iff₀ (by norm_num) hq_pos]; norm_num [gridQ]; exact_mod_cast (show 388800 ≤ idx * 80 by omega)
        have hhi : ((idx + 1 : ℕ) : ℝ) / gridQ ≤ 147 / 400 := by
          rw [div_le_div_iff₀ hq_pos (by norm_num)]; norm_num [gridQ]; exact_mod_cast (show (idx + 1) * 400 ≤ 2116800 by omega)
        exact ⟨hlo.trans hp_ge, hp_le.trans hhi⟩
      have hidx_seg : (idx : ℝ) / gridQ ∈ Icc (27 / 80 : ℝ) (147 / 400 : ℝ) := by
        constructor
        · rw [div_le_div_iff₀ (by norm_num) hq_pos]; norm_num [gridQ]; exact_mod_cast (show 388800 ≤ idx * 80 by omega)
        · rw [div_le_div_iff₀ hq_pos (by norm_num)]; norm_num [gridQ]; exact_mod_cast (show idx * 400 ≤ 2116800 by omega)
      have hP := P1_mono ⟨(by norm_num : (1/3:ℝ) ≤ 27/80).trans hidx_seg.1, hidx_seg.2.trans (by norm_num)⟩
        ⟨(by norm_num : (1/3:ℝ) ≤ 27/80).trans ht_seg.1, ht_seg.2.trans (by norm_num)⟩ hp_ge
      have hQ := Q2_mono hidx_seg ht_seg hp_ge
      have hQge := Q2_ge_one ht_seg
      have hcell : cellNat i = ((P1Nat idx).1 * scaleS / (P1Nat idx).2) * logLBNat (Q2Nat idx).1 (Q2Nat idx).2 := by
        simp [cellNat, idx, h1, h2]
      have hqd_pos : 0 < (Q2Nat idx).2 := by unfold Q2Nat gridQ; omega
      have hqd_le : (Q2Nat idx).2 ≤ (Q2Nat idx).1 := by
        have hge1 : 1 ≤ ((Q2Nat idx).1 : ℝ) / (Q2Nat idx).2 := by
          rw [Q2Nat_eq (by omega) (by omega)]; exact Q2_ge_one hidx_seg
        exact_mod_cast (one_le_div (by exact_mod_cast hqd_pos)).mp hge1
      rw [hcell, H0_seg2 ht_seg]
      refine hpair_prod (P1Nat idx).1 (P1Nat idx).2 (Q2Nat idx).1 (Q2Nat idx).2 ?_ hqd_pos hqd_le (P1 t) (Q2 t) ?_ hQge ?_ (by positivity)
      · unfold P1Nat gridQ; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by omega)
      · rw [P1Nat_eq (by omega) (by omega)]; exact hP
      · rw [Q2Nat_eq (by omega) (by omega)]; exact hQ
    · by_cases h3 : idx < 5400
      · have ht_seg : t ∈ Icc (147 / 400 : ℝ) (3 / 8 : ℝ) := by
          have hlo : (147 / 400 : ℝ) ≤ (idx : ℝ) / gridQ := by
            rw [div_le_div_iff₀ (by norm_num) hq_pos]; norm_num [gridQ]; exact_mod_cast (show 2116800 ≤ idx * 400 by omega)
          have hhi : ((idx + 1 : ℕ) : ℝ) / gridQ ≤ 3 / 8 := by
            rw [div_le_div_iff₀ hq_pos (by norm_num)]; norm_num [gridQ]; exact_mod_cast (show (idx + 1) * 8 ≤ 43200 by omega)
          exact ⟨hlo.trans hp_ge, hp_le.trans hhi⟩
        have hidx1_seg : ((idx + 1 : ℕ) : ℝ) / gridQ ∈ Icc (147 / 400 : ℝ) (159 / 400 : ℝ) := by
          constructor
          · rw [div_le_div_iff₀ (by norm_num) hq_pos]; norm_num [gridQ]; exact_mod_cast (show 2116800 ≤ (idx + 1) * 400 by omega)
          · rw [div_le_div_iff₀ hq_pos (by norm_num)]; norm_num [gridQ]; exact_mod_cast (show (idx + 1) * 400 ≤ 2289600 by omega)
        have hP := P1_mono ⟨by rw [div_le_div_iff₀ (by norm_num) hq_pos]; norm_num [gridQ]; exact_mod_cast (show 14400 ≤ idx * 3 by omega),
          by rw [div_le_div_iff₀ hq_pos (by norm_num)]; norm_num [gridQ]; exact_mod_cast (show idx * 8 ≤ 43200 by omega)⟩
          ⟨(by norm_num : (1/3:ℝ) ≤ 147/400).trans ht_seg.1, ht_seg.2⟩ hp_ge
        have hQ := Q3_anti ⟨ht_seg.1, ht_seg.2.trans (by norm_num)⟩ hidx1_seg hp_le
        have hQge := Q3_ge_one ⟨ht_seg.1, ht_seg.2.trans (by norm_num)⟩
        have hcell : cellNat i = ((P1Nat idx).1 * scaleS / (P1Nat idx).2) * logLBNat (Q3Nat (idx + 1)).1 (Q3Nat (idx + 1)).2 := by
          simp [cellNat, idx, h1, h2, h3]
        have hqd_pos : 0 < (Q3Nat (idx + 1)).2 := by unfold Q3Nat gridQ; positivity
        have hqd_le : (Q3Nat (idx + 1)).2 ≤ (Q3Nat (idx + 1)).1 := by
          have hge1 : 1 ≤ ((Q3Nat (idx + 1)).1 : ℝ) / (Q3Nat (idx + 1)).2 := by
            rw [Q3Nat_eq (by omega) (by omega)]; exact Q3_ge_one hidx1_seg
          exact_mod_cast (one_le_div (by exact_mod_cast hqd_pos)).mp hge1
        rw [hcell, H0_seg3 ht_seg]
        refine hpair_prod (P1Nat idx).1 (P1Nat idx).2 (Q3Nat (idx + 1)).1 (Q3Nat (idx + 1)).2 ?_ hqd_pos hqd_le (P1 t) (Q3 t) ?_ hQge ?_ (by positivity)
        · unfold P1Nat gridQ; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by omega)
        · rw [P1Nat_eq (by omega) (by omega)]; exact hP
        · rw [Q3Nat_eq (by omega) (by omega)]; exact hQ
      · by_cases h4 : idx < 5724
        · have ht_seg : t ∈ Icc (3 / 8 : ℝ) (159 / 400 : ℝ) := by
            have hlo : (3 / 8 : ℝ) ≤ (idx : ℝ) / gridQ := by
              rw [div_le_div_iff₀ (by norm_num) hq_pos]; norm_num [gridQ]; exact_mod_cast (show 43200 ≤ idx * 8 by omega)
            have hhi : ((idx + 1 : ℕ) : ℝ) / gridQ ≤ 159 / 400 := by
              rw [div_le_div_iff₀ hq_pos (by norm_num)]; norm_num [gridQ]; exact_mod_cast (show (idx + 1) * 400 ≤ 2289600 by omega)
            exact ⟨hlo.trans hp_ge, hp_le.trans hhi⟩
          have hidx1_seg : ((idx + 1 : ℕ) : ℝ) / gridQ ∈ Icc (3 / 8 : ℝ) (159 / 400 : ℝ) := by
            constructor
            · rw [div_le_div_iff₀ (by norm_num) hq_pos]; norm_num [gridQ]; exact_mod_cast (show 43200 ≤ (idx + 1) * 8 by omega)
            · rw [div_le_div_iff₀ hq_pos (by norm_num)]; norm_num [gridQ]; exact_mod_cast (show (idx + 1) * 400 ≤ 2289600 by omega)
          have hP := P2_anti ⟨ht_seg.1, ht_seg.2.trans (by norm_num)⟩ ⟨hidx1_seg.1, hidx1_seg.2.trans (by norm_num)⟩ hp_le
          have hQ := Q3_anti ⟨(by norm_num : (147/400:ℝ) ≤ 3/8).trans ht_seg.1, ht_seg.2⟩
            ⟨(by norm_num : (147/400:ℝ) ≤ 3/8).trans hidx1_seg.1, hidx1_seg.2⟩ hp_le
          have hQge := Q3_ge_one ⟨(by norm_num : (147/400:ℝ) ≤ 3/8).trans ht_seg.1, ht_seg.2⟩
          have hcell : cellNat i = ((P2Nat (idx + 1)).1 * scaleS / (P2Nat (idx + 1)).2) * logLBNat (Q3Nat (idx + 1)).1 (Q3Nat (idx + 1)).2 := by
            simp [cellNat, idx, h1, h2, h3, h4]
          have hqd_pos : 0 < (Q3Nat (idx + 1)).2 := by unfold Q3Nat gridQ; positivity
          have hqd_le : (Q3Nat (idx + 1)).2 ≤ (Q3Nat (idx + 1)).1 := by
            have hge1 : 1 ≤ ((Q3Nat (idx + 1)).1 : ℝ) / (Q3Nat (idx + 1)).2 := by
              rw [Q3Nat_eq (by omega) (by omega)]; exact Q3_ge_one ⟨(by norm_num : (147/400:ℝ) ≤ 3/8).trans hidx1_seg.1, hidx1_seg.2⟩
            exact_mod_cast (one_le_div (by exact_mod_cast hqd_pos)).mp hge1
          rw [hcell, H0_seg4 ht_seg]
          refine hpair_prod (P2Nat (idx + 1)).1 (P2Nat (idx + 1)).2 (Q3Nat (idx + 1)).1 (Q3Nat (idx + 1)).2 ?_ hqd_pos hqd_le (P2 t) (Q3 t) ?_ hQge ?_ (by positivity)
          · unfold P2Nat gridQ; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by omega)
          · rw [P2Nat_eq (by omega) (by omega)]; exact hP
          · rw [Q3Nat_eq (by omega) (by omega)]; exact hQ
        · have ht_seg : t ∈ Icc (159 / 400 : ℝ) (2 / 5 : ℝ) := by
            have hlo : (159 / 400 : ℝ) ≤ (idx : ℝ) / gridQ := by
              rw [div_le_div_iff₀ (by norm_num) hq_pos]; norm_num [gridQ]; exact_mod_cast (show 2289600 ≤ idx * 400 by omega)
            have hhi : ((idx + 1 : ℕ) : ℝ) / gridQ ≤ 2 / 5 := by
              rw [div_le_div_iff₀ hq_pos (by norm_num)]; norm_num [gridQ]; exact_mod_cast (show (idx + 1) * 5 ≤ 28800 by omega)
            exact ⟨hlo.trans hp_ge, hp_le.trans hhi⟩
          have hidx1_seg : ((idx + 1 : ℕ) : ℝ) / gridQ ∈ Icc (159 / 400 : ℝ) (2 / 5 : ℝ) := by
            constructor
            · rw [div_le_div_iff₀ (by norm_num) hq_pos]; norm_num [gridQ]; exact_mod_cast (show 2289600 ≤ (idx + 1) * 400 by omega)
            · rw [div_le_div_iff₀ hq_pos (by norm_num)]; norm_num [gridQ]; exact_mod_cast (show (idx + 1) * 5 ≤ 28800 by omega)
          have hP := P2_anti ⟨(by norm_num : (3/8:ℝ) ≤ 159/400).trans ht_seg.1, ht_seg.2⟩
            ⟨(by norm_num : (3/8:ℝ) ≤ 159/400).trans hidx1_seg.1, hidx1_seg.2⟩ hp_le
          have hQ := Q5_anti ht_seg hidx1_seg hp_le
          have hQge := Q5_ge_one ht_seg
          have hcell : cellNat i = ((P2Nat (idx + 1)).1 * scaleS / (P2Nat (idx + 1)).2) * logLBNat (Q5Nat (idx + 1)).1 (Q5Nat (idx + 1)).2 := by
            simp [cellNat, idx, h1, h2, h3, h4]
          have hqd_pos : 0 < (Q5Nat (idx + 1)).2 := by unfold Q5Nat; omega
          have hqd_le : (Q5Nat (idx + 1)).2 ≤ (Q5Nat (idx + 1)).1 := by
            have hge1 : 1 ≤ ((Q5Nat (idx + 1)).1 : ℝ) / (Q5Nat (idx + 1)).2 := by
              rw [Q5Nat_eq (by omega) (by omega)]; exact Q5_ge_one hidx1_seg
            exact_mod_cast (one_le_div (by exact_mod_cast hqd_pos)).mp hge1
          rw [hcell, H0_seg5 ht_seg]
          refine hpair_prod (P2Nat (idx + 1)).1 (P2Nat (idx + 1)).2 (Q5Nat (idx + 1)).1 (Q5Nat (idx + 1)).2 ?_ hqd_pos hqd_le (P2 t) (Q5 t) ?_ hQge ?_ (by positivity)
          · unfold P2Nat gridQ; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by omega)
          · rw [P2Nat_eq (by omega) (by omega)]; exact hP
          · rw [Q5Nat_eq (by omega) (by omega)]; exact hQ

def totalCert : ℕ := ∑ i ∈ Finset.range 960, cellNat i

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma cert_sum_gt :
    5011 * gridQ * (scaleS * scaleS) < 1000000 * totalCert := by
  decide +kernel

set_option maxRecDepth 20000 in
lemma partB_lower :
    (5011 : ℝ) / 1000000 < ∫ t in (1 / 3 : ℝ)..(2 / 5 : ℝ), H0 t := by
  have heq : (1 / 3 : ℝ) + (1 : ℝ) / gridQ * (960 : ℕ) = 2 / 5 := by
    norm_num [gridQ]
  have hint : IntervalIntegrable H0 volume (1 / 3 : ℝ) ((1 / 3 : ℝ) + (1 : ℝ) / gridQ * (960 : ℕ)) := by
    rw [heq]
    exact continuousOn_H0.intervalIntegrable_of_Icc (by norm_num)
  have hgrid := integral_steps_lower (1 / 3 : ℝ) ((1 : ℝ) / gridQ) (by positivity)
    (fun i => (cellNat i : ℝ) / (scaleS * scaleS : ℝ)) 960 hint (fun i hi t ht => cellNat_le hi ht)
  rw [heq] at hgrid
  have hcert : (5011 : ℝ) / 1000000 <
      (1 : ℝ) / gridQ * ∑ i ∈ Finset.range 960, (cellNat i : ℝ) / (scaleS * scaleS : ℝ) := by
    have hsum : (totalCert : ℝ) = ∑ i ∈ Finset.range 960, (cellNat i : ℝ) := by
      dsimp only [totalCert]
      exact Nat.cast_sum _ _
    rw [← Finset.sum_div, ← hsum]
    have hcertN : ((5011 * gridQ * (scaleS * scaleS) : ℕ) : ℝ) <
        ((1000000 * totalCert : ℕ) : ℝ) :=
      Nat.cast_lt.mpr cert_sum_gt
    have h5011 : ((5011 : ℕ) : ℝ) = 5011 := by norm_num
    have h1e6 : ((1000000 : ℕ) : ℝ) = 1000000 := by norm_num
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, h5011, h1e6] at hcertN
    have hq_pos : (0 : ℝ) < gridQ := by norm_num [gridQ]
    have hS_pos : (0 : ℝ) < scaleS := by norm_num [scaleS]
    rw [div_lt_iff₀ (by norm_num)]
    calc
      (5011 : ℝ) < (1000000 * (totalCert : ℝ)) / (gridQ * (scaleS * scaleS)) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith [hcertN]
      _ = (1 / ↑gridQ * ((totalCert : ℝ) / (scaleS * scaleS : ℝ))) * 1000000 := by
        ring
  exact hcert.trans_le hgrid

end

end TPRebate

theorem Conjectures.TwinPrimes.ThreePrimeBestAxisRebate : (by
  classical
  exact
    let a : ℝ := 53/200
    let R := fun t : ℝ => min (1-t) ((2+3*t)/5)
    let g := ∫ x in a..(1-2*a), ∫ y in a..(1-x-a),
      let z := 1-x-y
      let r := max (R x) (max (R y) (R z))
      (10/3 - min (10/3) (2/r))/(6*x*y*z)
    g = (∫ t in (1/3:ℝ)..(2/5:ℝ),
      let A := max a (R t-t)
      let J := 1-t-(5*R t-2)/3
      (10/3-2/R t)/(t*(1-t)) * (Real.log ((1-t-a)/a) -
      max 0 (Real.log (J*(1-t-A)/(A*(1-t-J)))))) ∧
    (5011:ℝ)/1000000 < g) := by
  classical
  have hid : (∫ x in TPRebate.a0..(1 - 2 * TPRebate.a0),
      ∫ y in TPRebate.a0..(1 - x - TPRebate.a0), TPRebate.F0 x y) =
      ∫ t in (1 / 3 : ℝ)..(2 / 5 : ℝ), TPRebate.H0 t := TPRebate.partA_identity
  have hgt : (5011 : ℝ) / 1000000 <
      ∫ x in TPRebate.a0..(1 - 2 * TPRebate.a0),
        ∫ y in TPRebate.a0..(1 - x - TPRebate.a0), TPRebate.F0 x y := by
    rw [hid]
    exact TPRebate.partB_lower
  exact ⟨hid, hgt⟩
