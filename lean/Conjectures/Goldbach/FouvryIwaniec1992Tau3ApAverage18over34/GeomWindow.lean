import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomDefs

/-!
The level exchange needs a height reduction for the geometric kernel.
Partition the slope into half-open windows of length a, rescaling the two tests
on each window together. The factor a in the Jacobian compensates the count.
-/

noncomputable section
open MeasureTheory Finset Filter ComplexConjugate
namespace Dwork.Tau.Mean.Geom

namespace Window

def body (β γ : Beta) (v : ℝ) (t : Point) : ℂ :=
  β (t.1, t.2.2) * conj (γ (t.2.1, t.2.2 - v / (t.1 * t.2.1)))

theorem body_bound {β γ : Beta} (hb : GoodBeta β) (hg : GoodBeta γ) (v : ℝ) (t : Point) :
    ‖body β γ v t‖ ≤ 1 := by
  rw [body, norm_mul, RCLike.norm_conj]
  exact (mul_le_mul_of_nonneg_right (hb.bound _) (norm_nonneg _)).trans
    (by rw [one_mul]; exact hg.bound _)

theorem measurable_body {β γ : Beta} (hb : GoodBeta β) (hg : GoodBeta γ) (v : ℝ) :
    Measurable (body β γ v) := by
  exact (hb.measurable.comp (measurable_fst.prodMk measurable_snd.snd)).mul
    (Complex.continuous_conj.measurable.comp (hg.measurable.comp
      (measurable_snd.fst.prodMk (measurable_snd.snd.sub (measurable_const.div
        (measurable_fst.mul measurable_snd.fst))))))

theorem body_support {β γ : Beta} (hb : GoodBeta β) (hg : GoodBeta γ)
    (v : ℝ) (t : Point) (h : body β γ v t ≠ 0) :
    t ∈ Set.Icc ((1 / 8, 1 / 8, -1000) : Point) (8, 8, 1000) := by
  have h₁ := hb.support (t.1, t.2.2) (left_ne_zero_of_mul h)
  have h₂ := hg.support (t.2.1, t.2.2 - v / (t.1 * t.2.1))
    (by simpa using right_ne_zero_of_mul (show β _ * conj (γ _) ≠ 0 from h))
  exact ⟨⟨h₁.1, h₂.1, (abs_le.mp h₁.2.2).1⟩,
    ⟨h₁.2.1, h₂.2.1, (abs_le.mp h₁.2.2).2⟩⟩

private theorem int_compact {α : Type} [TopologicalSpace α] [MeasureSpace α]
    [BorelSpace α] [T2Space α]
    [IsLocallyFiniteMeasure (volume : Measure α)]
    {s : Set α} (hs : IsCompact s) {f : α → ℂ}
    (hm : Measurable f) (hb : ∀ t, ‖f t‖ ≤ 1) (hf : ∀ t, f t ≠ 0 → t ∈ s) :
    Integrable f := by
  have hi : Integrable (s.indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff hs.measurableSet).mpr
      (integrableOn_const hs.measure_lt_top.ne)
  apply hi.mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    by_cases h : t ∈ s
    · rw [Set.indicator_of_mem h]
      exact hb t
    · rw [Set.indicator_of_notMem h, not_ne_iff.mp (mt (hf t) h), norm_zero]

theorem integrable_body {β γ : Beta} (hb : GoodBeta β) (hg : GoodBeta γ)
    (v : ℝ) : Integrable (body β γ v) :=
  int_compact isCompact_Icc (measurable_body hb hg v) (body_bound hb hg v)
    (body_support hb hg v)

theorem int_slice {β γ : Beta} (hb : GoodBeta β) (hg : GoodBeta γ)
    (v u : ℝ) : Integrable (fun z : ℝ × ℝ => body β γ v (u, z)) := by
  apply int_compact (s := Set.Icc ((1 / 8, -1000) : ℝ × ℝ) (8, 1000)) isCompact_Icc
    ((measurable_body hb hg v).comp (measurable_const.prodMk measurable_id))
    (fun z => body_bound hb hg v _)
  intro z h
  have h' := body_support hb hg v (u, z) h
  exact ⟨h'.1.2, h'.2.2⟩

theorem int_line {β γ : Beta} (hb : GoodBeta β) (hg : GoodBeta γ)
    (v u u' : ℝ) : Integrable (fun y : ℝ => body β γ v (u, u', y)) := by
  apply int_compact (s := Set.Icc (-1000 : ℝ) 1000) isCompact_Icc
    ((measurable_body hb hg v).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    (fun z => body_bound hb hg v _)
  intro y h
  have h' := body_support hb hg v (u, u', y) h
  exact ⟨h'.1.2.2, h'.2.2.2⟩

theorem J_eq {β γ : Beta} (hb : GoodBeta β) (hg : GoodBeta γ) (v : ℝ) :
    J β γ v = ∫ t, body β γ v t := by
  refine Eq.trans ?_ (integral_prod _ (integrable_body hb hg v)).symm
  unfold J
  congr 1
  funext u
  exact (integral_prod _ (int_slice hb hg v u)).symm

theorem int_outer {β γ : Beta} (hb : GoodBeta β) (hg : GoodBeta γ) (v : ℝ) :
    Integrable (fun u : ℝ => ∫ u' : ℝ, ∫ y : ℝ, body β γ v (u, u', y)) := by
  have h := (integrable_body hb hg v).integral_prod_left
  exact h.congr (Eventually.of_forall (fun u => integral_prod _ (int_slice hb hg v u)))


def indices (a : ℝ) : Finset ℤ := Icc (-⌈1000 / a⌉) ⌈1000 / a⌉

theorem index_bound {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    a * ((indices a).card : ℝ) ≤ 2003 := by
  have h : 0 ≤ ⌈1000 / a⌉ := Int.ceil_nonneg (by positivity)
  have h₁ : 0 ≤ ⌈1000 / a⌉ + 1 - -⌈1000 / a⌉ := by omega
  have hc : ((indices a).card : ℝ) =
      ((⌈1000 / a⌉ : ℤ) : ℝ) + 1 - -((⌈1000 / a⌉ : ℤ) : ℝ) := by
    unfold indices
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg h₁]
    push_cast
    rfl
  rw [hc]
  have h₂ := (lt_div_iff₀ ha).mp
    (show ((⌈1000 / a⌉ : ℤ) : ℝ) - 1 < 1000 / a from
      sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _))
  linarith

private theorem floor_mem {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : |y| ≤ 1000) :
    ⌊y / a⌋ ∈ indices a := by
  rw [indices, mem_Icc, ← Int.floor_neg]
  exact ⟨Int.floor_mono (by rw [← neg_div]; gcongr; exact (abs_le.mp hy).1),
    le_trans (Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hy).2 ha.le))
      (Int.floor_le_ceil _)⟩

private theorem integral_partition (f : ℝ → ℂ) (hf : Integrable f)
    (hs : ∀ y, f y ≠ 0 → |y| ≤ 1000) {a : ℝ} (ha : 0 < a) :
    (∫ y, f y) =
      (a : ℂ) * ∑ j ∈ indices a, ∫ y : ℝ,
        if 0 ≤ y ∧ y < 1 then f (a * (y + j)) else 0 := by
  let g (j : ℤ) := {y : ℝ | ⌊y / a⌋ = j}.indicator f
  have hg : ∀ j, Integrable (g j) := fun j =>
    hf.indicator (measurableSet_eq_fun (measurable_id.div measurable_const).floor
      measurable_const)
  have he : ∀ y, ∑ j ∈ indices a, g j y = f y := by
    intro y
    simp only [g, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [sum_ite_eq]
    by_cases hy : f y = 0
    · simp [hy]
    · rw [ite_eq_left (floor_mem ha (hs y hy))]
  calc
    (∫ y, f y) = ∫ y, ∑ j ∈ indices a, g j y := by
      exact integral_congr_ae (Eventually.of_forall (fun y => (he y).symm))
    _ = ∑ j ∈ indices a, ∫ y, g j y := integral_finsetSum _ (fun j _ => hg j)
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hchange : (∫ y, g j y) = (a : ℂ) * (∫ y, g j (a * (y + j))) := by
        rw [integral_add_right_eq_self (fun y => g j (a * y)) (j : ℝ),
          Measure.integral_comp_mul_left (g j) a, abs_of_pos (inv_pos.mpr ha),
          Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
        exact_mod_cast ha.ne'
      rw [hchange]
      congr 1
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      simp only [g, Set.indicator_apply, Set.mem_ofPred_eq, mul_div_cancel_left₀ _ ha.ne',
        Int.floor_add_intCast, add_eq_right, Int.floor_eq_zero_iff, Set.mem_Ico]

def zoom (β : Beta) (a : ℝ) (j : ℤ) (p : ℝ × ℝ) : ℂ :=
  if |p.2| ≤ 1000 then β (p.1, a * (p.2 + j)) else 0

def single (β : Beta) (a : ℝ) (j : ℤ) (p : ℝ × ℝ) : ℂ :=
  if 0 ≤ p.2 ∧ p.2 < 1 then β (p.1, a * (p.2 + j)) else 0

theorem good_zoom {β : Beta} (h : GoodBeta β) (a : ℝ) (j : ℤ) :
    GoodBeta (zoom β a j) := by
  refine ⟨?_, fun p => ?_, fun p hp => ?_⟩
  · exact Measurable.ite (measurableSet_le measurable_snd.abs measurable_const)
      (h.measurable.comp (measurable_fst.prodMk
        (measurable_const.mul (measurable_snd.add measurable_const)))) measurable_const
  · unfold zoom
    split
    · exact h.bound _
    · simp
  · unfold zoom at hp
    split at hp
    next hp' =>
      have hb := h.support _ hp
      exact ⟨hb.1, hb.2.1, hp'⟩
    next => contradiction

theorem good_single {β : Beta} (h : GoodBeta β) (a : ℝ) (j : ℤ) :
    GoodBeta (single β a j) := by
  refine ⟨?_, fun p => ?_, fun p hp => ?_⟩
  · exact Measurable.ite (measurableSet_Ico.preimage measurable_snd)
      (h.measurable.comp (measurable_fst.prodMk
        (measurable_const.mul (measurable_snd.add measurable_const)))) measurable_const
  · unfold single
    split
    · exact h.bound _
    · simp
  · unfold single at hp
    split at hp
    next hp' =>
      have hb := h.support _ hp
      rw [abs_of_nonneg hp'.1]
      exact ⟨hb.1, hb.2.1, hp'.2.le.trans (by norm_num)⟩
    next => contradiction


private theorem slope_bound {v u u' y : ℝ} (hv : |v| ≤ 6)
    (hu : 1 / 8 ≤ u) (hu' : 1 / 8 ≤ u') (hy : 0 ≤ y ∧ y < 1) :
    |y - v / (u * u')| ≤ 1000 := by
  have h₁ : (1 / 8 : ℝ) * (1 / 8) ≤ u * u' := by gcongr
  have h₂ : 0 < u * u' := by linarith
  have h₃ : |v / (u * u')| ≤ 384 := by
    rw [abs_div, abs_of_pos h₂, div_le_iff₀ h₂]
    linarith
  calc
    _ ≤ |y| + |v / (u * u')| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg hy.1]; linarith [hy.2]

private theorem line_eq {β γ : Beta} (hb : GoodBeta β) (hg : GoodBeta γ)
    {v : ℝ} (hv : |v| ≤ 6) (a u u' : ℝ) (j : ℤ) (y : ℝ) :
    (if 0 ≤ y ∧ y < 1 then body β γ (a * v) (u, u', a * (y + j)) else 0) =
      body (single β a j) (zoom γ a j) v (u, u', y) := by
  simp only [body, single, zoom]
  by_cases hy : 0 ≤ y ∧ y < 1
  · rw [ite_eq_left hy, ite_eq_left hy]
    have he : a * (y + j) - a * v / (u * u') = a * (y - v / (u * u') + j) := by
      ring
    rw [he]
    split
    · rfl
    next ht =>
      by_cases h₁ : β (u, a * (y + j)) = 0
      · simp [h₁]
      by_cases h₂ : γ (u', a * (y - v / (u * u') + j)) = 0
      · rw [h₂]
      exact (ht (slope_bound hv (hb.support _ h₁).1 (hg.support _ h₂).1 hy)).elim
  · rw [ite_eq_right hy, ite_eq_right hy, zero_mul]

private theorem integral_line_eq {β γ : Beta} (hb : GoodBeta β) (hg : GoodBeta γ)
    {v a : ℝ} (hv : |v| ≤ 6) (ha : 0 < a) (u u' : ℝ) :
    (∫ y, body β γ (a * v) (u, u', y)) =
      (a : ℂ) * ∑ j ∈ indices a, ∫ y : ℝ, body (single β a j) (zoom γ a j) v (u, u', y) := by
  have hs : ∀ y, body β γ (a * v) (u, u', y) ≠ 0 → |y| ≤ 1000 :=
    fun y hy => (hb.support (u, y) (left_ne_zero_of_mul hy)).2.2
  rw [integral_partition _ (int_line hb hg (a * v) u u') hs ha]
  simp_rw [line_eq hb hg hv]

theorem J_window {β γ : Beta} (hb : GoodBeta β) (hg : GoodBeta γ)
    {v a : ℝ} (hv : |v| ≤ 6) (ha : 0 < a) :
    J β γ (a * v) = (a : ℂ) * ∑ j ∈ indices a, J (single β a j) (zoom γ a j) v := by
  let F (j : ℤ) (u u' : ℝ) :=
    ∫ y, body (single β a j) (zoom γ a j) v (u, u', y)
  have hi : ∀ u j, Integrable (F j u) := fun u j =>
    (int_slice (good_single hb a j) (good_zoom hg a j) v u).integral_prod_left
  have ho : ∀ j, Integrable (fun u => ∫ u', F j u u') := fun j =>
    int_outer (good_single hb a j) (good_zoom hg a j) v
  have inner (u : ℝ) : (∫ u', ∫ y, body β γ (a * v) (u, u', y)) =
      (a : ℂ) * ∑ j ∈ indices a, ∫ u', F j u u' := by
    simp_rw [integral_line_eq hb hg hv ha]
    rw [integral_const_mul, integral_finsetSum _ (f := fun j => F j u) (fun j _ => hi u j)]
  change (∫ u, ∫ u', ∫ y, body β γ (a * v) (u, u', y)) = _
  simp_rw [inner]
  rw [integral_const_mul, integral_finsetSum _ (f := fun j u => ∫ u', F j u u')
    (fun j _ => ho j)]
  rfl

end Window
end Dwork.Tau.Mean.Geom
