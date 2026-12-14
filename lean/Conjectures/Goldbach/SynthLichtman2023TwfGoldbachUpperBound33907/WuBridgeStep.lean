import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuBridgeDefs

/-!
SPDX-License-Identifier: Apache-2.0
The logarithmic cell weights integrate the reciprocal density exactly.
-/
noncomputable section

namespace WuChen.Bridge

open WuChen.Mesh MeasureTheory Filter Set
open scoped Topology

def snap (n : ℕ) (x : ℝ) : ℝ := top n ⌈x / step n⌉₊

private theorem snap_bounds (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    bot n ⌈x / step n⌉₊ < x ∧ x ≤ snap n x := by
  have hs := step_pos n
  have ht := Nat.ceil_lt_add_one (div_nonneg hx hs.le)
  have hb := (lt_div_iff₀ hs).mp (sub_lt_iff_lt_add.mpr ht)
  rw [sub_mul, one_mul] at hb
  exact ⟨hb, (div_le_iff₀ hs).mp (Nat.le_ceil _)⟩

theorem snap_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => snap n x) atTop (𝓝 x) := by
  have ht : Tendsto (fun n => x + step n) atTop (𝓝 x) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).add step_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (snap_bounds n hx).2) (fun n => (sub_lt_iff_lt_add.mp (snap_bounds n hx).1).le)

private theorem snap_on_cell {n i : ℕ} {x : ℝ} (hi : i ∈ cells n h a)
    (hx : x ∈ Ioc (bot n i) (top n i)) : snap n x = top n i := by
  have hx' := snap_bounds n (h_pos.le.trans ((bot_ge (edge_h n) hi).trans hx.1.le))
  let j := ⌈x / step n⌉₊
  have he : j = i := by
    rcases lt_trichotomy j i with hk | hk | hk
    · exact False.elim (not_lt.mpr (hx'.2.trans (top_gap hk)) hx.1)
    · exact hk
    · exact False.elim (not_lt.mpr (hx.2.trans (top_gap hk)) hx'.1)
  exact congrArg (top n) he

private theorem cover (n : ℕ) :
    Ioc h a = ⋃ i ∈ cells n h a, Ioc (bot n i) (top n i) := by
  ext x
  simp only [mem_iUnion, mem_Ioc]
  constructor
  · rintro ⟨hx, ha⟩
    have hx' := snap_bounds n (h_pos.trans hx).le
    refine ⟨⌈x / step n⌉₊, (mem_cells_iff h_pos.le a_one.le).mpr
      ⟨hx.trans_le hx'.2, ?_⟩, hx'⟩
    obtain ⟨j, hj⟩ := edge_a n
    exact ((top_strict n).monotone (Nat.ceil_le.mpr
      ((div_le_iff₀ (step_pos n)).mpr (ha.trans_eq hj.symm)))).trans_eq hj
  · rintro ⟨i, hi, hl, hu⟩
    exact ⟨(bot_ge (edge_h n) hi).trans_lt hl, hu.trans (mem_cells.mp hi).2.2.2⟩

private theorem cell_formula (n : ℕ) (f : ℝ → ℝ) (i : ℕ) (hi : i ∈ cells n h a) :
    IntegrableOn (fun x => f (snap n x) / x) (Ioc (bot n i) (top n i)) ∧
    (∫ x in Ioc (bot n i) (top n i), f (snap n x) / x) = wt n i * f (top n i) := by
  have hb := h_pos.trans_le (bot_ge (edge_h n) hi)
  have ht := hb.trans (bot_lt n i)
  have he : EqOn (fun x => f (snap n x) / x) (fun x => f (top n i) * x⁻¹)
      (Ioc (bot n i) (top n i)) := by
    intro x hx
    simp only [snap_on_cell hi hx, div_eq_mul_inv]
  have hc : ContinuousOn (fun x : ℝ => f (top n i) * x⁻¹) (Icc (bot n i) (top n i)) :=
    continuousOn_const.mul (continuousOn_id.inv₀ (fun _ hx => (hb.trans_le hx.1).ne'))
  constructor
  · exact ((hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun he.symm measurableSet_Ioc
  · rw [setIntegral_congr_fun measurableSet_Ioc he, integral_const_mul,
      ← intervalIntegral.integral_of_le (bot_lt n i).le, integral_inv_of_pos hb ht,
      Real.log_div ht.ne' hb.ne', mul_comm]
    rfl

abbrev axis := volume.restrict (Ioc h a)

def disc (n : ℕ) (f : ℝ → ℝ) := ∑ i ∈ cells n h a, wt n i * f (top n i)

def cont (f : ℝ → ℝ) := ∫ x in Icc h a, f x / x

theorem disc_integrable (n : ℕ) (f : ℝ → ℝ) :
    Integrable (fun x => f (snap n x) / x) axis := by
  change IntegrableOn _ (Ioc h a)
  rw [cover n, integrableOn_finset_iUnion]
  exact fun i hi => (cell_formula n f i hi).1

theorem disc_eq (n : ℕ) (f : ℝ → ℝ) :
    disc n f = ∫ x, f (snap n x) / x ∂axis := by
  unfold axis
  rw [cover n, integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) _
    (fun i hi => (cell_formula n f i hi).1)]
  · exact Finset.sum_congr rfl fun i hi => (cell_formula n f i hi).2.symm
  · intro i _ j _ hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    rcases lt_or_gt_of_ne hij with ht | ht
    · exact not_lt.mpr (hx.2.trans (top_gap ht)) hy.1
    · exact not_lt.mpr (hy.2.trans (top_gap ht)) hx.1

theorem cont_eq (f : ℝ → ℝ) : cont f = ∫ x, f x / x ∂axis :=
  integral_Icc_eq_integral_Ioc


variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]

/-- Upper control survives summation in one variable, even when the
remaining parameters vary with the mesh. -/
structure Approx (f : ℕ → X → ℝ) (g : X → ℝ) : Prop where
  measurable : Measurable g
  bounds : ∃ c : ℝ, 0 ≤ c ∧ (∀ n p, f n p ∈ Icc 0 c) ∧ ∀ p, g p ∈ Icc 0 c
  upper : ∀ (p : X) (u : ℕ → X), Tendsto u atTop (𝓝 p) →
    ∀ r : ℝ, g p < r → ∀ᶠ n in atTop, f n (u n) < r

private theorem div_bound {g : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ x, g x ∈ Icc 0 c) :
    ∀ᵐ x ∂axis, g x / x ∈ Icc 0 (c / h) := by
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc h a) measurableSet_Ioc] with x hx
  have hx' := h_pos.trans hx.1
  exact ⟨div_nonneg (hg x).1 hx'.le, (div_le_div_of_nonneg_right (hg x).2 hx'.le).trans
    (div_le_div_of_nonneg_left hc h_pos hx.1.le)⟩

private theorem div_integrable {g : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ x, g x ∈ Icc 0 c) (hm : Measurable g) :
    Integrable (fun x => g x / x) axis := by
  refine Integrable.of_bound (hm.div measurable_id).aestronglyMeasurable (c / h) ?_
  filter_upwards [div_bound hc hg] with x hx
  simpa only [Real.norm_of_nonneg hx.1] using hx.2

private theorem int_bound {g : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ x, g x ∈ Icc 0 c) (hi : Integrable (fun x => g x / x) axis) :
    (∫ x, g x / x ∂axis) ∈ Icc 0 (axis.real univ * (c/h)) := by
  have he := div_bound hc hg
  refine ⟨integral_nonneg_of_ae (he.mono fun _ hx => hx.1), ?_⟩
  refine (integral_mono_ae hi (integrable_const (c/h)) (he.mono fun _ hx => hx.2)).trans_eq ?_
  rw [integral_const, smul_eq_mul]

theorem Approx.eventually {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hb : Approx f g) (r : ℝ) (hr : cont g < r) :
    ∀ᶠ n in atTop, disc n (f n) < r := by
  obtain ⟨c, hc, hf, hg⟩ := hb.bounds
  let F := fun n x => f n (snap n x) / x
  let G := fun x => g x / x
  let E := fun n x => max (F n x - G x) 0
  have hi (n) : Integrable (F n) axis := disc_integrable n (f n)
  have hj : Integrable G axis := div_integrable hc hg hb.measurable
  have he (n) : Integrable (E n) axis := ((hi n).sub hj).sup (integrable_const 0)
  have he' (n) : ∀ᵐ x ∂axis, ‖E n x‖ ≤ c/h := by
    filter_upwards [div_bound (g := fun x => f n (snap n x)) hc (fun x => hf n _),
      div_bound hc hg] with x hx hy
    have hl : 0 ≤ E n x := le_max_right _ _
    rw [Real.norm_of_nonneg hl]
    exact max_le ((sub_le_self _ hy.1).trans hx.2) (div_nonneg hc h_pos.le)
  have ht : ∀ᵐ x ∂axis, Tendsto (fun n => E n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc h a) measurableSet_Ioc] with x hx
    have hp := h_pos.trans hx.1
    refine tendsto_order.mpr ⟨fun b hb' => Eventually.of_forall
      (fun _ => hb'.trans_le (le_max_right _ _)), fun b hb' => ?_⟩
    filter_upwards [hb.upper x (fun n => snap n x) (snap_limit hp.le) (g x + b*x)
      (lt_add_of_pos_right _ (mul_pos hb' hp))] with n hn
    refine max_lt ?_ hb'
    change f n (snap n x) / x - g x / x < b
    rw [← sub_div, div_lt_iff₀ hp]
    linarith only [hn]
  have hlim : Tendsto (fun n => ∫ x, E n x ∂axis) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (μ := axis) (F := E) (f := fun _ => (0 : ℝ))
        (fun _ => c/h) (fun n => (he n).aestronglyMeasurable) (integrable_const _) he' ht)
  filter_upwards [hlim.eventually_lt_const (sub_pos.mpr hr)] with n hn
  rw [disc_eq]
  have hle : ∀ x, F n x ≤ G x + E n x := fun x => by
    have hmax : F n x - G x ≤ E n x := le_max_left _ _
    linarith only [hmax]
  have hh := integral_mono (hi n) (hj.add (he n)) hle
  rw [integral_add' hj (he n)] at hh
  refine hh.trans_lt ?_
  change (∫ x, E n x ∂axis) < r - cont g at hn
  rw [cont_eq] at hn
  exact (lt_sub_iff_add_lt'.mp hn)

def foldDisc (f : ℕ → X × ℝ → ℝ) (n : ℕ) (p : X) := disc n (fun x => f n (p, x))

def foldCont (g : X × ℝ → ℝ) (p : X) := cont (fun x => g (p, x))

theorem Approx.fold {f : ℕ → X × ℝ → ℝ} {g : X × ℝ → ℝ}
    (hb : Approx f g) : Approx (foldDisc f) (foldCont g) := by
  obtain ⟨c, hc, hf, hg⟩ := hb.bounds
  have hm (p : X) : Measurable (fun x => g (p,x)) :=
    hb.measurable.comp (measurable_const.prodMk measurable_id)
  constructor
  · exact ((hb.measurable.div measurable_snd).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Icc h a))).measurable
  · refine ⟨axis.real univ * (c/h), mul_nonneg measureReal_nonneg (div_nonneg hc h_pos.le),
      fun n p => ?_, fun p => ?_⟩
    · rw [foldDisc, disc_eq]
      exact int_bound (g := fun x => f n (p, snap n x)) hc (fun x => hf n _)
        (disc_integrable n (fun y => f n (p,y)))
    · rw [foldCont, cont_eq]
      exact int_bound hc (fun x => hg (p,x)) (div_integrable hc (fun x => hg (p,x)) (hm p))
  · intro p u hu r hr
    have hv : Approx (fun n x => f n (u n, x)) (fun x => g (p, x)) := by
      refine ⟨hm p, ⟨c, hc, fun n x => hf n _, fun x => hg _⟩, ?_⟩
      intro x v hv
      exact hb.upper (p,x) (fun n => (u n, v n)) (hu.prodMk_nhds hv)
    exact hv.eventually r hr

end WuChen.Bridge

end
