import Conjectures.Goldbach.ZwsSpectral.IsometryVarianceGroup

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- IsometrySymmetry.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Shape

variable {H : List ℝ → ℝ≥0∞} {s : ℝ}

def weighted (H : List ℝ → ℝ≥0∞) (l : List ℝ) :=
  (l.map (fun x => (ENNReal.ofReal x)⁻¹)).prod * H l

theorem regular_weighted (h : Regular H) : Regular (weighted H) := by
  intro α _ L hl
  have hm : Measurable (fun a => ((L a).map (fun x => (ENNReal.ofReal x)⁻¹)).prod) := by
    induction hl with
    | nil => exact measurable_const
    | cons hx _ ih =>
      simp only [List.map_cons, List.prod_cons]
      exact hx.ennreal_ofReal.inv.mul ih
  exact hm.mul (h hl)

theorem symmetric_weighted (h : Symmetric H) : Symmetric (weighted H) := by
  intro l k hp
  unfold weighted
  rw [(hp.map _).prod_eq, h hp]

def unordered (n : ℕ) (s : ℝ) (H : List ℝ → ℝ≥0∞) :=
  simplex n s (weighted H) / ((n+1).factorial : ℝ≥0∞)

def ordered (n : ℕ) (s : ℝ) (H : List ℝ → ℝ≥0∞) :=
  ∫⁻ r, ENNReal.ofReal (residual n r s)⁻¹ * H (lengths n r s) ∂cube n

theorem lengths_coords (n : ℕ) {α : Type} [MeasurableSpace α]
    {z : α → ℝ} {r : α → Stream} (hz : Measurable z) (hr : Measurable r) :
    Coordinates (fun a => lengths n (r a) (z a)) := by
  induction n generalizing z r with
  | zero => exact .cons hz .nil
  | succ n ih =>
    have hx : Measurable (fun a => z a * clip (r a 0)) := by unfold clip; fun_prop
    exact .cons hx (ih (hz.sub hx) (r := fun a i => r a (i+1)) (by fun_prop))

theorem residual_measurable (n : ℕ) {α : Type} [MeasurableSpace α]
    {z : α → ℝ} {r : α → Stream} (hz : Measurable z) (hr : Measurable r) :
    Measurable (fun a => residual n (r a) (z a)) := by
  induction n generalizing z r with
  | zero => exact hz
  | succ n ih =>
    have hx : Measurable (fun a => z a * clip (r a 0)) := by unfold clip; fun_prop
    exact ih (hz.sub hx) (r := fun a i => r a (i+1)) (by fun_prop)

theorem ordered_measurable (n : ℕ) (s : ℝ) (h : Regular H) :
    Measurable fun r => ENNReal.ofReal (residual n r s)⁻¹ * H (lengths n r s) :=
  (residual_measurable n (measurable_const (a := s)) measurable_id).inv.ennreal_ofReal.mul
    (h (lengths_coords n measurable_const measurable_id))

theorem scale_positive {G : ℝ → ℝ≥0∞} (hs : 0 < s) (hG : Measurable G) :
    (∫⁻ u, G (s*u) ∂seg 1) =
      (ENNReal.ofReal s)⁻¹ * ∫⁻ x, G x ∂seg s := by
  have hm : Measurable (fun x => s*x) := by fun_prop
  have he : (fun x => s*x) ⁻¹' Ioc 0 s = Ioc 0 1 := by
    ext x
    simp only [mem_preimage, mem_Ioc, mul_pos_iff_of_pos_left hs,
      mul_le_iff_le_one_right hs]
  have h := Measure.restrict_map (μ := (volume : Measure ℝ)) hm
    (measurableSet_Ioc (a := 0) (b := s))
  rw [he, Real.map_volume_mul_left hs.ne', Measure.restrict_smul, abs_of_pos (inv_pos.mpr hs),
    ENNReal.ofReal_inv_of_pos hs] at h
  rw [← lintegral_map hG hm, seg, ← h, lintegral_smul_measure]
  rfl
theorem ordered_succ (n : ℕ) (s : ℝ) (h : Regular H) :
    ordered (n+1) s H =
    ∫⁻ u, ordered n (s-s*u) (fun l => H (s*u :: l)) ∂seg 1 := by
  have hm := ordered_measurable (n+1) s h
  rw [ordered, cube, lintegral_map hm measurable_push]
  refine (lintegral_prod _ (hm.comp measurable_push).aemeasurable).trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_interior 1] with u hu
  simp only [Function.comp_apply, ordered, residual, lengths, push, clip, max_eq_left hu.1.le, min_eq_left hu.2.le]

theorem cancel_head (n : ℕ) (s : ℝ) (H : List ℝ → ℝ≥0∞) {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal x * simplex n s (fun l => weighted H (x::l)) =
      simplex n s (weighted (fun l => H (x::l))) := by
  rw [← simplex_mul n s ENNReal.ofReal_ne_top]
  have h : ENNReal.ofReal x ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hx
  simp only [weighted, List.map_cons, List.prod_cons, mul_assoc,
    ENNReal.mul_inv_cancel_left h ENNReal.ofReal_ne_top]
  rfl

theorem factorial_ordered (n : ℕ) (hs : 0 < s) (h : Regular H) (hp : Symmetric H) :
    ((n+1).factorial : ℝ≥0∞) * ordered n s H = simplex n s (weighted H) := by
  induction n generalizing s H with
  | zero => simp [ordered, cube, simplex, weighted, residual, lengths, ENNReal.ofReal_inv_of_pos hs]
  | succ n ih =>
    let G := fun x => ENNReal.ofReal x * simplex n (s-x) (fun l => weighted H (x::l))
    have hm : Measurable G := measurable_id.ennreal_ofReal.mul
      (sections n s (regular_weighted h))
    have he : ((n+1).factorial : ℝ≥0∞) * ordered (n+1) s H =
        (ENNReal.ofReal s)⁻¹ * firstMoment (n+1) s (weighted H) := by
      rw [ordered_succ n s h, first_succ, ← scale_positive hs hm, ← lintegral_const_mul' _ _
        (ENNReal.natCast_ne_top _)]
      apply lintegral_congr_ae
      filter_upwards [ae_interior 1] with u hu
      rw [ih (sub_pos.mpr (mul_lt_of_lt_one_right hs hu.2)) (h.cons _) (hp.cons _)]
      exact (cancel_head n _ H (mul_pos hs hu.1)).symm
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, he, mul_left_comm,
      ← uniform_moment (n+1) s (regular_weighted h) (symmetric_weighted hp),
      ENNReal.inv_mul_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hs) ENNReal.ofReal_ne_top]

theorem symmetrization (n : ℕ) (hs : 0 < s) (h : Regular H) (hp : Symmetric H) :
    ordered n s H = unordered n s H := by
  have hc : ((n+1).factorial : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n+1)
  rw [unordered, ← factorial_ordered n hs h hp, ENNReal.div_eq_inv_mul,
    ENNReal.inv_mul_cancel_left hc (ENNReal.natCast_ne_top _)]

def allLayers (s : ℝ) (H : List ℝ → ℝ≥0∞) := ∑' n, unordered n s H

theorem symmetrization_all (hs : 0 < s) (h : Regular H) (hp : Symmetric H) :
    (∫⁻ w : Sample, ENNReal.ofReal (residual w.1 w.2 s)⁻¹ *
      H (lengths w.1 w.2 s) ∂law) = allLayers s H := by
  have hm : Measurable (fun w : Sample => ENNReal.ofReal (residual w.1 w.2 s)⁻¹ *
      H (lengths w.1 w.2 s)) :=
    measurable_from_prod_countable_right fun n => ordered_measurable n s h
  rw [law, lintegral_sum_measure, allLayers]
  refine tsum_congr fun n => ?_
  rw [lintegral_map hm (show Measurable (Prod.mk n : Stream → Sample) from
    measurable_const.prodMk measurable_id)]
  exact symmetrization n hs h hp

theorem residual_nonneg (hs : 0 < s) (w : Sample) : 0 ≤ residual w.1 w.2 s := by
  suffices h : ∀ n r z, 0 ≤ z → 0 ≤ residual n r z from h _ _ _ hs.le
  intro n
  induction n with
  | zero => exact fun _ _ hz => hz
  | succ n ih =>
    exact fun _ _ hz => ih _ _ (sub_nonneg.mpr (mul_le_of_le_one_right hz (min_le_right _ _)))

def liftShape (s : ℝ) (F : List ℝ → ℝ) (w : Sample) :=
  (residual w.1 w.2 s)⁻¹ * F (lengths w.1 w.2 s)

def regularReal (F : List ℝ → ℝ) : Prop :=
  ∀ {α : Type} [MeasurableSpace α] {L : α → List ℝ}, Coordinates L →
    Measurable fun a => F (L a)

def symmetricReal (F : List ℝ → ℝ) : Prop :=
  ∀ {l k : List ℝ}, l.Perm k → F l = F k

def shapeIntegral (s : ℝ) (F : List ℝ → ℝ) :=
  (allLayers s (fun l => ENNReal.ofReal (F l))).toReal -
    (allLayers s (fun l => ENNReal.ofReal (- F l))).toReal

theorem signed_positive {F : List ℝ → ℝ} (hs : 0 < s) (h : regularReal F) (hp : symmetricReal F) :
    (∫⁻ w, ENNReal.ofReal (liftShape s F w) ∂law) =
      allLayers s (fun l => ENNReal.ofReal (F l)) := by
  rw [← symmetrization_all hs (fun {_} _ {_} hl => (h hl).ennreal_ofReal)
    (fun {l k} hj => congrArg ENNReal.ofReal (hp hj))]
  exact lintegral_congr fun w => ENNReal.ofReal_mul (inv_nonneg.mpr (residual_nonneg hs w))

theorem symmetrization_signed {F : List ℝ → ℝ} (hs : 0 < s) (h : regularReal F)
    (hp : symmetricReal F) (hi : Integrable (liftShape s F) law) :
    allLayers s (fun l => ENNReal.ofReal |F l|) < ∞ ∧
    shapeIntegral s F = ∫ w, liftShape s F w ∂law := by
  constructor
  · have he : liftShape s (fun l => |F l|) = fun w => |liftShape s F w| := by
      ext w
      simp only [liftShape, abs_mul, abs_of_nonneg (inv_nonneg.mpr (residual_nonneg hs w))]
    rw [← signed_positive (F := fun l => |F l|) hs (fun {_} _ {_} hl => continuous_abs.measurable.comp (h hl))
      (fun hj => congrArg abs (hp hj)), he]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => abs_nonneg _)).mp
      hi.abs.hasFiniteIntegral
  · have he : liftShape s (fun l => - F l) = fun w => - liftShape s F w := by
      ext w; simp [liftShape]
    rw [shapeIntegral, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
      signed_positive hs h hp, ← signed_positive (F := fun l => - F l) hs
        (fun {_} _ {_} hl => (h hl).neg) (fun hj => congrArg Neg.neg (hp hj)), he]

theorem regular_wave {α : Type} [MeasurableSpace α] {L : α → List ℝ} (hl : Coordinates L)
    {u : α → ℝ} (hu : Measurable u) : Measurable fun a => Wave.X (L a) (u a) := by
  unfold Wave.X
  induction hl generalizing u with
  | nil => exact hu.max measurable_const
  | cons hx _ ih =>
    simp only [Wave.diff]
    exact (ih hu).sub (ih (hu.sub hx))

theorem wave_lift {a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    liftShape s (fun l => Wave.X l a * Wave.X l b) =
      fun w => observe s w (stepClass s a) * observe s w (stepClass s b) := by
  ext w
  rw [step_observation hs ha, step_observation hs hb, div_mul_div_comm,
    ← sq, Real.sq_sqrt (residual_nonneg hs w), liftShape, div_eq_mul_inv, mul_comm]

theorem unordered_ramp_gram {a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    allLayers s (fun l => ENNReal.ofReal |Wave.X l a * Wave.X l b|) < ∞ ∧
    shapeIntegral s (fun l => Wave.X l a * Wave.X l b) = min (min s a) b := by
  have hi : Integrable (liftShape s (fun l => Wave.X l a * Wave.X l b)) law := by
    rw [wave_lift hs ha hb]
    exact (observation_mem hs _).integrable_mul (observation_mem hs _)
  have hm : regularReal (fun l => Wave.X l a * Wave.X l b) :=
    fun {_} _ {_} hl => (regular_wave hl measurable_const).mul (regular_wave hl measurable_const)
  have hp : symmetricReal (fun l => Wave.X l a * Wave.X l b) :=
    fun h => congrArg₂ (· * ·) (Wave.diff_perm Wave.ramp h a) (Wave.diff_perm Wave.ramp h b)
  have he := symmetrization_signed hs hm hp hi
  rw [wave_lift hs ha hb, step_gram hs ha hb] at he
  exact he

end SpectralChen.Shape
end
end
