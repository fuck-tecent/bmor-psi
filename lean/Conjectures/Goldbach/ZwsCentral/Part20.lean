import Conjectures.Goldbach.ZwsCentral.Part18
import Conjectures.Goldbach.ZwsCentral.Part19
import Mathlib.Data.List.Sort

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

-- IsometryHigh.lean
section
noncomputable section
open MeasureTheory Set Filter
namespace SpectralChen.Shape
open Wave

def highShape (l : List ℝ) := if 5 ≤ l.length then charge ratio (A l) (B l) else 0

private theorem high_cut :
    liftShape 1 highShape = {w : Sample | 4 ≤ w.1}.indicator rowCost := by
  ext w
  rw [rowCost_eq, liftShape, highShape, lengths_count]
  by_cases hn : 4 ≤ w.1
  · rw [indicator_of_mem (show w ∈ {w : Sample | 4 ≤ w.1} from hn), liftShape,
      rowShape, lengths_count, ite_eq_left (by omega : 5 ≤ w.1+1),
      ite_eq_left (by omega : 3 ≤ w.1+1)]
  · rw [indicator_of_notMem (show w ∉ {w : Sample | 4 ≤ w.1} from hn),
      ite_eq_right (by omega : ¬ 5 ≤ w.1+1), mul_zero]

private theorem regular_high : regularReal highShape := by
  intro α _ L hL
  have hm : Measurable (fun x => (L x).length) := by
    induction hL with
    | nil => exact measurable_const
    | cons _ _ ih => exact ih.add_const 1
  have hA : Measurable fun x => A (L x) := (regular_wave hL measurable_const).div_const _
  have hB : Measurable fun x => B (L x) := (regular_wave hL measurable_const).div_const _
  have hc : Continuous fun p : ℝ × ℝ => charge ratio p.1 p.2 := by
    simp_rw [charge_eq]
    exact (firstMass_continuous ratio_ge continuous_fst continuous_snd).add
      (secondMass_continuous ratio_ge continuous_fst continuous_snd)
  have hd := hc.measurable.comp (hA.prodMk hB)
  simp only [Function.comp_def] at hd
  exact Measurable.ite (measurableSet_le (measurable_const (a := (5:ℕ))) hm) hd measurable_const

theorem high_cost :
    shapeIntegral 1 highShape = ∫ w in {w : Sample | 4 ≤ w.1}, rowCost w ∂law := by
  have hp : symmetricReal highShape := by
    intro l k h
    simp only [highShape, h.length_eq, A, B, X, diff_perm _ h]
  have hm : MeasurableSet {w : Sample | 4 ≤ w.1} := measurableSet_le measurable_const measurable_fst
  have hi : Integrable (liftShape 1 highShape) law := by
    rw [high_cut]
    exact rowCost_integrable.indicator hm
  rw [(symmetrization_signed zero_lt_one regular_high hp hi).2, high_cut, integral_indicator hm]

def highAB (l : List ℝ) := if 5 ≤ l.length then A l * B l else 0

theorem unordered_high_gram :
    shapeIntegral 1 highAB =
    ∫ x, ∫ v, ∫ r,
      let y := (1-x)*v
      let z := (1-x-y)*r
      let s := 1-x-y-z
      (gramTable s x y z a b - massTable s x y z a * massTable s x y z b / s) / a
      ∂seg 1 ∂seg 1 ∂seg 1 := by
  have hm : MeasurableSet {w : Sample | 4 ≤ w.1} := measurableSet_le measurable_const measurable_fst
  have he : liftShape 1 highAB =
      {w : Sample | 4 ≤ w.1}.indicator (fun w => wave A w * wave B w) := by
    rw [wave_product]
    ext w
    rw [liftShape, highAB, lengths_count]
    by_cases hn : 4 ≤ w.1
    · rw [indicator_of_mem (show w ∈ {w : Sample | 4 ≤ w.1} from hn),
        liftShape, ite_eq_left (by omega : 5 ≤ w.1+1)]
    · rw [indicator_of_notMem (show w ∉ {w : Sample | 4 ≤ w.1} from hn),
        ite_eq_right (by omega : ¬ 5 ≤ w.1+1), mul_zero]
  have hi : Integrable (liftShape 1 highAB) law := by
    rw [he]
    exact (mem_A.integrable_mul mem_B).indicator hm
  have hp : symmetricReal highAB := by
    intro l k h
    simp only [highAB, h.length_eq, A, B, X, diff_perm _ h]
  have hr : regularReal highAB := by
    intro α _ L hL
    have hL' : Measurable (fun x => (L x).length) := by
      induction hL with
      | nil => exact measurable_const
      | cons _ _ ih => exact ih.add_const 1
    have hA : Measurable fun x => A (L x) := (regular_wave hL measurable_const).div_const _
    have hB : Measurable fun x => B (L x) := (regular_wave hL measurable_const).div_const _
    exact Measurable.ite (measurableSet_le (measurable_const (a := (5:ℕ))) hL') (hA.mul hB)
      measurable_const
  rw [(symmetrization_signed zero_lt_one hr hp hi).2, he, integral_indicator hm,
    ← high_gram a a_pos.le b_pos.le]
  apply integral_congr_ae
  filter_upwards with w
  rw [step_observation zero_lt_one a_pos.le, step_observation zero_lt_one b_pos.le,
    wave, wave, A, B, div_mul_div_comm, div_mul_div_comm,
    Real.mul_self_sqrt a_pos.le, div_mul_div_comm]
  ring

def conditioned (s x y z t : ℝ) (w : Sample) := markedWave s x y z t w / Real.sqrt a

def fiberCharge (τ d s x y z : ℝ) (w : Sample) :=
  charge τ (conditioned s x y z a w) (conditioned s x y z d w)

def fiberCost (s x y z : ℝ) (w : Sample) :=
  charge ratio (conditioned s x y z a w) (conditioned s x y z b w)

def fiberMean (s x y z : ℝ) :=
  ∫ w in {w : Sample | 1 ≤ w.1}, fiberCost s x y z w ∂law

theorem conditioned_mem {s : ℝ} (hs : 0 < s) (x y z t : ℝ) :
    MemLp (conditioned s x y z t) 2 law := by
  have h := (observation_mem hs (markedProfile s x y z t)).const_mul (Real.sqrt a)⁻¹
  exact h.ae_eq (Eventually.of_forall fun w => by
    rw [marked_observation hs, conditioned, div_eq_inv_mul])

theorem conditioned_measurable (s x y z t : ℝ) : Measurable (conditioned s x y z t) := by
  apply measurable_from_prod_countable_right
  intro n
  have hl : Coordinates (fun r : Stream => x::y::z::lengths n r s) :=
    .cons measurable_const (.cons measurable_const (.cons measurable_const
      (lengths_coords n measurable_const measurable_id)))
  exact ((regular_wave hl (measurable_const (a := t))).div
    (residual_measurable n (measurable_const (a := s)) measurable_id).sqrt).div_const _

theorem fiberCharge_integrable {τ s : ℝ} (d : ℝ) (hτ : 1 ≤ τ) (hs : 0 < s) (x y z : ℝ) :
    Integrable (fiberCharge τ d s x y z) law := by
  have h (t : ℝ) := conditioned_mem hs x y z t
  exact charge_integrable hτ (conditioned_measurable s x y z a)
    (conditioned_measurable s x y z d)
    ((memLp_two_iff_integrable_sq (h a).aestronglyMeasurable).mp (h a))
    ((memLp_two_iff_integrable_sq (h d).aestronglyMeasurable).mp (h d))

theorem fiber_integrable {s : ℝ} (hs : 0 < s) (x y z : ℝ) :
    Integrable (fiberCost s x y z) law :=
  fiberCharge_integrable b ratio_ge hs x y z

theorem high_cost_table :
    shapeIntegral 1 highShape =
    ∫ x, ∫ v, ∫ r,
      let y := (1-x)*v
      let z := (1-x-y)*r
      fiberMean (1-x-y-z) x y z ∂seg 1 ∂seg 1 ∂seg 1 := by
  rw [high_cost, three_marks_signed rowCost_integrable.integrableOn]
  apply integral_congr_ae
  filter_upwards [ae_interior 1] with x hx
  apply integral_congr_ae
  filter_upwards [ae_interior 1] with v hv
  apply integral_congr_ae
  filter_upwards [ae_interior 1] with r hr
  unfold fiberMean
  apply integral_congr_ae
  filter_upwards with w
  have hA (t : ℝ) (ht : 0 ≤ t) (p : Sample) :
      wave (fun l => X l t / Real.sqrt a) p = observe 1 p (stepClass 1 t) / Real.sqrt a := by
    rw [wave, step_observation zero_lt_one ht]
    ring
  rw [rowCost, ite_eq_left (by simp [prepend] :
    2 ≤ (prepend x (prepend v (prepend r w))).1)]
  unfold A B
  rw [hA a a_pos.le, hA b b_pos.le,
    three_wave (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hr) w a_pos.le,
    three_wave (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hr) w b_pos.le]
  rfl

def evenTable (s x y z t u : ℝ) :=
  (gramTable s x y z t u - reverseTable s x y z t u) / (2*a)

def oddTable (s x y z t u : ℝ) :=
  (gramTable s x y z t u + reverseTable s x y z t u) / (2*a) -
    massTable s x y z t * massTable s x y z u / (a*s)

def supportAt (τ d p : ℝ) (Q : ℝ → ℝ → ℝ) :=
  tangentH τ p * (tangentU τ p ^ 2 * Q a a + 2 * tangentU τ p * Q a d + Q d d)

def supportValue (p : ℝ) (Q : ℝ → ℝ → ℝ) :=
  tangentH ratio p * (tangentU ratio p ^ 2 * Q a a + 2 * tangentU ratio p * Q a b + Q b b)

private theorem product_eq (s x y z t u : ℝ) (w : Sample) :
    markedProduct s x y z a t u w =
      conditioned s x y z t w * conditioned s x y z u w := by
  rw [markedProduct, conditioned, conditioned, div_mul_div_comm, Real.mul_self_sqrt a_pos.le]

theorem tangent_average_at {τ s x y z p : ℝ} (d : ℝ) (hτ : 1 ≤ τ) (hs : 0 < s) (hp : 0 < p)
    (S : Set Sample) (Q : ℝ → ℝ → ℝ)
    (hQ : ∀ t u, (∫ w in S, markedProduct s x y z a t u w ∂law) = Q t u) :
    (∫ w in S, fiberCharge τ d s x y z w ∂law) ≤ supportAt τ d p Q := by
  let P := markedProduct s x y z a
  let U := tangentU τ p
  let H := tangentH τ p
  have hi (t u : ℝ) : Integrable (P t u) (law.restrict S) := by
    have he : P t u = fun w => conditioned s x y z t w * conditioned s x y z u w :=
      funext (product_eq _ _ _ _ _ _)
    rw [he]
    exact ((conditioned_mem hs x y z t).integrable_mul
      (conditioned_mem hs x y z u)).integrableOn
  have h1 := (hi a a).const_mul (U^2)
  have h2 := (hi a d).const_mul (2*U)
  have h3 := hi d d
  have h4 := ((h1.add h2).add h3).const_mul H
  refine (integral_mono (fiberCharge_integrable d hτ hs x y z).integrableOn h4 ?_).trans_eq ?_
  · intro w
    simp only [Pi.add_apply, P, product_eq, fiberCharge]
    refine (tangent_charge hτ hp _ _).trans_eq ?_
    unfold U H
    ring
  · rw [integral_const_mul, integral_add' (h1.add h2) h3, integral_add' h1 h2,
      integral_const_mul, integral_const_mul]
    unfold P
    rw [hQ, hQ, hQ]
    rfl

theorem tangent_average {s x y z p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (S : Set Sample) (Q : ℝ → ℝ → ℝ)
    (hQ : ∀ t u, (∫ w in S, markedProduct s x y z a t u w ∂law) = Q t u) :
    (∫ w in S, fiberCost s x y z w ∂law) ≤ supportValue p Q :=
  tangent_average_at b ratio_ge hs hp S Q hQ

theorem fiber_split {F : Sample → ℝ} (hi : Integrable F law) :
    (∫ w in {w : Sample | 1 ≤ w.1}, F w ∂law) =
    (∫ w in negativeParity, F w ∂law) + (∫ w in positiveTail, F w ∂law) := by
  have he : {w : Sample | 1 ≤ w.1} = negativeParity ∪ positiveTail := by
    ext w
    simp only [mem_union, negativeParity, positiveTail, mem_compl_iff, Set.mem_sdiff,
      positiveParity, mem_ofPred_eq, Nat.one_le_iff_ne_zero]
    by_cases hw : w.1 = 0
    · simp [hw]
    · simp only [hw, not_false_eq_true, and_true]
      exact iff_of_true hw (Classical.em _).symm
  have hd : Disjoint positiveTail negativeParity :=
    disjoint_left.mpr fun _ hw h' => h' hw.1
  rw [he, union_comm,
    setIntegral_union hd measurable_positive.compl hi.integrableOn hi.integrableOn, add_comm]


theorem fiber_bound {s p q : ℝ} (hs : 0 < s) (hp : 0 < p) (hq : 0 < q) (x y z : ℝ) :
    fiberMean s x y z ≤ supportValue p (evenTable s x y z) +
      supportValue q (oddTable s x y z) := by
  rw [fiberMean, fiber_split (fiber_integrable hs x y z)]
  exact add_le_add
    (tangent_average hs hp _ _ (three_even hs x y z a))
    (tangent_average hs hq _ _ (three_odd hs x y z a))

theorem fiber_nonneg (s x y z : ℝ) : 0 ≤ fiberMean s x y z := by
  apply integral_nonneg
  intro w
  have h := masses_bound ratio_ge (conditioned s x y z a w) (conditioned s x y z b w)
  rw [fiberCost, charge_eq]
  exact add_nonneg h.1 h.2.1

abbrev unitCube := (seg 1).prod ((seg 1).prod (seg 1))


theorem high_certificate {G : ℝ × ℝ × ℝ → ℝ} (hi : Integrable G unitCube)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, ∀ r ∈ Ioo (0:ℝ) 1,
      let y := (1-x)*v
      let z := (1-x-y)*r
      let s := 1-x-y-z
      ∃ p > 0, ∃ q > 0, supportValue p (evenTable s x y z) +
        supportValue q (oddTable s x y z) ≤ G (x,v,r)) :
    shapeIntegral 1 highShape ≤ ∫ u, G u ∂unitCube := by
  rw [high_cost_table, unitCube, integral_prod G hi]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
    integral_nonneg fun v => integral_nonneg fun r => fiber_nonneg _ _ _ _) hi.integral_prod_left ?_
  filter_upwards [hi.prod_right_ae, ae_interior 1] with x hix hx
  rw [integral_prod _ hix]
  refine integral_mono_of_nonneg (Eventually.of_forall fun v =>
    integral_nonneg fun r => fiber_nonneg _ _ _ _) hix.integral_prod_left ?_
  filter_upwards [hix.prod_right_ae, ae_interior 1] with v hiv hv
  refine integral_mono_of_nonneg (Eventually.of_forall fun r => fiber_nonneg _ _ _ _) hiv ?_
  filter_upwards [ae_interior 1] with r hr
  have hy := sub_pos.mpr (mul_lt_of_lt_one_right (sub_pos.mpr hx.2) hv.2)
  have hs := sub_pos.mpr (mul_lt_of_lt_one_right hy hr.2)
  obtain ⟨p,hp,q,hq,hpq⟩ := h x hx v hv r hr
  exact (fiber_bound hs hp hq _ _ _).trans hpq

end SpectralChen.Shape
end
end

-- IsometryFour.lean
section
noncomputable section
open MeasureTheory Set Filter
namespace SpectralChen.Shape
open Wave

private theorem sign_three {x y z t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (ht : 0 ≤ t) (hs : x+y+z ≤ 2*t) :
    X [z,y,x] t ≤ 0 := by
  by_cases h : t ≤ z
  · rw [X_inert (show ∀ u ∈ [y,x], 0 ≤ u by simp [hx,hx.trans hxy]) h,
      (pair_done (hx.trans hxy) hx (by linarith : y+x ≤ t)).1]
  simp only [X, diff, ramp_pos ht, ramp_pos (show 0 ≤ t-z by linarith),
    ramp_pos (show 0 ≤ t-y by linarith), ramp_pos (show 0 ≤ t-x by linarith)]
  simp only [ramp, max_def]
  split_ifs <;> linarith

private theorem done_three {x y z t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hs : x+y+z ≤ t) : X [z,y,x] t = 0 := by
  change X [y,x] t - X [y,x] (t-z) = 0
  rw [(pair_done (hx.trans hxy) hx (by linarith : y+x ≤ t)).1,
    (pair_done (hx.trans hxy) hx (by linarith : y+x ≤ t-z)).1, sub_zero]

private theorem sign_four {x y z w t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hzw : z ≤ w) (hs : w+z+y+x = 1) (ht : 1/3 ≤ t) (hu : t ≤ 2/5) :
    X [w,z,y,x] t ≤ 0 := by
  by_cases h : t ≤ w
  · rw [X_inert (show ∀ u ∈ [z,y,x], 0 ≤ u by
      simp [hx,hx.trans hxy,(hx.trans hxy).trans hyz]) h]
    exact sign_three hx hxy hyz (by linarith) (by linarith)
  simp only [X, diff, ramp_pos (show 0 ≤ t by linarith),
    ramp_pos (show 0 ≤ t-x by linarith), ramp_pos (show 0 ≤ t-y by linarith),
    ramp_pos (show 0 ≤ t-z by linarith), ramp_pos (show 0 ≤ t-w by linarith),
    ramp_neg (show t-w-z ≤ 0 by linarith), ramp_neg (show t-w-y ≤ 0 by linarith),
    ramp_neg (show t-w-z-y ≤ 0 by linarith), ramp_neg (show t-w-z-x ≤ 0 by linarith),
    ramp_neg (show t-w-y-x ≤ 0 by linarith), ramp_neg (show t-z-y-x ≤ 0 by linarith),
    ramp_neg (show t-w-z-y-x ≤ 0 by linarith)]
  simp only [ramp, max_def]
  split_ifs <;> linarith

theorem four_sorted_at {b x y z w : ℝ} (hb : 1/3 ≤ b) (hbu : b ≤ 2/5) (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hzw : z ≤ w) (hs : w+z+y+x = 1) :
    X [w,z,y,x] a * X [w,z,y,x] b ≤ 0 := by
  have hp : ∀ u ∈ [z,y,x], 0 ≤ u := by simp [hx,hx.trans hxy,(hx.trans hxy).trans hyz]
  by_cases h : a ≤ z
  · have ha : 0 ≤ X [w,z,y,x] a := by
      rw [X_inert hp (h.trans hzw), X_inert
        (show ∀ u ∈ [y,x], 0 ≤ u by simp [hx,hx.trans hxy]) h]
      exact (X_two a_pos.le (hx.trans hxy) hx).1
    exact mul_nonpos_of_nonneg_of_nonpos ha (sign_four hx hxy hyz hzw hs hb hbu)
  have he : x+y+z ≤ b := by unfold a at h; linarith
  rw [X_inert hp (show b ≤ w by unfold a at h; linarith [hbu]),
    done_three hx hxy hyz he, mul_zero]

theorem four_sorted {x y z w : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hzw : z ≤ w) (hs : w+z+y+x = 1) :
    X [w,z,y,x] a * X [w,z,y,x] b ≤ 0 :=
  four_sorted_at (by norm_num [b,gap]) b_le hx hxy hyz hzw hs

theorem four_sign_at {b : ℝ} (hb : 1/3 ≤ b) (hbu : b ≤ 2/5) {l : List ℝ} (hl : l.length = 4) (hp : ∀ x ∈ l, 0 ≤ x)
    (hs : l.sum = 1) : X l a * X l b ≤ 0 := by
  have he := List.mergeSort_perm l (fun x y => decide (x ≥ y))
  have ho := List.pairwise_mergeSort' (· ≥ ·) l
  obtain ⟨w,z,y,x,hsort⟩ := List.length_eq_four.mp (he.length_eq.trans hl)
  rw [hsort] at he ho
  have hx : 0 ≤ x := hp x (he.mem_iff.mp (by simp))
  have ht := he.sum_eq.trans hs
  simp only [List.sum_cons, List.sum_nil, add_zero] at ht
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, List.Pairwise.nil] at ho
  rw [← show X [w,z,y,x] a = X l a from diff_perm _ he a,
    ← show X [w,z,y,x] b = X l b from diff_perm _ he b]
  exact four_sorted_at hb hbu hx ho.2.2 ho.2.1.1 ho.1.1 (by linarith)

theorem four_sign {l : List ℝ} (hl : l.length = 4) (hp : ∀ x ∈ l, 0 ≤ x)
    (hs : l.sum = 1) : A l * B l ≤ 0 := by
  rw [AB]
  exact div_nonpos_of_nonpos_of_nonneg
    (four_sign_at (by norm_num [b,gap]) b_le hl hp hs) a_pos.le

theorem zero_charge_of_nonpos {u v : ℝ} (h : u*v ≤ 0) : charge ratio u v = 0 := by
  have he : u^2 * max (v/u) 0 = 0 := by
    rw [scaled_positive_part, max_eq_right h]
  rcases mul_eq_zero.mp he with h₁ | h₂
  · rw [charge, h₁, zero_mul]
  · simp [charge, h₂, penalty, response]

theorem four_cost {l : List ℝ} (hl : l.length = 4) (hp : ∀ x ∈ l, 0 ≤ x)
    (hs : l.sum = 1) : charge ratio (A l) (B l) = 0 :=
  zero_charge_of_nonpos (four_sign hl hp hs)

private theorem split_ae :
    rowCost =ᵐ[law] {w : Sample | w.1 = 2}.indicator rowCost +
      {w : Sample | 4 ≤ w.1}.indicator rowCost := by
  filter_upwards [compact_exhaustion] with w hw
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw
  have hp : ∀ x ∈ lengths w.1 w.2 1, 0 ≤ x :=
    fun x hx => le_trans (by positivity) (hj.2.2 x hx)
  have h4 (h : w.1 = 3) : rowCost w = 0 := by
    have hn : (lengths w.1 w.2 1).length = 4 := by rw [lengths_count, h]
    rw [rowCost_eq, liftShape, rowShape, hn, ite_eq_left (by decide : 3 ≤ 4),
      four_cost hn hp (lengths_sum _ _ _), mul_zero]
  rcases lt_trichotomy w.1 2 with h | h | h
  · simp [Set.indicator, rowCost, h.ne, h.not_ge, show ¬4 ≤ w.1 by omega]
  · simp [Set.indicator, h]
  · by_cases he : w.1 = 3
    · simp [Set.indicator, h4 he]
    · simp [Set.indicator, h.ne', show 4 ≤ w.1 by omega]


def thirdCost := ∫ w in {w : Sample | w.1 = 2}, rowCost w ∂law

theorem rowCost_split : (∫ w, rowCost w ∂law) = thirdCost + shapeIntegral 1 highShape := by
  have h3 : MeasurableSet {w : Sample | w.1 = 2} := measurable_fst (measurableSet_singleton 2)
  have h5 : MeasurableSet {w : Sample | 4 ≤ w.1} := measurableSet_le measurable_const measurable_fst
  rw [integral_congr_ae split_ae, integral_add' (rowCost_integrable.indicator h3)
    (rowCost_integrable.indicator h5), integral_indicator h3, integral_indicator h5,
    high_cost, thirdCost]


theorem row_certificate {G : ℝ × ℝ × ℝ → ℝ} (hi : Integrable G unitCube)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, ∀ r ∈ Ioo (0:ℝ) 1,
      let y := (1-x)*v
      let z := (1-x-y)*r
      let s := 1-x-y-z
      ∃ p > 0, ∃ q > 0, supportValue p (evenTable s x y z) +
        supportValue q (oddTable s x y z) ≤ G (x,v,r))
    {C D : ℝ} (hc : thirdCost ≤ C) (hd : (∫ u, G u ∂unitCube) ≤ D) :
    (∫ w, rowCost w ∂law) ≤ C + D := by
  rw [rowCost_split]
  exact add_le_add hc ((high_certificate hi h).trans hd)

open scoped ENNReal

def level (n : ℕ) := {w : Sample | w.1 = n}

theorem measurable_level (n : ℕ) : MeasurableSet (level n) :=
  measurable_fst (measurableSet_singleton n)

theorem level_measure (n : ℕ) :
    law.restrict (level n) = (cube n).map (Prod.mk n) := by
  have hm (i : ℕ) : Measurable (Prod.mk i : Stream → Sample) :=
    measurable_const.prodMk measurable_id
  ext S hs
  rw [Measure.restrict_apply hs, law, Measure.sum_apply _ (hs.inter (measurable_level _)),
    tsum_eq_single n]
  · rw [Measure.map_apply (hm n) (hs.inter (measurable_level _)), Measure.map_apply (hm n) hs]
    congr 1
    ext r
    simp [level]
  · intro i hi
    rw [Measure.map_apply (hm i) (hs.inter (measurable_level _))]
    have he : Prod.mk i ⁻¹' (S ∩ level n) = ∅ := by ext r; simp [level, hi]
    rw [he, measure_empty]


def simplexMass (n : ℕ) (F : List ℝ → ℝ) :=
  (unordered n 1 (fun l => ENNReal.ofReal (F l))).toReal

theorem level_integral (n : ℕ) {F : List ℝ → ℝ} (hr : regularReal F)
    (hp : symmetricReal F) (hn : ∀ l, 0 ≤ F l)
    (hi : IntegrableOn (liftShape 1 F) (level n) law) :
    (∫ w in level n, liftShape 1 F w ∂law) = simplexMass n F := by
  let H := fun l => ENNReal.ofReal (F l)
  have hm : Regular H := fun {_} _ {_} hl => (hr hl).ennreal_ofReal
  have hs : Symmetric H := fun h => congrArg ENNReal.ofReal (hp h)
  have h₀ (w : Sample) : 0 ≤ liftShape 1 F w :=
    mul_nonneg (inv_nonneg.mpr (residual_nonneg zero_lt_one w)) (hn _)
  rw [← ENNReal.toReal_ofReal (integral_nonneg h₀), ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall h₀), simplexMass, ← symmetrization n zero_lt_one hm hs]
  congr 1
  have he : Measurable (fun w => ENNReal.ofReal (liftShape 1 F w)) := by
    apply measurable_from_prod_countable_right
    intro k
    exact ((residual_measurable k measurable_const measurable_id).inv.mul
      (hr (lengths_coords k measurable_const measurable_id))).ennreal_ofReal
  rw [level_measure, lintegral_map he (show Measurable (Prod.mk n : Stream → Sample)
    from measurable_const.prodMk measurable_id), ordered]
  exact lintegral_congr fun r => ENNReal.ofReal_mul
    (inv_nonneg.mpr (residual_nonneg zero_lt_one (n,r)))

def thirdDensity (l : List ℝ) := charge ratio (A l) (B l)

theorem third_simplex : thirdCost = simplexMass 2 thirdDensity := by
  have hr : regularReal thirdDensity := by
    intro α _ L hl
    have hA : Measurable fun u => A (L u) := (regular_wave hl measurable_const).div_const _
    have hB : Measurable fun u => B (L u) := (regular_wave hl measurable_const).div_const _
    have hc : Continuous fun p : ℝ × ℝ => charge ratio p.1 p.2 := by
      simp_rw [charge_eq]
      exact (firstMass_continuous ratio_ge continuous_fst continuous_snd).add
        (secondMass_continuous ratio_ge continuous_fst continuous_snd)
    have h := hc.measurable.comp (hA.prodMk hB)
    simp only [Function.comp_def] at h
    exact h
  have hp : symmetricReal thirdDensity := by
    intro l k h
    simp only [thirdDensity, A, B, X, diff_perm _ h]
  have hn (l : List ℝ) : 0 ≤ thirdDensity l := by
    have h := masses_bound ratio_ge (A l) (B l)
    rw [thirdDensity, charge_eq]
    exact add_nonneg h.1 h.2.1
  have he : rowCost =ᵐ[law.restrict (level 2)] liftShape 1 thirdDensity := by
    filter_upwards [ae_restrict_mem (measurable_level 2)] with w hw
    have he : w.1 = 2 := hw
    rw [rowCost_eq, liftShape, rowShape, lengths_count,
      ite_eq_left (by omega : 3 ≤ w.1+1)]
    rfl
  exact (integral_congr_ae he).trans (level_integral 2 hr hp hn
    (Integrable.congr rowCost_integrable.integrableOn he))

theorem long_simplex (n : ℕ) :
    (∫ w in level n, wave V w ^ 2 ∂law) = simplexMass n (fun l => V l ^ 2) := by
  have hr : regularReal (fun l => V l ^ 2) := fun {_} _ {_} hl => (regular_V hl).pow_const 2
  have hp : symmetricReal (fun l => V l ^ 2) := by
    intro l k h
    simp only [V, rawV, X, Y, diff_perm _ h]
  have hi := (memLp_two_iff_integrable_sq mem_V.aestronglyMeasurable).mp mem_V
  have he : (fun w => wave V w ^ 2) = liftShape 1 (fun l => V l ^ 2) := by
    simp only [sq, wave_product]
  rw [he] at hi ⊢
  exact level_integral n hr hp (fun _ => sq_nonneg _) hi.integrableOn

theorem tail_from_four {f : Sample → ℝ} (hi : Integrable f law) :
    (∫ w in {w : Sample | 3 ≤ w.1}, f w ∂law) =
    (∫ w, f w ∂law) - ((∫ w in level 0, f w ∂law) + (∫ w in level 1, f w ∂law) +
      ∫ w in level 2, f w ∂law) := by
  let S := level 0 ∪ level 1 ∪ level 2
  have hm : MeasurableSet S :=
    ((measurable_level 0).union (measurable_level 1)).union (measurable_level 2)
  have h₀ : Disjoint (level 0) (level 1) := by
    rw [Set.disjoint_left]; intro w h h'; simp [level] at h h'; omega
  have h₁ : Disjoint (level 0 ∪ level 1) (level 2) := by
    rw [Set.disjoint_left]; intro w h h'; simp [level] at h h'; omega
  have he : {w : Sample | 3 ≤ w.1} = Sᶜ := by
    ext w
    simp only [S, level, mem_compl_iff, mem_union, mem_ofPred_eq]
    omega
  rw [he]
  have h := integral_add_compl hm hi
  conv_lhs at h => lhs; unfold S; rw [setIntegral_union h₁ (measurable_level 2) hi.integrableOn
    hi.integrableOn, setIntegral_union h₀ (measurable_level 1) hi.integrableOn hi.integrableOn]
  exact eq_sub_of_add_eq' h


theorem longCost_split :
    (∫ w, longCost w ∂law) =
      K - (simplexMass 0 (fun l => V l ^ 2) + simplexMass 1 (fun l => V l ^ 2) +
        simplexMass 2 (fun l => V l ^ 2)) := by
  have hm : MeasurableSet {w : Sample | 3 ≤ w.1} := measurableSet_le measurable_const measurable_fst
  have he : longCost = {w : Sample | 3 ≤ w.1}.indicator (fun w => wave V w ^ 2) := by
    ext w
    by_cases h : 3 ≤ w.1 <;> simp [longCost, Set.indicator, h]
  rw [he, integral_indicator hm, ← long_simplex, ← long_simplex, ← long_simplex, ← norm_V]
  exact tail_from_four ((memLp_two_iff_integrable_sq mem_V.aestronglyMeasurable).mp mem_V)

end SpectralChen.Shape
end
end

-- EndpointBounds.lean
section
noncomputable section
open MeasureTheory Set Filter
namespace SpectralChen.Endpoint
open Wave Shape

def endpointDensity (l : List ℝ) := charge limitRatio (A l) (B₀ l)
def third := simplexMass 2 endpointDensity
def high := ∫ w in {w : Sample | 4 ≤ w.1}, cost₀ w ∂law
def massV (n : ℕ) := simplexMass n (fun l => V₀ l ^ 2)

theorem cost_lift : cost₀ = liftShape 1 endpointDensity := by
  ext w
  rw [cost₀, wave, wave, charge_scale, Real.sq_sqrt (residual_nonneg zero_lt_one w)]
  rfl

theorem third_eq : (∫ w in level 2, cost₀ w ∂law) = third := by
  have hp : symmetricReal endpointDensity := by
    intro l k h
    simp only [endpointDensity, A, B₀, X, diff_perm _ h]
  have hm : regularReal endpointDensity := by
    intro α _ L hl
    have hA : Measurable fun x => A (L x) := (regular_wave hl measurable_const).div_const _
    have hB : Measurable fun x => B₀ (L x) := (regular_wave hl measurable_const).div_const _
    exact measurable_charge_fn limitRatio_ge hA hB
  have hn (l : List ℝ) : 0 ≤ endpointDensity l := by
    have he := masses_bound limitRatio_ge (A l) (B₀ l)
    rw [endpointDensity, charge_eq]
    exact add_nonneg he.1 he.2.1
  rw [cost_lift]
  exact level_integral 2 hm hp hn
    (show Integrable (liftShape 1 endpointDensity) law by rw [← cost_lift]; exact cost₀_integrable).integrableOn

theorem fourth_zero : (∫ w in level 3, cost₀ w ∂law) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae compact_exhaustion, ae_restrict_mem (measurable_level 3)]
    with w hw hn
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw
  let l := lengths w.1 w.2 1
  have hp : ∀ x ∈ l, 0 ≤ x := fun x hx => le_trans (by positivity) (hj.2.2 x hx)
  have hl : l.length = 4 := by unfold l; rw [lengths_count, show w.1 = 3 from hn]
  have h : A l * B₀ l ≤ 0 := by
    rw [A, B₀, div_mul_div_comm, Real.mul_self_sqrt a_pos.le]
    exact div_nonpos_of_nonpos_of_nonneg
      (four_sign_at (by norm_num [b₀]) (show b₀ ≤ 2/5 from le_rfl) hl hp (lengths_sum _ _ _)) a_pos.le
  have he : (A l)^2 * max (B₀ l / A l) 0 = 0 := by
    rw [scaled_positive_part, max_eq_right h]
  have hz : endpointDensity l = 0 := by
    rw [endpointDensity, charge]
    rcases mul_eq_zero.mp he with h₁ | h₂
    · rw [h₁,zero_mul]
    · simp [h₂, penalty, response]
  rw [cost_lift, liftShape]
  exact mul_eq_zero_of_right _ hz

theorem split_row : (∫ w in rows, cost₀ w ∂law) = third + high := by
  let S := {w : Sample | 4 ≤ w.1}
  have hs : MeasurableSet S := measurableSet_le measurable_const measurable_fst
  have he : rows = (level 2 ∪ level 3) ∪ S := by
    ext w
    simp only [rows, level, S, mem_union, mem_ofPred_eq]
    omega
  have hd : Disjoint (level 2 ∪ level 3) S := by
    rw [Set.disjoint_left]
    intro w h h'
    simp [level,S] at h h'
    omega
  have hd' : Disjoint (level 2) (level 3) := by
    rw [Set.disjoint_left]
    intro w h h'
    simp [level] at h h'
    omega
  have hi := cost₀_integrable
  rw [he, setIntegral_union hd hs hi.integrableOn hi.integrableOn,
    setIntegral_union hd' (measurable_level 3) hi.integrableOn hi.integrableOn,
    fourth_zero, add_zero, third_eq]
  rfl

theorem massV_eq (n : ℕ) : (∫ w in level n, wave V₀ w ^ 2 ∂law) = massV n := by
  have hm : regularReal V₀ := by
    intro α _ L hl
    exact (((measurable_const.mul (regular_wave hl measurable_const)).add
      (measurable_const.mul (regular_Y hl measurable_const))).sub
      (measurable_const.mul (regular_wave hl measurable_const))).div_const _
  have hp : symmetricReal (fun l => V₀ l ^ 2) := by
    intro l k h
    simp only [V₀, columnAt, numeratorAt, X, Y, diff_perm _ h]
  have he : (fun w => wave V₀ w ^ 2) = liftShape 1 (fun l => V₀ l ^ 2) := by
    simp only [sq, wave_product]
  have hi := (memLp_two_iff_integrable_sq mem_V₀.aestronglyMeasurable).mp mem_V₀
  rw [he] at hi ⊢
  exact level_integral n (fun {_} _ {_} hl => (hm hl).pow_const 2) hp (fun _ => sq_nonneg _)
    hi.integrableOn

theorem first_column : (∫ w in level 0, wave V₀ w ^ 2 ∂law) = (73/250)^2/c := by
  rw [level, singleton_mass, integral_dirac, wave, div_pow, Real.sq_sqrt (residual_nonneg zero_lt_one _),
    V₀, columnAt, div_pow, Real.sq_sqrt c_pos.le]
  norm_num [Shape.lengths, Shape.residual, numeratorAt, X, Y, diff, ramp, e₀, alpha, beta, j, c]

theorem split_column :
    (∫ w in cols, wave V₀ w ^ 2 ∂law) =
      154951/90000 - ((73/250)^2/c + massV 1 + massV 2) := by
  have hi := (memLp_two_iff_integrable_sq mem_V₀.aestronglyMeasurable).mp mem_V₀
  rw [cols, tail_from_four hi, norm_V₀, first_column, massV_eq, massV_eq]
  norm_num [normAt, e₀, alpha, beta, j, c]


structure Table : Prop where
  rowThree : third ≤ 0.08448049
  rowHigh : high ≤ 0.04311362
  colTwo : 0.831579237 ≤ massV 1
  colThree : 0.252419037 ≤ massV 2

theorem Table.bounds (h : Table) : rowIntegral < 0.12762 ∧ columnIntegral < 0.06926 := by
  rw [rowIntegral, columnIntegral, row_shape_integral, long_shape_integral]
  constructor
  · apply row_displacement
    rw [split_row]
    linarith only [h.rowThree,h.rowHigh]
  · apply column_displacement
    rw [split_column]
    norm_num [c]
    linarith only [h.colTwo,h.colThree]

theorem Table.ordinary (h : Table) (ha : CompactMoments shapeSections Shape.K) : EventuallyChen :=
  ordinary_of_compact ha h.bounds.1.le h.bounds.2.le

end SpectralChen.Endpoint
end
end
