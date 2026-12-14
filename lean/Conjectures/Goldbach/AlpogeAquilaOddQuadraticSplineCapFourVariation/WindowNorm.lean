import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ColorTheory
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SignedActions
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SignedKernel
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Diagonal

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

variable {X : Type*} [MeasurableSpace X] [AddCommMonoid X] [MeasurableAdd₂ X]

theorem sf_pow_univ (μ : sfMeasures X) (n : ℕ) : (↑(μ^n) : Measure X) univ = μ.val univ ^ n := by
  induction n with
  | zero => simp only [pow_zero]; change Measure.dirac (0:X) univ = 1; simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    change ((↑(μ^n) : Measure X) ∗ μ.val) univ = _
    rw [Measure.conv,Measure.map_apply measurable_add MeasurableSet.univ]
    simp [Measure.prod_apply,ih,mul_comm]

theorem sf_pow_finite (μ : sfMeasures X) [IsFiniteMeasure μ.val] (n : ℕ) :
    IsFiniteMeasure (↑(μ^n) : Measure X) :=
  ⟨by rw [sf_pow_univ]; exact ENNReal.pow_lt_top (measure_lt_top _ _)⟩

theorem convExp_univ (μ : sfMeasures X) (hm : μ.val univ ≠ ⊤) :
    (convExp μ).val univ = ENNReal.ofReal (Real.exp (μ.val.real univ)) := by
  change (Measure.sum _) univ = _
  rw [Measure.sum_apply _ MeasurableSet.univ,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (Real.summable_pow_div_factorial _)]
  apply tsum_congr
  intro n
  simp only [smul_apply, smul_eq_mul,sf_pow_univ]
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_natCast,measureReal_def,
    ENNReal.ofReal_toReal hm,mul_comm]
  rfl

theorem convExp_finite (μ : sfMeasures X) [IsFiniteMeasure μ.val] : IsFiniteMeasure (convExp μ).val :=
  ⟨by rw [convExp_univ _ (measure_ne_top _ _)]; exact ENNReal.ofReal_lt_top⟩

abbrev GradeSpace := ℝ × ℕ

def gradeTest (F : ℝ → ℝ) (p : GradeSpace) : ℝ := (-1)^p.2 * F p.1

theorem gradeTest_measurable {F : ℝ → ℝ} (hF : Measurable F) : Measurable (gradeTest F) := by
  have h : Measurable (fun n : ℕ ↦ (-1:ℝ)^n) := Measurable.of_discrete
  exact (h.comp measurable_snd).mul (hF.comp measurable_fst)

theorem gradeTest_abs (F : ℝ → ℝ) (p : GradeSpace) : |gradeTest F p| = |F p.1| := by
  simp [gradeTest,abs_mul,abs_pow]

theorem gradeTest_integrable {F : ℝ → ℝ} (hF : boundedField F) (μ : Measure GradeSpace)
    [IsFiniteMeasure μ] : Integrable (gradeTest F) μ := by
  obtain ⟨hm,C,hC⟩ := hF
  exact (integrable_const C).mono' (gradeTest_measurable hm).aestronglyMeasurable
    (ae_of_all _ (fun z ↦ by rw [Real.norm_eq_abs,gradeTest_abs]; exact hC _))

def windowWeight (l s a : ℝ) := (Ico l s).indicator (fun _ ↦ ENNReal.ofReal a)

theorem windowWeight_measurable (l s a : ℝ) : Measurable (windowWeight l s a) :=
  measurable_const.indicator measurableSet_Ico

def scalarWindow (l s a : ℝ) : Measure ℝ := volume.withDensity (jumpWeight (windowWeight l s a))

theorem scalarWindow_eq {l s a : ℝ} (ha : 0 ≤ a) :
    scalarWindow l s a = (volume.restrict (Ico l s)).withDensity (fun x ↦ ENNReal.ofReal (a*x⁻¹)) := by
  ext t ht
  rw [scalarWindow,withDensity_apply _ ht,withDensity_apply _ ht,Measure.restrict_restrict ht]
  rw [inter_comm t,← Measure.restrict_restrict measurableSet_Ico,← lintegral_indicator measurableSet_Ico]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Ico l s
  · simp [jumpWeight,windowWeight,hx,ENNReal.ofReal_mul ha,mul_comm]
  · simp [jumpWeight,windowWeight,hx]

theorem scalarWindow_univ {l s a : ℝ} (hl : 0 < l) (hs : l ≤ s) (ha : 0 ≤ a) :
    scalarWindow l s a univ = ENNReal.ofReal (a*Real.log (s/l)) := by
  rw [scalarWindow_eq ha,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hi : IntegrableOn (fun x : ℝ ↦ a*x⁻¹) (Ico l s) := by
    apply (ContinuousOn.integrableOn_Icc (f := fun x : ℝ ↦ a*x⁻¹) _).mono_set Ico_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx ↦ ne_of_gt (hl.trans_le hx.1)))
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ico).mpr
    (ae_of_all _ (fun x hx ↦ mul_nonneg ha (inv_nonneg.mpr (hl.trans_le hx.1).le)))),
    integral_const_mul,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hs,
    integral_inv_of_pos hl (hl.trans_le hs)]

def windowLaw (l s a : ℝ) : Measure ℝ := (convExp (jumpMeasure (jumpWeight (windowWeight l s a)) id)).val

theorem windowLaw_univ {l s a : ℝ} (hl : 0 < l) (hs : l ≤ s) (ha : 0 ≤ a) :
    windowLaw l s a univ = ENNReal.ofReal ((s/l)^a) := by
  have hμ : (jumpMeasure (jumpWeight (windowWeight l s a)) id).val = scalarWindow l s a := Measure.map_id
  rw [windowLaw,convExp_univ _ (by rw [hμ,scalarWindow_univ hl hs ha]; exact ENNReal.ofReal_ne_top),
    measureReal_def,hμ,scalarWindow_univ hl hs ha,ENNReal.toReal_ofReal (mul_nonneg ha
      (Real.log_nonneg ((one_le_div hl).mpr hs))),Real.rpow_def_of_pos (div_pos (hl.trans_le hs) hl),mul_comm]

end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

def gradeJump (b : ℝ → ℝ≥0∞) (d : ℕ) : sfMeasures GradeSpace :=
  jumpMeasure (jumpWeight b) (fun t ↦ (t,d))

def gradeExp (b : ℝ → ℝ≥0∞) (d : ℕ) := convExp (gradeJump b d)

def gradeLine : ℝ →+ GradeSpace := (AddMonoidHom.id ℝ).prod 0

theorem gradeExp_integral {b : ℝ → ℝ≥0∞} (hb : Measurable b) (d : ℕ)
    {H : GradeSpace → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ p, H p ∂(gradeExp b d).val) = H (0,0) + ∑' k, ∫⁻ t, listTerm k b t * H (t,(k+1)*d) := by
  have he (t : ℝ) : gradeLine t + (0,d) = (t,d) := by simp [gradeLine]
  have hes (t : ℝ) (n : ℕ) : gradeLine t + n • (0,d) = (t,n*d) := by simp [gradeLine,Prod.smul_mk]
  change (∫⁻ p, H p ∂(convExp (jumpMeasure (jumpWeight b) (fun t : ℝ ↦ (t,d)))).val) = H 0 + _
  simpa only [he,hes] using jumpExp_affine hb gradeLine
    (show Measurable gradeLine from measurable_id.prodMk measurable_const) (0,d) hH

theorem gradeExp_nonneg {b : ℝ → ℝ≥0∞} (hb : Measurable b) (d : ℕ) :
    ∀ᵐ p ∂(gradeExp b d).val, 0 ≤ p.1 := by
  rw [ae_iff]
  let E : Set GradeSpace := Prod.fst ⁻¹' Iio (0:ℝ)
  have hm : MeasurableSet E := measurable_fst measurableSet_Iio
  change (gradeExp b d).val {p | ¬0 ≤ p.1} = 0
  have he : {p : GradeSpace | ¬0 ≤ p.1} = E := by ext; simp [E]
  rw [he,← lintegral_indicator_one hm,gradeExp_integral (H := E.indicator 1) hb d (measurable_one.indicator hm)]
  have hz : E.indicator (1 : GradeSpace → ℝ≥0∞) (0,0) = 0 := by simp [E]
  rw [hz,zero_add]; apply tsum_eq_zero_iff.mpr
  intro k
  convert lintegral_zero_fun (μ := (volume : Measure ℝ)) using 1
  apply lintegral_congr
  intro t
  by_cases ht : t < 0
  · simp [listTerm_nonpos _ _ ht.le]
  · simp [E,ht]

theorem gradeExp_local {b : ℝ → ℝ≥0∞} (hb : Measurable b) {R : ℝ}
    {P : GradeSpace → ℝ≥0∞} (hm : Measurable P) (hz : ∀ z : GradeSpace, R ≤ z.1 → P z = 0) :
    (∫⁻ p, P p ∂(gradeExp b 1).val) = localAction R b (fun t n ↦ P (t,n)) := by
  rw [gradeExp_integral hb _ hm,localAction]
  simp only [mul_one]
  congr 1
  apply tsum_congr
  intro k
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Ioo 0 R
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]
    by_cases h : t ≤ 0
    · rw [listTerm_nonpos _ _ h,zero_mul]
    · rw [hz _ (le_of_not_gt (fun H ↦ ht ⟨lt_of_not_ge h,H⟩)),mul_zero]

def gradeFiniteBelow (μ : sfMeasures GradeSpace) := ∀ R : ℝ, μ.val (Prod.fst ⁻¹' Iio R) ≠ ⊤

theorem hardExp_finiteBelow {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hb : a ≤ 1) :
    gradeFiniteBelow (gradeExp (layerWeight c a) 1) := by
  intro R
  let E : Set GradeSpace := Prod.fst ⁻¹' Iio R
  have hm : MeasurableSet E := measurable_fst measurableSet_Iio
  let P : GradeSpace → ℝ≥0∞ := E.indicator 1
  have hP : Measurable P := measurable_const.indicator hm
  have hp (z : GradeSpace) : P z ≤ 1 := by by_cases h : z ∈ E <;> simp [P,h]
  rw [← lintegral_indicator_one hm]
  change (∫⁻ z, P z ∂(gradeExp (layerWeight c a) 1).val) ≠ ⊤
  rw [gradeExp_local (R := R) (b := layerWeight c a) (floorWeight_measurable _ _) hP
    (fun z h ↦ by simp [P,E,not_lt.mpr h])]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.one_ne_top) (by simp)⟩)
    (localAction_bound hc ha hb R (fun t n ↦ hp (t,n)))

theorem below_integrable {μ : sfMeasures GradeSpace} (hμ : gradeFiniteBelow μ) {F : ℝ → ℝ}
    (hF : boundedField F) {R : ℝ} (hz : ∀ t, R ≤ t → F t = 0) :
    Integrable (gradeTest F) μ.val := by
  let E : Set GradeSpace := Prod.fst ⁻¹' Iio R
  have hm : MeasurableSet E := measurable_fst measurableSet_Iio
  have he : E.indicator (gradeTest F) = gradeTest F := by
    funext z
    by_cases h : z ∈ E
    · simp [h]
    · change ¬z.1 < R at h
      simp [E, h,gradeTest,hz _ (le_of_not_gt h)]
  have : IsFiniteMeasure (μ.val.restrict E) := isFiniteMeasure_restrict.mpr (hμ R)
  rw [← he,integrable_indicator_iff hm]
  exact gradeTest_integrable hF _

theorem below_mul_finite {μ ν : sfMeasures GradeSpace} (hμ : gradeFiniteBelow μ)
    [IsFiniteMeasure ν.val] (hn : ∀ᵐ z ∂ν.val, 0 ≤ z.1) : gradeFiniteBelow (μ*ν) := by
  intro R
  let E : Set GradeSpace := Prod.fst ⁻¹' Iio R
  have hm : MeasurableSet E := measurable_fst measurableSet_Iio
  change (μ.val ∗ ν.val) E ≠ ⊤
  rw [← lintegral_indicator_one hm,Measure.lintegral_conv (f := E.indicator 1) (measurable_one.indicator hm)]
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (measure_ne_top ν.val univ) (hμ R))
  rw [← lintegral_indicator_one hm,← lintegral_const_mul' _ _ (measure_ne_top ν.val univ)]
  apply lintegral_mono
  intro p
  change (∫⁻ z, E.indicator 1 (p+z) ∂ν.val) ≤ ν.val univ * E.indicator 1 p
  by_cases hp : p ∈ E
  · rw [Set.indicator_of_mem hp]
    simpa using lintegral_mono (μ := ν.val) (fun z ↦ show E.indicator (1 : GradeSpace → ℝ≥0∞) (p+z) ≤ 1 by
      by_cases h : p+z ∈ E <;> simp [h])
  · rw [Set.indicator_of_notMem hp,mul_zero]
    apply le_of_eq; rw [lintegral_eq_zero_iff (f := fun z : GradeSpace ↦ E.indicator 1 (p+z)) ((measurable_one.indicator hm).comp
      (measurable_const.add measurable_id))]
    filter_upwards [hn] with z hz
    apply Set.indicator_of_notMem
    change ¬p.1 < R at hp
    change ¬p.1+z.1 < R
    linarith

theorem hardExp_eval {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) {F : ℝ → ℝ}
    (hF : boundedField F) {R : ℝ} (hz : ∀ x, R ≤ x → F x = 0) :
    (∫ z, gradeTest F z ∂(gradeExp (layerWeight c a) 1).val) = signedEval (qDensity c a) F := by
  let P := fun z ↦ ENNReal.ofReal (gradeTest F z)
  let N := fun z ↦ ENNReal.ofReal (-gradeTest F z)
  have hmP : Measurable P := (gradeTest_measurable hF.1).ennreal_ofReal
  have hmN : Measurable N := (gradeTest_measurable hF.1).neg.ennreal_ofReal
  obtain ⟨C,hC⟩ := hF.2
  have hP (z : GradeSpace) : P z ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal
    ((le_abs_self _).trans (by rw [gradeTest_abs]; exact hC _))
  have hN (z : GradeSpace) : N z ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal
    ((neg_le_abs _).trans (by rw [gradeTest_abs]; exact hC _))
  have hdiff (t : ℝ) (n : ℕ) : (P (t,n)).toReal - (N (t,n)).toReal = (-1:ℝ)^n*F t := by
    simp only [P,N,ENNReal.toReal_ofReal',gradeTest]
    grind [le_total ((-1:ℝ)^n*F t) 0]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (below_integrable (hardExp_finiteBelow hc ha.le hb) hF hz)]
  change (∫⁻ z, P z ∂(gradeExp (layerWeight c a) 1).val).toReal - (∫⁻ z, N z ∂(gradeExp (layerWeight c a) 1).val).toReal = _
  rw [gradeExp_local (R := R) (b := layerWeight c a) (floorWeight_measurable _ _) hmP (fun z h ↦ by simp [P,gradeTest,hz _ h]),
    gradeExp_local (R := R) (b := layerWeight c a) (floorWeight_measurable _ _) hmN (fun z h ↦ by simp [N,gradeTest,hz _ h]),
    localAction_project (P := fun t n ↦ P (t,n)) (N := fun t n ↦ N (t,n)) hc ha.le hb R (-1) (fun n ↦ hmP.comp (measurable_id.prodMk measurable_const))
      (fun n ↦ hmN.comp (measurable_id.prodMk measurable_const)) ENNReal.ofReal_ne_top
      (fun t n ↦ hP (t,n)) (fun t n ↦ hN (t,n)) hdiff]
  simp only [kernelAct,signedEval,qDensity,neg_mul,one_mul,integral_neg,sub_neg_eq_add]
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_cases h : 0 < x
  · simp [hz x (le_of_not_gt (fun hR ↦ hx ⟨h,hR⟩))]
  · simp [hardDensity,not_le_of_gt ((le_of_not_gt h).trans_lt hc)]

end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

theorem gradeJump_window_finite {l s a : ℝ} (hl : 0 < l) (hs : l ≤ s) (ha : 0 ≤ a) (d : ℕ) :
    IsFiniteMeasure (gradeJump (windowWeight l s a) d).val := by
  have : IsFiniteMeasure (scalarWindow l s a) := ⟨by rw [scalarWindow_univ hl hs ha]; exact ENNReal.ofReal_lt_top⟩
  change IsFiniteMeasure ((scalarWindow l s a).map (fun t ↦ (t,d)))
  infer_instance

theorem gradeWindow_finite {l s a : ℝ} (hl : 0 < l) (hs : l ≤ s) (ha : 0 ≤ a) (d : ℕ) :
    IsFiniteMeasure (gradeExp (windowWeight l s a) d).val := by
  have := gradeJump_window_finite hl hs ha d
  exact convExp_finite _

def cancelledJump (b : ℝ → ℝ≥0∞) := gradeJump b 1 + gradeJump b 0

theorem cancelled_finite {l s a : ℝ} (hl : 0 < l) (hs : l ≤ s) (ha : 0 ≤ a) :
    IsFiniteMeasure (cancelledJump (windowWeight l s a)).val := by
  have := gradeJump_window_finite hl hs ha 0
  have := gradeJump_window_finite hl hs ha 1
  change IsFiniteMeasure ((gradeJump _ 1).val + (gradeJump _ 0).val)
  infer_instance

theorem gradeShift_bounded {F : ℝ → ℝ} (hF : boundedField F) (p : GradeSpace) :
    boundedField (fun t ↦ (-1)^p.2 * F (p.1+t)) := by
  obtain ⟨hm,C,hC⟩ := hF
  refine ⟨measurable_const.mul (hm.comp (measurable_const.add measurable_id)), C,fun x ↦ ?_⟩
  simp [abs_mul,abs_pow,hC]

theorem gradeTest_shift (F : ℝ → ℝ) (p z : GradeSpace) :
    gradeTest F (p+z) = gradeTest (fun t ↦ (-1)^p.2*F (p.1+t)) z := by
  simp only [gradeTest,Prod.snd_add,Prod.fst_add,pow_add]
  ring

theorem cancelled_base {l s a : ℝ} (hl : 0 < l) (hs : l ≤ s) (ha : 0 ≤ a) {F : ℝ → ℝ}
    (hF : boundedField F) : (∫ z, gradeTest F z ∂(cancelledJump (windowWeight l s a)).val) = 0 := by
  have := gradeJump_window_finite hl hs ha 0
  have := gradeJump_window_finite hl hs ha 1
  let b := windowWeight l s a
  change (∫ z, gradeTest F z ∂((gradeJump b 1).val + (gradeJump b 0).val)) = 0
  rw [integral_add_measure (gradeTest_integrable hF _) (gradeTest_integrable hF _)]
  have hmap (d : ℕ) : (∫ z, gradeTest F z ∂(gradeJump b d).val) =
      ∫ t, (-1)^d*F t ∂scalarWindow l s a := by
    change (∫ z, gradeTest F z ∂(scalarWindow l s a).map (fun t : ℝ ↦ (t,d))) = _
    rw [integral_map (φ := fun t : ℝ ↦ (t,d)) (measurable_id.prodMk measurable_const).aemeasurable (gradeTest_measurable hF.1).aestronglyMeasurable]
    rfl
  simp only [hmap,pow_one,neg_one_mul,pow_zero,one_mul,integral_neg,neg_add_cancel]

theorem cancelled_exp_eval {l s a : ℝ} (hl : 0 < l) (hs : l ≤ s) (ha : 0 ≤ a) {F : ℝ → ℝ}
    (hF : boundedField F) : (∫ z, gradeTest F z ∂(convExp (cancelledJump (windowWeight l s a))).val) = F 0 := by
  let μ := cancelledJump (windowWeight l s a)
  have : IsFiniteMeasure μ.val := cancelled_finite hl hs ha
  have : IsFiniteMeasure (convExp μ).val := convExp_finite _
  have hroot := gradeTest_integrable hF (convExp μ).val
  change (∫ z, gradeTest F z ∂(convExp μ).val) = _
  rw [convExp,integral_sum_measure hroot]
  have hn (n : ℕ) : (∫ z, gradeTest F z ∂invFactorial (n+1) • (↑(μ^(n+1)) : Measure GradeSpace)) = 0 := by
    have := sf_pow_finite μ (n+1)
    have hi := gradeTest_integrable hF (↑(μ^(n+1)) : Measure GradeSpace)
    rw [pow_succ] at hi ⊢
    change Integrable (gradeTest F) ((↑(μ^n) : Measure GradeSpace) ∗ μ.val) at hi
    rw [integral_smul_measure]
    change _ • (∫ z, gradeTest F z ∂(↑(μ^n) : Measure GradeSpace) ∗ μ.val) = _
    rw [integral_conv hi]
    have hz (p : GradeSpace) : (∫ z, gradeTest F (p+z) ∂μ.val) = 0 := by
      simp only [gradeTest_shift]
      exact cancelled_base hl hs ha (gradeShift_bounded hF p)
    simp [hz]
  rw [tsum_eq_single 0 (fun n hn' ↦ by obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'; exact hn k)]
  simp only [invFactorial,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,pow_zero]
  change (∫ z, gradeTest F z ∂Measure.dirac 0) = F 0
  simp [gradeTest]

theorem grade_nonneg_mul {μ ν : sfMeasures GradeSpace} (hμ : ∀ᵐ z ∂μ.val, 0 ≤ z.1)
    (hν : ∀ᵐ z ∂ν.val, 0 ≤ z.1) : ∀ᵐ z ∂(μ*ν).val, 0 ≤ z.1 := by
  change ∀ᵐ z ∂(μ.val.prod ν.val).map (fun p : GradeSpace × GradeSpace ↦ p.1+p.2), 0 ≤ z.1
  rw [ae_map_iff (p := fun z : GradeSpace ↦ 0 ≤ z.1) measurable_add.aemeasurable (measurableSet_le measurable_const measurable_fst),
    Measure.ae_prod_iff_ae_ae (p := fun p : GradeSpace × GradeSpace ↦ 0 ≤ (p.1+p.2).1) (measurableSet_le measurable_const (measurable_fst.comp measurable_add))]
  filter_upwards [hμ] with p hp
  filter_upwards [hν] with z hz
  exact add_nonneg hp hz

theorem cancelled_exp_nonneg {b : ℝ → ℝ≥0∞} (hb : Measurable b) :
    ∀ᵐ z ∂(convExp (cancelledJump b)).val, 0 ≤ z.1 := by
  rw [cancelledJump,convExp_add]
  exact grade_nonneg_mul (gradeExp_nonneg hb 1) (gradeExp_nonneg hb 0)

end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

theorem gradeJump_split {l s : ℝ} (hs : l ≤ s) (a : ℝ) (d : ℕ) :
    gradeJump (layerWeight l a) d = gradeJump (layerWeight s a) d + gradeJump (windowWeight l s a) d := by
  have he : jumpWeight (layerWeight l a) =
      jumpWeight (layerWeight s a) + jumpWeight (windowWeight l s a) := by
    funext t
    by_cases h : l ≤ t
    · by_cases ht : s ≤ t
      · simp [jumpWeight,layerWeight,floorWeight,windowWeight,h,ht,not_lt.mpr ht]
      · simp [jumpWeight,layerWeight,floorWeight,windowWeight,h,ht,lt_of_not_ge ht]
    · have ht : ¬s ≤ t := fun h' ↦ h (hs.trans h')
      simp [jumpWeight,layerWeight,floorWeight,windowWeight,h,ht]
  apply Subtype.ext
  change (volume.withDensity (jumpWeight (layerWeight l a))).map (fun t : ℝ ↦ (t,d)) = _
  rw [he,withDensity_add_left (f := jumpWeight (layerWeight s a)) (jumpWeight_measurable (floorWeight_measurable _ _)),
    Measure.map_add (f := fun t : ℝ ↦ (t,d)) _ _ (measurable_id.prodMk measurable_const)]
  rfl

theorem gradeExp_split {l s : ℝ} (hs : l ≤ s) (a : ℝ) :
    gradeExp (windowWeight l s a) 0 * gradeExp (layerWeight l a) 1 =
      gradeExp (layerWeight s a) 1 * convExp (cancelledJump (windowWeight l s a)) := by
  simp only [gradeExp,gradeJump_split hs a 1,cancelledJump,convExp_add]
  ac_rfl

theorem gradeExp_window_map (l s a : ℝ) :
    (gradeExp (windowWeight l s a) 0).val = (windowLaw l s a).map gradeLine := by
  let μ := jumpMeasure (jumpWeight (windowWeight l s a)) id
  have hm : Measurable gradeLine := measurable_id.prodMk measurable_const
  change _ = (sfMap gradeLine hm (convExp μ)).val
  rw [sfMap_convExp]
  change _ = (convExp (sfMap gradeLine hm (jumpMeasure _ id))).val
  rw [sfMap_jumpMeasure _ _ _ measurable_id]
  rfl

theorem shiftField_bounded {F : ℝ → ℝ} (hF : boundedField F) (z : ℝ) : boundedField (fun x ↦ F (z+x)) :=
  ⟨hF.1.comp (measurable_const.add measurable_id),by obtain ⟨C,hC⟩ := hF.2; exact ⟨C,fun x ↦ hC _⟩⟩

theorem signedEval_window {l s a : ℝ} (hl : 0 < l) (hs : l ≤ s) (ha : 0 < a) (hb : a ≤ 1)
    {F : ℝ → ℝ} (hF : boundedField F) (hcap : ∃ R : ℝ, ∀ x, R ≤ x → F x = 0) :
    signedEval (qDensity s a) F = ∫ y, signedEval (qDensity l a) (fun x ↦ F (y+x)) ∂windowLaw l s a := by
  obtain ⟨R,hR⟩ := hcap
  let L := gradeExp (layerWeight l a) 1
  let S := gradeExp (layerWeight s a) 1
  let W := gradeExp (windowWeight l s a) 0
  let K := convExp (cancelledJump (windowWeight l s a))
  have hsp := hl.trans_le hs
  have hW : IsFiniteMeasure W.val := gradeWindow_finite hl hs ha.le _
  have hK₀ := cancelled_finite hl hs ha.le
  have hK : IsFiniteMeasure K.val := convExp_finite _
  have hI₁ : Integrable (gradeTest F) (W.val ∗ L.val) := by
    change Integrable _ (W*L).val
    rw [mul_comm]
    exact below_integrable (below_mul_finite (hardExp_finiteBelow hl ha.le hb)
      (gradeExp_nonneg (windowWeight_measurable _ _ _) _)) hF hR
  have hI₂ : Integrable (gradeTest F) (S.val ∗ K.val) :=
    below_integrable (below_mul_finite (hardExp_finiteBelow hsp ha.le hb)
      (cancelled_exp_nonneg (windowWeight_measurable _ _ _))) hF hR
  have hstep (p : GradeSpace) : (∫ z, gradeTest F (p+z) ∂K.val) = gradeTest F p := by
    simp only [gradeTest_shift]
    rw [cancelled_exp_eval hl hs ha.le (gradeShift_bounded hF p)]
    simp [gradeTest]
  have hshift (y : ℝ) : (∫ z, gradeTest F (gradeLine y+z) ∂L.val) =
      signedEval (qDensity l a) (fun x ↦ F (y+x)) := by
    have he (z : GradeSpace) : gradeTest F (gradeLine y+z) = gradeTest (fun x ↦ F (y+x)) z := by
      simp [gradeTest,gradeLine]
    simp only [he]
    exact hardExp_eval hl ha hb (shiftField_bounded hF y) (R := R-y) (fun x hx ↦ hR _ (by linarith))
  have hmap : W.val = (windowLaw l s a).map gradeLine := gradeExp_window_map _ _ _
  have hm : Measurable (fun p : GradeSpace ↦ ∫ z, gradeTest F (p+z) ∂L.val) :=
    ((gradeTest_measurable hF.1).comp measurable_add).stronglyMeasurable.integral_prod_right'.measurable
  calc
    _ = ∫ z, gradeTest F z ∂S.val := (hardExp_eval hsp ha hb hF hR).symm
    _ = ∫ z, gradeTest F z ∂(S*K).val := by
      change _ = ∫ z, gradeTest F z ∂S.val ∗ K.val
      rw [integral_conv hI₂]
      simp only [hstep]
    _ = ∫ z, gradeTest F z ∂(W*L).val := by rw [show W*L=S*K from gradeExp_split hs a]
    _ = ∫ p, ∫ z, gradeTest F (p+z) ∂L.val ∂W.val := integral_conv hI₁
    _ = _ := by
      rw [hmap,integral_map (f := fun p : GradeSpace ↦ ∫ z, gradeTest F (p+z) ∂L.val)
        (show Measurable gradeLine from measurable_id.prodMk measurable_const).aemeasurable hm.aestronglyMeasurable]
      simp only [hshift]

end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

theorem spectralValue_window (l s : ℝ) (hl : 0 < l) (hs : l ≤ s) {F : ℝ → ℝ} (hF : boundedField F)
    (hcap : ∃ R : ℝ, ∀ x, R ≤ x → F x = 0) (x : ℝ) :
    spectralValue s F x = ∫ y, spectralValue l F (x+y) ∂windowLaw l s (3/4) := by
  obtain ⟨R,hR⟩ := hcap
  rw [← signedEval_spectral (hl.trans_le hs),signedEval_window hl hs (by norm_num) (by norm_num)
    (shiftField_bounded hF x) ⟨R-x,fun t ht ↦ hR _ (by linarith)⟩]
  apply integral_congr_ae
  filter_upwards with y
  simpa only [add_assoc] using signedEval_spectral hl F (x+y)

theorem spectralValue_bounded {F : ℝ → ℝ} (hF : boundedField F) (s : ℝ) : boundedField (spectralValue s F) := by
  obtain ⟨hm,C,hC⟩ := hF
  have hker (x : ℝ) : (∫ z, unitQ z*F (x+s*z)) = ∫ z, F (x+s*z) ∂kernelLaw := (kernelLaw_integral _).symm
  have hm₂ : Measurable (fun p : ℝ × ℝ ↦ F (p.1+s*p.2)) := hm.comp (measurable_fst.add (measurable_const.mul measurable_snd))
  have hre : spectralValue s F = fun x ↦ F x - ∫ z, F (x+s*z) ∂kernelLaw := funext (fun x ↦ by rw [spectralValue,hker])
  rw [hre]
  refine ⟨hm.sub hm₂.stronglyMeasurable.integral_prod_right'.measurable, 2*C, fun x ↦ ?_⟩
  have hi : |∫ z, F (x+s*z) ∂kernelLaw| ≤ C := by
    simpa [Real.norm_eq_abs] using (norm_integral_le_of_norm_le_const (μ := kernelLaw)
      (f := fun z ↦ F (x+s*z)) (C := C) (ae_of_all _ (fun z ↦ by simpa [Real.norm_eq_abs] using hC (x+s*z))))
  exact (abs_sub _ _).trans (by linarith [hC x])

theorem spectralMap_window_le {l s : ℝ} (hl : 0 < l) (hs : l ≤ s) {f : ℝ → ℝ}
    (hb : boundedField f) (hf : MemLp f 2) (hcap : ∃ R : ℝ, ∀ x, R ≤ x → f x = 0) :
    ‖spectralMap s (hf.toLp f)‖ ≤ (s/l)^(3/4:ℝ) * ‖spectralMap l (hf.toLp f)‖ := by
  let μ := windowLaw l s (3/4)
  let u := hf.toLp f
  let g := spectralValue l f
  have hm : μ univ = ENNReal.ofReal ((s/l)^(3/4:ℝ)) := windowLaw_univ hl hs (by norm_num)
  have : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.ofReal_lt_top⟩
  have hg : MemLp g 2 := (memLp_congr_ae (spectralMap_ae hb hf l)).mp (Lp.memLp (spectralMap l u))
  have heq : hg.toLp g = spectralMap l u := Lp.ext (hg.coeFn_toLp.trans (spectralMap_ae hb hf l).symm)
  have hact : spectralMap s u = ∫ y, translateL y (spectralMap l u) ∂μ := by
    rw [← heq]
    apply Lp.ext
    have hwin : spectralValue s f =ᵐ[volume] fun x ↦ ∫ y, g (x+y) ∂μ :=
      ae_of_all _ (spectralValue_window _ _ hl hs hb hcap)
    exact (spectralMap_ae hb hf s).trans (hwin.trans
      (translation_average_ae (μ := μ) (spectralValue_bounded hb l) hg measurable_id).symm)
  change ‖spectralMap s u‖ ≤ _
  rw [hact]
  calc
    _ ≤ ∫ y, ‖translateL y (spectralMap l u)‖ ∂μ := norm_integral_le_integral_norm _
    _ = (s/l)^(3/4:ℝ) * ‖spectralMap l u‖ := by
      simp only [translateL_norm,integral_const, measureReal_def,hm,ENNReal.toReal_ofReal
        (Real.rpow_nonneg (div_nonneg (hl.trans_le hs).le hl.le) _),smul_eq_mul]

end AquilaSpline

end
end
