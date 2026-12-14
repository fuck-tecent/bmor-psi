import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SignedKernel

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

def positiveCut (T x : ℝ) : ℝ := (Icc 0 T).indicator id x

theorem positiveCut_bounded {T : ℝ} (hT : 0 ≤ T) : boundedField (positiveCut T) := by
  refine ⟨measurable_id.indicator measurableSet_Icc,T,fun x ↦ ?_⟩
  by_cases h : x ∈ Icc 0 T
  · simpa [positiveCut,h,abs_of_nonneg h.1] using h.2
  · simpa [positiveCut,h] using hT

theorem max_cut_bound {c a T : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) (hT : 0 ≤ T) :
    (∫ p : ℝ × ℝ, (if max p.1 p.2 ≤ T then max p.1 p.2 else 0)
      ∂(absLaw c a).prod (absLaw c a)) ≤ 4*(∫ x in Icc 0 T, x*qDensity c a x) := by
  let μ := absLaw c a
  let s := Icc 0 T
  let : IsFiniteMeasure μ := absLaw_finite hc ha hb
  let : IsFiniteMeasure (qLaw c a) := qLaw_finite hc ha hb
  have hbnd := positiveCut_bounded hT
  have hi := hbnd.integrable μ
  have hm : μ.real univ = 2 := by simp [μ,Measure.real,absLaw_univ hc ha hb]
  have he : (∫ x, positiveCut T x ∂μ) = ∫ x in Icc 0 T, x*qDensity c a x := by
    change (∫ x, positiveCut T x ∂(Measure.dirac 0 + qLaw c a)) = _
    rw [integral_add_measure (hbnd.integrable _) (hbnd.integrable _),integral_dirac,
      qLaw_integral hc ha hb]
    have eqn (x : ℝ) : qDensity c a x*positiveCut T x =
        (Icc 0 T).indicator (fun x ↦ x*qDensity c a x) x := by
      by_cases h : x ∈ Icc 0 T <;> simp [positiveCut,h,mul_comm]
    simp_rw [eqn]
    rw [integral_indicator measurableSet_Icc]
    simp [positiveCut]
  have h₁ : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, 0 ≤ p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae (absLaw_nonneg hc ha hb)
  have h₂ : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, 0 ≤ p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae (absLaw_nonneg hc ha hb)
  calc
    _ ≤ ∫ p : ℝ × ℝ, positiveCut T p.1+positiveCut T p.2 ∂μ.prod μ := by
      refine integral_mono_of_nonneg ?_ ((hi.comp_fst μ).add (hi.comp_snd μ)) ?_
      · filter_upwards [h₁] with p h
        split <;> first | exact le_trans h (le_max_left _ _) | exact le_rfl
      · filter_upwards [h₁,h₂] with p hl hr
        change (if max p.1 p.2 ≤ T then max p.1 p.2 else 0) ≤ positiveCut T p.1 + positiveCut T p.2
        by_cases h : max p.1 p.2 ≤ T
        · obtain ⟨h₃,h₄⟩ := max_le_iff.mp h
          simp only [if_pos h,positiveCut,indicator_of_mem (show p.1 ∈ Icc 0 T from ⟨hl,h₃⟩),
            indicator_of_mem (show p.2 ∈ Icc 0 T from ⟨hr,h₄⟩),id_eq]
          exact max_le (le_add_of_nonneg_right hr) (le_add_of_nonneg_left hl)
        · rw [if_neg h]
          apply add_nonneg <;> apply indicator_nonneg <;> exact fun y hy ↦ hy.1
    _ = _ := by rw [integral_add (hi.comp_fst μ) (hi.comp_snd μ),integral_fun_fst,
      integral_fun_snd,hm,he,smul_eq_mul]; ring

theorem negative_power_bound {a x : ℝ} (ha : 0 < a) (hb : a ≤ 1) (hx : 0 < x) :
    cumulative (-a) x ≤ x^(-a) := by
  rcases le_total x 1 with h | h
  · rw [cumulative_initial _ h]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h (neg_nonpos.mpr ha.le)
  · have hr := negative_power_anti ha hb (l := 1) le_rfl h
    rw [Real.one_rpow,cumulative_initial _ le_rfl,mul_one,Real.rpow_neg hx.le] at *
    rw [inv_eq_one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mpr (by simpa [mul_comm] using hr)

theorem q_first_moment_pt {c x : ℝ} (hc : 0 < c) (hx : c < x) :
    x*qDensity c (3/4) x ≤ (3/4)*c^(3/4:ℝ)*(x-c)^(-(3/4):ℝ) := by
  have hx0 : 0 < x := hc.trans hx
  have hz : 0 < (x-c)/c := div_pos (sub_pos.mpr hx) hc
  rw [qDensity_eq hx.le, show x/c-1 = (x-c)/c by field_simp]
  have h := negative_power_bound (by norm_num : 0 < (3/4:ℝ)) (by norm_num) hz
  have he : (((x-c)/c)^(-(3/4):ℝ)) = c^(3/4:ℝ)*(x-c)^(-(3/4):ℝ) := by
    rw [Real.div_rpow (sub_nonneg.mpr hx.le) hc.le,Real.rpow_neg hc.le]
    rw [div_inv_eq_mul]
    ring
  rw [he] at h
  field_simp [hx0.ne']
  nlinarith only [h]

theorem q_first_moment {c T : ℝ} (hc : 0 < c) (hT : c ≤ T) :
    (∫ x in Icc 0 T, x*qDensity c (3/4) x) ≤ 3*T^(1/4:ℝ)*c^(3/4:ℝ) := by
  have hi (u v : ℝ) : IntervalIntegrable (fun x ↦ x*qDensity c (3/4) x) volume u v :=
    ((qDensity_mass hc (by norm_num : (0:ℝ)<3/4) (by norm_num)).1.intervalIntegrable).continuousOn_mul
      continuousOn_id
  have hzero : (∫ x in (0:ℝ)..c, x*qDensity c (3/4) x) = 0 := by
    calc
      _ = ∫ _ : ℝ in (0:ℝ)..c, (0:ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le hc.le (fun x hx ↦ by
          simp [qDensity,hardDensity,not_le_of_gt hx.2])
      _ = _ := by simp
  have hpow : IntervalIntegrable (fun x ↦ (x-c)^(-(3/4):ℝ)) volume c T := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T-c)
      (r := -(3/4:ℝ)) (by norm_num)
    simpa only [zero_add,sub_add_cancel] using h.comp_sub_right c
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hc.le.trans hT),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 c) (hi c T),hzero,zero_add]
  calc
    _ ≤ ∫ x in c..T, (3/4)*c^(3/4:ℝ)*(x-c)^(-(3/4):ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hT (hi c T) (hpow.const_mul _)
        (fun _ hx ↦ q_first_moment_pt hc hx.1)
    _ = 3*c^(3/4:ℝ)*(T-c)^(1/4:ℝ) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x^(-(3/4):ℝ)),
        integral_rpow (Or.inl (by norm_num))]
      norm_num
      ring
    _ ≤ _ := by
      have h := Real.rpow_le_rpow (sub_nonneg.mpr hT) (show T-c ≤ T by linarith)
        (by norm_num : (0:ℝ) ≤ 1/4)
      nlinarith only [mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hc.le (3/4))]

theorem max_cut_q {c T : ℝ} (hc : 0 < c) (hT : c ≤ T) :
    (∫ p : ℝ × ℝ, (if max p.1 p.2 ≤ T then max p.1 p.2 else 0)
      ∂(absLaw c (3/4)).prod (absLaw c (3/4))) ≤ 12*T^(1/4:ℝ)*c^(3/4:ℝ) :=
  (max_cut_bound hc (by norm_num) (by norm_num) (hc.le.trans hT)).trans (by
    linarith only [q_first_moment hc hT])

end AquilaSpline
