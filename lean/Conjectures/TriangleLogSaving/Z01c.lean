import Mathlib

namespace Conjectures.TriangleLogSaving.Z01cAux

open MeasureTheory Set

lemma continuousOn_sum_fin {α : Type*} [TopologicalSpace α] {β : Type*} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) (f : ι → α → β)
    {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

lemma integrable_exp_neg_two_abs :
    Integrable (fun x : ℝ => Real.exp (-2 * |x|)) volume := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-2 * x)) (Ioi (0 : ℝ)) volume := by
    simpa using integrableOn_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) (0 : ℝ)
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (2 * x)) (Iic (0 : ℝ)) volume := by
    have hp : IntegrableOn (fun x : ℝ => Real.exp (-2 * x)) (Ici (0 : ℝ)) volume :=
      h1.congr_set_ae Ioi_ae_eq_Ici.symm
    have hneg := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ici (0 : ℝ)) (f := fun x : ℝ => Real.exp (-2 * x))
    have hpre : (fun x : ℝ => -x) ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by ext x; simp
    rw [hpre] at hneg
    have hf : ((fun x : ℝ => Real.exp (-2 * x)) ∘ fun x : ℝ => -x) = fun x : ℝ => Real.exp (2 * x) := by
      ext x; simp [mul_neg]
    rw [hf] at hneg
    exact hneg.mpr hp
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact IntegrableOn.union
    (h2.congr_fun (fun x hx => by
      have hxn : x ≤ 0 := mem_Iic.mp hx
      simp [abs_of_nonpos hxn]) measurableSet_Iic)
    (h1.congr_fun (fun x hx => by
      have hxp : 0 < x := mem_Ioi.mp hx
      simp [abs_of_pos hxp]) measurableSet_Ioi)

lemma integral_exp_neg_two_abs_mul_exp (d : ℝ) :
    (∫ x : ℝ, (Real.exp (-2 * |x|) : ℂ) * Complex.exp (Complex.I * (d : ℂ) * (x : ℂ))) =
      ((4 / (4 + d ^ 2) : ℝ) : ℂ) := by
  have h1 : IntegrableOn (fun x : ℝ => Complex.exp ((-(2 : ℂ) + Complex.I * (d : ℂ)) * (x : ℂ))) (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_complex_Ioi (by simp) 0
  have h2 : IntegrableOn (fun x : ℝ => Complex.exp (((2 : ℂ) + Complex.I * (d : ℂ)) * (x : ℂ))) (Iic (0 : ℝ)) volume := by
    have hpos := integrableOn_exp_mul_complex_Ioi (a := -((2 : ℂ) + Complex.I * (d : ℂ))) (by simp) 0
    have hcomp : IntegrableOn (fun x : ℝ => Complex.exp (((2 : ℂ) + Complex.I * (d : ℂ)) * (-x : ℂ))) (Ici (0 : ℝ)) volume := by
      have heq : (fun x : ℝ => Complex.exp (((2 : ℂ) + Complex.I * (d : ℂ)) * (-x : ℂ))) =
          (fun x : ℝ => Complex.exp (-((2 : ℂ) + Complex.I * (d : ℂ)) * (x : ℂ))) := by
        ext x; congr 1; ring
      rw [heq]
      exact hpos.congr_set_ae Ioi_ae_eq_Ici.symm
    have hneg := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ici (0 : ℝ))
      (f := fun x : ℝ => Complex.exp (((2 : ℂ) + Complex.I * (d : ℂ)) * (-x : ℂ)))
    have hpre : (fun x : ℝ => -x) ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by ext x; simp
    rw [hpre] at hneg
    have hf : ((fun x : ℝ => Complex.exp (((2 : ℂ) + Complex.I * (d : ℂ)) * (-x : ℂ))) ∘ fun x : ℝ => -x) =
        fun x : ℝ => Complex.exp (((2 : ℂ) + Complex.I * (d : ℂ)) * (x : ℂ)) := by
      ext x; simp
    rw [hf] at hneg
    exact hneg.mpr hcomp
  let f : ℝ → ℂ := fun x => (Real.exp (-2 * |x|) : ℂ) * Complex.exp (Complex.I * (d : ℂ) * (x : ℂ))
  have hf_pos : EqOn f (fun x : ℝ => Complex.exp ((-(2 : ℂ) + Complex.I * (d : ℂ)) * (x : ℂ))) (Ioi (0 : ℝ)) := by
    intro x hx
    have hxp : 0 < x := mem_Ioi.mp hx
    dsimp only [f]
    rw [abs_of_pos hxp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hf_neg : EqOn f (fun x : ℝ => Complex.exp (((2 : ℂ) + Complex.I * (d : ℂ)) * (x : ℂ))) (Iic (0 : ℝ)) := by
    intro x hx
    have hxn : x ≤ 0 := mem_Iic.mp hx
    dsimp only [f]
    rw [abs_of_nonpos hxn, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hint_pos : IntegrableOn f (Ioi (0 : ℝ)) volume := h1.congr_fun hf_pos.symm measurableSet_Ioi
  have hint_neg : IntegrableOn f (Iic (0 : ℝ)) volume := h2.congr_fun hf_neg.symm measurableSet_Iic
  have hunion : Iic (0 : ℝ) ∪ Ioi (0 : ℝ) = univ := Iic_union_Ioi
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) := Iic_disjoint_Ioi le_rfl
  change ∫ x : ℝ, f x = _
  rw [← setIntegral_univ, ← hunion, setIntegral_union hdisj measurableSet_Ioi hint_neg hint_pos]
  rw [setIntegral_congr_fun measurableSet_Iic hf_neg, setIntegral_congr_fun measurableSet_Ioi hf_pos]
  have hval_pos : (∫ x in Ioi (0 : ℝ), Complex.exp ((-(2 : ℂ) + Complex.I * (d : ℂ)) * (x : ℂ))) =
      -Complex.exp ((-(2 : ℂ) + Complex.I * (d : ℂ)) * (0 : ℂ)) / (-(2 : ℂ) + Complex.I * (d : ℂ)) :=
    integral_exp_mul_complex_Ioi (by simp) 0
  have hval_neg : (∫ x in Iic (0 : ℝ), Complex.exp (((2 : ℂ) + Complex.I * (d : ℂ)) * (x : ℂ))) =
      (1 : ℂ) / ((2 : ℂ) + Complex.I * (d : ℂ)) := by
    have hchg : (∫ x in Iic (0 : ℝ), Complex.exp (((2 : ℂ) + Complex.I * (d : ℂ)) * (x : ℂ))) =
        ∫ x in Ioi (0 : ℝ), Complex.exp (-((2 : ℂ) + Complex.I * (d : ℂ)) * (x : ℂ)) := by
      have := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun x : ℝ => Complex.exp (((2 : ℂ) + Complex.I * (d : ℂ)) * (x : ℂ)))
      simp only [neg_zero] at this
      rw [← this]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      congr 1; push_cast; ring
    rw [hchg, integral_exp_mul_complex_Ioi (by simp) 0]
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  rw [hval_pos, hval_neg]
  have hd1 : (-(2 : ℂ) + Complex.I * (d : ℂ)) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hd2 : ((2 : ℂ) + Complex.I * (d : ℂ)) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hd3 : ((4 : ℂ) + (d : ℂ) ^ 2) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at this
    have hsq : ((d : ℂ) ^ 2).re = d ^ 2 := by
      rw [sq, Complex.mul_re]; simp [sq]
    rw [hsq] at this
    nlinarith [sq_nonneg d]
  simp only [mul_zero, Complex.exp_zero]
  push_cast
  field_simp [hd1, hd2, hd3]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma ring_helper_1 (v1 v2 a1 a2 b1 b2 : ℂ) :
    v1 * a1 * a2 * (v2 * b1 * b2) = v1 * v2 * (a1 * b1) * (a2 * b2) := by ring

lemma mul_real_re_right (c1 c2 : ℂ) (r : ℝ) :
    (c1 * ((r : ℂ) * c2)).re = r * (c1 * c2).re := by
  have heq : c1 * ((r : ℂ) * c2) = (r : ℂ) * (c1 * c2) := by ring
  rw [heq]
  simp [Complex.mul_re]

lemma norm_sq_sum_exp (n : ℕ) (γ : Fin n → ℝ) (v : Fin n → ℂ) (Y x : ℝ) :
    let phase : ℝ → ℝ → ℂ := fun u t => Complex.exp (Complex.I * (t : ℂ) * (Real.log u : ℂ))
    let S : ℂ := ∑ j : Fin n, v j * phase Y (γ j) * Complex.exp (Complex.I * (γ j : ℂ) * (x : ℂ))
    4 * Real.exp (-2 * |x|) * ‖S‖ ^ 2 =
      4 * ∑ j : Fin n, ∑ k : Fin n,
        (v j * starRingEnd ℂ (v k) * phase Y (γ j - γ k) *
          ((Real.exp (-2 * |x|) : ℂ) * Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (x : ℂ)))).re := by
  intro phase S
  have hnorm : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hnorm]
  have hexp : S * starRingEnd ℂ S =
      ∑ j : Fin n, ∑ k : Fin n,
        v j * starRingEnd ℂ (v k) * phase Y (γ j - γ k) *
          Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (x : ℂ)) := by
    simp only [S, map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, phase, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
    rw [ring_helper_1]
    have h1 : Complex.exp (Complex.I * (γ j : ℂ) * (Real.log Y : ℂ)) *
        Complex.exp (-Complex.I * (γ k : ℂ) * (Real.log Y : ℂ)) =
        Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (Real.log Y : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (Complex.I * (γ j : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (γ k : ℂ) * (x : ℂ)) =
        Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2]
  rw [hexp, Complex.re_sum, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (mul_real_re_right _ _ _).symm

lemma integrable_finset_sum_real {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x => ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

lemma integral_finset_sum_real {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hfs := integrable_finset_sum_real s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma z01a_bound (n : ℕ) (γ : Fin n → ℝ) (v : Fin n → ℂ) (Y : ℝ) (hY : 0 < Y) :
    let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
    let phase : ℝ → ℝ → ℂ := fun u t =>
      Complex.exp (Complex.I * (t : ℂ) * (Real.log u : ℂ))
    (∫ u in Y..(2 * Y), ‖∑ j : Fin n, v j * phase u (γ j)‖ ^ 2 / u) ≤
      4 * (∑ j : Fin n, ∑ k : Fin n,
        (v j * starRingEnd ℂ (v k) *
          phase Y (γ j - γ k) * (w (γ j - γ k) : ℂ)).re) := by
  intro w phase
  let S : ℝ → ℂ := fun x => ∑ j : Fin n, v j * phase Y (γ j) * Complex.exp (Complex.I * (γ j : ℂ) * (x : ℂ))
  have hS_eq : ∀ x : ℝ, (∑ j : Fin n, v j * phase (Y * Real.exp x) (γ j)) = S x := by
    intro x
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [phase, Real.log_mul hY.ne' (Real.exp_pos x).ne', Real.log_exp]
    rw [mul_assoc (v j), ← Complex.exp_add]
    congr 2; push_cast; ring
  have hchg : (∫ u in Y..(2 * Y), ‖∑ j : Fin n, v j * phase u (γ j)‖ ^ 2 / u) =
      ∫ x in (0 : ℝ)..(Real.log 2), ‖S x‖ ^ 2 := by
    have hsub := intervalIntegral.integral_comp_mul_deriv'
      (a := (0 : ℝ)) (b := Real.log 2)
      (f := fun x : ℝ => Y * Real.exp x)
      (f' := fun x : ℝ => Y * Real.exp x)
      (g := fun u : ℝ => ‖∑ j : Fin n, v j * phase u (γ j)‖ ^ 2 / u)
      (fun x _ => (Real.hasDerivAt_exp x).const_mul Y)
      (Continuous.continuousOn (by fun_prop))
      (by
        refine ContinuousOn.div ?_ continuousOn_id (fun u hu => by
          obtain ⟨x, _, rfl⟩ := hu
          exact ne_of_gt (mul_pos hY (Real.exp_pos x)))
        have hsum : ContinuousOn (fun u : ℝ => ∑ j : Fin n, v j * phase u (γ j))
            ((fun x : ℝ => Y * Real.exp x) '' Set.uIcc 0 (Real.log 2)) := by
          refine continuousOn_sum_fin Finset.univ _ fun j _ => ContinuousOn.mul continuousOn_const ?_
          refine ContinuousOn.cexp (ContinuousOn.mul continuousOn_const (Complex.continuous_ofReal.comp_continuousOn ?_))
          exact Real.continuousOn_log.mono (fun u hu => by
            obtain ⟨x, _, rfl⟩ := hu
            exact ne_of_gt (mul_pos hY (Real.exp_pos x)))
        exact (hsum.norm).pow 2)
    simp only [Real.exp_zero, mul_one, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm Y 2] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp only [Function.comp_apply]
    have hpos : 0 < Y * Real.exp x := mul_pos hY (Real.exp_pos x)
    rw [hS_eq x, div_mul_cancel₀ _ hpos.ne']
  rw [hchg]
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hInt_all : Integrable (fun x : ℝ => 4 * Real.exp (-2 * |x|) * ‖S x‖ ^ 2) volume := by
    have hbound : ∀ x : ℝ, ‖4 * Real.exp (-2 * |x|) * ‖S x‖ ^ 2‖ ≤
        4 * (∑ j : Fin n, ‖v j‖) ^ 2 * Real.exp (-2 * |x|) := by
      intro x
      have hS_le : ‖S x‖ ≤ ∑ j : Fin n, ‖v j‖ := by
        calc ‖S x‖ ≤ ∑ j : Fin n, ‖v j * phase Y (γ j) * Complex.exp (Complex.I * (γ j : ℂ) * (x : ℂ))‖ :=
              norm_sum_le _ _
          _ = ∑ j : Fin n, ‖v j‖ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [norm_mul, phase]
              have h1 : ‖Complex.exp (Complex.I * (γ j : ℂ) * (Real.log Y : ℂ))‖ = 1 := by
                rw [show Complex.I * (γ j : ℂ) * (Real.log Y : ℂ) = ((γ j * Real.log Y : ℝ) : ℂ) * Complex.I by push_cast; ring]
                exact Complex.norm_exp_ofReal_mul_I _
              have h2 : ‖Complex.exp (Complex.I * (γ j : ℂ) * (x : ℂ))‖ = 1 := by
                rw [show Complex.I * (γ j : ℂ) * (x : ℂ) = ((γ j * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
                exact Complex.norm_exp_ofReal_mul_I _
              rw [h1, h2, mul_one, mul_one]
      have hnn : 0 ≤ 4 * Real.exp (-2 * |x|) * ‖S x‖ ^ 2 := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hsq : ‖S x‖ ^ 2 ≤ (∑ j : Fin n, ‖v j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hS_le 2
      nlinarith [Real.exp_pos (-2 * |x|)]
    exact (integrable_exp_neg_two_abs.const_mul (4 * (∑ j : Fin n, ‖v j‖) ^ 2)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall hbound)
  have hle1 : (∫ x in (0 : ℝ)..(Real.log 2), ‖S x‖ ^ 2) ≤
      ∫ x in (0 : ℝ)..(Real.log 2), 4 * Real.exp (-2 * |x|) * ‖S x‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hlog2
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1
    have hx2 : x ≤ Real.log 2 := hx.2
    have h4exp : 1 ≤ 4 * Real.exp (-2 * |x|) := by
      rw [abs_of_nonneg hx0]
      have hle : -(Real.log 4) ≤ -2 * x := by
        have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith
      calc (1 : ℝ) = 4 * Real.exp (-(Real.log 4)) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
        _ ≤ 4 * Real.exp (-2 * x) := by gcongr
    nlinarith [sq_nonneg ‖S x‖]
  have hle2 : (∫ x in (0 : ℝ)..(Real.log 2), 4 * Real.exp (-2 * |x|) * ‖S x‖ ^ 2) ≤
      ∫ x : ℝ, 4 * Real.exp (-2 * |x|) * ‖S x‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hlog2]
    exact setIntegral_le_integral hInt_all (Filter.Eventually.of_forall fun x => by positivity)
  have hEq : (∫ x : ℝ, 4 * Real.exp (-2 * |x|) * ‖S x‖ ^ 2) =
      4 * (∑ j : Fin n, ∑ k : Fin n,
        (v j * starRingEnd ℂ (v k) *
          phase Y (γ j - γ k) * (w (γ j - γ k) : ℂ)).re) := by
    have hpoint : ∀ x : ℝ, 4 * Real.exp (-2 * |x|) * ‖S x‖ ^ 2 =
        4 * ∑ j : Fin n, ∑ k : Fin n,
          (v j * starRingEnd ℂ (v k) * phase Y (γ j - γ k) *
            ((Real.exp (-2 * |x|) : ℂ) * Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (x : ℂ)))).re :=
      fun x => norm_sq_sum_exp n γ v Y x
    simp_rw [hpoint]
    rw [integral_const_mul]
    congr 1
    have hterm_int : ∀ j k : Fin n, Integrable
        (fun x : ℝ => (v j * starRingEnd ℂ (v k) * phase Y (γ j - γ k) *
          ((Real.exp (-2 * |x|) : ℂ) * Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (x : ℂ)))))
        volume := by
      intro j k
      refine (integrable_exp_neg_two_abs.const_mul
        ‖v j * starRingEnd ℂ (v k) * phase Y (γ j - γ k)‖).mono'
        (Continuous.aestronglyMeasurable (by fun_prop))
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hce : ‖Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (x : ℂ))‖ = 1 := by
        rw [show Complex.I * ((γ j - γ k : ℝ) : ℂ) * (x : ℂ) = (((γ j - γ k) * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hce, mul_one, mul_comm]
    have hterm_re : ∀ j k : Fin n, Integrable
        (fun x : ℝ => (v j * starRingEnd ℂ (v k) * phase Y (γ j - γ k) *
          ((Real.exp (-2 * |x|) : ℂ) * Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (x : ℂ)))).re)
        volume := fun j k => Complex.reCLM.integrable_comp (hterm_int j k)
    rw [integral_finset_sum_real _ _ fun j _ =>
      integrable_finset_sum_real _ _ fun k _ => hterm_re j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum_real _ _ fun k _ => hterm_re j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hre := ContinuousLinearMap.integral_comp_comm Complex.reCLM (hterm_int j k)
    simp only [Complex.reCLM_apply] at hre
    rw [hre, integral_const_mul, integral_exp_neg_two_abs_mul_exp (γ j - γ k)]
  linarith [hle1, hle2, hEq]

lemma cauchy_schwarz_interval (H : ℝ) (hH : 0 < H) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc 0 H)) :
    ‖∫ s in (0 : ℝ)..H, f s‖ ^ 2 ≤ H * ∫ s in (0 : ℝ)..H, ‖f s‖ ^ 2 := by
  have h1 : ‖∫ s in (0 : ℝ)..H, f s‖ ≤ ∫ s in (0 : ℝ)..H, ‖f s‖ :=
    intervalIntegral.norm_integral_le_integral_norm hH.le
  set A := ∫ s in (0 : ℝ)..H, ‖f s‖
  set B := ∫ s in (0 : ℝ)..H, ‖f s‖ ^ 2
  have hcont1 : ContinuousOn (fun s => ‖f s‖) (uIcc 0 H) := by
    rw [uIcc_of_le hH.le]; exact hf.norm
  have hcont2 : ContinuousOn (fun s => ‖f s‖ ^ 2) (uIcc 0 H) := hcont1.pow 2
  have hint1 : IntervalIntegrable (fun s => ‖f s‖) volume 0 H := hcont1.intervalIntegrable
  have hint2 : IntervalIntegrable (fun s => ‖f s‖ ^ 2) volume 0 H := hcont2.intervalIntegrable
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..H, (H * ‖f s‖ - A) ^ 2 := by
    refine intervalIntegral.integral_nonneg hH.le fun s _ => sq_nonneg _
  have hexp : (∫ s in (0 : ℝ)..H, (H * ‖f s‖ - A) ^ 2) =
      H ^ 2 * B - 2 * H * A * A + H * A ^ 2 := by
    have hpt : (fun s => (H * ‖f s‖ - A) ^ 2) =
        fun s => (H ^ 2 * ‖f s‖ ^ 2 - 2 * H * A * ‖f s‖) + A ^ 2 := by
      ext s; ring
    rw [hpt, intervalIntegral.integral_add
      ((hint2.const_mul (H ^ 2)).sub (hint1.const_mul (2 * H * A)))
      intervalIntegrable_const,
      intervalIntegral.integral_sub (hint2.const_mul (H ^ 2)) (hint1.const_mul (2 * H * A)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, A, B]
  have hA2 : A ^ 2 ≤ H * B := by nlinarith
  have hnorm_nn : 0 ≤ ‖∫ s in (0 : ℝ)..H, f s‖ := norm_nonneg _
  nlinarith

lemma swap_and_bound (X H B : ℝ) (hX : 0 < X) (hH : 0 < H) (hHX : H ≤ X)
    (G : ℝ → ℝ) (hG_cont : Continuous G) (hG_nn : ∀ u, 0 ≤ G u)
    (hG_bound : (∫ u in X..(2 * X), G u) + (∫ u in (2 * X)..(4 * X), G u) ≤ B) :
    (∫ y in X..(2 * X), ∫ s in (0 : ℝ)..H, G (y + s)) ≤ H * B := by
  have hcont2 : Continuous (fun p : ℝ × ℝ => G (p.1 + p.2)) :=
    hG_cont.comp (continuous_fst.add continuous_snd)
  have hswap : (∫ y in X..(2 * X), ∫ s in (0 : ℝ)..H, G (y + s)) =
      ∫ s in (0 : ℝ)..H, ∫ y in X..(2 * X), G (y + s) := by
    rw [intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X),
      intervalIntegral.integral_of_le hH.le]
    simp_rw [intervalIntegral.integral_of_le hH.le, intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X)]
    have hint_prod : Integrable (Function.uncurry fun y s => G (y + s))
        ((volume.restrict (Ioc X (2 * X))).prod (volume.restrict (Ioc 0 H))) := by
      rw [Measure.prod_restrict]
      have hK : IntegrableOn (Function.uncurry fun y s => G (y + s)) (Icc X (2 * X) ×ˢ Icc 0 H)
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
        hcont2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      exact hK.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact integral_integral_swap hint_prod
  rw [hswap]
  have hinner : ∀ s ∈ Icc (0 : ℝ) H, (∫ y in X..(2 * X), G (y + s)) ≤ B := by
    intro s hs
    rw [intervalIntegral.integral_comp_add_right G s]
    have h1 : (∫ u in X..(X + s), G u) + (∫ u in (X + s)..(2 * X + s), G u) =
        ∫ u in X..(2 * X + s), G u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable _ _) (hG_cont.intervalIntegrable _ _)
    have h2 : (∫ u in X..(2 * X + s), G u) + (∫ u in (2 * X + s)..(4 * X), G u) =
        ∫ u in X..(4 * X), G u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable _ _) (hG_cont.intervalIntegrable _ _)
    have h3 : (∫ u in X..(2 * X), G u) + (∫ u in (2 * X)..(4 * X), G u) =
        ∫ u in X..(4 * X), G u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable _ _) (hG_cont.intervalIntegrable _ _)
    have hnn1 : 0 ≤ ∫ u in X..(X + s), G u :=
      intervalIntegral.integral_nonneg (by linarith [hs.1]) fun u _ => hG_nn u
    have hnn2 : 0 ≤ ∫ u in (2 * X + s)..(4 * X), G u :=
      intervalIntegral.integral_nonneg (by linarith [hs.2, hHX, hX]) fun u _ => hG_nn u
    linarith
  have hcont_s : Continuous (fun s : ℝ => ∫ y in X..(2 * X), G (y + s)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s y => G (y + s)) (hcont2.comp continuous_swap) X (2 * X)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hH.le
    (hcont_s.intervalIntegrable 0 H) intervalIntegrable_const hinner
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  exact hmono

end Conjectures.TriangleLogSaving.Z01cAux

theorem Conjectures.TriangleLogSaving.Z01c : (∀ (X H : ℝ) (n : ℕ) (γ m : Fin n → ℝ),
  0 < X → 0 < H → 1 ≤ H → H ≤ X →
  (∀ j : Fin n, 0 < γ j) → (∀ j : Fin n, 0 ≤ m j) →
  let T0 : ℝ := X / H
  let cpow : ℝ → ℂ → ℂ := fun x z => Complex.exp (z * (Real.log x : ℂ))
  let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
  let F : ℝ → ℝ → ℝ := fun Y T =>
    ∑ j : Fin n, ∑ k : Fin n,
      if γ j ≤ T ∧ γ k ≤ T then
        m j * m k *
          (Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (Real.log Y : ℂ)) *
            (w (γ j - γ k) : ℂ)).re
      else 0
  let Mlow : ℝ → ℂ := fun y =>
    ∫ s in (0 : ℝ)..H,
      ∑ j : Fin n,
        if γ j ≤ T0 then
          m j * (cpow (y + s) ((-1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) +
                 cpow (y + s) ((-1 / 2 : ℂ) - Complex.I * (γ j : ℂ)))
        else 0
  (∫ y in X..(2 * X), ‖Mlow y‖ ^ 2) ≤
    16 * H ^ 2 * (F X T0 + F (2 * X) T0)) := by
  intro X H n γ m hX hH _ hHX _ _ T0 cpow w F Mlow
  let g : ℝ → ℂ := fun u =>
    ∑ j : Fin n,
      if γ j ≤ T0 then
        (m j : ℂ) * (cpow u ((-1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) +
          cpow u ((-1 / 2 : ℂ) - Complex.I * (γ j : ℂ)))
      else 0
  let v : Fin n → ℂ := fun j => if γ j ≤ T0 then (m j : ℂ) else 0
  let phase : ℝ → ℝ → ℂ := fun u t =>
    Complex.exp (Complex.I * (t : ℂ) * (Real.log u : ℂ))
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    refine Conjectures.TriangleLogSaving.Z01cAux.continuousOn_sum_fin Finset.univ _ fun j _ => ?_
    by_cases hj : γ j ≤ T0
    · simp only [hj, ite_true]
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.add ?_ ?_)
      · exact ContinuousOn.cexp (ContinuousOn.mul continuousOn_const
          (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun u hu => ne_of_gt hu)))
      · exact ContinuousOn.cexp (ContinuousOn.mul continuousOn_const
          (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun u hu => ne_of_gt hu)))
    · simp only [hj, ite_false]
      exact continuousOn_const
  have hg_bound : ∀ u : ℝ, 0 < u →
      ‖g u‖ ^ 2 ≤ 4 * (‖∑ j : Fin n, v j * phase u (γ j)‖ ^ 2 / u) := by
    intro u hu
    let Z : ℂ := ∑ j : Fin n, v j * phase u (γ j)
    have hg_eq : g u = (Real.exp (-(1 / 2 : ℝ) * Real.log u) : ℂ) * (Z + starRingEnd ℂ Z) := by
      have hconj : starRingEnd ℂ Z = ∑ j : Fin n, v j * Complex.exp (-Complex.I * (γ j : ℂ) * (Real.log u : ℂ)) := by
        simp only [Z, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul]
        have hvj : starRingEnd ℂ (v j) = v j := by
          by_cases hj : γ j ≤ T0 <;> simp [v, hj]
        rw [hvj, show starRingEnd ℂ (phase u (γ j)) = Complex.exp (-Complex.I * (γ j : ℂ) * (Real.log u : ℂ)) by
          simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]]
      rw [hconj, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : γ j ≤ T0
      · simp only [v, hj, ite_true, cpow, phase]
        rw [← mul_add, ← mul_assoc, mul_comm ((Real.exp (-(1 / 2 : ℝ) * Real.log u) : ℂ)), mul_assoc]
        congr 1
        rw [mul_add]
        congr 1
        · rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
        · rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      · simp [v, hj]
    rw [hg_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_sq : (Real.exp (-(1 / 2 : ℝ) * Real.log u)) ^ 2 = u⁻¹ := by
      rw [sq, ← Real.exp_add, show -(1 / 2 : ℝ) * Real.log u + -(1 / 2 : ℝ) * Real.log u = -Real.log u by ring,
        Real.exp_neg, Real.exp_log hu]
    have hZ2 : ‖Z + starRingEnd ℂ Z‖ ^ 2 ≤ 4 * ‖Z‖ ^ 2 := by
      have htri : ‖Z + starRingEnd ℂ Z‖ ≤ 2 * ‖Z‖ := by
        calc ‖Z + starRingEnd ℂ Z‖ ≤ ‖Z‖ + ‖starRingEnd ℂ Z‖ := norm_add_le _ _
          _ = 2 * ‖Z‖ := by rw [Complex.norm_conj]; ring
      nlinarith [norm_nonneg (Z + starRingEnd ℂ Z), norm_nonneg Z]
    rw [hexp_sq, div_eq_mul_inv]
    nlinarith [inv_pos.mpr hu]
  have hMlow_le : ∀ y ∈ Set.Icc X (2 * X),
      ‖Mlow y‖ ^ 2 ≤ H * ∫ s in (0 : ℝ)..H, ‖g (y + s)‖ ^ 2 := by
    intro y hy
    refine Conjectures.TriangleLogSaving.Z01cAux.cauchy_schwarz_interval H hH (fun s => g (y + s)) ?_
    refine hg_cont.comp (continuousOn_const.add continuousOn_id) fun s hs => ?_
    show 0 < y + s
    linarith [hy.1, hs.1]
  let g_ext : ℝ → ℂ := fun u => g (max (X / 2) u)
  have hg_ext_cont : Continuous g_ext := by
    have hmax_cont : Continuous (fun u : ℝ => max (X / 2) u) := continuous_const.max continuous_id
    exact hg_cont.comp_continuous hmax_cont fun u =>
      lt_of_lt_of_le (by linarith : (0 : ℝ) < X / 2) (le_max_left _ _)
  have hg_ext_eq : ∀ u : ℝ, X / 2 ≤ u → g_ext u = g u := fun u hu => by
    simp only [g_ext, max_eq_right hu]
  have hMlow_eq : ∀ y ∈ Set.uIcc X (2 * X), Mlow y = ∫ s in (0 : ℝ)..H, g_ext (y + s) := by
    intro y hy
    rw [Set.uIcc_of_le (by linarith : X ≤ 2 * X)] at hy
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hH.le] at hs
    exact (hg_ext_eq (y + s) (by linarith [hy.1, hs.1])).symm
  have hcont2_norm : Continuous (fun p : ℝ × ℝ => ‖g_ext (p.1 + p.2)‖ ^ 2) := by
    have h1 : Continuous (fun p : ℝ × ℝ => g_ext (p.1 + p.2)) :=
      hg_ext_cont.comp (continuous_fst.add continuous_snd)
    exact (h1.norm).pow 2
  have hMlow_int : IntervalIntegrable (fun y => ‖Mlow y‖ ^ 2) MeasureTheory.volume X (2 * X) := by
    have hcont_ext : Continuous (fun y : ℝ => ‖∫ s in (0 : ℝ)..H, g_ext (y + s)‖ ^ 2) := by
      have hc : Continuous (fun y : ℝ => ∫ s in (0 : ℝ)..H, g_ext (y + s)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun y s => g_ext (y + s)) (hg_ext_cont.comp (continuous_fst.add continuous_snd)) 0 H
      exact (hc.norm).pow 2
    exact (hcont_ext.intervalIntegrable X (2 * X)).congr fun y hy => by
      have hy' : y ∈ Set.uIcc X (2 * X) := Set.Ioc_subset_Icc_self (by
        rw [Set.uIcc_of_le (by linarith : X ≤ 2 * X)] at *
        exact hy)
      rw [hMlow_eq y hy']
  have hRHS_int : IntervalIntegrable (fun y => H * ∫ s in (0 : ℝ)..H, ‖g_ext (y + s)‖ ^ 2) MeasureTheory.volume X (2 * X) := by
    have hc : Continuous (fun y : ℝ => ∫ s in (0 : ℝ)..H, ‖g_ext (y + s)‖ ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y s => ‖g_ext (y + s)‖ ^ 2) hcont2_norm 0 H
    exact (continuous_const.mul hc).intervalIntegrable X (2 * X)
  have hstep1 : (∫ y in X..(2 * X), ‖Mlow y‖ ^ 2) ≤
      H * ∫ y in X..(2 * X), ∫ s in (0 : ℝ)..H, ‖g_ext (y + s)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith : X ≤ 2 * X) hMlow_int hRHS_int fun y hy => ?_
    have hle := hMlow_le y hy
    have heq_in : (∫ s in (0 : ℝ)..H, ‖g (y + s)‖ ^ 2) = ∫ s in (0 : ℝ)..H, ‖g_ext (y + s)‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hH.le] at hs
      rw [hg_ext_eq (y + s) (by linarith [hy.1, hs.1])]
    rwa [heq_in] at hle
  have hdyadic : ∀ Y : ℝ, 0 < Y →
      (∫ u in Y..(2 * Y), ‖g u‖ ^ 2) ≤ 16 * F Y T0 := by
    intro Y hY
    have hcont_g : ContinuousOn (fun u => ‖g u‖ ^ 2) (Set.uIcc Y (2 * Y)) := by
      rw [Set.uIcc_of_le (by linarith : Y ≤ 2 * Y)]
      exact ((hg_cont.mono fun u (hu : u ∈ Set.Icc Y (2 * Y)) => lt_of_lt_of_le hY hu.1).norm).pow 2
    have hcont_rhs : ContinuousOn (fun u => 4 * (‖∑ j : Fin n, v j * phase u (γ j)‖ ^ 2 / u)) (Set.uIcc Y (2 * Y)) := by
      rw [Set.uIcc_of_le (by linarith : Y ≤ 2 * Y)]
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.div ?_ continuousOn_id fun u hu => ne_of_gt (lt_of_lt_of_le hY hu.1))
      have hsum : ContinuousOn (fun u : ℝ => ∑ j : Fin n, v j * phase u (γ j)) (Set.Icc Y (2 * Y)) := by
        refine Conjectures.TriangleLogSaving.Z01cAux.continuousOn_sum_fin Finset.univ _ fun j _ =>
          ContinuousOn.mul continuousOn_const (ContinuousOn.cexp (ContinuousOn.mul continuousOn_const
            (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun u hu => ne_of_gt (lt_of_lt_of_le hY hu.1)))))
      exact (hsum.norm).pow 2
    have h1 : (∫ u in Y..(2 * Y), ‖g u‖ ^ 2) ≤
        4 * ∫ u in Y..(2 * Y), ‖∑ j : Fin n, v j * phase u (γ j)‖ ^ 2 / u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith : Y ≤ 2 * Y)
        hcont_g.intervalIntegrable hcont_rhs.intervalIntegrable fun u hu =>
        hg_bound u (lt_of_lt_of_le hY hu.1)
    have h2 := Conjectures.TriangleLogSaving.Z01cAux.z01a_bound n γ v Y hY
    have hF_eq : (∑ j : Fin n, ∑ k : Fin n,
        (v j * starRingEnd ℂ (v k) * phase Y (γ j - γ k) * (w (γ j - γ k) : ℂ)).re) = F Y T0 := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases hj : γ j ≤ T0 <;> by_cases hk : γ k ≤ T0
      · simp only [v, hj, hk, ite_true, and_self, Complex.conj_ofReal, phase]
        rw [show (m j : ℂ) * (m k : ℂ) *
            Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (Real.log Y : ℂ)) * (w (γ j - γ k) : ℂ) =
            ((m j * m k : ℝ) : ℂ) * (Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (Real.log Y : ℂ)) *
              (w (γ j - γ k) : ℂ)) by push_cast; ring]
        simp [Complex.mul_re]
      · simp [v, hj, hk]
      · simp [v, hj, hk]
      · simp [v, hj, hk]
    dsimp only at h2
    rw [hF_eq] at h2
    linarith only [h1, h2]
  have hG_bound : (∫ u in X..(2 * X), ‖g_ext u‖ ^ 2) + (∫ u in (2 * X)..(4 * X), ‖g_ext u‖ ^ 2) ≤
      16 * (F X T0 + F (2 * X) T0) := by
    have heq1 : (∫ u in X..(2 * X), ‖g_ext u‖ ^ 2) = ∫ u in X..(2 * X), ‖g u‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by linarith only [hX] : X ≤ 2 * X)] at hu
      rw [hg_ext_eq u (by linarith only [hu.1, hX])]
    have heq2 : (∫ u in (2 * X)..(4 * X), ‖g_ext u‖ ^ 2) = ∫ u in (2 * X)..(4 * X), ‖g u‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by linarith only [hX] : 2 * X ≤ 4 * X)] at hu
      rw [hg_ext_eq u (by linarith only [hu.1, hX])]
    have hd1 := hdyadic X hX
    have hd2 := hdyadic (2 * X) (by linarith only [hX])
    rw [show 2 * (2 * X) = 4 * X by ring] at hd2
    rw [heq1, heq2]
    linarith only [hd1, hd2]
  have hmain := Conjectures.TriangleLogSaving.Z01cAux.swap_and_bound X H (16 * (F X T0 + F (2 * X) T0))
    hX hH hHX (fun u => ‖g_ext u‖ ^ 2) ((hg_ext_cont.norm).pow 2) (fun _ => sq_nonneg _) hG_bound
  calc (∫ y in X..(2 * X), ‖Mlow y‖ ^ 2)
      ≤ H * ∫ y in X..(2 * X), ∫ s in (0 : ℝ)..H, ‖g_ext (y + s)‖ ^ 2 := hstep1
    _ ≤ H * (H * (16 * (F X T0 + F (2 * X) T0))) := mul_le_mul_of_nonneg_left hmain hH.le
    _ = 16 * H ^ 2 * (F X T0 + F (2 * X) T0) := by ring
