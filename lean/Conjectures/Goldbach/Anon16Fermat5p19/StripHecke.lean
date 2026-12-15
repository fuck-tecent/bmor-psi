import Conjectures.Goldbach.Anon16Fermat5p19.StripTrace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

section
namespace Fermat519.Strip
open MeasureTheory Set Real

noncomputable def archKernel (x : ℝ) := 1/(1-exp (-(2*x))) + 9/(1-exp (-x))
noncomputable def archWeight (b x : ℝ) := exp (-(b*x)) * archKernel x / x

theorem archKernel_meas : Measurable archKernel := by
  unfold archKernel
  fun_prop

theorem archWeight_meas (b : ℝ) : Measurable (archWeight b) := by
  unfold archWeight
  have hm := archKernel_meas
  fun_prop

private theorem kernel_inverse {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    x / (1-exp (-y)) ≤ 1+x := by
  have h0 : 0 < 1-exp (-y) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [div_le_iff₀ h0]
  have h : (1+x)*exp (-y) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
    linarith [Real.add_one_le_exp y]
  linarith

theorem archKernel_bound {x : ℝ} (hx : 0 < x) : x*archKernel x ≤ 10*(1+x) := by
  rw [archKernel,mul_add,←mul_div_assoc,←mul_div_assoc,mul_one,mul_comm x 9,mul_div_assoc]
  linarith [kernel_inverse hx (show x ≤ 2*x by linarith),kernel_inverse hx le_rfl]

theorem archKernel_pos {x : ℝ} (hx : 0 < x) : 0 < archKernel x := by
  have h1 : 0 < 1-exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h2 : 0 < 1-exp (-(2*x)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold archKernel
  positivity

private theorem arch_envelope {b r x : ℝ} (hr : r < b) (hx : 0 < x) :
    |archWeight b x| * (2*exp (r*x)*x^2) ≤
      20*(1+2/(b-r)) * exp (-(b-r)/2*x) := by
  have hbr := sub_pos.mpr hr
  have h1 : 1+x ≤ (1+2/(b-r))*exp ((b-r)/2*x) := by
    have h2 := Real.add_one_le_exp ((b-r)/2*x)
    have h3 : x ≤ 2/(b-r)*exp ((b-r)/2*x) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hbr]
      linarith
    have h4 : 0 ≤ (b-r)/2*x := by positivity
    linarith
  have hw : 0 < archWeight b x := div_pos (mul_pos (exp_pos _) (archKernel_pos hx)) hx
  rw [abs_of_pos hw]
  calc
    _ = 2 * (x*archKernel x) * exp ((r-b)*x) := by
      rw [archWeight,sub_mul,sub_eq_add_neg,Real.exp_add]
      field_simp
    _ ≤ 2 * (10*(1+2/(b-r))*exp ((b-r)/2*x)) * exp ((r-b)*x) := by
      have h2 : x*archKernel x ≤ 10*(1+2/(b-r))*exp ((b-r)/2*x) := by
        rw [mul_assoc]
        exact (archKernel_bound hx).trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
      gcongr
    _ = _ := by
      rw [←mul_assoc, mul_assoc _ (exp _), ←Real.exp_add,show (b-r)/2*x+(r-b)*x= -(b-r)/2*x by ring]
      ring

theorem arch_moment {b r : ℝ} (hr : 0 < r) (hb : r < b) :
    Moment (volume.restrict (Ioi (0:ℝ))) id (archWeight b) r := by
  have ha : ∀ᵐ x : ℝ ∂volume.restrict (Ioi (0:ℝ)), 0 < x := ae_restrict_mem measurableSet_Ioi
  refine ⟨hr,measurable_id,archWeight_meas b,ha.mono (fun _ h => le_of_lt h),?_⟩
  have hi : Integrable (fun x : ℝ => exp (-(b-r)/2*x)) (volume.restrict (Ioi (0:ℝ))) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  apply (hi.const_mul (20*(1+2/(b-r)))).mono'
  · have hm := archWeight_meas b
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [ha] with x hx
    simp only [id_eq,Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    exact arch_envelope hb hx

theorem arch_trace {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Trace a (fun t => ∫ x in Ioi (0:ℝ), archWeight b x * (cos (t*x)-1))
      (fun t => ∫ x in Ioi (0:ℝ), archWeight b x * (x*tanh (a*x)*cos (t*x))) :=
  (arch_moment (half_pos hb) (half_lt_self hb)).trace ha

end Fermat519.Strip
end

section
namespace Fermat519.Strip
open Complex MeasureTheory Filter Set
open scoped Topology

variable {a r : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X W : Ω → ℝ}

noncomputable def pulse (μ : Measure Ω) (X W P : Ω → ℝ) (u : ℝ) :=
  ∫ i, W i * P i * Real.exp (-(u*X i)) ∂μ

structure Admissible (μ : Measure Ω) (X W P : Ω → ℝ) (r : ℝ) : Prop where
  measurable : Measurable P
  base : Integrable (fun i => W i * P i) μ
  raised : Integrable (fun i => |W i * P i| * X i * Real.exp (r*X i)) μ

variable {P : Ω → ℝ}

theorem pulse_deriv (h : Moment μ X W r) (hp : Admissible μ X W P r) :
    Integrable (fun i => W i * P i * (-X i)) μ ∧
    HasDerivAt (pulse μ X W P) (∫ i, W i * P i * (-X i) ∂μ) 0 := by
  let q := fun (u : ℝ) (i : Ω) => W i * P i * Real.exp (-(u*X i))
  let q' := fun (u : ℝ) (i : Ω) => W i * P i * (-X i) * Real.exp (-(u*X i))
  have hm := h.freq
  have hw := h.weight
  have hp' := hp.measurable
  have h0 : q' 0 = fun i => W i * P i * (-X i) := by ext i; simp [q']
  rw [← h0]
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:= q) (F':= q') (Ioi_mem_nhds (neg_lt_zero.mpr h.radius))
    (.of_forall fun y => Measurable.aestronglyMeasurable (by unfold q; fun_prop))
    (by simpa [q] using hp.base)
    (Measurable.aestronglyMeasurable (by unfold q';fun_prop)) ?_ hp.raised ?_
  · filter_upwards [h.nonneg] with i hi
    intro y hy
    change -r < y at hy
    unfold q'
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg hi,Real.abs_exp]
    have hy' : -(y*X i) ≤ r*X i := by rw [←neg_mul];exact mul_le_mul_of_nonneg_right (neg_le.mp hy.le) hi
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy') (by positivity)
  · exact .of_forall fun i y _ => by
      have ht := (((hasDerivAt_id' y).mul_const (X i)).neg.exp).const_mul (W i * P i)
      convert ht using 1
      · simp only [q',Pi.neg_apply];ring

private theorem trig_linear (t x : ℝ) (hx : 0 ≤ x) :
    |Real.cos (t*x)-1| ≤ |t| *x := by
  have ht : 1 - Real.cos (t*x) ≤ (t*x)^2/2 := by
    rw [←show 2*(t*x/2)=t*x by ring,Real.cos_two_mul']
    nlinarith [Real.sin_sq_le_sq (x:=t*x/2),Real.sin_sq_add_cos_sq (t*x/2)]
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),show |t| *x=|t*x| by rw [abs_mul,abs_of_nonneg hx]]
  rcases le_or_gt |t*x| 2 with hl|hl
  · nlinarith [sq_abs (t*x),abs_nonneg (t*x)]
  · linarith [Real.neg_one_le_cos (t*x)]

theorem Moment.arch_adm (h : Moment μ X W r) (t : ℝ) :
    Admissible μ X W (fun i => Real.cos (t*X i) - 1) r := by
  have hm := h.freq
  have hw := h.weight
  refine ⟨by fun_prop,?_,?_⟩
  · apply (h.integrable.mul_const (t^2)).mono'
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    filter_upwards [h.nonneg] with i hi
    rw [Real.norm_eq_abs,abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),
      mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have he := Real.one_le_exp (mul_nonneg h.radius.le hi)
    have ht : 1 - Real.cos (t*X i) ≤ (t*X i)^2/2 := by
      rw [←show 2*(t*X i/2)=t*X i by ring,Real.cos_two_mul']
      nlinarith [Real.sin_sq_le_sq (x:=t*X i/2),Real.sin_sq_add_cos_sq (t*X i/2)]
    rw [mul_pow] at ht
    nlinarith [mul_nonneg (show 0 ≤ Real.exp (r*X i)-1 by linarith) (mul_nonneg (sq_nonneg (X i)) (sq_nonneg t)),
      mul_nonneg (sq_nonneg (X i)) (sq_nonneg t)]
  · apply (h.integrable.mul_const |t|).mono'
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    filter_upwards [h.nonneg] with i hi
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_mul]
    calc
      _ ≤ |W i| * (|t| *X i) * X i * Real.exp (r*X i) := by
        gcongr
        exact trig_linear _ _ hi
      _ ≤ _ := by
        nlinarith [show 0 ≤ |W i| * (|t| *X i) * X i * Real.exp (r*X i) by positivity]

theorem Moment.euler_adm (h : Moment μ X W r) (hw : Integrable W μ) 
    (hx : ∀ᵐ i ∂μ, 1/2 ≤ X i) (t : ℝ) :
    Admissible μ X W (fun i => Real.cos (t*X i)) r := by
  have hm := h.freq
  have hw' := h.weight
  refine ⟨by fun_prop,?_,?_⟩
  · apply hw.norm.mono'
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    exact .of_forall fun i => by
      rw [norm_mul,Real.norm_eq_abs (Real.cos _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  · apply h.integrable.mono'
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    filter_upwards [hx,h.nonneg] with i hi hi'
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_mul]
    calc
      _ ≤ |W i| * 1 * (2*X i^2) * Real.exp (r*X i) := by
        gcongr
        · exact Real.abs_cos_le_one _
        · nlinarith
      _ = _ := by ring

theorem Moment.tanh_int (h : Moment μ X W r) (ha : 0 ≤ a) (t : ℝ) :
    Integrable (fun i => W i * (X i * Real.tanh (a*X i) * Real.cos (t * X i))) μ := by
  have hm : atHeight t a ∈ closedStrip a := by
    simp only [closedStrip,mem_preimage,mem_Icc,atHeight_re]
    exact ⟨by linarith, le_rfl⟩
  have he : (fun i => (slopeWave a X W (atHeight t a) i).re) =
      fun i => W i * (X i * Real.tanh (a*X i) * Real.cos (t * X i)) := by
    ext i
    rw [slopeWave,re_ofReal_mul,dAtom_re]
  rw [←he]
  exact (h.deriv ha hm).1.re

end Fermat519.Strip
end

section
namespace Fermat519.Strip
open Complex MeasureTheory Filter Set
open scoped Topology
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {X W : Ω → ℝ} {Y Z : Ω' → ℝ}
    {r r' a : ℝ}

noncomputable def logModel (μ : Measure Ω) (ν : Measure Ω')
    (X W : Ω → ℝ) (Y Z : Ω' → ℝ) (A : ℝ → ℝ) (t u : ℝ) :=
  A u + pulse μ X W (fun i => Real.cos (t*X i)-1) u +
    pulse ν Y Z (fun i => Real.cos (t*Y i)) u

theorem logModel_deriv (h : Moment μ X W r) (h' : Moment ν Y Z r')
    (hz : Integrable Z ν) (hy : ∀ᵐ i ∂ν, 1/2 ≤ Y i)
    {A : ℝ → ℝ} {D : ℝ} (hA : HasDerivAt A D 0) (t : ℝ) :
    HasDerivAt (logModel μ ν X W Y Z A t)
      (D + (∫ i, W i * (Real.cos (t * X i) - 1) * (-X i) ∂μ) +
         (∫ i, Z i * Real.cos (t * Y i) * (-Y i) ∂ν)) 0 :=
  (hA.add (pulse_deriv h (h.arch_adm t)).2).add
    (pulse_deriv h' (h'.euler_adm hz hy t)).2

theorem logModel_trace (h : Moment μ X W r) (h' : Moment ν Y Z r')
    (hz : Integrable Z ν) (ha : 0 ≤ a) (A : ℝ → ℝ) :
    Trace a (fun t => logModel μ ν X W Y Z A t 0)
      (fun t => (∫ i, W i * (X i * Real.tanh (a*X i) * Real.cos (t * X i)) ∂μ) +
        (∫ i, Z i * (Y i * Real.tanh (a*Y i) * Real.cos (t * Y i)) ∂ν)) := by
  have ht := ((trace_const a (A 0)).add (h.trace ha)).add (h'.trace_cos ha hz)
  simpa only [logModel,pulse,zero_mul,neg_zero,Real.exp_zero,mul_one,zero_add] using ht

/-- Logarithmic derivative inequality from the strip. μ controls the centered
archimedean cosine kernel, ν the uncentered Euler kernel. Only local agreement
of the boundary logarithm and its extension to the outer half-plane is required. -/
theorem strip_inequality (h : Moment μ X W r) (h' : Moment ν Y Z r')
    (hz : Integrable Z ν) (hy : ∀ᵐ i ∂ν, 1/2 ≤ Y i)
    (ha : 0 < a) {A : ℝ → ℝ} {D : ℝ} (hA : HasDerivAt A D 0)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (closedStrip a))
    (hb : ∃ B : ℝ, ∀ z ∈ closedStrip a, ‖f z‖ ≤ B)
    (hwall : ∀ z : ℂ, |z.re| = a → ‖f z‖ = Real.exp (logModel μ ν X W Y Z A z.im 0))
    (hmatch : ∀ t : ℝ, ∀ᶠ x : ℝ in 𝓝 a,
       Real.log ‖f (atHeight t x)‖ = logModel μ ν X W Y Z A t (x-a)) (t : ℝ) :
    (∫ i, Z i * Y i * (1+Real.tanh (a*Y i)) * Real.cos (t*Y i) ∂ν) ≤
    D + ∫ i, W i * X i * (1-(1+Real.tanh (a*X i))*Real.cos (t*X i)) ∂μ := by
  have hd := logModel_deriv h h' hz hy hA t
  have hs := hd.comp_of_eq a ((hasDerivAt_id' a).sub_const a) (by simp)
  rw [mul_one] at hs
  have ht := (logModel_trace h h' hz ha.le A).minorize ha f hf hb hwall
    (t:=t) (hs.congr_of_eventuallyEq (hmatch t))
  have hw : (∫ i, W i * X i * (1-(1+Real.tanh (a*X i))*Real.cos (t*X i)) ∂μ) =
      (∫ i, W i * (Real.cos (t * X i) - 1) * (-X i) ∂μ) -
      (∫ i, W i * (X i * Real.tanh (a*X i) * Real.cos (t * X i)) ∂μ) := by
    rw [←integral_sub (pulse_deriv h (h.arch_adm t)).1 (h.tanh_int ha.le t)]
    refine integral_congr_ae (.of_forall fun i => ?_)
    ring
  have he : (∫ i, Z i * Y i * (1+Real.tanh (a*Y i)) * Real.cos (t*Y i) ∂ν) =
      (∫ i, Z i * (Y i * Real.tanh (a*Y i) * Real.cos (t * Y i)) ∂ν) -
      (∫ i, Z i * Real.cos (t * Y i) * (-Y i) ∂ν) := by
    rw [←integral_sub (h'.tanh_int ha.le t) (pulse_deriv h' (h'.euler_adm hz hy t)).1]
    refine integral_congr_ae (.of_forall fun i => ?_)
    ring
  rw [he,hw]
  linarith

end Fermat519.Strip
end

section
namespace Fermat519.Strip
open Complex MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {Y Z : Ω → ℝ} {r b : ℝ}

noncomputable def model (ν : Measure Ω) (Y Z : Ω → ℝ) (b : ℝ) (A : ℝ → ℝ) :=
  logModel (volume.restrict (Ioi (0:ℝ))) ν id (archWeight b) Y Z A

theorem model_neg (ν : Measure Ω) (Y Z : Ω → ℝ) (b : ℝ) (A : ℝ → ℝ) (t u : ℝ) :
    model ν Y Z b A (-t) u = model ν Y Z b A t u := by
  simp only [model,logModel,pulse,neg_mul,Real.cos_neg]

private theorem atHeight_shift (t x : ℝ) : (1/2:ℂ) + atHeight t x = atHeight t (1/2+x) := by
  simp only [atHeight,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

private theorem atHeight_wall {z : ℂ} {x : ℝ} (hz : z.re = x) :
    (1/2:ℂ) + z = atHeight z.im (1/2+x) := by
  rw [←atHeight_shift]
  congr 1
  exact Complex.ext (by rw [atHeight_re,hz]) (by rw [atHeight_im])

/-- The Hecke strip bound for signature (1,9). We require only the functional
equation in absolute value and the right-hand logarithmic Euler/gamma data. -/
theorem hecke_bound (hb : 1 < b) (h : Moment ν Y Z r)
    (hz : Integrable Z ν) (hy : ∀ᵐ i ∂ν, 1/2 ≤ Y i)
    {A : ℝ → ℝ} {D : ℝ} (hA : HasDerivAt A D 0)
    (F : ℂ → ℂ) (hf : Differentiable ℂ F)
    (hs : ∀ s : ℂ, ‖F (1-s)‖ = ‖F s‖)
    (hB : ∀ u v : ℝ, ∃ B : ℝ, ∀ s : ℂ, u ≤ s.re → s.re ≤ v → ‖F s‖ ≤ B)
    (he : ∀ t : ℝ, ∀ᶠ u : ℝ in 𝓝 0, ‖F (atHeight t (b+u))‖ =
      Real.exp (model ν Y Z b A t u)) (t : ℝ) :
    (∫ i, Z i * Y i * (1+Real.tanh ((b-1/2)*Y i)) * Real.cos (t*Y i) ∂ν) ≤
    D + ∫ x in Ioi (0:ℝ), Real.exp (-(b*x))*archKernel x *
      (1-(1+Real.tanh ((b-1/2)*x))*Real.cos (t*x)) := by
  let a := b-1/2
  let f := fun z : ℂ => F (1/2+z)
  have ha : 0 < a := by unfold a;linarith
  have hm : DifferentiableOn ℂ f (closedStrip a) :=
    (hf.comp (differentiable_const _ |>.add differentiable_id)).differentiableOn
  have hc : ∃ B : ℝ, ∀ z ∈ closedStrip a, ‖f z‖ ≤ B := by
    obtain ⟨B,hb'⟩ := hB (1/2-a) (1/2+a)
    refine ⟨B,fun z hz => hb' _ ?_ ?_⟩
    · simp only [Complex.add_re,Complex.div_ofNat_re,Complex.one_re];linarith [hz.1]
    · simp only [Complex.add_re,Complex.div_ofNat_re,Complex.one_re];linarith [hz.2]
  have hu (z : ℂ) (hz' : z.re = a) : ‖f z‖ = Real.exp (model ν Y Z b A z.im 0) := by
    unfold f
    rw [atHeight_wall hz',show 1/2+a=b+0 by unfold a;ring]
    exact (he z.im).self_of_nhds
  have hw (z : ℂ) (hz' : |z.re| = a) : ‖f z‖ = Real.exp (model ν Y Z b A z.im 0) := by
    rcases (abs_eq ha.le).mp hz' with hz'|hz'
    · exact hu z hz'
    have hp : ‖f (-z)‖ = ‖f z‖ := by
      unfold f
      rw [show (1/2:ℂ)+ -z = 1-(1/2+z) by ring,hs]
    rw [←hp,hu (-z) (by rw [Complex.neg_re,hz',neg_neg]),Complex.neg_im,model_neg]
  have hmatch (v : ℝ) : ∀ᶠ x : ℝ in 𝓝 a,
      Real.log ‖f (atHeight v x)‖ = model ν Y Z b A v (x-a) := by
    have ht : Tendsto (fun x => x-a) (𝓝 a) (𝓝 0) := by
      simpa only [id_eq,sub_self] using (continuousAt_id (x:=a)).sub_const a
    filter_upwards [ht.eventually (he v)] with x hx
    unfold f
    rw [atHeight_shift,show 1/2+x=b+(x-a) by unfold a;ring,hx,Real.log_exp]
  have hb' : 0 < b := by linarith
  have hg := arch_moment (half_pos hb') (half_lt_self hb')
  refine (strip_inequality hg h hz hy ha hA f hm hc hw hmatch t).trans_eq ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  simp only [a,id_eq,archWeight,div_mul_cancel₀ _ hx.ne']

end Fermat519.Strip
end

section
namespace Fermat519.Strip
open MeasureTheory Filter Set Real
open scoped Topology

variable {Ω : Type*} [Countable Ω] {Y H : Ω → ℝ} {b c : ℝ}

noncomputable def coeff (Y H : Ω → ℝ) (b : ℝ) (i : Ω) := H i * exp (-(b*Y i))

def SeriesControl (Y H : Ω → ℝ) (c : ℝ) : Prop :=
  (∀ i, 1/2 ≤ Y i) ∧ Summable (fun i => |H i| * exp (-(c*Y i)))

omit [Countable Ω] in
private theorem coeff_bound (h : SeriesControl Y H c) (hb : c ≤ b) (i : Ω) :
    ‖coeff Y H b i‖ ≤ |H i| * exp (-(c*Y i)) := by
  rw [coeff,Real.norm_eq_abs,abs_mul,Real.abs_exp]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hb (by linarith [h.1 i])))) (abs_nonneg _)

private theorem envelope {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    x^2 ≤ 2/r^2 * exp (r*x) := by
  have h := Real.sum_le_exp_of_nonneg (mul_nonneg hr.le hx) 3
  norm_num [Finset.sum_range_succ, Nat.factorial, mul_pow] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith

section CountTerms
variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

omit [Countable Ω] in
theorem SeriesControl.integrable (h : SeriesControl Y H c) (hb : c ≤ b) :
    Integrable (coeff Y H b) Measure.count :=
  integrable_count_iff.mpr (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (coeff_bound h hb) h.2)

theorem SeriesControl.moment (h : SeriesControl Y H c) (hb : c < b) :
    Moment Measure.count Y (coeff Y H b) ((b-c)/2) := by
  let r := (b-c)/2
  have hr : 0 < r := by unfold r; linarith
  have hx (i : Ω) : 0 ≤ Y i := by linarith [h.1 i]
  refine ⟨hr,measurable_of_countable _,measurable_of_countable _,.of_forall hx,?_⟩
  apply integrable_count_iff.mpr
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (h.2.mul_left (4/r^2))
  intro i
  change ‖|coeff Y H b i| * (2*exp (r*Y i)*Y i^2)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),coeff,abs_mul,Real.abs_exp]
  calc
    _ ≤ |H i| * exp (-(b*Y i)) * (2*exp (r*Y i)*(2/r^2*exp (r*Y i))) := by
      gcongr
      exact envelope (hx i) hr
    _ = (4/r^2*|H i|) * (exp (-(b*Y i)) * exp (r*Y i) * exp (r*Y i)) := by ring
    _ = _ := by
      rw [←exp_add,←exp_add,show -(b*Y i)+r*Y i+r*Y i = -(c*Y i) by unfold r;ring]
      ring

theorem integral_as_tsum {f : Ω → ℝ} (h : Integrable f Measure.count) :
    (∫ i, f i ∂Measure.count) = ∑' i, f i := by
  simpa [measureReal_def] using integral_countable h

theorem SeriesControl.euler_cos (h : SeriesControl Y H c) (hb : c ≤ b) (t : ℝ) :
    Integrable (fun i => coeff Y H b i * cos (t * Y i)) Measure.count := by
  apply (h.integrable hb).norm.mono'
  · exact (measurable_of_countable _).aestronglyMeasurable
  exact .of_forall fun i => by
    rw [norm_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

theorem SeriesControl.euler_weight (h : SeriesControl Y H c) (hb : c < b)
    {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    Integrable (fun i => coeff Y H b i * Y i * (1+tanh (a*Y i))*cos (t*Y i)) Measure.count := by
  have hm := h.moment hb
  have he := (pulse_deriv hm (hm.euler_adm (h.integrable hb.le) (.of_forall h.1) t)).1
  have hi := (hm.tanh_int ha t).sub he
  apply hi.congr
  refine .of_forall fun i => ?_
  simp only [Pi.sub_apply];ring

end CountTerms

end Fermat519.Strip
end

section
namespace Fermat519.Strip
open MeasureTheory Filter Set Real
open scoped Topology
variable {Ω : Type*} [Countable Ω] {Y H : Ω → ℝ} {b c : ℝ}

noncomputable def archLog (s t : ℝ) :=
  ∫ x in Ioi (0:ℝ), archWeight s x * (cos (t*x)-1)

noncomputable def rightLog (Y H : Ω → ℝ) (A : ℝ → ℝ) (s t : ℝ) :=
  A s + archLog s t + ∑' i, coeff Y H s i * cos (t*Y i)

theorem shifted_arch (b u t : ℝ) : 
    pulse (volume.restrict (Ioi (0:ℝ))) id (archWeight b)
      (fun x => cos (t*id x)-1) u = archLog (b+u) t := by
  unfold pulse archLog
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [id_eq,archWeight,add_mul,neg_add,Real.exp_add]
  ring

theorem shifted_model [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (h : SeriesControl Y H c) {u : ℝ} (hu : c ≤ b+u) (A : ℝ → ℝ) (t : ℝ) :
    model Measure.count Y (coeff Y H b) b (fun v => A (b+v)) t u =
      rightLog Y H A (b+u) t := by
  unfold model logModel rightLog
  rw [shifted_arch, ←integral_as_tsum (h.euler_cos hu t)]
  congr 1
  refine integral_congr_ae (.of_forall fun i => ?_)
  simp only [coeff,add_mul,neg_add,Real.exp_add]
  ring

theorem hecke_series (hb : 1 < b) (hc : c < b) (h : SeriesControl Y H c)
    {A : ℝ → ℝ} {D : ℝ} (hA : HasDerivAt A D b)
    (F : ℂ → ℂ) (hf : Differentiable ℂ F)
    (hs : ∀ s : ℂ, ‖F (1-s)‖ = ‖F s‖)
    (hB : ∀ u v : ℝ, ∃ B : ℝ, ∀ s : ℂ, u ≤ s.re → s.re ≤ v → ‖F s‖ ≤ B)
    (he : ∀ s t : ℝ, 1 < s → ‖F (atHeight t s)‖ = exp (rightLog Y H A s t))
    (t : ℝ) :
    (∑' i, coeff Y H b i * Y i * (1+tanh ((b-1/2)*Y i)) * cos (t*Y i)) ≤
    D + ∫ x in Ioi (0:ℝ), exp (-(b*x))*archKernel x *
      (1-(1+tanh ((b-1/2)*x))*cos (t*x)) := by
  letI : MeasurableSpace Ω := ⊤
  letI : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  have hh : HasDerivAt (fun u => A (b+u)) D 0 := by
    have h' := hA.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add b) (by simp)
    simpa only [Function.comp_def,mul_one] using h'
  rw [←integral_as_tsum (h.euler_weight hc (a:=b-1/2) (by linarith) t)]
  refine hecke_bound hb (h.moment hc) (h.integrable hc.le) (.of_forall h.1) hh F hf hs hB ?_ t
  intro t'
  filter_upwards [Ioi_mem_nhds (show c-b < 0 by linarith),
    Ioi_mem_nhds (show 1-b < 0 by linarith)] with u hu hu'
  change c-b < u at hu
  change 1-b < u at hu'
  rw [he _ _ (by linarith),shifted_model h (by linarith)]

end Fermat519.Strip
end
