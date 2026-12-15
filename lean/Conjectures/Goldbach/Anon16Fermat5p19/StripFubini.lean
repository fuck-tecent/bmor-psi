import Conjectures.Goldbach.Anon16Fermat5p19.StripAverage
import Conjectures.Goldbach.Anon16Fermat5p19.StripHecke
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

section
namespace Fermat519.Strip
open MeasureTheory Filter Set Real

variable {L a b x : ℝ}

theorem arch_averaged_int (hb : 0 < b) (ha : 0 ≤ a) (hL : 0 < L) :
    Integrable (fun x => bulk b x*(1-(1+tanh (a*x))*tent L x)) posMeasure := by
  apply ((bulk_tent_int hb ha hL).sub (bulk_tanh_int hb ha)).congr
  exact .of_forall fun x => by simp only [Pi.sub_apply];ring

noncomputable def archRaw (b a t x:ℝ) := bulk b x*(1-(1+tanh (a*x))*cos (t*x))

theorem archRaw_prod (hb : 0 < b) (ha : 0 ≤ a) (hL : 0 < L) :
    Integrable (Function.uncurry (fun t x => fejer L t * archRaw b a t x))
      (posMeasure.prod posMeasure) := by
  apply ((centered_prod hb ha hL).sub (Integrable.mul_prod (fejer_int L) (bulk_tanh_int hb ha))).congr
  refine .of_forall fun p => ?_
  simp only [Function.uncurry,Pi.sub_apply,centered,archRaw]
  ring

theorem arch_avg (hb : 0 < b) (ha : 0 ≤ a) (hL : 0 < L) :
    Integrable (fun t => fejer L t*(∫ x, archRaw b a t x ∂posMeasure)) posMeasure ∧
    (∫ t,fejer L t*(∫ x, archRaw b a t x ∂posMeasure) ∂posMeasure) =
      mass L*(∫ x,bulk b x*(1-(1+tanh (a*x))*tent L x) ∂posMeasure) := by
  have hf := archRaw_prod hb ha hL
  have hx (t : ℝ) : fejer L t * (∫ x,archRaw b a t x ∂posMeasure) =
      ∫ x,fejer L t*archRaw b a t x ∂posMeasure := (integral_const_mul _ _).symm
  simp_rw [hx]
  constructor
  · exact hf.integral_prod_left
  rw [integral_integral_swap hf,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx'
  change 0 < x at hx'
  have hid (t : ℝ) : fejer L t * archRaw b a t x =
      bulk b x * fejer L t - (bulk b x*(1+tanh (a*x))) * (fejer L t * cos (t*x)) := by
    unfold archRaw;ring
  simp_rw [hid]
  rw [integral_sub ((fejer_int L).const_mul _) ((fejer_cos_int L x).const_mul _),
    integral_const_mul,integral_const_mul,fejer_cos hL hx'.le]
  unfold mass
  ring

end Fermat519.Strip
end

section
namespace Fermat519.Strip
open MeasureTheory Filter Set Real

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
         {L a b D : ℝ} {G Y : Ω → ℝ}

omit [SFinite ν] in
theorem weighted_prod (hG : Integrable G ν) (hm : Measurable G) (hy : Measurable Y) (L : ℝ) :
    Integrable (Function.uncurry (fun t i => fejer L t * (G i * cos (t*Y i))))
      (posMeasure.prod ν) := by
  apply (Integrable.mul_prod (fejer_int L) hG).norm.mono'
  · have hf := fejer_meas L
    unfold Function.uncurry
    exact Measurable.aestronglyMeasurable (by fun_prop)
  refine .of_forall fun p => ?_
  simp only [Function.uncurry,← mul_assoc (fejer L p.1) (G p.2)]
  rw [norm_mul _ (cos _),Real.norm_eq_abs (cos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

theorem weighted_avg (hG : Integrable G ν) (hm : Measurable G) (hy : Measurable Y)
    (hy' : ∀ i, 0 ≤ Y i) (hL : 0 < L) :
    Integrable (fun t => fejer L t*(∫ i, G i*cos (t*Y i) ∂ν)) posMeasure ∧
    (∫ t,fejer L t*(∫ i, G i*cos (t*Y i) ∂ν) ∂posMeasure) =
      mass L*(∫ i,G i*tent L (Y i) ∂ν) := by
  have hf := weighted_prod hG hm hy L
  have hx (t : ℝ) : fejer L t * (∫ i,G i*cos (t*Y i) ∂ν) =
      ∫ i,fejer L t*(G i*cos (t*Y i)) ∂ν := (integral_const_mul _ _).symm
  simp_rw [hx]
  constructor
  · exact hf.integral_prod_left
  rw [integral_integral_swap hf,←integral_const_mul]
  refine integral_congr_ae (.of_forall fun i => ?_)
  simp_rw [mul_left_comm (fejer L _) (G i)]
  rw [integral_const_mul,fejer_cos hL (hy' i)]
  ring

omit [SFinite ν] in
theorem weighted_tent_int (hG : Integrable G ν) (hm : Measurable G) (hy : Measurable Y)
    (hy' : ∀ i, 0 ≤ Y i) (hL : 0 < L) :
    Integrable (fun i => G i*tent L (Y i)) ν := by
  apply hG.norm.mono'
  · unfold tent
    exact Measurable.aestronglyMeasurable (by fun_prop)
  refine .of_forall fun i => ?_
  rw [norm_mul,Real.norm_eq_abs (tent _ _),abs_of_nonneg (show 0 ≤ tent L (Y i) from le_max_right _ _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (sub_nonneg.mp (tent_bounds hL (hy' i)).1)

theorem fejer_pos_bound (hb : 0 < b) (ha : 0 ≤ a) (hL : 0 < L)
    (hG : Integrable G ν) (hm : Measurable G) (hy : Measurable Y) (hy' : ∀ i, 0 ≤ Y i)
    (h : ∀ t : ℝ, (∫ i, G i * cos (t*Y i) ∂ν) ≤
      D + ∫ x, archRaw b a t x ∂posMeasure) :
    (∫ i,G i * tent L (Y i) ∂ν) ≤
      D + ∫ x, bulk b x * (1-(1+tanh (a*x))*tent L x) ∂posMeasure := by
  have he := weighted_avg hG hm hy hy' hL
  have hw := arch_avg hb ha hL
  apply le_of_mul_le_mul_left _ (mass_pos hL)
  rw [he.2.symm,mul_add,hw.2.symm,show mass L *D = ∫ t, fejer L t * D ∂posMeasure from
    (integral_mul_const _ _).symm,←integral_add ((fejer_int L).mul_const D) hw.1]
  apply integral_mono he.1 (((fejer_int L).mul_const D).add hw.1)
  intro t
  simpa only [Pi.add_apply,mul_add] using mul_le_mul_of_nonneg_left (h t) (fejer_nonneg L t)

end Fermat519.Strip
end

section
namespace Fermat519.Strip
open MeasureTheory Filter Set Real
open scoped Topology
variable {Ω : Type*} [Countable Ω] {Y H : Ω → ℝ} {L b c : ℝ}

noncomputable def eTerm (Y H : Ω → ℝ) (b : ℝ) (i : Ω) :=
  coeff Y H b i * Y i * (1+tanh ((b-1/2)*Y i))
noncomputable def termCut (Y H : Ω → ℝ) (b L : ℝ) (i : Ω) :=
  eTerm Y H b i * tent L (Y i)

theorem SeriesControl.term_int [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (h : SeriesControl Y H c) (hb : 1 < b) (hc : c < b) :
    Integrable (eTerm Y H b) Measure.count := by
  unfold eTerm
  simpa only [zero_mul,cos_zero,mul_one] using
    h.euler_weight hc (a:=b-1/2) (by linarith) 0

theorem SeriesControl.termCut_int [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (h : SeriesControl Y H c) (hb : 1 < b) (hc : c < b) (hL : 0 < L) :
    Integrable (termCut Y H b L) Measure.count :=
  weighted_tent_int (h.term_int hb hc) (measurable_of_countable _)
    (measurable_of_countable _) (fun i => by linarith [h.1 i]) hL

theorem SeriesControl.termCut_summable
    (h : SeriesControl Y H c) (hb : 1 < b) (hc : c < b) (hL : 0 < L) :
    Summable (termCut Y H b L) := by
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  exact (integrable_count_iff.mp (h.termCut_int hb hc hL)).of_norm

omit [Countable Ω] in
theorem termCut_zero {i : Ω} (hL : 0 < L) (hy : L ≤ Y i) : termCut Y H b L i = 0 := by
  rw [termCut,tent,max_eq_right (sub_nonpos.mpr ((one_le_div hL).mpr hy)),mul_zero]

omit [Countable Ω] in
theorem termCut_nonneg {i : Ω} (hb : 1 < b) (hL : 0 < L) (hy : 0 ≤ Y i)
    (hh : Y i < L → 0 ≤ H i) : 0 ≤ termCut Y H b L i := by
  rcases lt_or_ge (Y i) L with h | h
  · have hp := (tanh_pos_bound (mul_nonneg (show 0 ≤ b-1/2 by linarith) hy)).1
    have hz : 0 ≤ tent L (Y i) := le_max_right _ _
    have hn := hh h
    unfold termCut eTerm coeff
    positivity
  · exact (termCut_zero hL h).ge

theorem hecke_fejer (hb : 1 < b) (hc : c < b) (h : SeriesControl Y H c) (hL : 0 < L)
    {A : ℝ → ℝ} {D : ℝ} (hA : HasDerivAt A D b)
    (F : ℂ → ℂ) (hf : Differentiable ℂ F)
    (hs : ∀ s : ℂ, ‖F (1-s)‖ = ‖F s‖)
    (hB : ∀ u v : ℝ, ∃ B : ℝ, ∀ s : ℂ, u ≤ s.re → s.re ≤ v → ‖F s‖ ≤ B)
    (he : ∀ s t : ℝ, 1 < s → ‖F (atHeight t s)‖ = exp (rightLog Y H A s t)) :
    (∑' i, termCut Y H b L i) ≤
      D + ∫ x, bulk b x * (1-(1+tanh ((b-1/2)*x))*tent L x) ∂posMeasure := by
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  have ha : 0 ≤ b-1/2 := by linarith
  rw [←integral_as_tsum (h.termCut_int hb hc hL)]
  refine fejer_pos_bound (by linarith : 0 < b) ha hL (h.term_int hb hc)
    (measurable_of_countable _) (measurable_of_countable Y) (fun i => by linarith [h.1 i]) ?_
  intro t
  have ht := hecke_series hb hc h hA F hf hs hB he t
  rw [←integral_as_tsum (h.euler_weight hc ha t)] at ht
  exact ht

end Fermat519.Strip
end

section
namespace Fermat519.Strip
open MeasureTheory Filter Set Real
open scoped Topology
variable {s t : ℝ}

noncomputable def term (s t x : ℝ) := exp (-(s*x)) * (cos (t*x)-1) / x

private theorem elementary_cos (t x : ℝ) (hx : 0 < x) :
    |cos (t*x)-1| ≤ |t| * x := by
  have ht : 1 - cos (t*x) ≤ (t*x)^2/2 := by
    rw [←show 2*(t*x/2)=t*x by ring,Real.cos_two_mul']
    nlinarith [Real.sin_sq_le_sq (x:=t*x/2),Real.sin_sq_add_cos_sq (t*x/2)]
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),
    show |t| *x=|t*x| by rw [abs_mul,abs_of_pos hx]]
  rcases le_or_gt |t*x| 2 with hl|hl
  · nlinarith [sq_abs (t*x),abs_nonneg (t*x)]
  · linarith [Real.neg_one_le_cos (t*x)]

theorem term_int (hs : 0 < s) (t : ℝ) : IntegrableOn (term s t) (Ioi 0) := by
  have h : Integrable (fun x : ℝ => exp (-s*x)) (volume.restrict (Ioi (0:ℝ))) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine (h.mul_const |t|).mono' (Measurable.aestronglyMeasurable (by unfold term;fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  rw [term,Real.norm_eq_abs,abs_div,abs_mul,Real.abs_exp,abs_of_pos hx,
    div_le_iff₀ hx,mul_assoc,neg_mul]
  exact mul_le_mul_of_nonneg_left (elementary_cos t x hx) (exp_pos _).le

theorem sine_laplace (hs : 0 < s) (t : ℝ) :
    (∫ x in Ioi (0:ℝ), -exp (-(s*x)) * sin (t*x)) = -t/(s^2+t^2) := by
  let z := atHeight t (-s)
  have hz : z.re < 0 := by rw [show z = _ from rfl,atHeight_re];linarith
  have hi := integral_im (integrableOn_exp_mul_complex_Ioi hz 0).integrable
  rw [integral_exp_mul_complex_Ioi hz] at hi
  have he (x : ℝ) : -exp (-(s*x))*sin (t*x) = -(Complex.exp (z*x)).im := by
    simp only [z,Complex.exp_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,atHeight_re,atHeight_im,mul_zero,zero_add,sub_zero,neg_mul]
  simp_rw [he,integral_neg]
  change -(∫ x in Ioi (0:ℝ), RCLike.im (Complex.exp (z*x))) = _
  rw [hi]
  change -(-Complex.exp (z*↑(0:ℝ))/z).im = _
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,Complex.div_im,
    Complex.neg_im,Complex.one_im,Complex.neg_re,Complex.one_re,Complex.normSq_apply,
    z,atHeight_im,atHeight_re]
  ring

theorem term_deriv (hs : 0 < s) (t : ℝ) :
    HasDerivAt (fun y => ∫ x in Ioi (0:ℝ), term s y x) (-t/(s^2+t^2)) t := by
  rw [←sine_laplace hs t]
  have h : Integrable (fun x : ℝ => exp (-s*x)) (volume.restrict (Ioi (0:ℝ))) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=term s) (F':=fun y x => -exp (-(s*x)) * sin (y*x)) (s:=univ) univ_mem
    (.of_forall fun y => Measurable.aestronglyMeasurable (by unfold term; fun_prop))
    (term_int hs t) (Measurable.aestronglyMeasurable (by fun_prop)) ?_ h ?_).2
  · exact .of_forall fun x y _ => by
      rw [Real.norm_eq_abs,abs_mul,abs_neg,Real.abs_exp,neg_mul]
      exact mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    intro y _
    have hd := (((((hasDerivAt_id' y).mul_const x).cos).sub_const 1).const_mul
      (exp (-(s*x)))).div_const x
    convert hd using 1
    · rfl
    · field_simp

theorem term_value (hs : 0 < s) (t : ℝ) :
    exp (∫ x in Ioi (0:ℝ), term s t x) = s / ‖atHeight t s‖ := by
  let f := fun y => (∫ x in Ioi (0:ℝ), term s y x) + log (s^2+y^2)/2
  have h (y : ℝ) : HasDerivAt f 0 y := by
    have hd := ((((hasDerivAt_id' y).pow 2).const_add (s^2)).log (show s^2+y^2 ≠ 0 by positivity)).div_const 2
    convert (term_deriv hs y).add hd using 1
    · norm_num [Pi.pow_apply]
      ring
  have he := is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt) (fun y => (h y).deriv) t 0
  have hN : ‖atHeight t s‖^2 = s^2+t^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,
    atHeight_re,atHeight_im]
    ring
  have h0 : 0 < ‖atHeight t s‖ := by nlinarith [norm_nonneg (atHeight t s),sq_pos_of_pos hs,sq_nonneg t]
  have ht : (∫ x in Ioi (0:ℝ), term s 0 x) = 0 := by simp [term]
  unfold f at he
  rw [ht,zero_pow (by decide : 2 ≠ 0),add_zero,zero_add,←hN,log_pow,log_pow] at he
  norm_num at he
  rw [show (∫ x in Ioi (0:ℝ), term s t x) = log s - log ‖atHeight t s‖ by linarith,
    exp_sub,exp_log hs,exp_log h0]

end Fermat519.Strip
end

section
namespace Fermat519.Strip
open MeasureTheory Filter Set Real
open scoped Topology
variable {s d : ℝ}

noncomputable def gTerm (s d t x : ℝ) := term s t x / (1-exp (-(d*x)))

noncomputable def gLog (s d t : ℝ) := ∫ x in Ioi (0:ℝ), gTerm s d t x

private theorem gTerm_eq (s d t x : ℝ) :
    gTerm s d t x = exp (-(s*x)) * (1/(1-exp (-(d*x)))) / x * (cos (t*x)-1) := by
  unfold gTerm term
  ring

theorem gTerm_int (hs : 0 < s) (hd : 1 ≤ d) (t : ℝ) :
    IntegrableOn (gTerm s d t) (Ioi 0) := by
  have hm := arch_moment (half_pos hs) (half_lt_self hs)
  have ha := (hm.arch_adm t).base.norm
  apply ha.mono'
  · exact Measurable.aestronglyMeasurable (by unfold gTerm term; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  have h0 : 0 < 1-exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h1 : 0 < 1-exp (-(2*x)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h2 : 1-exp (-x) ≤ 1-exp (-(d*x)) :=
    sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left hx.le hd))) _
  have h3 : 1/(1-exp (-(d*x))) ≤ archKernel x := by
    rw [archKernel]
    exact (show 1/(1-exp (-(d*x))) ≤ 9/(1-exp (-x)) by gcongr; norm_num).trans
      (le_add_of_nonneg_left (by positivity))
  have h4 := h0.trans_le h2
  have h5 := archKernel_pos hx
  simp only [gTerm_eq,Real.norm_eq_abs,abs_mul,archWeight,id_eq,abs_div,abs_of_pos hx,
    abs_of_pos h5,Real.abs_exp,abs_of_pos h4,abs_one]
  gcongr

theorem gTerm_shift (s d t x : ℝ) (n : ℕ) :
    gTerm (s+n*d) d t x = gTerm s d t x * exp (-(d*x))^n := by
  unfold gTerm term
  rw [add_mul,neg_add,exp_add,←exp_nat_mul,show -(↑n*d*x)=(↑n:ℝ)*-(d*x) by ring]
  ring

theorem gLog_tendsto (hs : 0 < s) (hd : 1 ≤ d) (t : ℝ) :
    Tendsto (fun n : ℕ => gLog (s+n*d) d t) atTop (𝓝 0) := by
  have h1 (n : ℕ) : IntegrableOn (gTerm (s+n*d) d t) (Ioi 0) :=
    gTerm_int (by have : 0 < d := by linarith
                  positivity) hd t
  have hm : Integrable (gTerm s d t) (volume.restrict (Ioi (0:ℝ))) := gTerm_int hs hd t
  have h2 (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : exp (-(d*x)) < 1 :=
    exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by linarith) hx))
  have h := tendsto_integral_of_dominated_convergence
    (F:=fun n : ℕ => gTerm (s+n*d) d t) (f:=fun _ => 0)
    _ (fun n => (h1 n).aestronglyMeasurable) hm.norm
  have hh := h (by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [gTerm_shift,norm_mul,norm_pow,Real.norm_eq_abs (exp _),Real.abs_exp]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (exp_pos _).le (h2 x hx).le))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp_rw [gTerm_shift]
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (exp_pos _).le (h2 x hx)).const_mul (gTerm s d t x))
  simpa only [gLog,integral_zero] using hh

theorem gLog_step (hs : 0 < s) (hd : 1 ≤ d) (t : ℝ) :
    exp (gLog s d t - gLog (s+d) d t) = s/‖atHeight t s‖ := by
  rw [gLog,gLog,←integral_sub (gTerm_int hs hd t) (gTerm_int (by linarith : 0 < s+d) hd t),
    ←term_value hs t]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  have hh : 0 < 1-exp (-(d*x)) := sub_pos.mpr <| exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (mul_pos (by linarith) hx))
  simp only [gTerm,term,add_mul,neg_add,exp_add]
  rw [←sub_div,div_eq_iff hh.ne']
  ring

end Fermat519.Strip
end

section
namespace Fermat519.Strip
open MeasureTheory Filter Set Real
open scoped Topology
variable {s d : ℝ}

theorem exp_gamma_ratio (hs : 0 < s) (hd : 1 ≤ d) (t : ℝ) (n : ℕ) :
    exp (gLog s d t - gLog (s+n*d) d t) =
      ∏ j ∈ Finset.range n, (s+(j:ℝ)*d)/‖atHeight t (s+(j:ℝ)*d)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : 0 < d := by linarith
    rw [Finset.prod_range_succ,←ih,←gLog_step (by positivity : 0 < s+n*d) hd t,
      ←exp_add,sub_add_sub_cancel, Nat.cast_succ,add_mul,one_mul,add_assoc]

private theorem shift_ratio (hs : 0 < s) (hd : 1 ≤ d) (t : ℝ) (j : ℕ) :
    (s+(j:ℝ)*d)/‖atHeight t (s+(j:ℝ)*d)‖ =
      ‖(↑(s/d):ℂ)+j‖/‖atHeight (t/d) (s/d)+j‖ := by
  have hd' : 0 < d := by linarith
  have he : atHeight (t/d) (s/d)+j = atHeight t (s+(j:ℝ)*d)/(d:ℂ) := by
    simp only [atHeight,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast]
    field_simp [Complex.ofReal_ne_zero.mpr hd'.ne']
    ring
  have ho : (↑(s/d):ℂ)+j = ↑((s+(j:ℝ)*d)/d) := by
    rw [add_div,mul_div_cancel_right₀ _ hd'.ne',Complex.ofReal_add,Complex.ofReal_natCast]
  rw [he,ho,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hd',abs_of_pos (by positivity),div_div_div_cancel_right₀ hd'.ne']

theorem seq_identity (hs : 0 < s) (hd : 1 ≤ d) (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ‖Complex.GammaSeq (atHeight (t/d) (s/d)) n‖ =
      ‖Complex.GammaSeq ↑(s/d) n‖ * exp (gLog s d t - gLog (s+(↑n+1)*d) d t) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have he := exp_gamma_ratio hs hd t (n+1)
  rw [Nat.cast_succ] at he
  simp_rw [shift_ratio hs hd t] at he
  rw [Finset.prod_div_distrib] at he
  rw [he,Complex.GammaSeq,Complex.GammaSeq,norm_div,norm_div,norm_mul,norm_mul,
    norm_prod,norm_prod,←Complex.ofReal_natCast n,Complex.norm_cpow_eq_rpow_re_of_pos hp,
    Complex.norm_cpow_eq_rpow_re_of_pos hp,atHeight_re,Complex.ofReal_re]
  have h0 : ∏ j ∈ Finset.range (n+1), ‖(↑(s/d):ℂ)+j‖ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply norm_ne_zero_iff.mpr
    intro he
    have hh := congrArg Complex.re he
    rw [Complex.add_re,Complex.ofReal_re,Complex.natCast_re,Complex.zero_re] at hh
    have : 0 < d := by linarith
    exact (by positivity : 0 < s/d+(j:ℝ)).ne hh.symm
  rw [←mul_div_assoc,div_mul_cancel₀ _ h0]

theorem gamma_wave (hs : 0 < s) (hd : 1 ≤ d) (t : ℝ) :
    ‖Complex.Gamma (atHeight (t/d) (s/d))‖ =
      ‖Complex.Gamma ↑(s/d)‖ * exp (gLog s d t) := by
  have h := (gLog_tendsto hs hd t).comp (tendsto_add_atTop_nat 1)
  have hh := (Complex.GammaSeq_tendsto_Gamma ↑(s/d)).norm.mul
    ((h.const_sub (gLog s d t)).rexp)
  simp only [Function.comp_def,Nat.cast_add,Nat.cast_one,sub_zero] at hh
  apply tendsto_nhds_unique (Complex.GammaSeq_tendsto_Gamma (atHeight (t/d) (s/d))).norm
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (seq_identity hs hd t hn.ne').symm

theorem gamma_archLog (hs : 0 < s) (t : ℝ) :
    ‖Complex.Gamma (atHeight (t/2) (s/2))‖ * ‖Complex.Gamma (atHeight t s)‖^9 =
      ‖Complex.Gamma ↑(s/2)‖ * ‖Complex.Gamma ↑s‖^9 * exp (archLog s t) := by
  have ha : archLog s t = gLog s 2 t + 9*gLog s 1 t := by
    rw [archLog,gLog,gLog,←integral_const_mul,←integral_add
      (gTerm_int hs (by norm_num : (1:ℝ) ≤ 2) t) ((gTerm_int hs le_rfl t).const_mul _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [archWeight,archKernel,gTerm,term,one_mul]
    ring
  have he := gamma_wave hs le_rfl t
  simp only [div_one] at he
  rw [gamma_wave hs (by norm_num : (1:ℝ) ≤ 2) t,he,ha,exp_add,
    show (9:ℝ)=(↑(9:ℕ):ℝ) by norm_num,exp_nat_mul]
  ring

end Fermat519.Strip
end
