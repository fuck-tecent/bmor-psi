import Mathlib
import Conjectures.Tfc.Tf055.PackShellKernel
import Conjectures.Tfc.Tf055.Prior45Tangent

-- Conjectures.Tfc.Tf055.EntropyHessianPure
section UnitConjecturesTfcTf055EntropyHessianPure
-- The two-sided logarithmic comparison follows Goldbach Proofs Tf045.HessianPure.
open Real Filter Set Topology
namespace TF55

theorem weightedLog {L K H D Q M E Y t Z P : ℝ} {B S : ℝ → ℝ}
    (hl : 0 < L) (hk : K ≤ 0) (hh : 0 ≤ H)
    (h0 : B 0 = 1) (h1 : HasDerivAt B D 0)
    (h2 : Tendsto (fun s => (B s+B (-s)-2*B 0)/s^2) (𝓝[≠] 0) (𝓝 Q))
    (hs : Tendsto (fun s => (S s+S (-s)-2*Z)/s^2) (𝓝[≠] 0) (𝓝 P))
    (hg : ∀ s, 0 < B s ∧ M+2*s*Y+s^2*E-t*(S s-Z)-(1+s^2*H)*M ≤
      (1+s^2*H)*(L*log (B s)+K*log (1+s^2*H))) :
    2*(E-H*M)-t*P ≤ L*(Q-D^2)+2*K*H := by
  have ht : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : Tendsto (fun s => 1+s^2*H) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (((ht.pow 2).mul_const H).const_add 1)
  have hd : Tendsto (fun s => (B s-1)/s) (𝓝[≠] 0) (𝓝 D) := by
    simpa only [zero_add,h0,smul_eq_mul,div_eq_inv_mul] using h1.tendsto_slope_zero
  have hd' : Tendsto (fun s => (B (-s)-1)/s) (𝓝[≠] 0) (𝓝 (-D)) := by
    have hn : HasDerivAt (fun s : ℝ => -s) (-1) 0 := (hasDerivAt_id' (0:ℝ)).neg
    have hn' : HasDerivAt B D (-0) := by simpa using h1
    simpa only [Function.comp_apply,zero_add,neg_zero,h0,mul_neg_one,smul_eq_mul,
      div_eq_inv_mul] using (hn'.comp 0 hn).tendsto_slope_zero
  rw [h0] at h2
  have lim := ((ha.mul (h2.add (hd.mul hd'))).const_mul L).add_const (2*K*H)
  rw [one_mul,mul_neg,← sq,← sub_eq_add_neg] at lim
  apply le_of_tendsto_of_tendsto ((hs.const_mul t).const_sub (2*(E-H*M))) lim
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have hs0 : s ≠ 0 := hs'
  obtain ⟨hb,hb'⟩ := hg s
  obtain ⟨hc,hc'⟩ := hg (-s)
  rw [neg_sq] at hc'
  have hA : 0 < 1+s^2*H := by positivity
  have hlog := log_le_sub_one_of_pos (mul_pos hb hc)
  rw [log_mul hb.ne' hc.ne'] at hlog
  have hj := mul_le_mul_of_nonneg_left hlog hA.le
  have hj' := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hA)) hA.le
  rw [log_inv,mul_sub,mul_inv_cancel₀ hA.ne'] at hj'
  have ht2 : 0 < s^2 := sq_pos_of_ne_zero hs0
  change 2*(E-H*M)-t*((S s+S (-s)-2*Z)/s^2) ≤
    L*((1+s^2*H)*((B s+B (-s)-2*1)/s^2+(B s-1)/s*((B (-s)-1)/s)))+2*K*H
  rw [div_mul_div_comm,← sq,← add_div,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
    sub_le_iff_le_add,add_right_comm,←add_div,←sub_le_iff_le_add,le_div_iff₀ ht2]
  linarith only [hb',hc',mul_le_mul_of_nonneg_left hj hl.le,mul_le_mul_of_nonpos_left hj' hk]

end TF55
end UnitConjecturesTfcTf055EntropyHessianPure

-- Conjectures.Tfc.Tf055.EntropyTaylor
section UnitConjecturesTfcTf055EntropyTaylor
open MeasureTheory Set Filter Topology TfcTf000 Tf051Proof
namespace TF55

private theorem entLimit :
    Tendsto (fun x : ℝ => (ent (1+x)-x)/x^2) (𝓝[≠] 0) (𝓝 (3/2)) := by
  let g := fun x : ℝ => 2*((1+x)*Real.log (1+x))+x
  have plus (x : ℝ) : HasDerivAt (fun y : ℝ => 1+y) 1 x :=
    (hasDerivAt_id' x).const_add 1
  have dg : HasDerivAt g 3 0 := by
    have h := (((plus 0).mul ((plus 0).log (by norm_num))).const_mul 2).add (hasDerivAt_id' 0)
    norm_num at h
    exact h
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := g) (g' := fun x => 2*x)
  · exact .of_forall fun x => by
      have he := entDeriv (1+x)
      have hr : (fun y => ent |y|) = ent := by
        funext y
        simp only [ent,sq_abs,Real.log_abs]
      rw [hr] at he
      have h := (he.comp x (plus x)).sub (hasDerivAt_id' x)
      rw [mul_one, show 2*((1+x)*Real.log (1+x))+(1+x)-1=g x by unfold g; ring] at h
      exact h
  · exact Eventually.of_forall fun x => by simpa using hasDerivAt_pow 2 x
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero two_ne_zero (show x ≠ 0 from hx)
  · have h : ContinuousAt (fun x => ent (1+x)-x) 0 :=
      (ent_cont.comp (continuous_const.add continuous_id) |>.sub continuous_id).continuousAt
    simpa [ent] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · have h : ContinuousAt (fun x : ℝ => x^2) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · have h0 : g 0 = 0 := by simp [g]
    have h := dg.tendsto_slope_zero.div_const (2 : ℝ)
    simp only [zero_add,h0,sub_zero,smul_eq_mul] at h
    exact h.congr' (Eventually.of_forall fun x => by simp only [div_eq_mul_inv,mul_inv_rev]; ring)

theorem entScale (x y : ℝ) : ent (x*y) = x^2*ent y + (x*y)^2*Real.log x := by
  by_cases hx : x = 0
  · simp [hx,ent]
  by_cases hy : y = 0
  · simp [hy,ent]
  rw [ent,ent,Real.log_mul hx hy]
  ring

theorem entTaylor :
    ∃ (R : ℝ → ℝ) (K : ℝ), Continuous R ∧ R 0 = 3/2 ∧ 0 ≤ K ∧
      (∀ x, ent (1+x) = x + R x*x^2) ∧
      ∀ x, |R x| ≤ K + 4*max (Real.log x) 0 := by
  let R := fun x : ℝ => if x = 0 then (3:ℝ)/2 else (ent (1+x)-x)/x^2
  have r0 : R 0 = 3/2 := ite_eq_left rfl
  have hc : Continuous R := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst x
      rw [continuousAt_iff_punctured_nhds,r0]
      exact entLimit.congr' (eventually_mem_nhdsWithin.mono fun y hy =>
        (ite_eq_right (show y ≠ 0 from hy)).symm)
    · have ht : Continuous (fun y => ent (1+y)-y) :=
        (ent_cont.comp (continuous_const.add continuous_id)).sub continuous_id
      exact (ht.continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx)).congr
        ((eventually_ne_nhds hx).mono fun y hy => (ite_eq_right hy).symm)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    ent_cont.continuousOn
  refine ⟨R,|C|+|B|+1,hc,r0,by positivity,?_,?_⟩
  · intro x
    by_cases hx : x = 0
    · simp [hx,ent]
    simp only [R,ite_eq_right hx,div_mul_cancel₀ _ (pow_ne_zero 2 hx)]
    ring
  intro x
  by_cases hx : |x| ≤ 1
  · have h := hC x (abs_le.mp hx)
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self C,abs_nonneg B,le_max_right (Real.log x) 0]
  have hx' := lt_of_not_ge hx
  have hx0 := abs_pos.mp (zero_lt_one.trans hx')
  have hx1 : |x⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ hx'.le
  have hs := hB (1+x⁻¹) (by constructor <;> linarith [abs_le.mp hx1 |>.1,abs_le.mp hx1 |>.2])
  rw [Real.norm_eq_abs] at hs
  have hlog : 0 ≤ Real.log x := by rw [← Real.log_abs x]; exact Real.log_nonneg hx'.le
  have he : R x = ent (1+x⁻¹)+(1+x⁻¹)^2*Real.log x-x⁻¹ := by
    have hr := entScale x (1+x⁻¹)
    rw [show x*(1+x⁻¹)=1+x by field_simp; ring] at hr
    rw [show R x = _ from ite_eq_right hx0,hr]
    field_simp
    ring
  rw [he,max_eq_left hlog]
  have hp : (1+x⁻¹)^2 ≤ 4 := by nlinarith [abs_le.mp hx1 |>.1,abs_le.mp hx1 |>.2]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_of_nonneg (sq_nonneg (1+x⁻¹)),abs_of_nonneg hlog]
  linarith [mul_le_mul_of_nonneg_right hp hlog,le_abs_self B,abs_nonneg C]

end TF55
end UnitConjecturesTfcTf055EntropyTaylor

-- Conjectures.Tfc.Tf055.EntropySecond
section UnitConjecturesTfcTf055EntropySecond
open MeasureTheory Set Filter Topology TfcTf000 Tf051Proof
open Dot042 (Domain perturb)
namespace TF55

variable {N : ℕ} {m A K : ℝ} {f h : Profile N}

theorem logSquareInt (hu : m < 2) (hf : Domain m f) (hh : Domain m h)
    (hp : ∀ᵐ x ∂volume, 0 < f x) (hb : ∀ᵐ x ∂volume, f x ≤ A)
    (hi : Integrable (fun x => f x^(m-2)*h x^2) volume) :
    Integrable (fun x => Real.log (f x)*h x^2) volume := by
  have ht : Integrable (fun x => h x^2) volume := hh.l2.integrable_sq
  have hd := sub_pos.mpr hu
  refine ((ht.const_mul |A|).add (hi.div_const (2-m))).mono'
    ((hf.l2.aemeasurable.log.mul (hh.l2.aemeasurable.pow_const 2)).aestronglyMeasurable) ?_
  filter_upwards [hp,hb] with x hx ex
  simp only [Pi.add_apply, Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (h x))]
  have hl := Real.log_le_rpow_div (inv_nonneg.mpr hx.le) hd
  rw [Real.log_inv,Real.inv_rpow hx.le,←Real.rpow_neg hx.le,
    show -(2-m)=m-2 by ring] at hl
  have hz : |Real.log (f x)| ≤ |A|+(f x)^(m-2)/(2-m) := by
    rw [abs_le]
    constructor <;> linarith [Real.log_le_sub_one_of_pos hx,le_abs_self A,abs_nonneg A,
      div_pos (Real.rpow_pos_of_pos hx (m-2)) hd]
  exact (mul_le_mul_of_nonneg_right hz (sq_nonneg (h x))).trans_eq (by ring)

private theorem logRatio {s y z : ℝ} (hz : 0 < z) :
    max (Real.log (s*y/z)) 0 ≤ |s|+|Real.log y|+|Real.log z| := by
  by_cases hs : s = 0
  · simp only [hs,zero_mul,zero_div,Real.log_zero,max_self]
    positivity
  by_cases hy : y = 0
  · simp only [hy,mul_zero,zero_div,Real.log_zero,max_self]
    positivity
  rw [Real.log_div (mul_ne_zero hs hy) hz.ne',Real.log_mul hs hy]
  apply max_le _ (by positivity)
  have ha := Real.log_le_sub_one_of_pos (abs_pos.mpr hs)
  rw [Real.log_abs] at ha
  linarith only [ha,le_abs_self (Real.log y),neg_le_abs (Real.log z)]

private theorem taylorIntegral {R : ℝ → ℝ}
    (hf : Domain m f) (hh : Domain m h) (hp : ∀ᵐ x ∂volume, 0 < f x)
    (he : Integrable (fun x => ent (h x)) volume)
    (hi : Integrable (fun x => Real.log (f x)*h x^2) volume)
    (hc : Continuous R) (hr : ∀ x, |R x| ≤ K + 4*max (Real.log x) 0) :
    let F := fun s x => R (s*h x/f x)*h x^2
    (∀ s, Integrable (F s) volume) ∧
    Tendsto (fun s => ∫ x, F s x) (𝓝 (0:ℝ)) (𝓝 (R 0*massL2 h)) := by
  intro F
  let b := fun M x => (K+4*M)*h x^2+4*|ent (h x)|+4*|Real.log (f x)*h x^2|
  have hm (s : ℝ) : AEStronglyMeasurable (F s) volume :=
    ((hc.measurable.comp_aemeasurable ((aemeasurable_const.mul hh.l2.aemeasurable).div
      hf.l2.aemeasurable)).mul (hh.l2.aemeasurable.pow_const 2)).aestronglyMeasurable
  have hbi (M : ℝ) : Integrable (b M) volume :=
    ((hh.l2.integrable_sq.const_mul (K+4*M)).add (he.abs.const_mul 4)).add (hi.abs.const_mul 4)
  have hbound (M s : ℝ) (hs : |s| ≤ M) : ∀ᵐ x ∂volume, ‖F s x‖ ≤ b M x := by
    filter_upwards [hp] with x hx
    simp only [F,b,ent,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (h x))]
    have hl : |R (s*h x/f x)| ≤ K+4*(M+|Real.log (h x)|+|Real.log (f x)|) := by
      linarith only [hr (s*h x/f x),logRatio (s:=s) (y:=h x) hx,hs]
    exact (mul_le_mul_of_nonneg_right hl (sq_nonneg (h x))).trans_eq (by ring)
  refine ⟨fun s => (hbi |s|).mono' (hm s) (hbound _ _ le_rfl),?_⟩
  have ht : ∀ᵐ x ∂volume, Tendsto (fun s => F s x) (𝓝 (0:ℝ)) (𝓝 (R 0*h x^2)) := by
    refine .of_forall fun x => ?_
    have ht' : Continuous (fun s => F s x) := by unfold F; fun_prop
    simpa only [F,zero_mul,zero_div] using (ht'.tendsto 0)
  have hdom : ∀ᶠ s in 𝓝 (0:ℝ), ∀ᵐ x ∂volume, ‖F s x‖ ≤ b 1 x := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one] with s hs
    exact hbound 1 s (abs_le.mpr hs)
  have lim := tendsto_integral_filter_of_dominated_convergence (b 1) (.of_forall hm)
    hdom (hbi 1) ht
  simpa only [massL2,lebesgue,sq_abs,integral_const_mul] using lim

private theorem entPoint {R : ℝ → ℝ} (he : ∀ x, ent (1+x) = x + R x*x^2)
    {x : ℝ} (hx : 0 < x) (y s : ℝ) :
    ent |x+s*y| = ent x + s*(2*(x*Real.log x*y)+x*y) +
      s^2*(Real.log x*y^2+R (s*y/x)*y^2) := by
  have h := entScale x (1+s*y/x)
  rw [show x*(1+s*y/x)=x+s*y by field_simp, he] at h
  rw [show ent |x+s*y| = ent (x+s*y) by rw [ent,ent,sq_abs,Real.log_abs],h,ent]
  field_simp
  ring

theorem entropyBoth (hm : 1 < m) (hu : m < 2) (hf : Domain m f) (hh : Domain m h)
    (hp : ∀ᵐ x ∂volume, 0 < f x) (hb : ∀ᵐ x ∂volume, f x ≤ A)
    (hi : Integrable (fun x => f x^(m-2)*h x^2) volume)
    (he : Integrable (fun x => ent (h x)) volume) :
    HasDerivAt (fun s => entropy |perturb f h s|)
      (2 * (∫ x, f x*Real.log (f x)*h x) + Dot042.dot f h) 0 ∧
    Integrable (fun x => Real.log (f x)*h x^2) volume ∧
    (∀ s, Integrable (fun x => ent |perturb f h s x|) volume) ∧
    Tendsto (fun s => (entropy |perturb f h s| + entropy |perturb f h (-s)| - 2*entropy f)/s^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (2*(∫ x,Real.log (f x)*h x^2)+3*massL2 h)) := by
  obtain ⟨R,K,hc,hr,_,ht,hk⟩ := entTaylor
  have hl := logSquareInt hu hf hh hp hb hi
  obtain ⟨hFi,hFt⟩ := taylorIntegral hf hh hp he hl hc hk
  have hbf : ∀ᵐ x ∂volume, |f x| ≤ A := by
    filter_upwards [hp,hb] with x hx ex
    rwa [abs_of_pos hx]
  have if' : Integrable (fun x => ent (f x)) volume := by
    apply (entInt hm hu hf hbf).congr
    filter_upwards [hp] with x hx
    rw [abs_of_pos hx]
  let l := fun x => 2*(f x*Real.log (f x)*h x)+f x*h x
  have il : Integrable l volume :=
    ((logProdInt hm hu hf hh hbf).const_mul 2).add (hf.l2.integrable_mul hh.l2)
  let F := fun s x => R (s*h x/f x)*h x^2
  let b := fun s x => ent (f x)+s*l x+s^2*(Real.log (f x)*h x^2+F s x)
  have eb (s : ℝ) : (fun x => ent |perturb f h s x|) =ᵐ[volume] b s := by
    filter_upwards [hp] with x hx
    exact entPoint ht hx (h x) s
  have ib (s : ℝ) : Integrable (b s) volume :=
    (if'.add (il.const_mul s)).add ((hl.add (hFi s)).const_mul (s^2))
  have eq (s : ℝ) : entropy |perturb f h s| =
      entropy f + s*(∫ x,l x)+s^2*((∫ x,Real.log (f x)*h x^2)+(∫ x,F s x)) := by
    change (∫ x, ent |perturb f h s x|) = _
    rw [integral_congr_ae (eb s)]
    unfold b
    have ii : Integrable (fun x => ent (f x)+s*l x) volume := if'.add (il.const_mul s)
    have ij : Integrable (fun x => Real.log (f x)*h x^2+F s x) volume := hl.add (hFi s)
    have ik : Integrable (F s) volume := hFi s
    rw [integral_add ii (ij.const_mul (s^2)),
      integral_add if' (il.const_mul s),integral_const_mul,integral_const_mul,
      integral_add hl ik]
    rfl
  refine ⟨?_,hl,fun s => (ib s).congr (eb s).symm,?_⟩
  · have heq : (∫ x,l x) = 2*(∫ x,f x*Real.log (f x)*h x)+Dot042.dot f h := by
      unfold l
      rw [integral_add ((logProdInt hm hu hf hh hbf).const_mul 2) (show Integrable (fun x => f x*h x) volume from hf.l2.integrable_mul hh.l2),
        integral_const_mul]
      rfl
    rw [←heq,hasDerivAt_iff_tendsto_slope_zero]
    have hzero : Tendsto (fun x : ℝ => x) (𝓝 (0:ℝ)) (𝓝 0) := tendsto_id
    have hlim := (hzero.mul (hFt.const_add (∫ x,Real.log (f x)*h x^2))).const_add (∫ x,l x)
    rw [zero_mul,add_zero] at hlim
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    rw [zero_add,eq s,eq 0]
    simp only [F,smul_eq_mul,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow, add_zero]
    field_simp
    ring
  have hn : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).neg
  have hlim := (hFt.add (hFt.comp hn)).const_add (2*(∫ x,Real.log (f x)*h x^2))
  rw [hr,show 3/2*massL2 h + 3/2*massL2 h = 3*massL2 h by ring] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  rw [eq s,eq (-s)]
  simp only [Function.comp_apply,F]
  field_simp
  ring

theorem entropySecond (hm : 1 < m) (hu : m < 2) (hf : Domain m f) (hh : Domain m h)
    (hp : ∀ᵐ x ∂volume, 0 < f x) (hb : ∀ᵐ x ∂volume, f x ≤ A)
    (hi : Integrable (fun x => f x^(m-2)*h x^2) volume)
    (he : Integrable (fun x => ent (h x)) volume) :
    Integrable (fun x => Real.log (f x)*h x^2) volume ∧
    (∀ s, Integrable (fun x => ent |perturb f h s x|) volume) ∧
    Tendsto (fun s => (entropy |perturb f h s| + entropy |perturb f h (-s)| - 2*entropy f)/s^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (2*(∫ x,Real.log (f x)*h x^2)+3*massL2 h)) := by
  exact (entropyBoth hm hu hf hh hp hb hi he).2

end TF55
end UnitConjecturesTfcTf055EntropySecond

-- Conjectures.Tfc.Tf055.Hessian
section UnitConjecturesTfcTf055Hessian
-- The perturbation and quadratic expansion follow Goldbach Proofs Tf045.Hessian.
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf051Proof
open Dot042 hiding entropy
namespace TF55
variable {N : ℕ} {p t A : ℝ} {f h : Profile N}

theorem hessian (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Domain (2/p) h)
    (hd : dot f h = 0) (hpos : ∀ᵐ x ∂volume, 0 < f x)
    (hb : ∀ᵐ x ∂volume, f x ≤ A)
    (hi : Integrable (fun x => f x^(2/p-2)*h x^2) volume)
    (he : Integrable (fun x => ent (h x)) volume) :
    let m := 2/p
    let L := m*liftA N p t/2
    m*L*(testPair m f h)^2 ≤ (J t f-L+t)*massL2 h +
      L*(m-1)*(∫ x, f x^(m-2)*h x^2) + t*(∫ x,Real.log (f x)*h x^2) - criticalForm h := by
  have hn1 : 1 ≤ N := by omega
  have hp0 := zero_lt_one.trans hp
  have hm : 1 < 2/p := (one_lt_div hp0).mpr hu
  have hm0 := zero_lt_one.trans hm
  have hm' : 2/p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have hl : 0 < liftA N p t :=
    div_pos (add_pos_of_pos_of_nonneg ht (by positivity)) (sub_pos.mpr hm')
  have hk : liftB N p t ≤ 0 := by
    linarith only [coeff N hp t,mul_pos hm0 hl,ht]
  obtain ⟨_,hpr,hS⟩ := entropySecond hm hm' df hh hpos hb hi he
  let B := fun s => localLq (2/p) (perturb f h s)
  have h0 : perturb f h 0 = f := by ext x; simp [perturb,P2Mass.amplitude]
  have hb0 : B 0 = 1 := by unfold B; rw [h0,hf.mass]
  have hd' : HasDerivAt B (2/p*testPair (2/p) f h) 0 :=
    power_variation hm df hh hf.nn
  have h2 : Tendsto (fun s => (B s+B (-s)-2*B 0)/s^2) (𝓝[≠] 0)
      (𝓝 (2/p*(2/p-1)*(∫ x, f x^(2/p-2)*h x^2))) :=
    TF45.secondIntegral hm hm' hpos hi fun s =>
      finite_power_integrable hm0 (df.lm.add (hh.lm.const_mul s))
  have hw := weightedLog (t:=t) (M:=J t f) (E:=criticalForm h) (Y:=mixed f h)
    hl hk (massL2_nonneg h) hb0 hd' h2 hS (by
      intro s
      have ha : massL2 (perturb f h s) = 1+s^2*massL2 h := by
        have hq := massL2_add_amplitude_quadratic df.l2 hh.l2 s
        change massL2 (perturb f h s) = massL2 f + 2*s*dot f h + s^2*massL2 h at hq
        rwa [hf.unit,hd,mul_zero,add_zero] at hq
      have hA : 0 < massL2 (perturb f h s) := by
        rw [ha]
        have := massL2_nonneg h
        positivity
      have hdom : Domain (2/p) (perturb f h s) := df.add (hh.scale s)
      have hB : 0 < B s := by
        have habs : 0 < massL2 |perturb f h s| := by rwa [mass_abs]
        have hr := hdom.abs.raw hp0 (.of_forall fun _ => abs_nonneg _) habs
        simpa only [localLq,absPow,Pi.abs_apply,abs_abs,B] using hr.mass_pos
      have hc := compareAbs hn1 hp hf hdom hA hB (fun _ => hpr s)
      rw [ha,energy_expand hn1 hm0 hm' df hh s] at hc
      refine ⟨hB,?_⟩
      unfold B
      unfold J at hc ⊢
      linarith only [hc])
  dsimp only
  linarith only [hw,congrArg (fun r => r*massL2 h) (coeff N hp t)]

end TF55
end UnitConjecturesTfcTf055Hessian
