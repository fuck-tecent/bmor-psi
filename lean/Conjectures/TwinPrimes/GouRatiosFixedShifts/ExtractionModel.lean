import Conjectures.TwinPrimes.GouRatiosFixedShifts.CosineMellin
import Conjectures.TwinPrimes.GouRatiosFixedShifts.ContourBase

/- Mellin summation adapted from GouRatiosPointwiseContinuation.MellinDirichlet at a072e191a. -/
open scoped Topology
open Complex Set MeasureTheory Filter
namespace GouFixed
noncomputable section

theorem invert_dirichlet {a:ℕ→ℂ} {x σ:ℝ} (hx:0<x)
    (ha:LSeriesSummable a (σ:ℂ)) (f : ℝ → ℂ) (hc : Continuous f)
    (hf : MellinConvergent f σ) (hM : VerticalIntegrable (mellin f) σ)
    (hm : Continuous (fun y:ℝ => mellin f ((σ:ℂ)+(y:ℂ)*I))) :
    ((1/(2*Real.pi):ℝ):ℂ)*(∫y:ℝ,(x:ℂ)^((σ:ℂ)+(y:ℂ)*I)*LSeries a ((σ:ℂ)+(y:ℂ)*I)*mellin f ((σ:ℂ)+(y:ℂ)*I))=
      ∑'n:ℕ,if n=0 then 0 else a n*f ((n:ℝ)/x) := by
  let G:ℕ→ℝ→ℂ:=fun n y=>LSeries.term a ((σ:ℂ)+(y:ℂ)*I) n*(x:ℂ)^((σ:ℂ)+(y:ℂ)*I)*mellin f ((σ:ℂ)+(y:ℂ)*I)
  have hGc (n:ℕ):Continuous (G n):=by
    by_cases hn:n=0
    · simp only [G,hn,LSeries.term_zero,zero_mul]; exact continuous_const
    · have hterm:Continuous (fun y:ℝ=>LSeries.term a ((σ:ℂ)+(y:ℂ)*I) n):=by
        simp only [LSeries.term_of_ne_zero hn,div_eq_mul_inv,← Complex.cpow_neg]
        exact continuous_const.mul (((differentiable_id.const_cpow (Or.inl (by exact_mod_cast hn))).continuous).comp (by fun_prop))
      have hxp:Continuous (fun y:ℝ=>(x:ℂ)^((σ:ℂ)+(y:ℂ)*I)):=
        ((differentiable_id.const_cpow (Or.inl (by exact_mod_cast hx.ne'))).continuous).comp (by fun_prop)
      exact (hterm.mul hxp).mul hm
  have hGn (n:ℕ) (y:ℝ):‖G n y‖ ≤ (x^σ*‖LSeries.term a (σ:ℂ) n‖)*‖ mellin f ((σ:ℂ)+(y:ℂ)*I)‖:=by
    dsimp [G]
    rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have ht:‖LSeries.term a ((σ:ℂ)+(y:ℂ)*I) n‖=‖LSeries.term a (σ:ℂ) n‖:=by
      rw [LSeries.norm_term_eq,LSeries.norm_term_eq]
      simp
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
    calc
      _ ≤ (‖LSeries.term a (σ:ℂ) n‖*x^σ)*‖ mellin f ((σ:ℂ)+(y:ℂ)*I)‖ := by gcongr; exact ht.le
      _ = _ := by ring
  have hGi (n:ℕ):Integrable (G n):=
    (hM.norm.const_mul (x^σ*‖LSeries.term a (σ:ℂ) n‖)).mono' (hGc n).aestronglyMeasurable (Eventually.of_forall (hGn n))
  have hsum:Summable (fun n:ℕ=>∫y:ℝ,‖G n y‖):=by
    have hb:Summable (fun n:ℕ=>(x^σ*(∫y:ℝ,‖ mellin f ((σ:ℂ)+(y:ℂ)*I)‖))*‖LSeries.term a (σ:ℂ) n‖):=
      ha.norm.mul_left _
    apply hb.of_nonneg_of_le (fun n=>integral_nonneg fun y=>norm_nonneg _) (fun n=>?_)
    have hh:=integral_mono (hGi n).norm (hM.norm.const_mul (x^σ*‖LSeries.term a (σ:ℂ) n‖)) (hGn n)
    rw [integral_const_mul] at hh
    convert hh using 1
    ring
  have he (y:ℝ):∑'n:ℕ,G n y=(x:ℂ)^((σ:ℂ)+(y:ℂ)*I)*LSeries a ((σ:ℂ)+(y:ℂ)*I)*mellin f ((σ:ℂ)+(y:ℂ)*I):=by
    have hh:=(((ha.of_re_le_re (by simp : (σ:ℂ).re ≤ ((σ:ℂ)+(y:ℂ)*I).re)).hasSum).mul_right ((x:ℂ)^((σ:ℂ)+(y:ℂ)*I))).mul_right ( mellin f ((σ:ℂ)+(y:ℂ)*I))
    rw [hh.tsum_eq]
    unfold LSeries
    ring
  have hi:(∫y:ℝ,(x:ℂ)^((σ:ℂ)+(y:ℂ)*I)*LSeries a ((σ:ℂ)+(y:ℂ)*I)*mellin f ((σ:ℂ)+(y:ℂ)*I))=
      ∑'n:ℕ,∫y:ℝ,G n y:=by
    simp_rw [← he]
    exact (integral_tsum_of_summable_integral_norm hGi hsum).symm
  rw [hi,← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn:n=0
  · simp [G,hn]
  · rw [ite_eq_right hn]
    have hnR:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
    have hinv:=mellinInv_mellin_eq σ f (div_pos hnR hx) hf hM (hc.continuousAt)
    unfold mellinInv at hinv
    simp only [Complex.real_smul,smul_eq_mul] at hinv
    have hg:(∫y:ℝ,G n y)=a n*(∫y:ℝ,(Complex.ofReal ((n:ℝ)/x))^(-((σ:ℂ)+(y:ℂ)*I))*mellin f ((σ:ℂ)+(y:ℂ)*I)):=by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun y=>by
        dsimp [G]
        rw [LSeries.term_of_ne_zero hn,Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg hnR.le hx.le,
          Complex.ofReal_natCast,Complex.cpow_neg,Complex.cpow_neg]
        simp only [div_eq_mul_inv,inv_inv]
        ring
    rw [hg,← mul_assoc,mul_comm _ (a n),mul_assoc,hinv]

def seriesCoeff (h : ℕ) : ℂ :=
  if 0<h ∧ Even h then ((2:ℝ) * (∏' p:ℕ, if p.Prime ∧ 2<p then 1-1/((p:ℝ)-1)^2 else 1) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2<p), ((p:ℝ)-1)/((p:ℝ)-2) : ℝ)
  else 0

theorem coeff_LSeries {z : ℂ} (hz : 1<z.re) : LSeriesHasSum seriesCoeff z (Model.D z) := by
  refine (Model.D_hasSum hz).congr_fun ?_
  intro n
  by_cases hn : n=0
  · subst n
    simp
  · rw [LSeries.term_of_ne_zero hn, seriesCoeff, div_eq_mul_inv, ← Complex.cpow_neg]
    split_ifs <;> simp

theorem model_shift {H : ℂ → ℂ} (hH : ∀ z : ℂ, 0<z.re → AnalyticAt ℂ H z) (hzero : H 1=0)
    {a b C A : ℝ} (ha : 0<a) (ha1 : a<1) (hb : 1<b) (hC : 0≤C)
    (hl : VerticalIntegrable (fun z => Model.D z*H z) a)
    (hr : VerticalIntegrable (fun z => Model.D z*H z) b)
    (hd : ∀ x ∈ Icc a b, ∀ y : ℝ, A ≤ |y| →
        ‖Model.D ((x:ℂ)+y*I) * H ((x:ℂ)+y*I)‖ ≤ C/(1+y^2)) :
    (∫ y : ℝ, Model.D ((a:ℂ)+y*I) * H ((a:ℂ)+y*I)) =
      ∫ y : ℝ, Model.D ((b:ℂ)+y*I) * H ((b:ℂ)+y*I) := by
  let reg (z : ℂ) := riemannZeta₁ z * Model.FP z * dslope H 1 z
  have han {z : ℂ} (hz : 0<z.re) : AnalyticAt ℂ reg z :=
    (((differentiable_riemannZeta₁.analyticAt z).mul (Model.FP_analytic hz)).mul ((hH z hz).dslope 1))
  have h := GouContourBase.vertical_integral_eq_of_simplePole (f:=fun z => Model.D z*H z)
    (g:=reg) (p:=1) (r:=0) (by simpa using ha1) (by simpa using hb) hC
    (fun z hz => (han (ha.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz _ _ => (han (ha.trans hz)).differentiableAt) ?_ hl hr hd
  · simpa using h.symm
  · intro z _ _ hz
    simp only [zero_div,add_zero,reg,Model.D,dslope_of_ne _ hz,slope_def_field,hzero,sub_zero]
    have hzeta : riemannZeta₁ z = (z-1)*riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz), one_mul]
    rw [hzeta]
    field_simp

theorem model_line_eval {x a : ℝ} (hx : 0<x) (ha : 0<a) (ha1 : a<1)
    {φ : ℝ → ℂ} (hc : Continuous φ) (hf : MellinConvergent φ 2)
    (hV : VerticalIntegrable (mellin φ) 2)
    (hH : ∀ z : ℂ, 0<z.re → AnalyticAt ℂ (mellin φ) z) (hzero : mellin φ 1=0)
    (hl : VerticalIntegrable (fun z => Model.D z*((x:ℂ)^z*mellin φ z)) a)
    (hr : VerticalIntegrable (fun z => Model.D z*((x:ℂ)^z*mellin φ z)) 2)
    {C A : ℝ} (hC : 0≤C)
    (hd : ∀ σ ∈ Icc a 2, ∀ y : ℝ, A≤|y| →
      let z := (σ:ℂ)+(y:ℂ)*I
      ‖Model.D z*((x:ℂ)^z*mellin φ z)‖ ≤ C/(1+y^2)) :
    (1/(2*Real.pi):ℝ) • (∫ y : ℝ, let z := (a:ℂ)+(y:ℂ)*I
      Model.D z*((x:ℂ)^z*mellin φ z)) =
      ∑' n : ℕ, if n=0 then 0 else seriesCoeff n * φ ((n:ℝ)/x) := by
  let H (z:ℂ) := (x:ℂ)^z*mellin φ z
  have hpow : Differentiable ℂ (fun z:ℂ => (x:ℂ)^z) := differentiable_id.const_cpow (.inl (by exact_mod_cast hx.ne'))
  have Hreg (z : ℂ) (hz : 0<z.re) : AnalyticAt ℂ H z := (hpow.analyticAt z).mul (hH z hz)
  have hm : Continuous (fun y:ℝ => mellin φ ((2:ℂ)+(y:ℂ)*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hH _ (by simp)).continuousAt.comp (f:=fun t:ℝ => (2:ℂ)+(t:ℂ)*I) (by fun_prop)
  have hi := invert_dirichlet hx (coeff_LSeries (z:=2) (by norm_num)).LSeriesSummable φ hc hf hV hm
  change _ • (∫ y : ℝ, Model.D _ * H _) = _
  rw [model_shift Hreg (by simp [H,hzero]) ha ha1 (by norm_num : (1:ℝ)<2) hC hl hr hd]
  rw [Complex.real_smul]
  refine Eq.trans ?_ hi
  congr 1
  refine integral_congr_ae (.of_forall fun y => ?_)
  have he := (coeff_LSeries (z:=(2:ℂ)+(y:ℂ)*I) (by simp)).LSeries_eq
  change _ = _ * LSeries seriesCoeff _ * _
  push_cast
  rw [he]
  unfold H
  ring

end
end GouFixed
