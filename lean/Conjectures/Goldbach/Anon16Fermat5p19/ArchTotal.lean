import Conjectures.Goldbach.Anon16Fermat5p19.LogisticInt
import Conjectures.Goldbach.Anon16Fermat5p19.StripFubini
import Conjectures.Goldbach.Anon16Fermat5p19.DigammaBound

namespace Fermat519.Analytic
open Real Set MeasureTheory
open Fermat519.Strip

theorem archIntegral_le {b L : ℝ} (hb : 1 ≤ b) (hL : 0 < L)
    (hOdd : Integrable (fun x => x*oddExp x) posMeasure)
    (hOddVal : (∫ x, x*oddExp x ∂posMeasure) = Real.pi^2/8) :
    (∫ x, bulk b x*(1-(1+tanh ((b-1/2)*x))*tent L x) ∂posMeasure) ≤
      -(1/2+9*log 2)+(19*(Real.pi^2/8)+log 2)/L+20*(b-1) := by
  have hlog := logistic_int.1
  have hsq := logisticSq_int.1
  have hmom := logisticSq_moment.1
  have herr := exp_error_int.1
  let f : ℝ → ℝ := fun x => -(logisticSq x+9*logistic x)
  let g : ℝ → ℝ := fun x => (19*(x*oddExp x)+x*logisticSq x)/L
  let e : ℝ → ℝ := fun x => (b-1)*(10*(1+x)*exp (-x))
  have hf : Integrable f posMeasure := (hsq.add (hlog.const_mul 9)).neg
  have hg : Integrable g posMeasure := ((hOdd.const_mul 19).add hmom).div_const L
  have he : Integrable e posMeasure := herr.const_mul _
  have hi : Integrable (fun x => bulk b x*(1-(1+tanh ((b-1/2)*x))*tent L x))
      posMeasure := arch_averaged_int (by linarith) (by linarith) hL
  have hm := integral_mono_ae hi ((hf.add hg).add he) (show
      (fun x => bulk b x*(1-(1+tanh ((b-1/2)*x))*tent L x)) ≤ᵐ[posMeasure] (f+g+e) from by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hh := arch_pointwise hb hL (show 0 < x from hx)
        convert hh using 1
        simp [f,g,e]; ring)
  have hfval : (∫ x, f x ∂posMeasure) = -(1/2+9*log 2) := by
    unfold f
    rw [integral_neg, integral_add hsq (hlog.const_mul 9), integral_const_mul,
      logisticSq_int.2, logistic_int.2]
  have hgval : (∫ x, g x ∂posMeasure) = (19*(Real.pi^2/8)+log 2)/L := by
    unfold g
    rw [integral_div, integral_add (hOdd.const_mul 19) hmom, integral_const_mul,
      hOddVal, logisticSq_moment.2]
  have heval : (∫ x, e x ∂posMeasure) = 20*(b-1) := by
    unfold e
    rw [integral_const_mul, exp_error_int.2, mul_comm]
  change _ ≤ (∫ x, (f x+g x)+e x ∂posMeasure) at hm
  have hgfe : (∫ x, (f x+g x)+e x ∂posMeasure) = (∫ x, f x ∂posMeasure)+(∫ x, g x ∂posMeasure)+(∫ x, e x ∂posMeasure) := by
    exact (integral_add (hf.add hg) he).trans (congrArg (· + (∫ x, e x ∂posMeasure)) (integral_add hf hg))
  rw [hgfe, hfval, hgval, heval] at hm
  exact hm

theorem archBound_1001 (D L : ℝ) (hL : 0 < L)
    (hOdd : Integrable (fun x => x*oddExp x) posMeasure)
    (hOddVal : (∫ x, x*oddExp x ∂posMeasure) = Real.pi^2/8) :
    2*(archSlope D (1001/1000) +
      ∫ x, bulk (1001/1000) x*(1-(1+tanh ((1001/1000-1/2)*x))*tent L x) ∂posMeasure) ≤
      log D-19*Real.eulerMascheroniConstant-19*log (4*Real.pi)-1+
      (19*(Real.pi^2/4)+2*log 2)/L+9/100 := by
  have e := archIntegral_le (b:=1001/1000) (by norm_num) hL hOdd hOddVal
  have hh : (19*(Real.pi^2/4)+2*log 2)/L = 2*((19*(Real.pi^2/8)+log 2)/L) := by ring
  rw [hh]
  linarith [archSlope_1001 D]

end Fermat519.Analytic
