import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.SelectorInversion
open scoped Topology
open Complex Set MeasureTheory Filter
open GouSelectorTransform GouSelectorInversion
namespace GouMellinDirichlet
noncomputable section

theorem inversion_series {a:ℕ→ℂ} {x σ:ℝ} (hx:0<x) (hσ:0<σ) (hσ2:σ ≤ 3/2)
    (ha:LSeriesSummable a (σ:ℂ)) :
    ((1/(2*Real.pi):ℝ):ℂ)*(∫y:ℝ,(x:ℂ)^((σ:ℂ)+(y:ℂ)*I)*LSeries a ((σ:ℂ)+(y:ℂ)*I)*M ((σ:ℂ)+(y:ℂ)*I))=
      ∑'n:ℕ,if n=0 then 0 else a n*F ((n:ℝ)/x) := by
  let G:ℕ→ℝ→ℂ:=fun n y=>LSeries.term a ((σ:ℂ)+(y:ℂ)*I) n*(x:ℂ)^((σ:ℂ)+(y:ℂ)*I)*M ((σ:ℂ)+(y:ℂ)*I)
  have hM:Integrable (fun y:ℝ=>M ((σ:ℂ)+(y:ℂ)*I)):=M_vertical (by linarith) hσ2
  have hGc (n:ℕ):Continuous (G n):=by
    by_cases hn:n=0
    · simp only [G,hn,LSeries.term_zero,zero_mul]; exact continuous_const
    · have hterm:Continuous (fun y:ℝ=>LSeries.term a ((σ:ℂ)+(y:ℂ)*I) n):=by
        simp only [LSeries.term_of_ne_zero hn,div_eq_mul_inv,← Complex.cpow_neg]
        exact continuous_const.mul (((differentiable_id.const_cpow (Or.inl (by exact_mod_cast hn))).continuous).comp (by fun_prop))
      have hxp:Continuous (fun y:ℝ=>(x:ℂ)^((σ:ℂ)+(y:ℂ)*I)):=
        ((differentiable_id.const_cpow (Or.inl (by exact_mod_cast hx.ne'))).continuous).comp (by fun_prop)
      have hm:Continuous (fun y:ℝ=>M ((σ:ℂ)+(y:ℂ)*I)):=by
        apply continuous_iff_continuousAt.mpr
        intro y
        exact (M_analytic (by simp; linarith)).continuousAt.comp (by fun_prop)
      exact (hterm.mul hxp).mul hm
  have hGn (n:ℕ) (y:ℝ):‖G n y‖ ≤ (x^σ*‖LSeries.term a (σ:ℂ) n‖)*‖M ((σ:ℂ)+(y:ℂ)*I)‖:=by
    dsimp [G]
    rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have ht:‖LSeries.term a ((σ:ℂ)+(y:ℂ)*I) n‖=‖LSeries.term a (σ:ℂ) n‖:=by
      rw [LSeries.norm_term_eq,LSeries.norm_term_eq]
      simp
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
    calc
      _ ≤ (‖LSeries.term a (σ:ℂ) n‖*x^σ)*‖M ((σ:ℂ)+(y:ℂ)*I)‖ := by gcongr; exact ht.le
      _ = _ := by ring
  have hGi (n:ℕ):Integrable (G n):=
    (hM.norm.const_mul (x^σ*‖LSeries.term a (σ:ℂ) n‖)).mono' (hGc n).aestronglyMeasurable (Eventually.of_forall (hGn n))
  have hsum:Summable (fun n:ℕ=>∫y:ℝ,‖G n y‖):=by
    have hb:Summable (fun n:ℕ=>(x^σ*(∫y:ℝ,‖M ((σ:ℂ)+(y:ℂ)*I)‖))*‖LSeries.term a (σ:ℂ) n‖):=
      ha.norm.mul_left _
    apply hb.of_nonneg_of_le (fun n=>integral_nonneg fun y=>norm_nonneg _) (fun n=>?_)
    have hh:=integral_mono (hGi n).norm (hM.norm.const_mul (x^σ*‖LSeries.term a (σ:ℂ) n‖)) (hGn n)
    rw [integral_const_mul] at hh
    convert hh using 1 <;> ring
  have he (y:ℝ):∑'n:ℕ,G n y=(x:ℂ)^((σ:ℂ)+(y:ℂ)*I)*LSeries a ((σ:ℂ)+(y:ℂ)*I)*M ((σ:ℂ)+(y:ℂ)*I):=by
    have hh:=(((ha.of_re_le_re (by simp : (σ:ℂ).re ≤ ((σ:ℂ)+(y:ℂ)*I).re)).hasSum).mul_right ((x:ℂ)^((σ:ℂ)+(y:ℂ)*I))).mul_right (M ((σ:ℂ)+(y:ℂ)*I))
    rw [hh.tsum_eq]
    unfold LSeries
    ring
  have hi:(∫y:ℝ,(x:ℂ)^((σ:ℂ)+(y:ℂ)*I)*LSeries a ((σ:ℂ)+(y:ℂ)*I)*M ((σ:ℂ)+(y:ℂ)*I))=
      ∑'n:ℕ,∫y:ℝ,G n y:=by
    simp_rw [← he]
    exact (integral_tsum_of_summable_integral_norm hGi hsum).symm
  rw [hi,← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn:n=0
  · simp [G,hn]
  · rw [if_neg hn]
    have hnR:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
    have hinv:=inversion (a:=σ) (by linarith) hσ2 (div_pos hnR hx)
    unfold mellinInv at hinv
    simp only [Complex.real_smul,smul_eq_mul] at hinv
    have hg:(∫y:ℝ,G n y)=a n*(∫y:ℝ,(Complex.ofReal ((n:ℝ)/x))^(-((σ:ℂ)+(y:ℂ)*I))*M ((σ:ℂ)+(y:ℂ)*I)):=by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun y=>by
        dsimp [G]
        rw [LSeries.term_of_ne_zero hn,Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg hnR.le hx.le,
          Complex.ofReal_natCast,Complex.cpow_neg,Complex.cpow_neg]
        simp only [div_eq_mul_inv,inv_inv]
        ring
    rw [hg,← mul_assoc,mul_comm _ (a n),mul_assoc,hinv]

end
end GouMellinDirichlet
