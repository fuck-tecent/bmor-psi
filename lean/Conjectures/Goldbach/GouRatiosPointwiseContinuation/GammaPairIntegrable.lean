import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.GammaUniform
open scoped Topology
open Complex Set MeasureTheory
namespace GouGammaPairIntegrable
noncomputable section

theorem poly_exp_integrable {b:ℝ} (hb:0<b) :
    Integrable (fun y:ℝ=>(1+|y|)^2*Real.exp (-b*|y|)) := by
  have hp (n:ℕ) : IntegrableOn (fun x:ℝ=>x^n*Real.exp (-b*x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(n:ℝ))
      (by have hn:(0:ℝ)≤n:=Nat.cast_nonneg n; linarith : -1<(n:ℝ)) (by norm_num : (0:ℝ)<1) hb
  have hi : IntegrableOn (fun x:ℝ=>(1+x)^2*Real.exp (-b*x)) (Ioi 0) := by
    have hh:=((hp 0).add ((hp 1).const_mul 2)).add (hp 2)
    convert hh using 1
    ext x
    dsimp only [Pi.add_apply]
    ring
  have hpos : IntegrableOn (fun y:ℝ=>(1+|y|)^2*Real.exp (-b*|y|)) (Ioi 0) := by
    exact hi.congr_fun (fun y hy=>by rw [abs_of_pos hy]) measurableSet_Ioi
  rw [← integrableOn_univ,← @Iio_union_Ici _ _ (0:ℝ),integrableOn_union,integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_,hpos⟩
  rw [← (Measure.measurePreserving_neg (volume:Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def,abs_neg,neg_preimage,neg_Iio,neg_zero] using hpos

theorem gamma_pair {σ:ℝ} (hσ:1/8≤σ) (hσ1:σ≤7/8) (b:ℝ) :
    Integrable (fun y:ℝ=>Complex.Gamma ((σ:ℂ)+((y+b:ℝ):ℂ)*I)*
      Complex.Gamma (1-((σ:ℂ)+((y+b:ℝ):ℂ)*I))) := by
  obtain ⟨K,hK,hG⟩:=GouGammaUniform.gamma_norm_bound
  have hbase:=((poly_exp_integrable Real.pi_pos).comp_add_right b).const_mul (K^2)
  apply hbase.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · apply continuous_iff_continuousAt.mpr
      intro y
      exact (GouGammaUniform.gamma_continuousAt (by simp; linarith)).comp (by fun_prop)
    · apply continuous_iff_continuousAt.mpr
      intro y
      exact (GouGammaUniform.gamma_continuousAt (by simp; linarith)).comp (by fun_prop)
  · exact Filter.Eventually.of_forall fun y=>by
      have h1:=hG ((σ:ℂ)+((y+b:ℝ):ℂ)*I) (by simpa using hσ) (by simpa using hσ1)
      have h2:=hG (1-((σ:ℂ)+((y+b:ℝ):ℂ)*I)) (by simp; linarith) (by simp; linarith)
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add,
        Complex.sub_im,Complex.one_im,zero_sub,abs_neg] at h1 h2
      rw [norm_mul]
      apply (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq
      change (K*(1+|y+b|)*Real.exp (-(Real.pi/2)*|y+b|))*
        (K*(1+|y+b|)*Real.exp (-(Real.pi/2)*|y+b|))=K^2*((1+|y+b|)^2*Real.exp (-Real.pi*|y+b|))
      rw [show (K*(1+|y+b|)*Real.exp (-(Real.pi/2)*|y+b|))*
        (K*(1+|y+b|)*Real.exp (-(Real.pi/2)*|y+b|))=
        K^2*(1+|y+b|)^2*(Real.exp (-(Real.pi/2)*|y+b|)*Real.exp (-(Real.pi/2)*|y+b|)) by ring]
      rw [← Real.exp_add,show -(Real.pi/2)*|y+b|+-(Real.pi/2)*|y+b|= -Real.pi*|y+b| by ring]
      ring

end
end GouGammaPairIntegrable
