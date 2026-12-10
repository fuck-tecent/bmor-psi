import Conjectures.TwinPrimes.GouRatiosFixedShifts.ArithmeticContour

open scoped Topology ContDiff
open Set Filter Complex MeasureTheory
namespace GouFixed.Arithmetic
noncomputable section

theorem polynomial_integral {a X A B : ℝ} (ha : 0<a) (ha1 : a<1/2) (hX : 1≤X)
    (hRH : RiemannHypothesis) (s : ℂ) (hS : s.re = 1/2)
    (W : ℝ → ℝ) (hW : ContDiff ℝ 4 W) (hsupp : Function.support W ⊆ Icc A B) :
    let T := fun z => (X:ℂ)^z * mellin (fun y => (W y:ℂ)) z
    (∑' n : ℕ, if n=0 then 0 else coeff s n * (W ((n:ℝ)/X):ℂ)) =
      T (1-s) + (1/(2*Real.pi):ℝ) •
        ∫ y : ℝ, let z := (a:ℂ)+(y:ℂ)*I; T z * negLogDerivZeta (s+z) := by
  intro T
  let Wc (y:ℝ) : ℂ := W y
  have hx : 0<X := zero_lt_one.trans_le hX
  have hM {z : ℂ} (hz : 0<z.re) : AnalyticAt ℂ (mellin Wc) z := by
    have hd : DifferentiableOn ℂ (mellin Wc) {w:ℂ|0<w.re} := fun w hw =>
      (CompactMellin.compact_mellin_regular W hW.continuous A B hsupp w hw).2.differentiableWithinAt
    exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)
  have hT (z : ℂ) (hz : 0<z.re) : AnalyticAt ℂ T z :=
    (((differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt z).mul (hM hz))
  obtain ⟨K,hK,hZ⟩ := GouLegendre.Zl_norm_strip_bound hRH ha one_pos one_pos
  obtain ⟨L,hL,hm⟩ := CompactMellin.compact_mellin_finite_decay 4 W hW A B hsupp a 1 ha (by linarith)
  let F (z:ℂ) := T z * negLogDerivZeta (s+z)
  let C := (X*L)*(K*(1+|s.im|))
  have hC : 0<C := by dsimp [C]; positivity
  have Hbound (σ:ℝ) (hσ : σ∈Icc a 1) (y:ℝ) (hy : 2+|s.im| ≤ |y|) :
      ‖F ((σ:ℂ)+(y:ℂ)*I)‖ ≤ C/(1+y^2) := by
    let z := (σ:ℂ)+(y:ℂ)*I
    have hre : z.re = σ := by simp [z]
    have him : z.im = y := by simp [z]
    have h1 : 1≤|(s+z).im| := by
      rw [Complex.add_im,him]
      have q' := abs_add_le (s.im+y) (-s.im)
      rw [abs_neg,show s.im+y+ -s.im=y by ring] at q'
      linarith
    have hzb := hZ (s+z) (by rw [Complex.add_re,hS,hre]; linarith [hσ.1]) h1
    rw [Real.rpow_one] at hzb
    have hzle : ‖negLogDerivZeta (s+z)‖ ≤ K*(1+|s.im|)*(1+|y|) := by
      rw [negLogDerivZeta, neg_div, norm_neg]
      refine hzb.trans ?_
      rw [Complex.add_im,him]
      have ht := abs_add_le s.im y
      nlinarith [mul_nonneg (abs_nonneg s.im) (abs_nonneg y),
        mul_le_mul_of_nonneg_left ht hK.le,
        mul_nonneg hK.le (mul_nonneg (abs_nonneg s.im) (abs_nonneg y))]
    have hpow : ‖(X:ℂ)^z‖ ≤ X := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx,hre]
      exact (Real.rpow_le_rpow_of_exponent_le hX hσ.2).trans_eq (Real.rpow_one _)
    have htr := hm z (hre.symm ▸ hσ)
    rw [him] at htr
    change ‖((X:ℂ)^z*mellin Wc z)*negLogDerivZeta (s+z)‖ ≤ _
    rw [norm_mul,norm_mul]
    refine (mul_le_mul (mul_le_mul hpow htr (norm_nonneg _) hx.le) hzle (norm_nonneg _) (by positivity)).trans ?_
    have hu : 0<1+|y| := by positivity
    have hrat : (1+|y|)⁻¹^4 * (1+|y|) ≤ 1/(1+y^2) := by
      rw [inv_pow,inv_mul_eq_div, div_le_div_iff₀ (pow_pos hu _) (by positivity)]
      have h2 : 1+y^2 ≤ (1+|y|)^2 := by nlinarith [sq_abs y, abs_nonneg y]
      have h3 := mul_le_mul_of_nonneg_left h2 hu.le
      have h4 : (1+|y|)^3 ≤ (1+|y|)^4 := pow_le_pow_right₀ (by linarith [abs_nonneg y]) (by decide)
      nlinarith only [h3,h4]
    calc _ = C*((1+|y|)⁻¹^4*(1+|y|)) := by dsimp [C]; ring
         _ ≤ C*(1/(1+y^2)) := mul_le_mul_of_nonneg_left hrat hC.le
         _ = _ := by ring
  have hInt (σ:ℝ) (hσ:σ∈Icc a 1) (hne:σ≠1/2) : VerticalIntegrable F σ := by
    let f (y:ℝ) := F ((σ:ℂ)+(y:ℂ)*I)
    have hc : Continuous f := by
      apply continuous_iff_continuousAt.mpr
      intro t
      let z := (σ:ℂ)+(t:ℂ)*I
      have hzr : z.re=σ := by simp [z]
      have hsr : (s+z).re = 1/2+σ := by rw [Complex.add_re,hS,hzr]
      have hne' : s+z≠1 := by intro h; apply hne; have := congrArg Complex.re h; rw [hsr,Complex.one_re] at this; linarith
      have hL := GouLegendre.Zl_differentiableAt hRH (by rw [hsr]; linarith [hσ.1]) hne'
      have hneg : negLogDerivZeta = fun w => -GouLegendre.Zl w := by funext w; exact neg_div _ _
      change ContinuousAt (fun t:ℝ => T ((σ:ℂ)+(t:ℂ)*I)*negLogDerivZeta (s+((σ:ℂ)+(t:ℂ)*I))) t
      rw [hneg]
      exact ((hT _ (hzr.symm ▸ ha.trans_le hσ.1)).continuousAt.comp (f:=fun y:ℝ => (σ:ℂ)+(y:ℂ)*I) (by fun_prop)).mul
        (hL.continuousAt.neg.comp (f:=fun y:ℝ => s+((σ:ℂ)+(y:ℂ)*I)) (by fun_prop))
    let V := 2+|s.im|
    have hloc : IntegrableOn f (Icc (-V) V) := hc.continuousOn.integrableOn_compact (isCompact_Icc (a:= -V) (b:=V))
    have ht : IntegrableOn f (Icc (-V) V)ᶜ := by
      have hi : Integrable (fun y:ℝ => C/(1+y^2)) := by simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C
      refine hi.integrableOn.mono' hc.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc.compl : MeasurableSet (Icc (-V) V)ᶜ)] with y hy
      exact Hbound σ hσ y (le_of_not_ge (fun h => hy (abs_le.mp h)))
    change Integrable f
    simpa only [union_compl_self, integrableOn_univ] using hloc.union ht
  have hs := shift hS ha ha1 (by norm_num : (1/2:ℝ)<1) hRH T hT hC.le
    (hInt a ⟨le_rfl,by linarith⟩ ha1.ne) (hInt 1 ⟨by linarith,le_rfl⟩ (by norm_num)) Hbound
  have hss := (coeff_series (s:=s) (z:=((1:ℝ):ℂ)) (by simp [hS])).LSeriesSummable
  have hcont : Continuous (fun y:ℝ => mellin Wc (((1:ℝ):ℂ)+(y:ℂ)*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hM (z:=((1:ℝ):ℂ)+(y:ℂ)*I) (by simp)).continuousAt.comp (f:=fun y:ℝ => ((1:ℝ):ℂ)+(y:ℂ)*I) (by fun_prop)
  have hi := invert_dirichlet hx hss Wc (Complex.continuous_ofReal.comp hW.continuous)
    (CompactMellin.compact_mellin_regular W hW.continuous A B hsupp _ (by norm_num)).1
    (CompactMellin.compact_mellin_finite_verticalIntegrable W (hW.of_le (by norm_num)) _ _ hsupp 1 (by norm_num)) hcont
  have heq (y:ℝ) : let z:=((1:ℝ):ℂ)+(y:ℂ)*I
      (X:ℂ)^z * LSeries (coeff s) z * mellin Wc z = T z*negLogDerivZeta (s+z) := by
    intro z
    rw [(coeff_series (s:=s) (z:=z) (by simp [z,hS])).LSeries_eq]
    dsimp [T,Wc]
    ring
  simp_rw [heq] at hi
  rw [← hi,hs,Complex.real_smul]
  push_cast
  field_simp
  simp only [mul_comm I,add_comm]

end
end GouFixed.Arithmetic
