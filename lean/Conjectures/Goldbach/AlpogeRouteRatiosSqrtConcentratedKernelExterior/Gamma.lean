import Conjectures.Goldbach.AlpogeRouteRatiosExplicitDoubleMellinDecay
import Mathlib

/- 带内 Gamma 比较沿用题库 e5700ab6 版 AlpogeRouteRatiosSqrtMellinEnvelope 中的
   SqrtKernelEstimate.gamma_strip 及其 Gauss 乘积证明，遵循原仓库 Apache-2.0 许可。 -/
open Set Filter MeasureTheory Complex
namespace ConcentratedGamma
noncomputable section
private def factor (x y : ℝ) : ℝ := x / Real.sqrt (x^2+y^2)

private theorem factor_nonneg {x : ℝ} (hx : 0≤x) (y : ℝ) : 0≤factor x y :=
  div_nonneg hx (Real.sqrt_nonneg _)

private theorem factor_mono {x u : ℝ} (hx : 0<x) (hxu : x≤u) (y : ℝ) :
    factor x y ≤ factor u y := by
  have hu := hx.trans_le hxu
  have hnx : 0<x^2+y^2 := by nlinarith [sq_pos_of_pos hx,sq_nonneg y]
  have hnu : 0<u^2+y^2 := by nlinarith [sq_pos_of_pos hu,sq_nonneg y]
  unfold factor
  apply (div_le_div_iff₀ (Real.sqrt_pos_of_pos hnx) (Real.sqrt_pos_of_pos hnu)).2
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [mul_pow,mul_pow,Real.sq_sqrt hnx.le,Real.sq_sqrt hnu.le]
  have hs := pow_le_pow_left₀ hx.le hxu 2
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg y)]

private theorem norm_gammaSeq (x y : ℝ) (hx : 0<x) (n : ℕ) (hn : 0<n) :
    ‖Complex.GammaSeq ((x:ℂ)+(y:ℂ)*Complex.I) n‖ =
      ‖Complex.GammaSeq (x:ℂ) n‖ * ∏ j ∈ Finset.range (n+1), factor (x+j) y := by
  have hreal (j : ℕ) : ‖(x:ℂ)+(j:ℂ)‖ = x+j := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hcplx (j : ℕ) : ‖(x:ℂ)+(y:ℂ)*Complex.I+(j:ℂ)‖ =
      Real.sqrt ((x+j)^2+y^2) := by
    simp [Complex.norm_eq_sqrt_sq_add_sq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  have hcast : ‖(n:ℂ)^((x:ℂ)+(y:ℂ)*Complex.I)‖=‖(n:ℂ)^(x:ℂ)‖ := by
    simp [Complex.norm_natCast_cpow_of_pos hn,Complex.add_re,Complex.mul_re]
  have hh : (∏ j ∈ Finset.range (n+1), (x+(j:ℝ))) ≠ 0 := by
    exact (Finset.prod_pos (fun _ _=>by positivity)).ne'
  have hh' : (∏ j ∈ Finset.range (n+1), Real.sqrt ((x+j)^2+y^2)) ≠ 0 := by
    refine (Finset.prod_pos fun j _=>Real.sqrt_pos_of_pos ?_).ne'
    have hj : 0<x+(j:ℝ) := by positivity
    nlinarith [sq_pos_of_pos hj,sq_nonneg y]
  simp only [Complex.GammaSeq,norm_div,norm_mul,norm_prod,hreal,hcplx,hcast,factor]
  rw [Finset.prod_div_distrib]
  field_simp [hh,hh']

private theorem limit_ratio (x y : ℝ) (hx : 0<x) (hx1 : x≤2) :
    ‖Complex.Gamma ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      Real.Gamma x * ‖Complex.Gamma (2+(y:ℂ)*Complex.I)‖ := by
  have ht (s : ℂ) := (Complex.GammaSeq_tendsto_Gamma s).norm
  have h := le_of_tendsto_of_tendsto
    ((ht ((x:ℂ)+(y:ℂ)*Complex.I)).mul (ht 2))
    ((ht (2+(y:ℂ)*Complex.I)).mul (ht (x:ℂ)))
    (by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      change ‖Complex.GammaSeq ((x:ℂ)+(y:ℂ)*Complex.I) n‖ * ‖Complex.GammaSeq 2 n‖ ≤
        ‖Complex.GammaSeq (2+(y:ℂ)*Complex.I) n‖ * ‖Complex.GammaSeq (x:ℂ) n‖
      rw [norm_gammaSeq x y hx n hn,
        show ‖Complex.GammaSeq (2+(y:ℂ)*Complex.I) n‖ =
          ‖Complex.GammaSeq 2 n‖ * ∏ j ∈ Finset.range (n+1), factor (2+j) y from
            by simpa using norm_gammaSeq 2 y (by norm_num) n hn]
      have hp :
          (∏ j ∈ Finset.range (n+1), factor (x+j) y) ≤
            ∏ j ∈ Finset.range (n+1), factor (2+j) y := by
        apply Finset.prod_le_prod₀
        · intro j _
          exact factor_nonneg (by positivity) _
        · intro j _
          exact factor_mono (by positivity) (by linarith) _
      have hm := mul_le_mul_of_nonneg_left hp
        (mul_nonneg (norm_nonneg (Complex.GammaSeq (x:ℂ) n))
          (norm_nonneg (Complex.GammaSeq 2 n)))
      simpa only [mul_comm,mul_left_comm,mul_assoc] using hm)
  have htwo : Complex.Gamma 2 = 1 := by simpa using Complex.Gamma_add_one (1:ℂ) one_ne_zero
  rw [htwo,norm_one,mul_one,Complex.Gamma_ofReal,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.Gamma_pos_of_pos hx)] at h
  exact h.trans_eq (mul_comm _ _)


theorem gamma_strip (z : ℂ) (hz : 1 ≤ z.re) (hz' : z.re ≤ 2) :
    ‖Complex.Gamma z‖ ≤ (Real.sqrt (1+|z.im|^2) * Real.sqrt (1+2*Real.pi*|z.im|)) *
      Real.exp (-(Real.pi*|z.im|)/2) := by
  have hb := Real.convexOn_Gamma.2 (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2:ℝ) ∈ Set.Ioi 0 by norm_num) (sub_nonneg.mpr hz') (sub_nonneg.mpr hz)
    (show (2-z.re)+(z.re-1)=1 by ring)
  simp only [smul_eq_mul,Real.Gamma_one,Real.Gamma_two] at hb
  rw [show (2-z.re)*1+(z.re-1)*2=z.re by ring] at hb
  have hg : Real.Gamma z.re ≤ 1 := by linarith
  have hr := limit_ratio z.re z.im (by linarith) hz'
  rw [Complex.re_add_im] at hr
  let b : ℂ := 1+(z.im:ℂ)*Complex.I
  have hb0 : b ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [b] at this
  have hshift : 2+(z.im:ℂ)*Complex.I = b+1 := by dsimp [b]; ring
  have hnb : ‖b‖ = Real.sqrt (1+|z.im|^2) := by
    simp [b,Complex.norm_eq_sqrt_sq_add_sq,sq_abs]
  rw [hshift,Complex.Gamma_add_one b hb0,norm_mul,hnb] at hr
  calc
    _ ≤ Real.Gamma z.re * (Real.sqrt (1+|z.im|^2)*‖Complex.Gamma b‖) := hr
    _ ≤ 1 * (Real.sqrt (1+|z.im|^2)*‖Complex.Gamma b‖) :=
      mul_le_mul_of_nonneg_right hg (by positivity)
    _ ≤ 1 * (Real.sqrt (1+|z.im|^2)*(Real.sqrt (1+2*Real.pi*|z.im|)*Real.exp (-(Real.pi*|z.im|)/2))) := by
      gcongr
      exact DoubleMellinBoundary.line_bound z.im
    _ = _ := by ring

end
end ConcentratedGamma
