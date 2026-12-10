import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.EulerKernel
open scoped Classical Topology
open Complex Set MeasureTheory Filter
open GouEulerKernel GouMainAnalytic GouReciprocalKernel
namespace GouEulerContinuation
noncomputable section

theorem F_bound (q p:ℕ) {δ:ℝ} (hδ:0<δ) {z:ℂ} (hz:δ≤z.re) :
    ‖F q p z-1‖≤4*((p:ℝ)^(-1-δ)+(p:ℝ)^(-2:ℝ)) := by
  unfold F
  split_ifs with hp
  · have hpR : (2:ℝ)≤p:=by exact_mod_cast hp.1.two_le
    have hp0:(0:ℝ)<p:=by linarith
    have hpinv : ‖(p:ℂ)⁻¹‖≤1/2 := by
      rw [norm_inv,Complex.norm_natCast]
      exact (inv_le_comm₀ hp0 (by norm_num)).mpr (by norm_num; exact hp.1.two_le)
    have hden : 1/2≤‖1-1/(p:ℂ)‖ := by
      have hh:=norm_sub_norm_le (1:ℂ) ((p:ℂ)⁻¹)
      simp only [norm_one,one_div] at *
      linarith
    have hd : 1-1/(p:ℂ)≠0:=norm_pos_iff.mp (by linarith)
    have he : (1-2/(p:ℂ)+(p:ℂ)^(-1-z))/(1-1/(p:ℂ))^2-1=
        ((p:ℂ)^(-1-z)-(1/(p:ℂ))^2)/(1-1/(p:ℂ))^2 := by field_simp; ring
    rw [he,norm_div,norm_pow]
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr
    have hpow : ‖(p:ℂ)^(-1-z)‖≤(p:ℝ)^(-1-δ) := by
      rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp0]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      simp only [Complex.sub_re,Complex.neg_re,Complex.one_re]
      linarith
    have hsq : ‖(1/(p:ℂ))^2‖=(p:ℝ)^(-2:ℝ) := by
      rw [norm_pow,norm_div,norm_one,Complex.norm_natCast,Real.rpow_neg hp0.le,Real.rpow_two]
      ring
    have hh:‖(p:ℂ)^(-1-z)-(1/(p:ℂ))^2‖≤(p:ℝ)^(-1-δ)+(p:ℝ)^(-2:ℝ):=
      (norm_sub_le _ _).trans (by rw [hsq]; linarith)
    have hn:0≤(p:ℝ)^(-1-δ)+(p:ℝ)^(-2:ℝ):=by positivity
    have hd2:1/4≤‖1-1/(p:ℂ)‖^2:=by nlinarith
    nlinarith
  · simp only [sub_self,norm_zero]
    positivity

theorem F_diff (q p:ℕ) : Differentiable ℂ (F q p) := by
  unfold F
  by_cases hp:p.Prime ∧ ¬p∣q
  · simp only [hp,ite_true]
    have hpow:Differentiable ℂ (fun z:ℂ=>(p:ℂ)^(-1-z)):=
      ((differentiable_const (-1:ℂ)).sub differentiable_id).const_cpow (Or.inl (by exact_mod_cast hp.1.ne_zero))
    exact ((differentiable_const _).add hpow).div_const _
  · simp only [hp,ite_false]
    exact differentiable_const _

theorem FP_diff {δ:ℝ} (hδ:0<δ) (q:ℕ) :
    DifferentiableOn ℂ (FP q) {z:ℂ|δ<z.re} := by
  have hU:IsOpen {z:ℂ|δ<z.re}:=isOpen_lt continuous_const Complex.continuous_re
  have hs:Summable (fun p:ℕ=>4*((p:ℝ)^(-1-δ)+(p:ℝ)^(-2:ℝ))):=
    ((Real.summable_nat_rpow.mpr (by linarith : -1-δ< -1)).add
      (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ)< -1))).mul_left 4
  have hu:HasProdLocallyUniformlyOn (fun p z=>F q p z) (FP q) {z:ℂ|δ<z.re}:=by
    apply hasProdLocallyUniformlyOn_of_forall_compact hU
    intro K hKU hK
    have hh:=hs.hasProdUniformlyOn_nat_one_add (f:=fun p z=>F q p z-1) hK
      (.of_forall fun p z hz=>F_bound q p hδ (hKU hz).le)
      (fun p=>((F_diff q p).continuous.continuousOn).sub continuousOn_const)
    simpa [FP] using! hh
  exact (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hu).differentiableOn
    (.of_forall fun S=>DifferentiableOn.fun_finsetProd (fun p _=>(F_diff q p).differentiableOn)) hU

theorem FP_analytic (q:ℕ) {z:ℂ} (hz:0<z.re) : AnalyticAt ℂ (FP q) z := by
  exact (FP_diff (show 0<z.re/2 by linarith) q).analyticAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by dsimp; linarith))

theorem F_one (q p:ℕ) : F q p 1=1 := by
  unfold F
  split_ifs with hp
  · have hden:1-1/(p:ℂ)≠0:=by
      intro he
      have hpC:(p:ℂ)≠0:=by exact_mod_cast hp.1.ne_zero
      have hh:=sub_eq_zero.mp he
      have hh1:(p:ℂ)=1:=by apply (eq_div_iff hpC).mp at hh; simpa using hh
      have hn:p=1:=by exact_mod_cast hh1
      exact hp.1.ne_one hn
    rw [show (-1:ℂ)-1= -2 by ring,Complex.cpow_neg,Complex.cpow_ofNat]
    field_simp
    ring
  · rfl

theorem FP_one (q:ℕ) : FP q 1=1 := by simp only [FP,F_one,tprod_one]


theorem finiteEuler_zero (q:ℕ) (hq:1<q) : finiteEuler q 0=0 := by
  obtain ⟨p,hp⟩:=Nat.nonempty_primeFactors.mpr hq
  exact Finset.prod_eq_zero hp (by simp)

def Dregular (q:ℕ) (z:ℂ) : ℂ :=
  dslope (fun w:ℂ=>finiteEuler q (1-w)) 1 z*zetaReg z*FP q z/(finiteEuler q 1)^2

theorem Dregular_analytic (q:ℕ) {z:ℂ} (hz:0<z.re) : AnalyticAt ℂ (Dregular q) z := by
  have he : AnalyticOnNhd ℂ (fun w:ℂ=>finiteEuler q (1-w)) univ := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_univ
    exact ((finiteEuler_diff q).comp ((differentiable_const 1).sub differentiable_id)).differentiableOn
  have hd := (he.dslope (1:ℂ)) z (mem_univ z)
  exact ((hd.mul (zetaReg_analytic (by intro h; rw [h,Complex.zero_re] at hz; linarith))).mul (FP_analytic q hz)).div_const

theorem zetaReg_eq {z:ℂ} (hz:z≠0) (hz1:z≠1) : zetaReg z=(z-1)*riemannZeta z := by
  simpa [R,Z,finiteEuler] using R_eq 1 hz hz1

theorem Dregular_eq (q:ℕ) (hq:1<q) {z:ℂ} (hz:z≠0) (hz1:z≠1) : Dregular q z=D q z := by
  rw [Dregular,dslope_of_ne _ hz1,slope_def_field]
  simp only [sub_self,finiteEuler_zero q hq,sub_zero]
  rw [zetaReg_eq hz hz1]
  unfold D
  field_simp [sub_ne_zero.mpr hz1]

def principalRegular (z:ℂ) : ℂ := zetaReg z*FP 1 z

theorem principalRegular_analytic {z:ℂ} (hz:0<z.re) : AnalyticAt ℂ principalRegular z :=
  (zetaReg_analytic (by intro h; rw [h,Complex.zero_re] at hz; linarith)).mul (FP_analytic 1 hz)

theorem principalRegular_one : principalRegular 1=1 := by
  simp [principalRegular,zetaReg,FP_one,Complex.Gammaℝ_one]

theorem principalRegular_eq {z:ℂ} (hz:z≠0) (hz1:z≠1) : principalRegular z=(z-1)*D 1 z := by
  rw [principalRegular,zetaReg_eq hz hz1]
  simp only [D,finiteEuler,Nat.primeFactors_one,Finset.prod_empty,one_pow,mul_one,div_one]
  ring

end
end GouEulerContinuation
