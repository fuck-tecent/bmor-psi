import Conjectures.TwinPrimes.GouRatiosFixedShifts.ExtractionModel
import Conjectures.TwinPrimes.GouRatiosFixedShifts.CompactMellin
import Conjectures.TwinPrimes.GouRatiosFixedShifts.PCfun

/- Vertical bounds adapted from GouRatiosPointwiseContinuation.ZetaCrude
and PolynomialDecay in Goldbach-Proofs at a072e191a. -/
open scoped Topology
open Complex Set Filter MeasureTheory
namespace GouFixed
noncomputable section

theorem zeta_large_bound : ∃ C:ℝ, 0<C ∧ ∀ z:ℂ, 0≤z.re → 2≤|z.im| →
    ‖riemannZeta z‖≤C*(|z.im|+2)^2 := by
  obtain ⟨C0,hC0,h0⟩ := GLRAnt.RiemannZeta.norm_riemannZeta_critical_strip_le (ε:=1) (by norm_num)
  obtain ⟨C1,hC1,h1⟩ := GLRAnt.RiemannZeta.norm_riemannZeta_re_ge_one_le
  refine ⟨max C0 C1, lt_max_of_lt_left hC0,?_⟩
  intro z hz0 hy
  by_cases hz:z.re≤1
  · have hh:=h0 ⟨by linarith,hz⟩ (by linarith : 1≤|z.im|)
    rw [Complex.re_add_im] at hh
    calc
      _ ≤ C0*(|z.im|+2)^((1-z.re)/2+1) := hh
      _ ≤ max C0 C1*(|z.im|+2)^(2:ℝ) := by
        apply mul_le_mul (le_max_left _ _) ?_ (by positivity) (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = _ := by rw [Real.rpow_two]
  · have hh:=h1 (le_of_not_ge hz) hy
    rw [Complex.re_add_im] at hh
    have hlog : Real.log (|z.im|+2)≤(|z.im|+2)^2 := by
      have hh:=Real.log_le_sub_one_of_pos (by positivity : 0 < |z.im|+2)
      nlinarith [abs_nonneg z.im]
    exact hh.trans (mul_le_mul (le_max_right _ _) hlog (Real.log_nonneg (by linarith)) (by positivity))

theorem integrable_of_decay {f:ℝ→ℂ} (hf:Continuous f) {C:ℝ}
    (hbd:∀y:ℝ,2 ≤ |y| → ‖f y‖ ≤ C/(1+y^2)) : Integrable f := by
  have hcomp:IntegrableOn f (Icc (-2:ℝ) 2):=hf.continuousOn.integrableOn_compact isCompact_Icc
  have htail:IntegrableOn f (Icc (-2:ℝ) 2)ᶜ:=by
    have hmaj:IntegrableOn (fun y:ℝ=>C/(1+y^2)) (Icc (-2:ℝ) 2)ᶜ:=by
      simpa only [div_eq_mul_inv] using (integrable_inv_one_add_sq.const_mul C).integrableOn
    apply hmaj.mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Icc.compl : MeasurableSet (Icc (-2:ℝ) 2)ᶜ)] with y hy
    exact hbd y (le_of_not_ge fun h=>hy (abs_le.mp h))
  have hh:=hcomp.union htail
  rwa [union_compl_self,integrableOn_univ] at hh

theorem D_strip {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ z : ℂ, δ≤z.re → 2≤|z.im| → ‖Model.D z‖ ≤ C*(|z.im|+2)^2 := by
  obtain ⟨Z,hZ,H⟩ := zeta_large_bound
  let u (p : ℕ) := 4*((p:ℝ)^(-1-δ)+(p:ℝ)^(-2:ℝ))
  have hsum : Summable u :=
    ((Real.summable_nat_rpow.mpr (by linarith : -1-δ < -1)).add
      (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ)< -1))).mul_left 4
  let B := Real.exp (∑' p, u p)
  refine ⟨Z*B, mul_pos hZ (Real.exp_pos _), fun z hδz hy => ?_⟩
  have hfp : ‖Model.FP z‖ ≤ B := by
    have h := GouLegendre.PCAux.norm_tprod_one_add_le hsum (fun p => Model.F_bound p hδ hδz)
    simpa [Model.FP, B] using h
  rw [Model.D,norm_mul]
  calc _ ≤ (Z*(|z.im|+2)^2)*B := mul_le_mul (H z (hδ.trans_le hδz).le hy) hfp
                                  (norm_nonneg _) (by positivity)
       _ = _ := by ring

theorem eval_test {a x A B : ℝ} (ha : 0<a) (ha1 : a<1) (hx : 0<x)
    (φ : ℝ → ℝ) (hc : ContDiff ℝ 4 φ) (hs : Function.support φ ⊆ Icc A B)
    (hz : mellin (fun u => (φ u:ℂ)) 1=0) :
    let φc (u:ℝ) : ℂ := φ u
    (1/(2*Real.pi):ℝ) • (∫ y : ℝ, let z := (a:ℂ)+(y:ℂ)*I
      Model.D z*((x:ℂ)^z*mellin φc z)) =
      ∑' n : ℕ, if n=0 then 0 else seriesCoeff n * φc ((n:ℝ)/x) := by
  intro φc
  obtain ⟨Z,hZ,hD⟩ := D_strip ha
  obtain ⟨L,hL,hdec⟩ := CompactMellin.compact_mellin_finite_decay 4 φ hc A B hs a 2 ha (by linarith)
  let P := x^a+x^(2:ℝ)
  have hP : 0<P := add_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _)
  let C := 4*Z*P*L
  have hC : 0<C := by dsimp [C]; positivity
  let F (z:ℂ) := Model.D z*((x:ℂ)^z * mellin φc z)
  have hM {z : ℂ} (hz : 0<z.re) : AnalyticAt ℂ (mellin φc) z := by
    have hd : DifferentiableOn ℂ (mellin φc) {w:ℂ | 0<w.re} :=
      fun w hw => (CompactMellin.compact_mellin_regular φ hc.continuous A B hs w hw).2.differentiableWithinAt
    exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)
  have hbd (σ : ℝ) (hσ : σ∈Icc a 2) (y : ℝ) (hy : 2≤|y|) :
      ‖F ((σ:ℂ)+y*I)‖ ≤ C/(1+y^2) := by
    let z := (σ:ℂ)+(y:ℂ)*I
    have hre : z.re=σ := by simp [z]
    have him : z.im=y := by simp [z]
    have hPz : ‖(x:ℂ)^z‖ ≤ P := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx,hre]
      rcases le_or_gt 1 x with h|h
      · exact (Real.rpow_le_rpow_of_exponent_le h hσ.2).trans (le_add_of_nonneg_left (Real.rpow_pos_of_pos hx _).le)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx h.le hσ.1).trans (le_add_of_nonneg_right (Real.rpow_pos_of_pos hx _).le)
    have h1 := hD z (hre.symm ▸ hσ.1) (him.symm ▸ hy)
    have h2 := hdec z (hre.symm ▸ hσ)
    rw [him] at h1 h2
    change ‖Model.D z*((x:ℂ)^z*mellin φc z)‖ ≤ _
    rw [norm_mul,norm_mul]
    refine (mul_le_mul h1 (mul_le_mul hPz h2 (norm_nonneg _) hP.le) (by positivity) (by positivity)).trans ?_
    have hrat : (|y|+2)^2*(1+|y|)⁻¹^4 ≤ 4/(1+y^2) := by
      have h0 := abs_nonneg y
      have hden : 0<1+|y| := by positivity
      have hden2 : 0<1+y^2 := by positivity
      have hsq : (|y|+2)^2 ≤ 4*(1+|y|)^2 := by nlinarith
      have hsy : 1+y^2 ≤ (1+|y|)^2 := by nlinarith [sq_abs y]
      rw [inv_pow,←div_eq_mul_inv,div_le_div_iff₀ (pow_pos hden _) hden2]
      nlinarith only [mul_le_mul hsq hsy hden2.le (by positivity)]
    dsimp [C]
    calc _ = (Z*P*L)*((|y|+2)^2*(1+|y|)⁻¹^4) := by ring
         _ ≤ (Z*P*L)*(4/(1+y^2)) := mul_le_mul_of_nonneg_left hrat (by positivity)
         _ = _ := by ring
  have hi (σ:ℝ) (hσ:σ∈Icc a 2) (hσ1:σ≠1) : VerticalIntegrable F σ := by
    apply integrable_of_decay _ (hbd σ hσ)
    apply continuous_iff_continuousAt.mpr
    intro y
    let z := (σ:ℂ)+(y:ℂ)*I
    have hR : 0<z.re := by simpa [z] using ha.trans_le hσ.1
    have hz1 : z≠1 := fun e => hσ1 (by simpa [z] using congrArg Complex.re e)
    have hcD : ContinuousAt Model.D z :=
      (differentiableAt_riemannZeta hz1).continuousAt.mul (Model.FP_analytic hR).continuousAt
    have hxp : ContinuousAt (fun w:ℂ => (x:ℂ)^w) z := continuousAt_const_cpow (ofReal_ne_zero.mpr hx.ne')
    exact (hcD.mul (hxp.mul (hM hR).continuousAt)).comp (f:=fun t:ℝ => (σ:ℂ)+(t:ℂ)*I) (by fun_prop)
  apply model_line_eval hx ha ha1 (Complex.continuous_ofReal.comp hc.continuous)
    (CompactMellin.compact_mellin_regular φ hc.continuous A B hs _ (by norm_num)).1
    (CompactMellin.compact_mellin_finite_verticalIntegrable φ (hc.of_le (by norm_num)) A B hs 2 (by norm_num))
    (fun _ h => hM h) hz
    (hi a ⟨le_rfl,by linarith⟩ ha1.ne) (hi 2 ⟨by linarith,le_rfl⟩ (by norm_num)) hC.le hbd

end
end GouFixed
