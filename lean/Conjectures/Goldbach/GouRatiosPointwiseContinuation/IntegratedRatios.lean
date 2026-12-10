import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.WeightedDecay
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.IntegratedEnvelope
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ResidualIdentification
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ConductorDecomposition
open scoped Topology Classical
open Complex Real Set Filter MeasureTheory
open GouMainAnalytic GouMainParity GouDoubleMellin GouReflectedKernel GouLogDerivative GouWeightedDecay
namespace GouIntegratedRatios
noncomputable section

def point (η y:ℝ) : ℂ := ((1/2+η:ℝ):ℂ)+(y:ℂ)*I
def error (q:ℕ) [NeZero q] (η:ℝ) (p:ℝ×ℝ) : ℂ :=
  doubleMellin (point η p.1) (point η p.2)*
    (logRatioSum q (point η p.1) (point η p.2)-signedH q (point η p.1) (point η p.2)*kernel q (point η p.1) (point η p.2))

theorem point_re (η y:ℝ) : (point η y).re=1/2+η := by simp [point]
theorem point_im (η y:ℝ) : (point η y).im=y := by simp [point]

theorem error_global (hGRH:GouRatioBounds.GRH) {η:ℝ} (hη:0<η) (hη1:η ≤ 1/16) :
    ∃J:ℝ,0<J ∧ ∀(q:ℕ) [NeZero q],∀u v:ℝ,‖error q η (u,v)‖ ≤ J*(q:ℝ)^3*Real.exp (-(|u|+|v|)) := by
  obtain ⟨A,hA,ha⟩:=weighted_actual_bound hGRH hη hη1
  obtain ⟨B,hB,hb⟩:=weighted_signed_bound hη hη1 (by norm_num : (0:ℝ)<1)
  refine ⟨A+B,by positivity,?_⟩
  intro q _ u v
  have hh:=ha q (point η u) (point η v) (point_re _ _) (point_re _ _)
  have hj:=hb q (point η u) (point η v) (point_re _ _) (point_re _ _)
  simp only [point_im] at hh hj
  norm_num only [show (1:ℝ)+1=2 by norm_num,Real.rpow_two] at hj
  have hq:1 ≤ (q:ℝ):=by exact_mod_cast (NeZero.one_le:1 ≤ q)
  have hqpow:(q:ℝ)^2 ≤ (q:ℝ)^3:=by nlinarith
  unfold error
  rw [mul_sub]
  have hjj:‖doubleMellin (point η u) (point η v)*(signedH q (point η u) (point η v)*kernel q (point η u) (point η v))‖ ≤ B*(q:ℝ)^3*Real.exp (-(|u|+|v|)):=hj.trans (by gcongr)
  exact (norm_sub_le _ _).trans ((add_le_add hh hjj).trans_eq (by ring))

theorem integrated_RC (hGRH:GouRatioBounds.GRH) {ω:ℝ} (hω:ω ≤ 1/2) (hRC:GouRatiosInput.RC ω) :
    ∃η₀:ℝ,0<η₀ ∧ ∀η:ℝ,0<η → η<η₀ → ∀ε:ℝ,0<ε →
      ∃C:ℝ,0<C ∧ ∀(q:ℕ) [NeZero q],3 ≤ q →
        (∫p:ℝ×ℝ,‖error q η p‖) ≤ C*(q:ℝ)^(1-ω+105*η+ε) := by
  obtain ⟨a,ha,hb⟩:=GouResidualIdentification.weighted_log_error_from_RC hGRH hω hRC
  refine ⟨min a (1/16),lt_min ha (by norm_num),?_⟩
  intro η hη hηa ε hε
  have hη1:η ≤ 1/16:=(hηa.trans_le (min_le_right _ _)).le
  obtain ⟨A,hA,hcentral⟩:=hb η hη (hηa.trans_le (min_le_left _ _)) (ε/2) (by positivity)
  obtain ⟨J,hJ,hglobal⟩:=error_global hGRH hη hη1
  obtain ⟨K,hK,hint⟩:=GouIntegratedEnvelope.integral_bound hA hJ (show 0<ε/2 by positivity)
  refine ⟨K,hK,?_⟩
  intro q _ hq
  have hh:=hint (q:ℝ) (1-ω+105*η+ε/2) (by exact_mod_cast (show 1 ≤ q by omega)) (by linarith) (error q η)
    (fun u v hu hv=>by
      have h:=hcentral q hq (point η u) (point η v) (point_re _ _) (point_re _ _) (by simpa only [point_im] using hu) (by simpa only [point_im] using hv)
      simpa only [error,Prod.fst,Prod.snd,point_im] using h)
    (hglobal q)
  convert hh using 1 <;> ring

theorem integrated_delta {η ε:ℝ} (hη:0<η) (hη1:η ≤ 1/16) (hε:0<ε) :
    ∃C:ℝ,0<C ∧ ∀(q:ℕ) [NeZero q],
      (∫p:ℝ×ℝ,‖doubleMellin (point η p.1) (point η p.2)*deltaMain q (point η p.1) (point η p.2)‖) ≤ C*(q:ℝ)^ε := by
  obtain ⟨A,hA,hb⟩:=weighted_delta_bound hη hη1 hε
  let g:ℝ×ℝ→ℝ:=fun p=>Real.exp (-(|p.1|+|p.2|))
  have hg:Integrable g:=by simpa only [neg_one_mul] using GouExpEnvelope.pair_integrable (by norm_num : (0:ℝ)<1)
  refine ⟨A*(1+|∫p,g p|),by positivity,?_⟩
  intro q _
  calc
    _ ≤ ∫p:ℝ×ℝ,A*(q:ℝ)^ε*g p := integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hg.const_mul _)
      (Eventually.of_forall fun p=>by simpa only [point_im] using hb q (point η p.1) (point η p.2) (point_re _ _) (point_re _ _))
    _ = A*(q:ℝ)^ε*(∫p,g p) := integral_const_mul _ _
    _ ≤ A*(q:ℝ)^ε*(1+|∫p,g p|) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self (∫p,g p)]) (by positivity)
    _ = _ := by ring

end
end GouIntegratedRatios
