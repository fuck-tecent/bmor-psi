import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MellinLaplace
open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GoldbachDensity
open GouIntegratedRatios GouSmoothedBounds GouLaplaceDecay GouMellinSelector GouAveraging GouMellinLaplace
namespace GouMellinProduct
noncomputable section

def centered {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (N:ℝ) (p:ℝ×ℝ) : ℂ :=
  smoothedTwist χ (scaled N (freq p))-(if χ=1 then (scaled N (freq p))⁻¹ else 0)

def productIntegrand {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (N η:ℝ) (p k:ℝ×ℝ) : ℂ :=
  phase p*T χ N η p k.1*T χ⁻¹ N η p k.2

set_option maxHeartbeats 1000000 in
theorem product_integrable (hGRH:GouRatioBounds.GRH) {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (hp:χ.IsPrimitive) {N η:ℝ} (hN:0<N) (hη:0<η) (hη1:η ≤ 1/16) :
    Integrable (Function.uncurry (productIntegrand χ N η)) (box.prod volume) := by
  obtain ⟨K,hK,hb⟩:=T_bound hGRH hη hη1
  let C:=K*(q:ℝ)*N^(1/2+η)
  have hC:0 ≤ C:=by dsimp [C]; positivity
  have hg:Integrable (fun x:(ℝ×ℝ)×(ℝ×ℝ)=>C^2*Real.exp (-(|x.2.1|+|x.2.2|))) (box.prod volume):=by
    have hh:Integrable (fun k:ℝ×ℝ=>Real.exp (-(|k.1|+|k.2|))) :=
      by simpa only [neg_one_mul] using GouExpEnvelope.pair_integrable (by norm_num : (0:ℝ)<1)
    exact (integrable_const (C^2)).mul_prod hh
  apply hg.mono' ?_ ?_
  · have hc:=T_continuous hGRH q χ hN hη hη1
    have hi:=T_continuous hGRH q χ⁻¹ hN hη hη1
    have hphase:Continuous (fun x:(ℝ×ℝ)×(ℝ×ℝ)=>phase x.1):=by unfold phase freq; fun_prop
    have hm:Continuous (fun x:(ℝ×ℝ)×(ℝ×ℝ)=>(x.1,x.2.1)):=continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hn:Continuous (fun x:(ℝ×ℝ)×(ℝ×ℝ)=>(x.1,x.2.2)):=continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    have hcc := Continuous.comp hc hm
    have hii := Continuous.comp hi hn
    have hc':Continuous (fun x:(ℝ×ℝ)×(ℝ×ℝ)=>T χ N η x.1 x.2.1):=by
      simpa only [Function.comp_def] using hcc
    have hi':Continuous (fun x:(ℝ×ℝ)×(ℝ×ℝ)=>T χ⁻¹ N η x.1 x.2.2):=by
      simpa only [Function.comp_def] using hii
    exact ((hphase.mul hc').mul hi').aestronglyMeasurable
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae freq_bound_ae] with x hx
    rcases x with ⟨p,k⟩
    have hfreq:|freq p| ≤ 2*Real.pi:=hx
    change ‖phase p*T χ N η p k.1*T χ⁻¹ N η p k.2‖ ≤ _
    dsimp only
    have hpoint : ‖phase p*T χ N η p k.1*T χ⁻¹ N η p k.2‖ ≤ C^2*Real.exp (-(|k.1|+|k.2|)):=by
      rw [norm_mul,norm_mul,phase_norm,one_mul]
      calc
        _ ≤ (C*Real.exp (-|k.1|))*(C*Real.exp (-|k.2|)) :=
          mul_le_mul (hb q χ hp N hN p hfreq k.1) (hb q χ⁻¹ hp.inv N hN p hfreq k.2) (norm_nonneg _) (by positivity)
        _ = _ := by rw [show C^2*Real.exp (-(|k.1|+|k.2|))=C^2*(Real.exp (-|k.1|)*Real.exp (-|k.2|)) by rw [← Real.exp_add]; congr 2; ring]; ring
    exact hpoint

set_option maxHeartbeats 1000000 in
theorem centered_product_integral (hGRH:GouRatioBounds.GRH) {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (hp:χ.IsPrimitive) {N η:ℝ} (hN:0<N) (hη:0<η) (hη1:η ≤ 1/16) (p:ℝ×ℝ) :
    centered χ N p*centered χ⁻¹ N p=
      (((1/(2*Real.pi):ℝ):ℂ))^2*∫k:ℝ×ℝ,T χ N η p k.1*T χ⁻¹ N η p k.2 := by
  have hz:0<(scaled N (freq p)).re:=by rw [scaled_re hN]; positivity
  have hh:=GouSmoothedLine.smoothedTwist_line χ hp (hGRH q χ) hη (by linarith) hz
  have hi:=GouSmoothedLine.smoothedTwist_line χ⁻¹ hp.inv (hGRH q χ⁻¹) hη (by linarith) hz
  rw [centered,centered,hh.2,hi.2,Complex.real_smul,Complex.real_smul]
  have hprod:=integral_prod_mul (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ)) (T χ N η p) (T χ⁻¹ N η p)
  change _ = (((1/(2*Real.pi):ℝ):ℂ))^2*∫k:ℝ×ℝ,T χ N η p k.1*T χ⁻¹ N η p k.2 ∂(volume.prod volume)
  rw [hprod]
  change _ = (((1/(2*Real.pi):ℝ):ℂ))^2*((∫y:ℝ,twistIntegrand χ (scaled N (freq p)) (vertical (1/2+η) y))*(∫y:ℝ,twistIntegrand χ⁻¹ (scaled N (freq p)) (vertical (1/2+η) y)))
  ring

set_option maxHeartbeats 1000000 in
theorem inner_average {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) {N η:ℝ}
    (hN:0<N) (hη:0<η) (k:ℝ×ℝ) :
    Complex.exp 20/4*(∫p,productIntegrand χ N η p k ∂box)=
      (N:ℂ)^(point η k.1+point η k.2)*GouDoubleMellin.doubleMellin (point η k.1) (point η k.2)*
      logDeriv χ.LFunction (point η k.1)*logDeriv χ⁻¹.LFunction (point η k.2) := by
  let s:=point η k.1
  let t:=point η k.2
  have hs:0<s.re:=by dsimp [s]; rw [point_re]; linarith
  have ht:0<t.re:=by dsimp [t]; rw [point_re]; linarith
  change _=(N:ℂ)^(s+t)*GouDoubleMellin.doubleMellin s t*logDeriv χ.LFunction s*logDeriv χ⁻¹.LFunction t
  rw [GouMellinUniform.doubleMellin_eq_mixing hs ht]
  unfold GouMellinUniform.mixing
  simp only [← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun p=>by
    have hr:rate (freq p)≠0:=by intro he; have hh:=rate_re (freq p); rw [he] at hh; norm_num at hh
    have hnc:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
    change Complex.exp 20/4*(phase p*(-logDeriv χ.LFunction s*(Complex.Gamma s*(scaled N (freq p))^(-s)))*(-logDeriv χ⁻¹.LFunction t*(Complex.Gamma t*(scaled N (freq p))^(-t))))=_
    dsimp only
    rw [scaled_power hN,scaled_power hN,Complex.cpow_add _ _ hnc,
      show -(s+t)=-s+-t by ring,Complex.cpow_add _ _ hr]
    unfold phase
    ring

set_option maxHeartbeats 1000000 in
theorem averaged_centered_product (hGRH:GouRatioBounds.GRH) {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (hp:χ.IsPrimitive) {N η:ℝ} (hN:0<N) (hη:0<η) (hη1:η ≤ 1/16) :
    GouAveraging.average (fun p=>centered χ N p*centered χ⁻¹ N p)=
      (((1/(2*Real.pi):ℝ):ℂ))^2*∫k:ℝ×ℝ,
        (N:ℂ)^(point η k.1+point η k.2)*GouDoubleMellin.doubleMellin (point η k.1) (point η k.2)*
        logDeriv χ.LFunction (point η k.1)*logDeriv χ⁻¹.LFunction (point η k.2) := by
  have hint:=product_integrable hGRH χ hp hN hη hη1
  unfold GouAveraging.average
  simp_rw [centered_product_integral hGRH χ hp hN hη hη1]
  have he (p:ℝ×ℝ) : phase p*((((1/(2*Real.pi):ℝ):ℂ))^2*∫k:ℝ×ℝ,T χ N η p k.1*T χ⁻¹ N η p k.2)=
      (((1/(2*Real.pi):ℝ):ℂ))^2*∫k:ℝ×ℝ,productIntegrand χ N η p k := by
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun k=>by unfold productIntegrand; ring
  simp_rw [he]
  rw [integral_const_mul,mul_left_comm,integral_integral_swap hint]
  rw [← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun k=>inner_average χ hN hη k

end
end GouMellinProduct
