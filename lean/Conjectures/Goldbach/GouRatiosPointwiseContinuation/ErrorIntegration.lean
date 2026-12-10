import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.BarnesAssembly
open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GoldbachDensity
open GouIntegratedRatios GouBarnesKernel GouMellinMoment GouMainAnalytic GouMainParity GouDoubleMellin GouReflectedKernel GouWeightedDecay
namespace GouErrorIntegration
noncomputable section

def delta (q:ℕ) [NeZero q] (η:ℝ) (p:ℝ×ℝ):ℂ:=
  doubleMellin (point η p.1) (point η p.2)*deltaMain q (point η p.1) (point η p.2)

theorem kernel_continuous (q:ℕ) [NeZero q] {η:ℝ} (hη:0<η) (hη1:η≤1/16):
    Continuous (fun p:ℝ×ℝ=>kernel q (point η p.1) (point η p.2)) := by
  let z:=fun p:ℝ×ℝ=>point η p.1+point η p.2-1
  have hz:Continuous z:=by unfold z point; fun_prop
  have hzr (p:ℝ×ℝ):(z p).re=2*η:=by dsimp [z]; simp only [Complex.sub_re,Complex.add_re,Complex.one_re,point_re]; ring
  have hD:Continuous (fun p=>GouEulerKernel.D q (z p)):=by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (GouContourIntegrand.D_diff q (by rw [hzr]; positivity) (by intro he; have hh:=hzr p; rw [he] at hh; norm_num at hh; linarith)).continuousAt.comp (f:=z) hz.continuousAt
  have hG:Continuous (fun p=>Complex.Gamma (z p)):=by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (GouGammaUniform.gamma_continuousAt (by rw [hzr]; positivity)).comp (f:=z) hz.continuousAt
  have hXi:Continuous (fun p=>GouArchimedeanKernel.Xi (z p)):=by
    unfold GouArchimedeanKernel.Xi
    simp only [Complex.Gammaℂ_def]
    have hp:Continuous (fun p=>(2*(Real.pi:ℂ))^(-z p)):=
      continuous_const.cpow hz.neg (fun _=>Or.inl (by simp; positivity))
    fun_prop
  have he:(fun p:ℝ×ℝ=>kernel q (point η p.1) (point η p.2))=
      (fun p=>GouArchimedeanKernel.Xi (z p)*GouEulerKernel.D q (z p)):=by
    funext p
    exact GouEulerKernel.kernel_eq_Xi_D q (NeZero.ne q) _ _ (by simp only [Complex.add_re,point_re]; linarith) (by simp only [Complex.add_re,point_re]; linarith)
  rw [he]
  exact hXi.mul hD

theorem delta_continuous (q:ℕ) [NeZero q] {η:ℝ} (hη:0<η) (hη1:η≤1/16):Continuous (delta q η) := by
  have hX (e:ℕ) (f:ℝ×ℝ→ℝ) (hf:Continuous f):Continuous (fun p=>X q e (point η (f p))):=by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (X_diff q e (NeZero.pos q) _ (by rw [point_re]; linarith) (by rw [point_re]; linarith)).continuousAt.comp
      (f:=fun p:ℝ×ℝ=>point η (f p)) (by unfold point; fun_prop)
  unfold delta deltaMain sumX
  exact (doubleMellin_continuous hη).mul
    ((((hX 0 Prod.fst continuous_fst).mul (hX 0 Prod.snd continuous_snd)).add
      ((hX 1 Prod.fst continuous_fst).mul (hX 1 Prod.snd continuous_snd))).const_mul _ |>.mul (kernel_continuous q hη hη1))

theorem delta_integrable (q:ℕ) [NeZero q] {η:ℝ} (hη:0<η) (hη1:η≤1/16):Integrable (delta q η) := by
  obtain ⟨C,hC,hb⟩:=weighted_delta_bound hη hη1 (show (0:ℝ)<1 by norm_num)
  apply ((GouExpEnvelope.pair_integrable (show (0:ℝ)<1 by norm_num)).const_mul (C*(q:ℝ))).mono' (delta_continuous q hη hη1).aestronglyMeasurable
  exact Eventually.of_forall fun p=>by
    simpa only [delta,point_im,Real.rpow_one,neg_one_mul] using hb q (point η p.1) (point η p.2) (point_re _ _) (point_re _ _)

theorem error_eq (q:ℕ) [NeZero q] (η:ℝ) (p:ℝ×ℝ):
    error q η p=moment q 1 η p-((GouConductorProjection.count q:ℂ)*weighted 1 q η p+delta q η p) := by
  unfold error moment weighted delta
  rw [parity_decomposition]
  norm_num only [Complex.ofReal_one,Complex.one_cpow,one_mul]
  ring

theorem error_integrable (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] {η:ℝ} (hη:0<η) (hη1:η≤1/16):Integrable (error q η) := by
  have hh:Integrable (fun p=>moment q 1 η p-((GouConductorProjection.count q:ℂ)*weighted 1 q η p+delta q η p)):=
    (moment_integrable hGRH q (by norm_num) hη hη1).sub
      (((weighted_integrable (by norm_num) hη hη1 q).const_mul _).add (delta_integrable q hη hη1))
  exact hh.congr (Eventually.of_forall fun p=>(error_eq q η p).symm)

theorem difference_bound (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] {N η:ℝ}
    (hN:0<N) (hη:0<η) (hη1:η≤1/16):
    ‖(∫p:ℝ×ℝ,moment q N η p)-(GouConductorProjection.count q:ℂ)*(∫p:ℝ×ℝ,weighted N q η p)‖≤
      N^(1+2*η)*((∫p:ℝ×ℝ,‖error q η p‖)+(∫p:ℝ×ℝ,‖delta q η p‖)) := by
  have hi:=moment_integrable hGRH q hN hη hη1
  have hj:Integrable (fun p=>(GouConductorProjection.count q:ℂ)*weighted N q η p):=(weighted_integrable hN hη hη1 q).const_mul _
  rw [← integral_const_mul,← integral_sub hi hj]
  calc
    _ ≤ ∫p:ℝ×ℝ,‖moment q N η p-(GouConductorProjection.count q:ℂ)*weighted N q η p‖:=norm_integral_le_integral_norm _
    _ ≤ ∫p:ℝ×ℝ,N^(1+2*η)*(‖error q η p‖+‖delta q η p‖):=by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _)
        (((error_integrable hGRH q hη hη1).norm.add (delta_integrable q hη hη1).norm).const_mul _)
      exact Eventually.of_forall fun p=>by
        have he:moment q N η p-(GouConductorProjection.count q:ℂ)*weighted N q η p=
            (N:ℂ)^(point η p.1+point η p.2)*(error q η p+delta q η p):=by
          unfold moment weighted error delta
          rw [parity_decomposition]
          ring
        dsimp only [Pi.add_apply]
        rw [he,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hN]
        have hsum:(point η p.1+point η p.2).re=1+2*η:=by simp only [Complex.add_re,point_re]; ring
        rw [hsum]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg hN.le _)
    _ = _:=by
      rw [integral_const_mul,integral_add (error_integrable hGRH q hη hη1).norm (delta_integrable q hη hη1).norm]

end
end GouErrorIntegration
