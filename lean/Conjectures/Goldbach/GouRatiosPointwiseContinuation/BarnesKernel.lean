import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MellinMoment
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MainContours
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Barnes
open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GoldbachDensity
open GouReflectedKernel GouIntegratedRatios GouMainAnalytic GouMainParity GouResidual GouWeightedDecay GouDoubleMellin
namespace GouBarnesKernel
noncomputable section

def core (q:ℕ) (s t:ℂ):ℂ:=(X q 0 s*X q 0 t-X q 1 s*X q 1 t)/2*kernel q s t

def weighted (N:ℝ) (q:ℕ) (η:ℝ) (p:ℝ×ℝ):ℂ:=
  (N:ℂ)^(point η p.1+point η p.2)*doubleMellin (point η p.1) (point η p.2)*core q (point η p.1) (point η p.2)

set_option maxHeartbeats 800000 in
theorem core_eq (q:ℕ) [NeZero q] {η:ℝ} (hη:0<η) (hη1:η≤1/16) (s t:ℂ)
    (hs:s.re=1/2+η) (ht:t.re=1/2+η):
    core q s t=(q:ℂ)^(-(s+t-1))*GouEulerKernel.D q (s+t-1)*
      (Complex.Gamma (1-s)*Complex.Gamma (1-t)/Complex.Gamma (1-(s+t-1))) := by
  rw [core,GouEulerKernel.kernel_eq_Xi_D q (NeZero.ne q) s t (by simp only [Complex.add_re]; linarith) (by simp only [Complex.add_re]; linarith)]
  rw [← mul_assoc,GouArchimedeanKernel.difference_X_Xi q s t (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)]
  ring

set_option maxHeartbeats 800000 in
theorem parity_decomposition (q:ℕ) [NeZero q] (s t:ℂ):
    signedH q s t*kernel q s t=(GouConductorProjection.count q:ℂ)*core q s t+deltaMain q s t := by
  have hm:Me q 0+Me q 1=GouConductorProjection.count q:=by
    rw [GouConductorDecomposition.count_eq]
    simpa only [Me,pow_zero,pow_one,P] using parity_count q (P q)
  have hmc:(Me q 0:ℂ)+(Me q 1:ℂ)=(GouConductorProjection.count q:ℂ):=by exact_mod_cast hm
  rw [← hmc]
  unfold signedH core deltaMain sumX
  ring

set_option maxHeartbeats 800000 in
theorem doubleMellin_eq_M {s t:ℂ} (hs:0<s.re) (ht:0<t.re):
    doubleMellin s t=Complex.Gamma s*Complex.Gamma t*(GouSelectorTransform.M (s+t-1)/Complex.Gamma (s+t)) := by
  rw [GouMellinUniform.doubleMellin_eq_mixing hs ht,GouSelectorTransform.M_eq (by simp; linarith)]
  rw [show (1:ℂ)+(s+t-1)=s+t by ring]
  rw [mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))]

set_option maxHeartbeats 800000 in
theorem doubleMellin_continuous {η:ℝ} (hη:0<η):
    Continuous (fun p:ℝ×ℝ=>doubleMellin (point η p.1) (point η p.2)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hs (y:ℝ):0<(point η y).re:=by rw [point_re]; linarith
  have hst:0<(point η p.1+point η p.2).re:=by simp only [Complex.add_re,point_re]; linarith
  have h1:Continuous (fun p:ℝ×ℝ=>point η p.1):=by unfold point; fun_prop
  have h2:Continuous (fun p:ℝ×ℝ=>point η p.2):=by unfold point; fun_prop
  have he:(fun p:ℝ×ℝ=>doubleMellin (point η p.1) (point η p.2))=
      (fun p=>Complex.Gamma (point η p.1)*Complex.Gamma (point η p.2)*
        (GouSelectorTransform.M (point η p.1+point η p.2-1)/Complex.Gamma (point η p.1+point η p.2))):=
    funext fun p=>doubleMellin_eq_M (hs p.1) (hs p.2)
  rw [he]
  exact ((GouGammaUniform.gamma_continuousAt (hs p.1)).comp (f:=fun p:ℝ×ℝ=>point η p.1) h1.continuousAt).mul
      ((GouGammaUniform.gamma_continuousAt (hs p.2)).comp (f:=fun p:ℝ×ℝ=>point η p.2) h2.continuousAt) |>.mul
    (((GouSelectorTransform.M_analytic (by simp only [Complex.sub_re,Complex.add_re,Complex.one_re,point_re]; linarith)).continuousAt.comp (f:=fun p:ℝ×ℝ=>point η p.1+point η p.2-1) ((h1.add h2).sub continuous_const).continuousAt).div
      ((GouGammaUniform.gamma_continuousAt hst).comp (f:=fun p:ℝ×ℝ=>point η p.1+point η p.2) (h1.add h2).continuousAt) (Complex.Gamma_ne_zero_of_re_pos hst))

set_option maxHeartbeats 800000 in
theorem core_continuous (q:ℕ) [NeZero q] {η:ℝ} (hη:0<η) (hη1:η≤1/16):
    Continuous (fun p:ℝ×ℝ=>core q (point η p.1) (point η p.2)) := by
  have h1:Continuous (fun p:ℝ×ℝ=>point η p.1):=by unfold point; fun_prop
  have h2:Continuous (fun p:ℝ×ℝ=>point η p.2):=by unfold point; fun_prop
  let z:=fun p:ℝ×ℝ=>point η p.1+point η p.2-1
  have hz:Continuous z:=(h1.add h2).sub continuous_const
  have hzr (p:ℝ×ℝ):(z p).re=2*η:=by dsimp [z]; simp only [Complex.sub_re,Complex.add_re,Complex.one_re,point_re]; ring
  have hD:Continuous (fun p=>GouEulerKernel.D q (z p)):=by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (GouContourIntegrand.D_diff q (by rw [hzr]; positivity) (by intro he; have hh:=hzr p; rw [he] at hh; norm_num at hh; linarith)).continuousAt.comp (f:=z) hz.continuousAt
  have hG1:Continuous (fun p:ℝ×ℝ=>Complex.Gamma (1-point η p.1)):=by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (GouGammaUniform.gamma_continuousAt (by simp only [Complex.sub_re,Complex.one_re,point_re]; linarith)).comp
      (f:=fun p:ℝ×ℝ=>1-point η p.1) (continuous_const.sub h1).continuousAt
  have hG2:Continuous (fun p:ℝ×ℝ=>Complex.Gamma (1-point η p.2)):=by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (GouGammaUniform.gamma_continuousAt (by simp only [Complex.sub_re,Complex.one_re,point_re]; linarith)).comp
      (f:=fun p:ℝ×ℝ=>1-point η p.2) (continuous_const.sub h2).continuousAt
  have hGz:Continuous (fun p=>Complex.Gamma (1-z p)):=by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (GouGammaUniform.gamma_continuousAt (by simp only [Complex.sub_re,Complex.one_re,hzr]; linarith)).comp
      (f:=fun p:ℝ×ℝ=>1-z p) (continuous_const.sub hz).continuousAt
  have hq:0<(q:ℝ):=by exact_mod_cast NeZero.pos q
  have hpow:Continuous (fun p=>(q:ℂ)^(-z p)):=
    continuous_const.cpow hz.neg (fun _=>Or.inl hq)
  have he:(fun p:ℝ×ℝ=>core q (point η p.1) (point η p.2))=
      (fun p=>(q:ℂ)^(-z p)*GouEulerKernel.D q (z p)*
        (Complex.Gamma (1-point η p.1)*Complex.Gamma (1-point η p.2)/Complex.Gamma (1-z p))):=
    funext fun p=>core_eq q hη hη1 _ _ (point_re _ _) (point_re _ _)
  rw [he]
  exact (hpow.mul hD).mul ((hG1.mul hG2).div hGz (fun p=>Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.sub_re,Complex.one_re,hzr]; linarith)))

set_option maxHeartbeats 800000 in
theorem core_decay {η ε:ℝ} (hη:0<η) (hη1:η≤1/16) (hε:0<ε):
    ∃C:ℝ,0<C ∧ ∀q:ℕ,0<q → ∀s t:ℂ,s.re=1/2+η → t.re=1/2+η →
    ‖doubleMellin s t*core q s t‖≤C*(q:ℝ)^ε*Real.exp (-(|s.im|+|t.im|)) := by
  obtain ⟨A,hA,hM⟩:=GouMellinUniform.doubleMellin_decay
  obtain ⟨B0,hB0,hX0⟩:=GouKernelUniform.X_bound 0 (by norm_num)
  obtain ⟨B1,hB1,hX1⟩:=GouKernelUniform.X_bound 1 le_rfl
  let B:ℝ:=(B0^2+B1^2)/2
  have hB:0<B:=by dsimp [B]; positivity
  obtain ⟨C,hC,hK⟩:=GouKernelUniform.kernel_bound hη hη1 hε
  obtain ⟨J,hJ,hD⟩:=GouExpEnvelope.pair_decay 6 (c:=Real.pi/3) (b:=1) (by linarith [Real.pi_gt_three])
  refine ⟨A*B*C*J,by positivity,?_⟩
  intro q hq s t hs ht
  have hx:‖(X q 0 s*X q 0 t-X q 1 s*X q 1 t)/2‖≤B*(1+|s.im|)^2*(1+|t.im|)^2:=by
    rw [norm_div]
    norm_num only [Complex.norm_ofNat]
    calc
      _ ≤ (‖X q 0 s‖*‖X q 0 t‖+‖X q 1 s‖*‖X q 1 t‖)/2:=by
        gcongr; exact (norm_sub_le _ _).trans_eq (by simp only [norm_mul])
      _ ≤ ((B0*(1+|s.im|)^2)*(B0*(1+|t.im|)^2)+(B1*(1+|s.im|)^2)*(B1*(1+|t.im|)^2))/2:=by
        gcongr
        · exact hX0 q hq s (by linarith) (by linarith)
        · exact hX0 q hq t (by linarith) (by linarith)
        · exact hX1 q hq s (by linarith) (by linarith)
        · exact hX1 q hq t (by linarith) (by linarith)
      _ = _:=by dsimp [B]; ring
  have hk:‖kernel q s t‖≤C*(q:ℝ)^ε*((1+|s.im|)*(1+|t.im|))^3:=
    (hK q hq s t hs ht).trans (by gcongr; exact height_product s t)
  rw [core,norm_mul,norm_mul]
  calc
    _ ≤ (A*(1+|s.im|)*(1+|t.im|)*Real.exp (-(Real.pi/3)*(|s.im|+|t.im|)))*
        ((B*(1+|s.im|)^2*(1+|t.im|)^2)*(C*(q:ℝ)^ε*((1+|s.im|)*(1+|t.im|))^3)):=by
      gcongr
      exact hM s t (by linarith) (by linarith) (by linarith) (by linarith)
    _ = (A*B*C)*(q:ℝ)^ε*((1+|s.im|)^6*(1+|t.im|)^6*Real.exp (-(Real.pi/3)*(|s.im|+|t.im|))):=by ring
    _ ≤ (A*B*C)*(q:ℝ)^ε*(J*Real.exp (-(|s.im|+|t.im|))):=
      mul_le_mul_of_nonneg_left (by simpa only [neg_one_mul] using hD s.im t.im) (by positivity)
    _ = _:=by ring

set_option maxHeartbeats 800000 in
theorem weighted_integrable {N η:ℝ} (hN:0<N) (hη:0<η) (hη1:η≤1/16) (q:ℕ) [NeZero q]:
    Integrable (weighted N q η) := by
  obtain ⟨C,hC,hbd⟩:=core_decay hη hη1 (show (0:ℝ)<1 by norm_num)
  have hh:= (GouExpEnvelope.pair_integrable (show (0:ℝ)<1 by norm_num)).const_mul (N^(1+2*η)*C*(q:ℝ))
  apply hh.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hp:Continuous (fun p:ℝ×ℝ=>(N:ℂ)^(point η p.1+point η p.2)):=by
      apply Continuous.cpow continuous_const (by unfold point; fun_prop)
      intro p; exact Or.inl hN
    exact (hp.mul (doubleMellin_continuous hη)).mul (core_continuous q hη hη1)
  · exact Eventually.of_forall fun p=>by
      have hn:‖(N:ℂ)^(point η p.1+point η p.2)‖=N^(1+2*η):=by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hN]
        congr 1
        simp only [Complex.add_re,point_re]
        ring
      have hb:=hbd q (NeZero.pos q) (point η p.1) (point η p.2) (point_re _ _) (point_re _ _)
      simp only [point_im,Real.rpow_one] at hb
      change ‖(N:ℂ)^(point η p.1+point η p.2)*doubleMellin (point η p.1) (point η p.2)*core q (point η p.1) (point η p.2)‖≤_
      rw [mul_assoc,norm_mul,hn]
      simpa only [neg_one_mul,mul_assoc] using mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hN.le _)

end
end GouBarnesKernel
