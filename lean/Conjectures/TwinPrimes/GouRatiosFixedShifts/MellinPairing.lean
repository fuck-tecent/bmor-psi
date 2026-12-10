import Conjectures.TwinPrimes.GouRatiosFixedShifts.SwapIntegral
import Conjectures.TwinPrimes.GouRatiosFixedShifts.WindowBounds

open scoped Topology
open Complex Real Set Filter MeasureTheory
namespace GouFixed
noncomputable section

def vert (σ t:ℝ) : ℂ := (σ:ℂ)+(t:ℂ)*I
def invTau : ℂ := ((1/(2*Real.pi):ℝ):ℂ)

theorem convolution_mellin {W : ℝ→ℂ} (hc : Continuous W) {η:ℝ} (hW : MellinConvergent W η)
    (hV : VerticalIntegrable (mellin W) η) (w:ℝ) :
    invTau*(∫ u:ℝ, mellin W (vert η u)*mellin W (vert η (w-u))) =
      mellin (fun x => W x*W x) (vert (2*η) w) := by
  let M (u:ℝ) := mellin W (vert η u)
  let H (u x:ℝ) := M u*((x:ℂ)^(vert η (w-u)-1)*W x)
  let μ := volume.restrict (Ioi (0:ℝ))
  have hbase : Integrable (fun p:ℝ×ℝ => M p.1 * ((p.2:ℂ)^((η:ℂ)-1)*W p.2)) (volume.prod μ) := hV.mul_prod hW
  have hM : AEStronglyMeasurable M volume := hV.aestronglyMeasurable
  have hf : Measurable (fun p:ℝ×ℝ => (p.2:ℂ)^(vert η (w-p.1)-1)*W p.2) := by unfold vert; fun_prop
  have hi : Integrable (fun p:ℝ×ℝ=>H p.1 p.2) (volume.prod μ) := by
    apply hbase.norm.mono' (hM.comp_fst.mul hf.aestronglyMeasurable)
    have hx : ∀ᵐ p : ℝ×ℝ ∂volume.prod μ, 0<p.2 :=
      (Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=μ)).tendsto_ae.eventually (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ))))
    filter_upwards [hx] with p hp
    change ‖M p.1*((p.2:ℂ)^(vert η (w-p.1)-1)*W p.2)‖ ≤ ‖M p.1*((p.2:ℂ)^((η:ℂ)-1)*W p.2)‖
    simp [Complex.norm_cpow_eq_rpow_re_of_pos hp,vert]
  have heq (u:ℝ) : M u * mellin W (vert η (w-u)) = ∫ x in Ioi (0:ℝ), H u x := by
    unfold H mellin; rw [←integral_const_mul]; rfl
  change invTau*(∫ u:ℝ,M u*mellin W (vert η (w-u)))=_
  simp_rw [heq]
  rw [integral_integral_swap hi,←integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hxp : (x:ℂ)≠0 := ofReal_ne_zero.mpr hx.ne'
  have hH (u:ℝ) : H u x=((x:ℂ)^(vert (2*η) w-1)*W x)*((x:ℂ)^(-vert η u)*M u) := by
    unfold H
    have e : vert η (w-u)-1 = (vert (2*η) w-1)+(-vert η u) := by unfold vert; push_cast; ring
    rw [e,Complex.cpow_add _ _ hxp]; ring
  simp_rw [hH]
  rw [integral_const_mul]
  have hinv := mellinInv_mellin_eq η W hx hW hV hc.continuousAt
  change invTau*(∫u:ℝ,(x:ℂ)^(-vert η u)*M u) = W x at hinv
  change invTau*((_*W x)*_) = _*(W x*W x)
  rw [← hinv]
  ring

theorem bilinear_sumArgument (A G : ℝ → ℂ) (hA : Integrable A)
    (hG : Continuous G) {B:ℝ} (hb : ∀ v, ‖G v‖≤B) :
    (∫ u:ℝ, ∫ v:ℝ, A u*A v*G (u+v)) =
      ∫ t:ℝ, G t*(∫ u:ℝ, A u*A (t-u)) := by
  let F (p:ℝ×ℝ) := A p.1*A p.2*G (p.1+p.2)
  have hb0 := (norm_nonneg _).trans (hb 0)
  have hi : Integrable F := (hA.mul_prod hA).mul_bdd (hG.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
    (.of_forall fun p => hb (p.1+p.2))
  let f (u t:ℝ) := A u*A (t-u)*G t
  have ht (u:ℝ) : (∫ v:ℝ, F (u,v))=∫ t:ℝ, f u t := by
    rw [← integral_add_left_eq_self (f u) u]
    simp [F,f]
  have hprod : Integrable (fun p:ℝ×ℝ=>f p.1 p.2) := by
    have H := (measurePreserving_prod_neg_add (volume:Measure ℝ) volume).integrable_comp_of_integrable hi
    convert H using 1
    ext p
    simp [F,f,sub_eq_add_neg,add_comm]
  change (∫ u:ℝ, ∫ v:ℝ, F (u,v))=_
  simp_rw [ht]
  rw [integral_integral_swap hprod]
  apply integral_congr_ae
  exact .of_forall fun t => by
    dsimp [f]
    rw [integral_mul_const,mul_comm]

set_option maxHeartbeats 800000 in
theorem model_double_pair {W : ℝ → ℂ} {η : ℝ} (hW : Continuous W) (hM : MellinConvergent W η)
    (hV : VerticalIntegrable (mellin W) η)
    (hW2 : MellinConvergent (fun x=>W x*W x) (2*η:ℝ))
    {G : ℝ→ℂ} (hG : Continuous G) (hGi : Integrable G) {B : ℝ} (hB : ∀ t, ‖G t‖≤B)
    {S : ℂ} (hEval : ∀ x:ℝ, 0<x → W x≠0 →
        invTau*(∫ t:ℝ,(x:ℂ)^(vert (2*η) t)*G t)=S) :
    let M (u:ℝ) := mellin W (vert η u)
    invTau^2*(∫u:ℝ,∫v:ℝ,M u*M v*G (u+v)) =
      S*∫ x in Ioi (0:ℝ), (W x*W x)/(x:ℂ) := by
  intro M
  let U (x:ℝ) := W x*W x
  let H (t x:ℝ) := G t*((x:ℂ)^(vert (2*η) t-1)*U x)
  let μ := volume.restrict (Ioi (0:ℝ))
  have hf : Measurable (fun p:ℝ×ℝ => H p.1 p.2) := by unfold H vert U; fun_prop
  have hbase : Integrable (fun p:ℝ×ℝ => G p.1*((p.2:ℂ)^(((2*η:ℝ):ℂ)-1)*U p.2)) (volume.prod μ) := hGi.mul_prod hW2
  have hint : Integrable (fun p:ℝ×ℝ=>H p.1 p.2) (volume.prod μ) := by
    refine hbase.norm.mono' hf.aestronglyMeasurable ?_
    have hx : ∀ᵐ p:ℝ×ℝ ∂volume.prod μ, 0<p.2 :=
      (Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=μ)).tendsto_ae.eventually
        (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ))))
    filter_upwards [hx] with p hp
    dsimp [H]
    simp [vert,Complex.norm_cpow_eq_rpow_re_of_pos hp]
  have hEq (t:ℝ) : G t*mellin U (vert (2*η) t) = ∫ x in Ioi (0:ℝ), H t x := by
    rw [mellin, ← integral_const_mul]; rfl
  have hw (t:ℝ) : invTau*(G t*∫ u:ℝ,M u*M (t-u)) = G t * mellin U (vert (2*η) t) := by
    have eq : invTau * (∫u:ℝ,M u*M (t-u)) = mellin U (vert (2*η) t) := convolution_mellin hW hM hV t
    rw [← eq]; ring
  have hsum : invTau*(∫u:ℝ,∫v:ℝ,M u*M v*G (u+v)) = ∫ x in Ioi (0:ℝ), ∫ t:ℝ, H t x := by
    rw [bilinear_sumArgument M G hV hG hB, ← integral_const_mul, ← integral_integral_swap hint]
    exact integral_congr_ae (.of_forall fun t => (hw t).trans (hEq t))
  rw [pow_two,mul_assoc,hsum]
  rw [← integral_const_mul, ← integral_const_mul S]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx0 : (x:ℂ)≠0 := ofReal_ne_zero.mpr hx.ne'
  have hp (t:ℝ) : H t x = (U x / (x:ℂ)) * ((x:ℂ)^(vert (2*η) t)*G t) := by
    dsimp [H]
    rw [Complex.cpow_sub _ _ hx0,Complex.cpow_one]; ring
  simp_rw [hp]
  rw [integral_const_mul, mul_left_comm]
  by_cases hr : W x=0
  · simp [U,hr]
  · rw [hEval x hx hr]; ring

theorem model_line_bounds {a A B : ℝ} (ha : 0<a) (ha1 : a<1) {φ : ℝ→ℝ}
    (hs : ContDiff ℝ 4 φ) (hφ : Function.support φ ⊆ Icc A B) :
    let G (t:ℝ) := Model.D (vert a t)*mellin (fun v => (φ v:ℂ)) (vert a t)
    Continuous G ∧ Integrable G ∧ ∃ B : ℝ, ∀ t, ‖G t‖≤B := by
  intro G
  have hcont : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hr : (vert a t).re=a := by simp [vert]
    have hne : vert a t ≠ 1 := fun e => ha1.ne (by rw [←hr,e,Complex.one_re])
    have hD : ContinuousAt Model.D (vert a t) := (differentiableAt_riemannZeta hne).continuousAt.mul
      (Model.FP_analytic (hr.symm ▸ ha)).continuousAt
    have hM := (CompactMellin.compact_mellin_regular φ hs.continuous A B hφ (vert a t) (hr.symm ▸ ha)).2
    exact (hD.mul hM.continuousAt).comp (f:=vert a) (by unfold vert; fun_prop)
  obtain ⟨K,hK,hD⟩ := D_strip ha
  obtain ⟨L,hL,H⟩ := CompactMellin.compact_mellin_finite_decay 4 φ hs A B hφ a a ha le_rfl
  have hbd (t:ℝ) (ht:2≤|t|) : ‖G t‖≤ (4*K*L)/(1+t^2) := by
    have h1 := hD (vert a t) (by simp [vert]) (by simpa [vert] using ht)
    have h2 := H (vert a t) (by simp [vert])
    have him : (vert a t).im=t := by simp [vert]
    rw [him] at h1 h2
    change ‖Model.D _ * _‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
    have h : 0 < 1+|t| := by positivity
    rw [inv_pow,← div_eq_mul_inv,mul_div_assoc',div_le_div_iff₀ (pow_pos h _) (by positivity)]
    have h3 : (|t|+2)^2 ≤ 4*(1+|t|)^2 := by nlinarith [abs_nonneg t]
    have h4 : 1+t^2 ≤ (1+|t|)^2 := by nlinarith [sq_abs t,abs_nonneg t]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 (by positivity) (by positivity))
      (mul_nonneg hK.le hL.le)]
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(-2:ℝ)) (b:=2)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨hcont,integrable_of_decay hcont hbd,max M (4*K*L),fun t=>?_⟩
  by_cases ht : 2≤|t|
  · exact (hbd t ht).trans ((div_le_self (by positivity) (by nlinarith [sq_nonneg t])).trans (le_max_right ..))
  · exact (hM t (abs_le.mp (le_of_lt (lt_of_not_ge ht)))).trans (le_max_left ..)

end
end GouFixed
