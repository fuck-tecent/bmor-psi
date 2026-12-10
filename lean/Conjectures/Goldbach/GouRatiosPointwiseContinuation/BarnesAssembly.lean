import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.BarnesKernel
open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GoldbachDensity
open GouIntegratedRatios GouBarnesKernel GouDoubleMellin GouContourIntegrand GouMainContours
namespace GouBarnesAssembly
noncomputable section

def shear:(ℝ×ℝ)≃ᵐ(ℝ×ℝ) where
  toFun p:=(p.2,-p.2+p.1)
  invFun p:=(p.1+p.2,p.1)
  left_inv p:=by rcases p with ⟨a,b⟩; simp
  right_inv p:=by rcases p with ⟨a,b⟩; simp
  measurable_toFun:=by change Measurable (fun p:ℝ×ℝ=>(p.2,-p.2+p.1)); fun_prop
  measurable_invFun:=by change Measurable (fun p:ℝ×ℝ=>(p.1+p.2,p.1)); fun_prop

theorem shear_preserving:MeasurePreserving shear volume volume :=
  measurePreserving_prod_neg_add_swap volume volume

def zline (η w:ℝ):ℂ:=(2*η:ℝ)+(w:ℂ)*I

def barnesIntegrand (η w u:ℝ):ℂ:=
  doubleMellin (point η u) (1+zline η w-point η u)*
    Complex.Gamma (1-point η u)*Complex.Gamma (point η u-zline η w)/Complex.Gamma (1-zline η w)

theorem transformed (q:ℕ) [NeZero q] {N η:ℝ} (hN:0<N) (hη:0<η) (hη1:η≤1/16) (w u:ℝ):
    weighted N q η (shear (w,u))=
      (N:ℂ)*((N/(q:ℝ):ℝ):ℂ)^(zline η w)*GouEulerKernel.D q (zline η w)*barnesIntegrand η w u := by
  have hq:0<(q:ℝ):=by exact_mod_cast NeZero.pos q
  have ht:point η (-u+w)=1+zline η w-point η u:=by
    unfold point zline
    push_cast
    ring
  have hz:point η u+point η (-u+w)-1=zline η w:=by rw [ht]; ring
  have hst:point η u+point η (-u+w)=1+zline η w:=by rw [ht]; ring
  change (N:ℂ)^(point η u+point η (-u+w))*doubleMellin (point η u) (point η (-u+w))*core q (point η u) (point η (-u+w))=_
  rw [core_eq q hη hη1 _ _ (point_re _ _) (point_re _ _),hz,hst,ht]
  rw [Complex.cpow_add _ _ (by exact_mod_cast hN.ne'),Complex.cpow_one,
    Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg hN.le hq.le,Complex.ofReal_natCast,Complex.cpow_neg]
  unfold barnesIntegrand
  rw [show 1-(1+zline η w-point η u)=point η u-zline η w by ring]
  ring

theorem inner (q:ℕ) [NeZero q] {N η:ℝ} (hN:0<N) (hη:0<η) (hη1:η≤1/16) (w:ℝ):
    (((1/(2*Real.pi):ℝ):ℂ))*(∫u:ℝ,weighted N q η (shear (w,u)))=
      (N:ℂ)*integrand (N/(q:ℝ)) q (zline η w) := by
  have hz:(zline η w).re=2*η:=by simp [zline]
  have hh:=GouBarnes.weighted_mellin_barnes hη hη1 hz
  change (((1/(2*Real.pi):ℝ):ℂ))*(∫u:ℝ,barnesIntegrand η w u)=_ at hh
  simp_rw [transformed q hN hη hη1]
  rw [integral_const_mul,mul_left_comm,hh]
  rw [integrand,GouSelectorTransform.M_eq (by rw [hz]; linarith)]
  ring

theorem weighted_eq_line (q:ℕ) [NeZero q] {N η:ℝ} (hN:0<N) (hη:0<η) (hη1:η≤1/16):
    (((1/(2*Real.pi):ℝ):ℂ))^2*(∫p:ℝ×ℝ,weighted N q η p)=
      (N:ℂ)*line (N/(q:ℝ)) (2*η) q := by
  have hint:=weighted_integrable hN hη hη1 q
  have hi:=shear_preserving.integrable_comp_of_integrable hint
  have he:=shear_preserving.integral_comp shear.measurableEmbedding (weighted N q η)
  rw [← he]
  change _= (N:ℂ)*((((1/(2*Real.pi):ℝ):ℂ))*(∫w:ℝ,integrand (N/(q:ℝ)) q (zline η w)))
  change Integrable (fun p:ℝ×ℝ=>weighted N q η (shear p)) (volume.prod volume) at hi
  change (((1/(2*Real.pi):ℝ):ℂ))^2*(∫p:ℝ×ℝ,weighted N q η (shear p) ∂(volume.prod volume))=_
  rw [integral_prod _ hi]
  rw [pow_two,mul_assoc,← integral_const_mul]
  simp_rw [inner q hN hη hη1]
  rw [integral_const_mul]
  ring

end
end GouBarnesAssembly
