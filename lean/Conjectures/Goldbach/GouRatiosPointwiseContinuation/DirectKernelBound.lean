import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.EulerRight
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.KernelBounds
open scoped Topology
open Complex
open GouMainAnalytic GouReciprocalKernel
namespace GouDirectKernelBound
noncomputable section

theorem Z_bound {η:ℝ} (hη:0<η) (q:ℕ) {z:ℂ} (hz:1+η≤z.re) :
    ‖Z q z‖≤((1+η)/η)*GouEulerRight.boundConstant η := by
  have hh:=AnalyticNumberTheory.RiemannZeta.norm_riemannZeta_le_of_one_lt_re (show 1<z.re by linarith) z.im
  rw [Complex.re_add_im] at hh
  have hr : z.re/(z.re-1)≤(1+η)/η := by
    apply (div_le_div_iff₀ (by linarith) hη).mpr
    nlinarith
  rw [Z,norm_mul]
  exact mul_le_mul (hh.trans hr) (GouEulerRight.euler_bound hη q hz).1 (norm_nonneg _) (by positivity)

theorem invZetaQ_bound (hGRH:GouRatioBounds.GRH) {η:ℝ} (hη:0<η) :
    ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ) (z:ℂ), 1+η≤z.re → ‖invZetaQ q z‖≤K*(1+|z.im|) := by
  obtain ⟨K,hK,hInv⟩ := GoldbachSquareRatios.invZeta_bound_of_RH (grh_implies_rh hGRH)
    (1/4) 1 (by norm_num) (by norm_num)
  refine ⟨K*GouEulerRight.boundConstant η,by unfold GouEulerRight.boundConstant; positivity,?_⟩
  intro q z hz
  have hi : ‖GouReciprocalKernel.invZeta z‖≤K*(1+|z.im|) := by
    simpa only [GouReciprocalKernel.invZeta,GoldbachSquareRatios.invZeta,Real.rpow_one] using hInv z (by linarith)
  rw [invZetaQ,div_eq_mul_inv,norm_mul]
  calc
    _ ≤ (K*(1+|z.im|))*GouEulerRight.boundConstant η := mul_le_mul hi
      (GouEulerRight.euler_bound hη q hz).2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

def directPiece (q:ℕ) (a b s t:ℂ) : ℂ := Z q (a+b)*B q a b s t

theorem direct_bound (hGRH:GouRatioBounds.GRH) {η:ℝ} (hη:0<η) :
    ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ) (a b s t:ℂ), 1+η≤(a+b).re → 1+η≤(s+t).re →
      1+η≤(a+t).re → 1+η≤(b+s).re →
      ‖directPiece q a b s t‖≤K*(1+|(a+t).im|)*(1+|(b+s).im|) := by
  obtain ⟨K,hK,hInv⟩ := invZetaQ_bound hGRH hη
  let ZC : ℝ := ((1+η)/η)*GouEulerRight.boundConstant η
  have hZC : 0<ZC := by dsimp [ZC,GouEulerRight.boundConstant]; positivity
  refine ⟨ZC^2*K^2*GouEulerStrip.boundConstant,by unfold GouEulerStrip.boundConstant; positivity,?_⟩
  intro q a b s t hab hst hat hbs
  have h1:=Z_bound hη q hab
  have h2:=Z_bound hη q hst
  have h3:=hInv q (a+t) hat
  have h4:=hInv q (b+s) hbs
  have h5:=GouEulerStrip.A_norm_bound q a b s t (by linarith) (by linarith) (by linarith)
  unfold directPiece B
  simp only [norm_mul]
  calc
    _ ≤ ZC*(ZC*(K*(1+|(a+t).im|))*(K*(1+|(b+s).im|))*GouEulerStrip.boundConstant) := by gcongr
    _ = _ := by ring

end
end GouDirectKernelBound
