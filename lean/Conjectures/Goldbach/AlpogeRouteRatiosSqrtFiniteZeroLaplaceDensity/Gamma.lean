import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity.Basic
import Conjectures.Goldbach.GmDirichletZeroCount
/- The Gauss series used below is GammaSolution.digamma_eq_gaussSum, public
GmDirichletZeroCount.lean, blob e8e5b889. Integrating its reciprocal
differences gives the density with the frozen factor of two. -/
namespace ZeroLaplace
open Complex Set MeasureTheory
open Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution
noncomputable section

def bterm (b d : ℝ) (n : ℕ) (u : ℝ) :=
  (Real.exp (-b*u)-Real.exp (-d*u))*Real.exp (-2*u)^n
def zc (b y : ℝ) := ((b:ℂ)+(y:ℂ)*I)/2

lemma bseries (b d : ℝ) {u : ℝ} (hu : 0<u) :
    HasSum (fun n => bterm b d n u) (density b d u) := by
  have h := hasSum_geometric_of_lt_one (Real.exp_nonneg (-2*u))
    (Real.exp_lt_one_iff.mpr (by linarith : -2*u<0))
  simpa only [bterm,density,div_eq_mul_inv,one_div] using (h.mul_left (Real.exp (-b*u)-Real.exp (-d*u)))

lemma split_bterm (b d y : ℝ) (n : ℕ) (u : ℝ) :
    phase y u*(bterm b d n u:ℂ) = kernel (b+2*n) y u-kernel (d+2*n) y u := by
  have e (a : ℝ) : Real.exp (-(a+2*n)*u) = Real.exp (-a*u)*Real.exp (-2*u)^n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [← phase_damp,← phase_damp,e,e]
  simp only [bterm,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

lemma half_inv (b y : ℝ) (n : ℕ) :
    ((n:ℂ)+zc b y)⁻¹/2 = (((b+2*n:ℝ):ℂ)+(y:ℂ)*I)⁻¹ := by
  have hz : (((b+2*n:ℝ):ℂ)+(y:ℂ)*I) = 2*((n:ℂ)+zc b y) := by
    dsimp only [zc]; push_cast; ring
  rw [hz,mul_inv_rev,div_eq_mul_inv]

theorem gamma_fourier {b d : ℝ} (hb : 0<b) (hbd : b≤d) (hmax : d-b≤5/2) (y : ℝ) :
    (∫ u in Ioi (0:ℝ), phase y u*(density b d u:ℂ)) =
      (Complex.digamma (zc d y)-Complex.digamma (zc b y))/2 := by
  let F (n : ℕ) (u : ℝ) := phase y u*(bterm b d n u:ℂ)
  let μ := volume.restrict (Ioi (0:ℝ))
  have hU : ∀ᵐ u ∂μ, 0<u := ae_restrict_mem (μ:=volume) measurableSet_Ioi
  have hdom : ∀ n, ∀ᵐ u ∂μ, ‖F n u‖ ≤ bterm b d n u := by
    intro n
    filter_upwards [hU] with u hu
    have hnum : 0≤Real.exp (-b*u)-Real.exp (-d*u) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hbd) hu.le]))
    have hnn : 0≤bterm b d n u := mul_nonneg hnum (pow_nonneg (Real.exp_nonneg _) _)
    simp only [F,norm_mul,phase_norm,one_mul,Complex.norm_of_nonneg hnn,le_refl]
  have hsum : ∀ᵐ u ∂μ, HasSum (fun n => bterm b d n u) (density b d u) := hU.mono fun _ hu => bseries b d hu
  have hbound : Integrable (fun u => ∑' n, bterm b d n u) μ :=
    (density_integrable hb hbd hmax).congr (hsum.mono fun _ hu => hu.tsum_eq.symm)
  have hlim := hasSum_integral_of_dominated_convergence (μ:=μ) (bterm b d)
    (fun n => (show Measurable (F n) by unfold F phase bterm; fun_prop).aestronglyMeasurable)
    hdom (hsum.mono fun _ hu => hu.summable) hbound
    (hsum.mono (fun u hu => (Complex.hasSum_ofReal.mpr hu).mul_left (phase y u)))
  have hd : 0<d := hb.trans_le hbd
  have hr (v : ℝ) : (zc v y).re = v/2 := by simp [zc,Complex.mul_re]
  have hB := summable_gaussTerm (ne_neg_natCast_of_mem (by rw [hr]; positivity : 0<(zc b y).re))
  have hD := summable_gaussTerm (ne_neg_natCast_of_mem (by rw [hr]; positivity : 0<(zc d y).re))
  have hi (n : ℕ) : (∫ u, F n u ∂μ) = (gaussTerm (zc d y) n-gaussTerm (zc b y) n)/2 := by
    change (∫ u in Ioi (0:ℝ), phase y u*(bterm b d n u:ℂ)) = _
    simp_rw [split_bterm]
    have hb' : 0<b+2*n := by positivity
    have hd' : 0<d+2*n := by positivity
    rw [integral_sub (kernel_intg hb' _) (kernel_intg hd' _),kernel_int hb',kernel_int hd',
      ← half_inv,← half_inv]
    unfold gaussTerm
    ring
  have hs := (hD.hasSum.sub hB.hasSum).div_const (2:ℂ)
  have heq : (∫ u, phase y u*(density b d u:ℂ) ∂μ) =
      ((∑' n,gaussTerm (zc d y) n)-(∑' n,gaussTerm (zc b y) n))/2 := by
    apply hlim.unique
    simpa only [hi] using hs
  rw [heq,digamma_eq_gaussSum (by rw [hr]; positivity),digamma_eq_gaussSum (by rw [hr]; positivity)]
  unfold Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution.gaussSum
  ring
end
end ZeroLaplace
