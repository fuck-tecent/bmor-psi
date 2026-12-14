import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.MellinDDef
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.DirPrime

/-!
# Mellin transform of the prime Laplace series minus its leading term

For real part greater than one the identity follows by integration. Its
continuation is analytic near the positive real axis, as needed for Landau's
argument. The last theorem transfers the identity to the larger half-plane
once the actual integral is known to be analytic there.
-/

noncomputable section
open Complex
namespace CesOsc

theorem analyticAt_tailP {z : ℂ} (_hz : 0 < z.re) : AnalyticAt ℂ tailP z :=
  analyticAt_mellTail_P z

theorem good01_D (z : ℂ) (hz : 1 < z.re) : good01 D z :=
  (MellinDDef.mellin hz (mell_P hz)).1

theorem mellDCont_eq_mell01_D (z : ℂ) (hz : 1 < z.re) : mellDCont z = mell01 D z :=
  (MellinDDef.mellin hz (mell_P hz)).2

theorem mell01_D_eq (z : ℂ) (hz : 1 < z.re) :
    mell01 D z = -Gamma z * logDeriv riemannZeta z - 1 / (z - 1) - tailP z :=
  (mellDCont_eq_mell01_D z hz).symm.trans (MellinDDef.cont_eq hz)

theorem analyticAt_mellDCont_pos (x : ℝ) (hx : 0 < x) :
    AnalyticAt ℂ mellDCont (x : ℂ) :=
  MellinDDef.analytic hx (MellinDReal.zeta_reg_nonzero hx) (analyticAt_mellTail_P _)

theorem analyticAt_mellDCont_real (x : ℝ) (hx : 1 / 2 < x) :
    AnalyticAt ℂ mellDCont (x : ℂ) :=
  analyticAt_mellDCont_pos x (lt_trans (by norm_num) hx)

theorem mell01_D_mul_zeta (z : ℂ) (hz : 1 < z.re) :
    (mell01 D z + 1 / (z - 1) + tailP z) * riemannZeta z =
      -Gamma z * deriv riemannZeta z :=
  MellinDDef.clear (by intro h1; simp [h1] at hz)
    (MellinDDef.clear_reg_one hz (mellDCont_eq_mell01_D z hz))

theorem mell01_D_mul_zeta_of_analytic
    (h : ∀ z : ℂ, 1 / 2 < z.re → AnalyticAt ℂ (mell01 D) z)
    {z : ℂ} (hz : 1 / 2 < z.re) (hz1 : z ≠ 1) :
    (mell01 D z + 1 / (z - 1) + tailP z) * riemannZeta z =
      -Gamma z * deriv riemannZeta z :=
  MellinDDef.clear hz1 (MellinDDef.clear_reg h (fun _ => analyticAt_tailP)
    mellDCont_eq_mell01_D hz)

end CesOsc
