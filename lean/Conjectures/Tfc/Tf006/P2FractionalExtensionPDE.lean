import Conjectures.Tfc.Tf006.P2FractionalSpatialConvolution
import Conjectures.Tfc.Tf006.P2FractionalSecondHeight
import Conjectures.Tfc.Tf006.P2FractionalConormalFlux
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The actual original fundamental convolution satisfies the weighted PDE

F044 / TF006, CS Section 2.2 and the extension equation consumed by
CGHMV Section 3. The literal spatial Laplacian, literal second height
derivative and literal first height derivative have all been obtained
from genuinely finite rows. Integrability pays the exact sum exchanges.
No prescribed extension, PDE, energy or target comparison is assumed.
-/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open RadialBoundary

theorem rieszExtension_weighted_PDE {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Δ (fun w : Space N => rieszExtension alpha rho w y) x +
      deriv (deriv (fun t : ℝ => rieszExtension alpha rho x t)) y +
      (1 - alpha) / y * deriv (fun t : ℝ => rieszExtension alpha rho x t) y = 0 := by
  have hL := rieszExtension_laplacian_spatial ha haN hrho x hy
  have h2 := extendedRieszHeightSecondDerivative_row_integrable ha haN hrho x hy
  have h1 := (rieszExtension_hasDerivAt_height ha haN hrho x hy).1
  have h3 := h1.const_mul ((1 - alpha) / y)
  have h12 : Integrable (fun z : Space N =>
      Δ (fun w : Space N => extendedRieszKernel N alpha w y) (x - z) * rho z +
      extendedRieszHeightSecondDerivative N alpha (x - z) y * rho z) (lebesgue N) := by
    convert hL.1.add h2 using 1 <;> rfl
  rw [hL.2, rieszExtension_second_deriv_height ha haN hrho x hy,
    rieszExtension_deriv_height ha haN hrho x hy]
  rw [← integral_const_mul, ← integral_add hL.1 h2, ← integral_add h12 h3]
  have he : (fun z : Space N =>
      Δ (fun w : Space N => extendedRieszKernel N alpha w y) (x - z) * rho z +
      extendedRieszHeightSecondDerivative N alpha (x - z) y * rho z +
      (1 - alpha) / y * (extendedRieszHeightDerivative N alpha (x - z) y * rho z)) =
      fun _ : Space N => (0 : ℝ) := by
    funext z
    have hk := extendedRieszKernel_weighted_PDE N alpha (x - z) hy
    rw [extendedRieszKernel_second_deriv_height N alpha (x - z) hy,
      extendedRieszKernel_deriv_height N alpha (x - z) hy] at hk
    calc
      _ = (Δ (fun w : Space N => extendedRieszKernel N alpha w y) (x - z) +
        extendedRieszHeightSecondDerivative N alpha (x - z) y +
        (1 - alpha) / y * extendedRieszHeightDerivative N alpha (x - z) y) * rho z := by ring
      _ = 0 := by rw [hk, zero_mul]
  rw [he]
  simp

/-- Every original ground, with its actual canonical density, has the genuine PDE. -/
theorem ground_rieszExtension_weighted_PDE {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (x : Space params.N) {y : ℝ} (hy : 0 < y) :
    Δ (fun z : Space params.N => rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x +
      deriv (deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) x t)) y +
      (1 - params.alpha) / y *
        deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y = 0 :=
  rieszExtension_weighted_PDE hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp.p_eq_two) x hy

end TfcTf000.P2Fractional
