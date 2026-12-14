import Conjectures.Tfc.Tf006.P2FractionalTraceC1Localized
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The actual compact original plasma source is C1

F044 / TF006, original consumer Section 6. The strictly superlinear
positive-part power has a genuine derivative at its zero threshold.
Composition with the already paid original potential C1 result therefore
pays C1 and bounded derivative of the actual compact plasma density.
No regularity of the original source is a theorem premise.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def plasmaNonlinearity (kappa : ℝ) (t : ℝ) : ℝ :=
  max t 0 ^ kappa

private theorem plasmaNonlinearity_hasDerivAt_nonzero {kappa x : ℝ}
    (hk : 1 < kappa) (hx : x ≠ 0) :
    HasDerivAt (plasmaNonlinearity kappa) (kappa * max x 0 ^ (kappa - 1)) x := by
  by_cases hxp : 0 < x
  · have he : plasmaNonlinearity kappa =ᶠ[𝓝 x] (fun t : ℝ => t ^ kappa) := by
      filter_upwards [Ioi_mem_nhds hxp] with t ht
      have htpos : (0 : ℝ) < t := Set.mem_Ioi.mp ht
      simp only [plasmaNonlinearity, max_eq_left htpos.le]
    have hd := (Real.hasDerivAt_rpow_const (x := x) (p := kappa) (Or.inl hx)).congr_of_eventuallyEq he
    simpa only [max_eq_left hxp.le] using hd
  · have hxn : x < 0 := lt_of_le_of_ne (le_of_not_gt hxp) hx
    have he : plasmaNonlinearity kappa =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hxn] with t ht
      have htneg : t < (0 : ℝ) := Set.mem_Iio.mp ht
      simp only [plasmaNonlinearity, max_eq_right htneg.le,
        Real.zero_rpow (by linarith : kappa ≠ 0)]
    have hd := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he
    simpa only [max_eq_right hxn.le, Real.zero_rpow (by linarith : kappa - 1 ≠ 0),
      mul_zero] using hd

/-- The literal positive-part nonlinearity has a genuine derivative even at zero. -/
theorem plasmaNonlinearity_hasDerivAt {kappa : ℝ} (hk : 1 < kappa) (x : ℝ) :
    HasDerivAt (plasmaNonlinearity kappa) (kappa * max x 0 ^ (kappa - 1)) x := by
  have hc : Continuous (plasmaNonlinearity kappa) := by
    exact (continuous_id.max continuous_const).rpow_const
      (fun _ => Or.inr (by linarith : 0 ≤ kappa))
  have hD : Continuous (fun t : ℝ => kappa * max t 0 ^ (kappa - 1)) :=
    continuous_const.mul ((continuous_id.max continuous_const).rpow_const
      (fun _ => Or.inr (by linarith : 0 ≤ kappa - 1)))
  exact hasDerivAt_of_hasDerivAt_of_ne' (x := 0)
    (fun t ht => plasmaNonlinearity_hasDerivAt_nonzero hk ht)
    hc.continuousAt hD.continuousAt x

/-- Strictly superlinear positive-part power is globally C1, including its threshold. -/
theorem plasmaNonlinearity_contDiff_one {kappa : ℝ} (hk : 1 < kappa) :
    ContDiff ℝ 1 (plasmaNonlinearity kappa) := by
  have hderiv : deriv (plasmaNonlinearity kappa) =
      (fun t : ℝ => kappa * max t 0 ^ (kappa - 1)) := by
    funext t
    exact (plasmaNonlinearity_hasDerivAt hk t).deriv
  refine contDiff_one_iff_deriv.mpr ⟨fun t =>
    (plasmaNonlinearity_hasDerivAt hk t).differentiableAt, ?_⟩
  rw [hderiv]
  exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inr (by linarith : 0 ≤ kappa - 1)))

/-- Every original ground has a genuine compact C1 source across its free boundary. -/
theorem ground_plasmaDensity_contDiff_one {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) : ContDiff ℝ 1 (plasmaDensity (params := params) w) := by
  have hV : ContDiff ℝ 1 (fun x : Space params.N => potential params u x - 1) :=
    (ground_potential_contDiff_one hp w hu).sub
      (contDiff_const : ContDiff ℝ 1 (fun _ : Space params.N => (1 : ℝ)))
  have hc := (plasmaNonlinearity_contDiff_one hp.exponent_gt_one).comp hV
  have he : (plasmaNonlinearity (plasmaExponent params.q) ∘
      (fun x : Space params.N => potential params u x - 1)) =
      plasmaDensity (params := params) w := by
    funext x
    exact (plasmaDensity_eq_positivePart w hu hp.p_eq_two x).symm
  rw [he] at hc
  exact hc

/-- The actual compact source's continuous Frechet derivative has a global finite bound. -/
theorem ground_plasmaDensity_fderiv_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ (plasmaDensity (params := params) w) x‖ ≤ C := by
  have hc := ground_plasmaDensity_contDiff_one hp w hu
  have hcompact : HasCompactSupport (fderiv ℝ (plasmaDensity (params := params) w)) :=
    (plasmaDensity_hasCompactSupport (params := params) w).fderiv ℝ
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous (hc.continuous_fderiv one_ne_zero)
  exact ⟨C, (norm_nonneg (fderiv ℝ (plasmaDensity (params := params) w) 0)).trans (hC 0), hC⟩

/-- The actual original compact source is globally Lipschitz; no input modulus is assumed. -/
theorem ground_plasmaDensity_lipschitz {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Space params.N,
      ‖plasmaDensity (params := params) w x - plasmaDensity (params := params) w y‖ ≤
        C * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (plasmaDensity_hasCompactSupport (params := params) w)
    (ground_plasmaDensity_contDiff_one hp w hu) one_ne_zero
  refine ⟨(C : ℝ), C.property, fun x y => ?_⟩
  simpa only [dist_eq_norm] using hC.dist_le_mul x y

end TfcTf000.P2Fractional
