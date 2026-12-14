import Conjectures.Tfc.Tf000.ShellAverages
import Conjectures.Tfc.Tf028.NewtonTail
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The original Newton potential has zero derivative at the center

F027 / G1.2. The actual original density bound and weak radial antitonicity
pay a uniform bound at every positive radius. The exact Newton split gives
a quadratic center remainder, hence a genuine zero Frechet derivative.
No value or continuity of the raw radial witness at zero, presumed center
derivative, or center second derivative is an input. The source second
derivative and Hessian extension remain separate consumers of a continuous
canonical density. All original strict admissible p/q regimes are retained.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonCenter

open TfcTf000.NewtonRadial TfcTf000.NewtonOriginal TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonTail TfcTf000.ShellAverages

/-- The original essential bound controls the raw radial density at every
positive radius. Its unconstrained value at zero is never used. -/
theorem solution_radial_density_bounded {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r > 0, 0 ≤ |w.radial r| ^ params.p ∧
      |w.radial r| ^ params.p ≤ K := by
  obtain ⟨K, hK, hb⟩ := hu.density_ae_bound hp
  refine ⟨K, hK, ?_⟩
  intro r hr
  refine ⟨Real.rpow_nonneg (abs_nonneg _) _, ?_⟩
  have hP : ∀ᵐ x ∂lebesgue params.N,
      ‖absPow params.p u x‖ ≤ K ∧ u x = w.radial ‖x‖ := hb.and w.ae_eq
  obtain ⟨x, hxstrip, hxP⟩ := exists_mem_innerStrip_of_ae hp.1 hr (half_pos hr)
    (by linarith : r / 2 < r) hP
  have hxlow : r - r / 2 < ‖x‖ := hxstrip.1
  have hxhigh : ‖x‖ < r := hxstrip.2
  have hxpos : 0 < ‖x‖ := by linarith
  have hle : |w.radial r| ^ params.p ≤ |w.radial ‖x‖| ^ params.p := by
    rw [abs_of_nonneg (w.nonnegative r hr), abs_of_nonneg (w.nonnegative ‖x‖ hxpos)]
    exact Real.rpow_le_rpow (w.nonnegative r hr)
      (w.antitone hxpos hr hxhigh.le) hp.p_pos.le
  have hbound : |w.radial ‖x‖| ^ params.p ≤ K := by
    simpa only [absPow, hxP.2, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (w.radial ‖x‖)) params.p)] using hxP.1
  exact hle.trans hbound

/-- The exact Newton split yields a quadratic center remainder from an actual
bounded nonnegative density, without assuming any center Taylor formula. -/
theorem radialPotential_center_bounds {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ s > 0, 0 ≤ rho s ∧ rho s ≤ K)
    {r : ℝ} (hr : 0 < r) :
    0 ≤ (∫ s in Ioi (0 : ℝ), s * rho s) / ((N : ℝ) - 2) - radialPotential N rho r ∧
      (∫ s in Ioi (0 : ℝ), s * rho s) / ((N : ℝ) - 2) - radialPotential N rho r ≤
        K * r ^ 2 / (2 * ((N : ℝ) - 2)) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hd : 0 < (N : ℝ) - 2 := sub_pos.mpr hNr
  have hmassnn : 0 ≤ radialMass N rho r := by
    rw [radialMass, intervalIntegral.integral_of_le hr.le]
    exact setIntegral_nonneg measurableSet_Ioc (fun s hs =>
      mul_nonneg (Real.rpow_nonneg hs.1.le _) (hb s hs.1).1)
  have htermnn : 0 ≤ r ^ (2 - (N : ℝ)) * radialMass N rho r :=
    mul_nonneg (Real.rpow_nonneg hr.le _) hmassnn
  have htermle : r ^ (2 - (N : ℝ)) * radialMass N rho r ≤
      ∫ s in (0 : ℝ)..r, s * rho s := by
    simp only [radialMass, intervalIntegral.integral_of_le hr.le]
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((hmass.mono_set Ioc_subset_Ioi_self).const_mul _)
      (htail.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    intro s hs
    have hp : r ^ (2 - (N : ℝ)) ≤ s ^ (2 - (N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hs.1 hs.2 (sub_nonpos.mpr hNr.le)
    have he : (2 - (N : ℝ)) + ((N : ℝ) - 1) = 1 := by ring
    have hpow : s ^ (2 - (N : ℝ)) * s ^ ((N : ℝ) - 1) = s := by
      rw [← Real.rpow_add hs.1, he, Real.rpow_one]
    calc
      _ ≤ s ^ (2 - (N : ℝ)) * (s ^ ((N : ℝ) - 1) * rho s) :=
        mul_le_mul_of_nonneg_right hp
          (mul_nonneg (Real.rpow_nonneg hs.1.le _) (hb s hs.1).1)
      _ = _ := by rw [← mul_assoc, hpow]
  have hKi : IntegrableOn (fun s : ℝ => s * K) (Ioc (0 : ℝ) r) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).1
      ((continuous_id.mul continuous_const).intervalIntegrable 0 r)
  have hlocalle : (∫ s in (0 : ℝ)..r, s * rho s) ≤ K * r ^ 2 / 2 := by
    calc
      _ ≤ ∫ s in (0 : ℝ)..r, s * K := by
        rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le]
        apply setIntegral_mono_on (htail.mono_set Ioc_subset_Ioi_self) hKi measurableSet_Ioc
        intro s hs
        exact mul_le_mul_of_nonneg_left (hb s hs.1).2 hs.1.le
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, integral_id]
        ring
  have hsplit : (∫ s in Ioi (0 : ℝ), s * rho s) - radialTail rho r =
      ∫ s in (0 : ℝ)..r, s * rho s := by
    simpa only [radialTail] using intervalIntegral.integral_Ioi_sub_Ioi htail hr.le
  have heq : (∫ s in Ioi (0 : ℝ), s * rho s) / ((N : ℝ) - 2) - radialPotential N rho r =
      ((∫ s in (0 : ℝ)..r, s * rho s) - r ^ (2 - (N : ℝ)) * radialMass N rho r) /
        ((N : ℝ) - 2) := by
    calc
      _ = (((∫ s in Ioi (0 : ℝ), s * rho s) - radialTail rho r) -
          r ^ (2 - (N : ℝ)) * radialMass N rho r) / ((N : ℝ) - 2) := by
        rw [radialPotential]
        ring
      _ = _ := by rw [hsplit]
  rw [heq]
  refine ⟨div_nonneg (sub_nonneg.mpr htermle) hd.le, ?_⟩
  calc
    _ ≤ (K * r ^ 2 / 2) / ((N : ℝ) - 2) :=
      div_le_div_of_nonneg_right (by linarith) hd.le
    _ = _ := by rw [div_div]

/-- Original inputs pay the quadratic remainder for the literal Gamma potential
on the whole original space, including the center. -/
theorem solution_potential_center_quadratic {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space params.N,
      ‖potential params u x - potential params u 0‖ ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨K, hK, hb⟩ := solution_radial_density_bounded hu hp w
  let C : ℝ := K / (2 * ((params.N : ℝ) - 2))
  have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hC : 0 ≤ C := div_nonneg hK (mul_nonneg (by norm_num) (sub_pos.mpr hNr).le)
  refine ⟨C, hC, ?_⟩
  intro x
  by_cases hx : x = 0
  · subst x
    simp only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, le_refl]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hbound := radialPotential_center_bounds hN
      (solution_radialMass_integrable hu hp hN w)
      (solution_radialTail_integrable hu hp hN w) hK hb hr
    rw [solution_potential_eq_newton hu hp hN ha w hx,
      solution_potential_origin_eq_newton hu hp hN ha w,
      norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg hbound.1]
    calc
      _ ≤ K * ‖x‖ ^ 2 / (2 * ((params.N : ℝ) - 2)) := hbound.2
      _ = _ := by dsimp only [C]; ring

/-- G1.2: the actual original potential has a genuine zero Frechet derivative
at zero. No origin value or smoothness of the raw radial witness is presumed. -/
theorem solution_potential_hasFDerivAt_zero {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    HasFDerivAt (potential params u) (0 : Space params.N →L[ℝ] ℝ) 0 := by
  obtain ⟨C, _, hb⟩ := solution_potential_center_quadratic hu hp hN ha w
  have hO : (fun x : Space params.N => potential params u x - potential params u 0)
      =O[𝓝 (0 : Space params.N)] (fun x => ‖x - 0‖ ^ (2 : ℕ)) := by
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨C, Eventually.of_forall (fun x => ?_)⟩
    simpa only [sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (norm_nonneg x) 2)] using hb x
  have hd := hO.hasFDerivAt (𝕜 := ℝ) (by norm_num : 1 < (2 : ℕ))
  simpa only [sub_add_cancel] using hd.add_const (potential params u 0)

/-- The radial derivative at the center is zero along every direction, derived
from the actual Frechet derivative of the unchanged original potential. -/
theorem solution_potential_hasDerivAt_zero {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (d : Space params.N) :
    HasDerivAt (fun t : ℝ => potential params u (t • d)) 0 0 := by
  have hline : HasDerivAt (fun t : ℝ => t • d) d 0 := by
    have hd : HasDerivAt (fun t : ℝ => t • d) ((1 : ℝ) • d) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const d
    simpa only [one_smul] using hd
  have hd := (solution_potential_hasFDerivAt_zero hu hp hN ha w).comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp only [zero_smul])
  simpa only [Function.comp_def, ContinuousLinearMap.zero_apply] using hd

/-- The literal derivative, rather than a defined slope, vanishes at the center. -/
theorem solution_potential_deriv_zero {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (d : Space params.N) :
    deriv (fun t : ℝ => potential params u (t • d)) 0 = 0 :=
  (solution_potential_hasDerivAt_zero hu hp hN ha w d).deriv

/-- The original own-P ground class consumes the center derivative with no
additional analytic premise. -/
theorem ground_potential_hasFDerivAt_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    HasFDerivAt (potential params u) (0 : Space params.N →L[ℝ] ℝ) 0 :=
  solution_potential_hasFDerivAt_zero hu.isSolution hu.isAdmissible hN ha w

end TfcTf000.NewtonCenter
