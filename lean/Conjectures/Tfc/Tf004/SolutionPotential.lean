import Conjectures.Tfc.Tf001
import Conjectures.Tfc.Tf004.SolutionRegularityLower
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The literal potential of every original nonnegative solution

F035 composes the paid original solution regularity with the frozen generic
potential theorems. The full original parameter range is retained. No lower
integrability, global bound, origin bound, compact support, radiality or
interior smoothness premise is added to the original solution consumers.
The final decay result takes only the existing weak radial witness in
addition to the original inputs. No Newton identity or uniqueness is claimed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.IsSolution

/-- The literal source density belongs to L1 for every admissible original
parameter, reusing the existing p>2 interpolation and p=2 mass branches. -/
theorem density_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    Integrable (absPow params.p u) (lebesgue params.N) := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · exact hu.density_integrable_of_p_lt_two hp hp2
  · rw [hp2]
    change Integrable (fun x => |u x| ^ (2 : ℝ)) (lebesgue params.N)
    simpa only [Real.rpow_two] using hu.1.massL2_integrable
  · exact TfcTf000.RadialBoundary.density_integrable hp hu.1 hp2

/-- Essential boundedness of the actual density follows from the already
proved original solution bound, without a finite ambient measure. -/
theorem density_memLp_top {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    MemLp (absPow params.p u) ∞ (lebesgue params.N) := by
  have h := (hu.memLp_top hp).norm_rpow_div (ENNReal.ofReal params.p)
  change MemLp (fun x => |u x| ^ params.p) ∞ (lebesgue params.N)
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.p_pos.le,
    ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] using h

/-- A finite essential density bound is derived, rather than assumed. -/
theorem density_ae_bound {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ y ∂lebesgue params.N, ‖absPow params.p u y‖ ≤ K := by
  have hess : eLpNormEssSup (absPow params.p u) (lebesgue params.N) < ⊤ := by
    have hm := hu.density_memLp_top hp
    simpa only [eLpNorm_exponent_top hm.aestronglyMeasurable] using hm.eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.1 hess
  refine ⟨(C : ℝ), C.coe_nonneg, ?_⟩
  filter_upwards [hC] with y hy
  simpa only [coe_nnnorm] using (NNReal.coe_le_coe.mpr hy)

/-- Every point, including the origin, has the local a.e. density bound
required by the frozen generic theorem. This is an output of original inputs. -/
theorem density_locally_bounded {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (x : Space params.N) :
    ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue params.N, y ∈ Metric.ball x R → ‖absPow params.p u y‖ ≤ K := by
  obtain ⟨K, hK, hb⟩ := hu.density_ae_bound hp
  exact ⟨1, zero_lt_one, K, hK, hb.mono (fun _ hy _ => hy)⟩

/-- The original integral is genuinely finite at every point. The chosen
zero value of the kernel at its null singular point is unchanged. -/
theorem potential_row_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (x : Space params.N) :
    Integrable (fun y => rieszKernel params.N params.alpha (x - y) *
      absPow params.p u y) (lebesgue params.N) :=
  TfcTf000.PotentialRegularity.densityPotential_row_integrable hp.1 hp.alpha_pos hp.alpha_lt_N
    (hu.density_integrable hp) (hu.density_locally_bounded hp x)

/-- Continuity of the canonical literal potential for every original solution.
No continuity of the chosen profile representative is presumed. -/
theorem potential_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    Continuous (potential params u) := by
  apply continuous_iff_continuousAt.2
  intro x
  change ContinuousAt
    (TfcTf000.SmallSetInteraction.densityPotential params.N params.alpha (absPow params.p u)) x
  exact TfcTf000.PotentialRegularity.densityPotential_continuousAt hp.1 hp.alpha_pos hp.alpha_lt_N
    (hu.density_integrable hp) (hu.density_locally_bounded hp x)

/-- The actual source density is nonzero in the a.e. quotient. -/
theorem density_nonzeroAE {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    NonzeroAE (absPow params.p u) := by
  intro hrho
  apply hu.2.2.1
  filter_upwards [hrho] with x hx
  change u x = 0
  change |u x| ^ params.p = 0 at hx
  by_contra hux
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hux) params.p).ne' hx

/-- The finite original density mass is strictly positive. -/
theorem density_integral_pos {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    0 < ∫ y, absPow params.p u y ∂lebesgue params.N := by
  have hnn (y : Space params.N) : 0 ≤ absPow params.p u y :=
    Real.rpow_nonneg (abs_nonneg (u y)) params.p
  have hzero : (∫ y, absPow params.p u y ∂lebesgue params.N) ≠ 0 := by
    intro hz
    exact hu.density_nonzeroAE hp ((integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall hnn) (hu.density_integrable hp)).1 hz)
  exact lt_of_le_of_ne (integral_nonneg hnn) hzero.symm

/-- At every point, strict potential positivity follows from the actual finite
row and nonzero density, with the singular singleton explicitly excluded a.e. -/
theorem potential_pos {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (x : Space params.N) :
    0 < potential params u x := by
  letI : Nonempty (Fin params.N) := ⟨⟨0, hp.N_pos⟩⟩
  have hnn (y : Space params.N) : 0 ≤ rieszKernel params.N params.alpha (x - y) *
      absPow params.p u y :=
    mul_nonneg (rieszKernel_nonneg hp.alpha_pos hp.alpha_lt_N _)
      (Real.rpow_nonneg (abs_nonneg (u y)) params.p)
  have hVnn : 0 ≤ potential params u x := integral_nonneg hnn
  have hVne : potential params u x ≠ 0 := by
    intro hz
    have hzero : (fun y => rieszKernel params.N params.alpha (x - y) * absPow params.p u y)
        =ᵐ[lebesgue params.N] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn)
        (hu.potential_row_integrable hp x)).1 hz
    have haway : ∀ᵐ y ∂lebesgue params.N, y ≠ x := by
      simpa only [lebesgue] using (volume : Measure (Space params.N)).ae_ne x
    apply hu.density_nonzeroAE hp
    filter_upwards [hzero, haway] with y hy hyx
    change absPow params.p u y = 0
    change rieszKernel params.N params.alpha (x - y) * absPow params.p u y = 0 at hy
    have hxy : x - y ≠ 0 := fun h => hyx (sub_eq_zero.mp h).symm
    have hK := rieszKernel_pos_of_ne_zero hp.alpha_pos hp.alpha_lt_N hxy
    exact (mul_eq_zero.mp hy).resolve_left hK.ne'
  exact lt_of_le_of_ne hVnn hVne.symm

/-- The unchanged weak radial witness pays the existing essential-tail decay
criterion once the genuine original density L1 has been derived. -/
theorem potential_tendsto_zero_of_weakRadial {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    Tendsto (potential params u) (cocompact (Space params.N)) (𝓝 0) := by
  change Tendsto
    (TfcTf000.SmallSetInteraction.densityPotential params.N params.alpha (absPow params.p u))
    (cocompact (Space params.N)) (𝓝 0)
  exact TfcTf000.PotentialRegularity.densityPotential_tendsto_zero hp.1 hp.alpha_pos hp.alpha_lt_N
    (hu.density_integrable hp) (w.density_tail_small hp.1 hp.p_pos.le (hu.density_integrable hp))

end TfcTf000.IsSolution
