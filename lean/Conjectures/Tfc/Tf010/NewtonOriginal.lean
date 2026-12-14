import Conjectures.Tfc.Tf004.SolutionPotential
import Conjectures.Tfc.Tf010.NewtonConvolution
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Original weak-radial solutions consume the exact Newton representation

F027 / G1.2. The original IsSolution and exact weak radial witness pay the
radial density equality, L1 density and local essential bounds using frozen
original solution theorems. These are outputs, not added function-space inputs.
Every original admissible p regime and all N>=3, alpha=2 are retained. The
actual potential and its Gamma normalization are unchanged. Derivative/tail
classification and full uniqueness remain separate original obligations.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonOriginal

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonConvolution

private theorem radialDensity_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    absPow params.p u =ᵐ[lebesgue params.N]
        (fun y => |w.radial ‖y‖| ^ params.p) ∧
      Integrable (fun y : Space params.N => |w.radial ‖y‖| ^ params.p) (lebesgue params.N) ∧
      ∀ x : Space params.N, ∃ R > 0, ∃ K ≥ 0,
        ∀ᵐ y ∂lebesgue params.N,
          y ∈ Metric.ball x R → ‖|w.radial ‖y‖| ^ params.p‖ ≤ K := by
  have hrep : absPow params.p u =ᵐ[lebesgue params.N]
      (fun y => |w.radial ‖y‖| ^ params.p) := by
    filter_upwards [w.ae_eq] with y hy
    simp only [absPow, hy]
  refine ⟨hrep, (hu.density_integrable hp).congr hrep, ?_⟩
  intro x
  obtain ⟨R, hR, K, hK, hb⟩ := hu.density_locally_bounded hp x
  refine ⟨R, hR, K, hK, ?_⟩
  filter_upwards [hb, hrep] with y hy hyeq hball
  rw [← hyeq]
  exact hy hball

set_option maxHeartbeats 900000 in
/-- G1.2 at a nonzero point for an actual original weak-radial solution. -/
theorem solution_potential_eq_newton {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    {x : Space params.N} (hx : x ≠ 0) :
    potential params u x =
      radialPotential params.N (fun r => |w.radial r| ^ params.p) ‖x‖ := by
  obtain ⟨hrep, hrho, hlocal⟩ := radialDensity_inputs (params := params) (u := u) hu hp w
  exact potential_eq_radialPotential_of_ae_radial (params := params) (u := u) (rho := fun r => |w.radial r| ^ params.p) hN ha hrep hrho hx (hlocal x)

set_option maxHeartbeats 900000 in
/-- The origin formula is also paid by original inputs, without an origin-bound
premise or a prescribed Newton value. -/
theorem solution_potential_origin_eq_newton {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    potential params u 0 =
      (∫ s in Ioi (0 : ℝ), s * (|w.radial s| ^ params.p)) / ((params.N : ℝ) - 2) := by
  obtain ⟨hrep, hrho, hlocal⟩ := radialDensity_inputs (params := params) (u := u) hu hp w
  calc
    potential params u 0 = ∫ s in Ioi (0 : ℝ), s ^ (params.N - 1) *
        (kernelShell params.N 0 s * (|w.radial s| ^ params.p)) :=
      potential_eq_polar_of_ae_radial (params := params) (u := u) (rho := fun r => |w.radial r| ^ params.p) hN ha hrep hrho (hlocal 0)
    _ = TfcTf000.SmallSetInteraction.densityPotential params.N 2
        (fun y => |w.radial ‖y‖| ^ params.p) 0 :=
      (densityPotential_eq_polar (N := params.N) (x := 0) (rho := fun r => |w.radial r| ^ params.p) hN hrho (hlocal 0)).symm
    _ = _ := densityPotential_origin (rho := fun s => |w.radial s| ^ params.p)
      hN hrho (hlocal 0)

/-- The original TF-002 ground class consumes G1.2 with no added analytic premise. -/
theorem ground_potential_eq_newton {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) {x : Space params.N} (hx : x ≠ 0) :
    potential params u x =
      radialPotential params.N (fun r => |w.radial r| ^ params.p) ‖x‖ :=
  solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx

end TfcTf000.NewtonOriginal
