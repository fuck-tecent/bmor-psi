import Conjectures.Tfc.Tf000
import Conjectures.Tfc.Tf001.ShellInteraction

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Exact local cost of removing a measurable shell

F025 supplies the local counterpart of the frozen F018 interaction identity.
No sign or global bound is imposed on the original real L2/Lq profile. The
removed L2 mass criterion below proves nontriviality of the actual competitor;
its eventual satisfaction for shrinking shells is a separate limit consumer.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace TfcTf000.InnerShell

theorem integral_absPow_remove {N : ℕ} {u : Profile N} {r : ℝ} (hr : r ≠ 0)
    (hi : Integrable (absPow r u) (lebesgue N))
    {S : Set (Space N)} (hS : MeasurableSet S) :
    (∫ x, absPow r (Sᶜ.indicator u) x ∂lebesgue N) =
      (∫ x, absPow r u x ∂lebesgue N) - ∫ x in S, absPow r u x ∂lebesgue N := by
  rw [absPow_indicator r hr, integral_indicator hS.compl, setIntegral_compl hS hi]

theorem massL2_remove {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) {S : Set (Space params.N)}
    (hS : MeasurableSet S) :
    massL2 (Sᶜ.indicator u) = massL2 u - ∫ x in S, |u x| ^ 2 ∂lebesgue params.N := by
  have hi : Integrable (absPow (2 : ℝ) u) (lebesgue params.N) := by
    change Integrable (fun x => |u x| ^ (2 : ℝ)) (lebesgue params.N)
    simpa only [Real.rpow_two] using hu.massL2_integrable
  simpa only [absPow, Real.rpow_two, massL2] using
    integral_absPow_remove (by norm_num : (2 : ℝ) ≠ 0) hi hS

theorem localLq_remove {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    {S : Set (Space params.N)} (hS : MeasurableSet S) :
    localLq params.q (Sᶜ.indicator u) = localLq params.q u -
      ∫ x in S, absPow params.q u x ∂lebesgue params.N :=
  integral_absPow_remove hp.q_pos.ne' (hu.localLq_integrable hp.q_pos) hS

theorem localEnergy_remove {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    {S : Set (Space params.N)} (hS : MeasurableSet S) :
    localEnergy params (Sᶜ.indicator u) - localEnergy params u =
      -(∫ x in S, |u x| ^ 2 / 2 + absPow params.q u x / params.q ∂lebesgue params.N) := by
  rw [localEnergy, massL2_remove hu hS, localLq_remove hu hp hS, localEnergy]
  rw [integral_add (hu.massL2_integrable.integrableOn.div_const 2)
    ((hu.localLq_integrable hp.q_pos).integrableOn.div_const params.q),
    integral_div, integral_div]
  ring

/-- Small removed mass leaves a nonzero actual original-domain competitor. -/
theorem remove_nonzero_of_mass_lt {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) {S : Set (Space params.N)}
    (hS : MeasurableSet S)
    (hlt : (∫ x in S, |u x| ^ 2 ∂lebesgue params.N) < massL2 u) :
    NonzeroAE (Sᶜ.indicator u) := by
  intro hz
  have hmzero := (hu.indicator hS.compl).massL2_eq_zero_iff.mpr hz
  rw [massL2_remove hu hS] at hmzero
  exact (sub_pos.mpr hlt).ne' hmzero

/-- The actual original removed profiles eventually remain nonzero whenever
their removed L2 mass tends to zero. No ground-state positivity ball is assumed. -/
theorem eventually_remove_admissible_nonzero
    {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hnz : NonzeroAE u)
    {ι : Type*} {L : Filter ι} {S : ι → Set (Space params.N)}
    (hS : ∀ᶠ i in L, MeasurableSet (S i))
    (hlim : Tendsto (fun i => ∫ x in S i, |u x| ^ 2 ∂lebesgue params.N) L (𝓝 0)) :
    ∀ᶠ i in L, AdmissibleFunction params ((S i)ᶜ.indicator u) ∧
      NonzeroAE ((S i)ᶜ.indicator u) := by
  have hlt : ∀ᶠ i in L, (∫ x in S i, |u x| ^ 2 ∂lebesgue params.N) < massL2 u :=
    hlim.eventually (eventually_lt_nhds (hu.massL2_pos hnz))
  filter_upwards [hS, hlt] with i hSi hi
  exact ⟨hu.indicator hSi.compl, remove_nonzero_of_mass_lt hu hSi hi⟩

end TfcTf000.InnerShell
