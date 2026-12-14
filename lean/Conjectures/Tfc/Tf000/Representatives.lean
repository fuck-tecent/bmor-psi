import Conjectures.Tfc.Tf000.EquationEquivalence
import Mathlib.MeasureTheory.Group.Integral

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Almost-everywhere representatives and original translation consumers

Claim TfcTf000-F011-representatives-and-translations, source interface WD-05.
All functionals and classes are the frozen original definitions. The a.e.
and translation bridges hold on the full real function class; no extra HLS,
regularity, mass, sign or finiteness hypothesis is added to competitors.

The integral identities use Mathlib's totalized Bochner integral. They do not
prove universal interaction finiteness or the full source double-integral
interpretation. No radial symmetry, existence or uniqueness is asserted.
The existing Covariance module owns dilation; no dilation is an equivalence
of the original fixed-coefficient equation here.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TfcTf000

theorem absPow_congr_ae {N : ℕ} {u v : Profile N}
    (h : u =ᵐ[lebesgue N] v) (r : ℝ) :
    absPow r u =ᵐ[lebesgue N] absPow r v := by
  filter_upwards [h] with x hx
  simp only [absPow, hx]

theorem potentialIntegrand_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) (x : Space params.N) :
    (fun y => rieszKernel params.N params.alpha (x - y) * absPow params.p u y)
      =ᵐ[lebesgue params.N]
    (fun y => rieszKernel params.N params.alpha (x - y) * absPow params.p v y) := by
  filter_upwards [absPow_congr_ae h params.p] with y hy
  rw [hy]

/-- Changing the density on a null set preserves the potential at every x. -/
theorem potential_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) (x : Space params.N) :
    potential params u x = potential params v x :=
  integral_congr_ae (potentialIntegrand_congr_ae h x)

theorem interactionIntegrand_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) :
    (fun x => potential params u x * absPow params.p u x)
      =ᵐ[lebesgue params.N]
    (fun x => potential params v x * absPow params.p v x) := by
  filter_upwards [absPow_congr_ae h params.p] with x hx
  rw [potential_congr_ae h x, hx]

theorem massL2_congr_ae {N : ℕ} {u v : Profile N}
    (h : u =ᵐ[lebesgue N] v) : massL2 u = massL2 v := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem localLq_congr_ae {N : ℕ} {u v : Profile N}
    (h : u =ᵐ[lebesgue N] v) (q : ℝ) : localLq q u = localLq q v :=
  integral_congr_ae (absPow_congr_ae h q)

theorem interaction_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) : interaction params u = interaction params v :=
  integral_congr_ae (interactionIntegrand_congr_ae h)

theorem localEnergy_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) : localEnergy params u = localEnergy params v := by
  unfold localEnergy
  rw [massL2_congr_ae h, localLq_congr_ae h params.q]

theorem energy_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) : energy params u = energy params v := by
  unfold energy
  rw [localEnergy_congr_ae h, interaction_congr_ae h]

theorem pohozaev_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) : pohozaev params u = pohozaev params v := by
  unfold pohozaev
  rw [massL2_congr_ae h, localLq_congr_ae h params.q, interaction_congr_ae h]

theorem admissibleFunction_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) :
    AdmissibleFunction params u ↔ AdmissibleFunction params v :=
  and_congr (memLp_congr_ae h) (memLp_congr_ae h)

theorem nonnegativeAE_congr_ae {N : ℕ} {u v : Profile N}
    (h : u =ᵐ[lebesgue N] v) : NonnegativeAE u ↔ NonnegativeAE v := by
  unfold NonnegativeAE
  apply Filter.eventually_congr
  filter_upwards [h] with x hx
  rw [hx]

theorem nonzeroAE_congr_ae {N : ℕ} {u v : Profile N}
    (h : u =ᵐ[lebesgue N] v) : NonzeroAE u ↔ NonzeroAE v := by
  constructor
  · intro hu hv
    exact hu (h.trans hv)
  · intro hv hu
    exact hv (h.symm.trans hu)

theorem satisfiesEquation_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) :
    SatisfiesEquation params u ↔ SatisfiesEquation params v := by
  unfold SatisfiesEquation
  apply Filter.eventually_congr
  filter_upwards [h] with x hx
  rw [hx, potential_congr_ae h x]

theorem satisfiesSignedEquation_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) :
    SatisfiesSignedEquation params u ↔ SatisfiesSignedEquation params v := by
  unfold SatisfiesSignedEquation
  apply Filter.eventually_congr
  filter_upwards [h] with x hx
  rw [hx, potential_congr_ae h x]

theorem isSolution_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) : IsSolution params u ↔ IsSolution params v := by
  simp only [IsSolution, admissibleFunction_congr_ae h, nonnegativeAE_congr_ae h,
    nonzeroAE_congr_ae h, satisfiesEquation_congr_ae h]

theorem isPohozaevCompetitor_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) :
    IsPohozaevCompetitor params u ↔ IsPohozaevCompetitor params v := by
  simp only [IsPohozaevCompetitor, admissibleFunction_congr_ae h,
    nonzeroAE_congr_ae h, pohozaev_congr_ae h]

/-- The quantified full-real own-P competitor class is unchanged. -/
theorem isGroundState_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) : IsGroundState params u ↔ IsGroundState params v := by
  unfold IsGroundState
  rw [isSolution_congr_ae h, isPohozaevCompetitor_congr_ae h, energy_congr_ae h]

theorem interactionWellDefined_congr_ae {params : Parameters} {u v : Profile params.N}
    (h : u =ᵐ[lebesgue params.N] v) :
    InteractionWellDefined params u ↔ InteractionWellDefined params v := by
  unfold InteractionWellDefined
  refine and_congr ?_ (integrable_congr (interactionIntegrand_congr_ae h))
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall fun x => integrable_congr (potentialIntegrand_congr_ae h x)

theorem radialAtOrigin_congr_ae {N : ℕ} {u v : Profile N}
    (h : u =ᵐ[lebesgue N] v) : RadialAtOrigin u ↔ RadialAtOrigin v := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, h.symm.trans hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, h.trans hf⟩

theorem radialNonincreasingAtOrigin_congr_ae {N : ℕ} {u v : Profile N}
    (h : u =ᵐ[lebesgue N] v) :
    RadialNonincreasingAtOrigin u ↔ RadialNonincreasingAtOrigin v := by
  constructor
  · rintro ⟨f, hf, hrep⟩
    exact ⟨f, hf, h.symm.trans hrep⟩
  · rintro ⟨f, hf, hrep⟩
    exact ⟨f, hf, h.trans hrep⟩

@[simp] theorem translate_zero {N : ℕ} (u : Profile N) : translate 0 u = u := by
  funext x
  simp only [translate, sub_zero]

theorem translate_translate {N : ℕ} (a b : Space N) (u : Profile N) :
    translate a (translate b u) = translate (a + b) u := by
  funext x
  simp only [translate, sub_sub]

@[simp] theorem translate_neg_translate {N : ℕ} (a : Space N) (u : Profile N) :
    translate (-a) (translate a u) = u := by
  rw [translate_translate, neg_add_cancel, translate_zero]

/-- Lebesgue transport is proved for the actual frozen measure, not postulated. -/
theorem measurePreserving_translate {N : ℕ} (a : Space N) :
    MeasurePreserving (fun x : Space N => x - a) (lebesgue N) (lebesgue N) := by
  simpa only [lebesgue] using measurePreserving_sub_right (volume : Measure (Space N)) a

theorem ae_translate_iff {N : ℕ} (a : Space N) {P : Space N → Prop} :
    (∀ᵐ x ∂lebesgue N, P (x - a)) ↔ ∀ᵐ x ∂lebesgue N, P x := by
  simpa only [lebesgue] using
    (eventually_sub_right_iff (volume : Measure (Space N)) a (p := P))

theorem translate_ae_eq {N : ℕ} (a : Space N) {u v : Profile N}
    (h : u =ᵐ[lebesgue N] v) : translate a u =ᵐ[lebesgue N] translate a v := by
  exact (ae_translate_iff a (P := fun x => u x = v x)).2 h

theorem translate_ae_eq_iff {N : ℕ} (a : Space N) {u v : Profile N} :
    translate a u =ᵐ[lebesgue N] translate a v ↔ u =ᵐ[lebesgue N] v :=
  ae_translate_iff a (P := fun x => u x = v x)

theorem memLp_translate {N : ℕ} {u : Profile N} {r : ℝ≥0∞}
    (h : MemLp u r (lebesgue N)) (a : Space N) :
    MemLp (translate a u) r (lebesgue N) := by
  change MemLp (u ∘ fun x : Space N => x - a) r (lebesgue N)
  exact h.comp_measurePreserving (measurePreserving_translate a)

theorem memLp_translate_iff {N : ℕ} (a : Space N) {u : Profile N} {r : ℝ≥0∞} :
    MemLp (translate a u) r (lebesgue N) ↔ MemLp u r (lebesgue N) := by
  constructor
  · intro h
    simpa only [translate_neg_translate] using memLp_translate h (-a)
  · intro h
    exact memLp_translate h a

theorem integrable_translate_iff {N : ℕ} (a : Space N) {u : Profile N} :
    Integrable (translate a u) (lebesgue N) ↔ Integrable u (lebesgue N) := by
  simp only [← memLp_one_iff_integrable, memLp_translate_iff]

theorem massL2_translate {N : ℕ} (a : Space N) (u : Profile N) :
    massL2 (translate a u) = massL2 u := by
  simpa only [massL2, translate, lebesgue] using
    (integral_sub_right_eq_self (μ := (volume : Measure (Space N)))
      (fun x => |u x| ^ (2 : ℕ)) a)

theorem localLq_translate {N : ℕ} (a : Space N) (q : ℝ) (u : Profile N) :
    localLq q (translate a u) = localLq q u := by
  simpa only [localLq, absPow, translate, lebesgue] using
    (integral_sub_right_eq_self (μ := (volume : Measure (Space N)))
      (fun x => |u x| ^ q) a)

theorem potentialIntegrand_translate {params : Parameters} (a : Space params.N)
    (u : Profile params.N) (x : Space params.N) :
    (fun y => rieszKernel params.N params.alpha (x - y) * absPow params.p (translate a u) y) =
      translate a (fun y => rieszKernel params.N params.alpha ((x - a) - y) *
        absPow params.p u y) := by
  funext y
  have hxy : x - y = (x - a) - (y - a) := by abel
  simp only [translate, absPow, hxy]

/-- The original convolution translates at every point, including zero sets. -/
theorem potential_translate (params : Parameters) (a : Space params.N)
    (u : Profile params.N) (x : Space params.N) :
    potential params (translate a u) x = potential params u (x - a) := by
  unfold potential
  rw [potentialIntegrand_translate a u x]
  unfold translate
  simpa only [lebesgue] using
    (integral_sub_right_eq_self (μ := (volume : Measure (Space params.N)))
      (fun y => rieszKernel params.N params.alpha ((x - a) - y) * absPow params.p u y) a)

theorem interactionIntegrand_translate (params : Parameters) (a : Space params.N)
    (u : Profile params.N) :
    (fun x => potential params (translate a u) x * absPow params.p (translate a u) x) =
      translate a (fun x => potential params u x * absPow params.p u x) := by
  funext x
  rw [potential_translate]
  rfl

theorem interaction_translate (params : Parameters) (a : Space params.N)
    (u : Profile params.N) : interaction params (translate a u) = interaction params u := by
  unfold interaction
  rw [interactionIntegrand_translate]
  unfold translate
  simpa only [lebesgue] using
    (integral_sub_right_eq_self (μ := (volume : Measure (Space params.N)))
      (fun x => potential params u x * absPow params.p u x) a)

theorem localEnergy_translate (params : Parameters) (a : Space params.N)
    (u : Profile params.N) : localEnergy params (translate a u) = localEnergy params u := by
  unfold localEnergy
  rw [massL2_translate, localLq_translate]

theorem energy_translate (params : Parameters) (a : Space params.N)
    (u : Profile params.N) : energy params (translate a u) = energy params u := by
  unfold energy
  rw [localEnergy_translate, interaction_translate]

theorem pohozaev_translate (params : Parameters) (a : Space params.N)
    (u : Profile params.N) : pohozaev params (translate a u) = pohozaev params u := by
  unfold pohozaev
  rw [massL2_translate, localLq_translate, interaction_translate]

theorem admissibleFunction_translate_iff {params : Parameters} (a : Space params.N)
    (u : Profile params.N) : AdmissibleFunction params (translate a u) ↔ AdmissibleFunction params u :=
  and_congr (memLp_translate_iff a) (memLp_translate_iff a)

theorem nonnegativeAE_translate_iff {N : ℕ} (a : Space N) (u : Profile N) :
    NonnegativeAE (translate a u) ↔ NonnegativeAE u :=
  ae_translate_iff a (P := fun x => 0 ≤ u x)

theorem nonzeroAE_translate_iff {N : ℕ} (a : Space N) (u : Profile N) :
    NonzeroAE (translate a u) ↔ NonzeroAE u :=
  not_congr (ae_translate_iff a (P := fun x => u x = 0))

theorem satisfiesEquation_translate_iff (params : Parameters) (a : Space params.N)
    (u : Profile params.N) : SatisfiesEquation params (translate a u) ↔ SatisfiesEquation params u := by
  unfold SatisfiesEquation
  simp only [potential_translate, translate]
  exact ae_translate_iff a (P := fun x =>
    u x + u x ^ (params.q - 1) = potential params u x * u x ^ (params.p - 1))

theorem satisfiesSignedEquation_translate_iff (params : Parameters) (a : Space params.N)
    (u : Profile params.N) :
    SatisfiesSignedEquation params (translate a u) ↔ SatisfiesSignedEquation params u := by
  unfold SatisfiesSignedEquation
  simp only [potential_translate, translate]
  exact ae_translate_iff a (P := fun x =>
    u x + |u x| ^ (params.q - 2) * u x =
      potential params u x * (|u x| ^ (params.p - 2) * u x))

theorem isSolution_translate_iff (params : Parameters) (a : Space params.N)
    (u : Profile params.N) : IsSolution params (translate a u) ↔ IsSolution params u := by
  simp only [IsSolution, admissibleFunction_translate_iff, nonnegativeAE_translate_iff,
    nonzeroAE_translate_iff, satisfiesEquation_translate_iff]

/-- Translation preserves the own-P manifold of all real competitors. -/
theorem isPohozaevCompetitor_translate_iff (params : Parameters) (a : Space params.N)
    (u : Profile params.N) :
    IsPohozaevCompetitor params (translate a u) ↔ IsPohozaevCompetitor params u := by
  simp only [IsPohozaevCompetitor, admissibleFunction_translate_iff,
    nonzeroAE_translate_iff, pohozaev_translate]

/-- A complete minimizer consumer with EVERY original real competitor retained. -/
theorem isGroundState_translate_iff (params : Parameters) (a : Space params.N)
    (u : Profile params.N) : IsGroundState params (translate a u) ↔ IsGroundState params u := by
  unfold IsGroundState
  rw [isSolution_translate_iff, isPohozaevCompetitor_translate_iff, energy_translate]

theorem interactionWellDefined_translate_iff (params : Parameters) (a : Space params.N)
    (u : Profile params.N) :
    InteractionWellDefined params (translate a u) ↔ InteractionWellDefined params u := by
  have hinner (x : Space params.N) :
      Integrable (fun y => rieszKernel params.N params.alpha (x - y) *
        absPow params.p (translate a u) y) (lebesgue params.N) ↔
      Integrable (fun y => rieszKernel params.N params.alpha ((x - a) - y) *
        absPow params.p u y) (lebesgue params.N) := by
    rw [potentialIntegrand_translate a u x]
    exact integrable_translate_iff a
  unfold InteractionWellDefined
  refine and_congr ?_ ?_
  · exact (Filter.eventually_congr (Filter.Eventually.of_forall hinner)).trans
      (ae_translate_iff a (P := fun x =>
        Integrable (fun y => rieszKernel params.N params.alpha (x - y) *
          absPow params.p u y) (lebesgue params.N)))
  · rw [interactionIntegrand_translate]
    exact integrable_translate_iff a

theorem TranslationEquivalent.symm {N : ℕ} {u v : Profile N}
    (h : TranslationEquivalent u v) : TranslationEquivalent v u := by
  obtain ⟨a, ha⟩ := h
  refine ⟨-a, ?_⟩
  simpa only [translate_neg_translate] using (translate_ae_eq (-a) ha).symm

theorem TranslationEquivalent.trans {N : ℕ} {u v w : Profile N}
    (h : TranslationEquivalent u v) (h' : TranslationEquivalent v w) :
    TranslationEquivalent u w := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨a + b, ?_⟩
  simpa only [translate_translate] using ha.trans (translate_ae_eq a hb)

theorem translationEquivalent_congr_ae {N : ℕ} {u u' v v' : Profile N}
    (hu : u =ᵐ[lebesgue N] u') (hv : v =ᵐ[lebesgue N] v') :
    TranslationEquivalent u v ↔ TranslationEquivalent u' v' := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, hu.symm.trans (ha.trans (translate_ae_eq a hv))⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, hu.trans (ha.trans (translate_ae_eq a hv.symm))⟩

theorem TranslationEquivalent.energy_eq {params : Parameters} {u v : Profile params.N}
    (h : TranslationEquivalent u v) : energy params u = energy params v := by
  obtain ⟨a, ha⟩ := h
  exact (energy_congr_ae ha).trans (energy_translate params a v)

theorem TranslationEquivalent.isSolution_iff {params : Parameters} {u v : Profile params.N}
    (h : TranslationEquivalent u v) : IsSolution params u ↔ IsSolution params v := by
  obtain ⟨a, ha⟩ := h
  exact (isSolution_congr_ae ha).trans (isSolution_translate_iff params a v)

theorem TranslationEquivalent.isPohozaevCompetitor_iff {params : Parameters}
    {u v : Profile params.N} (h : TranslationEquivalent u v) :
    IsPohozaevCompetitor params u ↔ IsPohozaevCompetitor params v := by
  obtain ⟨a, ha⟩ := h
  exact (isPohozaevCompetitor_congr_ae ha).trans (isPohozaevCompetitor_translate_iff params a v)

theorem TranslationEquivalent.isGroundState_iff {params : Parameters} {u v : Profile params.N}
    (h : TranslationEquivalent u v) : IsGroundState params u ↔ IsGroundState params v := by
  obtain ⟨a, ha⟩ := h
  exact (isGroundState_congr_ae ha).trans (isGroundState_translate_iff params a v)

end TfcTf000
