import Conjectures.Tfc.Tf074.Tf000Group3
import Conjectures.Tfc.Tf074.Tf001Group1
import Mathlib
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Set
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf001 by kamyururi (aeacc06e1), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf001.BoundaryVariation
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Ground minimality and the two normalized shell variations

F024 translates the source S1c/S3c/S4b consumers. The families below are actual
original L2/Lq profiles, compared after their exact spatial restoration against
the original full-real own-P ground state. Normalized local/interaction cost
limits are explicit hypotheses: their shell-specific proofs belong to F020-F023.
No boundary existence, original shell jet, or complete J-STRICT is asserted here.
-/

noncomputable section

open Filter
open scoped Topology

namespace TfcTf000

/-- A genuine original competitor family has a nonnegative limiting restored
first variation. No stationarity or equation is required of the competitors. -/
theorem IsGroundState.normalized_first_variation_nonnegative
    {params : Parameters} {u : Profile params.N} (hu : IsGroundState params u)
    {ι : Type*} {L : Filter ι} [NeBot L]
    {w : ι → Profile params.N} {m : ι → ℝ} {c d : ℝ}
    (hw : ∀ᶠ i in L, AdmissibleFunction params (w i) ∧ NonzeroAE (w i))
    (hmpos : ∀ᶠ i in L, 0 < m i) (hm : Tendsto m L (𝓝 0))
    (hC : Tendsto (fun i => (localEnergy params (w i) - localEnergy params u) / m i)
      L (𝓝 c))
    (hD : Tendsto (fun i => (interaction params (w i) - interaction params u) / m i)
      L (𝓝 d)) :
    0 ≤ c - d / (2 * params.p) := by
  have hp := hu.isAdmissible
  have hP : Restoration.scalarPohozaev (params.N : ℝ) params.alpha params.p
      (localEnergy params u) (interaction params u) = 0 := by
    simpa only [Restoration.scalarPohozaev, pohozaev_eq_localEnergy] using
      hu.isPohozaevCompetitor.2.2
  have hDpos := hu.isPohozaevCompetitor.interaction_pos hp
  have hJbase : Restoration.restoredEnergy (params.N : ℝ) params.alpha params.p
      (localEnergy params u) (interaction params u) = energy params u := by
    rw [Restoration.restoredEnergy,
      Restoration.restoringRatio_eq_one_at_constraint hp.N_pos_real hp.alpha_pos
        hp.p_pos hDpos hP, Real.one_rpow, mul_one,
      hu.isPohozaevCompetitor.energy_eq_local hp]
  have hlimit := Restoration.restoredEnergy_normalized_first_variation
    hp.N_pos_real hp.alpha_pos hp.p_pos hu.localEnergy_pos hDpos hP
    hm (hmpos.mono fun _ hi => hi.ne') hC hD
  rw [hJbase] at hlimit
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlimit
  filter_upwards [hw, hmpos] with i hwi hmi
  exact div_nonneg (sub_nonneg.mpr (hu.le_restored_energy hwi.1 hwi.2)) hmi.le

/-- The scalar boundary conclusion consumed by the actual original ground and
two admissible profile families, with every as-yet-unpaid shell jet explicit. -/
theorem IsGroundState.boundary_law_of_original_family_cost_limits
    {params : Parameters} {u : Profile params.N} (hu : IsGroundState params u)
    (hp2 : 2 < params.p) {lam V : ℝ} (hlam : 0 < lam)
    (hV : V = BoundaryScalar.boundaryNonlinearity params.p params.q lam)
    {ι : Type*} {L : Filter ι} [NeBot L]
    {wminus wplus : ι → Profile params.N} {mminus mplus : ι → ℝ}
    (hwminus : ∀ᶠ i in L, AdmissibleFunction params (wminus i) ∧ NonzeroAE (wminus i))
    (hwplus : ∀ᶠ i in L, AdmissibleFunction params (wplus i) ∧ NonzeroAE (wplus i))
    (hmminuspos : ∀ᶠ i in L, 0 < mminus i)
    (hmpluspos : ∀ᶠ i in L, 0 < mplus i)
    (hmminus : Tendsto mminus L (𝓝 0)) (hmplus : Tendsto mplus L (𝓝 0))
    (hCminus : Tendsto
      (fun i => (localEnergy params (wminus i) - localEnergy params u) / mminus i)
      L (𝓝 (-BoundaryScalar.localCost params.q lam)))
    (hCplus : Tendsto
      (fun i => (localEnergy params (wplus i) - localEnergy params u) / mplus i)
      L (𝓝 (BoundaryScalar.localCost params.q lam)))
    (hDminus : Tendsto
      (fun i => (interaction params (wminus i) - interaction params u) / mminus i)
      L (𝓝 (-2 * V * lam ^ params.p)))
    (hDplus : Tendsto
      (fun i => (interaction params (wplus i) - interaction params u) / mplus i)
      L (𝓝 (2 * V * lam ^ params.p))) :
    lam ^ (params.q - 2) = params.q * (params.p - 2) / (2 * (params.q - params.p)) ∧
    lam = BoundaryScalar.jumpValue params.p params.q ∧
    lam = (params.q / 2) ^ (1 / (params.q - 2)) *
      BoundaryScalar.lambdaStar params.p params.q ∧
    BoundaryScalar.lambdaStar params.p params.q < lam ∧
    0 < deriv (BoundaryScalar.boundaryNonlinearity params.p params.q) lam := by
  have hinner := hu.normalized_first_variation_nonnegative
    hwminus hmminuspos hmminus hCminus hDminus
  have houter := hu.normalized_first_variation_nonnegative
    hwplus hmpluspos hmplus hCplus hDplus
  have hminus : -BoundaryScalar.localCost params.q lam -
      (-2 * V * lam ^ params.p) / (2 * params.p) =
      -BoundaryScalar.localCost params.q lam + V * lam ^ params.p / params.p := by
    field_simp [hu.isAdmissible.p_pos.ne']
    ring
  have hplus : BoundaryScalar.localCost params.q lam -
      (2 * V * lam ^ params.p) / (2 * params.p) =
      BoundaryScalar.localCost params.q lam - V * lam ^ params.p / params.p := by
    field_simp [hu.isAdmissible.p_pos.ne']
  rw [hminus] at hinner
  rw [hplus] at houter
  exact BoundaryScalar.boundary_scalar_chain hp2 hu.isAdmissible.q_gt_p
    hlam hV hinner houter

end TfcTf000
end
end

-- Conjectures.Tfc.Tf001.ShellInteraction
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Finite Coulomb cross/self expansion and the original inner-shell removal

Claim TfcTf000-F018-shell-interaction-identity. The literal Gamma-Riesz kernel and
Euclidean Lebesgue measure are unchanged. Bilinear add/sub identities require
actual product integrability; the original-profile consumer pays that premise
from universal original-domain integrability and measurable indicators.

The ball-shell consumer is the exact S3a identity of shell-boundary-law.md.
Both its cross term and its self term are retained. It asserts no shell-volume
asymptotic, nonzero restored competitor, potential trace or boundary jump law.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TfcTf000

/-- The literal two-point Coulomb integrand for two real densities. -/
def coulombPairIntegrand (params : Parameters) (f g : Profile params.N)
    (z : Space params.N × Space params.N) : ℝ :=
  f z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * g z.2)

/-- Finite bilinear identities below pay integrability, rather than using
linearity of an arbitrary totalized integral without its hypotheses. -/
def coulombPair (params : Parameters) (f g : Profile params.N) : ℝ :=
  ∫ z, coulombPairIntegrand params f g z ∂((lebesgue params.N).prod (lebesgue params.N))

theorem rieszKernel_neg (N : ℕ) (alpha : ℝ) (x : Space N) :
    rieszKernel N alpha (-x) = rieszKernel N alpha x := by
  simp only [rieszKernel, rieszKernelWithOrigin, neg_eq_zero, norm_neg]

theorem coulombPairIntegrand_swap (params : Parameters) (f g : Profile params.N) :
    coulombPairIntegrand params f g ∘ Prod.swap = coulombPairIntegrand params g f := by
  funext z
  change f z.2 * (rieszKernel params.N params.alpha (z.2 - z.1) * g z.1) =
    g z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * f z.2)
  have hsub : z.2 - z.1 = -(z.1 - z.2) := by abel
  rw [hsub, rieszKernel_neg]
  ring

theorem coulombPair_integrable_swap {params : Parameters} {f g : Profile params.N}
    (h : Integrable (coulombPairIntegrand params f g)
      ((lebesgue params.N).prod (lebesgue params.N))) :
    Integrable (coulombPairIntegrand params g f)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have ht := h.swap
  rw [coulombPairIntegrand_swap] at ht
  exact ht

/-- Swapping the two actual Lebesgue variables preserves the literal kernel.
The finite expansions below separately establish product integrability. -/
theorem coulombPair_symm (params : Parameters) (f g : Profile params.N) :
    coulombPair params f g = coulombPair params g f := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  calc
    coulombPair params f g =
        ∫ z, coulombPairIntegrand params f g z.swap
          ∂((lebesgue params.N).prod (lebesgue params.N)) :=
      (integral_prod_swap (μ := lebesgue params.N) (ν := lebesgue params.N)
        (coulombPairIntegrand params f g)).symm
    _ = coulombPair params g f :=
      congrArg (integral ((lebesgue params.N).prod (lebesgue params.N)))
        (coulombPairIntegrand_swap params f g)

theorem coulombPairIntegrand_add_left (params : Parameters) (f h g : Profile params.N) :
    coulombPairIntegrand params (f + h) g =
      coulombPairIntegrand params f g + coulombPairIntegrand params h g := by
  funext z
  simp only [coulombPairIntegrand, Pi.add_apply]
  ring

theorem coulombPairIntegrand_add_right (params : Parameters) (f g h : Profile params.N) :
    coulombPairIntegrand params f (g + h) =
      coulombPairIntegrand params f g + coulombPairIntegrand params f h := by
  funext z
  simp only [coulombPairIntegrand, Pi.add_apply]
  ring

theorem coulombPairIntegrand_sub_left (params : Parameters) (f h g : Profile params.N) :
    coulombPairIntegrand params (f - h) g =
      coulombPairIntegrand params f g - coulombPairIntegrand params h g := by
  funext z
  simp only [coulombPairIntegrand, Pi.sub_apply]
  ring

theorem coulombPairIntegrand_sub_right (params : Parameters) (f g h : Profile params.N) :
    coulombPairIntegrand params f (g - h) =
      coulombPairIntegrand params f g - coulombPairIntegrand params f h := by
  funext z
  simp only [coulombPairIntegrand, Pi.sub_apply]
  ring

theorem coulombPair_add_left {params : Parameters} {f h g : Profile params.N}
    (hf : Integrable (coulombPairIntegrand params f g)
      ((lebesgue params.N).prod (lebesgue params.N)))
    (hh : Integrable (coulombPairIntegrand params h g)
      ((lebesgue params.N).prod (lebesgue params.N))) :
    coulombPair params (f + h) g = coulombPair params f g + coulombPair params h g := by
  unfold coulombPair
  rw [coulombPairIntegrand_add_left, integral_add' hf hh]

theorem coulombPair_add_right {params : Parameters} {f g h : Profile params.N}
    (hg : Integrable (coulombPairIntegrand params f g)
      ((lebesgue params.N).prod (lebesgue params.N)))
    (hh : Integrable (coulombPairIntegrand params f h)
      ((lebesgue params.N).prod (lebesgue params.N))) :
    coulombPair params f (g + h) = coulombPair params f g + coulombPair params f h := by
  unfold coulombPair
  rw [coulombPairIntegrand_add_right, integral_add' hg hh]

theorem coulombPair_sub_left {params : Parameters} {f h g : Profile params.N}
    (hf : Integrable (coulombPairIntegrand params f g)
      ((lebesgue params.N).prod (lebesgue params.N)))
    (hh : Integrable (coulombPairIntegrand params h g)
      ((lebesgue params.N).prod (lebesgue params.N))) :
    coulombPair params (f - h) g = coulombPair params f g - coulombPair params h g := by
  unfold coulombPair
  rw [coulombPairIntegrand_sub_left, integral_sub' hf hh]

theorem coulombPair_sub_right {params : Parameters} {f g h : Profile params.N}
    (hg : Integrable (coulombPairIntegrand params f g)
      ((lebesgue params.N).prod (lebesgue params.N)))
    (hh : Integrable (coulombPairIntegrand params f h)
      ((lebesgue params.N).prod (lebesgue params.N))) :
    coulombPair params f (g - h) = coulombPair params f g - coulombPair params f h := by
  unfold coulombPair
  rw [coulombPairIntegrand_sub_right, integral_sub' hg hh]

theorem coulombPair_smul_left (params : Parameters) (a : ℝ) (f g : Profile params.N) :
    coulombPair params (a • f) g = a * coulombPair params f g := by
  unfold coulombPair
  calc
    _ = ∫ z, a * coulombPairIntegrand params f g z
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [coulombPairIntegrand, Pi.smul_apply, smul_eq_mul]
      ring
    _ = _ := integral_const_mul a _

theorem coulombPair_smul_right (params : Parameters) (a : ℝ) (f g : Profile params.N) :
    coulombPair params f (a • g) = a * coulombPair params f g := by
  rw [coulombPair_symm params f (a • g), coulombPair_smul_left,
    coulombPair_symm params g f]

/-- Exact finite addition expansion. The cross term appears twice by symmetry. -/
theorem coulombPair_add_self {params : Parameters} {f h : Profile params.N}
    (hff : Integrable (coulombPairIntegrand params f f)
      ((lebesgue params.N).prod (lebesgue params.N)))
    (hfh : Integrable (coulombPairIntegrand params f h)
      ((lebesgue params.N).prod (lebesgue params.N)))
    (hhh : Integrable (coulombPairIntegrand params h h)
      ((lebesgue params.N).prod (lebesgue params.N))) :
    coulombPair params (f + h) (f + h) =
      coulombPair params f f + 2 * coulombPair params f h + coulombPair params h h := by
  have hhf := coulombPair_integrable_swap hfh
  have hsumf : Integrable (coulombPairIntegrand params (f + h) f)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
    rw [coulombPairIntegrand_add_left]
    exact hff.add hhf
  have hsumh : Integrable (coulombPairIntegrand params (f + h) h)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
    rw [coulombPairIntegrand_add_left]
    exact hfh.add hhh
  rw [coulombPair_add_right hsumf hsumh, coulombPair_add_left hff hhf,
    coulombPair_add_left hfh hhh, coulombPair_symm params h f]
  ring

/-- Exact finite removal expansion. The retained self term has positive sign. -/
theorem coulombPair_sub_self {params : Parameters} {f h : Profile params.N}
    (hff : Integrable (coulombPairIntegrand params f f)
      ((lebesgue params.N).prod (lebesgue params.N)))
    (hfh : Integrable (coulombPairIntegrand params f h)
      ((lebesgue params.N).prod (lebesgue params.N)))
    (hhh : Integrable (coulombPairIntegrand params h h)
      ((lebesgue params.N).prod (lebesgue params.N))) :
    coulombPair params (f - h) (f - h) =
      coulombPair params f f - 2 * coulombPair params f h + coulombPair params h h := by
  have hhf := coulombPair_integrable_swap hfh
  have hsubf : Integrable (coulombPairIntegrand params (f - h) f)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
    rw [coulombPairIntegrand_sub_left]
    exact hff.sub hhf
  have hsubh : Integrable (coulombPairIntegrand params (f - h) h)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
    rw [coulombPairIntegrand_sub_left]
    exact hfh.sub hhh
  rw [coulombPair_sub_right hsubf hsubh, coulombPair_sub_left hff hhf,
    coulombPair_sub_left hfh hhh, coulombPair_symm params h f]
  ring

theorem coulombPair_integrable_indicator_left {params : Parameters}
    {f g : Profile params.N} {S : Set (Space params.N)} (hS : MeasurableSet S)
    (h : Integrable (coulombPairIntegrand params f g)
      ((lebesgue params.N).prod (lebesgue params.N))) :
    Integrable (coulombPairIntegrand params (S.indicator f) g)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  apply (h.indicator (hS.preimage measurable_fst)).congr
  filter_upwards [] with z
  by_cases hz : z.1 ∈ S <;> simp [coulombPairIntegrand, hz]

theorem coulombPair_integrable_indicator_right {params : Parameters}
    {f g : Profile params.N} {S : Set (Space params.N)} (hS : MeasurableSet S)
    (h : Integrable (coulombPairIntegrand params f g)
      ((lebesgue params.N).prod (lebesgue params.N))) :
    Integrable (coulombPairIntegrand params f (S.indicator g))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  apply (h.indicator (hS.preimage measurable_snd)).congr
  filter_upwards [] with z
  by_cases hz : z.2 ∈ S <;> simp [coulombPairIntegrand, hz]

theorem AdmissibleFunction.indicator {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) {S : Set (Space params.N)} (hS : MeasurableSet S) :
    AdmissibleFunction params (S.indicator u) :=
  ⟨MemLp.indicator hS.nullMeasurableSet hu.1, MemLp.indicator hS.nullMeasurableSet hu.2⟩

theorem absPow_indicator {N : ℕ} (p : ℝ) (hp : p ≠ 0)
    (u : Profile N) (S : Set (Space N)) :
    absPow p (S.indicator u) = S.indicator (absPow p u) := by
  funext x
  by_cases hx : x ∈ S <;> simp [absPow, hx, Real.zero_rpow hp]

theorem indicator_compl_eq_sub {N : ℕ} (f : Profile N) (S : Set (Space N)) :
    S.compl.indicator f = f - S.indicator f := by
  funext x
  change (Sᶜ.indicator f) x = f x - S.indicator f x
  by_cases hx : x ∈ S <;> simp [hx]

theorem AdmissibleFunction.interaction_eq_coulombPair {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hp : params.IsAdmissible) :
    interaction params u = coulombPair params (absPow params.p u) (absPow params.p u) :=
  hu.interaction_eq_coulomb hp

theorem coulombPair_density_eq_potential {params : Parameters} (u : Profile params.N)
    (h : Profile params.N)
    (hint : Integrable (coulombPairIntegrand params h (absPow params.p u))
      ((lebesgue params.N).prod (lebesgue params.N))) :
    coulombPair params h (absPow params.p u) =
      ∫ x, potential params u x * h x ∂lebesgue params.N := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  unfold coulombPair
  rw [integral_prod _ hint]
  apply integral_congr_ae
  filter_upwards [] with x
  change (∫ y, h x * (rieszKernel params.N params.alpha (x - y) * absPow params.p u y)
    ∂lebesgue params.N) = potential params u x * h x
  rw [integral_const_mul]
  exact mul_comm _ _

/-- Every cross/self piece used in original shell removal is genuinely finite. -/
theorem AdmissibleFunction.shell_coulomb_integrable {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    {S : Set (Space params.N)} (hS : MeasurableSet S) :
    Integrable (coulombPairIntegrand params (absPow params.p u) (S.indicator (absPow params.p u)))
      ((lebesgue params.N).prod (lebesgue params.N)) ∧
    Integrable (coulombPairIntegrand params (S.indicator (absPow params.p u))
      (S.indicator (absPow params.p u))) ((lebesgue params.N).prod (lebesgue params.N)) := by
  have hself : Integrable (coulombPairIntegrand params (absPow params.p u) (absPow params.p u))
      ((lebesgue params.N).prod (lebesgue params.N)) := hu.coulomb_integrable hp
  have hcross := coulombPair_integrable_indicator_right hS hself
  exact ⟨hcross, coulombPair_integrable_indicator_left hS hcross⟩

/-- Exact original-profile removal, with the finite source cross/self terms.
The input is the unchanged real original L2 / Lq class, not an expansion oracle. -/
theorem AdmissibleFunction.interaction_remove_set {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    {S : Set (Space params.N)} (hS : MeasurableSet S) :
    interaction params (S.compl.indicator u) - interaction params u =
      -2 * (∫ x in S, potential params u x * absPow params.p u x ∂lebesgue params.N) +
        coulombPair params (S.indicator (absPow params.p u)) (S.indicator (absPow params.p u)) := by
  have hself : Integrable (coulombPairIntegrand params (absPow params.p u) (absPow params.p u))
      ((lebesgue params.N).prod (lebesgue params.N)) := hu.coulomb_integrable hp
  obtain ⟨hcross, hshell⟩ := hu.shell_coulomb_integrable hp hS
  have hcross_eq : coulombPair params (absPow params.p u) (S.indicator (absPow params.p u)) =
      ∫ x in S, potential params u x * absPow params.p u x ∂lebesgue params.N := by
    rw [coulombPair_symm]
    rw [coulombPair_density_eq_potential u _ (coulombPair_integrable_swap hcross)]
    have heq : (fun x => potential params u x * S.indicator (absPow params.p u) x) =
        S.indicator (fun x => potential params u x * absPow params.p u x) := by
      funext x
      by_cases hx : x ∈ S <;> simp [hx]
    rw [heq, integral_indicator hS]
  have hcutEq : interaction params (S.compl.indicator u) =
      coulombPair params (S.compl.indicator (absPow params.p u))
        (S.compl.indicator (absPow params.p u)) := by
    calc
      _ = coulombPair params (absPow params.p (S.compl.indicator u))
            (absPow params.p (S.compl.indicator u)) :=
        (hu.indicator hS.compl).interaction_eq_coulombPair hp
      _ = _ := by rw [absPow_indicator params.p hp.p_pos.ne']
  rw [hcutEq, hu.interaction_eq_coulombPair hp, indicator_compl_eq_sub,
    coulombPair_sub_self hself hcross hshell, hcross_eq]
  ring

/-- Literal source cutoff A inside B, using only the original a.e. vanishing
outside B. This transports S3a to the actual truncated profile. -/
theorem AdmissibleFunction.interaction_remove_inner {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    {A B : Set (Space params.N)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) (hzero : ∀ᵐ x ∂lebesgue params.N, x ∉ B → u x = 0) :
    interaction params (A.indicator u) - interaction params u =
      -2 * (∫ x in B \ A, potential params u x * absPow params.p u x ∂lebesgue params.N) +
        coulombPair params ((B \ A).indicator (absPow params.p u))
          ((B \ A).indicator (absPow params.p u)) := by
  have hrep : (B \ A).compl.indicator u =ᵐ[lebesgue params.N] A.indicator u := by
    filter_upwards [hzero] with x hx
    change ((B \ A)ᶜ.indicator u) x = A.indicator u x
    by_cases ha : x ∈ A
    · have hb : x ∈ B := hAB ha
      simp [ha, hb]
    · by_cases hb : x ∈ B
      · simp [ha, hb]
      · simp [ha, hb, hx hb]
  rw [← interaction_congr_ae hrep]
  exact hu.interaction_remove_set hp (hB.diff hA)

/-- The actual inner annulus and inner-ball profile appearing in source S3a. -/
theorem AdmissibleFunction.interaction_remove_ball_shell {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    (R epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (hzero : ∀ᵐ x ∂lebesgue params.N, x ∉ Metric.ball (0 : Space params.N) R → u x = 0) :
    interaction params ((Metric.ball (0 : Space params.N) (R - epsilon)).indicator u) -
      interaction params u =
      -2 * (∫ x in Metric.ball (0 : Space params.N) R \ Metric.ball 0 (R - epsilon),
        potential params u x * absPow params.p u x ∂lebesgue params.N) +
      coulombPair params
        ((Metric.ball (0 : Space params.N) R \ Metric.ball 0 (R - epsilon)).indicator (absPow params.p u))
        ((Metric.ball (0 : Space params.N) R \ Metric.ball 0 (R - epsilon)).indicator (absPow params.p u)) :=
  hu.interaction_remove_inner hp measurableSet_ball measurableSet_ball
    (Metric.ball_subset_ball (sub_le_self R hepsilon)) hzero

end TfcTf000
end
end

-- Conjectures.Tfc.Tf001.InnerShell
section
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
end
end

-- Conjectures.Tfc.Tf001.OuterShell
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# The actual original outer-shell competitor and its exact costs

Claim TfcTf000-F021. Source shell-boundary-law.md, S4a. The inserted function is
the original real profile plus a positive constant on a finite measurable set
where the original profile vanishes almost everywhere. Its admissibility,
nonzero class, local costs and full finite Coulomb expansion are proved.

The generic finite-density Fubini bridge also connects F015's iterated
self-interaction with F018's literal two-point integral. No shell limit,
boundary regularity or original-ground support theorem is asserted here.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TfcTf000.OuterShell

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- The literal constant shell profile, with no amplitude or volume normalization. -/
def constantPatch (N : ℕ) (lambda : ℝ) (S : Set (Space N)) : Profile N :=
  S.indicator (fun _ => lambda)

/-- The source's actual un-restored inserted function. -/
def insert {N : ℕ} (u : Profile N) (lambda : ℝ) (S : Set (Space N)) : Profile N :=
  u + constantPatch N lambda S

theorem constantPatch_measurable {N : ℕ} (lambda : ℝ) {S : Set (Space N)}
    (hS : MeasurableSet S) : Measurable (constantPatch N lambda S) :=
  measurable_const.indicator hS

theorem constantPatch_memLp {N : ℕ} (lambda : ℝ) (r : ℝ≥0∞)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) :
    MemLp (constantPatch N lambda S) r (lebesgue N) :=
  memLp_indicator_const r hS.nullMeasurableSet lambda (Or.inr hSf)

theorem constantPatch_integrable {N : ℕ} (lambda : ℝ)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) :
    Integrable (constantPatch N lambda S) (lebesgue N) :=
  (integrableOn_const hSf : IntegrableOn (fun _ : Space N => lambda) S
    (lebesgue N)).integrable_indicator hS

theorem integral_constantPatch {N : ℕ} (lambda : ℝ) {S : Set (Space N)}
    (hS : MeasurableSet S) :
    (∫ x, constantPatch N lambda S x ∂lebesgue N) = (lebesgue N).real S * lambda := by
  exact (integral_indicator_const lambda hS).trans (smul_eq_mul _ _)

theorem constantPatch_nonneg {N : ℕ} {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (S : Set (Space N)) (x : Space N) : 0 ≤ constantPatch N lambda S x := by
  by_cases hx : x ∈ S <;> simp [constantPatch, hx, hlambda]

theorem constantPatch_supported {N : ℕ} (lambda : ℝ) (S : Set (Space N))
    (x : Space N) (hx : x ∉ S) : constantPatch N lambda S x = 0 := by
  simp [constantPatch, hx]

theorem constantPatch_norm_le {N : ℕ} {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (S : Set (Space N)) (x : Space N) : ‖constantPatch N lambda S x‖ ≤ lambda := by
  by_cases hx : x ∈ S <;>
    simp [constantPatch, hx, Real.norm_eq_abs, abs_of_nonneg hlambda, hlambda]

theorem constantPatch_admissible {params : Parameters} (lambda : ℝ)
    {S : Set (Space params.N)} (hS : MeasurableSet S)
    (hSf : lebesgue params.N S ≠ ∞) :
    AdmissibleFunction params (constantPatch params.N lambda S) :=
  ⟨constantPatch_memLp lambda 2 hS hSf,
    constantPatch_memLp lambda (ENNReal.ofReal params.q) hS hSf⟩

/-- No support or positivity restriction is added to the original admissible class. -/
theorem insert_admissible {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (lambda : ℝ) {S : Set (Space params.N)}
    (hS : MeasurableSet S) (hSf : lebesgue params.N S ≠ ∞) :
    AdmissibleFunction params (insert u lambda S) :=
  ⟨hu.1.add (constantPatch_memLp lambda 2 hS hSf),
    hu.2.add (constantPatch_memLp lambda (ENNReal.ofReal params.q) hS hSf)⟩

theorem insert_nonnegative {N : ℕ} {u : Profile N} (hu : NonnegativeAE u)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) (S : Set (Space N)) :
    NonnegativeAE (insert u lambda S) := by
  filter_upwards [hu] with x hx
  exact add_nonneg hx (constantPatch_nonneg hlambda S x)

/-- Source ground profiles are already nonzero; positive insertion preserves this. -/
theorem insert_nonzero {N : ℕ} {u : Profile N} (hu : NonnegativeAE u)
    (hnz : NonzeroAE u) {lambda : ℝ} (hlambda : 0 ≤ lambda) (S : Set (Space N)) :
    NonzeroAE (insert u lambda S) := by
  intro hz
  apply hnz
  filter_upwards [hu, hz] with x hx hzx
  change u x + constantPatch N lambda S x = 0 at hzx
  change u x = 0
  linarith [constantPatch_nonneg hlambda S x]

theorem absPow_constantPatch {N : ℕ} (r : ℝ) (hr : r ≠ 0)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) (S : Set (Space N)) :
    absPow r (constantPatch N lambda S) = constantPatch N (lambda ^ r) S := by
  funext x
  by_cases hx : x ∈ S <;>
    simp [absPow, constantPatch, hx, abs_of_nonneg hlambda, Real.zero_rpow hr]

/-- The disjoint-source p-density identity is an a.e. conclusion, not an oracle. -/
theorem absPow_insert_eq_ae {N : ℕ} {u : Profile N} (r : ℝ) (hr : r ≠ 0)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) {S : Set (Space N)}
    (hzero : ∀ᵐ x ∂lebesgue N, x ∈ S → u x = 0) :
    absPow r (insert u lambda S) =ᵐ[lebesgue N]
      absPow r u + constantPatch N (lambda ^ r) S := by
  filter_upwards [hzero] with x hx
  by_cases hs : x ∈ S
  · simp [absPow, insert, constantPatch, hs, hx hs,
      abs_of_nonneg hlambda, Real.zero_rpow hr]
  · simp [absPow, insert, constantPatch, hs]

theorem insert_massL2 {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) {lambda : ℝ} (hlambda : 0 ≤ lambda)
    {S : Set (Space params.N)} (hS : MeasurableSet S) (hSf : lebesgue params.N S ≠ ∞)
    (hzero : ∀ᵐ x ∂lebesgue params.N, x ∈ S → u x = 0) :
    massL2 (insert u lambda S) = massL2 u + (lebesgue params.N).real S * lambda ^ 2 := by
  have heq : (fun x => |insert u lambda S x| ^ 2) =ᵐ[lebesgue params.N]
      (fun x => |u x| ^ 2 + constantPatch params.N (lambda ^ 2) S x) := by
    filter_upwards [hzero] with x hx
    by_cases hs : x ∈ S
    · simp [insert, constantPatch, hs, hx hs, abs_of_nonneg hlambda]
    · simp [insert, constantPatch, hs]
  calc
    massL2 (insert u lambda S) =
        ∫ x, |u x| ^ 2 + constantPatch params.N (lambda ^ 2) S x ∂lebesgue params.N :=
      integral_congr_ae heq
    _ = _ := by
      rw [integral_add hu.massL2_integrable (constantPatch_integrable (lambda ^ 2) hS hSf),
        integral_constantPatch (lambda ^ 2) hS]
      rfl

theorem insert_localLq {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) {S : Set (Space params.N)}
    (hS : MeasurableSet S) (hSf : lebesgue params.N S ≠ ∞)
    (hzero : ∀ᵐ x ∂lebesgue params.N, x ∈ S → u x = 0) :
    localLq params.q (insert u lambda S) =
      localLq params.q u + (lebesgue params.N).real S * lambda ^ params.q := by
  calc
    localLq params.q (insert u lambda S) =
        ∫ x, (absPow params.q u + constantPatch params.N (lambda ^ params.q) S) x
          ∂lebesgue params.N :=
      integral_congr_ae (absPow_insert_eq_ae params.q hp.q_pos.ne' hlambda hzero)
    _ = _ := by
      rw [integral_add' (hu.localLq_integrable hp.q_pos)
        (constantPatch_integrable (lambda ^ params.q) hS hSf),
        integral_constantPatch (lambda ^ params.q) hS]
      rfl

/-- Exact source local cost, before any thin-shell limit or restoration. -/
theorem insert_localEnergy {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) {S : Set (Space params.N)}
    (hS : MeasurableSet S) (hSf : lebesgue params.N S ≠ ∞)
    (hzero : ∀ᵐ x ∂lebesgue params.N, x ∈ S → u x = 0) :
    localEnergy params (insert u lambda S) - localEnergy params u =
      (lebesgue params.N).real S * (lambda ^ 2 / 2 + lambda ^ params.q / params.q) := by
  unfold localEnergy
  rw [insert_massL2 hu hlambda hS hSf hzero, insert_localLq hu hp hlambda hS hSf hzero]
  ring

/-- Positive shell volume also gives a nonzero inserted class when u itself is zero. -/
theorem insert_nonzero_of_volume {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) {lambda : ℝ} (hlambda : 0 < lambda)
    {S : Set (Space params.N)} (hS : MeasurableSet S) (hSf : lebesgue params.N S ≠ ∞)
    (hm : 0 < (lebesgue params.N).real S)
    (hzero : ∀ᵐ x ∂lebesgue params.N, x ∈ S → u x = 0) :
    NonzeroAE (insert u lambda S) := by
  have hw := insert_admissible hu lambda hS hSf
  have hpos : 0 < massL2 (insert u lambda S) := by
    rw [insert_massL2 hu hlambda.le hS hSf hzero]
    exact add_pos_of_nonneg_of_pos (massL2_nonneg u)
      (mul_pos hm (pow_pos hlambda 2))
  intro hz
  exact hpos.ne' (hw.massL2_eq_zero_iff.mpr hz)

theorem coulombPairIntegrand_congr_ae {params : Parameters}
    {f f' g g' : Profile params.N} (hf : f =ᵐ[lebesgue params.N] f')
    (hg : g =ᵐ[lebesgue params.N] g') :
    coulombPairIntegrand params f g =ᵐ[(lebesgue params.N).prod (lebesgue params.N)]
      coulombPairIntegrand params f' g' := by
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue params.N) (ν := lebesgue params.N)).ae hf
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue params.N) (ν := lebesgue params.N)).ae hg
  filter_upwards [hfst, hsnd] with z hz₁ hz₂
  change f z.1 = f' z.1 at hz₁
  change g z.2 = g' z.2 at hz₂
  simp only [coulombPairIntegrand, hz₁, hz₂]

theorem coulombPair_congr_ae {params : Parameters} {f f' g g' : Profile params.N}
    (hf : f =ᵐ[lebesgue params.N] f') (hg : g =ᵐ[lebesgue params.N] g') :
    coulombPair params f g = coulombPair params f' g' :=
  integral_congr_ae (coulombPairIntegrand_congr_ae hf hg)

theorem coulombPairIntegrand_aestronglyMeasurable {params : Parameters}
    {f g : Profile params.N} (hf : AEStronglyMeasurable f (lebesgue params.N))
    (hg : AEStronglyMeasurable g (lebesgue params.N)) :
    AEStronglyMeasurable (coulombPairIntegrand params f g)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  have hk : AEStronglyMeasurable
      (fun z : Space params.N × Space params.N => rieszKernel params.N params.alpha (z.1 - z.2))
      ((lebesgue params.N).prod (lebesgue params.N)) :=
    ((rieszKernel_measurable params.N params.alpha).comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  exact hf.comp_fst.mul (hk.mul hg.comp_snd)

private theorem absPow_aestronglyMeasurable {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (r : ℝ) :
    AEStronglyMeasurable (absPow r u) (lebesgue params.N) := by
  change AEStronglyMeasurable (fun x => |u x| ^ r) (lebesgue params.N)
  simpa only [Real.norm_eq_abs] using
    (hu.1.aestronglyMeasurable.norm.aemeasurable.pow_const r).aestronglyMeasurable

/-- A positive finite actual envelope pays mixed integrability. -/
theorem coulombPair_integrable_of_nonneg_le {params : Parameters} (hp : params.IsAdmissible)
    {f g H : Profile params.N}
    (hH : Integrable (coulombPairIntegrand params H H)
      ((lebesgue params.N).prod (lebesgue params.N)))
    (hf : AEStronglyMeasurable f (lebesgue params.N))
    (hg : AEStronglyMeasurable g (lebesgue params.N))
    (hfH : ∀ᵐ x ∂lebesgue params.N, 0 ≤ f x ∧ f x ≤ H x)
    (hgH : ∀ᵐ x ∂lebesgue params.N, 0 ≤ g x ∧ g x ≤ H x) :
    Integrable (coulombPairIntegrand params f g)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  apply hH.mono' (coulombPairIntegrand_aestronglyMeasurable hf hg)
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue params.N) (ν := lebesgue params.N)).ae hfH
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue params.N) (ν := lebesgue params.N)).ae hgH
  filter_upwards [hfst, hsnd] with z hx hy
  have hk := rieszKernel_nonneg hp.alpha_pos hp.alpha_lt_N (z.1 - z.2)
  change ‖f z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * g z.2)‖ ≤
    H z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * H z.2)
  rw [Real.norm_of_nonneg (mul_nonneg hx.1 (mul_nonneg hk hy.1))]
  exact mul_le_mul hx.2 (mul_le_mul_of_nonneg_left hy.2 hk)
    (mul_nonneg hk hy.1) (hx.1.trans hx.2)

/-- Actual outer insertion pays all mixed and shell self pieces from the
unchanged original-domain theorem; no expansion premise is assumed. -/
theorem insert_coulomb_integrable {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) {S : Set (Space params.N)}
    (hS : MeasurableSet S) (hSf : lebesgue params.N S ≠ ∞)
    (hzero : ∀ᵐ x ∂lebesgue params.N, x ∈ S → u x = 0) :
    Integrable (coulombPairIntegrand params (absPow params.p u)
      (constantPatch params.N (lambda ^ params.p) S))
      ((lebesgue params.N).prod (lebesgue params.N)) ∧
    Integrable (coulombPairIntegrand params (constantPatch params.N (lambda ^ params.p) S)
      (constantPatch params.N (lambda ^ params.p) S))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  have hw := insert_admissible hu lambda hS hSf
  have hfinite : Integrable (coulombPairIntegrand params
      (absPow params.p (insert u lambda S)) (absPow params.p (insert u lambda S)))
      ((lebesgue params.N).prod (lebesgue params.N)) := hw.coulomb_integrable hp
  have hd := absPow_insert_eq_ae params.p hp.p_pos.ne' hlambda hzero
  have hpatch : 0 ≤ lambda ^ params.p := Real.rpow_nonneg hlambda _
  have huH : ∀ᵐ x ∂lebesgue params.N, 0 ≤ absPow params.p u x ∧
      absPow params.p u x ≤ absPow params.p (insert u lambda S) x := by
    filter_upwards [hd] with x hx
    have hx' : absPow params.p (insert u lambda S) x =
        absPow params.p u x + constantPatch params.N (lambda ^ params.p) S x := by
      simpa only [Pi.add_apply] using hx
    refine ⟨Real.rpow_nonneg (abs_nonneg _) _, ?_⟩
    rw [hx']
    exact le_add_of_nonneg_right (constantPatch_nonneg hpatch S x)
  have hhH : ∀ᵐ x ∂lebesgue params.N, 0 ≤ constantPatch params.N (lambda ^ params.p) S x ∧
      constantPatch params.N (lambda ^ params.p) S x ≤ absPow params.p (insert u lambda S) x := by
    filter_upwards [hd] with x hx
    have hx' : absPow params.p (insert u lambda S) x =
        absPow params.p u x + constantPatch params.N (lambda ^ params.p) S x := by
      simpa only [Pi.add_apply] using hx
    refine ⟨constantPatch_nonneg hpatch S x, ?_⟩
    rw [hx']
    exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
  have hmeas : AEStronglyMeasurable (constantPatch params.N (lambda ^ params.p) S)
      (lebesgue params.N) :=
    (constantPatch_measurable (lambda ^ params.p) hS).aestronglyMeasurable
  exact ⟨coulombPair_integrable_of_nonneg_le hp hfinite
      (absPow_aestronglyMeasurable hu params.p) hmeas huH hhH,
    coulombPair_integrable_of_nonneg_le hp hfinite hmeas hmeas hhH hhH⟩

/-- F015's literal iterated self-pairing equals F018's finite two-point
integral for every density whose actual product integrability has been paid. -/
theorem densitySelfInteraction_eq_coulombPair {params : Parameters} {h : Profile params.N}
    (hint : Integrable (coulombPairIntegrand params h h)
      ((lebesgue params.N).prod (lebesgue params.N))) :
    SmallSetInteraction.densitySelfInteraction params.N params.alpha h = coulombPair params h h := by
  symm
  unfold coulombPair
  rw [integral_prod _ hint]
  apply integral_congr_ae
  filter_upwards [] with x
  change (∫ y, h x * (rieszKernel params.N params.alpha (x - y) * h y) ∂lebesgue params.N) =
    SmallSetInteraction.densityPotential params.N params.alpha h x * h x
  rw [integral_const_mul]
  exact mul_comm _ _

/-- The bounded supported density class used in F015 has genuinely finite
two-point self interaction, also for signed densities. -/
theorem boundedDensity_coulomb_integrable {params : Parameters} (hp : params.IsAdmissible)
    {S : Set (Space params.N)} (hS : MeasurableSet S) (hSf : lebesgue params.N S ≠ ∞)
    (hm : 0 < (lebesgue params.N).real S) {h : Profile params.N}
    (hh : AEStronglyMeasurable h (lebesgue params.N))
    (hsupp : ∀ᵐ x ∂lebesgue params.N, x ∉ S → h x = 0)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ᵐ x ∂lebesgue params.N, ‖h x‖ ≤ K) :
    Integrable (coulombPairIntegrand params h h)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  have hnormsupp : ∀ᵐ x ∂lebesgue params.N, x ∉ S → ‖h x‖ = 0 := by
    filter_upwards [hsupp] with x hx
    intro hxs
    rw [hx hxs, norm_zero]
  have hnormbound : ∀ᵐ x ∂lebesgue params.N, ‖‖h x‖‖ ≤ K := by
    simpa only [norm_norm] using hb
  have hout := (SmallSetInteraction.densitySelfInteraction_bound hp.1 hp.alpha_pos
    hp.alpha_lt_N hS hSf hm hh.norm hnormsupp hK hnormbound).1
  have hrows : ∀ᵐ x ∂lebesgue params.N,
      Integrable (fun y => coulombPairIntegrand params h h (x, y)) (lebesgue params.N) :=
    Filter.Eventually.of_forall (fun x =>
      (SmallSetInteraction.densityPotential_row_bound hp.1 hp.alpha_pos hp.alpha_lt_N
        hS hSf hm hh hsupp hK hb x).1.const_mul (h x))
  have hnorm : Integrable (fun x => ∫ y, ‖coulombPairIntegrand params h h (x, y)‖
      ∂lebesgue params.N) (lebesgue params.N) := by
    apply hout.congr
    filter_upwards [] with x
    change SmallSetInteraction.densityPotential params.N params.alpha (fun y => ‖h y‖) x * ‖h x‖ =
      ∫ y, ‖h x * (rieszKernel params.N params.alpha (x - y) * h y)‖ ∂lebesgue params.N
    calc
      _ = ‖h x‖ * (∫ y, rieszKernel params.N params.alpha (x - y) * ‖h y‖ ∂lebesgue params.N) :=
        mul_comm _ _
      _ = ∫ y, ‖h x‖ * (rieszKernel params.N params.alpha (x - y) * ‖h y‖) ∂lebesgue params.N :=
        (integral_const_mul _ _).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [norm_mul, Real.norm_of_nonneg
          (rieszKernel_nonneg hp.alpha_pos hp.alpha_lt_N (x - y))]
  exact (integrable_prod_iff (coulombPairIntegrand_aestronglyMeasurable hh hh)).2 ⟨hrows, hnorm⟩

theorem boundedDensity_selfInteraction_eq_coulombPair {params : Parameters} (hp : params.IsAdmissible)
    {S : Set (Space params.N)} (hS : MeasurableSet S) (hSf : lebesgue params.N S ≠ ∞)
    (hm : 0 < (lebesgue params.N).real S) {h : Profile params.N}
    (hh : AEStronglyMeasurable h (lebesgue params.N))
    (hsupp : ∀ᵐ x ∂lebesgue params.N, x ∉ S → h x = 0)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ᵐ x ∂lebesgue params.N, ‖h x‖ ≤ K) :
    SmallSetInteraction.densitySelfInteraction params.N params.alpha h = coulombPair params h h :=
  densitySelfInteraction_eq_coulombPair
    (boundedDensity_coulomb_integrable hp hS hSf hm hh hsupp hK hb)

/-- Exact S4a nonlocal change for the actual inserted original function.
Both the cross term and the added shell's self interaction are retained. -/
theorem insert_interaction {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) {S : Set (Space params.N)}
    (hS : MeasurableSet S) (hSf : lebesgue params.N S ≠ ∞)
    (hzero : ∀ᵐ x ∂lebesgue params.N, x ∈ S → u x = 0) :
    interaction params (insert u lambda S) - interaction params u =
      2 * lambda ^ params.p * (∫ x in S, potential params u x ∂lebesgue params.N) +
        SmallSetInteraction.densitySelfInteraction params.N params.alpha
          (constantPatch params.N (lambda ^ params.p) S) := by
  have hw := insert_admissible hu lambda hS hSf
  have hself : Integrable (coulombPairIntegrand params (absPow params.p u) (absPow params.p u))
      ((lebesgue params.N).prod (lebesgue params.N)) := hu.coulomb_integrable hp
  obtain ⟨hcross, hpatch⟩ := insert_coulomb_integrable hu hp hlambda hS hSf hzero
  have hd := absPow_insert_eq_ae params.p hp.p_pos.ne' hlambda hzero
  have hdPair := coulombPair_congr_ae (params := params) hd hd
  have hcross_eq : coulombPair params (absPow params.p u)
      (constantPatch params.N (lambda ^ params.p) S) =
      lambda ^ params.p * (∫ x in S, potential params u x ∂lebesgue params.N) := by
    rw [coulombPair_symm]
    rw [coulombPair_density_eq_potential u _ (coulombPair_integrable_swap hcross)]
    have heq : (fun x => potential params u x * constantPatch params.N (lambda ^ params.p) S x) =
        S.indicator (fun x => lambda ^ params.p * potential params u x) := by
      funext x
      by_cases hx : x ∈ S
      · simp only [constantPatch, Set.indicator_of_mem hx]
        ring
      · simp [constantPatch, hx]
    rw [heq, integral_indicator hS, integral_const_mul]
  calc
    interaction params (insert u lambda S) - interaction params u =
        coulombPair params (absPow params.p u + constantPatch params.N (lambda ^ params.p) S)
          (absPow params.p u + constantPatch params.N (lambda ^ params.p) S) -
            coulombPair params (absPow params.p u) (absPow params.p u) := by
      rw [hw.interaction_eq_coulombPair hp, hu.interaction_eq_coulombPair hp, hdPair]
    _ = 2 * coulombPair params (absPow params.p u) (constantPatch params.N (lambda ^ params.p) S) +
        coulombPair params (constantPatch params.N (lambda ^ params.p) S)
          (constantPatch params.N (lambda ^ params.p) S) := by
      rw [coulombPair_add_self hself hcross hpatch]
      ring
    _ = _ := by
      rw [hcross_eq, ← densitySelfInteraction_eq_coulombPair hpatch]
      ring

/-- Actual original-class data needed before applying the already proved restoration. -/
theorem insert_data {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    (hnonneg : NonnegativeAE u) (hnz : NonzeroAE u) {lambda : ℝ} (hlambda : 0 < lambda)
    {S : Set (Space params.N)} (hS : MeasurableSet S) (hSf : lebesgue params.N S ≠ ∞)
    (hzero : ∀ᵐ x ∂lebesgue params.N, x ∈ S → u x = 0) :
    AdmissibleFunction params (insert u lambda S) ∧ NonnegativeAE (insert u lambda S) ∧
      NonzeroAE (insert u lambda S) ∧
      localEnergy params (insert u lambda S) - localEnergy params u =
        (lebesgue params.N).real S * (lambda ^ 2 / 2 + lambda ^ params.q / params.q) ∧
      interaction params (insert u lambda S) - interaction params u =
        2 * lambda ^ params.p * (∫ x in S, potential params u x ∂lebesgue params.N) +
          SmallSetInteraction.densitySelfInteraction params.N params.alpha
            (constantPatch params.N (lambda ^ params.p) S) :=
  ⟨insert_admissible hu lambda hS hSf, insert_nonnegative hnonneg hlambda.le S,
    insert_nonzero hnonneg hnz hlambda.le S, insert_localEnergy hu hp hlambda.le hS hSf hzero,
    insert_interaction hu hp hlambda.le hS hSf hzero⟩

/-- The actual ball-annulus consumer from source S4a. Its a.e. disjointness
is derived from the original a.e. vanishing off B_R. Shell limits are separate. -/
theorem insert_ball_shell_data {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    (hnonneg : NonnegativeAE u) (hnz : NonzeroAE u) {lambda : ℝ} (hlambda : 0 < lambda)
    (R epsilon : ℝ)
    (hzero : ∀ᵐ x ∂lebesgue params.N, x ∉ Metric.ball (0 : Space params.N) R → u x = 0) :
    let S := Metric.ball (0 : Space params.N) (R + epsilon) \ Metric.ball 0 R
    AdmissibleFunction params (insert u lambda S) ∧ NonnegativeAE (insert u lambda S) ∧
      NonzeroAE (insert u lambda S) ∧
      localEnergy params (insert u lambda S) - localEnergy params u =
        (lebesgue params.N).real S * (lambda ^ 2 / 2 + lambda ^ params.q / params.q) ∧
      interaction params (insert u lambda S) - interaction params u =
        2 * lambda ^ params.p * (∫ x in S, potential params u x ∂lebesgue params.N) +
          SmallSetInteraction.densitySelfInteraction params.N params.alpha
            (constantPatch params.N (lambda ^ params.p) S) := by
  dsimp only
  have hS : MeasurableSet (Metric.ball (0 : Space params.N) (R + epsilon) \ Metric.ball 0 R) :=
    measurableSet_ball.diff measurableSet_ball
  have hSf : lebesgue params.N
      (Metric.ball (0 : Space params.N) (R + epsilon) \ Metric.ball 0 R) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_ne_top.lt_top)
  have hzeroS : ∀ᵐ x ∂lebesgue params.N,
      x ∈ Metric.ball (0 : Space params.N) (R + epsilon) \ Metric.ball 0 R → u x = 0 := by
    filter_upwards [hzero] with x hx
    exact fun hxs => hx hxs.2
  exact insert_data hu hp hnonneg hnz hlambda hS hSf hzeroS

end TfcTf000.OuterShell
end
end

-- Conjectures.Tfc.Tf001.GroundJump
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Actual inner and outer shell variations for an original ground state

F026 composes the source S1-S5 under explicit S0 boundary data. Actual shell
volumes, admissible comparison functions, integrals and self-interaction costs
are used below; no normalized energy jet is postulated. Existence and production
of the stated S0 traces from a weak radial original ground state is a separate
RadialBoundary consumer, not an assumption silently removed by this module.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace TfcTf000.GroundJump

open ShellAverages

private theorem eventually_positive_thickness :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < eps := self_mem_nhdsWithin

private theorem eventually_thickness_lt {d : ℝ} (hd : 0 < d) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, eps < d :=
  (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds

private theorem zero_of_normalized_limit
    {ι : Type*} {L : Filter ι} {F m : ι → ℝ} {a : ℝ}
    (hm : Tendsto m L (𝓝 0)) (hmne : ∀ᶠ i in L, m i ≠ 0)
    (hF : Tendsto (fun i => F i / m i) L (𝓝 a)) : Tendsto F L (𝓝 0) := by
  have ht : Tendsto (fun i => F i / m i * m i) L (𝓝 0) := by
    simpa only [mul_zero] using hF.mul hm
  apply ht.congr'
  filter_upwards [hmne] with i hi
  exact div_mul_cancel₀ _ hi

/-- Uniform genuine shell traces pay the self-interaction remainder for the
actual indicator density. The trace predicate contains no integral conclusions. -/
theorem trace_indicator_selfInteraction_isLittleO
    {params : Parameters} (hp : params.IsAdmissible)
    {S : ℝ → Set (Space params.N)} {f : Profile params.N} {a : ℝ}
    (hf : AEStronglyMeasurable f (lebesgue params.N))
    (htrace : UniformShellTrace S f a)
    (hS : ∀ eps, MeasurableSet (S eps))
    (hSf : ∀ eps, lebesgue params.N (S eps) < ∞)
    (hmpos : ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < (lebesgue params.N).real (S eps))
    (hm : Tendsto (fun eps => (lebesgue params.N).real (S eps)) (𝓝[>] 0) (𝓝 0)) :
    (fun eps => SmallSetInteraction.densitySelfInteraction params.N params.alpha
      ((S eps).indicator f)) =o[𝓝[>] 0] (fun eps => (lebesgue params.N).real (S eps)) := by
  obtain ⟨delta, hd, hb⟩ := htrace.eventually_bounded
  apply SmallSetInteraction.densitySelfInteraction_isLittleO hp.1 hp.alpha_pos
    hp.alpha_lt_N (K := 1 + |a|) (by positivity) ?_ hm
  filter_upwards [eventually_positive_thickness, eventually_thickness_lt hd, hmpos]
    with eps he hed hme
  refine ⟨hS eps, (hSf eps).ne, hme, hf.indicator (hS eps), ?_, ?_⟩
  · exact Eventually.of_forall fun x hx => Set.indicator_of_notMem hx f
  · filter_upwards [hb eps he hed] with x hx
    by_cases hxs : x ∈ S eps
    · simpa only [Set.indicator_of_mem hxs] using hx hxs
    · simp only [Set.indicator_of_notMem hxs, norm_zero]
      positivity

/-- Actual S3b local and interaction jets, and eventual legality of the
removed original profile, under genuine inner traces. -/
theorem inner_shell_cost_limits
    {params : Parameters} {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) (hnz : NonzeroAE u)
    {R lam V : ℝ} (hR : 0 < R) (hlam : 0 < lam)
    (hut : UniformShellTrace (innerShell params.N R) u lam)
    (hVt : UniformShellTrace (innerShell params.N R) (potential params u) V) :
    (∀ᶠ eps : ℝ in 𝓝[>] 0,
      AdmissibleFunction params ((innerShell params.N R eps)ᶜ.indicator u) ∧
      NonzeroAE ((innerShell params.N R eps)ᶜ.indicator u)) ∧
    Tendsto (fun eps =>
      (localEnergy params ((innerShell params.N R eps)ᶜ.indicator u) - localEnergy params u) /
        innerVolume params.N R eps) (𝓝[>] 0) (𝓝 (-BoundaryScalar.localCost params.q lam)) ∧
    Tendsto (fun eps =>
      (interaction params ((innerShell params.N R eps)ᶜ.indicator u) - interaction params u) /
        innerVolume params.N R eps) (𝓝[>] 0) (𝓝 (-2 * V * lam ^ params.p)) := by
  have humeas := hu.1.aestronglyMeasurable
  have hrhomeas := absPow_aestronglyMeasurable humeas params.p
  have hVmeas : AEStronglyMeasurable (potential params u) (lebesgue params.N) :=
    SmallSetInteraction.densityPotential_aestronglyMeasurable hrhomeas
  have hmt : Tendsto (innerVolume params.N R) (𝓝[>] 0) (𝓝 0) := innerVolume_tendsto_zero hR
  have hmpos : ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < innerVolume params.N R eps := by
    filter_upwards [eventually_positive_thickness, eventually_thickness_lt hR] with eps he her
    exact innerVolume_pos hp.1 hR he her
  have hmne := hmpos.mono (fun _ h => h.ne')
  have hmassavg : Tendsto
      (fun eps => (∫ x in innerShell params.N R eps, |u x| ^ 2 ∂lebesgue params.N) /
        innerVolume params.N R eps) (𝓝[>] 0) (𝓝 (lam ^ 2)) := by
    simpa only [shellAverage, innerVolume, absPow, abs_of_pos hlam, Real.rpow_two] using
      inner_absPow_average_tendsto hp.1 hR humeas hut 2 (Or.inl hlam.ne')
  have hmasszero := zero_of_normalized_limit hmt hmne hmassavg
  have hw := InnerShell.eventually_remove_admissible_nonzero hu hnz
    (Eventually.of_forall (innerShell_measurable params.N R)) hmasszero
  let cfun : ℝ → ℝ := fun t => |t| ^ 2 / 2 + |t| ^ params.q / params.q
  have hccont : Continuous cfun :=
    ((continuous_abs.pow 2).div_const 2).add
      (((Real.continuous_rpow_const hp.q_pos.le).comp continuous_abs).div_const params.q)
  have hctrace : UniformShellTrace (innerShell params.N R)
      (fun x => |u x| ^ 2 / 2 + absPow params.q u x / params.q)
      (BoundaryScalar.localCost params.q lam) := by
    simpa only [cfun, absPow, BoundaryScalar.localCost, abs_of_pos hlam] using
      hut.comp hccont.continuousAt
  have hcavg := inner_average_tendsto hp.1 hR
    (hu.localEnergy_integrable hp).aestronglyMeasurable hctrace
  have hClimit : Tendsto (fun eps =>
      (localEnergy params ((innerShell params.N R eps)ᶜ.indicator u) - localEnergy params u) /
        innerVolume params.N R eps) (𝓝[>] 0) (𝓝 (-BoundaryScalar.localCost params.q lam)) := by
    apply hcavg.neg.congr
    intro eps
    rw [InnerShell.localEnergy_remove hu hp (innerShell_measurable params.N R eps)]
    simp only [shellAverage, innerVolume, neg_div]
  have hrhot : UniformShellTrace (innerShell params.N R) (absPow params.p u)
      (lam ^ params.p) := by
    simpa only [abs_of_pos hlam] using hut.absPow params.p (Or.inl hlam.ne')
  have hcross := inner_product_average_tendsto hp.1 hR hVmeas hrhomeas hVt hrhot
  have hsmall := trace_indicator_selfInteraction_isLittleO hp hrhomeas hrhot
    (innerShell_measurable params.N R) (innerShell_volume_finite params.N R) hmpos hmt
  have hself := hsmall.tendsto_div_nhds_zero
  have hDcalc (eps : ℝ) :
      interaction params ((innerShell params.N R eps)ᶜ.indicator u) - interaction params u =
      -2 * (∫ x in innerShell params.N R eps,
        potential params u x * absPow params.p u x ∂lebesgue params.N) +
      SmallSetInteraction.densitySelfInteraction params.N params.alpha
        ((innerShell params.N R eps).indicator (absPow params.p u)) := by
    have hcalc := hu.interaction_remove_set hp (innerShell_measurable params.N R eps)
    rw [← OuterShell.densitySelfInteraction_eq_coulombPair
      (hu.shell_coulomb_integrable hp (innerShell_measurable params.N R eps)).2] at hcalc
    exact hcalc
  have hDlimit := (hcross.const_mul (-2)).add hself
  have hleq : -2 * (V * lam ^ params.p) + 0 = -2 * V * lam ^ params.p := by ring
  rw [hleq] at hDlimit
  have hresult : Tendsto (fun eps =>
      (interaction params ((innerShell params.N R eps)ᶜ.indicator u) - interaction params u) /
        innerVolume params.N R eps) (𝓝[>] 0) (𝓝 (-2 * V * lam ^ params.p)) := by
    apply hDlimit.congr
    intro eps
    rw [hDcalc]
    dsimp only [shellAverage, innerVolume]
    ring
  exact ⟨hw, hClimit, hresult⟩

/-- Actual S4a local and interaction jets, with original admissibility and
nontriviality of the independently inserted shell family. -/
theorem outer_shell_cost_limits
    {params : Parameters} {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) (hnonneg : NonnegativeAE u) (hnz : NonzeroAE u)
    {R lam V : ℝ} (hR : 0 < R) (hlam : 0 < lam)
    (hzero : ∀ᵐ x ∂lebesgue params.N, x ∉ Metric.ball (0 : Space params.N) R → u x = 0)
    (hVt : UniformShellTrace (outerShell params.N R) (potential params u) V) :
    (∀ eps : ℝ, AdmissibleFunction params (OuterShell.insert u lam (outerShell params.N R eps)) ∧
      NonzeroAE (OuterShell.insert u lam (outerShell params.N R eps))) ∧
    Tendsto (fun eps =>
      (localEnergy params (OuterShell.insert u lam (outerShell params.N R eps)) - localEnergy params u) /
        outerVolume params.N R eps) (𝓝[>] 0) (𝓝 (BoundaryScalar.localCost params.q lam)) ∧
    Tendsto (fun eps =>
      (interaction params (OuterShell.insert u lam (outerShell params.N R eps)) - interaction params u) /
        outerVolume params.N R eps) (𝓝[>] 0) (𝓝 (2 * V * lam ^ params.p)) := by
  have hdata (eps : ℝ) := OuterShell.insert_ball_shell_data hu hp hnonneg hnz hlam R eps hzero
  have hmt : Tendsto (outerVolume params.N R) (𝓝[>] 0) (𝓝 0) := outerVolume_tendsto_zero hR
  have hmpos : ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < outerVolume params.N R eps := by
    filter_upwards [eventually_positive_thickness] with eps he
    exact outerVolume_pos hp.1 hR he
  have hClimit : Tendsto (fun eps =>
      (localEnergy params (OuterShell.insert u lam (outerShell params.N R eps)) - localEnergy params u) /
        outerVolume params.N R eps) (𝓝[>] 0) (𝓝 (BoundaryScalar.localCost params.q lam)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hmpos] with eps he
    dsimp only [outerShell]
    rw [(hdata eps).2.2.2.1]
    change BoundaryScalar.localCost params.q lam =
      (outerVolume params.N R eps * BoundaryScalar.localCost params.q lam) / outerVolume params.N R eps
    exact (mul_div_cancel_left₀ _ he.ne').symm
  have hVmeas : AEStronglyMeasurable (potential params u) (lebesgue params.N) :=
    SmallSetInteraction.densityPotential_aestronglyMeasurable
      (absPow_aestronglyMeasurable hu.1.aestronglyMeasurable params.p)
  have hcross := outer_average_tendsto hp.1 hR hVmeas hVt
  have hconstant : UniformShellTrace (outerShell params.N R)
      (fun _ : Space params.N => lam ^ params.p) (lam ^ params.p) := by
    intro eta heta
    refine ⟨1, zero_lt_one, fun _ _ _ => Eventually.of_forall (fun _ _ => ?_)⟩
    simpa only [sub_self, abs_zero] using heta.le
  have hsmall := trace_indicator_selfInteraction_isLittleO hp
    aestronglyMeasurable_const hconstant (outerShell_measurable params.N R)
    (outerShell_volume_finite params.N R) hmpos hmt
  have hlimit := (hcross.const_mul (2 * lam ^ params.p)).add hsmall.tendsto_div_nhds_zero
  have hleq : 2 * lam ^ params.p * V + 0 = 2 * V * lam ^ params.p := by ring
  rw [hleq] at hlimit
  have hDlimit : Tendsto (fun eps =>
      (interaction params (OuterShell.insert u lam (outerShell params.N R eps)) - interaction params u) /
        outerVolume params.N R eps) (𝓝[>] 0) (𝓝 (2 * V * lam ^ params.p)) := by
    apply hlimit.congr
    intro eps
    dsimp only [outerShell]
    rw [(hdata eps).2.2.2.2]
    dsimp only [OuterShell.constantPatch, shellAverage, outerVolume, outerShell]
    ring
  exact ⟨fun eps => ⟨(hdata eps).1, (hdata eps).2.2.1⟩, hClimit, hDlimit⟩

/-- S1-S5 composed for the actual physical shells. Only genuine S0 trace,
support and boundary-equation data remain explicit, with no cost-jet oracle. -/
theorem jump_law_of_boundary_traces
    {params : Parameters} {u : Profile params.N} (hu : IsGroundState params u)
    (hp2 : 2 < params.p) {R lam V : ℝ} (hR : 0 < R) (hlam : 0 < lam)
    (hzero : ∀ᵐ x ∂lebesgue params.N, x ∉ Metric.ball (0 : Space params.N) R → u x = 0)
    (hut : UniformShellTrace (innerShell params.N R) u lam)
    (hVinner : UniformShellTrace (innerShell params.N R) (potential params u) V)
    (hVouter : UniformShellTrace (outerShell params.N R) (potential params u) V)
    (hV : V = BoundaryScalar.boundaryNonlinearity params.p params.q lam) :
    lam ^ (params.q - 2) = params.q * (params.p - 2) / (2 * (params.q - params.p)) ∧
    lam = BoundaryScalar.jumpValue params.p params.q ∧
    lam = (params.q / 2) ^ (1 / (params.q - 2)) *
      BoundaryScalar.lambdaStar params.p params.q ∧
    BoundaryScalar.lambdaStar params.p params.q < lam ∧
    0 < deriv (BoundaryScalar.boundaryNonlinearity params.p params.q) lam := by
  obtain ⟨hwminus, hCminus, hDminus⟩ := inner_shell_cost_limits hu.isSolution.1 hu.isAdmissible
    hu.isSolution.2.2.1 hR hlam hut hVinner
  obtain ⟨hwplus, hCplus, hDplus⟩ := outer_shell_cost_limits hu.isSolution.1 hu.isAdmissible
    hu.isSolution.2.1 hu.isSolution.2.2.1 hR hlam hzero hVouter
  have hminpos : ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < innerVolume params.N R eps := by
    filter_upwards [eventually_positive_thickness, eventually_thickness_lt hR] with eps he her
    exact innerVolume_pos hu.isAdmissible.1 hR he her
  have hpluspos : ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < outerVolume params.N R eps := by
    filter_upwards [eventually_positive_thickness] with eps he
    exact outerVolume_pos hu.isAdmissible.1 hR he
  exact hu.boundary_law_of_original_family_cost_limits hp2 hlam hV hwminus
    (Eventually.of_forall hwplus) hminpos hpluspos
    (innerVolume_tendsto_zero hR) (outerVolume_tendsto_zero hR)
    hCminus hCplus hDminus hDplus

end TfcTf000.GroundJump
end
end

-- Conjectures.Tfc.Tf001.FinalRadialJump
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Original weak radial ground-state jump consumer

Claim TfcTf000-F023, consuming the independently authored physical shell composition.
The principal consumer assumes only the unchanged original ground state and a
weak positive-radius radial representative. Actual support, positive trace and
all sphere values come from GroundBoundary, not from boundary-data hypotheses.

The final literal wrapper also accepts the frozen RadialNonincreasingAtOrigin
predicate. This stronger all-radii predicate is not used as the original-source
proof route and does not establish radiality of arbitrary ground states.
-/

noncomputable section


open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.RadialBoundary

open TfcTf000.ShellAverages

/-- The actual S0 support/trace package feeds the separately proved original
shell composition with every full-real own-P competitor still available. -/
theorem WeakRadialWitness.jump_law_of_groundState {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : 2 < params.p) :
    (w.innerTrace w.supportRadius) ^ (params.q - 2) =
      params.q * (params.p - 2) / (2 * (params.q - params.p)) ∧
    w.innerTrace w.supportRadius = BoundaryScalar.jumpValue params.p params.q ∧
    w.innerTrace w.supportRadius =
      (params.q / 2) ^ (1 / (params.q - 2)) * BoundaryScalar.lambdaStar params.p params.q ∧
    BoundaryScalar.lambdaStar params.p params.q < w.innerTrace w.supportRadius ∧
    0 < deriv (BoundaryScalar.boundaryNonlinearity params.p params.q)
      (w.innerTrace w.supportRadius) := by
  obtain ⟨hR, hlam, hzero, hut, hVinner, hVouter⟩ :=
    w.original_boundary_data hu.isAdmissible hu.isSolution hp2
  exact GroundJump.jump_law_of_boundary_traces hu hp2 hR hlam hzero hut hVinner hVouter rfl

/-- Actual conclusions of the original strict jump argument, including physical
support and genuine uniform traces. This predicate contains no hypotheses. -/
def OriginalJumpBoundary (params : Parameters) (u : Profile params.N) (R lam : ℝ) : Prop :=
  0 < R ∧ 0 < lam ∧
  (∀ᵐ x ∂lebesgue params.N, x ∉ Metric.ball (0 : Space params.N) R → u x = 0) ∧
  UniformShellTrace (innerShell params.N R) u lam ∧
  UniformShellTrace (innerShell params.N R) (potential params u)
    (BoundaryScalar.boundaryNonlinearity params.p params.q lam) ∧
  UniformShellTrace (outerShell params.N R) (potential params u)
    (BoundaryScalar.boundaryNonlinearity params.p params.q lam) ∧
  (∀ x, ‖x‖ = R →
    potential params u x = BoundaryScalar.boundaryNonlinearity params.p params.q lam) ∧
  lam ^ (params.q - 2) = params.q * (params.p - 2) / (2 * (params.q - params.p)) ∧
  lam = BoundaryScalar.jumpValue params.p params.q ∧
  lam = (params.q / 2) ^ (1 / (params.q - 2)) * BoundaryScalar.lambdaStar params.p params.q ∧
  BoundaryScalar.lambdaStar params.p params.q < lam ∧
  0 < deriv (BoundaryScalar.boundaryNonlinearity params.p params.q) lam

/-- The source weak radial class yields an actual positive support radius and
positive jump value, with no origin-boundedness or boundary-data premise. -/
theorem WeakRadialWitness.original_jump_boundary {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : 2 < params.p) :
    ∃ R lam, OriginalJumpBoundary params u R lam := by
  obtain ⟨hR, hlam, hzero, hut, hVinner, hVouter⟩ :=
    w.original_boundary_data hu.isAdmissible hu.isSolution hp2
  refine ⟨w.supportRadius, w.innerTrace w.supportRadius, ?_⟩
  exact ⟨hR, hlam, hzero, hut, hVinner, hVouter,
    w.potential_eq_on_support_sphere hu.isAdmissible hu.isSolution hp2,
    w.jump_law_of_groundState hu hp2⟩

/-- A literal wrapper bridge for the frozen all-radii predicate. The nonnegative
part of its radial representative preserves the original profile a.e. This
bridge is not used to claim an origin bound in the weak source theorem. -/
theorem exists_weakRadialWitness_of_radialNonincreasingAtOrigin {N : ℕ} {u : Profile N}
    (hr : RadialNonincreasingAtOrigin u) (hn : NonnegativeAE u) :
    Nonempty (WeakRadialWitness u) := by
  obtain ⟨f, hf, hrep⟩ := hr
  refine ⟨⟨fun r => max (f (Real.toNNReal r)) 0, ?_,
    fun r _ => le_max_right _ _, ?_⟩⟩
  · intro r s _ _ hrs
    exact max_le_max_right 0 (hf (Real.toNNReal_mono hrs))
  · filter_upwards [hrep, hn] with x hx hnonneg
    change u x = max (f (Real.toNNReal ‖x‖)) 0
    rw [norm_toNNReal, ← hx, max_eq_left hnonneg]

/-- Conditional literal wrapper for the original typed radial predicate. It
does not assert that every arbitrary original ground state has this predicate. -/
theorem original_jump_boundary_of_radialNonincreasingAtOrigin {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : 2 < params.p)
    (hr : RadialNonincreasingAtOrigin u) :
    ∃ R lam, OriginalJumpBoundary params u R lam := by
  obtain ⟨w⟩ :=
    exists_weakRadialWitness_of_radialNonincreasingAtOrigin hr hu.isSolution.2.1
  exact w.original_jump_boundary hu hp2

end TfcTf000.RadialBoundary
end
end

-- Conjectures.Tfc.Tf001.OriginalGroundJump
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Original all-ground strict jump consumer after translation

Claim TfcTf000-F029, downstream composition with the frozen F023 weak-radial
jump consumer. The unchanged original ground predicate supplies the actual
translated weak radial ground through OriginalSymmetry. Its positive support
radius, genuine inner and outer traces, and jump value then follow from the
already proved weak-radial source argument. No radiality, origin bound,
boundary traces, known center, or stronger competitor class is assumed.

This candidate is staged only. Root owns actual dependency-ordered checks;
independent fidelity/proof acceptance remains separate.
-/

noncomputable section

namespace TfcTf000.OriginalSymmetry

open RadialBoundary

/-- Every unchanged original ground in the strict-jump exponent range has
an actual translated original ground satisfying the complete boundary law. -/
theorem original_ground_has_translated_jump_boundary {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : 2 < params.p) :
    ∃ v : Profile params.N, IsGroundState params v ∧ TranslationEquivalent u v ∧
      ∃ R lam : ℝ, OriginalJumpBoundary params v R lam := by
  obtain ⟨v, hv, htrans, hw⟩ := original_ground_has_translated_weakRadialWitness hu
  obtain ⟨w⟩ := hw
  obtain ⟨R, lam, hboundary⟩ := w.original_jump_boundary hv hp2
  exact ⟨v, hv, htrans, R, lam, hboundary⟩

end TfcTf000.OriginalSymmetry
end
end

-- Conjectures.Tfc.Tf001
section
open MeasureTheory
open scoped ENNReal

theorem Conjectures.Tfc.Tf001 : (by
    classical
    exact
    ∀ (N : ℕ) (α p q : ℝ),
    let X := EuclideanSpace ℝ (Fin N);
    let n : ℝ := N;
    let adm := 1 ≤ N ∧ 0 < α ∧ α < n ∧ (n+α)/n < p ∧ 2*n*p/(n+α) < q;
    let k := fun z : X => if z=0 then 0 else Real.Gamma ((n-α)/2) /
      (Real.pi^(n/2)*(2 : ℝ)^α*Real.Gamma (α/2)) * ‖z‖^(α-n);
    let V := fun (u : X → ℝ) (x : X) => ∫ y : X, k (x-y)*|u y|^p;
    let A := fun u : X → ℝ => ∫ x : X, |u x|^(2 : ℕ);
    let B := fun u : X → ℝ => ∫ x : X, |u x|^q;
    let D := fun u : X → ℝ => ∫ x : X, V u x*|u x|^p;
    let E := fun u => A u/2 + B u/q - D u/(2*p);
    let P := fun u => n*A u/2 + n*B u/q - (n+α)*D u/(2*p);
    let space := fun u : X → ℝ => MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume;
    let nz := fun u : X → ℝ => ¬ u =ᵐ[MeasureTheory.volume] 0;
    let sol := fun u : X → ℝ => space u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧ nz u ∧
      (∀ᵐ x ∂MeasureTheory.volume, u x+(u x)^(q-1)=V u x*(u x)^(p-1));
    let feasible := fun u : X → ℝ => space u ∧ nz u ∧ P u=0;
    let ground := fun u : X → ℝ => adm ∧ sol u ∧ feasible u ∧ ∀ w, feasible w → E u ≤ E w;
    let equiv := fun u v : X → ℝ => ∃ a : X, u =ᵐ[MeasureTheory.volume] (fun x => v (x-a));
    let weak := fun u : X → ℝ => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ioi 0) ∧
      (∀ r : ℝ, 0 < r → 0 ≤ f r) ∧ u =ᵐ[MeasureTheory.volume] (fun x => f ‖x‖);
    let b := fun s : ℝ => s^(2-p)+s^(q-p);
    let star : ℝ := ((p-2)/(q-p))^(1/(q-2));
    let jump : ℝ := (q*(p-2)/(2*(q-p)))^(1/(q-2));
    let trace := fun (S : ℝ → Set X) (f : X → ℝ) (a : ℝ) =>
      ∀ eta > (0:ℝ), ∃ delta > (0:ℝ), ∀ eps, 0 < eps → eps < delta →
        ∀ᵐ x ∂MeasureTheory.volume, x ∈ S eps → |f x-a| ≤ eta;
    let edge := fun (v : X → ℝ) (R L : ℝ) =>
      let ins := fun eps : ℝ => Metric.ball (0:X) R \ Metric.ball 0 (R-eps);
      let out := fun eps : ℝ => Metric.ball (0:X) (R+eps) \ Metric.ball 0 R;
      0 < R ∧ 0 < L ∧ (∀ᵐ x ∂MeasureTheory.volume, x ∉ Metric.ball (0:X) R → v x=0) ∧
      trace ins v L ∧ trace ins (V v) (b L) ∧ trace out (V v) (b L) ∧
      (∀ x:X, ‖x‖=R → V v x=b L) ∧ L^(q-2)=q*(p-2)/(2*(q-p)) ∧
      L=jump ∧ L=(q/2)^(1/(q-2))*star ∧ star<L ∧ 0 < deriv b L;
    (∀ u : X → ℝ, weak u → ground u → 2<p → ∃ R L, edge u R L) ∧
    (∀ u : X → ℝ, ground u → 2<p → ∃ v, ground v ∧ equiv u v ∧ ∃ R L, edge v R L)) := by
  intro N α p q X n adm k V A B D E P space nz sol feasible ground equiv weak b star jump trace edge
  let params : TfcTf000.Parameters := ⟨N, α, p, q⟩
  have hA (j : X → ℝ) : TfcTf000.massL2 j = A j := by
    unfold TfcTf000.massL2 TfcTf000.lebesgue
    rfl
  have hP (j : X → ℝ) : TfcTf000.pohozaev params j = P j := by
    unfold TfcTf000.pohozaev
    rw [hA]
    rfl
  have hE (j : X → ℝ) : TfcTf000.energy params j = E j := by
    unfold TfcTf000.energy TfcTf000.localEnergy
    rw [hA]
    rfl
  have hfeasible (j : X → ℝ) : TfcTf000.IsPohozaevCompetitor params j ↔ feasible j := by
    unfold TfcTf000.IsPohozaevCompetitor
    rw [hP]
    rfl
  have hground (j : X → ℝ) : TfcTf000.IsGroundState params j ↔ ground j := by
    change (adm ∧ sol j ∧ TfcTf000.IsPohozaevCompetitor params j ∧
      ∀ w : X → ℝ, TfcTf000.IsPohozaevCompetitor params w →
        TfcTf000.energy params j ≤ TfcTf000.energy params w) ↔ _
    simp only [ground, hfeasible, hE]
  have hEdge (u : X → ℝ) (R L : ℝ)
      (h : TfcTf000.RadialBoundary.OriginalJumpBoundary params u R L) : edge u R L := by
    rcases h with ⟨hR, hL, hzero, hinner, hpotInner, hpotOuter, hsphere,
      hbalance, hjump, hstar, hlt, hderiv⟩
    exact ⟨hR, hL, hzero, hinner, hpotInner, hpotOuter, hsphere,
      hbalance, hjump, hstar, hlt, hderiv⟩
  constructor
  · intro u hweak hu hp
    rcases hweak with ⟨f, hf, hnn, hae⟩
    let w : TfcTf000.RadialBoundary.WeakRadialWitness u := ⟨f, hf, hnn, hae⟩
    obtain ⟨R, L, h⟩ := TfcTf000.RadialBoundary.WeakRadialWitness.original_jump_boundary
      (params := params) (u := u) w ((hground u).mpr hu) hp
    exact ⟨R, L, hEdge u R L h⟩
  · intro u hu hp
    obtain ⟨v, hv, heq, R, L, h⟩ :=
      TfcTf000.OriginalSymmetry.original_ground_has_translated_jump_boundary
        (params := params) (u := u) ((hground u).mpr hu) hp
    exact ⟨v, (hground v).mp hv, heq, R, L, hEdge v R L h⟩
end

end TF075Prior
