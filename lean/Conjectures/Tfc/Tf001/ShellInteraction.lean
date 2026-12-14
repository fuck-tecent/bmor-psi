import Conjectures.Tfc.Tf000
import Mathlib.MeasureTheory.Integral.Bochner.Set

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
