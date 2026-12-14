import Conjectures.Tfc.Tf000
import Conjectures.Tfc.Tf001.ShellInteraction
import Conjectures.Tfc.Tf001.SmallSetInteraction
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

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
