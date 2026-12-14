import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

private lemma exists_open_set_nhds_poisson {Y : Type*} [TopologicalSpace Y] {x : Y} {S : Set Y}
    (h : S ∈ nhds x) : ∃ V ⊆ S, IsOpen V ∧ x ∈ V := mem_nhds_iff.mp h

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.Analysis.Harmonic.Subharmonic
section

/-!
# Subharmonic functions on subsets of ℂ

For a closed disk the condition is continuity up to the boundary, subharmonic on the
interior. More generally Subharmonic is contravariant in its set argument for arbitrary subsets
(`Subharmonic.mono`).
-/

section
noncomputable section
namespace OAI.Analysis.Harmonic

open Set Metric Real Filter InnerProductSpace
open scoped Topology ComplexConjugate

/-- (Continuous) subharmonic function, formulated via local submean.
On nonopens this means continuous, subharmonic on the interior. -/
structure Subharmonic (f : ℂ → ℝ) (s : Set ℂ) : Prop where
  continuousOn : ContinuousOn f s
  local_le : ∀ z ∈ interior s, ∀ᶠ r in 𝓝[>] (0 : ℝ), f z ≤ circleAverage f z r

namespace Subharmonic

variable {f g : ℂ → ℝ} {s t : Set ℂ} {z : ℂ} {r : ℝ}

theorem mono (hf : Subharmonic f s) (ht : t ⊆ s) : Subharmonic f t :=
  ⟨hf.continuousOn.mono ht, fun z hz ↦ hf.local_le z (interior_mono ht hz)⟩

theorem of_interior (hf : ContinuousOn f s) (hi : Subharmonic f (interior s)) : Subharmonic f s :=
  ⟨hf, by simpa using hi.local_le⟩

theorem of_locally (hf : ContinuousOn f s) (h : ∀ z ∈ interior s, ∃ t ∈ 𝓝 z, Subharmonic f t) :
    Subharmonic f s := by
  refine ⟨hf, fun z hz ↦ ?_⟩
  obtain ⟨t, ht, ht'⟩ := h z hz
  exact ht'.local_le z (mem_interior_iff_mem_nhds.mpr ht)

theorem small (hz : z ∈ interior s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ closedBall z r ⊆ s :=
  (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds <|
    eventually_closedBall_subset (mem_interior_iff_mem_nhds.mp hz)))

theorem congr (hf : Subharmonic f s) (he : EqOn g f s) : Subharmonic g s := by
  refine ⟨hf.continuousOn.congr he, fun z hz ↦ ?_⟩
  filter_upwards [hf.local_le z hz, small hz] with r hr ⟨hr₀, hs⟩
  rw [he (interior_subset hz), circleAverage_congr_sphere (f₂ := f)]
  · exact hr
  · rw [abs_of_pos hr₀]
    exact he.mono (sphere_subset_closedBall.trans hs)

theorem const (a : ℝ) : Subharmonic (fun _ ↦ a) s :=
  ⟨continuousOn_const, by simp [circleAverage_const]⟩

theorem add (hf : Subharmonic f s) (hg : Subharmonic g s) : Subharmonic (fun z ↦ f z + g z) s := by
  refine ⟨hf.continuousOn.add hg.continuousOn, fun z hz ↦ ?_⟩
  filter_upwards [hf.local_le z hz, hg.local_le z hz, small hz] with r hfr hgr ⟨hr₀, hs⟩
  have hs' := sphere_subset_closedBall.trans hs
  rw [circleAverage_fun_add ((hf.continuousOn.mono hs').circleIntegrable hr₀.le)
    ((hg.continuousOn.mono hs').circleIntegrable hr₀.le)]
  exact add_le_add hfr hgr

theorem add_const (hf : Subharmonic f s) (a : ℝ) : Subharmonic (fun z ↦ f z + a) s := hf.add (const a)

theorem sum {ι} {u : Finset ι} {F : ι → ℂ → ℝ} (h : ∀ i ∈ u, Subharmonic (F i) s) :
    Subharmonic (fun z ↦ ∑ i ∈ u, F i z) s := by
  classical
  induction u using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i u hnot ih =>
    simp only [Finset.sum_insert hnot]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

theorem nonneg_mul (hf : Subharmonic f s) {a : ℝ} (ha : 0 ≤ a) : Subharmonic (fun z ↦ a * f z) s := by
  refine ⟨continuousOn_const.mul hf.continuousOn, fun z hz ↦ ?_⟩
  filter_upwards [hf.local_le z hz] with r hr
  exact (mul_le_mul_of_nonneg_left hr ha).trans (circleAverage_smul (a := a) (f := f)).symm.le

/-- Local Subharmonic supports suffice. -/
theorem of_support (hf : ContinuousOn f s)
    (h : ∀ z ∈ interior s, ∃ t ∈ 𝓝 z, ∃ g : ℂ → ℝ, Subharmonic g t ∧
      f z ≤ g z ∧ ∀ w ∈ t, g w ≤ f w) : Subharmonic f s := by
  refine ⟨hf, fun z hz ↦ ?_⟩
  obtain ⟨t, ht, g, hg, he, he'⟩ := h z hz
  have hz' := mem_interior_iff_mem_nhds.mpr ht
  filter_upwards [hg.local_le z hz', small hz, small hz'] with r hgr ⟨hr₀, hs⟩ ⟨_, ht'⟩
  refine he.trans (hgr.trans (circleAverage_mono
    ((hg.continuousOn.mono (sphere_subset_closedBall.trans ht')).circleIntegrable hr₀.le)
    ((hf.mono (sphere_subset_closedBall.trans hs)).circleIntegrable hr₀.le) ?_))
  rw [abs_of_pos hr₀]
  exact fun w hw ↦ he' w (ht' (sphere_subset_closedBall hw))

theorem sup (hf : Subharmonic f s) (hg : Subharmonic g s) : Subharmonic (fun z ↦ max (f z) (g z)) s := by
  refine of_support (hf.continuousOn.sup hg.continuousOn)
    (fun z hz ↦ ⟨s, mem_interior_iff_mem_nhds.mp hz, ?_⟩)
  rcases le_total (f z) (g z) with h | h
  · exact ⟨g, hg, max_le h le_rfl, fun _ _ ↦ le_max_right ..⟩
  · exact ⟨f, hf, max_le le_rfl h, fun _ _ ↦ le_max_left ..⟩

theorem harmonic (hf : ContinuousOn f s) (hi : HarmonicOnNhd f (interior s)) : Subharmonic f s := by
  refine ⟨hf, fun z hz ↦ ?_⟩
  filter_upwards [small (s := interior s) (by simpa using hz)] with r ⟨hr, hs⟩
  refine (InnerProductSpace.HarmonicOnNhd.circleAverage_eq ?_).symm.le
  rw [abs_of_pos hr]
  exact fun w hw ↦ hi w (hs hw)

theorem harmonicOnNhd (hf : HarmonicOnNhd f s) : Subharmonic f s :=
  harmonic hf.continuousOn (fun w hw ↦ hf w (interior_subset hw))

theorem avg_lt (hr : 0 ≤ r) (hf : ContinuousOn f (sphere z r))
    (hg : ContinuousOn g (sphere z r))
    (hle : ∀ w ∈ sphere z r, f w ≤ g w) (hlt : ∃ w ∈ sphere z r, f w < g w) :
    circleAverage f z r < circleAverage g z r := by
  obtain ⟨w, hw, hw'⟩ := hlt
  obtain ⟨t, ht, rfl⟩ : w ∈ circleMap z r '' Ioc 0 (2 * π) := by
    rwa [image_circleMap_Ioc, abs_of_nonneg hr]
  rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt two_pi_pos
    (hf.comp' (continuous_circleMap ..).continuousOn (fun t _ ↦ circleMap_mem_sphere _ hr t))
    (hg.comp' (continuous_circleMap ..).continuousOn (fun t _ ↦ circleMap_mem_sphere _ hr t))
    (fun t _ ↦ hle _ (circleMap_mem_sphere _ hr t))
    ⟨t, Ioc_subset_Icc_self ht, hw'⟩

/-- Strong maximum principle (local). -/
theorem of_localMax (hf : Subharmonic f s) (hz : z ∈ interior s) (hm : IsLocalMax f z) :
    ∀ᶠ w in 𝓝 z, f w = f z := by
  have h : z ∈ interior (s ∩ {w | f w ≤ f z}) :=
    mem_interior_iff_mem_nhds.mpr (inter_mem (mem_interior_iff_mem_nhds.mp hz) hm)
  obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((hf.local_le z hz).and (small h))
  filter_upwards [ball_mem_nhds z hr] with w hw
  by_cases e : w = z
  · rw [e]
  obtain ⟨hle, hd, hs⟩ := hr' (show dist w z ∈ Ioo 0 r from ⟨dist_pos.mpr e, hw⟩)
  have hs' := sphere_subset_closedBall.trans hs
  by_contra hne
  have hlt := lt_of_le_of_ne (hs' (show w ∈ sphere z (dist w z) from rfl)).2 hne
  exact (avg_lt hd.le (hf.continuousOn.mono (hs'.trans inter_subset_left))
    (continuousOn_const (c := f z)) (fun x hx ↦ (hs' hx).2) ⟨w, rfl, hlt⟩).not_ge
    ((circleAverage_const ..).le.trans hle)

theorem le_const (hf : Subharmonic f s) (hs : IsCompact s) {a : ℝ}
    (h : ∀ w ∈ frontier s, f w ≤ a) : ∀ w ∈ s, f w ≤ a := by
  by_contra! he
  obtain ⟨w, hw, hw'⟩ := he
  obtain ⟨z, hz, hm⟩ := hs.exists_isMaxOn ⟨w, hw⟩ hf.continuousOn
  have hp : a < f z := hw'.trans_le (hm hw)
  have hc : IsClopen (s ∩ f ⁻¹' {f z}) := by
    constructor
    · exact hf.continuousOn.preimage_isClosed_of_isClosed hs.isClosed isClosed_singleton
    · refine isOpen_iff_mem_nhds.mpr ?_
      rintro x ⟨hx, e : f x = f z⟩
      have hi : x ∈ interior s := by
        by_contra hn
        exact hp.not_ge (e.ge.trans (h x ⟨subset_closure hx, hn⟩))
      have hn := mem_interior_iff_mem_nhds.mp hi
      have hmx : IsLocalMax f x :=
        (eventually_mem_set.mpr hn).mono (fun _ hy ↦ (hm hy).trans e.ge)
      exact inter_mem hn ((hf.of_localMax hi hmx).mono (fun _ hy ↦ hy.trans e))
  have heq : s = univ := eq_univ_of_forall fun x ↦
    (show x ∈ s ∩ f ⁻¹' {f z} from (hc.eq_univ ⟨z, hz, rfl⟩).ge (mem_univ x)).1
  rw [heq] at hs
  exact NoncompactSpace.noncompact_univ hs

theorem le_harmonic (hf : Subharmonic f s) (hs : IsCompact s)
    (hg : ContinuousOn g s) (hi : HarmonicOnNhd g (interior s))
    (h : ∀ w ∈ frontier s, f w ≤ g w) : ∀ w ∈ s, f w ≤ g w := by
  simpa [← sub_eq_add_neg] using
    (hf.add (harmonic hg.neg hi.neg)).le_const hs (a := 0) (by simpa [← sub_eq_add_neg])

theorem le_const_closedBall (hf : Subharmonic f (closedBall z r)) (hr : 0 < r) {a : ℝ}
    (h : ∀ w ∈ sphere z r, f w ≤ a) : ∀ w ∈ closedBall z r, f w ≤ a :=
  hf.le_const (isCompact_closedBall ..) (by rwa [frontier_closedBall _ hr.ne'])

theorem le_harmonic_closedBall (hf : Subharmonic f (closedBall z r)) (hr : 0 < r)
    (hg : HarmonicContOnCl g (ball z r))
    (h : ∀ w ∈ sphere z r, f w ≤ g w) :
    ∀ w ∈ closedBall z r, f w ≤ g w :=
  hf.le_harmonic (isCompact_closedBall ..)
    (by rw [← closure_ball _ hr.ne']; exact hg.continuousOn)
    (by rw [interior_closedBall _ hr.ne']; exact hg.harmonicOnNhd)
    (by rwa [frontier_closedBall _ hr.ne'])

end Subharmonic

end OAI.Analysis.Harmonic

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
section

/-!
# Holomorphic implies analytic in several variables

For a map from a finite-dimensional complex normed space into a complex Banach space,
analyticity at a point is equivalent to differentiability on a neighborhood (`analyticAt_iff`).
Also give criteria via separate differentiability (with continuity), and via a separating
family of linear probes on the target, e.g., point evaluations on a function space.

Idea: induct over the source coordinates, using one-variable Cauchy in the last coordinate;
the value in the interior depends jointly analytically on the coordinate and the boundary
data (in the uniform norm). Apply induction to show analytic dependence of that boundary data
on the preceding coordinates; use probes at each step so the Cauchy formula holds.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Metric Filter
open scoped Topology

variable {X Y E F : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]

section Boundary
/-! Cauchy reconstruction operator: linear in the boundary values and
analytic in the point. -/

abbrev Bdy (r : ℝ) := ↥(sphere (0 : ℂ) r)
variable {r : ℝ}

open Classical in
def extBdy (g : C(Bdy r, E)) (z : ℂ) : E :=
  if h : z ∈ sphere 0 r then g ⟨z, h⟩ else 0

omit [NormedSpace ℂ E] in
lemma extBdy_eq (g : C(Bdy r, E)) {z : ℂ} (hz : z ∈ sphere 0 r) :
    extBdy g z = g ⟨z, hz⟩ := dite_eq_left hz

omit [NormedSpace ℂ E] in
lemma circleInt_extBdy (hr : 0 ≤ r) (g : C(Bdy r, E)) :
    CircleIntegrable (extBdy g) 0 r := by
  apply ContinuousOn.circleIntegrable hr
  rw [continuousOn_iff_continuous_domRestrict]
  exact g.continuous.congr fun z ↦ (extBdy_eq g z.property).symm

open circleIntegral in
def bdyCLM (hr : 0 ≤ r) : C(Bdy r, E) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ circleIntegral (extBdy g) 0 r
      map_add' := by
        intro g h
        rw [← integral_add (circleInt_extBdy hr g) (circleInt_extBdy hr h)]
        exact integral_congr hr fun z hz ↦ by simp only [extBdy_eq _ hz]; rfl
      map_smul' := by
        intro c g
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr hr fun z hz ↦ by simp only [extBdy_eq _ hz]; rfl }
    (2 * Real.pi * r)
    (fun g ↦ norm_integral_le_of_norm_le_const hr (fun z hz ↦ by
      rw [extBdy_eq _ hz]
      apply g.norm_coe_le_norm))

def denom (r : ℝ) (w : ℂ) : C(Bdy r, ℂ) :=
  (⟨Subtype.val, continuous_subtype_val⟩ : C(Bdy r, ℂ)) - w • 1

lemma denom_apply (w : ℂ) (z : Bdy r) : denom r w z = z.val - w := by
  change z.val - w * 1 = z.val - w
  rw [mul_one]

lemma denom_isUnit {w : ℂ} (hw : w ∈ ball 0 r) : IsUnit (denom r w) := by
  have h (z : Bdy r) : denom r w z ≠ 0 := by
    rw [denom_apply, sub_ne_zero]
    rintro rfl
    exact (mem_ball.1 hw).ne z.property
  refine IsUnit.of_mul_eq_one ⟨_, (denom r w).continuous.inv₀ h⟩ ?_
  exact ContinuousMap.ext fun z ↦ mul_inv_cancel₀ (h z)

lemma inverse_denom_apply {w : ℂ} (hw : w ∈ ball 0 r) (z : Bdy r) :
    Ring.inverse (denom r w) z = (z.val - w)⁻¹ := by
  rw [← denom_apply]
  symm
  apply inv_eq_of_mul_eq_one_right
  exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (denom_isUnit hw)) z

def reconstruct (hr : 0 ≤ r) (w : ℂ) (g : C(Bdy r, E)) : E :=
  (2 * Real.pi * Complex.I)⁻¹ • bdyCLM hr (Ring.inverse (denom r w) • g)

lemma analytic_reconstruct (hr : 0 ≤ r) {y : Y}
    {w : Y → ℂ} {g : Y → C(Bdy r, E)}
    (hw : w y ∈ ball 0 r) (hwa : AnalyticAt ℂ w y) (hg : AnalyticAt ℂ g y) :
    AnalyticAt ℂ (fun t ↦ reconstruct hr (w t) (g t)) y := by
  have : IsScalarTower ℂ C(Bdy r, ℂ) C(Bdy r, E) :=
    ⟨fun c a b ↦ ContinuousMap.ext fun z ↦ smul_assoc c (a z) (b z)⟩
  have : IsBoundedSMul C(Bdy r, ℂ) C(Bdy r, E) :=
    IsBoundedSMul.of_norm_smul_le fun a b ↦
      ((a • b).norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun z ↦
        (norm_smul_le (a z) (b z)).trans (mul_le_mul
          (a.norm_coe_le_norm z) (b.norm_coe_le_norm z) (norm_nonneg _) (norm_nonneg _))
  have hd : AnalyticAt ℂ (fun t ↦ denom r (w t)) y :=
    analyticAt_const.sub (hwa.smul analyticAt_const)
  have hi : AnalyticAt ℂ Ring.inverse (denom r (w y)) :=
    analyticAt_inverse (denom_isUnit hw).unit
  unfold reconstruct
  exact analyticAt_const.smul <|
    ((bdyCLM (E := E) hr).analyticAt _).comp ((hi.comp_of_eq hd rfl).smul hg)

variable [CompleteSpace E] [CompleteSpace F]

lemma map_circleIntegral_aux (L : E →L[ℂ] F) {c : ℂ} {g : ℂ → E}
    (hg : CircleIntegrable g c r) :
    L (circleIntegral g c r) = circleIntegral (fun z ↦ L (g z)) c r := by
  simpa only [circleIntegral, map_smul] using (L.intervalIntegral_comp_comm hg.out).symm

lemma map_reconstruct (hr : 0 ≤ r) {w : ℂ} (hw : w ∈ ball 0 r)
    (L : E →L[ℂ] F) {g : C(Bdy r, E)} {f : ℂ → F}
    (he : ∀ z : Bdy r, L (g z) = f z.val)
    (hd : DifferentiableOn ℂ f (closedBall 0 r)) :
    L (reconstruct hr w g) = f w := by
  have h : L (bdyCLM hr (Ring.inverse (denom r w) • g)) =
      circleIntegral (fun z ↦ (z - w)⁻¹ • f z) 0 r := by
    refine (map_circleIntegral_aux L (circleInt_extBdy hr _)).trans ?_
    refine circleIntegral.integral_congr hr fun z hz ↦ ?_
    rw [extBdy_eq _ hz]
    change L (Ring.inverse (denom r w) ⟨z, hz⟩ • g ⟨z, hz⟩) = _
    rw [map_smul, inverse_denom_apply hw, he]
  rw [reconstruct, map_smul, h, hd.circleIntegral_sub_inv_smul hw,
    inv_smul_smul₀ Complex.two_pi_I_ne_zero]

end Boundary

lemma line_shift {f : X → E} (v : X) (x : X) (z : ℂ) :
    DifferentiableAt ℂ (fun t : ℂ ↦ f (x + t • v)) z ↔
      LineDifferentiableAt ℂ f (x + z • v) v := by
  rw [differentiableAt_iff_comp_const_add (b := z), neg_add_cancel]
  simp only [LineDifferentiableAt, add_smul, add_assoc]

lemma line_translate {f : X → E} {x d v : X} (h : LineDifferentiableAt ℂ f (x + d) v) :
    LineDifferentiableAt ℂ (fun q ↦ f (q + d)) x v := by
  simpa only [LineDifferentiableAt, add_right_comm x _ d] using h

lemma exists_box {x : X} {U : Set X} (hU : U ∈ 𝓝 x) (d : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ r : ℝ, 0 < r ∧
      ∀ q ∈ V, ∀ z ∈ closedBall (0 : ℂ) r, q + z • d ∈ U := by
  have ht : Tendsto (fun p : X × ℂ ↦ p.1 + p.2 • d) (𝓝 (x, 0)) (𝓝 x) := by
    refine Continuous.tendsto' ?_ _ _ (by simp)
    fun_prop
  obtain ⟨V, W, hV, hx, hW, h0, hs⟩ := mem_nhds_prod_iff'.mp (ht hU)
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds h0)
  exact ⟨V, hV, hx, r, hr, fun q hq z hz ↦ @hs (q,z) ⟨hq, hrW hz⟩⟩

omit [NormedSpace ℂ E] in
lemma exists_boundary {f : X → E} {U V : Set X} {d : X} {r : ℝ}
    (hf : ContinuousOn f U)
    (hbox : ∀ q ∈ V, ∀ z ∈ closedBall (0 : ℂ) r, q + z • d ∈ U) :
    ∃ g : X → C(Bdy r, E), ContinuousOn g V ∧
      ∀ q ∈ V, ∀ z : Bdy r, g q z = f (q + z.val • d) := by
  refine ⟨fun q ↦ ContinuousMap.mkD (fun z ↦ f (q + z.val • d)) 0,
    ContinuousMap.continuousOn_mkD_of_uncurry _ _ ?_, ?_⟩
  · exact hf.comp
      (continuous_fst.add ((continuous_subtype_val.comp continuous_snd).smul
        continuous_const)).continuousOn
      (fun p hp ↦ hbox _ hp.1 _ (sphere_subset_closedBall p.2.property))
  · intro q hq z
    apply ContinuousMap.mkD_apply_of_continuous
    exact hf.comp_continuous (continuous_const.add (continuous_subtype_val.smul continuous_const))
      (fun t ↦ hbox _ hq _ (sphere_subset_closedBall t.property))

variable [CompleteSpace E] [CompleteSpace F]

/-- With continuity and separate holomorphy (tested by a separating family `P`) in
finitely many directions, restriction to their span is analytic. -/
lemma analytic_shift {ι κ : Type*}
    {v : ι → X} {s : Finset ι} {x : X} {y : Y} {w : ι → Y → ℂ}
    (hw : ∀ i, AnalyticAt ℂ (w i) y) (hwy : ∀ i, w i y = 0)
    {f : X → E} {U : Set X} (hU : U ∈ 𝓝 x) (hf : ContinuousOn f U)
    (P : κ → E →L[ℂ] F) (sep : ∀ a b, (∀ k, P k a = P k b) → a = b)
    (hd : ∀ q ∈ U, ∀ i ∈ s, ∀ k, LineDifferentiableAt ℂ (P k ∘ f) q (v i)) :
    AnalyticAt ℂ (fun t ↦ f (x + ∑ i ∈ s, w i t • v i)) y := by
  classical
  induction s using Finset.induction_on generalizing E U κ with
  | empty =>
    simp only [Finset.sum_empty]
    exact analyticAt_const
  | @insert i s his ih =>
    -- Isolate the coordinate i.
    obtain ⟨V, hV, hx, r, hr, hbox⟩ := exists_box hU (v i)
    obtain ⟨g, hg, he⟩ := exists_boundary hf hbox
    let Q (p : κ × Bdy r) := (P p.1).comp (ContinuousMap.evalCLM ℂ p.2)
    let u (t : Y) := x + ∑ j ∈ s, w j t • v j
    have hgu : AnalyticAt ℂ (fun t ↦ g (u t)) y := by
      -- Induction with boundary probes.
      refine ih (hV.mem_nhds hx) hg Q ?_ ?_
      · exact fun a b h ↦ ContinuousMap.ext fun z ↦ sep _ _ fun k ↦ h (k,z)
      · rintro q hq j hj ⟨k,z⟩
        have h := hd _ (hbox q hq _ (sphere_subset_closedBall z.property)) j
          (Finset.mem_insert_of_mem hj) k
        refine (line_translate h).congr_of_eventuallyEq ?_
        filter_upwards [hV.mem_nhds hq] with t ht
        exact congrArg (P k) (he _ ht z)
    -- Evaluate via Cauchy.
    have hiy : w i y ∈ ball 0 r := hwy i ▸ mem_ball_self hr
    have hu : ContinuousAt u y := by
      have hwc := fun i ↦ (hw i).continuousAt
      unfold u
      fun_prop
    have huy : u y ∈ V := by simpa [u, hwy] using hx
    refine (analytic_reconstruct hr.le hiy (hw i) hgu).congr ?_
    filter_upwards [hu (hV.mem_nhds huy), (hw i).continuousAt (isOpen_ball.mem_nhds hiy)]
      with t hut ht
    rw [Finset.sum_insert his, add_comm (w i t • v i), ← add_assoc]
    refine sep _ _ fun k ↦ map_reconstruct hr.le ht (P k)
      (f := fun z ↦ P k (f (u t + z • v i))) (fun z ↦ congrArg (P k) (he _ hut z)) ?_
    intro z hz
    exact ((line_shift _ _ _).mpr
      (hd _ (hbox _ hut z hz) _ (Finset.mem_insert_self ..) k)).differentiableWithinAt

section

variable [FiniteDimensional ℂ X] {f : X → E} {x : X} {ι κ : Type*}

/-- A continuous function on a neighborhood, which is separately holomorphic along
each coordinate there after testing by a separating family, is analytic at the point. -/
theorem analyticAt_of_probe_basis [Finite ι] (b : Module.Basis ι ℂ X)
    (P : κ → E →L[ℂ] F) (sep : ∀ a c, (∀ k, P k a = P k c) → a = c)
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
      ∀ i k, LineDifferentiableAt ℂ (P k ∘ f) y (b i)) :
    AnalyticAt ℂ f x := by
  let := Fintype.ofFinite ι
  obtain ⟨U, hU, h⟩ := eventually_iff_exists_mem.mp h
  let w (i : ι) (t : X) := b.coord i (t - x)
  have hw (i : ι) : AnalyticAt ℂ (w i) x :=
    ((b.coord i).toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  refine (analytic_shift (s := Finset.univ) (v := b) hw (by simp [w]) hU
    (fun y hy ↦ (h y hy).1.continuousWithinAt) P sep (fun y hy i _ ↦ (h y hy).2 i)).congr ?_
  exact Eventually.of_forall fun t ↦ by
    simp only [w, Module.Basis.coord_apply, b.sum_repr, add_sub_cancel]

theorem analyticAt_of_basis [Finite ι] (b : Module.Basis ι ℂ X)
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ i, LineDifferentiableAt ℂ f y (b i)) :
    AnalyticAt ℂ f x :=
  analyticAt_of_probe_basis b (fun _ : Unit ↦ .id ℂ E)
    (fun _ _ he ↦ he ()) (h.mono fun _ hy ↦ ⟨hy.1, fun i _ ↦ hy.2 i⟩)

theorem analyticAt_of_lines
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ v, LineDifferentiableAt ℂ f y v) :
    AnalyticAt ℂ f x :=
  analyticAt_of_basis (Module.finBasis ℂ X) (h.mono fun _ hy ↦ ⟨hy.1, fun _ ↦ hy.2 _⟩)

theorem analyticAt_iff :
    AnalyticAt ℂ f x ↔ ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y :=
  ⟨fun h ↦ h.eventually_analyticAt.mono (fun _ ↦ AnalyticAt.differentiableAt),
   fun h ↦ analyticAt_of_lines (h.mono fun _ hy ↦
     ⟨hy.continuousAt, fun _ ↦ hy.lineDifferentiableAt⟩)⟩

theorem analyticOnNhd_iff {s : Set X} (hs : IsOpen s) :
    AnalyticOnNhd ℂ f s ↔ DifferentiableOn ℂ f s :=
  ⟨AnalyticOnNhd.differentiableOn, fun h _ hx ↦
    analyticAt_iff.2 (mem_of_superset (hs.mem_nhds hx) fun _ hy ↦
      h.differentiableAt (hs.mem_nhds hy))⟩

/-- Analyticity detected by separating probes (with continuity). -/
theorem analyticAt_iff_probe
    (P : κ → E →L[ℂ] F) (sep : ∀ a c, (∀ k, P k a = P k c) → a = c) :
    AnalyticAt ℂ f x ↔ ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ k, AnalyticAt ℂ (P k ∘ f) y :=
  ⟨fun h ↦ h.eventually_analyticAt.mono fun _ hy ↦
    ⟨hy.continuousAt, fun k ↦ ((P k).analyticAt _).comp hy⟩,
   fun h ↦ analyticAt_of_probe_basis (Module.finBasis ℂ X) P sep (h.mono fun _ hy ↦
     ⟨hy.1, fun _ k ↦ (hy.2 k).differentiableAt.lineDifferentiableAt⟩)⟩

/-- To prove analyticity into `C(K,E)` with `K` compact it suffices to prove continuity
and analyticity of each evaluation, on a common neighborhood. -/
theorem analyticAt_continuousMap_iff
    {K : Type*} [TopologicalSpace K] [CompactSpace K] {g : X → C(K, E)} :
    AnalyticAt ℂ g x ↔ ∀ᶠ y in 𝓝 x, ContinuousAt g y ∧
      ∀ k : K, AnalyticAt ℂ (fun z ↦ g z k) y :=
  analyticAt_iff_probe (f := g) (F := E) (κ := K) (x := x)
    (ContinuousMap.evalCLM ℂ) (fun _ _ h ↦ ContinuousMap.ext h)

/-- Separate differentiability in each coordinate, with continuity. -/
theorem analyticAt_pi_domain [Fintype ι] [DecidableEq ι]
    {g : (ι → ℂ) → E} {x : ι → ℂ}
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt g y ∧
      ∀ i, DifferentiableAt ℂ (fun z ↦ g (Function.update y i z)) (y i)) :
    AnalyticAt ℂ g x := by
  refine analyticAt_of_basis (Pi.basisFun ℂ ι) (h.mono fun y hy ↦ ⟨hy.1, fun i ↦ ?_⟩)
  have hd := hy.2 i
  rw [differentiableAt_iff_comp_const_add (b := y i), neg_add_cancel] at hd
  rw [Pi.basisFun_apply]
  have he (z : ℂ) : Function.update y i (y i + z) = y + z • Pi.single i (1 : ℂ) := by
    funext j
    obtain rfl | hn := eq_or_ne j i
    · simp
    · simp [hn]
  simp only [he] at hd
  exact hd

theorem analyticAt_prod_domain [FiniteDimensional ℂ Y] {g : X × Y → E} {x : X × Y}
    (h : ∀ᶠ p in 𝓝 x, ContinuousAt g p ∧
      DifferentiableAt ℂ (fun z ↦ g (z, p.2)) p.1 ∧ DifferentiableAt ℂ (fun z ↦ g (p.1, z)) p.2) :
    AnalyticAt ℂ g x := by
  let b := Module.finBasis ℂ X
  let c := Module.finBasis ℂ Y
  refine analyticAt_of_basis (b.prod c) (h.mono fun p hp ↦ ⟨hp.1, fun i ↦ ?_⟩)
  rw [Module.Basis.prod_apply]
  cases i with
  | inl i =>
    change DifferentiableAt ℂ (fun z : ℂ ↦ g (p.1 + z • b i, p.2 + z • 0)) 0
    simp only [smul_zero, add_zero]
    exact hp.2.1.lineDifferentiableAt (v := b i)
  | inr i =>
    change DifferentiableAt ℂ (fun z : ℂ ↦ g (p.1 + z • 0, p.2 + z • c i)) 0
    simp only [smul_zero, add_zero]
    exact hp.2.2.lineDifferentiableAt (v := c i)

end

end OAI.NumberTheory.Transcendence.Analytic

end
end

-- OAI.NumberTheory.Transcendence.Geo.An.Hadamard
section

/-!
# Analytic Hadamard lemma

A holomorphic function (finite-dimensional source, Banach target) locally
admits a holomorphic divided difference with values in continuous linear maps.
For later use with division arguments, we include auxiliary results on
parametric integration.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Filter Set Topology Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

section

local instance (a b : ℝ) : CompactSpace (uIcc a b) :=
  inferInstanceAs (CompactSpace (Icc _ _))

def intervalCLM (a b : ℝ) : C(uIcc a b, F) →L[ℂ] F :=
  let p : ℝ → uIcc a b := projIcc _ _ inf_le_sup
  LinearMap.mkContinuous
    { toFun := fun f : C(uIcc a b, F) => ∫ t in a..b, f (p t)
      map_add' := fun f g => intervalIntegral.integral_add
        ((f.continuous.comp continuous_projIcc).intervalIntegrable _ _)
        ((g.continuous.comp continuous_projIcc).intervalIntegrable _ _)
      map_smul' := fun c f => intervalIntegral.integral_smul c (fun t => f (p t)) }
    |b - a| fun f => by
      rw [mul_comm]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => f.norm_coe_le_norm _)

theorem intervalCLM_eq {a b : ℝ} (f : C(uIcc a b, F)) (g : ℝ → F)
    (h : ∀ t, f t = g t) : intervalCLM a b f = ∫ t in a..b, g t := by
  refine intervalIntegral.integral_congr (f := fun t => f (projIcc _ _ inf_le_sup t)) fun t ht => ?_
  simp only [projIcc_of_mem _ ht]; exact h ⟨t, ht⟩

section param

variable [FiniteDimensional ℂ E] [CompleteSpace F] {x : E} {U : Set E}

/-- Analytic dependence of a continuous function on parameters. -/
theorem analyticAt_mkD {K : Type*} [TopologicalSpace K] [CompactSpace K] {f : E → K → F}
    (hU : U ∈ 𝓝 x) (hc : ContinuousOn (Function.uncurry f) (U ×ˢ univ))
    (ha : ∀ y ∈ U, ∀ k, AnalyticAt ℂ (fun z => f z k) y) (d : C(K, F)) :
    AnalyticAt ℂ (fun y => ContinuousMap.mkD (f y) d) x := by
  rw [analyticAt_continuousMap_iff]
  filter_upwards [eventually_eventually_nhds.mpr hU] with y hy
  refine ⟨(ContinuousMap.continuousOn_mkD_of_uncurry _ _ hc).continuousAt hy, fun k =>
    (ha y (mem_of_mem_nhds hy) k).congr ?_⟩
  filter_upwards [hy] with z hz
  symm
  exact ContinuousMap.mkD_apply_of_continuous
    (hc.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hz, trivial⟩)

theorem analyticAt_intervalIntegral {a b : ℝ} {f : E → ℝ → F}
    (hU : U ∈ 𝓝 x) (hc : ContinuousOn (Function.uncurry f) (U ×ˢ uIcc a b))
    (ha : ∀ y ∈ U, ∀ t ∈ uIcc a b, AnalyticAt ℂ (fun z => f z t) y) :
    AnalyticAt ℂ (fun y => ∫ t in a..b, f y t) x := by
  let g (y : E) (t : uIcc a b) := f y t
  have hg : ContinuousOn (Function.uncurry g) (U ×ˢ univ) :=
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, p.2.2⟩)
  refine (((intervalCLM a b).analyticAt _).comp
    (analyticAt_mkD hU hg (fun y hy t => ha y hy _ t.2) 0)).congr ?_
  filter_upwards [hU] with y hy
  exact intervalCLM_eq _ _ fun t => ContinuousMap.mkD_apply_of_continuous
    (hg.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hy, trivial⟩)

end param

/-- The canonical analytic divided difference obtained by integrating the derivative. -/
def divDiff (f : E → F) (x y : E) : E →L[ℂ] F :=
  ∫ t in (0 : ℝ)..1, fderiv ℂ f (AffineMap.lineMap y x t)

variable [CompleteSpace F] {f : E → F} {x y : E} {U : Set E}

@[simp] theorem divDiff_self (f : E → F) (x : E) : divDiff f x x = fderiv ℂ f x := by
  simp [divDiff]

theorem divDiff_apply (hf : AnalyticOnNhd ℂ f U) (h : Convex ℝ U)
    (hx : x ∈ U) (hy : y ∈ U) : divDiff f x y (x - y) = f x - f y := by
  let g : ℝ → E := fun t => AffineMap.lineMap y x t
  have gd (t) : HasDerivAt g (x - y) t := by
    simp only [g, AffineMap.lineMap_apply_module']
    simpa using ((hasDerivAt_id' t).smul_const (x - y)).add_const y
  have gm : MapsTo g (uIcc 0 1) U := by
    rw [uIcc_of_le zero_le_one]
    exact h.mapsTo_lineMap hy hx
  have c : ContinuousOn (fun t => fderiv ℂ f (g t)) (uIcc 0 1) :=
    hf.fderiv.continuousOn.comp (fun t _ => (gd t).continuousAt.continuousWithinAt) gm
  calc
    _ = ∫ t in (0:ℝ)..1, fderiv ℂ f (g t) (x - y) :=
      ContinuousLinearMap.intervalIntegral_apply c.intervalIntegrable _
    _ = f (g 1) - f (g 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ g)
        (fun t ht =>
          ((hf _ (gm ht)).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (gd t))
        (c.clm_apply continuousOn_const).intervalIntegrable
    _ = _ := by simp [g]

/-- Factoring a difference by the coordinate differences, locally along the diagonal. -/
theorem divDiff_eventually (hf : AnalyticAt ℂ f x) :
    ∀ᶠ p : E × E in 𝓝 (x, x), divDiff f p.1 p.2 (p.1 - p.2) = f p.1 - f p.2 := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  filter_upwards [prod_mem_nhds (ball_mem_nhds x hr) (ball_mem_nhds x hr)] with p hp
  exact divDiff_apply (fun _ ht => h ht) (convex_ball ..) hp.1 hp.2

variable [FiniteDimensional ℂ E]

theorem divDiff_analyticOnNhd (hf : AnalyticOnNhd ℂ f U) (h : Convex ℝ U)
    (ho : IsOpen U) :
    AnalyticOnNhd ℂ (fun p : E × E => divDiff f p.1 p.2) (U ×ˢ U) := by
  intro z hz
  apply analyticAt_intervalIntegral ((ho.prod ho).mem_nhds hz)
  · refine hf.fderiv.continuousOn.comp ?_ ?_
    · simp only [AffineMap.lineMap_apply_module]
      fun_prop
    · rw [uIcc_of_le zero_le_one]
      exact fun _ hp => h.mapsTo_lineMap hp.1.2 hp.1.1 hp.2
  · rw [uIcc_of_le zero_le_one]
    intro p hp t ht
    refine (hf.fderiv _ (h.mapsTo_lineMap hp.2 hp.1 ht)).comp
      (f := fun q : E × E => AffineMap.lineMap q.2 q.1 t) ?_
    simp only [AffineMap.lineMap_apply_module, ← Complex.coe_smul]
    exact (analyticAt_const.smul analyticAt_snd).add (analyticAt_const.smul analyticAt_fst)

theorem divDiff_analyticAt (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun p : E × E => divDiff f p.1 p.2) (x, x) := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  exact divDiff_analyticOnNhd (fun _ ht => h ht) (convex_ball ..) isOpen_ball _
    ⟨mem_ball_self hr, mem_ball_self hr⟩

end

end OAI.NumberTheory.Transcendence.Analytic

end
end

-- OAI.NumberTheory.Transcendence.Geo.Analytic.Montel
section

/-!
# Local Montel arguments

* Locally uniform limits preserve analyticity.
* Pointwise ultralimits with joint local boundedness preserve analyticity;
  the limits are intrinsic and convergence joint (via Schwarz).

In finite-dimensional complex vector spaces. The local formulation is useful also
on manifolds with transition functions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Filter Metric Set
open scoped Topology

variable {X E ι : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x : X} {s : Set X} {g : ι → X → E} {f : X → E}

/-- Weierstrass limit theorem. -/
theorem analyticOnNhd_of_limit [FiniteDimensional ℂ X] [CompleteSpace E]
    {l : Filter ι} [l.NeBot] (hf : TendstoLocallyUniformlyOn g f l s)
    (hg : ∀ᶠ i in l, DifferentiableOn ℂ (g i) s) (hs : IsOpen s) :
    AnalyticOnNhd ℂ f s := by
  have hc := hf.continuousOn (hg.mono fun _ h ↦ h.continuousOn).frequently
  intro x hx
  refine analyticAt_of_lines ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  refine ⟨hc.continuousAt (hs.mem_nhds hy), fun v ↦ ?_⟩
  let φ (z : ℂ) := y + z • v
  have hd : Differentiable ℂ φ := by unfold φ; fun_prop
  have ho := hs.preimage hd.continuous
  have ht : MapsTo φ (φ ⁻¹' s) s := fun _ h ↦ h
  have hlim := (hf.comp φ ht hd.continuous.continuousOn).differentiableOn
    (hg.mono fun _ h ↦ h.comp hd.differentiableOn ht) ho
  exact hlim.differentiableAt (ho.mem_nhds (show φ 0 ∈ s by simpa [φ] using hy))

/-- Locally bounded holomorphic net with a pointwise limit at x: convergence
is joint in the point approaching x and net parameter. -/
theorem tendsto_joint_of_bdd {l : Filter ι} {C : ℝ} {a : E}
    (hb : ∀ᶠ p in l ×ˢ 𝓝 x, DifferentiableAt ℂ (g p.1) p.2 ∧ ‖g p.1 p.2‖ ≤ C)
    (ha : Tendsto (fun i ↦ g i x) l (𝓝 a)) :
    Tendsto (Function.uncurry g) (l ×ˢ 𝓝 x) (𝓝 a) := by
  obtain ⟨t, ht, u, hu, h⟩ := mem_prod_iff.mp hb
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hu
  have he := (tendsto_iff_dist_tendsto_zero.mp
    (show Tendsto Prod.snd (l ×ˢ 𝓝 x) (𝓝 x) from tendsto_snd)).const_mul ((C+C)/r)
  rw [mul_zero] at he
  refine (ha.comp tendsto_fst).congr_dist (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ he)
  filter_upwards [prod_mem_prod ht (ball_mem_nhds x hr)]
  rintro ⟨i, y⟩ ⟨hi, hy⟩
  have hz := fun z (hz : z ∈ ball x r) ↦ @h (i,z) ⟨hi, hr' hz⟩
  rw [dist_comm]
  exact Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun z h' ↦ (hz z h').1.differentiableWithinAt)
    (fun z h' ↦ (dist_le_norm_add_norm ..).trans <| add_le_add (hz z h').2 (hz x (mem_ball_self hr)).2)

    hy

/-- Joint convergence everywhere on an open set gives local uniform convergence. -/
theorem tendstoLocallyUniformlyOn_of_joint
    {A B : Type*} [TopologicalSpace A] [UniformSpace B] {g : ι → A → B} {f : A → B}
    {s : Set A} {l : Filter ι} [l.NeBot] (hs : IsOpen s)
    (h : ∀ x ∈ s, Tendsto (Function.uncurry g) (l ×ˢ 𝓝 x) (𝓝 (f x))) :
    TendstoLocallyUniformlyOn g f l s := by
  refine hs.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun x hx ↦ ?_
  have hc : Tendsto f (𝓝 x) (𝓝 (f x)) := by
    refine (closed_nhds_basis _).tendsto_right_iff.mpr ?_
    rintro T ⟨hT, hc⟩
    have hTx : ∀ᶠ y in 𝓝 x, ∀ᶠ i in l, g i y ∈ T :=
      (((h x hx).comp tendsto_prod_swap).eventually (eventually_mem_set.mpr hT)).curry
    filter_upwards [hs.mem_nhds hx, hTx] with y hy hyt
    have ht : Tendsto (fun i ↦ g i y) l (𝓝 (f y)) :=
      (h y hy).comp (tendsto_id.prodMk tendsto_const_nhds)
    exact hc.mem_of_tendsto ht hyt
  exact ((hc.comp tendsto_snd).prodMk_nhds (h x hx)).mono_right (nhds_le_uniformity _)

theorem analyticAt_of_joint [FiniteDimensional ℂ X] [CompleteSpace E]
    {l : Filter ι} [l.NeBot]
    (hd : ∀ᶠ p in l ×ˢ 𝓝 x, DifferentiableAt ℂ (g p.1) p.2)
    (h : ∀ᶠ y in 𝓝 x, Tendsto (Function.uncurry g) (l ×ˢ 𝓝 y) (𝓝 (f y))) :
    AnalyticAt ℂ f x := by
  obtain ⟨t, ht, u, hu, hd⟩ := mem_prod_iff.mp hd
  have hm := inter_mem hu h
  obtain ⟨V,hV,hVo,hx⟩ := exists_open_set_nhds_poisson hm
  have htend : TendstoLocallyUniformlyOn g f l V :=
    tendstoLocallyUniformlyOn_of_joint hVo (fun _ hy ↦ (hV hy).2)
  refine analyticOnNhd_of_limit htend ?_ hVo _ hx
  filter_upwards [ht] with i hi using fun y hy ↦
    (@hd (i,y) ⟨hi, (hV hy).1⟩).differentiableWithinAt

/-- Extract an ultralimit under eventual membership in a compact. -/
theorem tendsto_limUnder_compact {A : Type*} [TopologicalSpace A] [Nonempty A]
    {l : Ultrafilter ι} {f : ι → A} {K : Set A}
    (hK : IsCompact K) (hf : ∀ᶠ i in (l : Filter ι), f i ∈ K) :
    Tendsto f (l : Filter ι) (𝓝 (limUnder (l : Filter ι) f)) := by
  obtain ⟨x, _, hx⟩ := hK.ultrafilter_le_nhds' (l.map f) hf
  exact tendsto_nhds_limUnder ⟨x, hx⟩

variable [FiniteDimensional ℂ E] {l : Ultrafilter ι} {C : ℝ}

/-- Joint convergence to pointwise ultralimit. -/
theorem tendsto_ultralim
    (hb : ∀ᶠ p in (l : Filter ι) ×ˢ 𝓝 x,
      DifferentiableAt ℂ (g p.1) p.2 ∧ ‖g p.1 p.2‖ ≤ C) :
    Tendsto (Function.uncurry g) ((l : Filter ι) ×ˢ 𝓝 x)
      (𝓝 (limUnder (l : Filter ι) fun i ↦ g i x)) := by
  let := FiniteDimensional.proper ℂ E
  refine tendsto_joint_of_bdd hb
    (tendsto_limUnder_compact (isCompact_closedBall (0 : E) C) ?_)
  filter_upwards [hb.curry] with i hi
  simpa only [mem_closedBall, dist_zero_right] using hi.self_of_nhds.2

/-- Analyticity of pointwise ultralimit of locally bounded holomorphic functions. -/
theorem analyticAt_ultralim [FiniteDimensional ℂ X]
    (hb : ∀ᶠ p in (l : Filter ι) ×ˢ 𝓝 x,
      DifferentiableAt ℂ (g p.1) p.2 ∧ ‖g p.1 p.2‖ ≤ C) :
    AnalyticAt ℂ (fun y ↦ limUnder (l : Filter ι) fun i ↦ g i y) x := by
  let := FiniteDimensional.proper ℂ E
  refine analyticAt_of_joint (hb.mono fun _ h ↦ h.1) ?_
  obtain ⟨t, ht, u, hu, h⟩ := mem_prod_iff.mp hb
  filter_upwards [eventually_eventually_nhds.mpr hu] with y hy
  exact tendsto_ultralim (mem_prod_iff.mpr ⟨_, ht, u, hy, h⟩)

end OAI.NumberTheory.Transcendence.Analytic

end
end
end

-- OAI.Analysis.Harmonic.Poisson
section

/-!
# Poisson extension and analytic approximation; global submean property
-/

section
noncomputable section
namespace OAI.Analysis.Harmonic

open Set Metric Real Filter InnerProductSpace
open scoped Topology ComplexConjugate

/-- Poisson extension of boundary data to closed disk. -/
def poisson (f : ℂ → ℝ) (c : ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  if dist z c < r then circleAverage (poissonKernel c z • f) c r else f z

variable {f g : ℂ → ℝ} {c z : ℂ} {r : ℝ}

namespace poisson

theorem of_ball (hz : z ∈ ball c r) :
    poisson f c r z = circleAverage (poissonKernel c z • f) c r :=
  ite_eq_left (mem_ball.mp hz)

theorem of_sphere (hz : z ∈ sphere c r) :
    poisson f c r z = f z := ite_eq_right (mem_sphere.mp hz).ge.not_gt

theorem of_harmonic (hf : HarmonicContOnCl f (ball c r)) (z : ℂ) :
    poisson f c r z = f z := by
  unfold poisson
  split
  · rename_i hz; exact hf.circleAverage_poissonKernel_smul hz
  · rfl

private theorem denom {w : ℂ} (hz : z ∈ ball c r) (hw : w ∈ sphere c r) :
    w - c - (z - c) ≠ 0 := by
  rw [sub_sub_sub_cancel_right, sub_ne_zero]
  rintro rfl
  exact (mem_ball.mp hz).ne (mem_sphere.mp hw)

set_option maxHeartbeats 900000 in
private theorem kernel_continuous (hz : z ∈ ball c r) :
    ContinuousOn (herglotzRieszKernel c z) (sphere c r) := by
  rw [herglotzRieszKernel_fun_def]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ hw ↦ denom hz hw)

theorem cInt (hf : ContinuousOn f (sphere c r)) (hz : z ∈ ball c r) :
    CircleIntegrable (poissonKernel c z • f) c r := by
  refine ContinuousOn.circleIntegrable (pos_of_mem_ball hz).le ?_
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact (Complex.continuous_re.comp_continuousOn (kernel_continuous hz)).smul hf

theorem mono (hf : ContinuousOn f (sphere c r)) (hg : ContinuousOn g (sphere c r))
    (hle : ∀ w ∈ sphere c r, f w ≤ g w) (hz : z ∈ closedBall c r) :
    poisson f c r z ≤ poisson g c r z := by
  rcases (mem_closedBall.mp hz).lt_or_eq with hz | hz
  · rw [of_ball hz, of_ball hz]
    refine circleAverage_mono (cInt hf hz) (cInt hg hz) ?_
    rw [abs_of_pos (lt_of_le_of_lt dist_nonneg hz)]
    intro w hw
    refine mul_le_mul_of_nonneg_left (hle w hw) ?_
    rw [poissonKernel_def, ← dist_eq_norm, mem_sphere.mp hw, ← dist_eq_norm]
    exact div_nonneg (sub_nonneg.mpr (by gcongr)) (sq_nonneg _)
  · rw [of_sphere hz, of_sphere hz]
    exact hle z hz

theorem congr (h : EqOn f g (sphere c r)) (hz : z ∈ closedBall c r) :
    poisson f c r z = poisson g c r z := by
  rcases (mem_closedBall.mp hz).lt_or_eq with hz | hz
  · rw [of_ball hz, of_ball hz]
    apply circleAverage_congr_sphere
    rw [abs_of_pos (lt_of_le_of_lt dist_nonneg hz)]
    intro w hw
    simp [h hw]
  · rw [of_sphere hz, of_sphere hz, h hz]

set_option maxHeartbeats 1600000 in
theorem exists_real_part (hf : ContinuousOn f (sphere c r)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball c r) ∧
      ∀ z ∈ ball c r, (F z).re = poisson f c r z := by
  let g (z w : ℂ) := herglotzRieszKernel c z w * ↑(f w)
  refine ⟨fun z ↦ circleAverage (g z) c r, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hm := circleMap_mem_sphere c (pos_of_mem_ball hz).le
    have ha := OAI.NumberTheory.Transcendence.Analytic.analyticAt_intervalIntegral (a := 0) (b := 2 * π)
      (f := fun z t ↦ g z (circleMap c r t)) (isOpen_ball.mem_nhds hz)
    rw [show (fun z ↦ circleAverage (g z) c r) = _ from funext (fun _ ↦ circleAverage_def)]
    apply AnalyticAt.const_smul
    apply ha
    · refine ContinuousOn.mul ?_ ?_
      · simp_rw [herglotzRieszKernel_def]
        exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun p hp ↦ denom hp.1 (hm p.2))
      · exact Complex.continuous_ofReal.comp_continuousOn <|
          hf.comp' ((continuous_circleMap ..).comp continuous_snd).continuousOn (fun p _ ↦ hm p.2)
    · intro w hw t _
      simp_rw [g, herglotzRieszKernel_def]
      fun_prop (disch := exact denom hw (hm t))
  · have hg : CircleIntegrable (g z) c r := ContinuousOn.circleIntegrable
      (pos_of_mem_ball hz).le
      ((kernel_continuous hz).mul (Complex.continuous_ofReal.comp_continuousOn hf))
    rw [← Complex.reCLM_apply]
    rw [of_ball hz, ← Complex.reCLM.circleAverage_comp_comm hg,
      poissonKernel_eq_re_herglotzRieszKernel]
    apply circleAverage_congr_sphere
    intro w _
    simp [g]

theorem harmonic (hf : ContinuousOn f (sphere c r)) :
    HarmonicOnNhd (poisson f c r) (ball c r) := by
  obtain ⟨F, hF, he⟩ := exists_real_part hf
  intro z hz
  apply (harmonicAt_congr_nhds (f₂ := fun z ↦ (F z).re) ?_).mpr (hF z hz).harmonicAt_re
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (he w hw).symm

/-- Barrier touching any strictly higher value at a boundary point. -/
theorem barrier (hf : ContinuousOn f (sphere c r)) (hz : z ∈ sphere c r)
    {a : ℝ} (ha : f z < a) :
    ∃ g : ℂ → ℝ, (∀ w, HarmonicAt g w) ∧ (∀ w ∈ sphere c r, f w ≤ g w) ∧ g z < a := by
  let G (w : ℂ) := 2 * (z - w) * conj (z - c)
  have hG (w) (hw : w ∈ sphere c r) : (G w).re = dist w z ^ 2 := by
    have h : Complex.normSq (z - c) = Complex.normSq (w - c) := by
      simp [Complex.normSq_eq_norm_sq, ← dist_eq_norm, mem_sphere.mp hz, mem_sphere.mp hw]
    rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq]
    simp [G, Complex.normSq_apply] at h ⊢
    linear_combination h
  obtain ⟨b, hfb, hba⟩ := exists_between ha
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.mp (hf z hz) (b - f z) (sub_pos.mpr hfb)
  obtain ⟨C, hC⟩ := ((isCompact_sphere c r).image_of_continuousOn hf).bddAbove
  let B := |C - b| / δ ^ 2
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨fun w ↦ b + B * (G w).re, fun w ↦ ?_, fun w hw ↦ ?_, by simp [hG z hz, hba]⟩
  · have h : AnalyticAt ℂ G w := by unfold G; fun_prop
    exact (harmonicAt_const b).add (h.harmonicAt_re.const_smul (c := B))
  · simp only [hG w hw]
    rcases lt_or_ge (dist w z) δ with hd | hd
    · have hi := hδ' hw hd
      rw [Real.dist_eq] at hi
      exact (by linarith only [(abs_lt.mp hi).2] : f w ≤ b).trans
        (le_add_of_nonneg_right (by positivity))
    · apply (hC (mem_image_of_mem f hw)).trans
      rw [← sub_le_iff_le_add']
      calc
        _ ≤ |C - b| := le_abs_self _
        _ = B * δ ^ 2 := (div_mul_cancel₀ _ (by positivity)).symm
        _ ≤ _ := by gcongr

theorem continuousOn (hf : ContinuousOn f (sphere c r)) :
    ContinuousOn (poisson f c r) (closedBall c r) := by
  intro z hz
  rcases (mem_closedBall.mp hz).lt_or_eq with hz | hz
  · exact (harmonic hf z hz).1.continuousAt.continuousWithinAt
  change Tendsto _ _ _
  rw [of_sphere hz, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨g, hg, hle, hlt⟩ := barrier hf.neg hz (neg_lt_neg ha)
    filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      ((hg z).1.continuousAt.eventually (gt_mem_nhds hlt))] with w hw hl
    have hh : HarmonicContOnCl (-g) (ball c r) :=
      HarmonicOnNhd.harmonicContOnCl (fun x _ ↦ (hg x).neg)
    calc
      _ < (-g) w := by simpa using neg_lt_neg (show g w < -a from hl)
      _ = poisson (-g) c r w := (of_harmonic hh w).symm
      _ ≤ _ := mono (fun x _ ↦ (hg x).neg.1.continuousAt.continuousWithinAt) hf
        (fun x hx ↦ neg_le.mp (hle x hx)) hw
  · intro a ha
    obtain ⟨g, hg, hle, hlt⟩ := barrier hf hz ha
    filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      ((hg z).1.continuousAt.eventually (gt_mem_nhds hlt))] with w hw hl
    exact (mono hf (fun x _ ↦ (hg x).1.continuousAt.continuousWithinAt) hle hw).trans_lt
      ((of_harmonic (HarmonicOnNhd.harmonicContOnCl (fun x _ ↦ hg x)) w).trans_lt hl)

theorem harmonicContOnCl (hf : ContinuousOn f (sphere c r)) :
    HarmonicContOnCl (poisson f c r) (ball c r) :=
  ⟨harmonic hf, (continuousOn hf).mono closure_ball_subset_closedBall⟩

theorem center (hf : ContinuousOn f (sphere c r)) (hr : 0 < r) :
    poisson f c r c = circleAverage f c r := by
  rw [← InnerProductSpace.HarmonicContOnCl.circleAverage_eq (f := poisson f c r) (c := c) (R := r)]
  · exact circleAverage_congr_sphere (by rw [abs_of_pos hr]; exact fun _ hw ↦ of_sphere hw)
  · rw [abs_of_pos hr]
    exact harmonicContOnCl hf

/-- Approximate from above by the real part of an analytic function on a slightly
larger disk. -/
theorem exists_analytic_closedBall (hr : 0 < r) (hf : ContinuousOn f (sphere c r))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (closedBall c r) ∧
      ∀ z ∈ closedBall c r, (F z).re ∈ Ioo (poisson f c r z) (poisson f c r z + ε) := by
  obtain ⟨G, hG, he⟩ := exists_real_part hf
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall c r).uniformContinuousOn_of_continuous (continuousOn hf))
      (ε/2) (half_pos hε)
  obtain ⟨t, ht, ht'⟩ := exists_between (show 0 < min 1 (δ / r) by positivity)
  obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp ht'
  let g (z : ℂ) := c + ↑(1 - t : ℝ) * (z - c)
  have hm : MapsTo g (closedBall c r) (ball c r) := by
    intro z hz
    simp only [g, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ht₁.le)]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz)
      (sub_nonneg.mpr ht₁.le)).trans_lt (by nlinarith [mul_pos ht hr])
  refine ⟨fun z ↦ G (g z) + ↑(ε / 2), ?_, fun z hz ↦ ?_⟩
  · exact (hG.comp (fun _ _ ↦ by unfold g; fun_prop) hm).add analyticOnNhd_const
  · have h : dist z (g z) < δ := by
      rw [dist_eq_norm, show z - g z = ↑t * (z - c) from by unfold g; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) ht.le).trans_lt
        ((lt_div_iff₀ hr).mp ht₂)
    have hd := hδ' z hz _ (ball_subset_closedBall (hm hz)) h
    rw [Real.dist_eq, abs_lt] at hd
    simp only [Complex.add_re, Complex.ofReal_re, he _ (hm hz)]
    constructor <;> linarith only [hd]

theorem exists_analytic (hr : 0 < r) (hf : ContinuousOn f (sphere c r))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (closedBall c r) ∧
      ∀ z ∈ sphere c r, (F z).re ∈ Ioo (f z) (f z + ε) := by
  obtain ⟨F, hF, he⟩ := exists_analytic_closedBall hr hf hε
  refine ⟨F, hF, fun z hz ↦ ?_⟩
  simpa only [of_sphere hz] using he z (sphere_subset_closedBall hz)

end poisson

namespace Subharmonic

variable {s : Set ℂ}

theorem le_poisson (hf : Subharmonic f (closedBall c r)) (hr : 0 < r) :
    ∀ z ∈ closedBall c r, f z ≤ poisson f c r z :=
  hf.le_harmonic_closedBall hr
    (poisson.harmonicContOnCl (hf.continuousOn.mono sphere_subset_closedBall))
    (fun _ hz ↦ (poisson.of_sphere hz).ge)

theorem le_avg (hf : Subharmonic f (closedBall c r)) (hr : 0 < r) :
    f c ≤ circleAverage f c r :=
  (hf.le_poisson hr _ (mem_closedBall_self hr.le)).trans
    (poisson.center (hf.continuousOn.mono sphere_subset_closedBall) hr).le

theorem le (hf : Subharmonic f s) (hr : 0 < r) (hs : closedBall c r ⊆ s) :
    f c ≤ circleAverage f c r :=
  (hf.mono hs).le_avg hr

theorem of_le (hf : ContinuousOn f s)
    (h : ∀ c : ℂ, ∀ r > 0, closedBall c r ⊆ s → f c ≤ circleAverage f c r) : Subharmonic f s := by
  refine ⟨hf, fun z hz ↦ ?_⟩
  filter_upwards [small hz] with r ⟨hr, hs⟩ using h z r hr hs

theorem of_compare (hf : ContinuousOn f s)
    (h : ∀ c : ℂ, ∀ r > 0, closedBall c r ⊆ s → ∀ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (closedBall c r) → (∀ z ∈ sphere c r, f z < (F z).re) →
      f c ≤ (F c).re) : Subharmonic f s := by
  refine of_le hf (fun c r hr hs ↦ ?_)
  have hc := hf.mono (sphere_subset_closedBall.trans hs)
  rw [← poisson.center hc hr]
  refine le_of_forall_pos_le_add (fun ε hε ↦ ?_)
  obtain ⟨F, hF, he⟩ := poisson.exists_analytic_closedBall hr hc hε
  refine (h c r hr hs F hF ?_).trans (he c (mem_closedBall_self hr.le)).2.le
  intro z hz
  exact (poisson.of_sphere hz).symm.trans_lt (he z (sphere_subset_closedBall hz)).1

theorem le_analytic (hf : Subharmonic f (closedBall c r)) (hr : 0 < r) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (closedBall c r)) (h : ∀ z ∈ sphere c r, f z ≤ (F z).re) :
    ∀ z ∈ closedBall c r, f z ≤ (F z).re :=
  hf.le_harmonic_closedBall hr (HarmonicOnNhd.harmonicContOnCl
    (fun z hz ↦ (hF z (closure_ball_subset_closedBall hz)).harmonicAt_re)) h

/-- Each subdisk has a Subharmonic minorant, arbitrarily close at the center. It suffices to be
minorant on the bounding circle. -/
theorem of_minorant (hf : ContinuousOn f s)
    (h : ∀ c : ℂ, ∀ r > 0, closedBall c r ⊆ s → ∀ ε > 0, ∃ g : ℂ → ℝ,
      Subharmonic g (closedBall c r) ∧ (∀ z ∈ sphere c r, g z ≤ f z + ε) ∧ f c ≤ g c + ε) :
    Subharmonic f s := by
  refine of_compare hf (fun c r hr hs F hF he ↦ le_of_forall_pos_le_add (fun ε hε ↦ ?_))
  obtain ⟨g, hg, hi, hj⟩ := h c r hr hs _ (half_pos hε)
  have h' : g c + -(ε / 2) ≤ (F c).re := (hg.add_const _).le_analytic hr hF
    (fun z hz ↦ by linarith only [he z hz, hi z hz]) c (mem_closedBall_self hr.le)
  linarith only [h', hj]

theorem uniform_lim {ι} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℝ}
    (h : TendstoUniformlyOn F f l s) (hF : ∀ᶠ i in l, Subharmonic (F i) s) : Subharmonic f s := by
  refine of_minorant (h.continuousOn (hF.mono (fun _ hi ↦ hi.continuousOn)).frequently)
    (fun c r hr hs ε hε ↦ ?_)
  obtain ⟨i, hi, he⟩ := (hF.and (Metric.tendstoUniformlyOn_iff.mp h ε hε)).exists
  simp only [Real.dist_eq, abs_lt] at he
  refine ⟨F i, hi.mono hs, fun z hz ↦ ?_, ?_⟩
  · linarith only [he z (hs (sphere_subset_closedBall hz))]
  · linarith only [he c (hs (mem_closedBall_self hr.le))]

end Subharmonic

end OAI.Analysis.Harmonic

end
end
end
