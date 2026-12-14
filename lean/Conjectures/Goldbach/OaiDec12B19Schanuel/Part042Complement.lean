import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part001Poisson
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part010Upgrade
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part015Protocol
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part038Existence

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.Analysis.Harmonic.ThreeCircles
section

/-!
# Three-circles, Liouville, removability

Adapting `Shared.Laplacian` (C² case).
-/

section
noncomputable section
namespace OAI.Analysis.Harmonic

open Set Metric Real Filter InnerProductSpace
open scoped Topology ComplexConjugate

namespace Subharmonic

variable {f g : ℂ → ℝ} {c : ℂ} {r R : ℝ}

/-- Three-circles in comparison form. -/
theorem three_circles (hf : Subharmonic f (closedBall c R \ ball c r))
    (hr : 0 < r) (a b d : ℝ)
    (hi : ∀ z ∈ sphere c r, f z ≤ a + b * (log r - d))
    (ho : ∀ z ∈ sphere c R, f z ≤ a + b * (log R - d)) :
    ∀ z ∈ closedBall c R \ ball c r, f z ≤ a + b * (log (dist z c) - d) := by
  let s := closedBall c R \ ball c r
  have hg : HarmonicOnNhd (fun z ↦ a + b * (log (dist z c) - d)) s := by
    intro z hz
    have hn : z - c ≠ 0 :=
      sub_ne_zero.mpr (dist_pos.mp (hr.trans_le (not_lt.mp hz.2)))
    have hl : HarmonicAt (fun z ↦ log (dist z c)) z := by
      simp_rw [dist_eq_norm]
      exact (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm hn
    exact (harmonicAt_const a).add ((hl.sub (harmonicAt_const d)).const_smul (c := b))
  refine hf.le_harmonic ((isCompact_closedBall ..).diff isOpen_ball)
    hg.continuousOn (fun z hz ↦ hg z (interior_subset hz)) (fun z hz ↦ ?_)
  have h := frontier_inter_subset (closedBall c R) (ball c r)ᶜ hz
  rw [frontier_compl] at h
  rcases h with h | h
  · have he := frontier_closedBall_subset_sphere h.1
    rw [mem_sphere.mp he]; exact ho z he
  · have he := frontier_ball_subset_sphere h.2
    rw [mem_sphere.mp he]; exact hi z he

/-- Punctured-disk maximum principle for bounded-above subharmonic functions. -/
theorem punctured (hf : Subharmonic f (closedBall c R \ {c})) {a B : ℝ}
    (hb : ∀ z ∈ closedBall c R \ {c}, f z ≤ B) (ho : ∀ z ∈ sphere c R, f z ≤ a) :
    ∀ z ∈ closedBall c R \ {c}, f z ≤ a := by
  rintro z ⟨hz, hn⟩
  have lim : Tendsto (fun b ↦ a + b * (log (dist z c) - log R)) (𝓝[<] 0) (𝓝 a) := by
    simpa using (show Continuous (fun b => a + b * (log (dist z c) - log R)) by fun_prop)
      |>.continuousWithinAt (x := 0) (s := Set.Iio 0)
      |>.tendsto
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with b hb'
  obtain ⟨r,hr,hr0,hrz⟩ := ((tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (show b < 0 from hb')
    |>.eventually (eventually_ge_atTop (B - a + b * log R))).and
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT (dist_pos.mpr hn)))).exists
  have hs : closedBall c R \ ball c r ⊆ closedBall c R \ {c} :=
    sdiff_subset_sdiff_right (singleton_subset_iff.mpr (mem_ball_self hr0))
  refine (hf.mono hs).three_circles hr0 _ _ _ ?_ (by simpa using ho) z ⟨hz, not_lt.mpr hrz⟩
  intro w hw
  have e := mem_sphere.mp hw
  exact (hb w (hs ⟨e.le.trans (hrz.trans hz), not_lt.mpr e.ge⟩)).trans (by linarith only [hr])

/-- Liouville on the plane. -/
theorem liouville (hf : Subharmonic f univ) {B : ℝ} (hb : ∀ z, f z ≤ B) (z w : ℂ) : f z = f w := by
  suffices h : ∀ z c, f z ≤ f c from le_antisymm (h ..) (h ..)
  intro z c
  by_cases e : z = c
  · exact e ▸ le_rfl
  refine le_of_forall_pos_le_add (fun ε hε ↦ ?_)
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem
    ((continuousOn_univ.mp hf.continuousOn).continuousAt
      (ge_mem_nhds (show f c < f c + ε by linarith)))
    (ball_mem_nhds c (dist_pos.mpr e)))
  have lim : Tendsto (fun b ↦ f c + ε + b * (log (dist z c) - log r))
      (𝓝[>] 0) (𝓝 (f c + ε)) := by
    simpa using (show Continuous (fun b => f c + ε + b * (log (dist z c) - log r)) by fun_prop)
      |>.continuousWithinAt (x := 0) (s := Set.Ioi 0)
      |>.tendsto
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with b hb'
  obtain ⟨R, hR, hz⟩ := ((tendsto_log_atTop.const_mul_atTop (show 0 < b from hb')
    |>.eventually (eventually_ge_atTop (B - (f c + ε) + b * log r))).and
      (eventually_ge_atTop (dist z c))).exists
  have hn : z ∉ ball c r := fun h ↦ lt_irrefl (dist z c) (hs (ball_subset_closedBall h)).2
  refine (hf.mono (subset_univ _)).three_circles hr _ _ _ (fun w hw ↦ ?_)
    (fun w _ ↦ (hb w).trans (by linarith only [hR])) z
    (show z ∈ closedBall c R \ ball c r from ⟨hz, hn⟩)
  simpa using (show f w ≤ f c + ε from (hs (sphere_subset_closedBall hw)).1)

theorem le_avg_of_punctured (hf : Subharmonic f (closedBall c r \ {c}))
    (hc : ContinuousOn f (closedBall c r)) (hr : 0 < r) :
    f c ≤ circleAverage f c r := by
  let g := poisson f c r
  have hs := hc.mono sphere_subset_closedBall
  rw [← poisson.center hs hr]
  suffices h : f c + -g c ≤ 0 by simpa [← sub_eq_add_neg] using h
  have hg : Subharmonic (-g) (closedBall c r) := by
    refine harmonic (poisson.continuousOn hs).neg ?_
    rw [interior_closedBall _ hr.ne']
    exact (poisson.harmonic hs).neg
  have hco := hc.add hg.continuousOn
  obtain ⟨B, hB⟩ := ((isCompact_closedBall c r).image_of_continuousOn hco).bddAbove
  have he : ∀ z ∈ closedBall c r \ {c}, f z + -g z ≤ 0 := by
    refine (hf.add (hg.mono sdiff_subset)).punctured
      (fun z hz ↦ hB (mem_image_of_mem _ hz.1)) (fun z hz ↦ ?_)
    simp [g, poisson.of_sphere hz]
  apply le_of_tendsto
    (hco.continuousAt (closedBall_mem_nhds c hr) |>.continuousWithinAt (s := {c}ᶜ) |>.tendsto)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds c hr),
    self_mem_nhdsWithin] with z hz hn using he z ⟨hz, hn⟩

/-- Removability: at each point it suffices to have Subharmonic in a punctured neighborhood
(if continuity on the nose is known). -/
theorem of_punctured {s : Set ℂ} (hc : ContinuousOn f s)
    (h : ∀ z ∈ interior s, ∃ t ∈ 𝓝 z, Subharmonic f (t \ {z})) : Subharmonic f s := by
  refine ⟨hc, fun z hz ↦ ?_⟩
  obtain ⟨t, ht, ht'⟩ := h z hz
  filter_upwards [small hz, small (mem_interior_iff_mem_nhds.mpr ht)] with r ⟨hr, hs⟩ ⟨_, ht⟩
  exact (ht'.mono (sdiff_subset_sdiff_left ht)).le_avg_of_punctured (hc.mono hs) hr

end Subharmonic

end OAI.Analysis.Harmonic

end
end
end

-- OAI.Analysis.Harmonic.Composition
section

/-!
# Composition
-/

section
noncomputable section
namespace OAI.Analysis.Harmonic

open Set Metric Real Filter InnerProductSpace
open scoped Topology ComplexConjugate

namespace Subharmonic

variable {f : ℂ → ℝ} {s t : Set ℂ} {φ : ℂ → ℂ}

private theorem comp_regular (hf : Subharmonic f t) (ha : AnalyticOnNhd ℂ φ s)
    (hd : ∀ z ∈ s, deriv φ z ≠ 0) (hm : MapsTo φ s t) : Subharmonic (f ∘ φ) s := by
  have hc := hf.continuousOn.comp ha.continuousOn hm
  refine of_locally hc (fun z hz ↦ ?_)
  have hz' := interior_subset hz
  let ψ := (ha z hz').hasStrictDerivAt.localInverse _ _ _ (hd z hz')
  have hh : ∀ᶠ w in 𝓝 z, ψ (φ w) = w ∧ AnalyticAt ℂ ψ (φ w) :=
    ((ha z hz').hasStrictDerivAt.eventually_left_inverse _).and <|
      (ha z hz').continuousAt.eventually ((ha z hz').analyticAt_localInverse _).eventually_analyticAt
  let u := s ∩ {w | ψ (φ w) = w ∧ AnalyticAt ℂ ψ (φ w)}
  refine ⟨u, inter_mem (mem_interior_iff_mem_nhds.mp hz) hh, of_compare
    (hc.mono inter_subset_left) (fun c r hr hu F hF he ↦ ?_)⟩
  let K := φ '' closedBall c r
  have hk : IsCompact K := (isCompact_closedBall ..).image_of_continuousOn
    (ha.continuousOn.mono (hu.trans inter_subset_left))
  have hg : HarmonicOnNhd (fun x ↦ (F (ψ x)).re) K := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨e, hψ⟩ := (hu hw).2
    exact ((hF _ (e.symm ▸ hw)).comp hψ).harmonicAt_re
  have hs : K ⊆ t := image_subset_iff.mpr (fun _ hw ↦ hm (hu hw).1)
  have hi : ∀ x ∈ frontier K, f x ≤ (F (ψ x)).re := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := hk.isClosed.frontier_subset hx
    rw [(hu hw).2.1]
    rcases (mem_closedBall.mp hw).lt_or_eq with hlt | eq
    · exfalso
      apply hx.2
      rw [mem_interior_iff_mem_nhds, ← (ha w (hu hw).1).hasStrictDerivAt.map_nhds_eq (hd _ (hu hw).1)]
      exact image_mem_map (mem_of_superset (isOpen_ball.mem_nhds hlt) ball_subset_closedBall)
    · exact (he w eq).le
  have hc₀ : c ∈ closedBall c r := mem_closedBall_self hr.le
  simpa only [Function.comp_apply, (hu hc₀).2.1] using (hf.mono hs).le_harmonic hk hg.continuousOn
    (fun _ hx ↦ hg _ (interior_subset hx)) hi (φ c) (mem_image_of_mem φ hc₀)

/-- Composition by a continuous map analytic on the interior. -/
theorem comp (hf : Subharmonic f t) (hc : ContinuousOn φ s)
    (ha : AnalyticOnNhd ℂ φ (interior s)) (hm : MapsTo φ s t) :
    Subharmonic (f ∘ φ) s := by
  refine of_punctured (hf.continuousOn.comp hc hm) (fun z hz ↦ ?_)
  have hn := isOpen_interior.mem_nhds hz
  rcases (ha z hz).deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hn h)
    refine ⟨ball z r, ball_mem_nhds z hr, (const (f (φ z))).congr (fun w hw ↦ ?_)⟩
    exact congrArg f (isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball z r).isPreconnected
      (ha.differentiableOn.mono (hs.trans inter_subset_left))
      (fun _ hx ↦ (hs hx).2) hw.1 (mem_ball_self hr))
  · obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hn (eventually_nhdsWithin_iff.mp h))
    exact ⟨ball z r, ball_mem_nhds z hr, hf.comp_regular
      (fun _ hw ↦ ha _ (hs hw.1).1) (fun _ hw ↦ (hs hw.1).2 hw.2)
      (fun _ hw ↦ hm (interior_subset (hs hw.1).1))⟩

theorem comp_analytic (hf : Subharmonic f t) (ha : AnalyticOnNhd ℂ φ s) (hm : MapsTo φ s t) :
    Subharmonic (f ∘ φ) s :=
  hf.comp ha.continuousOn (fun _ hz ↦ ha _ (interior_subset hz)) hm

theorem comp_closedBall (hf : Subharmonic f t) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : DiffContOnCl ℂ φ (ball c r)) (hm : MapsTo φ (closedBall c r) t) :
    Subharmonic (f ∘ φ) (closedBall c r) := by
  refine hf.comp ?_ ?_ hm
  · rw [← closure_ball _ hr.ne']; exact ha.2
  · rw [interior_closedBall _ hr.ne']; exact ha.1.analyticOnNhd isOpen_ball

end Subharmonic

end OAI.Analysis.Harmonic

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Subharmonic.Limit
section

section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel
open Filter Topology Metric Set

/-- A decreasing limit of continuous subharmonic functions. -/
def SubharmonicLimit (f : ℂ → ℝ) (s : Set ℂ) : Prop :=
  ∃ p : ℕ → ℂ → ℝ, (∀ n, Subharmonic (p n) s) ∧
    (∀ z ∈ s, Antitone fun n => p n z) ∧
    ∀ z ∈ s, Tendsto (fun n => p n z) atTop (𝓝 (f z))

variable {f g : ℂ → ℝ} {s t : Set ℂ}

theorem SubharmonicLimit.of_subharmonic (hf : Subharmonic f s) : SubharmonicLimit f s :=
  ⟨fun _ => f, fun _ => hf, fun _ _ => antitone_const, fun _ _ => tendsto_const_nhds⟩

namespace SubharmonicLimit

theorem mono (hf : SubharmonicLimit f s) (ht : t ⊆ s) : SubharmonicLimit f t := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  exact ⟨p, fun n => (hp n).mono ht, fun z hz => ha z (ht hz), fun z hz => hl z (ht hz)⟩

theorem congr (hf : SubharmonicLimit f s) (he : EqOn g f s) : SubharmonicLimit g s := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  exact ⟨p, hp, ha, fun z hz => by rw [he hz]; exact hl z hz⟩

theorem const (a : ℝ) : SubharmonicLimit (fun _ => a) s :=
  of_subharmonic (Subharmonic.const _)

theorem add (hf : SubharmonicLimit f s) (hg : SubharmonicLimit g s) : SubharmonicLimit (fun z => f z + g z) s := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  obtain ⟨q, k, b, l⟩ := hg
  exact ⟨fun n z => p n z + q n z,
    fun n => (hp n).add (k n),
    fun z hz _ _ h => add_le_add (ha z hz h) (b z hz h),
    fun z hz => (hl z hz).add (l z hz)⟩

theorem nonneg_mul (hf : SubharmonicLimit f s) {a : ℝ} (ha : 0 ≤ a) : SubharmonicLimit (fun z => a * f z) s := by
  obtain ⟨p, hp, h, hl⟩ := hf
  exact ⟨fun n z => a * p n z, fun n => (hp n).nonneg_mul ha,
    fun z hz _ _ hn => mul_le_mul_of_nonneg_left (h z hz hn) ha,
    fun z hz => (hl z hz).const_mul _⟩

theorem div_nonneg (hf : SubharmonicLimit f s) {a : ℝ} (ha : 0 ≤ a) : SubharmonicLimit (fun z => f z / a) s :=
  (hf.nonneg_mul (inv_nonneg.mpr ha)).congr fun _ _ => div_eq_inv_mul ..

theorem add_const (hf : SubharmonicLimit f s) (a : ℝ) : SubharmonicLimit (fun z => f z + a) s := hf.add (const _)

theorem sum {ι : Type*} {u : Finset ι} {F : ι → ℂ → ℝ} (h : ∀ i ∈ u, SubharmonicLimit (F i) s) :
    SubharmonicLimit (fun z => ∑ i ∈ u, F i z) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i u hi ihu =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ihu fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sup (hf : SubharmonicLimit f s) (hg : SubharmonicLimit g s) :
    SubharmonicLimit (fun z => max (f z) (g z)) s := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  obtain ⟨q, k, b, l⟩ := hg
  exact ⟨fun n z => max (p n z) (q n z),
    fun n => (hp n).sup (k n),
    fun z hz _ _ h => max_le_max (ha z hz h) (b z hz h),
    fun z hz => (hl z hz).max (l z hz)⟩

theorem comp {φ : ℂ → ℂ} (hf : SubharmonicLimit f t) (hc : ContinuousOn φ s)
    (ha : AnalyticOnNhd ℂ φ (interior s)) (hm : MapsTo φ s t) :
    SubharmonicLimit (f ∘ φ) s := by
  obtain ⟨p, hp, h, hl⟩ := hf
  exact ⟨fun n => p n ∘ φ, fun n => (hp n).comp hc ha hm,
    fun z hz => h _ (hm hz), fun z hz => hl _ (hm hz)⟩

theorem upperSemicontinuousOn (hf : SubharmonicLimit f s) : UpperSemicontinuousOn f s := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  intro z hz b hb
  obtain ⟨n, hn⟩ := ((hl z hz).eventually (gt_mem_nhds hb)).exists
  filter_upwards [((hp n).continuousOn z hz).tendsto.eventually (gt_mem_nhds hn),
    self_mem_nhdsWithin] with y h hy
  exact ((ha y hy).le_of_tendsto (hl y hy) n).trans_lt h

/-- Insert a continuous subharmonic function under a strict continuous majorant
imposed on a compact subset of the domain. -/
theorem sandwich (hf : SubharmonicLimit f s) (ht : IsCompact t) (hts : t ⊆ s) (hg : ContinuousOn g t)
    (h : ∀ z ∈ t, f z < g z) :
    ∃ u, Subharmonic u s ∧ (∀ z ∈ s, f z ≤ u z) ∧ ∀ z ∈ t, u z < g z := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  have := isCompact_iff_compactSpace.mp ht
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover (X := t)
    (fun n => {z | p n z < g z})
    (fun n => isOpen_lt ((hp n).continuousOn.mono hts).domRestrict hg.domRestrict)
    (fun z _ => mem_iUnion.mpr (((hl z (hts z.property)).eventually
      (gt_mem_nhds (h z z.property))).exists))
    (fun n m => ⟨max n m,
      fun z hz => (ha z (hts z.property) (le_max_left ..)).trans_lt hz,
      fun z hz => (ha z (hts z.property) (le_max_right ..)).trans_lt hz⟩)
  exact ⟨_, hp n, fun z hz => (ha z hz).le_of_tendsto (hl z hz) _,
    fun z hz => hn (mem_univ (⟨z,hz⟩ : t))⟩

theorem le_const (hf : SubharmonicLimit f s) (hs : IsCompact s) {a : ℝ}
    (h : ∀ z ∈ frontier s, f z ≤ a) : ∀ z ∈ s, f z ≤ a := by
  intro z hz
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  obtain ⟨u, hu, hlu, hlu'⟩ := hf.sandwich
    (hs.of_isClosed_subset isClosed_frontier hs.isClosed.frontier_subset)
    hs.isClosed.frontier_subset
    (continuousOn_const (c := b)) (fun x hx => (h x hx).trans_lt hb)
  exact (hlu z hz).trans (hu.le_const hs (fun x hx => (hlu' x hx).le) z hz)

open InnerProductSpace

theorem le_harmonic (hf : SubharmonicLimit f s) (hs : IsCompact s)
    (hg : ContinuousOn g s) (hi : HarmonicOnNhd g (interior s))
    (h : ∀ z ∈ frontier s, f z ≤ g z) : ∀ z ∈ s, f z ≤ g z := by
  have hf' := hf.add (of_subharmonic (Subharmonic.harmonic hg.neg hi.neg))
  intro z hz
  rw [← sub_nonpos]
  exact hf'.le_const hs (fun x hx => sub_nonpos.mpr (h x hx)) z hz

variable {c : ℂ} {r : ℝ}

theorem le_const_closedBall (hf : SubharmonicLimit f (closedBall c r)) (hr : 0 < r) {a : ℝ}
    (h : ∀ z ∈ sphere c r, f z ≤ a) : ∀ z ∈ closedBall c r, f z ≤ a := by
  apply hf.le_const (isCompact_closedBall ..)
  rwa [frontier_closedBall _ hr.ne']

theorem le_harmonic_closedBall (hf : SubharmonicLimit f (closedBall c r)) (hr : 0 < r)
    (hg : HarmonicContOnCl g (ball c r))
    (h : ∀ z ∈ sphere c r, f z ≤ g z) : ∀ z ∈ closedBall c r, f z ≤ g z := by
  apply hf.le_harmonic (isCompact_closedBall ..)
  · rw [← closure_ball _ hr.ne']; exact hg.2
  · rw [interior_closedBall _ hr.ne']; exact hg.1
  rwa [frontier_closedBall _ hr.ne']

theorem le_poisson (hf : SubharmonicLimit f (closedBall c r)) (hr : 0 < r)
    (hg : ContinuousOn g (sphere c r))
    (h : ∀ z ∈ sphere c r, f z ≤ g z) :
    ∀ z ∈ closedBall c r, f z ≤ poisson g c r z :=
  hf.le_harmonic_closedBall hr (poisson.harmonicContOnCl hg)
    (fun z hz => (h z hz).trans_eq (poisson.of_sphere hz).symm)

theorem psh (hf : SubharmonicLimit f s) (hc : ContinuousOn f s) : Subharmonic f s := by
  apply Subharmonic.of_le hc
  intro z r hr h
  have t := hc.mono (sphere_subset_closedBall.trans h)
  rw [← poisson.center t hr]
  exact (hf.mono h).le_poisson hr t (fun _ _ => le_rfl) z (mem_closedBall_self hr.le)

theorem le_analytic (hf : SubharmonicLimit f (closedBall c r)) (hr : 0 < r)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (closedBall c r))
    (h : ∀ z ∈ sphere c r, f z ≤ (F z).re) :
    ∀ z ∈ closedBall c r, f z ≤ (F z).re :=
  hf.le_harmonic (isCompact_closedBall ..)
    (Complex.continuous_re.comp_continuousOn hF.continuousOn)
    (fun z hz => (hF z (interior_subset hz)).harmonicAt_re)
    (by rwa [frontier_closedBall _ hr.ne'])

end SubharmonicLimit
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.Analysis.Harmonic.Convexity
section

/-!
# Translation-invariant Subharmonic implies convex
-/

section
noncomputable section
namespace OAI.Analysis.Harmonic

open Set Metric Real Filter InnerProductSpace
open scoped Topology ComplexConjugate

variable {f : ℂ → ℝ}

private theorem strip (h : Subharmonic f univ) (he : ∀ z, f z = f z.re)
    (h0 : f 0 = 0) (h1 : f 1 = 0) : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ 0 := by
  by_contra! hn
  obtain ⟨s, hs, hp⟩ := hn
  have hc := (continuousOn_univ.mp h.continuousOn).comp Complex.continuous_ofReal
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨s, hs⟩ hc.continuousOn
  have htp : 0 < f t := hp.trans_le (hm hs)
  let S := Icc 0 1 ∩ {y : ℝ | f y = f t}
  have hS : IsClopen S := by
    refine ⟨isClosed_Icc.inter (isClosed_eq hc continuous_const), isOpen_iff_mem_nhds.mpr ?_⟩
    rintro y ⟨⟨hyl, hyr⟩, hy : f _ = _⟩
    have hy' := htp.trans_eq hy.symm
    have hyi : Icc 0 1 ∈ 𝓝 y :=
      Icc_mem_nhds (hyl.lt_of_ne (by rintro rfl; simp [h0] at hy'))
        (hyr.lt_of_ne (by rintro rfl; simp [h1] at hy'))
    have hym : IsLocalMax f (y : ℂ) := by
      have hre : Tendsto Complex.re (𝓝 (y : ℂ)) (𝓝 y) := by
        simpa using Complex.continuous_re.tendsto (y : ℂ)
      exact (hre.eventually (eventually_mem_set.mpr hyi)).mono fun z hz =>
        (he z).le.trans ((hm hz).trans hy.ge)
    exact inter_mem hyi (((Complex.continuous_ofReal.tendsto y).eventually
      (h.of_localMax (by simp) hym)).mono fun _ hh => hh.trans hy)
  have hbad : (0 : ℝ) ∈ S := hS.eq_univ ⟨t, ht, rfl⟩ ▸ mem_univ _
  exact htp.ne (by simpa [h0] using hbad.2)

theorem Subharmonic.convex_real (h : Subharmonic f univ) (he : ∀ z, f z = f z.re) :
    ConvexOn ℝ univ (fun t : ℝ => f t) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  let g (z : ℂ) := (1 - z) * x + z * y
  let l (z : ℂ) := (1 - z) * f x + z * f y
  have hl : AnalyticOnNhd ℂ l univ := by unfold l; intro z _; fun_prop
  have hfg : Subharmonic (fun z => f (g z) + -(l z).re) univ :=
    (h.comp_analytic (φ := g) (by unfold g; intro z _; fun_prop) (mapsTo_univ _ _)).add
      (Subharmonic.harmonicOnNhd fun z hz => (hl z hz).harmonicAt_re.neg)
  have hh := strip hfg (fun z => by
    rw [he (g z), he (g z.re)]
    simp [g, l]) (by simp [g, l]) (by simp [g, l]) b ⟨hb, sub_nonneg.mp ha⟩
  rw [← sub_eq_add_neg, sub_nonpos] at hh
  simpa [g, l] using hh

end OAI.Analysis.Harmonic

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Tight
section

/-!
# Tight presentation resources

The teleportation budget grows like Euclidean distance from
hub to a farthest site, times log dimension, plus a controlled error.
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
variable {X Y Z I A B : Type} {a b : ℝ}

namespace TensorBound

def far (m : PortLayout) (h : ℝ) : ℝ := Real.sqrt (h^2 + m.rad^2)

lemma far_mono {m n : PortLayout} (k : m.rad ≤ n.rad) (h : ℝ) : far m h ≤ far n h := by
  unfold far
  have := m.rad_nonneg
  gcongr

lemma le_far (m : PortLayout) (h : ℝ) : h ≤ far m h :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

lemma tends_far (m : PortLayout) : Tendsto (fun h => far m h - h) atTop (𝓝 0) :=
  Side.tends_sq _

lemma tp_mul [Fintype X] [Fintype Y] [Fintype Z]
    {M : Matrix X Y ℂ} {N : Matrix Y Z ℂ}
    {L : Layout Plane X} {K : Layout Plane Y} {J : Layout Plane Z}
    (h : TP (L.prod K) (vec M) a) (k : TP (K.prod J) (vec N) b) :
    TP (L.prod J) (vec (M * N)) (a+b) :=
  ((h.tmul k).pull (M := (L.prod J).prod K)
    (f := fun p => ((p.1.1,p.2), p.2, p.1.2))
    (fun _ _ _ r => ⟨⟨r.1.1,r.2⟩, r.2, r.1.2⟩)).contract

end TensorBound

namespace Gen

/-- Conjugate resource. -/
abbrev shadow (g : Gen X) : Gen X where
  portLayout := g.portLayout
  mat := g.mat.map conj
  surj v := by
    obtain ⟨u,hu⟩ := g.surj (conj ∘ v)
    refine ⟨conj ∘ u, funext fun x => ?_⟩
    simpa [mulVec, dotProduct] using congrArg conj (congrFun hu x)

@[simp] lemma shadow_shadow (g : Gen X) : g.shadow.shadow = g := by
  cases g
  simp [shadow, Matrix.map_map]
  ext; simp

lemma shadow_prod (g : Gen X) (k : Gen Y) :
    (g.prod k).shadow = g.shadow.prod k.shadow := by
  unfold shadow prod
  congr 1
  ext; exact map_mul conj _ _

variable [Fintype X] [Fintype Y]

/-- A tight resource, with an additive allowance a (in nats·distance units). -/
structure Thread (g : Gen X) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  fresh : OrthonormalRows g.mat
  tp (s : Side) {h : ℝ} (hh : 0 < h) :
    TP (g.portLayout.scene (s.hub h) X) (vec g.mat)
      (far g.portLayout h * bits X + a / Real.log 2)

variable {g : Gen X}

lemma Thread.mono (t : g.Thread a) (h : a ≤ b) : g.Thread b :=
  ⟨t.nonneg.trans h,t.fresh,fun s _ hh => (t.tp s hh).mono (by gcongr)⟩

lemma thread_empty [IsEmpty X] (g : Gen X) : g.Thread 0 :=
  ⟨le_rfl,OrthonormalRows.empty,fun _ _ _ => (TP.zero _ _).congr (fun x => isEmptyElim x.1)⟩

lemma Thread.shadow (t : g.Thread a) : g.shadow.Thread a := by
  refine ⟨t.nonneg,?_,fun s _ hh => tp_hom (t.tp s hh) conj⟩
  rw [fresh_iff]
  ext x y
  simpa [Gen.shadow, Matrix.mul_apply, Matrix.one_apply] using
    congrArg conj (congr_fun (congr_fun t.fresh.eq x) y)

lemma thread_pulse [Nonempty X] [DecidableEq X] (net : Layout ℝ X) :
    (pulse net).Thread 0 := by
  refine ⟨le_rfl,OrthonormalRows.one,fun s h _ => ?_⟩
  let g := pulse net
  rw [zero_div, add_zero]
  have d y (hy : y ∈ net.supp) : dist (s.hub h) (wall y) ≤ far g.portLayout h := by
    rw [Side.dist_hub_wall, ← sq_abs y]
    unfold far
    gcongr
    exact g.portLayout.le_rad ((g.portLayout.mem_sites y).mpr (.inr hy))
  exact (tp_motion_le net (fun _ => s.hub h) wall d).pull (f := id)
    (fun _ _ _ r => ⟨(Layout.rel_map ..).mpr (fun _ e => by simp [r.1 e.symm]), r.2⟩)

lemma Thread.prod {k : Gen Y} (t : g.Thread a) (u : k.Thread b) :
    (g.prod k).Thread (a+b) := by
  have nn := add_nonneg t.nonneg u.nonneg
  rcases isEmpty_or_nonempty X with _|_
  · exact (thread_empty _).mono nn
  rcases isEmpty_or_nonempty Y with _|_
  · exact (thread_empty _).mono nn
  refine ⟨nn,t.fresh.kron u.fresh,fun s h hh => ?_⟩
  have c := tp_kron (t.tp s hh) (u.tp s hh)
  rw [PortLayout.scene]
  change TP ((Layout.atom _ _).prod (g.portLayout.prod k.portLayout).bank) _ _
  rw [PortLayout.prod_bank]
  refine TP.mono (c.pull (f := id)
    (fun _ _ _ r => ⟨⟨fun e => congrArg Prod.fst (r.1 e),
      fun e => congrArg Prod.snd (r.1 e)⟩, r.2⟩)) ?_

  rw [add_add_add_comm, add_div, bits_prod, mul_add]
  exact add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_right (far_mono (PortLayout.rad_prod_l ..) h) (bits_nonneg X))
    (mul_le_mul_of_nonneg_right (far_mono (PortLayout.rad_prod_r ..) h) (bits_nonneg Y))) _

lemma Thread.push (t : g.Thread a) {U : Matrix Y X ℂ}
    (hu : OrthonormalRows U) (e : Fintype.card Y = Fintype.card X) :
    (g.push U hu.surj).Thread a := by
  refine ⟨t.nonneg,hu.mul t.fresh,fun s h hh => ?_⟩
  rw [bits_eq, e, ← bits_eq]
  exact (tp_mul (tp_site _ U) (t.tp s hh)).mono (zero_add _).le

lemma Thread.rows (t : g.Thread a) (f : Y → X) (hf : Injective f)
    (e : Fintype.card Y = Fintype.card X) :
    (g.rows f hf).Thread a := by
  refine ⟨t.nonneg,t.fresh.rows hf,fun s h hh => ?_⟩
  rw [bits_eq, e, ← bits_eq]
  exact (t.tp s hh).pull (M := g.portLayout.scene (s.hub h) Y) (f := fun x => (f x.1,x.2))
    (fun _ _ _ r => ⟨fun he => congrArg f (r.1 he),r.2⟩)

end Gen
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Teleportation
section

/-!
# The complementary teleportation operation
-/

noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
namespace TensorBound.Cross
variable {X A : Type}

/-- Selector and presentation, to receive the teleportation operation. -/
abbrev control (m : PortLayout) : Layout Plane (Bool × m.port) := m.scene (wall 0) Bool

lemma control_supp (m : PortLayout) : (control m).supp ⊆ m.sites.image wall := by
  refine (m.scene_supp ..).trans ?_
  rw [Finset.insert_eq_of_mem (Finset.mem_image_of_mem wall m.zero_mem_sites)]

variable [Fintype X]

def atten (X : Type) [Fintype X] : ℝ := (Real.sqrt (Fintype.card X))⁻¹

lemma atten_pos (X : Type) [Fintype X] [Nonempty X] : 0 < atten X := by unfold atten; positivity

/-- Two modes: transmit to the hub or prepare a normalized tensor. -/
def shuttle (M : Matrix X A ℂ) (v : A) : Matrix (X × A) (Bool × A) ℂ :=
  Matrix.of fun x b =>
    if b.1 then (if b.2 = v then atten X * M x.1 x.2 else 0)
    else if x.2 = v then M x.1 b.2 else 0

lemma shuttle_tp (m : PortLayout) (p : Plane) {M : Matrix X m.port ℂ} {a : ℝ}
    (h : TP (m.scene p X) (vec M) a) (v : m.port) :
    TP ((m.scene p X).prod (control m)) (vec (shuttle M v)) (a + 2 * m.rad) := by
  let K := m.bank.prod (m.bank.prod (control m))
  let f (i : m.port) := (v,false,i)
  let g (i : m.port) := (i,true,v)
  let R := policy ℂ f + (atten X : ℂ) • policy ℂ g
  have hR : TP K (vec R) (2 * m.rad) := by
    have u : TP K (vec (policy ℂ f)) 0 :=

      by apply Layout.Pure.tp; exact policy_pure (fun _ _ _ r => ⟨m.bank.refl _ v,fun _ => rfl,r⟩)
    have w : TP K (vec (policy ℂ g)) 0 :=
      by apply Layout.Pure.tp; exact policy_pure (fun _ _ _ r => ⟨r,fun _ => rfl,m.bank.refl _ v⟩)
    refine (u.add (w.smul (atten X : ℂ)) (w := 2 * m.rad) ?_).mono (by simp)
    apply (wallWidth m.sites m.sites_nonempty (fun _ => m.le_rad)).subset
    rw [← Finset.coe_image]
    exact (Layout.supp_prod ..).trans (Set.union_subset m.bank_supp
      ((Layout.supp_prod ..).trans (Set.union_subset m.bank_supp (control_supp m))))
  refine ((tp_mul h hR).pull (M := (m.scene p X).prod (control m))
    (f := fun x => (x.1.1,x.1.2,x.2))
    (fun _ _ _ r => ⟨r.1.1,r.1.2,r.2⟩)).congr ?_
  rintro ⟨⟨x,i⟩,b,j⟩
  cases b
  · by_cases k : i = v <;> simp [R, policy, f,g, vec, Matrix.mul_apply, shuttle,k,@eq_comm _ v]
  · by_cases k : j = v <;>
      simp [R, policy, f,g, vec, Matrix.mul_apply, shuttle,k,@eq_comm _ v,mul_comm]

variable [Fintype A] {M : Matrix X A ℂ}

lemma shuttle_through (v : A) (w : Bool × A → ℂ) (x : X × A) :
    (shuttle M v *ᵥ w) x =
      (if x.2 = v then (M *ᵥ (fun i => w (false,i))) x.1 else 0) +
      (w (true,v) • (atten X : ℂ) • vec M) x := by
  by_cases h : x.2 = v <;>
    simp [mulVec,dotProduct,Fintype.sum_prod_type,shuttle,h,vec,mul_comm,add_comm]

lemma fresh_eu (h : OrthonormalRows M) : eu (vec M) = Real.sqrt (Fintype.card X) := by
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (eu_nonneg _), ← sq, eu_sq,
    Fintype.sum_prod_type]
  have q x : ∑ i, ‖M x i‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa [Matrix.mul_apply,Complex.mul_conj'] using congr_fun (congr_fun h.eq x) x
  simp [vec,q]

lemma shuttle_op [Nonempty X] (h : OrthonormalRows M) (v : A) : Op (shuttle M v) 2 := by
  refine ⟨by norm_num, fun w => ?_⟩
  let y := M *ᵥ (fun i => w (false,i))
  have hy : eu y ≤ eu w := by
    have o : Op M 1 := (op_iff ..).mpr (Spectrum.norm_le_one h.eq)
    refine (o.2 _).trans ?_
    rw [one_mul]
    exact eu_comp_le w (f := Prod.mk false) (by simp [Injective])
  let z (x : X × A) := if x.2 = v then y x.1 else 0

  have hz : eu z ≤ eu w := by
    apply le_trans _ hy
    apply le_of_sq_le_sq _ (eu_nonneg _)
    simp [eu_sq,Fintype.sum_prod_type,z,apply_ite (‖·‖),ite_pow]
  rw [show shuttle M v *ᵥ w = z + _ from funext (shuttle_through v w), two_mul]
  apply (eu_add ..).trans
  rw [eu_smul,eu_smul,fresh_eu h,Complex.norm_real,Real.norm_of_nonneg (atten_pos X).le,
    atten,inv_mul_cancel₀ (by positivity),mul_one]
  exact add_le_add hz (norm_le_eu ..)

end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Holomorphic
section

/-!
## Holomorphic generators and the GL rule

See MH §B1. Volumes are subharmonic (including a decreasing-limit
presentation); we only need families without rank drop.

We obtain not just the determinant rule but a uniform finite-hub
estimate by following a singular-value geodesic a long way in both
directions. After subtracting the expected log-volume change, our
function is convex (complexification; imaginary directions invisible).
It's nearly bounded for fixed port layout and spectral excursion not too
large compared to the hub distance (by answering from the origin,
cf. `Presentation.VolumeLimit`); hence nearly constant.
-/

section
noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Gen

open Tensor ThermalPrice Spectrum Filter Topology
open scoped Matrix Classical

variable {X : Type} [Fintype X]

section disk

variable (b : VolumeData) (m : PortLayout) {s : Set ℂ} {M : ℂ → Matrix X m.port ℂ}
  (hs : ∀ z, Surj (M z))
  (hc : ∀ i j, ContinuousOn (fun z => M z i j) s)
  (hd : ∀ i j, DifferentiableOn ℂ (fun z => M z i j) (interior s))

include hc hd

theorem psh_fee (h : ℝ) :
    Subharmonic (fun z => (mk m (M z) (hs z)).fee b h) s := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp only [fee_empty]; exact Subharmonic.const _
  simp only [fee_eq, sub_eq_add_neg]
  apply Subharmonic.add_const
  exact b.price.psh_log _ (f := fun z => vec (M z)) (fun _ => hc _ _) (fun _ => hd _ _)
    (fun z _ => (mk m (M z) (hs z)).vec_ne)

theorem dsh_vol :
    SubharmonicLimit (fun z => (mk m (M z) (hs z)).vol b) s :=
  ⟨_, fun n => psh_fee b m hs hc hd n,
    fun _ _ _ _ h => fee_anti _ _ (Nat.cast_le.mpr h),
    fun _ _ => (tends_fee ..).comp tendsto_natCast_atTop_atTop⟩

theorem dsh_total :
    SubharmonicLimit (fun z => (mk m (M z) (hs z)).total b) s :=
  (dsh_vol b m hs hc hd).nonneg_mul (Nat.cast_nonneg _)

end disk

variable [DecidableEq X]

lemma fee_of_unitary (m : PortLayout) {M N : Matrix X m.port ℂ}
    (hM : Surj M) (hN : Surj N)
    {U : Matrix X X ℂ} (hu : U * Uᴴ = 1) (he : M = U * N) (b : VolumeData) (h : ℝ) :
    (mk m M hM).fee b h = (mk m N hN).fee b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [fee_empty, fee_empty]
  rw [fee_eq, fee_eq]
  apply congrArg (· - _)
  apply congrArg Real.log
  subst M
  exact b.price.iso_left (mul_eq_one_comm.mp hu) _ _ _

lemma vol_of_unitary (m : PortLayout) {M N : Matrix X m.port ℂ}
    (hM : Surj M) (hN : Surj N)
    {U : Matrix X X ℂ} (hu : U * Uᴴ = 1) (he : M = U * N) (b : VolumeData) :
    (mk m M hM).vol b = (mk m N hN).vol b :=
  iInf_congr (fee_of_unitary m hM hN hu he b)

section glide

variable (g : Gen X) (s : LogSVD g.mat)

/-- Unit-row companion. -/
abbrev dry : Gen X where
  portLayout := g.portLayout
  mat := s.right
  surj := (LogSVD.iso _ s.right_mul).surjective

private def glideMat (z : ℂ) : Matrix X g.portLayout.port ℂ :=
  Matrix.diagonal (fun i => Complex.exp (z * s.pitch i)) * s.right

private def glideStave (z : ℂ) : LogSVD (glideMat g s z) where
  pitch i := z.re * s.pitch i
  left := Matrix.diagonal (fun i => Complex.exp ((z - z.re) * s.pitch i))
  right := s.right
  right_mul := s.right_mul
  eq_mul := by
    simp only [glideMat, keys, Matrix.diagonal_mul_diagonal]
    congr 2
    funext i
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_mul]
    congr 1
    ring
  left_mul := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp]

private def glide (z : ℂ) : Gen X where
  portLayout := g.portLayout
  mat := glideMat g s z
  surj := (glideStave g s z).surjective

private lemma glideMat_real (x : ℝ) :
    glideMat g s x = keys (fun i => x * s.pitch i) * s.right := by
  simp [glideMat, keys]

private lemma glide_zero :
    glide g s (0:ℝ) = dry g s := by
  have he : glideMat g s (0:ℝ) = s.right := by
    rw [glideMat_real]
    simp [keys]
  unfold glide dry
  congr 1

private lemma glide_one (b : VolumeData) (h : ℝ) :
    g.fee b h = (glide g s (1:ℝ)).fee b h := by
  refine fee_of_unitary g.portLayout g.surj (glide g s (1:ℝ)).surj s.left_mul ?_ b h
  change g.mat = s.left * glideMat g s (1:ℝ)
  simpa only [glideMat_real, one_mul, ← Matrix.mul_assoc] using s.eq_mul

private lemma convex_glide (b : VolumeData) (h : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => (glide g s x).fee b h) := by
  apply Subharmonic.convex_real (f := fun z => (glide g s z).fee b h)
  · refine psh_fee b g.portLayout (M := glideMat g s)
      (fun z => (glide g s z).surj) ?_ ?_ h
    all_goals
      intro i j
      simp only [glideMat, Matrix.diagonal_mul]
      fun_prop
  · intro z
    refine fee_of_unitary g.portLayout _ _ (glideStave g s z).left_mul ?_ b h
    rw [glideMat_real, ← Matrix.mul_assoc]
    exact (glideStave g s z).eq_mul

private lemma slope_bounds {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {m C E r : ℝ} (hr : 1 ≤ r)
    (h0 : -C ≤ f 0)
    (hend : ∀ x : ℝ, |x| = r → f x ≤ x * m + E + C) :
    |f 1 - f 0 - m| ≤ (2 * C + E) / r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [abs_le]
  constructor
  · have h1 := hf.slope_mono_adjacent (Set.mem_univ (-r)) (Set.mem_univ 1)
      (neg_neg_of_pos hr0) zero_lt_one
    rw [sub_zero, div_one, zero_sub, neg_neg, div_le_iff₀ hr0] at h1
    rw [← neg_div, div_le_iff₀ hr0]
    linarith [hend (-r) (by rw [abs_neg, abs_of_pos hr0])]
  · have h1 := hf.slope_mono (Set.mem_univ 0) ⟨Set.mem_univ 1, one_ne_zero⟩
      ⟨Set.mem_univ _, hr0.ne'⟩ hr
    rw [slope_def_field, slope_def_field, sub_zero, sub_zero, div_one, le_div_iff₀ hr0] at h1
    rw [le_div_iff₀ hr0]
    linarith [hend r (abs_of_pos hr0)]

theorem glide_bound (b : VolumeData) {K r h : ℝ}
    (hpitch : ∀ i, |b.t * s.pitch i| ≤ K) (hr : 1 ≤ r)
    (hh : 0 ≤ h) (hm : r * K ≤ h + b.t / 2) :
    |g.fee b h - (g.dry s).fee b h - b.t * depth g.mat / Fintype.card X| ≤
      (2 * g.portLayout.foldCost + (r * K)^2 / (h + b.t / 2)) / r := by
  rw [glide_one g s b h, ← glide_zero]
  apply slope_bounds (convex_glide g s b h) hr
  · rw [glide_zero]
    have hl := depth_le_fee (g.dry s) b h
    rw [depth_of_iso (g.dry s).mat s.right_mul, mul_zero, zero_div, zero_sub] at hl
    exact hl
  · intro x hx
    have sp (i) : (glideStave g s x).pitch i = x * s.pitch i := by
      simp [glideStave]
    have hx' (i) : |b.t * (glideStave g s x).pitch i| ≤ r * K := by
      rw [sp, mul_left_comm, abs_mul, ← hx]
      exact mul_le_mul_of_nonneg_left (hpitch i) (abs_nonneg _)
    have ed : depth (glide g s x).mat = x * depth g.mat := by
      change depth (glideMat g s x) = _
      rw [(glideStave g s x).depth_eq, s.depth_eq, Finset.mul_sum]
      simp only [sp]
    have hu := fee_le_depth (glide g s x) b h (glideStave g s x) hx' hh hm
    rw [ed, mul_left_comm, mul_div_assoc] at hu
    exact hu

end glide

/-- Drying estimate, uniform for given port layout and bound on temperature-scaled
pitches. No convergence rate on the *dry* part asserted here. -/
theorem uniform_glide (X : Type) [Fintype X] [DecidableEq X]
    (m : PortLayout) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in atTop, ∀ (b : VolumeData) (g : Gen X), g.portLayout = m →
      ∀ s : LogSVD g.mat, (∀ i, |b.t * s.pitch i| ≤ K) →
      |g.fee b h - (g.dry s).fee b h - b.t * depth g.mat / Fintype.card X| ≤ ε := by
  let r := max 1 ((2 * m.foldCost + 1) / ε)
  have hr : 1 ≤ r := le_max_left ..
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (r * K),
    eventually_ge_atTop ((r*K)^2)] with h hh hm hq b g hg s hp
  have := b.tpos
  apply (glide_bound g s b hp hr hh (by linarith)).trans
  rw [hg, div_le_iff₀ (zero_lt_one.trans_le hr), mul_comm ε]
  have hu : (r*K)^2 / (h + b.t / 2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  exact (add_le_add_right hu _).trans ((div_le_iff₀ hε).mp (le_max_right ..))

theorem vol_dry (g : Gen X) (s : LogSVD g.mat) (b : VolumeData) :
    g.vol b = (g.dry s).vol b + b.t * depth g.mat / Fintype.card X := by
  obtain ⟨K, hk⟩ := (Set.finite_range (fun i => |b.t * s.pitch i|)).bddAbove
  rw [← sub_eq_zero, ← abs_eq_zero]
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add, ← sub_sub]
  apply le_of_tendsto
    (((g.tends_fee b).sub ((g.dry s).tends_fee b)).sub_const _).abs
  filter_upwards [uniform_glide X g.portLayout K hε] with h hu
  exact hu b g rfl s (fun i => hk ⟨i,rfl⟩)

theorem total_dry (g : Gen X) (s : LogSVD g.mat) (b : VolumeData) :
    g.total b = (g.dry s).total b + b.t * depth g.mat := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [s.depth_eq, total_empty]
  rw [total, total, vol_dry g s, mul_add, mul_div_cancel₀ _ (by positivity)]

theorem total_push (g : Gen X) (A : Matrix X X ℂ) (h : Surj A) (b : VolumeData) :
    (g.push A h).total b = g.total b + b.t * Real.log ‖A.det‖ := by
  let s := LogSVD.choose _ g.surj
  let t := LogSVD.choose _ (g.push A h).surj
  obtain ⟨R, hR, he⟩ := s.right_change t (A := A) rfl
  have hv : ((g.push A h).dry t).total b = (g.dry s).total b :=
    congrArg ((Fintype.card X : ℝ) * ·)
      (vol_of_unitary g.portLayout _ _ hR he b)
  rw [total_dry _ t, total_dry g s, hv]
  have ed : depth (g.push A h).mat = depth A + depth g.mat :=
    depth_mul_of_surjective (g.push A h).surj
  rw [ed, depth_square A]
  ring

theorem vol_push (g : Gen X) (A : Matrix X X ℂ) (h : Surj A) (b : VolumeData) :
    (g.push A h).vol b = g.vol b + b.t * Real.log ‖A.det‖ / Fintype.card X := by
  rw [vol_eq, vol_eq, total_push, add_div]

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Gen

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Pinching
section

/-!
# Pinching at the shuttle output
-/

noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
namespace TensorBound.Cross

variable {X Y : Type}

abbrev Tag (m : PortLayout) := m.sites → Bool
abbrev Seat (m : PortLayout) (X : Type) := Option X × Tag m

abbrev tagL (m : PortLayout) : Layout Plane (Tag m) :=
  Layout.pi (fun i => Layout.atom (wall i) Bool)
abbrev seatL (m : PortLayout) (X : Type) (p : Plane) : Layout Plane (Seat m X) :=
  (Layout.atom p (Option X)).prod (tagL m)

abbrev lobby (m : PortLayout) (p : Plane) := insert p (m.sites.image wall)
abbrev hall (m : PortLayout) (p q : Plane) := insert q (lobby m p)

variable (g : Gen (X ⊕ Y))

abbrev input (p : Plane) := (seatL g.portLayout X p).prod (control g.portLayout)
abbrev output (p q : Plane) := (seatL g.portLayout X p).prod (g.portLayout.scene q (X ⊕ Y))

lemma seatL_supp (m : PortLayout) (X : Type) (p : Plane) : (seatL m X p).supp ⊆ lobby m p := by
  apply (Layout.supp_prod ..).trans
  refine Set.union_subset ((Layout.supp_atom ..).trans (by simp [lobby])) ?_
  apply (Layout.supp_pi ..).trans
  refine Set.iUnion_subset (fun i => (Layout.supp_atom ..).trans ?_)
  simp [lobby]
  exact Or.inr ⟨_,i.property,rfl⟩

lemma input_supp (p : Plane) : (input g p).supp ⊆ lobby g.portLayout p :=
  (Layout.supp_prod ..).trans (Set.union_subset (seatL_supp ..)
    ((control_supp ..).trans (by simp [lobby])))

lemma output_supp (p q : Plane) : (output g p q).supp ⊆ hall g.portLayout p q :=
  (Layout.supp_prod ..).trans (Set.union_subset ((seatL_supp ..).trans (by simp [hall]))
    ((PortLayout.scene_supp ..).trans (by simp [hall,lobby]; exact Set.insert_subset_insert (Set.subset_insert ..))))

abbrev Src := Matrix (Seat g.portLayout X) (Bool × g.portLayout.port) ℂ
abbrev Dst := Matrix (Seat g.portLayout X) ((X ⊕ Y) × g.portLayout.port) ℂ

variable (v : g.portLayout.port)

/-- Input raw resource sector. -/
def raw : Src g :=
  Matrix.of fun u w => u.1.elim 0 (fun x =>
    if u.2 = (fun _ => false) ∧ w.1 = false then g.mat (.inl x) w.2 else 0)

/-- Input vacuum sector. -/
def vac : Src g :=
  Matrix.of fun u w => if u = (none,fun _ => true) ∧ w = (true,v) then 1 else 0

/-- Transmitted wire. -/
def signal : Dst g :=
  Matrix.of fun u w => u.1.elim 0 (fun x =>
    if u.2 = (fun _ => false) ∧ w.1 = .inl x ∧ w.2 = v then 1 else 0)

def phase (z : ℂ) (i : X ⊕ Y) := Sum.elim (fun _ => z) (fun _ => 1) i

def bar (z : ℂ) : Matrix (X ⊕ Y) g.portLayout.port ℂ :=
  Matrix.of fun i j => phase z i * conj (g.mat i j)

/-- Remote resource (before normalization), with selected rows attenuated by z. -/
def remote (z : ℂ) : Dst g :=
  Matrix.of fun u w => if u = (none, fun _ => true) then bar g z w.1 w.2 else 0

variable [Fintype X] [Fintype Y]

lemma route_raw (h : OrthonormalRows g.mat) (z : ℂ) :
    raw g * (shuttle (bar g z) v)ᵀ = z • signal g v := by
  have h' (i j) : ∑ k, g.mat i k * conj (g.mat j k) = if j = i then 1 else 0 := by
    simpa [Matrix.mul_apply,Matrix.one_apply,@eq_comm _ i] using
      congr_fun (congr_fun h.eq i) j
  ext ⟨x,t⟩ ⟨j,w⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  cases x with
  | none => simp [raw,signal]
  | some x =>
    by_cases ht : t = fun _ => false
    swap
    · simp [raw,signal,ht]
    by_cases hw : w = v
    swap
    · simp [raw,shuttle,signal,ht,hw]
    simp [raw,shuttle,signal,ht,hw,bar]
    simp_rw [mul_left_comm _ (phase _ _), ← Finset.mul_sum, h']
    split
    · subst j; simp [phase]
    · simp

lemma route_vac (z : ℂ) :
    vac g v * (shuttle (bar g z) v)ᵀ = (atten (X ⊕ Y) : ℂ) • remote g z := by
  ext u w
  by_cases hu : u = (none, fun _ => true) <;>
    simp [vac,hu,Matrix.mul_apply,remote]
  simp [shuttle]

variable [Nonempty (X ⊕ Y)]

def price (a : ℝ) (k : ℝ) :=
  far g.portLayout k * bits (X ⊕ Y) + a / Real.log 2 + 2 * g.portLayout.rad

lemma bar_ok {a k : ℝ} (tg : g.Thread a) {z : ℂ} (hz : ‖z‖ = 1)
    (s : Side) (hk : 0 < k) :
    TP ((g.portLayout.scene (s.hub k) (X ⊕ Y)).prod (control g.portLayout))
      (vec (shuttle (bar g z) v)) (price g a k) ∧ Op (shuttle (bar g z) v) 2 := by
  let D : Matrix (X ⊕ Y) (X ⊕ Y) ℂ := diagonal (phase z)
  have d : OrthonormalRows D := by
    rw [fresh_iff]
    ext i j
    by_cases e : j = i
    · subst j
      cases i <;> simp [D,phase,Complex.mul_conj',hz]
    · simp [D,Ne.symm e]
  have eq : bar g z = D * g.shadow.mat := by
    ext; simp [D,bar,Gen.shadow]
  rw [eq]
  exact ⟨shuttle_tp _ _ ((tp_mul (tp_site _ _) (tg.shadow.tp s hk)).mono (zero_add _).le) v,
    shuttle_op (d.mul tg.shadow.fresh) v⟩

variable (b : VolumeData)

/-- Choose amplitudes so the input price ≤ 1 uniformly under relative phase.
Then after transmission and deletion of the overlapping sector,
the output costs only the kernel price plus a cheap operator norm. -/
lemma exchange {a k : ℝ} (tg : g.Thread a) (p : Plane) (hk : 0 < k) (c d : ℂ)

    (low : ∀ u : ℂ, ‖u‖ = ‖c‖ →
      b.price.ρ (input g p) (u • vec (raw g) + d • vec (vac g v)) ≤ 1) :
    b.price.ρ (output g p (b.flip.hub k))
      (c • vec (signal g v) + (d * atten (X ⊕ Y)) • vec (remote g 0)) ≤
      2 ^ price g a k * 2 ^ b.t := by
  let f z := c • vec (signal g v) + (d * atten (X ⊕ Y)) • vec (remote g z)
  refine b.price.disk _ (c := 0) (r := 1) zero_lt_one (f := f)
    (Differentiable.diffContOnCl ?_) ?_ (by simp)
  · refine (differentiable_const _).add ?_
    apply differentiable_pi.mpr
    rintro ⟨u,i,w⟩
    by_cases h : u = (none, fun _ => true) <;>
      cases i <;> simp [vec,remote,h,bar,phase]
  · intro z hz
    simp at hz
    let M := (c/z) • raw g + d • vac g v
    have eq : f z = vec (M * (shuttle (bar g z) v)ᵀ) := by
      unfold M
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, route_raw _ _ tg.fresh,
        route_vac, smul_smul, div_mul_cancel₀ _ (by intro h; simp [h] at hz), smul_smul]
      rfl
    obtain ⟨tp,op⟩ := bar_ok g v tg hz b.side.flip hk
    rw [eq]
    exact (b.price.kernel_right (tp_transpose tp) op.transpose _ M).trans
      (mul_le_of_le_one_right (by positivity) (low (c/z) (by simp [hz])))

end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.SectorCost
section

/-!
# The thermal prices of the sectors
-/

noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
namespace TensorBound.Cross

variable {X Y : Type}

abbrev led (g : Gen (X ⊕ Y)) := g.rows Sum.inl Sum.inl_injective
abbrev trail (g : Gen (X ⊕ Y)) := g.rows Sum.inr Sum.inr_injective

variable (g : Gen (X ⊕ Y)) (v : g.portLayout.port) (b : VolumeData)

lemma raw_price [Fintype X] [Nonempty X] (h : ℝ) :
    b.price.ρ (input g (b.hub h)) (vec (raw g)) = (led g).face b h := by
  let f (x : X × g.portLayout.port) : Seat g.portLayout X × Bool × g.portLayout.port :=
    ((some x.1,fun _ => false), false, x.2)
  rw [Gen.face_eq]
  have e : vec (led g).mat = vec (raw g) ∘ f := by
    ext; simp [vec,raw,f]
  rw [e]
  symm
  apply b.price.pull_eq
  · intro s _ _ r
    exact ⟨⟨fun h => congrArg some (r.1 h),fun _ _ => rfl⟩,fun _ => rfl,r.2⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩
    simp [f]
  · rintro ⟨⟨x,t⟩,c,i⟩ h
    cases x with
    | none => rfl
    | some x =>
      apply ite_eq_right
      rintro ⟨rfl,rfl⟩
      exact h ⟨(x,i),rfl⟩

variable [Fintype X]

lemma vac_price (p : Plane) : b.price.ρ (input g p) (vec (vac g v)) = 1 := by
  rw [show vec (vac g v) = Pi.single ((none,fun _ => true),true,v) 1 by
    ext ⟨u,w⟩; simp [vec,vac,Pi.single_apply]]
  simp [Thermal.single]

variable [Fintype Y] [Nonempty (X ⊕ Y)]

lemma remote_price [Nonempty Y] (p : Plane) (k : ℝ) :
    (trail g.shadow).face b k ≤ b.price.ρ (output g p (b.hub k)) (vec (remote g 0)) := by
  let f (y : Y × g.portLayout.port) : Seat g.portLayout X × (X ⊕ Y) × g.portLayout.port :=
    ((none,fun _ => true), .inr y.1,y.2)
  have e : vec (trail g.shadow).mat = vec (remote g 0) ∘ f := by
    ext; simp [vec,remote,f,bar,phase]
  rw [Gen.face_eq,e]
  apply b.price.pull_le
  · intro s _ _ r
    exact ⟨(seatL ..).refl s _,fun h => congrArg Sum.inr (r.1 h), r.2⟩
  · rintro ⟨y,i⟩ ⟨z,j⟩
    simp [f]

lemma signal_price [Nonempty X] (p q : Plane) :
    (Fintype.card X : ℝ) ^ (dist p q + b.t/2) ≤
    b.price.ρ (output g p q) (vec (signal g v)) := by
  let f (x : X × X) : Seat g.portLayout X × (X ⊕ Y) × g.portLayout.port :=
    ((some x.1,fun _ => false), .inl x.2,v)

  have w := b.price.diag_pair p q (fun _ : X => 1)
  have e : vec (diagonal (fun _ : X => (1 : ℂ))) = vec (signal g v) ∘ f := by
    ext; simp [vec,f,diagonal_apply,signal,eq_comm]
  rw [e] at w
  simp at w
  have := b.tpos
  rw [← w, Real.rpow_inv_rpow (b.price.nonneg ..) (by positivity)]
  apply b.price.pull_le
  · intro s _ _ r
    exact ⟨⟨fun h => congrArg some (r.1 h), fun _ _ => rfl⟩,
      fun h => congrArg Sum.inl (r.2 h),g.portLayout.bank.refl s _⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩
    simp [f]

open Tensor.Flat

lemma direct2 {t : ℝ} (P : Thermal t) {Z : Type} [Finite Z] [Nonempty Z]
    (L : Layout Plane Z) {s : Finset Plane} (hs : s.Nonempty) (hl : L.supp ⊆ s)
    (x y : Z → ℂ)
    (h : ∀ p ∈ s, ∀ i j, x i ≠ 0 → y j ≠ 0 → ¬ L.rel p i j) :
    P.ρ L (x+y) ^ (Tensor.Flat.width s + t/2)⁻¹ =
      P.ρ L x ^ (Tensor.Flat.width s + t/2)⁻¹ + P.ρ L y ^ (Tensor.Flat.width s + t/2)⁻¹ := by
  have k : Profile.Block s L (fun b => bif b then x else y) := by
    intro p hp a b i j r hi hj
    cases a <;> cases b
    · rfl
    · exact (h p hp j i hj hi (L.symm r)).elim
    · exact (h p hp i j hi hj r).elim
    · rfl
  simpa using P.direct k hs hl

lemma split_price (p q : Plane) (c d : ℂ) :
    let w := (Tensor.Flat.width (hall g.portLayout p q) + b.t/2)⁻¹
    let pay := b.price.ρ (output g p q)
    pay (c • vec (signal g v) + d • vec (remote g 0)) ^ w =
      pay (c • vec (signal g v)) ^ w + pay (d • vec (remote g 0)) ^ w := by
  apply direct2 _ _ (Finset.insert_nonempty ..) (output_supp ..)
  rintro s hs ⟨⟨x,t⟩,i,w⟩ ⟨u,j,v'⟩ hx hy r

  cases x <;> simp [vec,signal] at hx
  obtain ⟨rfl,rfl,rfl,_⟩ := hx
  cases j <;> simp [vec,remote,bar,phase] at hy
  obtain ⟨rfl,_⟩ := hy
  simp [lobby] at hs
  rcases hs with rfl|rfl|⟨y,hy,rfl⟩
  · cases r.2.1 rfl
  · cases r.1.1 rfl
  · cases r.1.2 ⟨y,hy⟩ rfl

end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Entropy
section

/-!
# Extracting entropy along the exchange
-/

noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
namespace TensorBound.Cross

variable {X Y : Type}

/-- Input-to-output log price gain, after accounting for change of entropy
coefficient. -/
def Reward (w v p x y d : ℝ) : Prop :=
  0 < p → 0 < x ∧ 0 < y ∧ d ≤ Real.log y - Real.log x + (w-v) * Real.log p

lemma Reward.amplitude {w v p x y d t : ℝ} (h : Reward w v p x y d)
    (hw : 0 < w) (hv : 0 < v) (hp : 0 ≤ p) (ht : 0 < t) (M : ℝ) :
    ∃ c : ℂ, (‖c‖ ^ t * x) ^ w⁻¹ = p ∧
      p * (v + d - M) ≤
        (‖c‖ ^ t * y) ^ v⁻¹ * (v / Real.exp (M/v)) := by
  rcases hp.eq_or_lt with rfl|hp
  · exact ⟨0,by simp [Real.zero_rpow,hw.ne',hv.ne',ht.ne']⟩
  obtain ⟨hx,hy,hd⟩ := h hp
  let a := w * Real.log p - Real.log x
  refine ⟨Real.exp (a/t),?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_mul, div_mul_cancel₀ _ ht.ne']
  constructor
  · rw [← Real.exp_log hx]
    dsimp [a]
    rw [← Real.exp_add,sub_add_cancel,←Real.exp_mul,mul_comm w,mul_inv_cancel_right₀ hw.ne',
      Real.exp_log hp]

  · calc
      _ = p * ((d-M)/v + 1) * v := by field_simp; ring
      _ ≤ p * Real.exp ((d-M)/v) * v := by gcongr; exact Real.add_one_le_exp _
      _ = Real.exp (Real.log p + (d-M)/v + M/v) * (v / Real.exp (M/v)) := by
        rw [Real.exp_add,Real.exp_add,Real.exp_log hp]
        field_simp
      _ ≤ _ := by
        rw [← Real.exp_log hy, ← Real.exp_add, ← Real.exp_mul]
        gcongr
        field_simp
        unfold a
        linarith

variable [Fintype X] [Fintype Y] [Nonempty (X ⊕ Y)]
variable (g : Gen (X ⊕ Y)) (v : g.portLayout.port) (b : VolumeData)

open Tensor.Flat

lemma rewards {a : ℝ} (tg : g.Thread a) (r : Plane) {k p q : ℝ} (hk : 0 < k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hone : p+q = 1) {d e : ℝ} :
    let s := b.flip.hub k
    let w := Tensor.Flat.width (lobby g.portLayout r) + b.t
    let u := Tensor.Flat.width (hall g.portLayout r s) + b.t/2
    let pay := b.price.ρ (input g r)
    let get := b.price.ρ (output g r s)
    0 < w → 0 < u →
    Reward w u p (pay (vec (raw g))) (get (vec (signal g v))) d →
    Reward w u q (pay (vec (vac g v)))
      (get ((atten (X ⊕ Y) : ℂ) • vec (remote g 0))) e →
    p * d + q * e ≤ (price g a k + b.t) * Real.log 2 := by
  intro s w u pay get hw hu hx hy
  let M := (price g a k + b.t) * Real.log 2
  obtain ⟨α,hα,oα⟩ := hx.amplitude hw hu hp b.tpos M
  obtain ⟨β,hβ,oβ⟩ := hy.amplitude hw hu hq b.tpos M
  have low (z : ℂ) (hz : ‖z‖ = ‖α‖) :
      pay (z • vec (raw g) + β • vec (vac g v)) ≤ 1 := by

    apply (Real.rpow_le_rpow_iff (b.price.nonneg ..) zero_le_one (inv_pos.mpr hw)).mp
    refine (b.price.add _ (Finset.insert_nonempty ..) (input_supp ..) _ _).trans ?_
    rw [Thermal.smul,Thermal.smul,hz,hα,hβ,hone,Real.one_rpow]
  have out := Real.rpow_le_rpow (b.price.nonneg ..)
    (exchange g v b tg r hk α β low) (inv_nonneg.mpr hu.le)
  have E : 2 ^ price g a k * 2 ^ b.t = Real.exp M := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), mul_comm]
  rw [split_price, ← smul_smul, Thermal.smul, Thermal.smul,
    E, ← Real.exp_mul, ← div_eq_mul_inv] at out
  have H := add_le_add oα oβ
  rw [← add_mul] at H
  have J := H.trans (mul_le_mul_of_nonneg_right out (by positivity))
  rw [mul_div_cancel₀ _ (Real.exp_pos _).ne'] at J
  change _ ≤ M
  linarith only [J, show (p+q)*(u-M) = u-M by rw [hone,one_mul]]

end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.DualBound
section

/-!
# Complementary bank inequality
-/

noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
namespace TensorBound.Cross

variable {X Y : Type}

open Tensor.Flat

lemma dist_opposite (b : VolumeData) {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    dist (b.hub h) (b.flip.hub k) = h+k := by
  unfold VolumeData.hub
  rw [VolumeData.flip_side, Side.flip_hub, Side.dist_hub, sub_neg_eq_add, abs_of_pos (by positivity)]

variable [Fintype X] [Fintype Y] (g : Gen (X ⊕ Y)) (b : VolumeData)

section

variable [Nonempty (X ⊕ Y)]

lemma raw_reward (v : g.portLayout.port) {h k L p w u E : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hL : 0 < L) (hp : p ≤ 1) (hx : (Fintype.card X : ℝ) = p * L)
    (hw : w-u+k ≤ E) :
    Reward w u p (b.price.ρ (input g (b.hub h)) (vec (raw g)))
      (b.price.ρ (output g (b.hub h) (b.flip.hub k)) (vec (signal g v)))
      (k * Real.log L - (led g).fee b h + E * Real.log p) := by
  intro pos
  have : Nonempty X := Fintype.card_pos_iff.mp (by
    exact_mod_cast (show (0:ℝ) < Fintype.card X by rw [hx]; positivity))

  rw [raw_price]
  have d := signal_price g v b (b.hub h) (b.flip.hub k)
  refine ⟨Gen.face_pos ..,lt_of_lt_of_le (by positivity) d,?_⟩
  have l := Real.log_le_log (by positivity) d
  rw [dist_opposite _ hh hk,Real.log_rpow (by positivity),
    hx,Real.log_mul pos.ne' hL.ne'] at l
  rw [Gen.fee,hx,Real.log_mul pos.ne' hL.ne']
  linarith only [l, mul_le_mul_of_nonpos_right hw (Real.log_nonpos pos.le hp)]

lemma vac_reward (v : g.portLayout.port) (h : ℝ) {k L p w u E : ℝ}
    (hL : 0 < L) (hd : (Fintype.card (X ⊕ Y) : ℝ) = L)
    (hp : p ≤ 1) (hy : (Fintype.card Y : ℝ) = p * L)
    (hw : w-u+k+b.t/2 ≤ E) :
    Reward w u p (b.price.ρ (input g (b.hub h)) (vec (vac g v)))
      (b.price.ρ (output g (b.hub h) (b.flip.hub k))
        ((atten (X ⊕ Y) : ℂ) • vec (remote g 0)))
      (k * Real.log L + (trail g.shadow).fee b.flip k + E * Real.log p) := by
  intro pos
  have : Nonempty Y := Fintype.card_pos_iff.mp (by
    exact_mod_cast (show (0:ℝ) < Fintype.card Y by rw [hy]; positivity))
  have d := remote_price g b.flip (b.hub h) k
  rw [VolumeData.flip_price] at d
  have l := Real.log_le_log (Gen.face_pos ..) d

  have dpos := lt_of_lt_of_le (Gen.face_pos ..) d
  rw [vac_price,Thermal.smul,Complex.norm_real,Real.norm_of_nonneg (atten_pos _).le,
    atten,hd]
  refine ⟨zero_lt_one, mul_pos (by positivity) dpos, ?_⟩
  rw [Gen.fee,VolumeData.flip_t,Real.log_mul (by positivity) dpos.ne',Real.log_rpow (by positivity),
    Real.log_inv,Real.log_sqrt hL.le,hy,Real.log_mul pos.ne' hL.ne',Real.log_one]
  linarith only [l, mul_le_mul_of_nonpos_right hw (Real.log_nonpos pos.le hp)]

lemma split_le {a h k L p q : ℝ} (tg : g.Thread a) (hh : 0 < h) (hk : 0 < k)
    (hL : 0 < L) (hd : (Fintype.card (X ⊕ Y) : ℝ) = L)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hone : p + q = 1)
    (hx : (Fintype.card X : ℝ) = p * L) (hy : (Fintype.card Y : ℝ) = q * L) :
    let E := 2 * g.portLayout.rad + b.t
    p * (k * Real.log L - (led g).fee b h + E * Real.log p) +
      q * (k * Real.log L + (trail g.shadow).fee b.flip k + E * Real.log q) ≤
      (price g a k + b.t) * Real.log 2 := by
  intro E
  let r := b.hub h
  let s := b.flip.hub k
  have inw : Tensor.Flat.width (lobby g.portLayout r) ≤ h + 2 * g.portLayout.rad := by
    simpa [abs_of_pos hh,lobby,r,VolumeData.hub] using b.side.width_hub_le h g.portLayout.sites_nonempty
      (fun _ => g.portLayout.le_rad)

  have outw : h+k ≤ Tensor.Flat.width (hall g.portLayout r s) := by
    rw [← dist_opposite b hh hk, ← Cap.width_pair]
    apply PeriodRelations.TensorCost.width_mono (Finset.insert_nonempty ..)
    intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl <;> simp [hall,lobby,r,s]
  have := b.tpos
  refine rewards g (Classical.arbitrary _) b tg r hk hp hq hone
    (add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg _) this)
    (add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg _) (by positivity)) ?_ ?_
  · apply raw_reward g b _ hh hk hL (by linarith) hx
    unfold E
    linarith
  · apply vac_reward g b _ _ hL hd (by linarith) hy
    unfold E
    linarith

end

lemma log_penalty {p : ℝ} (hp : 0 ≤ p) : p - 1 ≤ p * Real.log p := by
  rcases hp.eq_or_lt with e|e
  · subst p; norm_num
  have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos e) hp
  rwa [mul_sub,mul_inv_cancel₀ e.ne',mul_one] at this

/-- Inequality of complementary sectors. The hubs are opposite, at
independently chosen distances. -/
theorem complementary {a h k : ℝ} (tg : g.Thread a) (hh : 0 < h) (hk : 0 < k) :
    (Fintype.card Y : ℝ) * (trail g.shadow).fee b.flip k ≤
      Fintype.card X * (led g).fee b h +
      Fintype.card (X ⊕ Y) * (4 * (a + g.portLayout.rad + b.t) +
        (far g.portLayout k - k) * Real.log (Fintype.card (X ⊕ Y))) := by
  rcases isEmpty_or_nonempty (X ⊕ Y) with e|_
  · have : IsEmpty X := ⟨fun x => e.false (.inl x)⟩
    have : IsEmpty Y := ⟨fun y => e.false (.inr y)⟩
    simp
  let L : ℝ := Fintype.card (X ⊕ Y)
  have hL : 0 < L := by unfold L; positivity
  let p := Fintype.card X / L
  let q := Fintype.card Y / L
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hone : p + q = 1 := by
    rw [← add_div,div_eq_one_iff_eq hL.ne']
    simp [L]
  have hx : (Fintype.card X : ℝ) = p*L := (div_mul_cancel₀ _ hL.ne').symm

  have hy : (Fintype.card Y : ℝ) = q*L := (div_mul_cancel₀ _ hL.ne').symm
  rw [hx,hy,mul_comm p,mul_comm q,mul_assoc,mul_assoc,← mul_add]
  have t := split_le g b tg hh hk hL rfl hp hq hone hx hy
  let E := 2 * g.portLayout.rad + b.t
  have ep : (price g a k + b.t) * Real.log 2 = far g.portLayout k * Real.log L + a + E * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [price,bits_eq,Real.logb]
    unfold L E
    field_simp
    ring
  have he : 0 ≤ E := add_nonneg (mul_nonneg (by norm_num) g.portLayout.rad_nonneg) b.tpos.le
  have pen : -E ≤ E * (p * Real.log p + q * Real.log q) := by
    rw [← mul_neg_one]
    apply mul_le_mul_of_nonneg_left _ he
    linarith [log_penalty hp, log_penalty hq]
  rw [ep] at t
  apply mul_le_mul_of_nonneg_left _ hL.le
  linarith only [t,pen, show E * Real.log 2 ≤ E by
      exact mul_le_of_le_one_right he (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]),
    show (p+q)*(k * Real.log L) = k * Real.log L by rw [hone,one_mul],
    tg.nonneg,b.tpos]

end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Complement
section

/-!
# Complementarity at infinity
-/

noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open TensorBound
open TensorBound.Cross (led trail)
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {a : ℝ}

namespace Gen.Thread
variable {g : Gen (X ⊕ Y)}

lemma row_equiv {f : Gen X} (t : f.Thread a) (e : Y ≃ X) :
    (f.rows _ e.injective).Thread a :=
  t.rows _ _ (Fintype.card_congr e)

lemma trail_fee_le (t : g.Thread a) (b : VolumeData) {k : ℝ} (hk : 0 < k) :
    (Fintype.card Y : ℝ) * (trail g.shadow).fee b.flip k ≤
      (led g).total b +
      Fintype.card (X ⊕ Y) * (4 * (a + g.portLayout.rad + b.t) +
        (far g.portLayout k - k) * Real.log (Fintype.card (X ⊕ Y))) :=
  ge_of_tendsto ((Gen.tends_total ..).add_const _)
    ((eventually_gt_atTop 0).mono (fun _ hh => Cross.complementary g b t hh hk))

lemma led_fee_le (t : g.Thread a) (b : VolumeData) {k : ℝ} (hk : 0 < k) :
    (Fintype.card X : ℝ) * (led g).fee b k ≤
      (trail g.shadow).total b.flip +
      Fintype.card (X ⊕ Y) * (4 * (a + g.portLayout.rad + b.t) +
        (far g.portLayout k - k) * Real.log (Fintype.card (X ⊕ Y))) := by
  have h := (t.shadow.row_equiv (Equiv.sumComm Y X)).trail_fee_le b.flip hk

  change _ * (led g.shadow.shadow).fee _ _ ≤ _ at h
  rw [shadow_shadow,VolumeData.flip_flip,Fintype.card_congr (Equiv.sumComm Y X)] at h
  exact h

/-- Opposite, conjugate, complementary total volumes agree
up to an extensive error on integral resources. -/
theorem complements (t : g.Thread a) (b : VolumeData) :
    |(led g).total b - (trail g.shadow).total b.flip| ≤
      Fintype.card (X ⊕ Y) * (4 * (a + g.portLayout.rad + b.t)) := by
  have l := (((tends_far g.portLayout).mul_const (Real.log (Fintype.card (X ⊕ Y)))).const_add
    (4 * (a + g.portLayout.rad + b.t))).const_mul (Fintype.card (X ⊕ Y) : ℝ)
  rw [zero_mul,add_zero] at l
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    exact le_of_tendsto_of_tendsto (Gen.tends_total ..) (l.const_add _)
      ((eventually_gt_atTop 0).mono (fun _ hk => t.led_fee_le b hk))
  · rw [sub_le_iff_le_add']
    exact le_of_tendsto_of_tendsto (Gen.tends_total ..) (l.const_add _)
      ((eventually_gt_atTop 0).mono (fun _ hk => t.trail_fee_le b hk))

theorem total_near {f : Gen X} (t : f.Thread a) (b : VolumeData) :
    |f.total b| ≤ Fintype.card X * (4 * (a + f.portLayout.rad + b.t)) := by
  have h := (t.row_equiv (Equiv.sumEmpty X Empty)).complements b
  rw [Gen.total_empty (X := Empty),sub_zero,Fintype.card_congr (Equiv.sumEmpty X Empty)] at h
  exact h

end Gen.Thread
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
