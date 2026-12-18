import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Conjectures.ArxivProblems.KrzyzCoefficients.Part05

/-
Mira and contributors, Krzyz coefficient conjecture.
https://github.com/Mira-Cult/math/tree/7f4b795ce07c9d5318fa052b767281559d46b321/notes/analysis/krzyz/lean

MIT License

Copyright (c) 2026 Mira and the respective contributors

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the 'Software'), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial
portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

/- Original module Krzyz.Germs. -/
section SourceGerms

/-!
# Local continuations on a common slit

The primary continuation G gives the slit continuation by conjugation.
Taking differences preserves this pair of identities. The branch
functions here are used only in the open upper half-plane.
-/

open Set Filter Topology Complex ComplexConjugate
section
noncomputable section
namespace Krzyz
open Slit (upper)

/-- Agreement on the upper half of a neighborhood, even if values on
the real axis have yet to be assigned. -/
def ConjugateGerms (X Z : ℂ → ℂ) (x : ℝ) : Prop :=
  ∃ G : ℂ → ℂ, AnalyticAt ℂ G x ∧ X =ᶠ[𝓝[upper] (x : ℂ)] G ∧
    Z =ᶠ[𝓝[upper] (x : ℂ)] conj ∘ G ∘ conj

variable {X Z W U : ℂ → ℂ} {x : ℝ}

lemma ConjugateGerms.neg (h : ConjugateGerms X Z x) : ConjugateGerms (-X) (-Z) x := by
  obtain ⟨G, ha, hp, hs⟩ := h
  refine ⟨-G, ha.neg, hp.neg, ?_⟩
  filter_upwards [hs] with w hw
  simp [hw]

lemma ConjugateGerms.sub (h : ConjugateGerms X Z x) (h' : ConjugateGerms W U x) :
    ConjugateGerms (X - W) (Z - U) x := by
  obtain ⟨G, ha, hp, hs⟩ := h
  obtain ⟨H, hb, hq, ht⟩ := h'
  refine ⟨G - H, ha.sub hb, hp.sub hq, ?_⟩
  filter_upwards [hs, ht] with w hw hw'
  simp [hw, hw']

namespace Phase.OnePole

variable {n N : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {j : Fin N} {u l r : ℝ}
    {K : Set ℂ} (s : OnePole a n j (u : ℂ) K)

/-- The same lower-arc side hypothesis as in OnePole.traces suffices for
the whole local continuation needed for §7. -/
theorem germs (hX : IsPrimary a n X) (hZ : Slit.IsInverse s.quotient Z l r)
    {z : ℂ} (hz : z ∈ upper) (ht : Q a n z = x)
    (hside : ∀ᶠ w in 𝓝 (conj z), 0 < (Q a n w).im → w ∈ K) :
    ConjugateGerms X Z x := by
  obtain ⟨G, ha, hg, hi, _, he⟩ := hX.continuation s.degree hz ht
  refine ⟨G, ha, he.mono (fun _ h => h.eq_of_nhds.symm), ?_⟩
  let H := conj ∘ G ∘ conj
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := by
    simpa using (continuous_star.continuousAt (x := (x : ℂ))).tendsto
  have htend : Tendsto H (𝓝 (x : ℂ)) (𝓝 (conj z)) := by
    have hval : Tendsto G (𝓝 (x : ℂ)) (𝓝 z) := by simpa only [hg] using ha.continuousAt.tendsto
    exact (continuous_star.tendsto _).comp (hval.comp hc)
  have hn : conj z ≠ (u : ℂ) := by
    intro h
    have h0 := congrArg im h
    simp at h0
    exact (ne_of_gt hz) h0
  have hv : ∀ᶠ w in 𝓝 (x : ℂ), Q a n (H w) = w ∧
      (0 < (Q a n (H w)).im → H w ∈ K) ∧ H w ≠ (u : ℂ) := by
    filter_upwards [hc.eventually hi, htend.eventually hside,
      htend.eventually (eventually_ne_nhds hn)] with w hw hs hn'
    refine ⟨?_, hs, hn'⟩
    simp only [H, Function.comp_apply, conj_Q, show Q a n (G (conj w)) = conj w from hw,
      starRingEnd_self_apply]
  filter_upwards [self_mem_nhdsWithin, hv.filter_mono nhdsWithin_le_nhds] with w hw hw'
  obtain ⟨heq, hs, hn'⟩ := hw'
  have hk : H w ∈ K := hs (heq.symm ▸ (show 0 < w.im from hw))
  have hq : s.quotient.Q (H w) = w := (s.value hn').trans heq
  exact ((hZ w (Slit.mem_target.mpr (Or.inl (ne_of_gt hw)))).2 _
    ⟨hk, (div_eq_iff (show s.quotient.D (H w) ≠ 0 from sub_ne_zero.mpr hn')).mp hq⟩).symm

end Phase.OnePole
end Krzyz
end
end

end SourceGerms

/- Original module Krzyz.Reflection. -/
section SourceReflection

/-!
# Uniqueness from matched intervals

D is the difference of the primary inverses. At a point where the
boundary heights differ, Z is the difference of the two inverse
branches over the common slit. We need one such pair at a time.
-/

open Set Filter Topology Complex ComplexConjugate
section
noncomputable section
namespace Krzyz.HalfPlane
open Krzyz.Slit (upper)

variable {D Z G : ℂ → ℂ} {x T : ℝ}

private lemma closed_side (hd : DiffContOnCl ℂ D upper) (hg : AnalyticAt ℂ G x)
    (he : D =ᶠ[𝓝[upper] (x : ℂ)] G) :
    ∀ᶠ w in 𝓝 (x : ℂ), 0 ≤ w.im → D w = G w := by
  have he' : ∀ᶠ w in 𝓝 (x : ℂ), w ∈ upper → D w = G w := eventually_nhdsWithin_iff.mp he
  filter_upwards [he'.eventually_nhds, hg.eventually_analyticAt] with w hw hw'
  intro hi
  have hcl : w ∈ closure upper := by rw [upper, closure_setOfPred_lt_im]; exact hi
  let : NeBot (𝓝[upper] w) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique_of_eventuallyEq ((hd.continuousOn w hcl).mono subset_closure)
    hw'.continuousAt.continuousWithinAt (eventually_nhdsWithin_iff.mpr hw)

/-- A local primary continuation G and its conjugate continuation for the
slit difference give the even extension used by the maximum principle. -/
lemma even_of_conjugate (hd : DiffContOnCl ℂ D upper) (hz : DiffContOnCl ℂ Z upper)
    (h : ConjugateGerms D Z x) :
    (Z x).im = -(D x).im ∧ EvenExtension (D - Z) x := by
  obtain ⟨G, hg, hp, hs⟩ := h
  have hc : AnalyticAt ℂ (conj ∘ G ∘ conj) x := by
    have ht : Tendsto (conj : ℂ → ℂ) (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := by
      simpa using (continuous_star.continuousAt (x := (x : ℂ))).tendsto
    have he : ∀ᶠ w in 𝓝 (x : ℂ), DifferentiableAt ℂ (conj ∘ G ∘ conj) w := by
      filter_upwards [ht.eventually hg.eventually_analyticAt] with w hw
      simpa using hw.differentiableAt.conj_conj
    exact analyticAt_iff_eventually_differentiableAt.mpr he
  have hd' := closed_side hd hg hp
  have hz' := closed_side hz hc hs
  constructor
  · rw [hd'.self_of_nhds (by simp), hz'.self_of_nhds (by simp)]
    simp
  refine ⟨G - (conj ∘ G ∘ conj), hg.sub hc, ?_, ?_⟩
  · intro w
    simp
    ring
  filter_upwards [hd', hz'] with w hw hw'
  exact fun hi => congrArg₂ (· - ·) (hw hi) (hw' hi)

/-- Local conjugacy at x with global trace conditions on Z. In the
application a point outside the common slit supplies the exterior
condition. The hypothesis only asks for a zero of Im Z. -/
structure MatchingAt (D Z : ℂ → ℂ) (x : ℝ) : Prop where
  regular : DiffContOnCl ℂ Z upper
  bounded : ∃ C, ∀ z ∈ upper, |(Z z).im| ≤ C
  trace : ∀ y : ℝ, (Z y).im = 0 ∨ (Z y).im = -(D y).im
  exterior : ∃ y : ℝ, (Z y).im = 0
  germs : ConjugateGerms D Z x

/-- The comparison argument of §7 uses no separation between distinct
intervals. They may share an endpoint. -/
structure Matched (D : ℂ → ℂ) (T : ℝ) : Prop where
  pos : 0 < T
  periodic : Function.Periodic (fun y : ℝ => (D y).im) T
  regular : DiffContOnCl ℂ D upper
  bounded : ∃ C, ∀ z ∈ upper, |(D z).im| ≤ C
  pieces : ∀ x : ℝ, (D x).im ≠ 0 → ∃ Z, MatchingAt D Z x

namespace Matched

variable (h : Matched D T)

include h

lemma neg : Matched (-D) T := by
  obtain ⟨C, hC⟩ := h.bounded
  refine ⟨h.pos, ?_, h.regular.neg, ⟨C, ?_⟩, ?_⟩
  · intro y
    simpa using congrArg Neg.neg (h.periodic y)
  · intro z hz
    simpa using hC z hz
  intro x hx
  obtain ⟨Z, s⟩ := h.pieces x (by simpa using hx)
  obtain ⟨B, hB⟩ := s.bounded
  refine ⟨-Z, s.regular.neg, ⟨B, ?_⟩, ?_, ?_, s.germs.neg⟩
  · intro z hz
    simpa using hB z hz
  · intro y
    rcases s.trace y with hy|hy <;> simp [hy]
  · obtain ⟨y, hy⟩ := s.exterior
    exact ⟨y, by simp [hy]⟩

theorem nonpos (y : ℝ) : (D y).im ≤ 0 := by
  have hc : Continuous (fun z : ℝ => (D z).im) :=
    continuous_im.comp (h.regular.continuousOn.comp_continuous continuous_ofReal
      (fun x => real_mem x))
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr h.pos.le) hc.continuousOn
  have hm (t : ℝ) : (D t).im ≤ (D x).im := by
    obtain ⟨w, hw, he⟩ := h.periodic.exists_mem_Ico h.pos t 0
    rw [zero_add] at hw
    exact he.le.trans (hx (Ico_subset_Icc_self hw))
  by_contra! hp
  have hx' := hp.trans_le (hm y)
  obtain ⟨Z, s⟩ := h.pieces x hx'.ne'
  obtain ⟨C, hC⟩ := h.bounded
  obtain ⟨B, hB⟩ := s.bounded
  have hb : ∃ L, ∀ z ∈ upper, ((D - Z) z).im ≤ L := by
    refine ⟨C + B, fun z hz => ?_⟩
    rw [Pi.sub_apply, sub_im, sub_eq_add_neg]
    exact add_le_add ((le_abs_self _).trans (hC z hz)) ((neg_le_abs _).trans (hB z hz))
  obtain ⟨hinner, href⟩ := even_of_conjugate h.regular s.regular s.germs
  have hm' (t : ℝ) : ((D - Z) t).im ≤ ((D - Z) x).im := by
    simp only [Pi.sub_apply, sub_im, hinner]
    rcases s.trace t with ht|ht <;> linarith [hm t]
  obtain ⟨w, hw⟩ := s.exterior
  have he := strong (h.regular.sub s.regular) hb hm' href w
  simp only [Pi.sub_apply, sub_im, hinner, hw] at he
  linarith [hm w]

theorem boundary (x : ℝ) : (D x).im = 0 :=
  le_antisymm (h.nonpos x) (by simpa using h.neg.nonpos x)

theorem constant : ∃ c : ℝ, ∀ z ∈ upper, D z = c :=
  real_constant h.regular h.bounded h.boundary

end Matched
end Krzyz.HalfPlane
end
end

end SourceReflection

/- Original module Krzyz.Recover. -/
section SourceRecover

/-!
# Recovering the masses after interval matching

The maximum principle leaves a real constant between the primary
branches. We keep this horizontal translation. It shifts the poles but
does not change any residue, so we need no normalization at infinity.
-/

open Set Filter Topology Complex
section
noncomputable section
namespace Krzyz.Phase
open Krzyz.Slit (upper upper_open)

variable {n N M : ℕ} {f g X W : ℂ → ℂ} {a : Atoms N f} {b : Atoms M g}
  {T c : ℝ}

def modelAtoms (hn : 1 ≤ n) : Atoms n (exampleFn n) where
  node := root n
  distinct := root_injective hn
  unit := norm_root hn
  mass := fun _ => 1 / (n : ℝ)
  positive := fun _ => by positivity
  repr := by
    intro z hz
    rw [average_kernel hn hz]
    rfl

private lemma upper_sub {z : ℂ} (hz : z ∈ upper) (c : ℝ) : z - c ∈ upper := by
  simpa [upper] using hz

/-- The identity theorem transfers the inverse relation to all of the
upper half-plane. The inverse image need only contain one open patch. -/
theorem translated (hn : 1 ≤ n) (ha : IsPrimary a n X) (hb : IsPrimary b n W)
    (hc : ∀ w ∈ upper, (X - W) w = (c : ℂ)) :
    EqOn (Q a n) (fun z => Q b n (z - c)) upper := by
  have hq {k : ℕ} {p : ℂ → ℂ} (d : Atoms k p) (z : ℂ) (hz : z ∈ upper) :
      AnalyticAt ℂ (Q d n) z := analytic_Q d (regular_nonreal d hn (ne_of_gt hz))
  have ht : AnalyticOnNhd ℂ (fun z => Q b n (z - c)) upper := by
    intro z hz
    have hlin : AnalyticAt ℂ (fun w => w - (c : ℂ)) z := analyticAt_id.sub analyticAt_const
    exact (hq b _ (upper_sub hz c)).comp (f := fun w => w - (c : ℂ)) hlin
  have hi : I ∈ upper := by simp [upper]
  obtain ⟨hx, he, _⟩ := ha.2 I hi
  apply (show AnalyticOnNhd ℂ (Q a n) upper from hq a).eqOn_of_preconnected_of_eventuallyEq
    ht (convex_halfSpace_im_gt 0).isPreconnected hx
  have hmem := (hq a _ hx).continuousAt.eventually
    (upper_open.eventually_mem (show Q a n (X I) ∈ upper by rwa [he]))
  filter_upwards [upper_open.mem_nhds hx, hmem] with z hz hqz
  have hu : X (Q a n z) = z := ((ha.2 _ hqz).2.2.1 z hz rfl).symm
  have heq := hc _ hqz
  rw [Pi.sub_apply, hu] at heq
  have hv : z - (c : ℂ) = W (Q a n z) := by rw [← heq, sub_sub_cancel]
  change Q a n z = Q b n (z - c)
  rw [hv, (hb.2 _ hqz).2.1]

lemma pole_exists (a : Atoms N f) (hn : 1 ≤ n) (j : Fin N) :
    ∃ u : ℝ, a.node j * lift n u = 1 := by
  have hnorm : ‖(a.node j)⁻¹‖ = 1 := by simp [a.unit j]
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).mp hnorm
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  refine ⟨n * θ, ?_⟩
  have hx : I * (↑((n : ℝ) * θ) : ℂ) / n = ↑θ * I := by
    push_cast
    field_simp
  rw [lift, hx, hθ, mul_inv_cancel₀ (norm_pos_iff.mp (by rw [a.unit]; norm_num))]

private lemma boundary_eq {F G : ℂ → ℂ} {u : ℝ} (hF : ContinuousAt F u)
    (hG : ContinuousAt G u) (he : EqOn F G upper) : F u = G u := by
  let : NeBot (𝓝[upper] (u : ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (HalfPlane.real_mem _)
  exact tendsto_nhds_unique_of_eventuallyEq (hF.tendsto.mono_left nhdsWithin_le_nhds)
    (hG.tendsto.mono_left nhdsWithin_le_nhds) (eventuallyEq_of_mem self_mem_nhdsWithin he)

private lemma off_real {z : ℂ} (hz : z ∈ upper) (u : ℝ) : z ≠ (u : ℂ) := by
  intro h
  simp [h, upper] at hz

/-- A real translation pairing the two phases pairs every mass of a
with an equal mass of b. First exclude regularity at the shifted pole
by continuity, then compare the cleared numerators. -/
theorem match_mass (hn : 1 ≤ n)
    (he : EqOn (Q a n) (fun z => Q b n (z - c)) upper)
    (j : Fin N) : ∃ k, a.mass j = b.mass k := by
  obtain ⟨u, hu⟩ := pole_exists a hn j
  have ha := (analytic_cleared a hn hu).continuousAt
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hshift : ContinuousAt (fun z : ℂ => z - c) (u : ℂ) := continuousAt_id.sub continuousAt_const
  have hsome : ∃ k, b.node k * lift n (u - (c : ℂ)) = 1 := by
    by_contra! hnone
    have hq : ContinuousAt (fun z => Q b n (z - c)) (u : ℂ) :=
      (analytic_Q b (show RegularAt b n (u - (c : ℂ)) from hnone)).continuousAt.comp
        (f := fun z => z - (c : ℂ)) hshift
    have hv : ContinuousAt (fun z : ℂ => (z - u) * Q b n (z - c)) (u : ℂ) :=
      (continuousAt_id.sub continuousAt_const).mul hq
    have hb := boundary_eq ha hv (by
      intro z hz
      simp only [cleared, off_real hz u, ↓reduceIte, he hz])
    have hm : (a.mass j : ℂ) ≠ 0 := by exact_mod_cast (a.positive j).ne'
    simp [cleared, hn0, hm] at hb
  obtain ⟨k, hk⟩ := hsome
  let v : ℂ := (u : ℂ) - c
  have hb : ContinuousAt (fun z => cleared b n k v (z - c)) (u : ℂ) :=
    (analytic_cleared b hn hk).continuousAt.comp (f := fun z => z - (c : ℂ)) hshift
  have hc := boundary_eq ha hb (by
    intro z hz
    have hne : z - (c : ℂ) ≠ v := sub_left_injective.ne (off_real hz u)
    simp only [cleared, off_real hz u, hne, ↓reduceIte, he hz]
    rw [show z - c - v = z - u from by unfold v; ring])
  have hm : 2 * (n : ℂ) * (a.mass j : ℂ) = 2 * n * (b.mass k : ℂ) := by
    simpa [cleared, v] using hc
  refine ⟨k, ?_⟩
  exact_mod_cast (mul_left_cancel₀ (mul_ne_zero two_ne_zero hn0) hm)

/-- The selected masses of §7 follow from the matched analytic data.
Matched requires the difference X - W to extend continuously to
the boundary. IsPrimary alone specifies X and W only above it. -/
theorem recover_masses (hn : 1 ≤ n)
    (ha : IsPrimary a n X) (hb : IsPrimary (modelAtoms hn) n W)
    (h : HalfPlane.Matched (X - W) T) : ∀ j, a.mass j = 1 / (n : ℝ) := by
  obtain ⟨_, hc⟩ := h.constant
  have he := translated hn ha hb hc
  intro j
  obtain ⟨k, hk⟩ := match_mass hn he j
  exact hk

end Krzyz.Phase
end
end

end SourceRecover

/- Original module Krzyz.Reduction. -/
section SourceReduction

/-!
# The upper bound and the equality reduction

The two roles of the inverse phase construction are separate. Its weak
comparison at one maximizer bounds all coefficients. Its strictness and
the recovery argument for the selected configuration are needed for the
equality statement about *all* maximizers.

The theorem in Krzyz.Conclusion supplies the hypotheses from finite
Taylor data and the period construction.
-/

section
noncomputable section
namespace Krzyz

variable {n N : ℕ} {f : ℂ → ℂ}

theorem lower_of_extremal (hn : 1 ≤ n) (hf : IsExtremal n f) :
    2 / Real.exp 1 ≤ ‖coeff n f‖ := by
  have hr : IsRotation n (model n 1 1) :=
    ⟨1, 1, norm_one, norm_one, fun _ _ => rfl⟩
  exact (norm_coeff_of_rotation hn hr).symm.le.trans
    (hf.2 _ (model_admissible hn norm_one norm_one))

/-- For the upper bound the proof only needs the weak signs at one maximum. -/
theorem bound_of_maximizer (hn : 1 ≤ n) (hf : IsExtremal n f)
    (p : Period N) (m : p.Moments n ‖coeff n f‖) (c : p.Comparison)
    {g : ℂ → ℂ} (hg : Admissible g) : ‖coeff n g‖ ≤ 2 / Real.exp 1 :=
  (hf.2 g hg).trans (p.bound hn m c)

/-- A normalized maximizer has a representation with precisely N atoms. -/
def HasDegree (n N : ℕ) : Prop :=
  ∃ f, IsExtremal n f ∧ Normalized n f ∧ Nonempty (Atoms N f)

/-- The analytic atomic representation needed for equality, for each
individual extremizer. Domination by another configuration is insufficient. -/
def RepresentsMaxima (n : ℕ) : Prop :=
  ∀ g, IsExtremal n g → Normalized n g →
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ Nonempty (Atoms k g)

/-- Inputs sought from the inverse phase construction at *minimum* degree.
The perturbation must select a maximum of H. The last implication requires
matching the intervals in §7 and supplying their branch data. -/
structure Selected (n N : ℕ) where
  f : ℂ → ℂ
  extremal : IsExtremal n f
  normalized : Normalized n f
  a : Atoms N f
  maximal : ∀ g, IsExtremal n g → Normalized n g →
    ∀ b : Atoms N g, b.objective n ≤ a.objective n
  p : Period N
  moments : p.Moments n ‖coeff n f‖
  comparison : p.Comparison
  patches : p.ModelPatches n
  matchArcs : ∀ hn : 1 ≤ n, N = n → p.outside = 0 →
    (∀ i, ∀ x ∈ p.pieces i, p.K i x = 0) →
    ∃ X W, Phase.IsPrimary a n X ∧ Phase.IsPrimary (Phase.modelAtoms hn) n W ∧
      HalfPlane.Matched (X - W) (Phase.period n)

/-- Equality of the masses is a consequence of the matching data. -/
theorem Selected.recover (s : Selected n N) (hn : 1 ≤ n) (he : N = n) (ho : s.p.outside = 0)
    (ht : ∀ i, ∀ x ∈ s.p.pieces i, s.p.K i x = 0) :
    ∀ i, s.a.mass i = 1 / (n : ℝ) := by
  obtain ⟨X, W, ha, hb, hm⟩ := s.matchArcs hn he ho ht
  exact Phase.recover_masses hn ha hb hm

theorem Selected.minimum_eq (s : Selected n N) (hn : 1 ≤ n) (hN : N ≤ n) : N = n :=
  hN.antisymm (s.p.full_degree hn s.moments s.comparison s.patches
    (lower_of_extremal hn s.extremal))

/-- The objective transfers the selected masses to *every* normalized
maximizer of full degree, without assuming its inverse phase has the same
decomposition. -/
theorem Selected.masses (s : Selected n n) (hn : 1 ≤ n)
    (hf : IsExtremal n f) (hnorm : Normalized n f) (b : Atoms n f) :
    ∀ j, b.mass j = 1 / (n : ℝ) := by
  obtain ⟨ho, ht⟩ := s.p.tight hn s.moments s.comparison s.patches.continuous
    (lower_of_extremal hn s.extremal)
  have hm := s.recover hn rfl ho ht
  have he : s.a.objective n = 0 := by simp [Atoms.objective, hm]
  exact b.equal_masses ((s.maximal f hf hnorm b).trans_eq he)

theorem minimum_degree (hn : 1 ≤ n) (hex : ∃ f, IsExtremal n f)
    (hr : RepresentsMaxima n) :
    ∃ N, 1 ≤ N ∧ N ≤ n ∧ HasDegree n N ∧
      ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k := by
  classical
  obtain ⟨f, hf⟩ := hex
  obtain ⟨ζ, c, _, _, he, hnrm⟩ := exists_normalization hn hf
    ((show 0 < 2 / Real.exp 1 by positivity).trans_le (lower_of_extremal hn hf))
  obtain ⟨k, hk, hkn, ha⟩ := hr _ he hnrm
  have h : ∃ k, 1 ≤ k ∧ k ≤ n ∧ HasDegree n k :=
    ⟨k, hk, hkn, _, he, hnrm, ha⟩
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
  exact ⟨Nat.find h, h1, h2, h3, fun _ h₁ h₂ h₃ => Nat.find_min' h ⟨h₁, h₂, h₃⟩⟩

def PhaseConstruction (n : ℕ) : Prop :=
  ∀ N, 1 ≤ N → N ≤ n → HasDegree n N →
    (∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k) → Nonempty (Selected n N)

theorem conclusion_of_phase (hn : 1 ≤ n)
    (hex : ∃ f, IsExtremal n f) (hr : RepresentsMaxima n) (phase : PhaseConstruction n)
    (hf : Admissible f) : ‖coeff n f‖ ≤ 2 / Real.exp 1 ∧
      (‖coeff n f‖ = 2 / Real.exp 1 ↔ IsRotation n f) := by
  obtain ⟨N, hpos, hle, hdeg, hmin⟩ := minimum_degree hn hex hr
  obtain ⟨s⟩ := phase N hpos hle hdeg hmin
  have hN := s.minimum_eq hn hle
  subst N
  have hub {g} (hg : Admissible g) :=
    bound_of_maximizer hn s.extremal s.p s.moments s.comparison hg
  refine ⟨hub hf, ?_, norm_coeff_of_rotation hn⟩
  intro he
  have hfe : IsExtremal n f := ⟨hf, fun g hg => (hub hg).trans_eq he.symm⟩
  obtain ⟨ζ, c, hζ, hc, hext, hnrm⟩ := exists_normalization hn hfe (by rw [he]; positivity)
  apply rotation_of_example hn hζ hc
  obtain ⟨k, hk, hkn, ⟨b⟩⟩ := hr _ hext hnrm
  have hkn' := hkn.antisymm (hmin k hk hkn ⟨_, hext, hnrm, ⟨b⟩⟩)
  subst k
  exact rigidity_of_masses hn hext hnrm b (s.masses hn hext hnrm b)
    ((hub hext.1).antisymm (lower_of_extremal hn hext))

end Krzyz
end
end

end SourceReduction

/- Original module Krzyz.Support. -/
section SourceSupport

/-!
# Degenerate configurations at minimum degree

Allow repeated locations and zero masses in the compact parameter
space. A normalized extremizer at minimum degree cannot have either
kind of redundancy.
-/

open Set Filter Topology Complex
section
noncomputable section
namespace Krzyz.Trace

variable {N n : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ}

/-- Discard the zero masses, then combine equal nodes. -/
theorem compress (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 ≤ m j) :
    ∃ k, k ≤ N ∧ (k = N → (∀ j, 0 < m j) ∧ Function.Injective v) ∧
      Nonempty (Atoms k (atomFn 1 v m)) := by
  let S := Finset.univ.filter (fun j => 0 < m j)
  let P := S.image v
  let e := P.equivFin
  let node : Fin P.card → ℂ := fun j => (e.symm j).val
  let mass (w : ℂ) := ∑ i ∈ S with v i = w, m i
  have hS : S.card ≤ N := (Finset.card_filter_le _ _).trans_eq (by simp)
  have hP : P.card ≤ S.card := Finset.card_image_le
  refine ⟨P.card, hP.trans hS, ?_, ⟨⟨node, Subtype.val_injective.comp e.symm.injective,
    ?_, mass ∘ node, ?_, ?_⟩⟩⟩
  · intro h
    have hs : S = Finset.univ :=
      (Finset.card_eq_iff_eq_univ S).mp (by rw [Fintype.card_fin]; omega)
    have hi : Set.InjOn v (S : Set (Fin N)) := Finset.card_image_iff.mp (by change P.card = S.card; omega)
    rw [hs, Finset.coe_univ, injOn_univ] at hi
    refine ⟨?_, hi⟩
    intro j
    have hj : j ∈ S := hs.symm ▸ Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  · intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e.symm j).property
    exact (congrArg norm hi).symm.trans (hv i)
  · intro j
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (e.symm j).property
    exact Finset.sum_pos (fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2)
      ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩
  · intro z _
    let F (w : ℂ) := (mass w : ℂ) * herglotz w z
    have hsum : ∑ i, (m i : ℂ) * herglotz (v i) z = ∑ i ∈ S, (m i : ℂ) * herglotz (v i) z := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have hi0 : m i = 0 := le_antisymm (not_lt.mp (fun h =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) (hm i)
      simp [hi0]
    have he : ∑ j, F (node j) = ∑ w ∈ P, F w := by
      rw [← Finset.sum_coe_sort P F]
      exact e.symm.sum_comp (fun w => F w.val)
    have hvP : ∀ i ∈ S, v i ∈ P := fun i hi => Finset.mem_image_of_mem _ hi
    unfold atomFn
    rw [one_mul, hsum, ← Finset.sum_fiberwise_of_maps_to hvP]
    change exp (-_) = exp (-(∑ j, F (node j)))
    rw [he]
    congr 2
    apply Finset.sum_congr rfl
    intro w _
    unfold F mass
    rw [ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]

/-- At the minimum support size there was nothing to discard or merge. -/
lemma support_full (hN : N ≤ n) (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 ≤ m j)
    (hf : IsExtremal n (atomFn 1 v m)) (h0 : Normalized n (atomFn 1 v m))
    (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k) :
    (∀ j, 0 < m j) ∧ Function.Injective v := by
  obtain ⟨k, hk, he, ⟨a⟩⟩ := compress hv hm
  have hp : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    have hs := (hf.1.2 0 (Metric.mem_ball_self zero_lt_one)).2
    rw [a.repr _ (Metric.mem_ball_self zero_lt_one)] at hs
    simp at hs
  exact he (hk.antisymm (hmin k hp (hk.trans hN) ⟨_, hf, h0, ⟨a⟩⟩))

end Krzyz.Trace
end
end

end SourceSupport
