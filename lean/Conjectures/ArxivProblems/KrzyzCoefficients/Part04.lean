import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Maps.Proper.Basic
import Conjectures.ArxivProblems.KrzyzCoefficients.Part03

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

/- Original module Krzyz.Inverse. -/
section SourceInverse

/-!
# Continuing a single inverse branch

In §3 clearing a simple pole makes the inverse equation F(z) = q D(z)
continuous on the compact closure K. At regular interior solutions the
inverse function theorem preserves each local solution. Compactness
prevents new ones appearing from elsewhere. This gives a way of doing
the root count on a connected target without integrating around corners.
-/

section
noncomputable section
open Filter Topology Set Asymptotics
namespace Krzyz

/-- F/D on a compact set. No convention for the value at a pole is
needed in the inverse equation. -/
structure QuotientOn where
  K : Set ℂ
  compact : IsCompact K
  F : ℂ → ℂ
  D : ℂ → ℂ
  num : ContinuousOn F K
  den : ContinuousOn D K
  coprime : ∀ z ∈ K, D z = 0 → F z ≠ 0

namespace QuotientOn

variable (p : QuotientOn) {q z : ℂ} {T : Set ℂ}

def Q (z : ℂ) : ℂ := p.F z / p.D z

def Solves (q z : ℂ) : Prop := z ∈ p.K ∧ p.F z = q * p.D z

def Regular (T : Set ℂ) : Prop :=
  ∀ q ∈ T, ∀ z, p.Solves q z →
    z ∈ interior p.K ∧ AnalyticAt ℂ p.Q z ∧ deriv p.Q z ≠ 0

lemma den_ne (h : p.Solves q z) : p.D z ≠ 0 := by
  intro hd
  exact p.coprime z h.1 hd (h.2.trans (by simp [hd]))

lemma value (h : p.Solves q z) : p.Q z = q := (div_eq_iff (p.den_ne h)).mpr h.2

lemma near (h : p.Solves q z) (hi : z ∈ interior p.K) :
    ∀ᶠ y in 𝓝 z, p.Solves (p.Q y) y := by
  have hk := mem_interior_iff_mem_nhds.mp hi
  have hc := p.den.continuousAt hk
  filter_upwards [hk, hc.eventually_ne (p.den_ne h)] with y hy hn
  exact ⟨hy, (div_mul_cancel₀ (p.F y) hn).symm⟩

/-- All roots for nearby parameters stay in any open set containing
the entire fiber at q. This holds at the endpoints as well. -/
lemma confine {U : Set ℂ} (hu : IsOpen U) (h : ∀ z, p.Solves q z → z ∈ U) :
    ∀ᶠ w in 𝓝 q, ∀ z, p.Solves w z → z ∈ U := by
  let A := p.K \ U
  have hA : IsCompact A := p.compact.diff hu
  let : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA
  let R : Set (ℂ × ↥A) := {t | p.F t.2 = t.1 * p.D t.2}
  have hF : Continuous (fun t : ℂ × ↥A => p.F t.2) :=
    p.num.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun t => t.2.property.1)
  have hD : Continuous (fun t : ℂ × ↥A => p.D t.2) :=
    p.den.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun t => t.2.property.1)
  have hr : IsClosed R := isClosed_eq hF (continuous_fst.mul hD)
  have hc : IsClosed (Prod.fst '' R) := isClosedMap_fst_of_compactSpace _ hr
  have hn : q ∈ (Prod.fst '' R)ᶜ := by
    rintro ⟨⟨w, z⟩, he, rfl⟩
    exact z.property.2 (h _ ⟨z.property.1, he⟩)
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with w hw
  intro z hz
  by_contra hout
  exact hw ⟨(w, ⟨z, hz.1, hout⟩), hz.2, rfl⟩

lemma persist (r : p.Regular T) (hq : q ∈ T) (h : p.Solves q z)
    {U : Set ℂ} (hu : U ∈ 𝓝 z) : ∀ᶠ w in 𝓝 q, ∃ y ∈ U, p.Solves w y := by
  obtain ⟨hi, ha, hn⟩ := r q hq z h
  have he : map p.Q (𝓝 z) = 𝓝 q := (ha.hasStrictDerivAt.map_nhds_eq hn).trans
    (congrArg _ (p.value h))
  rw [← he]
  apply Eventually.mono (image_mem_map (m := p.Q) (inter_mem hu (p.near h hi)))
  rintro _ ⟨y, ⟨hy, hs⟩, rfl⟩
  exact ⟨y, hy, hs⟩

def single : Set ℂ := {q | ∃! z, p.Solves q z}

lemma single_near (r : p.Regular T) (hq : q ∈ T) (h : q ∈ p.single) :
    q ∈ interior p.single := by
  obtain ⟨z, hz, hz'⟩ := h
  obtain ⟨_, ha, hn⟩ := r q hq z hz
  let g := ha.hasStrictDerivAt.localInverse p.Q (deriv p.Q z) z hn
  have hleft : ∀ᶠ y in 𝓝 z, g (p.Q y) = y := ha.hasStrictDerivAt.eventually_left_inverse hn
  let U := interior {y | g (p.Q y) = y}
  have hu : z ∈ U := mem_interior_iff_mem_nhds.mpr hleft
  have haU := p.confine (U := U) isOpen_interior
    (fun y hy => show y ∈ U from hz' y hy ▸ hu)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [haU, p.persist r hq hz (isOpen_interior.mem_nhds hu)] with w hw hex
  obtain ⟨x, hx, hs⟩ := hex
  have hid (y) (hy : p.Solves w y) : g w = y := by
    have hy' : g (p.Q y) = y := (show U ⊆ {z | g (p.Q z) = z} from interior_subset) (hw y hy)
    rwa [p.value hy] at hy'
  exact ⟨x, hs, fun y hy => (hid y hy).symm.trans (hid x hs)⟩

lemma multiple_near (r : p.Regular T) (hq : q ∈ T) (h : q ∉ p.single) :
    q ∈ interior p.singleᶜ := by
  apply mem_interior_iff_mem_nhds.mpr
  by_cases he : ∃ z, p.Solves q z
  · obtain ⟨z, hz⟩ := he
    have he' : ∃ y, p.Solves q y ∧ y ≠ z := by
      by_contra! hn
      exact h ⟨z, hz, hn⟩
    obtain ⟨y, hy, hne⟩ := he'
    obtain ⟨U, V, hU, hV, hu, hv, hd⟩ := t2_separation hne
    filter_upwards [p.persist r hq hy (hU.mem_nhds hu),
      p.persist r hq hz (hV.mem_nhds hv)] with w hx ht
    obtain ⟨x, hxU, hx'⟩ := hx
    obtain ⟨t, htV, ht'⟩ := ht
    intro hw
    exact disjoint_iff_forall_ne.mp hd hxU htV (ExistsUnique.unique hw hx' ht')
  · filter_upwards [p.confine (q := q) isOpen_empty (fun z hz => (he ⟨z, hz⟩).elim)] with w hw
    rintro ⟨z, hz, _⟩
    exact hw z hz

theorem unique (r : p.Regular T) (hT : IsPreconnected T)
    (hseed : ∃ q ∈ T, ∃! z, p.Solves q z) : ∀ q ∈ T, ∃! z, p.Solves q z := by
  have hd : Disjoint (interior p.single) (interior p.singleᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  have hc : T ⊆ interior p.single ∪ interior p.singleᶜ := by
    intro q hq
    by_cases h : q ∈ p.single
    · exact Or.inl (p.single_near r hq h)
    · exact Or.inr (p.multiple_near r hq h)
  obtain ⟨q, hq, he⟩ := hseed
  have hs := hT.subset_left_of_subset_union isOpen_interior isOpen_interior hd hc
    ⟨q, hq, p.single_near r hq he⟩
  exact fun _ hw => (show T ⊆ p.single from hs.trans interior_subset) hw

/-- One regular solution over one point of the target (and no other
solutions there) suffices for a holomorphic inverse on the whole target. -/
theorem branch (r : p.Regular T) (hT : IsPreconnected T) (ho : IsOpen T)
    (hseed : ∃ q ∈ T, ∃! z, p.Solves q z) :
    ∃ X : ℂ → ℂ, AnalyticOnNhd ℂ X T ∧
      ∀ q ∈ T, p.Solves q (X q) ∧ (∀ z, p.Solves q z → z = X q) := by
  classical
  have hu := p.unique r hT hseed
  have hex : ∀ q ∈ T, ∃ z, p.Solves q z ∧ ∀ y, p.Solves q y → y = z := hu
  choose! X hX using hex
  refine ⟨X, DifferentiableOn.analyticOnNhd ?_ ho, hX⟩
  intro q hq
  have he := (hX q hq).1
  obtain ⟨hi, ha, hn⟩ := r q hq _ he
  have hlocal : ∀ᶠ z in 𝓝 (X q), X (p.Q z) = z := by
    have ht := ha.continuousAt.eventually (ho.eventually_mem (show p.Q (X q) ∈ T by
      rw [p.value he]; exact hq))
    filter_upwards [p.near he hi, ht] with z hz hz'
    exact ((hX _ hz').2 _ hz).symm
  have hd := ha.hasStrictDerivAt.to_local_left_inverse hn hlocal
  rw [p.value he] at hd
  exact hd.hasDerivAt.differentiableAt.differentiableWithinAt

/-- Compactness also proves convergence at a boundary point with only
one possible preimage, without requiring a nonzero derivative there. -/
theorem approaches_endpoint {X : ℂ → ℂ} {l : Filter ℂ} {a : ℂ} (ht : Tendsto id l (𝓝 q))
    (hX : ∀ᶠ w in l, p.Solves w (X w)) (h : ∀ z, p.Solves q z → z = a) :
    Tendsto X l (𝓝 a) := by
  apply tendsto_def.mpr
  intro S hS
  have he := p.confine (q := q) (U := interior S) isOpen_interior
    (fun z hz => show z ∈ interior S from (h z hz).symm ▸ mem_interior_iff_mem_nhds.mpr hS)
  filter_upwards [ht.eventually he, hX] with w hw hwX
  exact (show interior S ⊆ S from interior_subset) (hw _ hwX)

/-- The remaining local inputs for the bounds are geometric (which point
maps to the endpoint) and differential (the contact has order two or three). -/
theorem estimates {X : ℂ → ℂ} {l : Filter ℂ} {a : ℂ}
    (ho : IsOpen T) (hX : AnalyticOnNhd ℂ X T)
    (hs : ∀ w ∈ T, p.Solves w (X w))
    (hl : Tendsto id l (𝓝[≠] (p.Q a))) (hT : ∀ᶠ w in l, w ∈ T)
    (hu : ∀ z, p.Solves (p.Q a) z → z = a)
    (ha : AnalyticAt ℂ p.Q a) (hc : deriv p.Q a = 0)
    (hh : iteratedDeriv 2 p.Q a ≠ 0 ∨ iteratedDeriv 3 p.Q a ≠ 0) :
    (fun q => X q - a) =O[l] (fun q => ‖q - p.Q a‖ ^ ((1 : ℝ) / 3)) ∧
    deriv X =O[l] (fun q => ‖q - p.Q a‖ ^ ((-2 : ℝ) / 3)) := by
  apply Endpoint.estimates _ hl ha hc hh
  refine ⟨p.approaches_endpoint (hl.mono_right nhdsWithin_le_nhds)
    (hT.mono hs) hu, ?_⟩
  filter_upwards [hT] with w hw
  refine ⟨(hX w hw).differentiableAt, ?_⟩
  filter_upwards [ho.mem_nhds hw] with z hz
  exact p.value (hs z hz)

end QuotientOn
end Krzyz
end
end

end SourceInverse

/- Original module Krzyz.Pole. -/
section SourcePole

/-!
# The inverse at infinity

When D(z) = z − u, the branch approaching the single pole satisfies
q² X'(q) → −F(u). This is stronger than the decay needed for the
distant translates in §3.
-/

open Filter Topology Set Bornology Asymptotics
section
noncomputable section
namespace Krzyz.QuotientOn

variable (p : QuotientOn) {X : ℂ → ℂ} {u : ℂ}

def reciprocal : QuotientOn where
  K := p.K
  compact := p.compact
  F := p.D
  D := p.F
  num := p.den
  den := p.num
  coprime := fun z hz hF hD => p.coprime z hz hD hF

lemma reciprocal_value (z : ℂ) : p.reciprocal.Q z = (p.Q z)⁻¹ := by
  simp [Q, reciprocal]

theorem tends_to_pole (hd : ∀ z, p.D z = z - u)
    (hs : ∀ᶠ q in cobounded ℂ, p.Solves q (X q)) :
    Tendsto X (cobounded ℂ) (𝓝 u) := by
  have he {z : ℂ} (hz : p.reciprocal.Solves 0 z) : z = u := by
    have he' : p.D z = 0 * p.F z := hz.2
    rwa [hd, zero_mul, sub_eq_zero] at he'
  apply tendsto_def.mpr
  intro S hS
  have hu := p.reciprocal.confine (q := 0) (U := interior S) isOpen_interior
    (fun z hz => show z ∈ interior S from (he hz).symm ▸ mem_interior_iff_mem_nhds.mpr hS)
  filter_upwards [tendsto_inv₀_cobounded.eventually hu, hs, eventually_ne_cobounded (0 : ℂ)]
    with q hq hsol hn
  have hx : p.reciprocal.Solves q⁻¹ (X q) := by
    refine ⟨hsol.1, ?_⟩
    change p.D (X q) = q⁻¹ * p.F (X q)
    rw [hsol.2, inv_mul_cancel_left₀ hn]
  exact (show interior S ⊆ S from interior_subset) (hq _ hx)

theorem scaled_derivative (hu : u ∈ p.K) (hd : ∀ z, p.D z = z - u)
    (hf : AnalyticAt ℂ p.F u)
    (hs : ∀ᶠ q in cobounded ℂ, p.Solves q (X q))
    (ha : ∀ᶠ q in cobounded ℂ,
      DifferentiableAt ℂ X q ∧ p.Q ∘ X =ᶠ[𝓝 q] id) :
    Tendsto (fun q => q ^ 2 * deriv X q) (cobounded ℂ) (𝓝 (-p.F u)) := by
  have hn := p.coprime u hu (by rw [hd, sub_self])
  have hx := p.tends_to_pole hd hs
  have hr : p.reciprocal.Q = (fun z => (z - u) / p.F z) := by
    funext z
    exact congrArg (· / p.F z) (hd z)
  have hg : AnalyticAt ℂ p.reciprocal.Q u := by
    rw [hr]
    exact (analyticAt_id.sub analyticAt_const).div hf hn
  have hval : deriv p.reciprocal.Q u = (p.F u)⁻¹ := by
    rw [hr, (((hasDerivAt_id' u).sub_const u).fun_div hf.differentiableAt.hasDerivAt hn).deriv]
    simp only [sub_self, zero_mul, sub_zero, one_mul]
    field_simp
  have hlim := ((hg.deriv.continuousAt.tendsto.comp hx).inv₀
    (hval.symm ▸ inv_ne_zero hn)).neg
  rw [hval, inv_inv] at hlim
  apply hlim.congr'
  filter_upwards [ha, eventually_ne_cobounded (0 : ℂ),
    hx.eventually hg.eventually_analyticAt] with q hq hqn hag
  have he : (fun t : ℂ => t⁻¹) =ᶠ[𝓝 q] p.reciprocal.Q ∘ X := by
    filter_upwards [hq.2] with w hw
    exact (congrArg Inv.inv hw.symm).trans (p.reciprocal_value _).symm
  have e : deriv p.reciprocal.Q (X q) * deriv X q = -(q ^ 2)⁻¹ :=
    ((hag.differentiableAt.hasDerivAt.comp q hq.1.hasDerivAt).congr_of_eventuallyEq he).unique
      (hasDerivAt_inv hqn)
  have hneq : deriv p.reciprocal.Q (X q) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at e
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hqn)) e.symm
  change -(deriv p.reciprocal.Q (X q))⁻¹ = q ^ 2 * deriv X q
  apply mul_left_cancel₀ hneq
  rw [mul_neg, mul_inv_cancel₀ hneq, mul_left_comm, e, mul_neg,
    mul_inv_cancel₀ (pow_ne_zero 2 hqn)]

theorem derivative_decay (hu : u ∈ p.K) (hd : ∀ z, p.D z = z - u)
    (hf : AnalyticAt ℂ p.F u)
    (hs : ∀ᶠ q in cobounded ℂ, p.Solves q (X q))
    (ha : ∀ᶠ q in cobounded ℂ,
      DifferentiableAt ℂ X q ∧ p.Q ∘ X =ᶠ[𝓝 q] id) :
    deriv X =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) := by
  have h := p.scaled_derivative hu hd hf hs ha
  apply IsBigO.of_bound (‖-p.F u‖ + 1)
  filter_upwards [eventually_ne_cobounded (0 : ℂ),
    h.norm.eventually (gt_mem_nhds (show ‖-p.F u‖ < ‖-p.F u‖ + 1 by linarith))] with q hq he
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr hq) 2), mul_comm]
  rw [norm_mul, norm_pow] at he
  exact he.le

end Krzyz.QuotientOn
end
end

end SourcePole

/- Original module Krzyz.Slit. -/
section SourceSlit

/-!
# A single pole over the complement of a real segment

Use the two decreasing real arcs to locate a fiber with just one point.
Compact continuation then provides the holomorphic branch on the entire
slit plane. The geometric assumptions are isolated in Geometry.
-/

open Set Filter Topology Bornology Asymptotics
section
noncomputable section
namespace Krzyz.Slit

def bypass (U : Set ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ z.re ∈ U}

private lemma bypass_connected {U : Set ℝ} (hc : Convex ℝ U) (hu : U.Nonempty) :
    IsPreconnected (bypass U) := by
  obtain ⟨x, hx⟩ := hu
  have hstar : StarConvex ℝ (x : ℂ) (bypass U) := by
    intro y hy a b ha hb hab
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      simpa [ha1, hb0, bypass] using hx
    rcases hy with hy|hy
    · left
      simp [hb0, hy]
    · right
      simpa only [Complex.add_re, Complex.smul_re, Complex.ofReal_re] using hc hx hy ha hb hab
  exact (hstar.isPathConnected (Or.inr hx)).isConnected.isPreconnected

/-- All nonreal points and the real points outside [l,r]. -/
def target (l r : ℝ) : Set ℂ := bypass (Iio l) ∪ bypass (Ioi r)

lemma mem_target {z : ℂ} {l r : ℝ} :
    z ∈ target l r ↔ z.im ≠ 0 ∨ z.re < l ∨ r < z.re := by
  simp only [target, bypass, mem_union, mem_ofPred, mem_Iio, mem_Ioi]
  tauto

lemma connected (l r : ℝ) : IsPreconnected (target l r) := by
  apply IsPreconnected.union' _ (bypass_connected (convex_Iio l) nonempty_Iio)
    (bypass_connected (convex_Ioi r) nonempty_Ioi)
  exact ⟨Complex.I, Or.inl (by simp), Or.inl (by simp)⟩

lemma isOpen (l r : ℝ) : IsOpen (target l r) := by
  have h := isOpen_ne_fun Complex.continuous_im (continuous_const (y := (0 : ℝ)))
  exact (h.union (isOpen_lt Complex.continuous_re continuous_const)).union
    (h.union (isOpen_lt continuous_const Complex.continuous_re))

/-- Here [a,b] is the real trace of the compact region, u the pole,
and [l,r] the slit. The real-fiber hypothesis says a nonreal point of
the compact set can only map to the real line in the *open* slit.
Regularity excludes critical points and boundary fibers off the slit. -/
structure Geometry (p : QuotientOn) (a u b l r : ℝ) : Prop where
  left : a < u
  right : u < b
  order : l < r
  atLeft : p.Q a = (l : ℂ)
  atRight : p.Q b = (r : ℂ)
  pole : p.D u = 0
  trace : ∀ x ∈ Icc a b, x ≠ u → (x : ℂ) ∈ p.K ∧ p.D x ≠ 0 ∧ (p.Q x).im = 0
  realFiber : ∀ z ∈ p.K, p.D z ≠ 0 → (p.Q z).im = 0 → (p.Q z).re ∉ Ioo l r →
    ∃ x ∈ Icc a b, z = (x : ℂ)
  downLeft : StrictAntiOn (fun x : ℝ => (p.Q x).re) (Ico a u)
  downRight : StrictAntiOn (fun x : ℝ => (p.Q x).re) (Ioc u b)
  regular : p.Regular (target l r)

namespace Geometry
variable {p : QuotientOn} {a u b l r : ℝ} (g : Geometry p a u b l r)

include g

lemma real_unique {q z w : ℂ} (hi : q.im = 0) (hout : q.re ∉ Ioo l r)
    (hz : p.Solves q z) (hw : p.Solves q w) : z = w := by
  have locate {t : ℂ} (ht : p.Solves q t) :
      ∃ x : ℝ, t = (x : ℂ) ∧ ((x ∈ Ico a u ∧ q.re ≤ l) ∨ (x ∈ Ioc u b ∧ r ≤ q.re)) := by
    have hv := p.value ht
    obtain ⟨x, hx, rfl⟩ := g.realFiber t ht.1 (p.den_ne ht)
      (by rwa [hv]) (by rwa [hv])
    refine ⟨x, rfl, ?_⟩
    have hne : x ≠ u := fun he => p.den_ne ht (he.symm ▸ g.pole)
    rcases lt_or_gt_of_ne hne with h|h
    · have hm := g.downLeft.antitoneOn ⟨le_rfl, g.left⟩ ⟨hx.1, h⟩ hx.1
      exact Or.inl ⟨⟨hx.1, h⟩, by simpa only [hv, g.atLeft, Complex.ofReal_re] using hm⟩
    · have hm := g.downRight.antitoneOn ⟨h, hx.2⟩ ⟨g.right, le_rfl⟩ hx.2
      exact Or.inr ⟨⟨h, hx.2⟩, by simpa only [hv, g.atRight, Complex.ofReal_re] using hm⟩
  obtain ⟨x, rfl, hx⟩ := locate hz
  obtain ⟨y, rfl, hy⟩ := locate hw
  have he := congrArg Complex.re ((p.value hz).trans (p.value hw).symm)
  apply congrArg Complex.ofReal
  rcases hx with ⟨hx, hx'⟩|⟨hx, hx'⟩ <;> rcases hy with ⟨hy, hy'⟩|⟨hy, hy'⟩
  · exact g.downLeft.injOn hx hy he
  · linarith [g.order]
  · linarith [g.order]
  · exact g.downRight.injOn hx hy he

lemma seed : ∃ q ∈ target l r, ∃! z, p.Solves q z := by
  obtain ⟨x, hax, hxu⟩ := exists_between g.left
  obtain ⟨hx, hd, hi⟩ := g.trace x ⟨hax.le, (hxu.trans g.right).le⟩ hxu.ne
  have hm := g.downLeft ⟨le_rfl, g.left⟩ ⟨hax.le, hxu⟩ hax
  have hl : (p.Q x).re < l := by simpa only [g.atLeft, Complex.ofReal_re] using hm
  have hs : p.Solves (p.Q x) x := ⟨hx, (div_mul_cancel₀ _ hd).symm⟩
  exact ⟨p.Q x, mem_target.mpr (Or.inr (Or.inl hl)), x, hs,
    fun _ h => g.real_unique hi (fun hc => hl.not_ge hc.1.le) h hs⟩

theorem branch : ∃ X : ℂ → ℂ, AnalyticOnNhd ℂ X (target l r) ∧
    ∀ q ∈ target l r, p.Solves q (X q) ∧ (∀ z, p.Solves q z → z = X q) :=
  p.branch g.regular (connected l r) (isOpen l r) g.seed

lemma endpoint {x : ℝ} (hx : x ∈ ({a,b} : Set ℝ)) :
    (p.Q x ∉ target l r) ∧ ∀ z, p.Solves (p.Q x) z → z = (x : ℂ) := by
  have hb : x ∈ Icc a b ∧ x ≠ u ∧ ((p.Q x).re = l ∨ (p.Q x).re = r) := by
    have hab := g.left.trans g.right
    rcases hx with rfl|hx
    · exact ⟨⟨le_rfl, hab.le⟩, g.left.ne, Or.inl (by rw [g.atLeft, Complex.ofReal_re])⟩
    · obtain rfl : x = b := hx
      exact ⟨⟨hab.le, le_rfl⟩, g.right.ne', Or.inr (by rw [g.atRight, Complex.ofReal_re])⟩
  obtain ⟨hk, hd, him⟩ := g.trace x hb.1 hb.2.1
  have ho : (p.Q x).re ∉ Ioo l r := by
    intro h
    exact hb.2.2.elim (fun he => h.1.ne' he) (fun he => h.2.ne he)
  constructor
  · rw [mem_target]
    simp only [him, ne_eq, not_true_eq_false, false_or, not_or, not_lt]
    rcases hb.2.2 with h|h <;> rw [h] <;> constructor <;> linarith [g.order]
  · exact fun _ hz => g.real_unique him ho hz ⟨hk, (div_mul_cancel₀ _ hd).symm⟩

omit g in
lemma outside_compact (l r : ℝ) : ∀ᶠ q in cobounded ℂ, q ∈ target l r := by
  filter_upwards [tendsto_norm_cobounded_atTop.eventually
    (eventually_gt_atTop (|l| + |r|))] with q hq
  rw [mem_target]
  by_contra! hn
  have h := Complex.norm_le_abs_re_add_abs_im q
  rw [hn.1, abs_zero, add_zero] at h
  have hb : |q.re| ≤ |l| + |r| := by
    rw [abs_le]
    constructor <;> linarith [hn.2.1, hn.2.2, le_abs_self r, neg_le_abs l, abs_nonneg l,
      abs_nonneg r]
  exact hq.not_ge (h.trans hb)

omit g in
def Contact (p : QuotientOn) (x : ℝ) : Prop :=
  AnalyticAt ℂ p.Q x ∧ deriv p.Q x = 0 ∧
    (iteratedDeriv 2 p.Q x ≠ 0 ∨ iteratedDeriv 3 p.Q x ≠ 0)

/-- Local estimates along every approach to an endpoint in the slit plane. -/
theorem bounds {X : ℂ → ℂ} (ha : AnalyticOnNhd ℂ X (target l r))
    (hs : ∀ q ∈ target l r, p.Solves q (X q))
    {x : ℝ} (hx : x ∈ ({a,b} : Set ℝ)) (hc : Contact p x) :
    (fun q => X q - x) =O[𝓝[target l r] (p.Q x)]
      (fun q => ‖q - p.Q x‖ ^ ((1 : ℝ) / 3)) ∧
    deriv X =O[𝓝[target l r] (p.Q x)] (fun q => ‖q - p.Q x‖ ^ ((-2 : ℝ) / 3)) := by
  have hsub : target l r ⊆ {p.Q x}ᶜ := fun q hq (he : q = p.Q x) =>
    (g.endpoint hx).1 (he ▸ hq)
  have ht : Tendsto id (𝓝[target l r] (p.Q x)) (𝓝[≠] (p.Q x)) :=
    tendsto_id.mono_right (nhdsWithin_mono _ hsub)
  exact p.estimates (isOpen l r) ha hs ht self_mem_nhdsWithin
    (g.endpoint hx).2 hc.1 hc.2.1 hc.2.2

omit g in
/-- The far-field estimate for the whole branch, with no radial restriction. -/
theorem far_field {X : ℂ → ℂ} (ha : AnalyticOnNhd ℂ X (target l r))
    (hs : ∀ q ∈ target l r, p.Solves q (X q))
    (hu : (u : ℂ) ∈ p.K) (hd : ∀ z, p.D z = z - u) (hf : AnalyticAt ℂ p.F u) :
    Tendsto X (cobounded ℂ) (𝓝 (u : ℂ)) ∧
      deriv X =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) := by
  have he := (outside_compact l r).mono hs
  refine ⟨p.tends_to_pole hd he, p.derivative_decay hu hd hf he ?_⟩
  filter_upwards [outside_compact l r] with q hq
  refine ⟨(ha _ hq).differentiableAt, ?_⟩
  filter_upwards [(isOpen _ _).mem_nhds hq] with w hw
  exact p.value (hs _ hw)

end Geometry
end Krzyz.Slit
end
end

end SourceSlit

/- Original module Krzyz.Boundary. -/
section SourceBoundary

/-!
# Values of the slit inverse on the two parts of the real axis

Off the slit, uniqueness transfers reflection symmetry to the branch
and its derivative. Over the open slit, a local sign condition selects
the inverse from the lower arc when approaching from above.
-/

open Filter Topology Set ComplexConjugate
section
noncomputable section
namespace Krzyz.Slit

variable {p : QuotientOn} {l r : ℝ} {X : ℂ → ℂ}

/-- The root property produced by Geometry.branch. -/
def IsInverse (p : QuotientOn) (X : ℂ → ℂ) (l r : ℝ) : Prop :=
  ∀ q ∈ target l r, p.Solves q (X q) ∧ (∀ z, p.Solves q z → z = X q)

theorem real_outside (h : IsInverse p X l r)
    (hr : ∀ q z, p.Solves q z → p.Solves (conj q) (conj z))
    {t : ℝ} (ht : (t : ℂ) ∈ target l r) :
    (X t).im = 0 ∧ (deriv X t).im = 0 := by
  have he {w : ℂ} (hw : w ∈ target l r) : (conj ∘ X ∘ conj) w = X w := by
    have hc : conj w ∈ target l r := by simpa [mem_target] using hw
    exact (h w hw).2 _ (by simpa using hr _ _ (h _ hc).1)
  have heq : (conj ∘ X ∘ conj) =ᶠ[𝓝 (t : ℂ)] X :=
    eventuallyEq_of_mem ((isOpen l r).mem_nhds ht) fun _ hb => he hb
  constructor
  · simpa [Complex.conj_eq_iff_im] using he ht
  · have hd := heq.deriv_eq
    rw [deriv_conj_conj] at hd
    simpa [Complex.conj_eq_iff_im] using hd

def upper : Set ℂ := {w | 0 < w.im}

lemma upper_open : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

/-- At a simple preimage z on the lower boundary arc, points sufficiently
close to z with Im Q positive lie inside the region and away from the pole.
The inverse on the upper side of the slit is therefore this local branch. -/
theorem upper_value (h : IsInverse p X l r) {z : ℂ}
    (ha : AnalyticAt ℂ p.Q z) (hn : deriv p.Q z ≠ 0)
    (hside : ∀ᶠ y in 𝓝 z, 0 < (p.Q y).im → y ∈ p.K ∧ p.D y ≠ 0) :
    Tendsto X (𝓝[upper] (p.Q z)) (𝓝 z) ∧
    Tendsto (deriv X) (𝓝[upper] (p.Q z)) (𝓝 (deriv p.Q z)⁻¹) := by
  let g := ha.hasStrictDerivAt.localInverse p.Q (deriv p.Q z) z hn
  have hg : AnalyticAt ℂ g (p.Q z) := ha.analyticAt_localInverse hn
  have hval : g (p.Q z) = z := ha.hasStrictDerivAt.eventually_left_inverse hn |>.self_of_nhds
  have hder : deriv g (p.Q z) = (deriv p.Q z)⁻¹ :=
    (ha.hasStrictDerivAt.to_localInverse hn).hasDerivAt.deriv
  have ht : Tendsto g (𝓝 (p.Q z)) (𝓝 z) := by
    simpa only [hval] using hg.continuousAt.tendsto
  have he : ∀ᶠ w in 𝓝 (p.Q z), w ∈ upper → g w = X w := by
    filter_upwards [ht.eventually hside, ha.hasStrictDerivAt.eventually_right_inverse hn]
      with w hw hr
    intro hu
    have eq : p.Q (g w) = w := hr
    have hpos : 0 < (p.Q (g w)).im := by rw [eq]; exact hu
    obtain ⟨hk, hD⟩ := hw hpos
    exact (h w (mem_target.mpr (Or.inl (ne_of_gt hu)))).2 _
      ⟨hk, (div_eq_iff hD).mp eq⟩
  have heq : ∀ᶠ w in 𝓝[upper] (p.Q z), g =ᶠ[𝓝 w] X := by
    filter_upwards [self_mem_nhdsWithin, he.eventually_nhds.filter_mono nhdsWithin_le_nhds]
      with w hw hnear
    filter_upwards [hnear, upper_open.mem_nhds hw] with v hv hv'
    exact hv hv'
  have hd := hg.deriv.continuousAt.tendsto
  rw [hder] at hd
  exact ⟨(ht.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun _ h => h.eq_of_nhds),
    (hd.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun _ h => h.deriv_eq)⟩

/-- Equation (2) on the open slit. Y is the continuation of the primary
inverse through t. Here X denotes the separate branch on the slit plane. -/
theorem conjugate_trace (h : IsInverse p X l r) {t : ℝ} {Y : ℂ → ℂ}
    (hsym : ∀ w, p.Q (conj w) = conj (p.Q w))
    (hY : DifferentiableAt ℂ Y t) (hi : p.Q ∘ Y =ᶠ[𝓝 (t : ℂ)] id)
    (ha : AnalyticAt ℂ p.Q (conj (Y t)))
    (hside : ∀ᶠ y in 𝓝 (conj (Y t)), 0 < (p.Q y).im → y ∈ p.K ∧ p.D y ≠ 0) :
    Tendsto X (𝓝[upper] (t : ℂ)) (𝓝 (conj (Y t))) ∧
    Tendsto (deriv X) (𝓝[upper] (t : ℂ)) (𝓝 (conj (deriv Y t))) := by
  let G := conj ∘ Y ∘ conj
  have hg : HasDerivAt G (conj (deriv Y t)) (t : ℂ) := by
    simpa only [Complex.conj_ofReal] using hY.hasDerivAt.conj_conj
  have he : G t = conj (Y t) := by simp [G]
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 (t : ℂ)) (𝓝 (t : ℂ)) := by
    simpa using (continuous_star.continuousAt (x := (t : ℂ))).tendsto
  have hlocal : id =ᶠ[𝓝 (t : ℂ)] p.Q ∘ G := by
    filter_upwards [hc.eventually hi] with z hz
    change z = p.Q (conj (Y (conj z)))
    rw [hsym, show p.Q (Y (conj z)) = conj z from hz, starRingEnd_self_apply]
  have hq : p.Q (conj (Y t)) = (t : ℂ) := he ▸ hlocal.eq_of_nhds.symm
  have ha' : AnalyticAt ℂ p.Q (G t) := by rw [he]; exact ha
  have hd := ((ha'.differentiableAt.hasDerivAt.comp _ hg).congr_of_eventuallyEq
    hlocal).unique (hasDerivAt_id _)
  rw [he] at hd
  have hn := left_ne_zero_of_mul (hd.trans_ne one_ne_zero)
  have hc' := upper_value h ha hn hside
  rwa [hq, inv_eq_of_mul_eq_one_right hd] at hc'

end Krzyz.Slit
end
end

end SourceBoundary

/- Original module Krzyz.HalfPlane. -/
section SourceHalfPlane

/-!
# A maximum principle on the primary half-plane

Phragmén–Lindelöf applied to exp(-iB) gives the weak bound in §7.
At a boundary point where Im B has an even analytic continuation, a
global maximum forces Im B to be constant on the entire real line.
-/

open Set Filter Topology Complex Asymptotics Bornology ComplexConjugate
section
noncomputable section
namespace Krzyz.HalfPlane
open Krzyz.Slit (upper upper_open)

variable {B : ℂ → ℂ} {m : ℝ}

private def E (z : ℂ) := exp (-I * z)

private lemma enorm (z : ℂ) : ‖E z‖ = Real.exp z.im := by
  simp [E, norm_exp]

private lemma ediff : Differentiable ℂ E := by unfold E; fun_prop

lemma real_mem (x : ℝ) : (x : ℂ) ∈ closure upper := by
  rw [upper, closure_setOfPred_lt_im]
  exact le_of_eq (ofReal_im x).symm

/-- For a continuous boundary extension it suffices to know any uniform
upper bound for the imaginary part in the open half-plane. -/
theorem weak (hb : DiffContOnCl ℂ B upper)
    (hbound : ∃ C, ∀ z ∈ upper, (B z).im ≤ C)
    (hline : ∀ x : ℝ, (B x).im ≤ m) {z : ℂ} (hz : 0 ≤ z.im) : (B z).im ≤ m := by
  obtain ⟨C, hc⟩ := hbound
  let F (w : ℂ) := E (B (I * w))
  have hn (w : ℂ) (hw : 0 < w.re) : ‖F w‖ ≤ Real.exp C := by
    unfold F
    rw [enorm, Real.exp_le_exp]
    exact hc _ (by change 0 < (I * w).im; rwa [I_mul_im])
  have hd : DiffContOnCl ℂ F {w | 0 < w.re} := by
    have hd' : DiffContOnCl ℂ (fun w => B (I * w)) {w : ℂ | 0 < w.re} :=
      hb.comp (differentiable_id.const_mul I).diffContOnCl (by
        intro w hw
        change 0 < (I * w).im
        rwa [I_mul_im])
    exact ediff.diffContOnCl.comp hd' (mapsTo_univ _ _)
  have h : ‖F (-I * z)‖ ≤ Real.exp m := by
    apply PhragmenLindelof.right_half_plane_of_bounded_on_real hd
    · refine ⟨0, by norm_num, 0, isBigO_iff.mpr ⟨Real.exp C, ?_⟩⟩
      filter_upwards [Filter.eventually_inf_principal.mpr (Eventually.of_forall
        fun (w : ℂ) (h : w ∈ {w : ℂ | 0 < w.re}) => hn w h)] with w hw
      simpa using hw
    · refine ⟨Real.exp C, eventually_map.mpr ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact hn _ (by rwa [ofReal_re])
    · intro x
      unfold F
      rw [enorm, Real.exp_le_exp, mul_comm _ I, ← mul_assoc, I_mul_I, neg_one_mul]
      simpa using hline (-x)
    · simpa using hz
  unfold F at h
  rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, enorm, Real.exp_le_exp] at h
  exact h

/-- Local reflection of the boundary values. The function H is defined
on both sides and agrees with B only on the closed upper side. -/
def EvenExtension (B : ℂ → ℂ) (x : ℝ) : Prop :=
  ∃ H : ℂ → ℂ, AnalyticAt ℂ H x ∧ (∀ z, (H (conj z)).im = (H z).im) ∧
    ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → B z = H z

/-- At a maximum on the reflected arc, the imaginary part must agree
with the maximum even on the rest of the boundary. -/
theorem strong (hb : DiffContOnCl ℂ B upper)
    (hbound : ∃ C, ∀ z ∈ upper, (B z).im ≤ C)
    {x : ℝ} (hmax : ∀ y : ℝ, (B y).im ≤ (B x).im) (he : EvenExtension B x)
    (y : ℝ) : (B y).im = (B x).im := by
  obtain ⟨H, ha, hs, hloc⟩ := he
  have hx : B x = H x := hloc.self_of_nhds (by simp)
  have hconj : Tendsto (conj : ℂ → ℂ) (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := by
    simpa using (continuous_star.continuousAt (x := (x : ℂ))).tendsto
  have hm : IsLocalMax (norm ∘ (E ∘ H)) (x : ℂ) := by
    filter_upwards [hloc, hconj.eventually hloc] with z hz hz'
    change ‖E (H z)‖ ≤ ‖E (H x)‖
    rw [enorm, enorm, Real.exp_le_exp, ← hx]
    by_cases hi : 0 ≤ z.im
    · rw [← hz hi]
      exact weak hb hbound hmax hi
    have hi' : 0 ≤ (conj z).im := by simp; linarith
    rw [← hs z, ← hz' hi']
    exact weak hb hbound hmax hi'
  have hc := eventually_eq_of_isLocalMax_norm (ha.eventually_analyticAt.mono
    fun z hz => (ediff _).comp z hz.differentiableAt) hm
  have hl : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ upper → E (B z) = E (B x) := by
    filter_upwards [hc, hloc] with z hz heq
    intro hi
    rw [heq (show 0 < z.im from hi).le, hx]
    exact hz
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.mp (real_mem x) _ hl.eventually_nhds
  have heq : E ∘ B =ᶠ[𝓝 z] (fun _ => E (B x)) := by
    filter_upwards [hz, upper_open.mem_nhds hz'] with w hw hw' using hw hw'
  have hD : DiffContOnCl ℂ (E ∘ B) upper := ediff.diffContOnCl.comp hb (mapsTo_univ _ _)
  have hall := (hD.differentiableOn.analyticOnNhd upper_open).eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) (convex_halfSpace_im_gt 0).isPreconnected hz' heq
  have hmap : MapsTo (E ∘ B) upper {E (B x)} := fun _ h => hall h
  have hcl := hmap.closure_of_continuousOn hD.continuousOn (real_mem y)
  rw [closure_singleton, mem_singleton_iff] at hcl
  have hn := congrArg norm hcl
  simpa only [Function.comp_apply, enorm, Real.exp_eq_exp] using hn

/-- A bounded holomorphic function with real boundary values is a real
constant. The bound is only needed on the imaginary part. -/
theorem real_constant (hb : DiffContOnCl ℂ B upper)
    (hbound : ∃ C, ∀ z ∈ upper, |(B z).im| ≤ C) (hline : ∀ y : ℝ, (B y).im = 0) :
    ∃ c : ℝ, ∀ z ∈ upper, B z = c := by
  obtain ⟨C, hc⟩ := hbound
  have him (z : ℂ) (hz : z ∈ upper) : (B z).im = 0 := by
    have hi : 0 ≤ z.im := (show 0 < z.im from hz).le
    apply le_antisymm (weak hb ⟨C, fun w hw => (le_abs_self _).trans (hc w hw)⟩
      (fun x => (hline x).le) hi)
    have hneg : ∀ w ∈ upper, ((-B) w).im ≤ C := by
      intro w hw
      simpa using (neg_le_abs _).trans (hc w hw)
    simpa using weak hb.neg ⟨C, hneg⟩ (m := 0) (fun y => by simp [hline y]) hi
  have hd : EqOn (deriv B) 0 upper := by
    intro z hz
    have hmax : IsLocalMax (norm ∘ (E ∘ B)) z := by
      filter_upwards [upper_open.mem_nhds hz] with w hw
      simp only [Function.comp_apply, enorm, him w hw, him z hz, le_refl]
    have he : (fun _ => E (B z)) =ᶠ[𝓝 z] E ∘ B := by
      symm
      apply eventually_eq_of_isLocalMax_norm _ hmax
      filter_upwards [upper_open.mem_nhds hz] with w hw using (ediff _).comp w
        (hb.differentiableOn.differentiableAt (upper_open.mem_nhds hw))
    have hdb := hb.differentiableOn.differentiableAt (upper_open.mem_nhds hz)
    have hd' := (hdb.hasDerivAt.const_mul (-I)).cexp
    have hv := (hd'.congr_of_eventuallyEq he).unique (hasDerivAt_const _ _)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left
      (exp_ne_zero _))).resolve_left (neg_ne_zero.mpr I_ne_zero)
  obtain ⟨c, h⟩ := upper_open.exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hb.differentiableOn hd
  have hi : I ∈ upper := by simp [upper]
  have hc0 : c.im = 0 := (congrArg im (h I hi)).symm.trans (him _ hi)
  exact ⟨c.re, fun w hw => (h w hw).trans (Complex.ext rfl (hc0.trans (ofReal_im c.re).symm))⟩

end Krzyz.HalfPlane
end
end

end SourceHalfPlane
