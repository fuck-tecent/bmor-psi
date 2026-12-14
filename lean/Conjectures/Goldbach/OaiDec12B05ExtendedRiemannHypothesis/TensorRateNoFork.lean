import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.LinearAlgebraSpectralBooks2
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorRateCopy
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.SchanuelTensorPriceMask

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Powers.lean -/
section

/- # Unbounded precision receipts

Away from number fields, the transaction argument gives
ordinary asymptotic comparison; indeed can descend this through
any field extension.

We keep the unbounded precision all the way through
TensorPrice/Mask's descent argument. Adapted from that file. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

open TensorClass Filter
open scoped Pointwise

variable {K F S : Type} [Field K] [Field F]

lemma res_scalar {X : Type} [Finite X] (L : Layout S X) (t : X → K) (c : K) :
    (Raw.of L t).obj.Res (Raw.of L (c • t)).obj := by
  apply Obj.res_obj.mpr
  change L.Res t L (c • t)
  rw [show c • t = t * (fun _ => c) by funext; simp [mul_comm]]
  exact Layout.res_mul _ (L.pure_const _)

namespace PowerComparison

-- Also compare duality argument in Tensor/Dual/Symmetric
lemma span {X I : Type} [Fintype X] [Fintype I] (w : I → X → K) (t : X → K)
    (h : ∀ f : X → K, (∀ i, ∑ x, f x * w i x = 0) → ∑ x, f x * t x = 0) :
    ∃ c : I → K, ∑ i, c i • w i = t := by
  apply (Submodule.mem_span_range_iff_exists_fun K).mp
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  have e (u : X → K) : φ u = ∑ x, φ (Pi.single x 1) * u x := by
    conv_lhs => rw [show u = ∑ x, u x • Pi.single x 1 by ext; simp [Pi.single_apply]]
    simp [mul_comm]
  rw [e]
  refine h _ (fun i => ?_)
  rw [← e]
  exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span (Set.mem_range_self i))

variable [Finite S] [Nonempty S] (σ : K →+* F) (nf : ¬ NumberField F)
include nf

lemma ticket {B : Set (Obj F S)}
    {c b : ℝ} {x y : Obj K S}
    (t : DualBound B c b (Obj.base σ x))
    (g : B ⊆ Obj.base σ '' {z | y.Res z}) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 ^ b ∧ tensorClass x ≤ m * tensorClass y := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨W,n,m,h⟩ := t _ r.lay (fun i => σ (r.val i)) rfl
  have lift (w : W) : ∃ u : r.X → K, y.Res (Raw.of r.lay u).obj ∧ ∀ i, σ (u i) = w.val i := by
    obtain ⟨z,hz,e⟩ := g (m _ w.2)
    obtain ⟨u,rfl,k⟩ := Raw.unbase σ _ _ z e.symm
    exact ⟨_,hz,k⟩
  choose u hu e using lift
  obtain ⟨d,hd⟩ := span u r.val (by
    intro f k
    apply σ.injective
    rw [map_zero,map_sum]
    simp_rw [map_mul]
    refine h (fun i => σ (f i)) (fun _ g => (nf g).elim) (fun w hw => ?_)
    simpa [map_sum,e] using congrArg σ (k ⟨w,hw⟩))
  refine ⟨W.card,n,?_⟩
  have hx : tensorClass r.obj ≤ ∑ _w : W, tensorClass y :=
    (tensorClass_le_sum r.lay r.val _).mpr ⟨_,hd.symm,fun w =>
      tensorClass_le.mpr ((hu w).trans (res_scalar _ _ _))⟩
  simpa [nsmul_eq_mul] using hx

lemma powers {x y : Obj K S} (hy : y ≠ 0)
    (h : AsymptoticOrder {Obj.base σ x} {Obj.base σ y})
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, (m : ℝ) ≤ (2 ^ ε) ^ n ∧ (tensorClass x)^n ≤ m * (tensorClass y)^n := by
  rw [← show (Obj.base σ) '' {y} = _ from Set.image_singleton] at h
  obtain ⟨D,_,g,t⟩ := (h.buy (Set.mem_singleton _)).mask
    ((Live.singleton hy).base σ) (receives_base σ) 1 one_pos ε he
  filter_upwards [t] with n tn
  rw [one_mul,zero_add,← map_pow] at tn
  rw [← tensorClass_pow,← tensorClass_pow,← Real.rpow_mul_natCast (by positivity)]
  apply ticket σ nf tn
  refine (words_base σ g _).trans (Set.image_mono ?_)
  intro z hz
  obtain ⟨w,hw,hz⟩ := goods_of_word hz
  rw [Set.singleton_pow,Set.mem_singleton_iff] at hw
  exact hw ▸ hz

lemma compare (φ : Point K S) {x y : Obj K S} (hy : y ≠ 0)
    (h : AsymptoticOrder {Obj.base σ x} {Obj.base σ y}) :
    φ x ≤ φ y := by
  have le (ε : ℝ) (he : 0 < ε) : φ x ≤ 2 ^ ε * φ y := by
    obtain ⟨n,hn,m,hm,g⟩ := ((eventually_gt_atTop 0).and (powers σ nf hy h ε he)).exists
    apply le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg (by positivity) (φ.nonneg _))
    rw [mul_pow]
    have k := φ.monotone g
    rw [map_pow,map_mul,map_natCast,map_pow,Point.value_tensorClass,Point.value_tensorClass] at k
    exact k.trans (mul_le_mul_of_nonneg_right hm (pow_nonneg (φ.nonneg _) _))
  have cont : Continuous (fun ε : ℝ => (2:ℝ) ^ ε * φ y) := by fun_prop (disch := norm_num)
  simpa using ge_of_tendsto (cont.tendsto' (0:ℝ) _ rfl |>.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))) (eventually_nhdsWithin_of_forall le)

end PowerComparison

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/PriceImage.lean -/
section

/- # Extending ordinary points by compact price slices

The two-object separation criterion for the compact slice of prices
of width one. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K F E S : Type} [Field K] [Field F] [Field E]

lemma base_id (x : Obj K S) : Obj.base (RingHom.id K) x = x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl

lemma base_base (σ : K →+* F) (τ : F →+* E) (x : Obj K S) :
    Obj.base τ (Obj.base σ x) = Obj.base (τ.comp σ) x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl

lemma base_ne (σ : K →+* F) {x : Obj K S} (hx : x ≠ 0) : Obj.base σ x ≠ 0 :=
  mt (Obj.base_eq_zero σ x).mp hx

def Point.base (σ : K →+* F) (φ : Point F S) : Point K S :=
  ⟨fun x => φ (Obj.base σ x), {
    zero := by rw [map_zero,φ.2.zero]
    one := by rw [map_one,φ.2.one]
    nonneg := fun _ => φ.nonneg _
    res := fun h => φ.res (h.base σ)
    mul := fun _ _ => by rw [map_mul,Point.mul]
    direct := fun L t h => by
      change φ (Raw.of L (fun i => σ ((∑ j, t j) i))).obj = _
      rw [show (fun i => σ ((∑ j, t j) i)) = ∑ j, σ ∘ t j by ext; simp]
      exact φ.2.direct L _ (fun s j k x y hx hy => h s j k x y
        (by simpa using hx) (by simpa using hy))
  }⟩

lemma not_nf_real_card (f : ℝ → F) (hf : Function.Injective f) : ¬ NumberField F := by
  intro h
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  exact not_countable hf.countable

/- An infinite field which is not a number field. -/
lemma exists_big (K : Type) [Field K] :
    ∃ (F : Type) (_ : Field F) (_ : K →+* F), ¬ NumberField F ∧ Infinite F := by
  let F := FractionRing (MvPolynomial ℝ K)
  let f : ℝ → F := algebraMap (MvPolynomial ℝ K) F ∘ MvPolynomial.X
  have hf : Function.Injective f :=
    (IsFractionRing.injective _ _).comp MvPolynomial.X_injective
  exact ⟨F,_,algebraMap K F,not_nf_real_card f hf,Infinite.of_injective _ hf⟩

namespace Full

variable [Finite S]

/- For nonzero x,y, width-one prices suffice. -/
lemma exchange {x y : Obj K S} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ p : Price K S, p.width id = 1 → p.ρ x ≤ p.ρ y) :
    AsymptoticOrder {x} {y} := by
  apply AsymptoticOrder.of_prices _ _ (Set.finite_singleton x) (.singleton hx) (Set.finite_singleton y)
    (.singleton hy)
  intro p z' e
  obtain rfl : z' = x := e
  refine ⟨_,Set.mem_singleton _,?_⟩
  rcases (p.width_nonneg id).eq_or_lt with z | hw
  · rw [collapsed p z.symm,collapsed p z.symm]
  · have t := h _ (norm_width p hw)
    rw [Price.ρ_of _ hx,Price.ρ_of _ hy,
      Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)] at t
    rw [← norm_un p hw,← norm_un p hw y]
    exact mul_le_mul_of_nonneg_left t hw.le

lemma compact_prices : IsCompact {p : Price K S | p.width id = 1} := by
  refine (Price.compact (fun _ _ => 1)).of_isClosed_subset
    (isClosed_eq (Price.continuous_eval _) continuous_const) ?_
  exact fun p h a b => (p.d_width id a b).trans (le_of_eq h)

variable [Nonempty S]

lemma priced (σ : K →+* F) (φ : Point K S)
    (h : ∀ x y : Obj K S, x ≠ 0 → y ≠ 0 →
      AsymptoticOrder {Obj.base σ x} {Obj.base σ y} → φ x ≤ φ y) :
    ∃ p : Price F S, p.width id = 1 ∧ ∀ x, p.ρ (Obj.base σ x) = φ x := by
  let s := {p : Price F S | p.width id = 1}
  let : CompactSpace s := isCompact_iff_compactSpace.mp compact_prices
  let f (p : s) : Point K S := Point.base σ ⟨_, isPoint p.val p.prop⟩
  have cf : Continuous f := by
    apply Point.continuous_of
    intro x
    change Continuous (fun p : s => p.val.ρ (Obj.base σ x))
    by_cases z : Obj.base σ x = 0
    · simp [z]
      exact continuous_const
    simp_rw [Price.ρ_of _ z]
    exact continuous_const.rpow ((Price.continuous_eval _).comp continuous_subtype_val)
      fun _ => .inl (by norm_num)
  have hit : φ ∈ Set.range f := by
    refine LogApprox.detect φ _ (isCompact_range cf).isClosed ?_
    intro x y hx hy g
    exact h x y hx hy (exchange (base_ne σ hx) (base_ne σ hy)
      (fun p hp => g _ (Set.mem_range_self (⟨p,hp⟩ : s))))
  obtain ⟨p,rfl⟩ := hit
  exact ⟨_,p.prop,fun _ => rfl⟩

lemma priced_nf (σ : K →+* F) (nf : ¬ NumberField F) (φ : Point K S) :
    ∃ p : Price F S, p.width id = 1 ∧ ∀ x, p.ρ (Obj.base σ x) = φ x :=
  priced σ φ (fun _ _ _ hy => PowerComparison.compare σ nf φ hy)

lemma extension (σ : K →+* F) (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ φ : Point F S, ∀ x, φ (Obj.base σ x) = f x := by
  constructor
  · intro h
    obtain ⟨E,_,τ,nf,_⟩ := exists_big F
    obtain ⟨p,hp,hp'⟩ := priced_nf (τ.comp σ) nf (⟨f,h⟩ : Point K S)
    refine ⟨Point.base τ ⟨_, isPoint p hp⟩, fun x => ?_⟩
    change p.ρ (Obj.base τ _) = _
    rw [base_base]
    exact hp' x
  · rintro ⟨φ,hφ⟩
    rw [← funext hφ]
    exact (Point.base σ φ).prop

end Full

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/PriceLaws.lean -/
section

/- # Interfaces for rates

* `PriceCorrespondence` ordinary spectra identification. In particular
  outside number fields: the dual ticket formalism of TensorPrice gives
  exactly rates.
* `PriceHull` joint convexity & CAT hull on TensorPrice prices.
* `LabelCopyBound` copying on TensorPrice prices (infinite fields).
* `Recession` dilation limits on a flat.
* `RankLine` existence of the line for TensorPrice prices.

These don't depend on knowing existence of flat prices above dimension 1.
(This matters for one application.)

Also:

* `ProfileSpan` identifies with an earlier plane convention.
* `Planar` existence of floor price.

For more API on TensorPrice prices also try TensorPrice.Labels onwards. In
particular, if trying *not* to invoke existence of the plane, don't
use TensorPrice.Laws (which includes the plane);
e.g., TensorPrice.AsymptoticOrder.of_prices instead of Laws.compare. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

class PriceCorrespondence : Prop where
  rates {K S : Type} [Field K] (p : Price K S) : IsRates (p : Obj K S → ℝ)

  price {K S : Type} [Field K] (h : ¬ NumberField K) (p : Rates K S) :
    IsPrice (p : Obj K S → ℝ)

  lift {K F S : Type} [Field K] [Field F] (σ : K →+* F)
    (h : ¬ NumberField F) (p : Rates K S) :
    ∃ q : Price F S, ∀ x, q (Obj.base σ x) = p x

  base {K F S : Type} [Field K] [Field F] (σ : K →+* F) (p : Rates F S) :
    IsRates (fun x => p (Obj.base σ x))

  pull {K S T : Type} [Field K] (p : Rates K T) (f : S → T) :
    IsRates (fun x => p (Obj.map f x))

  direct {K S X I J : Type} [Field K] [Finite X] [Finite I] [Nonempty I] [Fintype J]
    (p : Price K S)
    (L : Layout S X) (t : J → X → K) (g : I → S)
    (supp : L.supp ⊆ Set.range g)
    (read : ∀ i, Reads L t (g i)) :
    SoftEq (p.width g) (p.ρ (Raw.of L (∑ j, t j)).obj) (fun j => p.ρ (Raw.of L (t j)).obj)

/- CAT(0) geometry. -/
class PriceHull : Prop where
  hull {K S : Type} [Field K] (p : Price K S) :
    ∃ (T : Type) (_ : MetricSpace T) (_ : CompleteSpace T)
      (_ : CAT.Space T) (q : Price K T) (f : S → T),
      q.d = dist ∧ q.pull f = p

  joint {K S T : Type} [Field K] (p : Price K T)
    (x : Obj K S) (f g h : S → T) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ i, p.d (f i) (h i) ≤ t * p.d (f i) (g i))
    (hg : ∀ i, p.d (h i) (g i) ≤ (1 - t) * p.d (f i) (g i)) :
    p (Obj.map h x) ≤ (1 - t) * p (Obj.map f x) + t * p (Obj.map g x)

/- Copy cost. -/
class LabelCopyBound : Prop where
  copy {K S X J A B : Type} [Field K] [Infinite K]
    [Finite X] [Fintype J] [Nonempty J] [Finite A] [Finite B] [Nonempty A]
    (p : Price K S)
    (L : Layout S X) (t : J → X → K) (a : A → S) (b : B → S)
    (read : ∀ i, Reads L t (a i)) :
    p (stamp L t b).obj ≤ p (Raw.of L (∑ j, t j)).obj +
      (p.width (Sum.elim a b) - p.width a) * bits J

open Filter Topology

/- Translation and dilation. -/
class Recession : Prop where
  translate {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Price K E) (hp : p.d = dist) (v : E) (x : Obj K E) :
    p (Obj.map (· + v) x) = p x
  ratio {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Price K E) (hp : p.d = dist) (x : Obj K E) :
    MonotoneOn (fun r : ℝ => p (Obj.map (r • ·) x) / r) (Set.Ioi 0)
  up {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Price K E) (hp : p.d = dist) :
    ∃ q : Price K E, q.d = dist ∧ ConeRates (q : Obj K E → ℝ) ∧
      (∀ x, p x ≤ q x) ∧
      ∀ x, Tendsto (fun r : ℝ => p (Obj.map (r • ·) x) / r) atTop (𝓝 (q x))
  down {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Price K E) (hp : p.d = dist) :
    ∃ q : Price K E, q.d = dist ∧ ConeRates (q : Obj K E → ℝ) ∧
      (∀ x, q x ≤ p x) ∧
      ∀ x, Tendsto (fun r : ℝ => p (Obj.map (r • ·) x) / r) (𝓝[>] 0) (𝓝 (q x))

class RankLine : Prop where
  line (K : Type) [Field K] : ∃ p : Price K ℝ, p.d = dist

/- Plane calibration. -/
class ProfileSpan : Prop where
  price (v : Flat.Profile) (hv : v.Tight) :
    ∃ p : Price ℂ Plane, p.d = dist ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ),
        p.ρ (Raw.of L t).obj = v.ρ L t
  profile (p : Price ℂ Plane) (hd : p.d = dist) :
    ∃ v : Flat.Profile, v.Tight ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ),
        p.ρ (Raw.of L t).obj = v.ρ L t

  restrict {K : Type} [Field K] (σ : K →+* ℂ)
    (v : Flat.Profile) (hv : v.Tight) (hc : PeriodRelations.Score.Conic v) :
    ∃ p, Exact p ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → K),
        p (Raw.of L t).obj = Real.log (v.ρ L (σ ∘ t))
  extend {K : Type} [Field K] (σ : K →+* ℂ)
    (p : Obj K Plane → ℝ) (h : Exact p) :
    ∃ v : Flat.Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → K),
        p (Raw.of L t).obj = Real.log (v.ρ L (σ ∘ t))

  nats {K : Type} [Field K] (p : Price K Plane)
    (h : p.d = dist) (hc : ConeRates (p : Obj K Plane → ℝ)) :
    Exact (fun x => p x * Real.log 2)

class Planar : Prop where
  plane (K : Type) [Field K] [NumberField K] : ∃ p : Price K Plane, FloorPrice p

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/BaseChange.lean -/
section

/- # From finite prices to all placements

In particular, for ordinary prices, we can work directly in the
TensorPrice API by first extending the field beyond number fields. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K F S T : Type} [Field K] [Field F]

/- A lift through a field extension. -/
def PriceLift (σ : K →+* F) (p : Obj K S → ℝ) (q : Price F S) : Prop :=
  ∀ x, q (Obj.base σ x) = p x

lemma PriceLift.d {σ : K →+* F} {p : Obj K S → ℝ} {q : Price F S} (h : PriceLift σ p q)
    (a b : S) :
    q.d a b = p (Raw.edge K a b (Fin 2)).obj := by
  rw [← h,← Raw.base_obj,Raw.base_edge]; rfl

lemma PriceLift.width {σ : K →+* F} {p : Obj K S → ℝ} {q : Price F S} (h : PriceLift σ p q)
    {I : Type} [Finite I] (f : I → S) :
    q.width f = p (Raw.label K f (Fin 2)).obj := by
  rw [← h,← Raw.base_obj,Raw.base_label]; rfl

/- Finite to global (adapted from `TensorPrice.extend_field`). -/
lemma lift_global (σ : K →+* F) (p : Obj K S → ℝ)
    (h : ∀ s : Finset S, ∃ q,
      PriceLift σ (fun x => p (Obj.map (Subtype.val : s → S) x)) q) :
    ∃ q, PriceLift σ p q := by
  let C (s : Finset S) : Set (Price F S) :=
    {q | ∀ x, x.supp ⊆ (s : Set S) → q (Obj.base σ x) = p x}
  have closed (s) : IsClosed (C s) := by
    simp only [C,Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      isClosed_eq (Price.continuous_eval _) continuous_const))
  have mono : Antitone C := fun _ _ g _ hq x hx => hq x (hx.trans g)
  let D (a b : S) := p (Raw.edge K a b (Fin 2)).obj
  have step (s : Finset S) (f : S → s)
      (e : Set.EqOn (Subtype.val ∘ f) id s) :
      ∃ q ∈ C s, ∀ a ∈ s, ∀ b ∈ s, q.d a b = D a b := by
    obtain ⟨v,hv⟩ := h s
    refine ⟨v.pull f, ?_, fun a ha b hb => ?_⟩
    · intro x hx
      rw [Price.pull_apply, Obj.map_base, hv]
      dsimp only
      rw [Obj.map_map,
        Obj.map_congr (e.mono hx), Obj.map_id]
    · rw [Price.d_pull, hv.d,← Raw.map_obj,Raw.map_edge]
      exact congrArg₂ D (e ha) (e hb)
  cases isEmpty_or_nonempty S
  · obtain ⟨q,hq,_⟩ := step ∅ isEmptyElim (fun x => isEmptyElim x)
    exact ⟨q,fun x => hq x (fun {a} => isEmptyElim a)⟩
  obtain ⟨q,_,hq⟩ := glue D C closed mono (by
    intro s _
    exact step s (fun a => if ha : a ∈ s then ⟨a,ha⟩ else Classical.ofNonempty)
      (fun _ ha => by simp [Finset.mem_coe.mp ha]))
  exact ⟨q,fun x => hq x.finite_supp.toFinset x (by simp)⟩

lemma lift_zero (σ : K →+* F) (p : Obj K S → ℝ) (h : ∀ x, p x = 0) :
    ∃ q, PriceLift σ p q := ⟨0, fun x => (h x).symm⟩

lemma lift_scaled (σ : K →+* F)
    (φ : Point K S) (a : ℝ) (ha : 0 ≤ a) {p : Obj K S → ℝ}
    (hp : ∀ x, p x = a * Real.logb 2 (φ x))
    (q : Price F S) (hq : ∀ x, q.ρ (Obj.base σ x) = φ x) :
    ∃ r, PriceLift σ p r := by
  refine ⟨q.scale a ha,fun x => ?_⟩
  rw [Price.scale_apply,hp,← hq,Full.log]

lemma price_id {p : Obj K S → ℝ} (h : ∃ q, PriceLift (RingHom.id K) p q) : IsPrice p := by
  obtain ⟨q,hq⟩ := h
  rw [show p = (q : Obj K S → ℝ) by funext; rw [← hq,base_id]]
  exact q.spec

lemma scaled_lone [Subsingleton S] (p : Obj K S → ℝ) :
    Scaled p ↔ ∀ x, p x = 0 := by
  refine ⟨?_,Or.inl⟩
  rintro (g|⟨φ,a,_,g⟩) x
  · exact g x
  rw [g]
  by_cases z : x = 0
  · simp [z,φ.2.zero]
  rw [show φ x = φ 1 from le_antisymm (φ.res (res_lone one_ne_zero x)) (φ.res (res_lone z 1)),
    φ.2.one,Real.logb_one,mul_zero]

lemma Scaled.base (σ : K →+* F) {p : Obj F S → ℝ} (h : Scaled p) :
    Scaled (fun x => p (Obj.base σ x)) := by
  rcases h with g | ⟨φ,a,ha,g⟩
  · exact Or.inl (fun _ => g _)
  exact Or.inr ⟨φ.base σ,a,ha,fun _ => g _⟩

lemma Scaled.lift [Finite S] (σ : K →+* F) (nf : ¬ NumberField F)
    {p : Obj K S → ℝ} (h : Scaled p) :
    ∃ q, PriceLift σ p q := by
  cases isEmpty_or_nonempty S
  · exact lift_zero σ p ((scaled_lone p).mp h)
  rcases h with g | ⟨φ,a,ha,g⟩
  · exact lift_zero σ p g
  obtain ⟨q,_,hq⟩ := Full.priced_nf σ nf φ
  exact lift_scaled σ φ a ha.le g q hq

lemma IsRates.lift (σ : K →+* F) (nf : ¬ NumberField F)
    {p : Obj K S → ℝ} (h : IsRates p) :
    ∃ q, PriceLift σ p q :=
  lift_global σ p (fun s => (h s).lift σ nf)

lemma Rates.big (p : Rates K S) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E) (_ : ¬ NumberField E)
      (_ : Infinite E) (q : Price E S),
      PriceLift σ (p : Obj K S → ℝ) q := by
  obtain ⟨E,_,σ,nf,ie⟩ := exists_big K
  exact ⟨E,_,σ,nf,ie,p.2.lift σ nf⟩

lemma IsRates.base (σ : K →+* F) {p : Obj F S → ℝ} (h : IsRates p) :
    IsRates (fun x => p (Obj.base σ x)) := by
  intro s
  simp_rw [← Obj.map_base]
  exact (h s).base σ

lemma PriceLift.rates {σ : K →+* F} {p : Obj K S → ℝ} {q : Price F S}
    (h : PriceLift σ p q) : IsRates p := by
  rw [← funext h]
  exact (Full.rates q).base σ

lemma PriceLift.pull {σ : K →+* F} {p : Obj K S → ℝ} {q : Price F S}
    (h : PriceLift σ p q) (f : T → S) :
    PriceLift σ (fun x => p (Obj.map f x)) (q.pull f) := by
  intro x; rw [Price.pull_apply,Obj.map_base,h]

lemma Rates.is_pull (p : Rates K S) (f : T → S) :
    IsRates (fun x => p (Obj.map f x)) := by
  obtain ⟨_,_,_,_,_,_,g⟩ := p.big
  exact (g.pull f).rates

lemma finite_rates [Finite S] (p : Obj K S → ℝ) :
    Scaled p ↔ IsRates p := by
  obtain ⟨E,_,σ,nf,_⟩ := exists_big K
  constructor
  · intro h
    obtain ⟨_,hq⟩ := h.lift σ nf
    exact hq.rates
  · intro h
    obtain ⟨q,hq⟩ := h.lift σ nf
    rw [← funext hq]
    exact (Full.scaled q).base σ

theorem priceCorrespondence : PriceCorrespondence where
  rates := Full.rates
  price h p := price_id (p.2.lift _ h)
  lift σ h p := p.2.lift σ h
  base σ p := p.2.base σ
  pull := Rates.is_pull
  direct p L t g := Full.direct p L t g

instance : T2Space (Rates K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsRates p})

variable [Finite S]

lemma Point.atWidth_rates (φ : Point K S) {w : ℝ} (hw : 0 ≤ w) :
    IsRates (φ.atWidth w) := by
  apply (finite_rates _).mp
  rcases hw.eq_or_lt with rfl|hw
  · exact Or.inl (fun _ => zero_mul _)
  exact Or.inr ⟨φ,w,hw,fun _ => rfl⟩

lemma Rates.collapsed (p : Rates K S) (h : p.width id ≤ 0) (x) : p x = 0 := by
  obtain ⟨_,_,_,_,_,q,g⟩ := p.big
  have le : q.width id ≤ 0 := (g.width id).le.trans h
  rw [← g]
  exact Full.collapsed q (le_antisymm le (q.width_nonneg id)) _

variable [Nonempty S]

lemma Point.bit_width (φ : Point K S) (w : ℝ) : φ.atWidth w (coin K S) = w := by
  rw [atWidth,φ.bit]; norm_num

open Topology in
lemma width_homeo {w : ℝ} (hw : 0 < w) :
    ∃ e : Point K S ≃ₜ {p : Rates K S // p.width id = w},
      ∀ φ x, (e φ).val x = φ.atWidth w x := by
  let f (φ : Point K S) : {p : Rates K S // p.width id = w} :=
    ⟨⟨_,φ.atWidth_rates hw.le⟩,φ.bit_width w⟩
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    by_cases z : x = 0
    · simp [z,Point.atWidth,show ∀ φ : Point K S, φ 0 = 0 from fun φ => φ.2.zero]
      exact continuous_const
    exact continuous_const.mul (((Point.continuous_eval x).log
      (fun φ => (φ.pos z).ne')).div_const _)
  have hf : Function.Bijective f := by
    constructor
    · intro φ ψ e
      apply Subtype.ext
      funext x
      by_cases z : x = 0
      · rw [z,φ.2.zero,ψ.2.zero]
      have h : φ.atWidth w x = ψ.atWidth w x :=
        congrArg (fun p => p.val x) e
      have logeq := (div_left_inj' (Real.log_pos (by norm_num : (1:ℝ)<2)).ne').mp
        (mul_left_cancel₀ hw.ne' h)
      exact Real.log_injOn_pos (φ.pos z) (ψ.pos z) logeq
    · rintro ⟨p,hp⟩
      change p (coin K S) = w at hp
      rcases (finite_rates _).mpr p.prop with h|⟨φ,a,_,g⟩
      · exact (hw.ne' (hp.symm.trans (h _))).elim
      · have ea : w = a := hp.symm.trans ((g _).trans (φ.bit_width a))
        refine ⟨φ,Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
        change φ.atWidth w x = p x
        rw [ea]; exact (g x).symm
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) cf,fun _ _ => rfl⟩

theorem widthScale : WidthScale where
  of_point φ _ hw := ⟨φ.atWidth_rates hw,φ.bit_width _⟩
  collapsed := Rates.collapsed
  homeo _ _ _ _ _ _ hw := width_homeo hw
  rho {K S} _ _ _ p := by
    refine ⟨fun h => ?_, Full.isPoint p⟩
    change p (coin K S) = 1
    have b : p.ρ (coin K S) = 2 := Point.bit ⟨_,h⟩
    rw [← Full.log,b]; norm_num
  ordinary h φ := by simpa only [base_id] using Full.priced_nf (RingHom.id _) h φ
  notNF K _ := not_nf_real_card _ (algebraMap ℝ K).injective

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Copy/Cost.lean -/
section

/- # Cost of copying readable labels

Apply the copying mask to tensor powers, then pass to the limit to remove the affine error. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

namespace Copy.Mask

variable {K S X J A B : Type} [Field K]

lemma extract [Nonempty J] (L : Layout S X) (s : S) (P : X → J → Prop)
    (h : ∀ x y j k, P x j → P y k → L.rel s x y → j = k) :
    ∃ r, L.At s r ∧ ∀ x j, P x j → r x = j := by
  have e (i : L.Leg s) : ∃ j, ∀ x k, P x k → L.coord s x = i → j = k := by
    by_cases hx : ∃ x j, P x j ∧ L.coord s x = i
    · obtain ⟨x,j,hx,rfl⟩ := hx
      exact ⟨j, fun y k hy he => h x y _ _ hx hy ((L.coord_eq_iff ..).mp he.symm)⟩
    exact ⟨Classical.ofNonempty, fun x k hx' he => (hx ⟨x,k,hx',he⟩).elim⟩
  choose f hf using e
  exact ⟨_,(L.at_coord s).then_apply f, fun _ _ hp => hf _ _ _ hp rfl⟩

/- Remove affine errors. -/
lemma homogenize (c : ℝ) {x y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, ∀ n : ℕ, n*x ≤ n*(y+ε*c) + d) : x ≤ y := by
  by_contra! hx
  obtain ⟨ε,hε,e⟩ : ∃ ε : ℝ, 0 < ε ∧ ε*c < x-y := by
    obtain ⟨ε,hε,e⟩ := exists_between (div_pos (sub_pos.mpr hx)
      (show 0 < |c|+1 by positivity))
    exact ⟨ε,hε,(mul_le_mul_of_nonneg_left
      (show c ≤ |c|+1 by linarith only [le_abs_self c]) hε.le).trans_lt <|
        (lt_div_iff₀ (by positivity)).mp e⟩
  obtain ⟨d,hd⟩ := h ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (d/(x-y-ε*c))
  linarith only [(div_lt_iff₀ (by linarith only [e])).mp hn, hd n]

lemma many [Infinite K] [Finite X] [Fintype A] [Fintype B] [Nonempty A]
    [Fintype J] [Nonempty J]
    (p : Price K S) (a : A → S) (b : B → S)
    (L : Layout S X) (t : X → K) (j : X → J)
    (read : ∀ i x y, t x ≠ 0 → t y ≠ 0 → L.rel (a i) x y → j x = j y) :
    let M := L.prod (Layout.shared b J)
    let y (z : X × (B → J)) := if ∀ k, z.2 k = j z.1 then t z.1 else 0
    p (lot M y) ≤ p (lot L t) + (p.width (Sum.elim a b) - p.width a)*bits J := by
  intro M y
  by_cases hy : lot M y = 0
  · simp only [hy, Price.zero]
    refine add_nonneg (p.nonneg _) (mul_nonneg (sub_nonneg.mpr <| p.width_mono ?_)
      (bits_nonneg _))
    rintro _ ⟨i,rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  choose r hr er using fun i => extract L (a i) (fun x k => t x ≠ 0 ∧ j x = k)
    (by rintro x z _ _ ⟨hx,rfl⟩ ⟨hz,rfl⟩; exact read i x z hx hz)
  apply homogenize (p.width (Sum.elim a b)*bits J)
  intro ε hε
  obtain ⟨c,hc⟩ := masks K a b hε
  refine ⟨p.width (Sum.elim a b)*c, fun n => ?_⟩
  obtain ⟨P,chk,hP⟩ := hc (Fin n → J)
  have bill := Fits.mul ((fits_self p (lot L t)).pow n) (hP p)
  let catalyst := (Raw.label K a (Fin n → J)).obj
  have get : (((lot L t)^n) *
      lot (sites a b _) (fun z => if P z then (1:K) else 0)).Res
      ((lot M y)^n * catalyst) := by
    change Obj.Res _ (_ * lot (Layout.shared a _) (shared A (Fin n → J) K))
    rw [← lot_power, ← lot_power, ← lot_prod, ← lot_prod]
    apply res_pull (f := fun z => ((fun d => (z.1 d).1),
      (fun i d => r i (z.1 d).1), (fun k d => (z.1 d).2 k), z.2))
    · intro s x x' h
      refine ⟨fun d => (h.1 d).1, ?_, ?_, h.2⟩
      · rintro i rfl
        exact funext fun d => hr i _ _ (h.1 d).1
      exact fun k e => funext fun d => (h.1 d).2 k e
    · rintro ⟨z,u⟩
      simp only [tmul_apply, tpow_apply]
      by_cases nz : ∀ d, t (z d).1 ≠ 0
      · simp only [er _ _ _ ⟨nz _,rfl⟩, chk, shared, y]
        simp [Finset.prod_ite_zero, funext_iff, forall_comm (α := B) (β := Fin n)]
        rw [← ite_and]
        congr 1
        exact propext and_comm
      · obtain ⟨d,hd⟩ := not_forall.mp nz
        have h := not_ne_iff.mp hd
        have h' : y (z d) = 0 := by simp [y,h]
        rw [Finset.prod_eq_zero (Finset.mem_univ d) h',
          Finset.prod_eq_zero (Finset.mem_univ d) h, zero_mul, zero_mul]
  have pay := ((bill.res get).cancel (Raw.label_ne _ _ _)) (pow_ne_zero _ hy)
  dsimp only [catalyst] at pay
  rw [p.pow, p.label, bits_fun, Nat.card_fin] at pay
  linarith only [pay]

end Copy.Mask

theorem labelCopyBound : LabelCopyBound where
  copy {K S X J A B} _ _ _ _ _ _ _ _ p L t a b read := by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite B
    obtain ⟨o⟩ := ‹Nonempty A›
    obtain ⟨j,_,e⟩ := Copy.Mask.extract L (a o) (fun x k => t k x ≠ 0)
      (fun x y j k => read o j k x y)
    let v := ∑ k, t k
    have off x k (h : k ≠ j x) : t k x = 0 :=
      not_ne_iff.mp fun g => h (e x k g).symm
    have hv x : v x = t (j x) x := by
      unfold v
      rw [Finset.sum_apply,Fintype.sum_eq_single (j x)]
      exact off x
    have h := Copy.Mask.many p a b L v j fun i x y hx hy =>
      read i _ _ x y ((hv x) ▸ hx) ((hv y) ▸ hy)
    refine le_trans (p.res ?_) h
    unfold stamp
    apply Copy.res_pull (Layout.local_id _)
    intro z
    rw [Finset.sum_apply, Fintype.sum_eq_single (j z.1)]
    · simp [funext_iff,hv]
    · intro k hk
      simp [off _ _ hk]

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/MeanWidth.lean -/
section

/- # Mean width on arbitrary finite sets

Extend the spectral mean width to the empty set by zero. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open MeasureTheory ProbabilityTheory OAI.LinearAlgebra.SpectralBooks
open scoped Pointwise RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  {S T : Finset E}

theorem W_eq (h : S.Nonempty) : W S = meanWidth S h :=
  dite_eq_left h

@[simp] theorem W_empty : W (∅ : Finset E) = 0 :=
  dite_eq_right Finset.not_nonempty_empty

variable [BorelSpace E]

theorem W_triangle [DecidableEq E] (a b c : E) :
    W {a, b, c} = (dist a b + dist b c + dist c a) / 2 := by
  rw [W_eq (Finset.insert_nonempty ..), meanWidth_triangle]

theorem W_pair [DecidableEq E] (a b : E) : W {a, b} = dist a b := by
  rw [W_eq (Finset.insert_nonempty ..), meanWidth_pair]

@[simp] theorem W_singleton (a : E) : W {a} = 0 := by
  classical
  simpa using W_pair a a

theorem W_le_support (hs : S.Nonempty) (ht : T.Nonempty)
    (h : ∀ g, support S hs g ≤ support T ht g) : W S ≤ W T := by
  rw [W_eq hs, W_eq ht]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_support ..) (integrable_support ..) h) (Real.sqrt_nonneg _)

private theorem W_le (hs : S.Nonempty) (h : S ⊆ T) : W S ≤ W T :=
  W_le_support hs (hs.mono h) fun _ =>
    Finset.sup'_le _ _ fun _ hx => Finset.le_sup' _ (h hx)

theorem W_nonneg (S : Finset E) : 0 ≤ W S := by
  rcases S.eq_empty_or_nonempty with rfl|⟨a, ha⟩
  · exact le_of_eq W_empty.symm
  · rw [← W_singleton a]
    exact W_le (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr ha)

theorem W_mono (h : S ⊆ T) : W S ≤ W T := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · rw [W_empty]
    exact W_nonneg T
  · exact W_le hs h

variable [dec : DecidableEq E]

theorem W_add (hs : S.Nonempty) (ht : T.Nonempty) : W (S + T) = W S + W T := by
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) dec
  classical
  rw [W_eq (hs.add ht), W_eq hs, W_eq ht]
  exact meanWidth_add ..

omit [BorelSpace E] in
theorem W_image_smul (S : Finset E) {a : ℝ} (ha : 0 ≤ a) :
    W (S.image (a • ·)) = a * W S := by
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) dec
  classical
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  · rw [W_eq (hs.image _), W_eq hs]
    exact meanWidth_smul _ _ ha

theorem W_translate (S : Finset E) (a : E) : W (S.image (a + ·)) = W S := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  rw [show S.image (a + ·) = {a} + S by
    ext; simp only [Finset.mem_image, Finset.mem_add, Finset.mem_singleton, exists_eq_left],
    W_add (Finset.singleton_nonempty _) hs, W_singleton, zero_add]

omit [BorelSpace E] in
theorem W_union_of_subset (hs : S.Nonempty)
    (ht : (T : Set E) ⊆ convexHull ℝ (S : Set E)) : W (S ∪ T) = W S := by
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) dec
  classical
  rw [W_eq (hs.mono Finset.subset_union_left), W_eq hs]
  exact meanWidth_union_of_subset_convexHull _ ht

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Space.lean -/
section

/- # Spatial geometry

For ordinary prices; and modularity persisting where applicable. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

def JointConvexity : Prop :=
  ∀ {K S T : Type} [Field K] (p : Rates K T)
    (x : Obj K S) (f g h : S → T) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
    (∀ i, p.d (f i) (h i) ≤ t * p.d (f i) (g i)) →
    (∀ i, p.d (h i) (g i) ≤ (1 - t) * p.d (f i) (g i)) →
    p (Obj.map h x) ≤ (1 - t) * p (Obj.map f x) + t * p (Obj.map g x)

def SpatialExtension : Prop :=
  ∀ {K S : Type} [Field K] (p : Rates K S),
    ∃ (T : Type) (_ : MetricSpace T) (_ : CompleteSpace T)
      (_ : CAT.Space T) (q : Rates K T) (e : S → T),
      q.d = dist ∧ (∀ a b, dist (e a) (e b) = p.d a b) ∧
      (∀ x, q (Obj.map e x) = p x) ∧ (IsModRates p → IsModRates q)

/- CAT among geodesic spectral spaces. Even one metric-between
point for any two endpoints and parameter suffices; also the
CAT inequality holds on any configuration. -/
class SpatialCAT : Prop where
  space {K S : Type} [Field K] [MetricSpace S] (p : Rates K S) (_ : p.d = dist)
    (_ : ∀ (a b : S) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
      ∃ c, dist a c ≤ t * dist a b ∧ dist b c ≤ (1-t) * dist a b) :
    CAT.Space S
  cn {K S : Type} [Field K] (p : Rates K S)
    (a b c z : S) (t : ℝ) (_ : t ∈ Set.Icc (0:ℝ) 1)
    (_ : p.d a c ≤ t * p.d a b) (_ : p.d b c ≤ (1-t) * p.d a b) :
    p.d z c ^ 2 ≤ (1 - t) * p.d z a ^ 2 + t * p.d z b ^ 2 - t * (1-t) * p.d a b ^ 2

open Filter Topology

/- Admissible sequences for metric pointed ultralimit.
(Compare Schanuel.CAT.UL.) -/
abbrev NearCenter {I : Type} (u : Ultrafilter I) {S : I → Type} [∀ i, MetricSpace (S i)]
    (o : ∀ i, S i) : Type :=
  {f : ∀ i, S i // ∃ C, ∀ᶠ i in (u : Filter I), dist (f i) (o i) ≤ C}

class SpatialStability : Prop where
  pull {K S T : Type} [Field K] (p : Rates K S) (f : T → S) :
    ∃ q : Rates K T, (∀ x, q x = p (Obj.map f x)) ∧ (IsModRates p → IsModRates q)
  separate {K S : Type} [Field K] (p : Rates K S) :
    ∃ (T : Type) (_ : MetricSpace T) (q : Rates K T) (e : S → T),
      q.d = dist ∧ Function.Surjective e ∧ (∀ a b, dist (e a) (e b) = p.d a b) ∧
      (∀ x, q (Obj.map e x) = p x) ∧ (IsModRates p → IsModRates q)
  scale {K S : Type} [Field K] (p : Rates K S) (r : ℝ) (_ : 0 ≤ r) :
    ∃ q : Rates K S, (∀ x, q x = r * p x) ∧
      (∀ a b, q.d a b = r * p.d a b) ∧ (IsModRates p → IsModRates q)

  completion {K S T : Type} [Field K] [MetricSpace T]
    (p : Rates K S) (e : S → T) (_ : DenseRange e) (_ : ∀ a b, dist (e a) (e b) = p.d a b) :
    ∃ q : Rates K T, q.d = dist ∧ (IsModRates p → IsModRates q) ∧
      (∀ x, q (Obj.map e x) = p x) ∧
      ∀ {I J : Type} (x : Obj K J) (l : Filter I)
        (f : I → J → S) (g : J → T), (∀ j, Tendsto (fun i => e (f i j)) l (𝓝 (g j))) →
          Tendsto (fun i => p (Obj.map (f i) x)) l (𝓝 (q (Obj.map g x)))

  ultralimit {K I : Type} [Field K] (u : Ultrafilter I)
    (S : I → Type) [∀ i, MetricSpace (S i)] (o : ∀ i, S i)
    (p : ∀ i, Rates K (S i)) (_ : ∀ i, (p i).d = dist) :
    ∃ (T : Type) (_ : MetricSpace T) (e : NearCenter u o → T) (q : Rates K T),
      q.d = dist ∧ ((∀ i, IsModRates (p i)) → IsModRates q) ∧
      Function.Surjective e ∧
      (∀ a b : NearCenter u o, Tendsto (fun i => dist (a.val i) (b.val i))
        u (𝓝 (dist (e a) (e b)))) ∧
      ∀ {J : Type} (x : Obj K J) (f : J → NearCenter u o),
        Tendsto (fun i => p i (Obj.map (fun j => (f j).val i) x))
          u (𝓝 (q (Obj.map (e ∘ f) x)))

def Point.d {K S : Type} [Field K] (φ : Point K S) (a b : S) : ℝ :=
  Real.logb 2 (φ (Raw.edge K a b (Fin 2)).obj)

def SegmentInsertion : Prop :=
  ∀ {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (φ : Point K S), φ.Modular → ∀ (a b : S) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
      ∃ ψ : Point K (Option S), ψ.Modular ∧ (∀ x, ψ (Obj.map some x) = φ x) ∧
        ψ.d (some a) none = t * φ.d a b ∧ ψ.d (some b) none = (1 - t) * φ.d a b

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Distance.lean -/
section

/- # Prices of placements

Building especially on TensorPrice.Labels. Passing through a TensorPrice
price on a larger field gives all its cost laws on arbitrary rates. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice
open scoped Classical
variable {K F S T I J X : Type} [Field K] [Field F]

namespace PlacementMetric

variable (p : Price K S)

lemma d_self (a : S) : p.d a a = 0 := by
  apply p.pure_cost
  exact Layout.At.pure (s := a) (fun _ _ e =>
    congrArg (wire _ K) (Prod.ext (e.1 rfl) (e.2 rfl)))

lemma triangle (a b c : S) : p.d a c ≤ p.d a b + p.d b c :=
  (p.res (wiring.join a b c (Fin 2))).trans (p.mul_le _ _)

lemma pair (a b : S) : p.width (cond · a b) = p.d a b := by
  rw [p.d_symm,Price.d,Raw.edge_label,Price.width,
    show (cond · a b) = (fun i : Bool => if i then a else b)
      from funext fun i => by cases i <;> rfl]

lemma width_le [Finite I] [Fintype J]
    (f : I → S) (a b : J → S) (h : Spans f a b) :
    p.width f ≤ ∑ j, p.d (a j) (b j) :=
  (p.res (wiring.tree f a b h (Fin 2))).trans (p.prod_le _ _)

def pseudo : PseudoMetricSpace S where
  dist := p.d
  dist_self := d_self p
  dist_comm := p.d_symm
  dist_triangle := triangle p

lemma pull_eq (f g : T → S) (h : ∀ i, p.d (f i) (g i) = 0) :
    p.pull f = p.pull g := by
  apply Subtype.ext
  funext x
  obtain ⟨r,rfl⟩ := x.exists_rep
  have h' : ∀ i, p.d (g i) (f i) = 0 := fun i => (p.d_symm ..).trans (h i)
  let b := p.move r r.lay.finite_supp.toFinset (by simp)
  exact le_antisymm (by simpa [h] using b f g) (by simpa [h'] using b g f)

lemma separate :
    ∃ (B : Type) (_ : MetricSpace B) (f : S → B) (q : Price K B),
      q.d = dist ∧ Function.Surjective f ∧ q.pull f = p := by
  let := pseudo p
  let f : S → SeparationQuotient S := SeparationQuotient.mk
  have surj : Function.Surjective f := SeparationQuotient.surjective_mk
  obtain ⟨g,hg⟩ := surj.hasRightInverse
  refine ⟨_,inferInstance,f,p.pull g,?_,surj,?_⟩
  · funext a b
    rw [Price.d_pull]
    exact congrArg₂ dist (hg a) (hg b)
  · apply Subtype.ext
    funext x
    rw [Price.pull_apply,Price.pull_apply,Obj.map_map]
    have eq := pull_eq p (g ∘ f) id (fun i => by
      change dist (f (g (f i))) (f i) = _
      rw [hg,dist_self])
    rw [← Price.pull_apply,eq,Price.pull_apply,Obj.map_id]

section

variable [Fintype I] (A : I → Type) [∀ i, Finite (A i)]
  (t : (∀ i, A i) → K) (f g : I → S)

/- Varying alphabets (adapted from TensorPrice.relay). -/
lemma relay :
    (deployed A t g * ∏ i, (Raw.edge K (f i) (g i) (A i)).obj).Res
      (deployed A t f) := by
  let := Fintype.ofFinite (∀ i, A i)
  let L := Layout.pi (fun i => Layout.atom (g i) (A i))
  let M := Layout.pi (fun i => Layout.atom (f i) (A i))
  let E := fun i => Raw.edge K (f i) (g i) (A i)
  let q := (Raw.of L t).prod (Raw.pi E)
  unfold deployed
  rw [← Raw.pi_obj E, ← Raw.prod_obj, Obj.res_obj]
  change q.lay.Res q.val M t
  let e : (∀ i, A i) × (∀ i, A i) → q.X := fun p => (p.2,fun i => (p.1 i,p.2 i))
  have he : (M.prod L).Local q.lay e :=
    fun _ _ _ h => ⟨h.2,fun i => ⟨h.1 i,h.2 i⟩⟩
  have k (x y) : q.val (e (x,y)) = t y * (if x = y then 1 else 0) := by
    change t y * ∏ i, wire (A i) K (x i,y i) = _
    simp [wire, Finset.prod_boole, ← funext_iff]
  simpa [k] using Layout.res_pull_contract q.val he ((M.prod L).pure_const 1)

lemma move_le :
    p (deployed A t f) - p (deployed A t g) ≤
      ∑ i, p.d (f i) (g i) * bits (A i) := by
  rw [sub_le_iff_le_add']
  refine (p.res (relay A t f g)).trans ((p.mul_le ..).trans ?_)
  gcongr
  refine (p.prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  cases isEmpty_or_nonempty (A i)
  · have z : (Raw.edge K (f i) (g i) (A i)).obj = 0 :=
      Raw.obj_zero.mpr (funext (fun x => isEmptyElim x.1))
    rw [z,p.zero]
    exact mul_nonneg (p.d_nonneg ..) (bits_nonneg _)
  exact (p.edge ..).le

lemma move :
    |p (deployed A t f) - p (deployed A t g)| ≤
      ∑ i, p.d (f i) (g i) * bits (A i) :=
  abs_sub_le_iff.mpr ⟨move_le p A t f g,(move_le p A t g f).trans_eq
    (Finset.sum_congr rfl (fun _ _ => by rw [p.d_symm]))⟩

end

end PlacementMetric

lemma base_tensor (σ : K →+* F) [Finite X] (L : Layout S X) (t : X → K) :
    Obj.base σ (Raw.of L t).obj = (Raw.of L (σ ∘ t)).obj := rfl

lemma base_sum (σ : K →+* F) [Finite X] [Fintype J] (L : Layout S X) (t : J → X → K) :
    Obj.base σ (Raw.of L (∑ j, t j)).obj = (Raw.of L (∑ j, σ ∘ t j)).obj := by
  rw [base_tensor, show σ ∘ (∑ j, t j) = ∑ j, σ ∘ t j by ext; simp]

lemma Reads.field {L : Layout S X} {t : J → X → K} {s : S}
    (h : Reads L t s) (σ : K →+* F) : Reads L (fun j => σ ∘ t j) s := by
  intro i j x y a b
  exact h i j x y (by simpa using a) (by simpa using b)

lemma rates_rules (p : Rates K S) : PlacementRules p := by
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  have r (x) : q.ρ (Obj.base σ x) = p.ρ x := by
    simp only [Price.ρ,Rates.ρ,Obj.base_eq_zero,g x]
  have D : p.d = q.d := (funext fun a => funext (g.d a)).symm
  have W {I : Type} [Finite I] (f : I → S) : p.width f = q.width f := (g.width f).symm
  refine {
    d_self := D.symm ▸ PlacementMetric.d_self q
    d_comm := D.symm ▸ q.d_symm
    d_nonneg := D.symm ▸ q.d_nonneg
    triangle := D.symm ▸ PlacementMetric.triangle q
    width_mono := fun _ _ h => by rw [W,W]; exact q.width_mono h
    label := fun _ _ _ _ => by rw [W,← g,← Raw.base_obj,Raw.base_label,q.label]
    wire := fun _ _ _ _ _ => by rw [D,← g,← Raw.base_obj,Raw.base_edge,q.edge]
    width_pair := fun _ _ => by rw [D,W,PlacementMetric.pair]
    width_ge := fun _ _ _ => by rw [D,W]; exact q.d_width ..
    width_le := fun _ _ _ h => by rw [D,W]; exact PlacementMetric.width_le _ _ _ _ h
    move := fun A _ t f e => by
      rw [D,← g,← g]; exact PlacementMetric.move q A (σ ∘ t) f e
    sum := ?_
    direct := ?_
  }
  · intro I J X _ _ _ _ f L supp t z
    cases isEmpty_or_nonempty J
    · simp at z
    obtain ⟨j,n,h⟩ := q.sum_hit L (fun j => σ ∘ t j) f supp (by
      rw [← base_sum]; exact base_ne σ (Raw.obj_ne.mpr z))
    rw [← base_tensor,ne_eq,Obj.base_eq_zero] at n
    refine ⟨j,Raw.obj_ne.mp n,?_⟩
    rw [← g,← g,W,base_sum]
    exact h
  · intro I J X _ _ _ _ f L supp t read
    simp_rw [W,← r]
    rw [base_sum]
    exact Full.direct q L _ f supp (fun i => (read i).field σ)

theorem placementRules : Placements where
  finite := finite_rates
  wiring _ _ _ := TensorRate.wiring
  collapsed := scaled_lone
  rules := rates_rules
  separate p := by
    obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
    obtain ⟨T,_,f,q',D,surj,rfl⟩ := PlacementMetric.separate q
    have b : PriceLift σ (fun x => q' (Obj.base σ x)) q' := fun _ => rfl
    refine ⟨T,_,f,⟨_,b.rates⟩, (funext fun a => funext (b.d a)).symm.trans D,
      surj, fun a c => (g.d a c).symm.trans ?_, ?_⟩
    · rw [Price.d_pull,D]
    · intro x; rw [← g,Price.pull_apply,Obj.map_base]

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/CopyCost.lean -/
section

/- # Copy cost for ordinary prices

Transfer `LabelCopyBound` from infinite-field prices. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S I J A B X : Type} [Field K]

lemma Rates.copy_cost [LabelCopyBound] [Finite X] [Fintype J] [Nonempty J]
    [Finite A] [Finite B] [Nonempty A]
    (p : Rates K S) (L : Layout S X) (t : J → X → K)
    (a : A → S) (b : B → S) (h : ∀ i, Reads L t (a i)) :
    p (stamp L t b).obj ≤ p (Raw.of L (∑ j, t j)).obj +
      (p.width (Sum.elim a b) - p.width a) * bits J := by
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  have stamp' : Obj.base σ (stamp L t b).obj = (stamp L (fun j => σ ∘ t j) b).obj := by
    rw [stamp,stamp,base_sum]
    apply congrArg (fun z => (Raw.of _ z).obj)
    apply Finset.sum_congr rfl
    intro j _
    funext xy
    simp only [Function.comp_apply, tmul_apply, map_mul, apply_ite σ, map_one, map_zero]
  rw [← g, ← g, stamp', base_sum, Rates.width, ← g.width, Rates.width, ← g.width]
  exact LabelCopyBound.copy q L _ a b fun i => (h i).field σ

/- More width API. -/

lemma Rates.width_congr (p : Rates K S) [Finite I] [Finite J]
    {f : I → S} {g : J → S} (h : Set.range f = Set.range g) :
    p.width f = p.width g :=
  le_antisymm ((rates_rules p).width_mono _ _ h.le) ((rates_rules p).width_mono _ _ h.ge)

lemma Rates.width_empty (p : Rates K S) [Finite I] [IsEmpty I] (f : I → S) :
    p.width f = 0 := by
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  rw [Rates.width, ← g.width]
  have e : (q.pull f).width id = 0 := (q.pull f).empty_sites _
  rw [q.width_pull, Function.comp_id] at e
  exact e

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/FlatLaw.lean -/
section

/- # Flat diagonal theorem

Supply the inputs for the SpectralBooks proof. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice
open OAI.LinearAlgebra.SpectralBooks
open scoped Classical

namespace Rates

variable {K S I E : Type} [Field K]

/- Evaluate via a map f (fixed through the application of flatDiagonalLaw). -/
def wid (p : Rates K S) (f : E → S) (s : Finset E) : ℝ :=
  p.width (fun i : s => f i)

lemma wid_eq [Finite I] (p : Rates K S) (f : E → S)
    {s : Finset E} (i : I → E) (h : Set.range i = s) :
    p.wid f s = p.width (f ∘ i) :=
  p.width_congr (show Set.range (f ∘ (Subtype.val : s → E)) = Set.range (f ∘ i) by
    simp [Set.range_comp,h])

lemma wid_image (p : Rates K S) (f : E → S) (r : Finset I) (i : I → E) :
    p.wid f (r.image i) = p.width (f ∘ i ∘ (Subtype.val : r → I)) :=
  p.wid_eq f _ (by simp [Set.range_comp])

lemma wid_mono (p : Rates K S) (f : E → S) :
    Monotone (p.wid f) := fun _ _ h =>
  (rates_rules p).width_mono _ _ (by rintro _ ⟨x,rfl⟩; exact ⟨⟨_,h x.property⟩,rfl⟩)

/- Copy a bit from sites A, charging the price increment from A∩B to B.
`Reads` calculation via TensorClass.diag; cf. also Raw.label_pow. -/
lemma wid_submodular [LabelCopyBound] (p : Rates K S) (f : E → S) :
    IntersectingSubmodular (p.wid f) := by
  intro A B hn
  let i : ↥(A ∩ B : Finset E) → E := Subtype.val
  let a : A → E := Subtype.val
  let b : B → E := Subtype.val
  have := hn.to_subtype
  have := (hn.mono Finset.inter_subset_left).to_subtype
  let L := Layout.shared (f ∘ a) (Fin 2)
  let t (j : Fin 2) (x : A → Fin 2) : K := if x = (fun _ => j) then 1 else 0
  have read (k) : Reads L t ((f ∘ i) k) := by
    intro j ℓ x y hx hy h
    simp [t] at hx hy
    subst x; subst y
    exact h ⟨_,(Finset.mem_inter.mp k.property).1⟩ rfl
  let c := Sum.elim a b
  have stamp' : (stamp L t (f ∘ b)).obj = (Raw.label K (f ∘ c) (Fin 2)).obj := by
    symm
    rw [Raw.obj_eq]
    refine .inl ⟨Equiv.sumArrowEquivProdArrow .., fun _ _ _ h =>
      ⟨fun k => h (.inl k), fun k => h (.inr k)⟩, ?_⟩
    intro x
    simp only [Raw.label, stamp, Raw.of, shared_expansion, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tmul_apply, t, ite_mul, one_mul, zero_mul, ← ite_and]
    simp [funext_iff]
  have h := p.copy_cost L t (f ∘ i) (f ∘ b) read

  have join : Sum.elim (f ∘ i) (f ∘ b) = f ∘ Sum.elim i b := funext (by rintro (_|_) <;> rfl)
  have range : Set.range (Sum.elim i b) = B := by simp [i,b]; exact fun _ h => h.2
  rw [stamp', show ∑ j, t j = shared A (Fin 2) K from (shared_expansion ..).symm,
    join, ← p.wid_eq f _ range, bits_two, mul_one] at h
  change p.width (f ∘ c) ≤ p.wid f A + (p.wid f B - p.wid f (A ∩ B)) at h
  rw [p.wid_eq f c (by simp [c,a,b])]
  linarith

lemma map_coin [Finite I] (p : Rates K S) (f : I → S) :
    p (Obj.map f ((Raw.label K id (Fin 2)).obj)) = p.width f := by
  rw [← Raw.map_obj, Raw.map_label]
  rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma wid_laws [LabelCopyBound] (jc : JointConvexity) (tri : TriangleWidthLaw)
    (p : Rates K S) (f : E → S) (C : Set E) (hc : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, p.d (f x) (f y) = dist x y) :
    DiagonalPriceLawsOn C (p.wid f) where
  monotone := p.wid_mono f
  submodular := p.wid_submodular f
  wire x hx y hy := by
    rw [p.wid_eq f (cond · x y) (by ext; simp [or_comm,eq_comm]),
      show f ∘ (cond · x y) = (cond · (f x) (f y)) from funext (by rintro (_|_) <;> rfl),
      (rates_rules p).width_pair, hd x hx y hy]
  triangle_le x hx y hy z hz := by
    rw [p.wid_eq f ![x,y,z] (by ext; simp [eq_comm]; tauto)]
    rw [le_div_iff₀' (by norm_num : (0:ℝ) < 2),
      ← hd x hx y hy, ← hd y hy z hz, ← hd z hz x hx]
    exact tri p (f ∘ ![x,y,z])
  jointlyConvex := by
    intro P _ h a b ha hb he
    obtain rfl : a = 1-b := by linarith
    rw [wid_image,wid_image,wid_image, ← map_coin, ← map_coin, ← map_coin]
    have both (x : P) := h x.1 x.2
    have mid (x : P) := hc (both x).1 (both x).2 ha hb he
    apply jc _ _ _ _ _ _ ⟨hb,by linarith⟩
    · intro x
      simp only [Function.comp_apply]
      rw [hd _ (both x).1 _ (mid x), hd _ (both x).1 _ (both x).2,
        ← AffineMap.lineMap_apply_module, dist_comm, dist_lineMap_left, Real.norm_of_nonneg hb]
    · intro x
      simp only [Function.comp_apply]
      rw [hd _ (mid x) _ (both x).2, hd _ (both x).1 _ (both x).2,
        ← AffineMap.lineMap_apply_module, dist_lineMap_right, Real.norm_of_nonneg ha]

end Rates

theorem flatLaw_of_jointConvexity [LabelCopyBound] (jc : JointConvexity) (tri : TriangleWidthLaw) :
    FlatLaw := by
  intro K S E _ _ _ _ _ _ d p C hc g hd I _ i
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) d
  cases isEmpty_or_nonempty I with
  | inl h => simp [p.width_empty]
  | inr h =>
    have : Nonempty C := h.map i
    obtain ⟨f,hf⟩ := (Subtype.val_injective (p := fun x => x ∈ C)).hasLeftInverse
    let e := g ∘ f
    have ei : g ∘ i = e ∘ (fun a => (i a : E)) := funext fun a => congrArg g (hf (i a)).symm
    have laws := p.wid_laws jc tri e C hc (by
      intro x hx y hy
      simp only [e, Function.comp_apply, hd,
        show f x = _ from hf ⟨x,hx⟩, show f y = _ from hf ⟨y,hy⟩]
      rfl)
    let s := Finset.univ.image (fun a => (i a : E))
    have hs : s.Nonempty := Finset.univ_nonempty.image _
    have range : Set.range (fun a => (i a : E)) = s := by simp [s]
    rw [ei, ← p.wid_eq _ _ range, W_eq hs]
    exact flatDiagonalLaw laws hc s hs (by rw [← range]; rintro _ ⟨a,rfl⟩; exact (i a).property)

theorem patch_of_flatLaw [PriceCorrespondence] (fl : FlatLaw) : Patch where
  width p hd g :=
    fl ⟨_,PriceCorrespondence.rates p⟩ Set.univ convex_univ Subtype.val
      (fun x y => congrFun (congrFun hd x) y) (fun i => ⟨g i,trivial⟩)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Crossing.lean -/
section

/- # Crossing for tensor prices

Generalize the complex crossing decomposition in `Tensor.WireGeometry` to an arbitrary field. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open Filter Topology

variable (K : Type) [Field K]

abbrev W (X : Type) := wire X K
abbrev wl {S : Type} := @Layout.wire S
abbrev Quad (X Y : Type) := (X × X) × (Y × Y)
def rev {X Y : Type} (q : Quad X Y) : Quad X Y := (q.1, q.2.swap)

variable {X Y R R' : Type}

structure Cut (X Y R : Type) where
  left : X → Y → R → K
  right : X → Y → R → K

variable {K}
def Cut.eval [Fintype R] (f : Cut K X Y R) (q : Quad X Y) : K :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r

def Works [Fintype R] [Fintype R'] (f : Cut K X Y R) (g : Cut K X Y R') :=
  tmul (W K X) (W K Y) = f.eval + g.eval ∘ rev

/- ## The shifted decomposition -/

variable (K)
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/- Predicate on dimension rates and scale, with all the types existential. -/
def CutSizes (x y r r' : ℝ) (n : ℕ) :=
  ∃ (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
    (f : Cut K X Y R) (g : Cut K X Y R'),
    bits X = x * n ∧ bits Y = y * n ∧ bits R = r * n ∧ bits R' = r' * n ∧ Works f g

theorem shifted (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hl : -(t^2 + u^2) < δ) (hr : δ < t^2 + u^2) :
    ∃ x y r r' : ℕ → ℝ,
      Tendsto x atTop (𝓝 t) ∧ Tendsto y atTop (𝓝 u) ∧
      Tendsto r atTop (𝓝 (Real.sqrt (t^2 + u^2 + δ))) ∧
      Tendsto r' atTop (𝓝 (Real.sqrt (t^2 + u^2 - δ))) ∧
      ∀ᶠ n in atTop, CutSizes K (x n) (y n) (r n) (r' n) n := by
  obtain ⟨H,E,s, _, hx,hy,hp,hm⟩ := exists_scaled_dimensions t u δ ht hu hl hr
  refine ⟨_,_,_,_, hx,hy,hp,hm, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨B,hB⟩ := pairing_left_inverse (H n)
  have h := coefficientIdentity_of_truncated
    (truncatedIdentity_of_laurent laurentCrossingIdentity)
  obtain ⟨F,hF⟩ := exists_integral_factors h
    (fun i j hij => by simp [pairing, stateMinor, Ne.symm hij]) (H n) (E n) (s n) B hB
  refine ⟨_,_,_,_, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun i a k => F.plusLeft i a k, fun j b k => F.plusRight j b k⟩,
    ⟨fun i a k => F.minusLeft i a k, fun j b k => F.minusRight j b k⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rw [bits_eq, div_mul_cancel₀ _ (by positivity)]
  · rw [Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · funext ⟨⟨i,j⟩,a,b⟩
    have hentry := (hF i j a b).symm
    unfold OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors.entry at hentry
    by_cases he : a = b <;> by_cases he' : i = j <;>
      simpa [W, wire, Cut.eval, rev, he, he'] using congrArg (Int.cast : ℤ → K) hentry

theorem nonempty_of_bits_eq {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 < x)
    (he : bits X = x * n) : Nonempty X := by
  by_contra! he'
  rw [bits_subsingleton] at he
  exact (mul_pos hx (by exact_mod_cast hn)).ne he

/- ## A charge calculus (compare TP) -/

variable {K} {S : Type} (P : Price K S)

def Charge [Finite X] (L : Layout S X) (T : X → K) (p : ℝ) : Prop :=
  P (Raw.of L T).obj ≤ p

section Calculus

variable [Finite X]
variable {L : Layout S X} {T : X → K} {M : Layout S Y} {U : Y → K} {p q : ℝ}

variable {P}

theorem Charge.res [Finite Y] (h : Charge P L T p) (hr : L.Res T M U) : Charge P M U p := by
  exact (P.res (Obj.res_obj.mpr hr)).trans h

theorem Charge.pull [Finite Y] (h : Charge P L T p) {f : Y → X} (hf : M.Local L f) :
    Charge P M (fun y => T (f y)) p :=
  h.res (Layout.res_pull _ hf)

theorem Charge.contract [Fintype Y] {V : X × Y → K} (h : Charge P (L.prod M) V p) :
    Charge P L (fun x => ∑ y, V (x,y)) p :=
  h.res (Layout.res_contract ..)

theorem Charge.mul {T' : X → K} (h : Charge P L T p) (k : Charge P L T' q) :
    Charge P L (fun x => T x * T' x) (p+q) := by
  apply Charge.pull (T := tmul T T') _ (L.local_id.prod L.local_id)
  exact (P.mul_le (Raw.of L T).obj (Raw.of L T').obj).trans (add_le_add h k)

theorem Charge.add [Finite S] {T' : X → K} (h : Charge P L T p) (k : Charge P L T' q) :
    Charge P L (T+T') (max p q + P.width id) := by
  -- Cf. proof of TensorPrice.Price.logPrice
  obtain ⟨j,b⟩ := P.summation L (fun b : Bool => if b then T else T') id (by simp)
  simp only [bits_bool,mul_one,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] at b
  apply b.trans
  split
  · exact add_le_add_left (le_trans h (le_max_left ..)) _
  · exact add_le_add_left (le_trans k (le_max_right ..)) _

variable (P)

theorem wire_charge (a b : S) (X : Type) [Finite X] [Nonempty X] :
    Charge P (wl a b X) (W K X) (P.d a b * bits X) :=
  (P.edge ..).le

theorem at_charge {a : S} (h : L.At a T) : Charge P L T 0 := by
  exact (P.pure_cost _ h.pure).le

variable {P}

/- Send an argument. -/
theorem Charge.send [Fintype Y] [Nonempty Y] {a b : S} {T : X × Y → K}
    (h : Charge P (L.prod (.atom b Y)) T p) {f : X → Y} (hf : L.At a f) :
    Charge P L (fun x => T (x,f x)) (p + P.d a b * bits Y) := by
  have hk : (L.prod (.atom b Y)).Local (wl a b Y) (fun x => (f x.1, x.2)) :=
    (hf.local_atom.comp (Layout.local_fst _ _)).prod (Layout.local_snd _ _)
  classical
  simpa [W, Tensor.wire] using (h.mul ((wire_charge P _ _ _).pull hk)).contract

end Calculus

section Cut

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

theorem centered {I : Type} [Finite I] {L : Layout S I} (f : X → Y → R → K)
    {i : I → X} {j : I → Y} {r : I → R} {x y p : S}
    (hi : L.At x i) (hj : L.At y j) (hr : L.At p r) :
    Charge P L (fun a => f (i a) (j a) (r a)) (P.d x p * bits X + P.d y p * bits Y) := by
  have h : ((L.prod (.atom p Y)).prod (.atom p X)).At p
      (fun a => f a.2 a.1.2 (r a.1.1)) :=
    fun _ _ he => by dsimp only; rw [he.2 rfl, he.1.2 rfl, hr _ _ he.1.1]
  simpa only [zero_add] using
    ((at_charge P h).send (hi.pull (L.local_fst _))).send hj

def cost (x y z w p p' : S) (t u v : ℝ) :=
  t * (P.d x p + P.d y p') + u * (P.d z p + P.d w p') + v * P.d p p'

theorem cut [Fintype R] [Nonempty R] (f : Cut K X Y R) (x y z w p p' : S) :
    Charge P ((wl x y X).prod (wl z w Y)) f.eval
      (cost P x y z w p p' (bits X) (bits Y) (bits R)) := by
  let L := ((wl x y X).prod (wl z w Y)).prod (.atom p R)
  have hr : L.At p Prod.snd := fun _ _ h => h.2 rfl
  have hl := centered P f.left (i := fun a : Quad X Y × R => a.1.1.1)
    (j := fun a => a.1.2.1) (x := x) (y := z) (L := L)
    (fun _ _ h => h.1.1.1 rfl) (fun _ _ h => h.1.2.1 rfl) hr
  have hh := centered P f.right (L := L.prod (.atom p' R))
    (i := fun a => a.1.1.1.2) (j := fun a => a.1.1.2.2) (r := Prod.snd)
    (x := y) (y := w) (p := p')
    (fun _ _ h => h.1.1.1.2 rfl) (fun _ _ h => h.1.1.2.2 rfl) (fun _ _ h => h.2 rfl)
  convert (hl.mul (hh.send hr)).contract using 1
  · rfl
  · unfold cost; ring

theorem cut_rev [Fintype R] [Nonempty R] (f : Cut K X Y R) (x y z w p p' : S) :
    Charge P ((wl x y X).prod (wl z w Y)) (f.eval ∘ rev)
      (cost P x y w z p p' (bits X) (bits Y) (bits R)) :=
  (cut P f x y w z _ _).pull (f := rev) (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩)

end Cut

theorem crossing [Finite S] (x y z w : S) (t u δ : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hl : -(t^2+u^2) < δ) (hr : δ < t^2+u^2)
    (p p' m m' : S) :
    t * P.d x y + u * P.d z w ≤
      max (cost P x y z w p p' t u (Real.sqrt (t^2+u^2+δ)))
          (cost P x y w z m m' t u (Real.sqrt (t^2+u^2-δ))) := by
  obtain ⟨t',u',r,s,ht',hu',hr',hs,h⟩ := shifted K t u δ ht hu hl hr
  have cp (z w p p' : S) {v : ℝ} {v' : ℕ → ℝ} (hv : Tendsto v' atTop (𝓝 v)) :
      Tendsto (fun n => cost P x y z w p p' (t' n) (u' n) (v' n)) atTop
        (𝓝 (cost P x y z w p p' t u v)) :=
    ((ht'.mul_const _).add (hu'.mul_const _)).add (hv.mul_const _)
  rw [← add_zero (max _ _)]
  apply le_of_tendsto_of_tendsto ((ht'.mul_const _).add (hu'.mul_const _))
    (((cp z w p p' hr').max (cp w z m m' hs)).add
      (tendsto_const_nhds.div_atTop (a := P.width id) tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop 0, ht'.eventually_const_lt ht, hu'.eventually_const_lt hu,
    hr'.eventually_const_lt (Real.sqrt_pos.mpr (by linarith only [hl])),
    hs.eventually_const_lt (Real.sqrt_pos.mpr (by linarith only [hr])), h]
    with n hn ha hb hc hd he
  obtain ⟨X,Y,R,R',_,_,_,_,f,g,hX,hY,hR,hR',hw⟩ := he
  have := nonempty_of_bits_eq hn ha hX
  have := nonempty_of_bits_eq hn hb hY
  have := nonempty_of_bits_eq hn hc hR
  have := nonempty_of_bits_eq hn hd hR'
  have hq := (cut P f x y z w p p').add (cut_rev P g x y z w m m')
  rw [← hw] at hq
  change P ((Raw.edge K x y X).obj * (Raw.edge K z w Y).obj) ≤ _ at hq
  rw [P.mul (Raw.edge_ne K x y X) (Raw.edge_ne K z w Y), P.edge, P.edge, hX,hY,hR,hR'] at hq
  have hnp : 0 < (n : ℝ) := by positivity
  refine le_of_mul_le_mul_right ?_ hnp
  rw [add_mul (max _ _), div_mul_cancel₀ _ hnp.ne', max_mul_of_nonneg _ _ hnp.le]
  convert hq using 1
  · ring
  · unfold cost; ring_nf

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/NoFork.lean -/
section

/- # No fork from crossing

A discrete random walk argument.

Work with prices on finite sets. We have both

* stretch: ability to insert intermediate points
  (and even with joint convexity), and
* the metric crossing inequality.

Then intermediate points are necessarily unique (up to d=0).
Thus stretch yields joint convexity even for
existing intermediate points, giving geometry as in Hinge.

For uniqueness:

* Consider z,w on xy, not necessarily at the same fraction;
  paths xy can be different through z and w.
* If we can advance z by h to z' and w by h to w' toward y, claim

          2 d(z,w) ≤ d(z',w) + d(z,w').

  Indeed apply crossing between xy and zw, rates t and 1;
  shift bonds by δ=2tc (subleading to t²).
  Route with centers z,z' or w,w' depending on branch.
  Taking t large gives

          d(z,w) ≤ max {d(z',w)+hc, d(z,w')−hc}.

  But c was arbitrary.
* Thus also

          2 d(z,w)^2 ≤ d(z',w)^2 + d(z,w')^2.

* If z,w have i,j steps left respectively (distances ih,jh
  to y), this gives

          d(z,w)^2 ≤ h²((i−j)^2 + i+j)

  by induction (RHS harmonic in interior). At i=j can let h
  go to zero, so d=0 as required.

Port/adaptation notice: includes modifications of
Schanuel.Cube.Geodesic and TensorPrice.Labels.
Also compare unbalanced shifts in WireGeometry.Crossing. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing

open OAI.NumberTheory.Transcendence

open Tensor WireGeometry
open Schanuel TensorPrice
variable {K S T : Type} [Field K]

lemma between (p : Price K S) {x y z : S} {t : ℝ}
    (h : p.d x z ≤ t * p.d x y) (h' : p.d z y ≤ (1-t) * p.d x y) :
    Between p.d x y z t := by
  constructor <;> linarith only [PlacementMetric.triangle p x z y,h,h']

section

variable [Finite S]

omit [Finite S] in
lemma span [Finite T] (p : Price K S)
    (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      (∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)) ∧
      ∀ z, Between q.d (i (f z)) (i (g z)) z t := by
  obtain ⟨q, eq, h⟩ := stretch p i f g hf hg t ht
  refine ⟨q, eq, h, fun z => ?_⟩
  have d (x y) : q.d x y ≤ (1-t)*p.d (f x) (f y) + t*p.d (g x) (g y) := by
    rw [← Price.d_pull, ← Price.d_pull]
    exact h _
  have a := d (i (f z)) z
  have b := d z (i (g z))
  rw [hf,hg,PlacementMetric.d_self,mul_zero] at a b
  apply between <;> rw [← Price.d_pull q i (f z) (g z),eq]
  · simpa only [zero_add] using a
  · simpa only [add_zero] using b

lemma shift (p : Price K S) {x y z z' w w' : S} {h : ℝ} (hh : 0 < h)
    (hz : p.d x z + h + p.d z' y = p.d x y)
    (hw : p.d x w + h + p.d w' y = p.d x y)
    (ez : p.d z z' = h) (ew : p.d w w' = h) :
    2 * p.d z w ≤ p.d z' w + p.d z w' := by
  let c := (p.d z w' - p.d z' w)/2 / h
  have hc : c * h = (p.d z w' - p.d z' w)/2 := div_mul_cancel₀ _ hh.ne'
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let η := ε/2 / h
  have hη : 0 < η := by unfold η; positivity
  have eη : η * h = ε/2 := div_mul_cancel₀ _ hh.ne'
  obtain ⟨t,ht⟩ := exists_gt (max (2*|c|) (1/(2*η)))
  rw [max_lt_iff, div_lt_iff₀ (by positivity : 0 < 2*η)] at ht
  have t0 : 0 < t := lt_of_le_of_lt (by positivity) ht.1
  have ac : 2*c < t := by linarith only [ht.1, le_abs_self c]
  have bc : -(2*c) < t := by linarith only [ht.1, neg_le_abs c]
  have a : Real.sqrt (t^2+1^2+2*t*c) ≤ t+c+η := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith only [bc,t0,hη], by linarith only [ht.2, sq_nonneg (c+η)]⟩
  have b : Real.sqrt (t^2+1^2-2*t*c) ≤ t-c+η := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith only [ac,t0,hη], by linarith only [ht.2, sq_nonneg (-c+η)]⟩
  have le := crossing p x y z w t 1 (2*t*c) t0 zero_lt_one
    (by linarith only [mul_lt_mul_of_pos_left bc t0])
    (by linarith only [mul_lt_mul_of_pos_left ac t0]) z z' w w'
  unfold cost at le
  rw [ez,ew,PlacementMetric.d_self,PlacementMetric.d_self,p.d_symm y z',p.d_symm y w',p.d_symm w z'] at le
  rcases le_max_iff.mp le with l|l
  · rw [← hz] at l
    linarith only [l,hc,eη,mul_le_mul_of_nonneg_right a hh.le]
  · rw [← hw] at l
    linarith only [l,hc,eη,mul_le_mul_of_nonneg_right b hh.le]

def Arm (p : Price K S) (x y z : S) (a : ℝ) : Prop :=
  p.d x z + a = p.d x y ∧ p.d z y = a

omit [Finite S] in
lemma arm_pull (q : Price K T) (f : S → T) (x y z : S) (a : ℝ) :
    Arm (q.pull f) x y z a ↔ Arm q (f x) (f y) (f z) a := by
  simp only [Arm,Price.d_pull]

lemma advance (p : Price K S) {x y z : S} {a h : ℝ}
    (ha : 0 ≤ a) (hh : 0 < h) (hz : Arm p x y z (a+h)) :
    ∃ q : Price K (Option S), q.pull some = p ∧
      q.d (some z) none = h ∧ Arm q (some x) (some y) none a := by
  have hp : 0 < a+h := by positivity
  obtain ⟨q,rfl,_,b⟩ := span p some (·.getD z) (·.getD y)
    (fun _ => rfl) (fun _ => rfl) (t := h/(a+h))
    ⟨by positivity,(div_le_one hp).mpr (by linarith only [ha])⟩
  rw [arm_pull] at hz
  have k : Between q.d (some z) (some y) none (h/(a+h)) := b none
  rw [Between,hz.2,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne', add_sub_cancel_right] at k
  refine ⟨q,rfl,k.1,?_,k.2⟩
  linarith only [hz.1,k.1,k.2,PlacementMetric.triangle q (some x) none (some y),
    PlacementMetric.triangle q (some x) (some z) none]

lemma walk {h : ℝ} (hh : 0 < h) (n i j : ℕ) (hn : i+j ≤ n)
    (p : Price K S) {x y z w : S}
    (hz : Arm p x y z (i*h)) (hw : Arm p x y w (j*h)) :
    p.d z w ^ 2 ≤ ((i:ℝ)*h - j*h)^2 + ((i:ℝ)+j) * h^2 := by
  induction n using Nat.strong_induction_on generalizing i j S x y z w with
  | ind n ih =>
    cases i
    · simp only [Nat.cast_zero,zero_mul,zero_sub,neg_sq,zero_add] at hz ⊢
      apply le_add_of_le_of_nonneg _ (by positivity)
      apply pow_le_pow_left₀ (p.d_nonneg ..)
      apply (PlacementMetric.triangle p z y w).trans
      rw [hz.2,p.d_symm,hw.2,zero_add]
    cases j
    · simp only [Nat.cast_zero,zero_mul,sub_zero,add_zero] at hw ⊢
      apply le_add_of_le_of_nonneg _ (by positivity)
      apply pow_le_pow_left₀ (p.d_nonneg ..)
      apply (PlacementMetric.triangle p z y w).trans
      rw [hz.2,p.d_symm,hw.2,add_zero]
    rename_i i j
    have hz₀ := hz
    rw [Nat.cast_succ,add_mul,one_mul] at hz₀
    obtain ⟨p',rfl,ez,hz'⟩ := advance p (by positivity) hh hz₀
    rw [arm_pull] at hw hz
    have hw₀ := hw
    rw [Nat.cast_succ,add_mul,one_mul] at hw₀
    obtain ⟨q,rfl,ew,hw'⟩ := advance p' (by positivity) hh hw₀
    rw [Price.d_pull] at ez
    rw [arm_pull] at hw hz hz'
    rw [Price.d_pull,Price.d_pull]
    have a := ih (n-1) (by omega) i (j+1) (by omega) q hz' hw
    have b := ih (n-1) (by omega) (i+1) j (by omega) q hz hw'
    have s := shift q (x := some (some x)) (y := some (some y)) hh (ez := ez) (ew := ew)
      (by rw [hz'.2, ← hz.1,Nat.cast_succ]; ring)
      (by rw [hw'.2, ← hw.1,Nat.cast_succ]; ring)
    have avg {x y z : ℝ} (hz : 0 ≤ z) (h : 2*z ≤ x+y) :
        z^2 ≤ (x^2 + y^2)/2 := by
      linarith only [pow_le_pow_left₀ (by positivity) h 2, sq_nonneg (x-y)]
    refine ((avg (q.d_nonneg ..) s).trans (div_le_div_of_nonneg_right
      (add_le_add a b) (by norm_num))).trans_eq ?_
    push_cast
    ring

/- Uniqueness of intermediate points. -/
lemma noFork (p : Price K S) {x y z w : S} {t : ℝ}
    (hz : Between p.d x y z t) (hw : Between p.d x y w t) :
    p.d z w = 0 := by
  by_contra g
  have pos := lt_of_le_of_ne (p.d_nonneg ..) (Ne.symm g)
  have hp : 0 < p.d z y := by
    have a := PlacementMetric.triangle p z y w
    rw [p.d_symm y w,hw.2,← hz.2] at a
    linarith only [pos,a]
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * p.d z y ^ 2 / p.d z w ^ 2)
  have hn0 : 0 < (n:ℝ) := lt_trans (by positivity) hn
  rw [div_lt_iff₀ (by positivity)] at hn
  let h := p.d z y / n
  have e : n * h = p.d z y := mul_div_cancel₀ _ hn0.ne'
  have a : Arm p x y z (n*h) :=
    ⟨by rw [e,hz.1,hz.2]; ring,e.symm⟩
  have b : Arm p x y w (n*h) :=
    ⟨by rw [e,hw.1,hz.2]; ring, by rw [e,hw.2,hz.2]⟩
  have l := mul_le_mul_of_nonneg_left
    (walk (show 0 < h from div_pos hp hn0) (n+n) n n le_rfl p a b) hn0.le
  rw [← e] at hn
  linarith only [hn,l]

end

open Set

private lemma joint_finite [Finite S] [Finite T]
    (p : Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  obtain ⟨q, rfl, h, h'⟩ := span p Sum.inl (Sum.elim id a) (Sum.elim id b)
    (fun _ => rfl) (fun _ => rfl) ht
  have eq : q.pull (Sum.inl ∘ c) = q.pull Sum.inr := by
    apply PlacementMetric.pull_eq
    intro i
    have bet : Between q.d (.inl (a i)) (.inl (b i)) (.inl (c i)) t := by
      simpa only [Between, Price.d_pull] using hb i
    have bet' : Between q.d (.inl (a i)) (.inl (b i)) (.inr i) t := h' (.inr i)
    exact noFork q bet bet'
  rw [← Price.pull_comp, eq]
  specialize h (Obj.map Sum.inr x)
  rw [Obj.map_map, Obj.map_map] at h
  exact h

theorem joint (p : Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  rcases isEmpty_or_nonempty S with he|hne
  · rw [Subsingleton.elim a c, Subsingleton.elim b c]
    exact le_of_eq (by ring)
  obtain ⟨A, _, _, e, y, rfl⟩ := Cube.Geodesic.finite_source x
  let f := Sum.elim (a ∘ e) (Sum.elim (b ∘ e) (c ∘ e))
  have h := joint_finite (p.pull f) Sum.inl (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
    ht (fun i => by simp only [Between, Price.d_pull]; exact hb (e i)) y
  simp only [Price.pull_apply, Obj.map_map] at h ⊢
  exact h

theorem wires (p : Price K S) : WireLaws p.d where
  self := PlacementMetric.d_self p
  comm := p.d_symm
  triangle := PlacementMetric.triangle p
  convex a b z a' b' z' t ht hz hz' := by
    have d (x y : S) : p.d x y = (p.pull (cond · x y)).d true false := by
      rw [Price.d_pull]; rfl
    rw [d z z',d a a',d b b']
    exact joint p _ _ _ ht (fun i => by cases i; exact hz'; exact hz) _
  crossing x y z w t u δ ht hu hl hr a a' m m' := by
    have h := crossing (p.pull ![x,y,z,w,a,a',m,m']) 0 1 2 3 t u δ ht hu hl hr 4 5 6 7
    simp only [cost,Price.d_pull] at h
    exact h

theorem geometry (K : Type) [Field K] : Cube.Geodesic.Geometry K where
  wirelaws := wires
  compact := Price.compact
  stretch := stretch

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Hull.lean -/
section

-- Reuse substantial hull construction (private 'terms'),
-- not the public version with heavier prerequisites (TensorPrice.Laws).

/- # Complete hull and limits

Uses Cube.Geodesic (last step modified to not require Laws)
and CAT.UL. Use pointed limit to get both complete and
extension from any starting price; no iteration needed. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing

open OAI.NumberTheory.Transcendence

open Tensor WireGeometry
open Schanuel TensorPrice CAT
open Filter Topology
open scoped Classical

variable {K S T I J : Type} [Field K]

lemma tendsto_move {A : I → Type} (p : ∀ i, Price K (A i))
    (x : Obj K S) {l : Filter I} (f g : ∀ i, S → A i) {b : ℝ}
    (h : Tendsto (fun i => (p i).pull (f i) x) l (𝓝 b))
    (hg : ∀ s, Tendsto (fun i => (p i).d (f i s) (g i s)) l (𝓝 0)) :
    Tendsto (fun i => (p i).pull (g i) x) l (𝓝 b) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let t := r.lay.finite_supp.toFinset
  have u : Tendsto (fun i => (∑ s ∈ t, (p i).d (f i s) (g i s)) * bits r.X) l (𝓝 0) := by
    simpa using (tendsto_finsetSum t (fun s _ => hg s)).mul_const (bits r.X)
  refine h.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (.of_forall fun i => ?_) u)
  rw [Real.dist_eq,abs_sub_le_iff]
  have k := (p i).move r t (by simp [t])
  refine ⟨sub_le_iff_le_add'.mpr (k _ _), sub_le_iff_le_add'.mpr ((k _ (f i)).trans_eq ?_)⟩
  simp only [Price.pull_apply,(p i).d_symm]

lemma tendsto_place (p : Price K T) (x : Obj K S) {l : Filter I}
    (f : I → S → T) (g : S → T)
    (hg : ∀ s, Tendsto (fun i => p.d (f i s) (g s)) l (𝓝 0)) :
    Tendsto (fun i => p.pull (f i) x) l (𝓝 (p.pull g x)) :=
  tendsto_move (fun _ => p) x (fun _ => g) f tendsto_const_nhds
    (fun s => (hg s).congr (fun _ => p.d_symm ..))

/- Price limit with a chosen representing family. -/
lemma systemLimit (u : Ultrafilter I) {A : I → Type}
    (p : ∀ i, Price K (A i)) (f : ∀ i, S → A i)
    (d : S → S → ℝ)
    (h : ∀ a b, Tendsto (fun i => (p i).d (f i a) (f i b)) u (𝓝 (d a b))) :
    ∃ q : Price K S, q.d = d ∧
      ∀ {J : Type} (x : Obj K J) (g : J → S) (k : ∀ i, J → A i),
        (∀ j, Tendsto (fun i => (p i).d (f i (g j)) (k i j)) u (𝓝 0)) →
        Tendsto (fun i => (p i).pull (k i) x) u (𝓝 (q.pull g x)) := by
  simp_rw [← Price.d_pull] at h
  obtain ⟨q,tq⟩ := Price.ultralimit (fun a b => d a b + 1)
    (fun i => (p i).pull (f i)) u (fun a b => h a b (ge_mem_nhds (lt_add_one _)))
  refine ⟨q,funext fun a => funext fun b => ?_,?_⟩
  · exact tendsto_nhds_unique (((Price.continuous_d a b).tendsto q).comp tq) (h a b)
  · intro J x g k hk
    refine tendsto_move p x (fun i => f i ∘ g) _ ?_ hk
    simp_rw [Price.pull_comp]
    exact ((Price.continuous_eval (Obj.map g x)).tendsto q).comp tq

lemma extendDense [MetricSpace T] (p : Price K S) (e : S → T)
    (he : DenseRange e) (hd : ∀ a b, dist (e a) (e b) = p.d a b) :
    ∃ q : Price K T, q.d = dist ∧ q.pull e = p := by
  have (a : T) : ∃ f : ℕ → S, Tendsto (fun n => e (f n)) (hyperfilter ℕ) (𝓝 a) := by
    obtain ⟨g,hg,t⟩ := mem_closure_iff_seq_limit.mp (he a)
    choose f eq using hg
    rw [← funext eq] at t
    exact ⟨f,t.mono_left Nat.hyperfilter_le_atTop⟩
  choose f h using this
  obtain ⟨q,d,tq⟩ := systemLimit (hyperfilter ℕ) (fun _ => p)
    (fun n a => f a n) dist (fun a b => by simp_rw [← hd]; exact (h a).dist (h b))
  refine ⟨q,d,Price.ext fun x => ?_⟩
  refine tendsto_nhds_unique (tq x e (fun _ => id) (fun j => ?_)) ?_
  · simp_rw [← hd]
    exact tendsto_iff_dist_tendsto_zero.mp (h (e j))
  · simpa only [Price.pull_apply,Obj.map_id] using tendsto_const_nhds

lemma ul (u : Ultrafilter I) {A : I → Type} [∀ i, MetricSpace (A i)]
    (o : ∀ i, A i) (p : ∀ i, Price K (A i))
    (hd : ∀ i, (p i).d = dist) :
    ∃ q : Price K (UL u o), q.d = dist ∧
      ∀ {J : Type} (x : Obj K J) (k : ∀ i, J → A i) (g : J → UL u o),
        (∀ j, UL.Lim (fun i => k i j) (g j)) →
        Tendsto (fun i => (p i).pull (k i) x) u (𝓝 (q.pull g x)) := by
  obtain ⟨q,d,tq⟩ := systemLimit u p (fun i (a : UL u o) => a.rep i) dist
    (fun a b => by simp_rw [hd]; exact a.lim_rep.dist b.lim_rep)
  exact ⟨q,d, fun x k g h => tq x g k
    (fun j => by simp_rw [hd]; simpa using (g j).lim_rep.dist (h j))⟩

local instance instGeometry :
    ∀ (K : Type) [inst : Field K], Cube.Geodesic.Geometry K :=
  @geometry

private lemma finiteHull [Finite S] [Nonempty S] (p : Price K S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT.Space X)
      (p' : Price K X) (f : S → X), p'.d = dist ∧ p'.pull f = p := by
  obtain ⟨q,he,h⟩ := Cube.Geodesic.terms p
  obtain ⟨X,_,f,r,d,surj,rfl⟩ := PlacementMetric.separate q
  have b : CAT.Space X := Cube.Geodesic.space_of_segments r d (by
    intro x y t
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    refine ⟨f (.join x y t),?_⟩
    have k : Between (r.pull f).d x y (.join x y t) t := h (.join x y t)
    simpa only [Between,Price.d_pull,d] using k)
  exact ⟨X,_,b,r,f ∘ Cube.Geodesic.Term.leaf,d, by rw [Price.pull_comp,he]⟩

private lemma approximate [Nonempty S] (p : Price K S) (s : Finset S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT.Space X)
      (p' : Price K X) (f : S → X), p'.d = dist ∧
      ∀ x : Obj K S, x.supp ⊆ s → p'.pull f x = p x := by
  let i : Option s → S := fun a => a.elim Classical.ofNonempty Subtype.val
  let g : S → Option s := fun a => if h : a ∈ s then some ⟨a,h⟩ else none
  have h : Set.EqOn (i ∘ g) id s := fun _ ha => by simp [i,g,Finset.mem_coe.mp ha]
  obtain ⟨X,_,_,r,f,d,e⟩ := finiteHull (p.pull i)
  refine ⟨X,_,inferInstance,r,f ∘ g,d, fun x hx => ?_⟩
  rw [Price.pull_comp,e,← Price.pull_comp,Price.pull_apply,
    Obj.map_congr (h.mono hx),Obj.map_id]

theorem hull (p : Price K S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : CAT.Space X)
      (r : Price K X) (f : S → X), r.d = dist ∧ r.pull f = p := by
  cases isEmpty_or_nonempty S
  · refine ⟨Empty,inferInstance,inferInstance,⟨by simp⟩,0,isEmptyElim,funext fun a => isEmptyElim a,?_⟩
    exact Price.ext fun x => (p.empty_sites x).symm
  let l : Filter (Finset S × ℕ) := atTop ×ˢ atTop
  let u := Ultrafilter.of l
  have hu : (u : Filter _) ≤ l := Ultrafilter.of_le l
  have : UL.Free u := ⟨Prod.snd,tendsto_snd.mono_left hu⟩
  choose X met cat r f d e using fun i : Finset S × ℕ => approximate p i.1
  have ev (x) : Tendsto (fun i => (r i).pull (f i) x) u (𝓝 (p x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_fst.mono_left hu).eventually
      (eventually_ge_atTop x.finite_supp.toFinset)] with i hi
    exact (e i x ((by simp : x.supp ⊆ (↑x.finite_supp.toFinset : Set S)).trans hi)).symm
  have near (a b) : UL.Near u (fun i => f i a) (fun i => f i b) := by
    apply UL.Near.of_tendsto (a := p.d a b)
    simp_rw [← d,← Price.d_pull]
    exact ev _
  let o : S := Classical.ofNonempty
  obtain ⟨q,hq,tq⟩ := ul u (fun i => f i o) r d
  refine ⟨_,inferInstance,inferInstance,inferInstance,q,fun a => (near a o).pt,hq,Price.ext fun x => ?_⟩
  exact tendsto_nhds_unique (tq x f _ (fun a => (near a o).lim_pt)) (ev x)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Convexity.lean -/
section

/- # Spatial results

Passage between `Rates` and TensorPrice prices with optional modularity. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor WireGeometry
open Schanuel TensorPrice
open Filter Topology
open scoped Classical

variable {K F S T I : Type} [Field K] [Field F]

def back (σ : K →+* F) (p : Price F S) : Rates K S :=
  ⟨fun x => p (Obj.base σ x), (Full.rates p).base σ⟩

lemma back_obj (σ : K →+* F) (p : Price F S) (x : Obj K S) :
    back σ p x = p (Obj.base σ x) := rfl

lemma back_place (σ : K →+* F) (p : Price F S) (f : T → S) (x : Obj K T) :
    back σ p (Obj.map f x) = back σ (p.pull f) x := by
  rw [back_obj,back_obj,Price.pull_apply,Obj.map_base]

lemma back_d (σ : K →+* F) (p : Price F S) :
    (back σ p).d = p.d := by
  funext a b; rw [Rates.d,back_obj,← Raw.base_obj,Raw.base_edge]; rfl

lemma back_dist (σ : K →+* F) [MetricSpace S] (p : Price F S) (e : p.d = dist)
    (f : T → S) (a b : T) :
    dist (f a) (f b) = (back σ (p.pull f)).d a b := by rw [back_d,Price.d_pull,e]

lemma Rates.back (p : Rates K S) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E) (q : Price E S),
      p = TensorRate.back σ q := by
  obtain ⟨E,_,σ,_,_,q,h⟩ := p.big
  exact ⟨E,_,σ,q,Subtype.ext (funext fun x => (h x).symm)⟩

/- Select an extension allowing modularity where needed. -/
lemma service [ModularLaws] (K : Type) [Field K] (m : Prop) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E),
      (∀ {S : Type} (p : Rates K S), (m → IsModRates p) →
        ∃ q : Price E S, p = back σ q) ∧
      (∀ {S : Type} (q : Price E S), m → IsModRates (back σ q)) := by
  by_cases hm : m
  · refine ⟨K,_,RingHom.id _, ?_,?_⟩
    · intro S p h
      have a := (ModularLaws.system _).mpr (h hm)
      refine ⟨⟨_,a⟩,Subtype.ext (funext fun x => ?_)⟩
      exact congrArg (fun y => p y) (base_id x).symm
    · intro S q _
      rw [← ModularLaws.system]
      exact price_id ⟨q,fun _ => rfl⟩
  · obtain ⟨E,_,σ,nf,_⟩ := exists_big K
    refine ⟨E,_,σ,?_,fun _ e => (hm e).elim⟩
    intro S p _
    obtain ⟨q,g⟩ := p.2.lift σ nf
    exact ⟨q,Subtype.ext (funext fun x => (g x).symm)⟩

lemma serve [ModularLaws] (p : Rates K S) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E) (q : Price E S),
      p = back σ q ∧
      (∀ {T : Type} (r : Price E T), IsModRates p → IsModRates (back σ r)) := by
  obtain ⟨E,_,σ,g,h⟩ := service K (IsModRates p)
  obtain ⟨q,e⟩ := g p id
  exact ⟨E,_,σ,q,e,h⟩

theorem priceHull : PriceHull where
  hull := Crossing.hull
  joint p x f g h _ ht a b := Crossing.joint p f g h ht (fun i => Crossing.between p (a i) (b i)) x

theorem jointConvexity [PriceHull] : JointConvexity := by
  intro K S T _ p x f g h t ht a b
  obtain ⟨E,_,σ,q,rfl⟩ := p.back
  rw [back_d] at a b
  simp only [back_obj,← Obj.map_base]
  exact PriceHull.joint q _ f g h t ht a b

local instance instCrossingGeometry :
    ∀ (K : Type) [inst : Field K], Cube.Geodesic.Geometry K :=
  @Crossing.geometry

lemma cn (p : Price K S) (a b c z : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hac : p.d a c ≤ t*p.d a b) (hbc : p.d b c ≤ (1-t)*p.d a b) :
    p.d z c ^ 2 ≤ (1-t)*p.d z a^2 + t*p.d z b^2 - t*(1-t)*p.d a b^2 := by
  -- As in Cube.Geodesic.space_of_segments
  let f : Fin 4 → S := ![a,b,c,z]
  have g : (Cube.Geodesic.family K).good (fun i j => p.d (f i) (f j)) :=
    ⟨p.pull f,Cube.Geodesic.dist_pull p f⟩
  rw [p.d_symm z c,p.d_symm z a,p.d_symm z b]
  exact (Cube.Geodesic.family K).cat (x := 0) (y := 1) (o := 2) g ht
    (Crossing.between p hac (by rwa [p.d_symm])) 3

theorem spatialCAT : SpatialCAT where
  cn p a b c z _ ht h k := by
    obtain ⟨_,_,_,q,rfl⟩ := p.back
    rw [back_d] at h k ⊢
    exact TensorRate.cn q a b c z ht h k
  space p e h := by
    obtain ⟨_,_,_,q,rfl⟩ := p.back
    rw [back_d] at e
    rw [← e] at h
    apply Cube.Geodesic.space_of_segments q e
    intro a b t
    rw [← e]
    obtain ⟨c,hac,hbc⟩ := h a b t t.2
    exact ⟨c,Crossing.between q hac (by rwa [q.d_symm])⟩

theorem spatialExtension [ModularLaws] [PriceHull] : SpatialExtension := by
  intro K S _ p
  obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
  obtain ⟨T,_,_,_,r,f,d,rfl⟩ := PriceHull.hull q
  exact ⟨T,_,inferInstance,inferInstance,back σ r,f,(back_d ..).trans d,
    back_dist _ _ d f, back_place σ r f, h r⟩

open CAT in
theorem spatialStability [ModularLaws] : SpatialStability where
  pull p f := by
    obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
    exact ⟨back σ (q.pull f),fun x => (back_place ..).symm,h _⟩
  separate p := by
    obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
    obtain ⟨T,_,f,r,d,surj,rfl⟩ := PlacementMetric.separate q
    exact ⟨T,_,back σ r,f,(back_d ..).trans d,surj,
      back_dist _ _ d f, back_place σ r f,h _⟩
  scale p r hr := by
    obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
    exact ⟨back σ (q.scale r hr),fun _ => rfl,fun _ _ => rfl,h _⟩
  completion p e de d := by
    obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
    rw [back_d] at d
    obtain ⟨r,dr,rfl⟩ := Crossing.extendDense q e de d
    refine ⟨back σ r,(back_d ..).trans dr,h _,back_place σ r e,?_⟩
    intro I J x l f g hg
    simp only [back_obj,← Obj.map_base,Price.pull_apply,Obj.map_map]
    exact Crossing.tendsto_place r (Obj.base σ x) (fun i => e ∘ f i) g
      (fun j => by rw [dr]; exact tendsto_iff_dist_tendsto_zero.mp (hg j))
  ultralimit {K I} _ u S _ o p hp := by
    obtain ⟨_,_,σ,g,h⟩ := service K (∀ i, IsModRates (p i))
    choose q eq using fun i => g (p i) (fun m => m i)
    obtain ⟨r,d,t⟩ := Crossing.ul u o q (fun i => by rw [← back_d σ,← eq,hp])
    let e (x : NearCenter u o) := UL.Near.pt x.prop
    have lim (x) : UL.Lim x.val (e x) := UL.Near.lim_pt x.prop
    refine ⟨_,inferInstance,e,back σ r,(back_d ..).trans d,h _,?_,
      fun a b => (lim a).dist (lim b),?_⟩
    · intro a
      obtain ⟨x,hx,g⟩ := UL.exists_lim a
      exact ⟨⟨x,hx⟩,g⟩
    · intro J x f
      simp only [eq,back_obj,← Obj.map_base]
      exact t (Obj.base σ x) (fun i j => (f j).val i) _ (fun j => lim (f j))

lemma widen [Finite S] (p : Price K S) (a b : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K (Option S), q.pull some = p ∧
      Between q.d (some a) (some b) none t ∧ q.width id = p.width id := by
  obtain ⟨q,rfl,h,k⟩ := Crossing.span p some (·.getD a) (·.getD b)
    (fun _ => rfl) (fun _ => rfl) ht
  refine ⟨q,rfl,k none,le_antisymm ?_ ?_⟩
  · refine (h _).trans ?_
    let z := q.pull some
    change (1-t)*(z.pull (Option.getD · a)).width id + t*(z.pull (Option.getD · b)).width id ≤ z.width id
    rw [z.width_pull,z.width_pull]
    have bound (f : Option S → S) : z.width f ≤ z.width id := z.width_mono (by simp)
    refine (add_le_add (mul_le_mul_of_nonneg_left (bound _) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (bound _) ht.1)).trans_eq ?_
    ring
  · rw [Price.width_pull]; exact q.width_mono (by simp)

theorem segmentInsertion [ModularLaws] : SegmentInsertion := by
  intro K S _ _ _ φ m a b t ht
  obtain ⟨p,w,e⟩ := (ModularLaws.normalized φ).mp m
  obtain ⟨q,rfl,g,wq⟩ := widen p a b ht
  let ψ : Point K (Option S) := ⟨q.ρ,Full.isPoint q (wq.trans w)⟩
  have d : ψ.d = q.d := funext fun a => funext fun b => Full.log q _
  have d' : φ.d a b = q.d (some a) (some b) := by
    rw [Point.d,← e,Full.log,← Price.d_pull]; rfl
  refine ⟨ψ,(ModularLaws.normalized ψ).mpr ⟨q,wq.trans w,fun _ => rfl⟩,?_,?_⟩
  · intro x
    rw [← e]
    change q.ρ _ = _
    simp [Price.ρ]
  · rw [d,d',q.d_symm (some b)]
    exact g

theorem scalingLaws [ModularLaws] : ScalingLaws where
  nonneg p _ := by obtain ⟨_,_,_,q,rfl⟩ := p.back; exact q.nonneg _
  zero p := by obtain ⟨_,_,_,q,rfl⟩ := p.back; rw [back_obj,map_zero,q.zero]
  mul p x y hx hy := by
    obtain ⟨_,_,σ,q,rfl⟩ := p.back
    rw [back_obj,map_mul]
    exact q.mul (base_ne σ hx) (base_ne σ hy)
  res p _ _ h := by obtain ⟨_,_,σ,q,rfl⟩ := p.back; exact q.res (h.base σ)
  pure p _ L t h := by
    obtain ⟨_,_,σ,q,rfl⟩ := p.back
    exact q.pure_cost (Raw.of L (σ ∘ t)) (h.hom σ)
  scale φ a ha := by
    refine ⟨⟨_,φ.atWidth_rates ha⟩,fun _ => rfl,φ.bit_width a,fun h => ?_⟩
    rw [← ModularLaws.system,ModularLaws.finite]
    rcases ha.eq_or_lt with rfl|ha
    · exact Or.inl (fun _ => zero_mul _)
    exact Or.inr ⟨φ,h,a,ha,fun _ => rfl⟩
  normalize {K S I} _ _ _ p f := by
    let q := fun x => p (Obj.map f x)
    have h : (∀ x, q x = 0) ∨ ∃ (φ : Point K I) (a : ℝ), 0 < a ∧
        (∀ x, q x = a * Real.logb 2 (φ x)) ∧ (IsModRates p → φ.Modular) := by
      by_cases m : IsModRates p
      · let v : Price K S := ⟨_,(ModularLaws.system _).mpr m⟩
        rcases (ModularLaws.finite q).mp (v.pull f).spec with h|⟨φ,hφ,a,ha,h⟩
        · exact Or.inl h
        exact Or.inr ⟨φ,a,ha,h,fun _ => hφ⟩
      rcases (finite_rates q).mpr (p.is_pull f) with h|⟨φ,a,ha,h⟩
      · exact Or.inl h
      exact Or.inr ⟨φ,a,ha,h,fun e => (m e).elim⟩
    have w : p.width f = q (coin K I) := by
      unfold q coin
      rw [← Raw.map_obj,Raw.map_label]
      rfl
    rcases h with h | ⟨φ,a,ha,g,d⟩
    · exact Or.inl ⟨w.trans (h _),h⟩
    · rw [w,g,show a * Real.logb 2 (φ (coin K I)) = a from φ.bit_width a]
      exact Or.inr ⟨ha,φ,g,d⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Entropy.lean -/
section

/- # Entropy of readable labels

As in 4.1, copy the label and invoke directness in a type class of words.
Here we obtain power superadditivity by summing across all type classes;
entropy then by convexity.

Word argument modified/adapted from the ones for full labels:
`Tensor.Flat.Profile`, `Schanuel.ThermalPrice.Words`. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

namespace Reader

open Real

variable {K S A X J : Type} [Field K] [Finite X] [Fintype J] [Nonempty J]
  [Finite A] [Nonempty A]

abbrev obj (L : Layout S X) (u : X → K) : Obj K S := (Raw.of L u).obj

variable (p : Price K S) (L : Layout S X) (t : J → X → K)
  (a : A → S)

/- Keep part of a sum by projecting at a reader. -/
lemma part {s : S} (r : Reads L t s) {I : Type} [Fintype I]
    (e : I → J) (he : Function.Injective e) :
    (obj L (∑ j, t j)).Res (obj L (∑ i, t (e i))) := by
  obtain ⟨d,loc,h⟩ := r.decode
  let c j : K := if j ∈ Set.range e then 1 else 0
  have eq : (∑ i, t (e i)) = fun x => (∑ j, t j) x * c (d x) := by
    ext x
    simp only [Finset.sum_apply, Finset.sum_mul]
    apply Fintype.sum_of_injective e he
    · intro j hj
      by_cases z : t j x = 0
      · simp [z]
      rw [h _ _ z, show c j = 0 from ite_eq_right hj, mul_zero]
    · intro i
      by_cases z : t (e i) x = 0
      · simp [z]
      simp [h _ _ z, c]
  rw [eq]
  exact Obj.res_obj.mpr (Layout.res_mul _ (loc.then_apply c).pure)

lemma single {s : S} (r : Reads L t s) (j : J) :
    (obj L (∑ j, t j)).Res (obj L (t j)) := by
  simpa using part L t r (fun _ : Unit => j) (Function.injective_of_subsingleton _)

lemma award (r : J → ℝ) (pos : ∀ j, 0 ≤ r j) {w : ℝ} (hw : 0 < w)
    (j : J) (e : ∀ i, r i = r j) :
    ∑ i, r i ^ w⁻¹ = (r j * 2 ^ (w * bits J)) ^ w⁻¹ := by
  rw [mul_rpow (pos _) (by positivity), ← rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_right_comm, mul_inv_cancel₀ hw.ne', one_mul, rpow_bits, mul_comm,
    ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i _ => by rw [e i]

variable [LabelCopyBound] [Infinite K]

lemma uniform
    (r : ∀ i, Reads L t (a i)) (wa : 0 < p.width a)
    (eq : ∀ i j, p.ρ (obj L (t i)) = p.ρ (obj L (t j))) :
    (∑ j, p.ρ (obj L (t j)) ^ (p.width a)⁻¹) ≤
      p.ρ (obj L (∑ j, t j)) ^ (p.width a)⁻¹ := by
  let : Finite L.supp := L.finite_supp
  let B := A ⊕ L.supp
  let b : B → S := Sum.elim a Subtype.val
  have inc : Set.range a ⊆ Set.range b := fun _ ⟨i,h⟩ => ⟨.inl i,h⟩
  have wb := wa.trans_le (p.width_mono inc)
  let j : J := Classical.ofNonempty
  rw [award _ (fun _ => p.nonneg_ρ _) wa j (fun i => eq i j)]
  apply rpow_le_rpow (mul_nonneg (p.nonneg_ρ _) (by positivity)) _ (by positivity)
  by_cases z : obj L (t j) = 0
  · simpa [z] using p.nonneg_ρ (obj L (∑ i, t i))
  -- Direct sum after copying.
  let H := Layout.shared b J
  let f i : (B → J) → K := fun y => if y = fun _ => i then 1 else 0
  let u i := tmul (t i) (f i)
  have cost (i : J) : p.ρ (obj H (f i)) = 1 := by
    have nz : obj H (f i) ≠ 0 :=
      Raw.obj_ne.mpr fun h => by simpa [f] using congrFun h (fun _ => i)
    rw [p.ρ_of nz,p.pure_cost _ (Layout.pure_eq H.local_id (H.local_const _ _)),rpow_zero]

  have drop (i : J) : p.ρ (obj (L.prod H) (u i)) = p.ρ (obj L (t i)) := by
    rw [show obj (L.prod H) (u i) = obj L (t i) * obj H (f i) from
        Raw.prod_obj (Raw.of L (t i)) (Raw.of H (f i)),
      p.ρ_mul, cost, mul_one]
  have support : (L.prod H).supp ⊆ Set.range b := by
    refine (L.supp_prod _).trans (Set.union_subset
      (fun s h => ⟨.inr ⟨s,h⟩, rfl⟩)
      ((Layout.supp_pi _).trans (Set.iUnion_subset fun i => ?_)))
    exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
  have read (k) : Reads (L.prod H) u (b k) := by
    rintro i m ⟨x,y⟩ ⟨z,v⟩ hx hz h
    have hy : y = fun _ => i := by
      by_contra w
      exact hx (by simp [u,f,w])
    have hv : v = fun _ => m := by
      by_contra w
      exact hz (by simp [u,f,w])
    have g : y k = v k := h.2 k rfl
    rwa [hy,hv] at g
  let o := (stamp L t b).obj
  have bonus : p.ρ o = p.ρ (obj L (t j)) * 2 ^ (p.width b * bits J) := by
    have key := Full.direct p _ _ b support read
    change SoftEq _ (p.ρ o) (fun i => p.ρ (obj (L.prod H) (u i))) at key
    simp only [SoftEq, ite_eq_left wb, drop] at key
    rw [award _ (fun _ => p.nonneg_ρ _) wb j (fun i => eq i j)] at key
    exact (rpow_left_inj (p.nonneg_ρ _) (mul_nonneg (p.nonneg_ρ _) (by positivity))
      (inv_ne_zero wb.ne')).mp key
  -- The bonus at width b less copy cost leaves the width-a bonus.
  have cheap := LabelCopyBound.copy p L t a b r
  rw [show p.width (Sum.elim a b) = p.width b by
    apply le_antisymm
    · exact p.width_mono (by rw [Set.Sum.elim_range]; exact Set.union_subset inc Set.Subset.rfl)
    · exact p.width_mono fun _ ⟨i,h⟩ => ⟨.inr i,h⟩] at cheap
  have no : o ≠ 0 := by
    intro h
    rw [h,p.ρ_zero] at bonus
    exact (mul_pos (p.pos_ρ z) (by positivity)).ne bonus
  have total := (single _ _ (r Classical.ofNonempty) j).ne z
  rw [p.ρ_of no, p.ρ_of z, ← rpow_add (by norm_num : (0:ℝ) < 2)] at bonus
  change p o ≤ p (obj L _) + _ at cheap
  rw [(rpow_right_inj (by norm_num : (0:ℝ) < 2) (by norm_num)).mp bonus] at cheap
  rw [p.ρ_of z, p.ρ_of total, ← rpow_add (by norm_num : (0:ℝ) < 2)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [cheap])

lemma power
    (r : ∀ i, Reads L t (a i)) (wa : 0 < p.width a) :
    (∑ j, p.ρ (obj L (t j)) ^ (p.width a)⁻¹) ≤
      p.ρ (obj L (∑ j, t j)) ^ (p.width a)⁻¹ := by
  let w := (p.width a)⁻¹
  let T := ∑ j, t j
  have nn := rpow_nonneg (p.nonneg_ρ (obj L T)) w
  refine Flat.Profile.le_of_slow J nn zero_le_one fun n => ?_
  let W := Fin n → J
  let M := L.pow n
  let x (f : W) := tpi (fun i => t (f i))
  let c f := p.ρ (obj M (x f))
  have prod (z : Fin n → X → K) :
      p.ρ (obj M (tpi z)) = ∏ i, p.ρ (obj L (z i)) := by
    rw [← p.ρ_prod]
    exact congrArg _ (Raw.pi_obj (fun i => Raw.of L (z i)))
  have prodc f : c f = ∏ i, p.ρ (obj L (t (f i))) := prod _
  have pool : (∑ j, p.ρ (obj L (t j)) ^ w) ^ n = ∑ f, c f ^ w := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      finsetProd_rpow _ _ (fun _ _ => p.nonneg_ρ _), ← prodc] using
      Fintype.prod_sum (fun (_ : Fin n) j => p.ρ (obj L (t j)) ^ w)

  have cost : p.ρ (obj M (∑ f, x f)) = p.ρ (obj L T) ^ n := by
    rw [show (∑ f, x f) = tpi (fun _ : Fin n => T) by
      ext; simp [x,T,W,Fintype.prod_sum], prod]
    simp
  have read (i) : Reads M x (a i) := by
    intro f g y z hy hz h
    simp [x, Finset.prod_eq_zero_iff] at hy hz
    exact funext (fun j => r i _ _ _ _ (hy j) (hz j) (h j))
  -- Group by word type. Within each group prices coincide,
  -- so we can apply the uniform case.
  rw [pool, ← Fintype.sum_fiberwise wordType, one_mul, rpow_bits, mul_comm,
    ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun d _ => ?_
  let e : {f : W // wordType f = d} → W := Subtype.val
  rcases isEmpty_or_nonempty {f : W // wordType f = d} with _|_
  · rw [Fintype.sum_empty]; exact pow_nonneg nn _
  refine le_trans (uniform p M (fun j => x (e j)) a
    (fun i _ _ _ _ hy hz h => Subtype.ext (read i _ _ _ _ hy hz h)) wa ?_) ?_
  · intro f g
    obtain ⟨σ,hs⟩ := perm_of_wordType_eq (f.property.trans g.property.symm)
    change c f = c g
    rw [prodc,prodc]
    exact Fintype.prod_equiv σ _ _ (fun j => by rw [hs])
  · rw [Flat.Profile.pow_rpow_comm (p.nonneg_ρ _), ← cost]
    exact rpow_le_rpow (p.nonneg_ρ _) (p.ρ_res
      (part M x (read Classical.ofNonempty) e Subtype.val_injective)) (inv_pos.mpr wa).le

lemma entropy
    (r : ∀ i, Reads L t (a i))
    (w : J → ℝ) (nn : ∀ j, 0 ≤ w j) (one : (∑ j, w j) = 1)
    (nz : ∀ j, 0 < w j → obj L (t j) ≠ 0) :
    p.width a * (-(∑ j, w j * logb 2 (w j))) + ∑ j, w j * p (obj L (t j))
      ≤ p (obj L (∑ j, t j)) := by
  have mono := single L t (r Classical.ofNonempty)
  rcases (p.width_nonneg a).eq_or_lt with z|wa
  · rw [← z,zero_mul,zero_add]
    exact le_trans (Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (p.res (mono j)) (nn j))) (by rw [← Finset.sum_mul, one, one_mul])
  let T := obj L (∑ j, t j)
  let c := log 2 * (p.width a)⁻¹
  let rj j := p (obj L (t j)) * c - log (w j)
  have l := log_pos (by norm_num : (1:ℝ) < 2)
  have eq {x} (z : x ≠ 0) : p.ρ x ^ (p.width a)⁻¹ = exp (p x * c) := by
    rw [p.ρ_of z, ← rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_left_comm]

  have jensen : (∑ j, w j * rj j) ≤ p T * c := by
    rw [← exp_le_exp]
    calc
      _ ≤ ∑ j, w j * exp (rj j) :=
        convexOn_exp.map_sum_le (fun j _ => nn j) one (fun _ _ => Set.mem_univ _)
      _ ≤ p.ρ T ^ (p.width a)⁻¹ := le_trans (Finset.sum_le_sum (fun j _ => by
        rcases (nn j).eq_or_lt with h|h
        · rw [← h, zero_mul]
          exact rpow_nonneg (p.nonneg_ρ _) _
        unfold rj
        rw [exp_sub, exp_log h, mul_div_cancel₀ _ h.ne', eq (nz j h)]
      )) (power p L t a r wa)
      _ ≤ _ := by
        by_cases z : T = 0
        · rw [z,p.ρ_zero, zero_rpow (by positivity)]; positivity
        exact (eq z).le
  apply le_of_mul_le_mul_right _ (by unfold c; positivity : 0 < c)
  refine le_trans ?_ jensen
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  unfold rj logb c
  apply le_of_eq
  field_simp
  ring

end Reader

theorem entropyCopyLaw [LabelCopyBound] : CopyLaw := by
  intro K S X J A _ _ _ _ _ _ p L t a r
  dsimp only
  refine ⟨fun b => Rates.copy_cost p L t a b r, ?_⟩
  intro w nn nz one
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  simp_rw [Rates.width, ← g.width, ← g _]
  rw [base_sum]
  exact Reader.entropy q L _ a (fun i => (r i).field σ) w nn one
    (fun j h => base_ne σ (show Reader.obj L (t j) ≠ 0 from Raw.obj_ne.mpr (nz j h)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Triangle.lean -/
section

/- # Width on triples

As referenced in the proof of Lemma 4.3, use coordinate restriction
with a Behrend set. Standard triangle construction; compare mathlib
`Combinatorics.Extremal.RuzsaSzemeredi`. Thus we don't need
degeneration for this (compare OAI/LinearAlgebra/SpectralBooks/
TriangleSemiperimeter for its formalism, Tensor/Price/Width over ℂ). -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice
open scoped Classical

variable {K S : Type} [Field K]

namespace Triple

lemma pull {n : ℕ} {s : Finset ℕ}
    (hn : s ⊆ Finset.range n) (free : ThreeAPFree (s : Set ℕ))
    (a : Fin 3 → S) :
    let W := Fin (3*n)
    ((Raw.edge K (a 0) (a 1) W).obj * (Raw.edge K (a 1) (a 2) W).obj *
      (Raw.edge K (a 2) (a 0) W).obj).Res
      (Raw.label K a (Fin n × s)).obj := by
  intro W
  rw [← Raw.prod_obj, ← Raw.prod_obj, Obj.res_obj]
  let V := Fin n × s
  have short (i : V) : i.2.val < n := Finset.mem_range.mp (hn i.2.property)
  let b (i : V) : W := ⟨i.1, by omega⟩
  let c (i : V) : W := ⟨i.1.val + i.2.val, by have := short i; omega⟩
  let d (i : V) : W := ⟨i.1.val + 2*i.2.val, by have := short i; omega⟩
  let u := ((Raw.edge K (a 0) (a 1) W).prod (Raw.edge K (a 1) (a 2) W)).prod
    (Raw.edge K (a 2) (a 0) W)
  change u.lay.Res u.val (Layout.shared a V) (shared _ _ _)
  let f (x : Fin 3 → V) : u.X := (((b (x 0),b (x 1)),(c (x 1),c (x 2))),d (x 2),d (x 0))
  have valid (x : Fin 3 → V) :
      (b (x 0) = b (x 1) ∧ c (x 1) = c (x 2) ∧ d (x 2) = d (x 0)) ↔
      ∀ i j, x i = x j := by
    refine ⟨?_,fun h => ⟨congrArg _ (h ..), congrArg _ (h ..), congrArg _ (h ..)⟩⟩
    simp only [b, c, d, W, Fin.mk.injEq]
    rintro ⟨e₀,e₁,e₂⟩
    have e := free (x 1).2.property (x 0).2.property (x 2).2.property (by omega)
    have q (i) : x i = x 0 := by
      apply Prod.ext
      · apply Fin.ext; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> omega
      apply Subtype.ext; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> omega
    exact fun i j => (q i).trans (q j).symm
  have eq : shared (Fin 3) V K = fun x => u.val (f x) := by
    funext x
    change _ = wire W K (b (x 0),b (x 1)) * wire W K (c (x 1),c (x 2)) *
      wire W K (d (x 2),d (x 0))
    simp only [wire, ite_mul, one_mul, zero_mul, ← ite_and, and_assoc, valid, shared]
    split_ifs <;> rfl
  rw [eq]
  refine Layout.res_pull _ (fun _ _ _ h => ?_)
  exact ⟨⟨⟨fun e => congrArg b (h 0 e), fun e => congrArg b (h 1 e)⟩,
    fun e => congrArg c (h 1 e), fun e => congrArg c (h 2 e)⟩,
    fun e => congrArg d (h 2 e), fun e => congrArg d (h 0 e)⟩

open Real Filter Topology

lemma tri (p : Price K S) (a : Fin 3 → S) :
    2 * p.width a ≤ p.d (a 0) (a 1) + p.d (a 1) (a 2) + p.d (a 2) (a 0) := by
  let D := p.d (a 0) (a 1) + p.d (a 1) (a 2) + p.d (a 2) (a 0)
  let w := p.width a
  suffices 2*w - D ≤ 0 by exact sub_nonpos.mp this
  have hL : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun n : ℕ => (D * log 3) / log n + 4*w / √(log n)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := D * log 3)).div_atTop hL).add
      ((tendsto_const_nhds (x := 4*w)).div_atTop (tendsto_sqrt_atTop.comp hL))
  refine ge_of_tendsto hg ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : 0 < n := by omega
  obtain ⟨s, hs, card, free⟩ := rothNumberNat_spec n
  have large : (n : ℝ) * exp (-4 * √(log n)) ≤ s.card := card ▸ Behrend.roth_lower_bound
  have spos : 0 < (s.card : ℝ) := lt_of_lt_of_le (by positivity) large
  have logS := log_le_log (by positivity) large
  have : NeZero n := ⟨hn'.ne'⟩
  have : Nonempty (s : Type) := (Finset.card_pos.mp (by exact_mod_cast spos)).to_subtype
  have h : w * bits (Fin n × s) ≤ D * bits (Fin (3*n)) := by
    rw [show w = p.width a from rfl, ← Price.label]
    refine (p.res (Triple.pull hs free a)).trans ((p.mul_le ..).trans
      ((add_le_add (p.mul_le ..) le_rfl).trans ?_))
    rw [Price.edge, Price.edge, Price.edge, ← add_mul, ← add_mul]
  simp only [bits_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    Nat.cast_mul, Nat.cast_ofNat, Real.logb, ← mul_div_assoc] at h
  rw [div_le_div_iff_of_pos_right (log_pos (by norm_num)),
    log_mul (by positivity) spos.ne', log_mul (by norm_num) (by positivity)] at h
  rw [log_mul (by positivity) (by positivity), log_exp] at logS
  have t : 0 < log n := log_pos (by exact_mod_cast hn)
  rw [show 4*w/√(log n) = (4*w*√(log n))/log n by
    rw [div_eq_div_iff (by positivity) t.ne', mul_assoc (4*w), ← sq, sq_sqrt t.le],
    ← add_div, le_div_iff₀ t]
  linarith only [h, mul_le_mul_of_nonneg_left logS (show 0 ≤ w from p.width_nonneg _)]

end Triple

theorem triangleWidthLaw : TriangleWidthLaw := by
  intro K S _ p a
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  unfold Rates.width Rates.d
  rw [← g.width, ← g.d, ← g.d, ← g.d]
  exact Triple.tri q a

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/StrictComparison.lean -/
section

/- # Strict comparison

Prop 3.1. By compactness and descending a spare-bit comparison,
then reusing the constant catalyst. Compare
OAI/LinearAlgebra/SpectralBooks (comparison in that formalism),
Tensor/Tropical/Separation (including catalyst reuse for
`Compatible`). -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S : Type} [Field K] [Finite S] [Nonempty S]

namespace TensorClass

omit [Finite S] [Nonempty S] in
lemma mul_le_mul_token {x y u v : TensorClass K S} (h : x ≤ y) (g : u ≤ v) :
    x*u ≤ y*v := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨y,rfl⟩ := tensorClass_onto y
  obtain ⟨u,rfl⟩ := tensorClass_onto u
  obtain ⟨v,rfl⟩ := tensorClass_onto v
  rw [← tensorClass_mul, ← tensorClass_mul, tensorClass_le]
  exact (tensorClass_le.mp h).mul (tensorClass_le.mp g)

scoped instance : IsOrderedRing (TensorClass K S) where
  zero_le_one := nonneg _
  mul_le_mul_of_nonneg_left _ _ _ _ h := mul_le_mul_token le_rfl h
  mul_le_mul_of_nonneg_right _ _ _ _ h := mul_le_mul_token h le_rfl

end TensorClass

open TensorClass

lemma all_with_catalyst {x y : TensorClass K S} (hx : 1 ≤ x) (hy : 1 ≤ y)
    {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (h : c * x^d ≤ c * y^d) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, x^n ≤ C * y^n := by
  obtain ⟨m,hm⟩ := exists_nat_bound (x^d)
  refine ⟨(m+1)*c, by positivity, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_total n d with hn | hn
    · refine (pow_le_pow_right₀ hx hn).trans (hm.trans ?_)
      rw [← mul_one (m : TensorClass K S)]
      exact mul_le_mul_token
        (tensorClass_le_card _ _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hc)) le_rfl)
        (one_le_pow₀ hy)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add,pow_add]
    refine (mul_le_mul_token le_rfl (ih k (by omega))).trans ?_
    rw [Nat.cast_mul]
    calc
      _ = ↑(m+1 : ℕ) * (c * x^d) * y^k := by ac_rfl
      _ ≤ _ := by
        rw [← mul_assoc _ (y^d), mul_assoc _ (c : TensorClass K S) (y^d)]
        exact mul_le_mul_token (mul_le_mul_token le_rfl h) le_rfl

lemma spare {x y : Obj K S} (hx : x ≠ 0)
    (h : ∀ φ : Point K S, φ x < φ y) :
    ∃ d : ℕ, 0 < d ∧ ∀ φ : Point K S, φ (coin K S * x^d) ≤ φ (y^d) := by
  cases isEmpty_or_nonempty (Point K S)
  · exact ⟨1,Nat.one_pos,isEmptyElim⟩
  have cf : Continuous (fun φ : Point K S => φ y / φ x) :=
    (Point.continuous_eval y).div (Point.continuous_eval x) (fun φ => (φ.pos hx).ne')
  obtain ⟨ψ,_,g⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cf.continuousOn
  have hp : 1 < ψ y / ψ x := (one_lt_div (ψ.pos hx)).mpr (h _)
  obtain ⟨d,hd,hd'⟩ := ((Filter.eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt hp).eventually (Filter.eventually_ge_atTop 2))).exists
  refine ⟨d,hd, fun φ => ?_⟩
  rw [φ.mul,φ.bit,φ.pow,φ.pow,← le_div_iff₀ (pow_pos (φ.pos hx) d),← div_pow]
  exact hd'.trans (pow_le_pow_left₀ (by positivity) (g (Set.mem_univ φ)) d)

lemma strict_comparison {x y : Obj K S} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ φ : Point K S, φ x < φ y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ((Raw.label K id (Fin C)).obj * y^n).Res (x^n) := by
  obtain ⟨d,hd,g⟩ := spare hx h
  obtain ⟨F,_,σ,nf,_⟩ := exists_big K
  obtain ⟨n,hn,m,hm,t⟩ := ((Filter.eventually_gt_atTop (0 : ℕ)).and
    (PowerComparison.powers σ nf (pow_ne_zero d hy) (Full.exchange
      (base_ne σ (mul_ne_zero coin_ne (pow_ne_zero d hx))) (base_ne σ (pow_ne_zero d hy))
      (fun p hp => g (Point.base σ ⟨_,Full.isPoint p hp⟩))) 1 one_pos)).exists
  rw [Real.rpow_one] at hm
  have less : m ≤ 2^n := by exact_mod_cast hm
  simp only [← tensorClass_le,tensorClass_mul,tensorClass_pow,diag_fin]
  refine all_with_catalyst (TensorClass.one_le hx) (TensorClass.one_le hy)
    (c := 2^n) (by positivity) (Nat.mul_pos hd hn) ?_
  rw [tensorClass_mul,tensorClass_pow,tensorClass_pow,mul_pow,coin,diag_fin,← Nat.cast_pow,
    ← pow_mul,← pow_mul] at t
  exact t.trans (mul_le_mul_token (tensorClass_le_card _ _ less le_rfl) le_rfl)

theorem spectralComparison : Spectral where
  compact _ _ _ _ _ := inferInstance
  strict _ _ := strict_comparison
  extension := Full.extension

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end
