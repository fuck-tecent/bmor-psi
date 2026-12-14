import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithScl
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ResonanceTangent
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ActivationTransfer
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ReflectionMirror
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ReadBaseline

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Endpoint.lean -/
section

/- # Endpoints for the high digit

Conditions at endpoints use the open sector of the output interval. Endpoints are defined
on all of `Momentum`, avoiding a reduction to finite points in the tag test itself. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

/- The horizontal strip on which the adjustment is carried out per packet. -/
def Momentum.ClockHoriz (P : Momentum) : Prop :=
  ((0.9 : ℝ) : EReal) ≤ P.s ∧ P.s ≤ ((1.1 : ℝ) : EReal)

theorem Momentum.clockHoriz_of {p : Plane} :
    (Momentum.of p).ClockHoriz ↔ 0.9 ≤ p 0 ∧ p 0 ≤ 1.1 := by
  simp [ClockHoriz, s, coord, of, evalMomentum, EuclideanSpace.inner_single_left]

namespace ClockSector

/- Sector interior on `Momentum`, used with a positive horizontal bound. -/
def core (I : ClockSector) (P : Momentum) : Prop :=
  ((0 : ℝ) : EReal) < P.coord !₂[-I.lo, 1] ∧ P.coord !₂[-I.hi, 1] < ((0 : ℝ) : EReal)

/- Endpoints in the open sector. -/
def Endpoint (I : ClockSector) (P : Momentum) : Prop :=
  P.ClockHoriz ∧ I.core P

theorem core_of {p : Plane} {I : ClockSector} (h : 0 < p 0) :
    I.core (Momentum.of p) ↔ I.interior p := by
  simp only [core, Momentum.coord, Momentum.of, evalMomentum, EReal.coe_lt_coe_iff]
  simp [interior, PiLp.inner_apply, Fin.sum_univ_two, h, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem endpoint_of {p : Plane} {I : ClockSector} :
    I.Endpoint (Momentum.of p) ↔
      (0.9 ≤ p 0 ∧ p 0 ≤ 1.1) ∧ I.interior p := by
  rw [Endpoint, Momentum.clockHoriz_of]
  exact and_congr_right fun h => core_of (lt_of_lt_of_le (by norm_num) h.1)

end ClockSector

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Birth/Square.lean -/
section

/- # Amalgamation of births

The pushout of two extensions has label space the pullback of the
label spaces. Such squares paste, are unique up to isomorphism (hence
determine the price), and exist subject to surjectivity. This proves

* `Nominal.of_exists`: any presentation of the contextual extension
  suffices to check the estimate
* `Born.trans`: composition adds errors
* `Born.push`: stability under extension. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor Function

variable {S T U V : State} {b c ε δ : ℝ}

theorem Hom.ext {f g : Hom S T} (h : ∀ x, f x = g x) : f = g := by
  have := funext h
  cases f; cases g; cases this; rfl

@[simp] theorem Hom.id_apply (x : S.E) : Hom.id S x = x := rfl

@[simp] theorem Hom.trans_apply (f : Hom S T) (g : Hom T U) (x : U.E) :
    f.trans g x = f (g x) := rfl

theorem Hom.rel (f : Hom S T) {s x y} (h : T.center.rel s x y) :
    S.center.rel s (f x) (f y) := f.map h

theorem Hom.price_eq (f : Hom S T) (hf : Surjective f)
    (hr : ∀ ⦃s x y⦄, S.center.rel s (f x) (f y) → T.center.rel s x y)
    {K : Type} [Field K] (p : ColdPrice K) :
    p.center S.view = p.center T.view := by
  have hi : Injective f := by
    intro x y hxy
    have : T.center.rel 0 x y := hr (by rw [hxy]; exact S.center.refl _ _)
    exact this.2 rfl
  let e := Equiv.ofBijective f ⟨hi, hf⟩
  have h : S.center.comap e = T.center := le_antisymm f.map (fun _ _ _ hxy => hr hxy)
  symm
  unfold Price.center
  rw [p.cost_equiv e h (T := 1) (U := 1) (fun _ => rfl)]

namespace Square

variable {f : Hom S T} {g : Hom S U} {h : Hom T V} {i : Hom U V}
variable {T' V' : State}

theorem flip (hs : Square f g h i) : Square g f i h where
  comm x := (hs.comm x).symm
  pair y x hyx := by
    obtain ⟨z, hz, hz'⟩ := hs.pair x y hyx.symm
    exact ⟨z, hz', hz⟩
  rel := fun h₁ h₂ => hs.rel h₂ h₁

theorem inj (hs : Square f g h i) {x y} (ht : h x = h y) (hu : i x = i y) :
    x = y := by
  have := hs.rel (s := 0) (x := x) (y := y) (by rw [ht]; exact T.center.refl _ _) (by rw [hu]; exact U.center.refl _ _)
  exact this.2 rfl

theorem surj (hs : Square f g h i) (hf : Surjective f) : Surjective i := by
  intro y
  obtain ⟨x, hx⟩ := hf (g y)
  obtain ⟨z, -, hz⟩ := hs.pair x y hx
  exact ⟨z, hz⟩

theorem paste {f' : Hom T T'} {h' : Hom T' V'} {i' : Hom V V'}
    (hs : Square f g h i) (hs' : Square f' h h' i') :
    Square (f.trans f') g h' (i.trans i') where
  comm x := by rw [Hom.trans_apply, hs'.comm, hs.comm]; rfl
  pair x y hxy := by
    obtain ⟨z, hz, hz'⟩ := hs.pair (f' x) y hxy
    obtain ⟨w, hw, hw'⟩ := hs'.pair x z hz.symm
    exact ⟨w, hw, by rw [Hom.trans_apply, hw', hz']⟩
  rel h₁ h₂ := by
    refine hs'.rel h₁ (hs.rel ?_ h₂)
    rw [← hs'.comm, ← hs'.comm]
    exact f'.rel h₁

theorem id (f : Hom S T) : Square f (.id S) (.id T) f where
  comm _ := rfl
  pair x _ h := ⟨x, rfl, h⟩
  rel := fun ht _ => ht

theorem price_eq (hs : Square f g h i) {h' : Hom T V'} {i' : Hom U V'}
    (hs' : Square f g h' i') {K : Type} [Field K] (p : ColdPrice K) :
    p.center V.view = p.center V'.view := by
  choose φ hφ iφ using fun x => hs.pair _ _ (hs'.comm x)
  have hr (s) (x y) :
      V.center.rel s (φ x) (φ y) ↔ V'.center.rel s x y := by
    constructor
    · intro hxy
      exact hs'.rel (by rw [← hφ, ← hφ]; exact h.rel hxy)
        (by rw [← iφ, ← iφ]; exact i.rel hxy)
    · intro hxy
      exact hs.rel (by rw [hφ, hφ]; exact h'.rel hxy)
        (by rw [iφ, iφ]; exact i'.rel hxy)
  let e : Hom V V' := ⟨φ, fun _ _ _ => (hr ..).mpr⟩
  refine e.price_eq ?_ (fun _ _ _ => (hr ..).mp) p
  intro x
  obtain ⟨y, hy, hy'⟩ := hs'.pair _ _ (hs.comm x)
  exact ⟨y, hs.inj ((hφ y).trans hy) ((iφ y).trans hy')⟩

theorem exists_of_surjective (g : Hom S U) (hf : Surjective f) :
    ∃ (V : State) (h : Hom T V) (i : Hom U V), Square f g h i := by
  let E := {xy : T.E × U.E // f xy.1 = g xy.2}
  have : Nonempty E := by
    obtain ⟨y⟩ := U.nonempty
    obtain ⟨x, hx⟩ := hf (g y)
    exact ⟨⟨(x, y), hx⟩⟩
  let V := State.mk E (T.center.comap (fun x => x.val.1) ⊔ U.center.comap (fun x => x.val.2))
  let h : Hom T V := ⟨fun x => x.val.1, fun _ _ _ hxy => hxy.1.1⟩
  let i : Hom U V := ⟨fun x => x.val.2, fun _ _ _ hxy => hxy.1.2⟩
  refine ⟨V, h, i, fun x => x.property, fun x y hxy => ⟨⟨(x, y), hxy⟩, rfl, rfl⟩, ?_⟩
  intro s x y ht hu
  refine ⟨⟨ht, hu⟩, ?_⟩
  intro hs
  exact Subtype.ext (Prod.ext (ht.2 hs) (hu.2 hs))

end Square

variable {f : Hom S T}

/- To prove the birth bound it suffices to exhibit a suitable
presentation of each contextual extension (amalgamation) and prove
the bound there. -/
theorem Nominal.of_exists (h : ∀ U (g : Hom S U),
    ∃ (V : State) (j : Hom T V) (i : Hom U V),
      Square f g j i ∧ ∀ ⦃K : Type⦄ [Field K] (p : ColdPrice K),
        p.center V.view - p.center U.view ∈ Set.Icc b (b + ε)) : Nominal f b ε := by
  intro U V g _ _ hs K _ p
  obtain ⟨_, _, _, hs', hp⟩ := h U g
  rw [hs.price_eq hs' p]
  exact hp p

theorem Nominal.interval (h : Nominal f b ε) {K : Type} [Field K] (p : ColdPrice K) :
    p.center T.view - p.center S.view ∈ Set.Icc b (b + ε) :=
  h (.id f) p

theorem Born.refl (S : State) : Born (.id S) 0 := by
  refine ⟨fun x => ⟨x, rfl⟩, 0, Nominal.of_exists ?_⟩
  intro U g
  exact ⟨_, _, _, (Square.id g).flip, fun _ _ _ => by simp⟩

theorem Born.mono (h : Born f ε) (hε : ε ≤ δ) : Born f δ := by
  obtain ⟨hs, b, hb⟩ := h
  refine ⟨hs, b, ?_⟩
  intro _ _ _ _ _ sq _ _ p
  exact ⟨(hb sq p).1, (hb sq p).2.trans (by gcongr)⟩

theorem Born.trans {g : Hom T U} (hf : Born f ε) (hg : Born g δ) :
    Born (f.trans g) (ε + δ) := by
  obtain ⟨hf, b, hb⟩ := hf
  obtain ⟨hg, c, hc⟩ := hg
  refine ⟨hf.comp hg, b + c, Nominal.of_exists ?_⟩
  intro S' i
  obtain ⟨T', h, _, sq⟩ := Square.exists_of_surjective i hf
  obtain ⟨U', _, _, sq'⟩ := Square.exists_of_surjective h hg
  refine ⟨_, _, _, sq.paste sq', ?_⟩
  intro K _ p
  obtain ⟨lb, ub⟩ := hb sq p
  obtain ⟨lb', ub'⟩ := hc sq' p
  exact ⟨by linarith, by linarith⟩

variable {g : Hom S U} {h : Hom T V} {i : Hom U V}

theorem Nominal.push (hb : Nominal f b ε) (sq : Square f g h i) : Nominal i b ε := by
  intro _ _ _ _ _ sq'
  exact hb (sq.flip.paste sq'.flip).flip

theorem Born.push (hb : Born f ε) (sq : Square f g h i) : Born i ε := by
  obtain ⟨hs, b, hb⟩ := hb
  exact ⟨sq.surj hs, b, hb.push sq⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Birth/Read.lean -/
section

/- # Preservation of read costs

The birth-error condition applies also in the context of a finite read.
Indeed the space of labels with additive shares of an old signal in a
new state is a pullback (all consistent pairs). Thus reading forms
a square.

Subtracting estimates on price increments, we see the read cost
changes at most by the birth error. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor

variable {S T : State} {ι G K : Type} [Finite ι] [Nonempty ι]
variable [AddCommGroup G] [Finite G] [Field K]

/- State after reading `x`. -/
noncomputable def State.read (S : State) (x : S.E → G) (s : ι → Finset Plane) : State :=
  .mk (Shares ι x) (S.view.read x s)

variable (x : S.E → G) (s : ι → Finset Plane)

/- Extending by a read. -/
noncomputable def readHom : Hom S (S.read x s) :=
  ⟨Shares.base, fun _ _ _ h => ⟨h.1.1, fun he => congrArg Shares.base (h.2 he)⟩⟩

/- Comparison of the read states. -/
noncomputable def Hom.read (f : Hom S T) : Hom (S.read x s) (T.read (x ∘ f) s) :=
  let g (a : Shares ι (x ∘ f)) : Shares ι x := ⟨f a.base, a.part, a.sum_part⟩
  ⟨g, fun _ _ _ h => ⟨⟨(f.rel ((readHom _ s).rel h)).1, h.1.2⟩,
    fun he => congrArg g (h.2 he)⟩⟩

theorem Square.read (f : Hom S T) :
    Square f (readHom x s) (readHom _ _) (f.read x s) where
  comm _ := rfl
  pair t a h := ⟨⟨t, a.part, a.sum_part.trans (congrArg x h.symm)⟩,
    rfl, Shares.ext h rfl⟩
  rel ht hu :=
    ⟨⟨ht.1, hu.1.2⟩, fun he => Shares.ext (ht.2 he) (hu.1.2.1 he)⟩

variable {x s}

/- Error in a finite mask cost. -/
theorem Born.mask {f : Hom S T} {ε : ℝ} (h : Born f ε)
    (p : ColdPrice K) (x : S.E → G) (s : ι → Finset Plane) :
    |p.maskCost T.view (x ∘ f) s - p.maskCost S.view x s| ≤ ε := by
  obtain ⟨b, hb⟩ := h.nominal
  obtain ⟨hl, hu⟩ := hb.interval p
  have h' : p.center (T.view.read (x ∘ f) s) - p.center (S.view.read x s)
      ∈ Set.Icc b (b + ε) :=
    hb (Square.read ..) p
  obtain ⟨hl', hu'⟩ := h'
  unfold Price.maskCost
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/- Reading an old signal has almost the same cost. -/
theorem Born.read [FiniteRead] {f : Hom S T} {ε : ℝ} (h : Born f ε)
    (p : ColdPrice K) (x : S.E → G) (q : Profile) :
    |p.readCost T.view (x ∘ f) q - p.readCost S.view x q| ≤ ε := by
  obtain ⟨_, _, _, s, rfl⟩ := q.exists_mask
  rw [p.readCost_mask, p.readCost_mask]
  exact h.mask p x s

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Birth/Can.lean -/
section

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

variable {S T : State} {A B : Type} {ε δ : ℝ}
variable {P : (T : State) → Hom S T → (T.E → A) → Prop}
variable {Q : (T : State) → Hom S T → (T.E → B) → Prop}

theorem Can.mono (h : Can S ε P) (hε : ε ≤ δ) : Can S δ P := by
  obtain ⟨T, f, hb, hx⟩ := h
  exact ⟨T, f, hb.mono hε, hx⟩

theorem Can.pure (x : S.E → A) (hε : 0 ≤ ε)
    (hx : ∀ T f, P T f (x ∘ f)) : Can S ε P :=
  ⟨S, .id S, (Born.refl S).mono hε, x, hx⟩

theorem Can.bind {budget : ℝ} (h : Can S ε P) (δ : ℝ) (hδ : ε + δ ≤ budget)
    (k : ∀ T (f : Hom S T) (x : T.E → A),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Can T δ (fun U g => Q U (f.trans g))) : Can S budget Q := by
  obtain ⟨T, f, hb, x, hx⟩ := h
  obtain ⟨U, g, hb', y, hy⟩ := k T f x hx
  exact ⟨U, f.trans g, (hb.trans hb').mono hδ, y, hy⟩

/- Convenient binding with budget bookkeeping delayed by subtraction. -/
theorem Can.thenDo (h : Can S ε P)
    (k : ∀ T (f : Hom S T) (x : T.E → A),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Can T (δ - ε) (fun U g => Q U (f.trans g))) : Can S δ Q :=
  h.bind _ (by linarith) k

/- Finish by a pure computation on the signal. This may depend
on the original labels too. -/
theorem Can.map (h : Can S ε P) (φ : S.E → A → B)
    (k : ∀ T f x, P T f x → Q T f (fun t => φ (f t) (x t))) :
    Can S ε Q := by
  refine h.thenDo ?_
  intro T f x hx
  exact .pure (fun t => φ (f t) (x t)) (by simp)
    fun U g => k U (f.trans g) (x ∘ g) (hx U g)

theorem Can.weaken {P' : (T : State) → Hom S T → (T.E → A) → Prop}
    (h : Can S ε P) (k : ∀ T f x, P T f x → P' T f x) :
    Can S ε P' :=
  h.map (fun _ x => x) k

/- A construction can be postponed and used at a later state. -/
theorem Can.push (h : Can S ε P) (g : Hom S T) :
    Can T ε (fun U i => P U (g.trans i)) := by
  obtain ⟨U, f, hb, x, hx⟩ := h
  obtain ⟨V, j, i, sq⟩ := Square.exists_of_surjective g hb.surj
  have comm : f.trans j = g.trans i := Hom.ext sq.comm
  refine ⟨V, i, hb.push sq, x ∘ j, ?_⟩
  intro W k
  change P W ((g.trans i).trans k) _
  rw [← comm]
  exact hx W (j.trans k)

theorem Can.prod (h : Can S ε P) (k : Can S δ Q) :
    Can S (ε + δ) fun U f (z : U.E → A × B) =>
      P U f (fun t => (z t).1) ∧ Q U f (fun t => (z t).2) := by
  refine h.bind δ le_rfl ?_
  intro T f x hx
  refine (k.push f).map (fun t y => (x t, y)) ?_
  intro U g y hy
  exact ⟨hx U g, hy⟩

theorem Can.pi {ι : Type} [Fintype ι] {A : ι → Type} {ε : ι → ℝ}
    {P : (i : ι) → (T : State) → Hom S T → (T.E → A i) → Prop}
    (h : ∀ i, Can S (ε i) (P i)) :
    Can S (∑ i, ε i) fun T f (x : T.E → ∀ i, A i) =>
      ∀ i, P i T f (fun t => x t i) := by
  classical
  have : ∀ i, Nonempty (A i) := by
    intro i
    obtain ⟨T, _, _, x, _⟩ := h i
    exact T.nonempty.map x
  suffices h' : ∀ s : Finset ι, Can S (∑ i ∈ s, ε i) fun T f (x : T.E → ∀ i, A i) =>
      ∀ i ∈ s, P i T f (fun t => x t i) from
    (h' Finset.univ).weaken fun _ _ _ hx i => hx i (Finset.mem_univ i)
  intro s
  induction s using Finset.induction_on with
  | empty => exact .pure (fun _ i => Classical.choice (this i)) (by simp) (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ((h i).prod ih).map (fun _ z => Function.update z.2 i z.1) ?_
    rintro T f x ⟨hx, hy⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · simpa using hx
    · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hjs hi)] using hy j hjs

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Birth/Ops.lean -/
section

/- # Fresh labels and extra legs

Constructors and comparison lemmas for birth errors. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
open OAI.NumberTheory.Transcendence.Tensor

variable {S T : State} {b ε : ℝ}

/- ### Extra legs -/

/- Add any new legs to a state. -/
def State.more (S : State) (V : View Plane S.E) : State :=
  State.mk S.E (S.view ⊔ V)

/- Extending by those legs. -/
def State.add (S : State) (V : View Plane S.E) : Hom S (S.more V) :=
  ⟨id, fun _ _ _ h => ⟨h.1.1, h.2⟩⟩

/- Adding further legs before and after an extension. -/
def Hom.more (f : Hom S T) (V : View Plane S.E) :
    Hom (S.more V) (T.more (V.comap f)) := by
  refine ⟨f, ?_⟩
  intro s x y h
  have h' := f.rel (x := x) (y := y) (s := s) ⟨h.1.1, h.2⟩
  exact ⟨⟨h'.1, h.1.2⟩, h'.2⟩

theorem Square.more (f : Hom S T) (V : View Plane S.E) :
    Square f (S.add V) (T.add _) (f.more V) where
  comm _ := rfl
  pair x _ h := ⟨x, rfl, h⟩
  rel h₁ h₂ := ⟨⟨h₁.1, h₂.1.2⟩, h₁.2⟩

theorem Nominal.more {f : Hom S T} (h : Nominal f b ε) (V : View Plane S.E) :
    Nominal (f.more V) b ε :=
  h.push (Square.more ..)

theorem Born.more {f : Hom S T} (h : Born f ε) (V : View Plane S.E) :
    Born (f.more V) ε :=
  h.push (Square.more ..)

theorem Nominal.interval_more {f : Hom S T} (h : Nominal f b ε) (V : View Plane S.E)
    {K : Type} [Field K] (p : ColdPrice K) :
    p.center (T.view ⊔ V.comap f) - p.center (S.view ⊔ V) ∈ Set.Icc b (b + ε) :=
  (h.more V).interval p

/- ### Fresh labels -/

variable {X : Type} [Finite X] [Nonempty X]

/- Extend by new labels in `X`, with additional legs using both the
old and new labels. -/
def State.fresh (S : State) (V : View Plane (S.E × X)) : State :=
  State.mk (S.E × X) (S.view.comap Prod.fst ⊔ V)

/- Inclusion into this extension. -/
def Hom.fresh (S : State) (V : View Plane (S.E × X)) : Hom S (S.fresh V) :=
  ⟨Prod.fst, fun _ _ _ h => ⟨h.1.1, fun he => congrArg Prod.fst (h.2 he)⟩⟩

theorem Hom.surjective_fresh (S : State) (V : View Plane (S.E × X)) :
    Function.Surjective (fresh S V) :=
  Prod.fst_surjective

/- To check the birth bound, it suffices to check the presentation
reusing exactly the same fresh labels `X` in every extended context. -/
theorem Nominal.fresh {V : View Plane (S.E × X)}
    (h : ∀ (T) (f : Hom S T) ⦃K : Type⦄ [Field K] (p : ColdPrice K),
      p.center (T.view.comap Prod.fst ⊔ V.comap (fun x => (f x.1, x.2))) -
        p.center T.view ∈ Set.Icc b (b + ε)) :
    Nominal (.fresh S V) b ε := by
  refine .of_exists ?_
  intro T f
  let r (x : T.E × X) := (f x.1, x.2)
  let W := V.comap r
  let g := Hom.fresh T W
  let j : Hom (S.fresh V) (T.fresh W) := ⟨r, by
    intro s x y hxy
    exact ⟨⟨(f.rel (g.rel hxy)).1, hxy.1.2⟩, fun he => congrArg r (hxy.2 he)⟩⟩
  refine ⟨_, j, g, ⟨fun _ => rfl, ?_, ?_⟩, h T f⟩
  · intro x y hxy
    exact ⟨(y, x.2), Prod.ext hxy.symm rfl, rfl⟩
  · intro s x y hj hg
    refine ⟨⟨hg.1, hj.1.2⟩, fun he => ?_⟩
    exact Prod.ext (hg.2 he) (congrArg (Prod.snd : S.E × X → X) (hj.2 he))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Geometry/Bins.lean -/
section

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/- Geometric slope of a momentum with nonzero horizontal coordinate. -/
def slope (P : Plane) : ℝ := P 1 / P 0

namespace Params

variable {q : ℕ} (p : Params q)

/- Specify the bin count by equality so reduction of its index type
does not require arithmetic on the parameters of the pulse. -/
private theorem exists_count : ∃ n : ℕ, n = ⌈2 * p.U / p.wf⌉₊ := ⟨_, rfl⟩

def count : ℕ := Classical.choose (exists_count p)

theorem count_eq : p.count = ⌈2 * p.U / p.wf⌉₊ := Classical.choose_spec (exists_count p)

/- Regular bin width. -/
def mesh : ℝ := 2 * p.U / p.count

/- The pulse fan: regular bins dividing [-U,U], two extreme bins
in the positive-horizontal half-plane, and the opposite half-plane. -/
set_option maxRecDepth 10000 in
def fan : Fan p.count where
  x := !₂[1, 0]
  y := !₂[0, 1]
  cut i := -p.U + p.mesh * (i : ℝ)
  mono _ _ h := by
    have : 0 ≤ p.mesh := div_nonneg (mul_nonneg (by norm_num) p.U_pos.le) (Nat.cast_nonneg _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) this)
  x_ne_zero := by
    intro h
    simpa using congrArg (fun P : Plane => P 0) h
  diff_ne r := by
    intro h
    simpa using congrArg (fun P : Plane => P 1) h

/- Index of a pulse fan bin, parameterized by all pulse parameters. -/
def Bin := Fan.Bin p.count

instance : Inhabited p.Bin := inferInstanceAs (Inhabited (Fan.Bin _))

instance : Fintype p.Bin := inferInstanceAs (Fintype (Fan.Bin _))

variable {p}

namespace Bin

variable (i : p.Bin)

/- Regular bins are given by bounded slope intervals in [-U,U]. -/
def reg : Prop :=
  match i with
  | .mid _ => True
  | _ => False

/- Left endpoint (for regular bins). -/
def lo : ℝ :=
  match i with
  | .mid j => p.fan.cut j.castSucc
  | _ => 0

/- Right endpoint (for regular bins). -/
def hi : ℝ :=
  match i with
  | .mid j => p.fan.cut j.succ
  | _ => 0

/- Closed slope interval (for regular bins). -/
def I : Set ℝ := Set.Icc i.lo i.hi

/- Open momentum sector (for any bin, regular or not). -/
def sector : Set Plane := p.fan.inside i

/- Accepted bins for the degree-one input factor. -/
def AcceptX : Prop := i.reg ∧ i.hi ≤ -p.g

/- Accepted bins for the higher-degree (or also degree-one) input factor. -/
def AcceptY : Prop := i.reg ∧ p.g ≤ i.lo

def Retain (x y w : p.Bin) (n : ℕ) : Prop :=
  x.AcceptX ∧ y.AcceptY ∧ w.reg ∧
    ∃ a ∈ x.I, ∃ b ∈ y.I, ∃ c ∈ w.I, |(b - c) / (b - a) - 1 / n| ≤ p.chi

end Bin
end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Geometry/Defs.lean -/
section

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Params

open scoped Classical

variable {q : ℕ} (p : Params q)

/- Sites of K₀. -/
def K0sites : Finset Plane := {0, !₂[-p.W, 0], !₂[p.W, p.W]}

/- Extra input site (also in Kcom). -/
def lowerSite : Plane := !₂[-p.W * p.T, -p.W]

/- Input sites. -/
def Kinsites : Finset Plane := insert p.lowerSite p.K0sites

/- Input holding cell. -/
def Kin : Cell := Cell.hull p.Kinsites

/- Common sites. -/
def common : Finset Plane := {0, !₂[-p.W, 0], p.lowerSite}

/- Common holding cell, available for every pulse node. -/
def Kcom : Cell := Cell.hull p.common

/- Tip for the up packet in a gap split. -/
def upTip : Plane := !₂[3 * p.B ^ 10, -(p.B ^ 210)]

/- Tip for the down packet in a gap split. -/
def downTip : Plane := !₂[3 * p.B ^ 10, p.B ^ 210]

/- Holding cell for the up packet. -/
def Kup : Cell := p.Kcom ⊔ Cell.seg p.upTip

/- Holding cell for the down packet. -/
def Kdown : Cell := p.Kcom ⊔ Cell.seg p.downTip

/- Half-length of the controller baseline. -/
def extent : ℝ := p.B ^ 6000

/- The controller sites include four corners. For convenience, retain
some additional sites as well (all in the closed lower half-plane). -/
def Ssites : Finset Plane :=
  p.common ∪ {p.upTip, (1000 : ℝ) • axis, (-1000 : ℝ) • axis,
              !₂[-p.extent, 0], !₂[p.extent, 0],
              !₂[-p.extent, -p.extent], !₂[p.extent, -p.extent]}

/- Controller holding cell. -/
def S : Cell := Cell.hull p.Ssites

/- ### Elementary inclusions -/

theorem zero_mem_Kinsites : 0 ∈ p.Kinsites := by simp [Kinsites, K0sites]

theorem zero_mem_Ssites : 0 ∈ p.Ssites := by simp [Ssites, common]

theorem Kcom_le_Kin : p.Kcom ≤ p.Kin := by
  suffices h : p.common ⊆ p.Kinsites from
    Cell.hull_le.mpr fun _ hx => Cell.mem_hull (h hx)
  simp [Finset.subset_iff, common, Kinsites, K0sites]

theorem Kcom_le_Kup : p.Kcom ≤ p.Kup := le_sup_left

theorem Kcom_le_Kdown : p.Kcom ≤ p.Kdown := le_sup_left

theorem Kcom_le_S : p.Kcom ≤ p.S :=
  Cell.hull_le.mpr fun _ hx => Cell.mem_hull (Finset.mem_union_left _ hx)

theorem Kup_le_S : p.Kup ≤ p.S := by
  refine sup_le p.Kcom_le_S (Cell.seg_le.mpr ?_)
  exact Cell.mem_hull (by simp [Ssites])

theorem smul_axis_mem_S : (1000 : ℝ) • axis ∈ p.S :=
  Cell.mem_hull (by simp [Ssites])

theorem neg_smul_axis_mem_S : (-1000 : ℝ) • axis ∈ p.S :=
  Cell.mem_hull (by simp [Ssites])

variable {p}

/- A wall for a bin gives large support everywhere outside the open sector. -/
def Bin.Wall (i : p.Bin) (U : Cell) : Prop :=
  ∀ P ∉ i.sector, p.W * ‖P‖ ≤ U.support P

end Params

/- Choice of walls for the pulse fan. -/
structure WallFamily (I : Type) (condition : I → Cell → Prop) where
  poly : I → Cell
  wall (i : I) : condition i (poly i)

abbrev Walls {q : ℕ} (p : Params q) :=
  WallFamily p.Bin (Params.Bin.Wall (p := p))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Circuit.lean -/
section

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}

/- Lane vector held on the specified cell. -/
def Held (V : View Plane E) (U : Cell) (x : Sig n E R) : Prop :=
  ∀ l, V.center.HoldsOn U (x l)

/- The setup for one pulse: geometry, controller, and input signal. -/
structure SetupData (W : Type) (S U : Cell) (V : View Plane E) (n : ℕ) (R : Type) where
  walls : W
  ctrl : E → Equiv.Perm (Fin n)
  Y : Sig n E R
  hctrl : V.center.HoldsOn S ctrl
  hY : Held V U Y

abbrev Setup (p : Params q) (V : View Plane E) (n : ℕ) (R : Type) :=
  SetupData (Walls p) p.S p.Kin V n R

/- Permuted input, before the gap split. -/
def Setup.b (s : Setup p V n R) : Sig n E R :=
  scramble s.ctrl s.Y

/- All packets in a filtered product branch. -/
structure BranchData (I : Type) (n : ℕ) (E R : Type) where
  x : I → Sig n E R
  y : I → Sig n E R
  w : I → I → I → Sig n E R

abbrev Branch (p : Params q) (n : ℕ) (E R : Type) := BranchData p.Bin n E R

/- Data in a multiplication stage (before gap split). -/
structure ForkData (A : Type) where
  fst : A
  snd : A

abbrev Fork (p : Params q) (n : ℕ) (E R : Type) := ForkData (Branch p n E R)

variable [CommRing R]

open scoped Classical in
/- Bins retained at degree `d` after multiplying bins `i` and `j`. -/
def retained (d : ℕ) (i j : p.Bin) : Finset p.Bin :=
  {l | i.Retain j l d}

@[simp]
theorem mem_retained {d : ℕ} {i j l : p.Bin} :
    l ∈ retained d i j ↔ i.Retain j l d := by
  classical
  simp [retained]

/- Branch sum over retained packets at degree `d`. -/
def Branch.out (g : Branch p n E R) (d : ℕ) : Sig n E R :=
  ∑ i, ∑ j, ∑ l ∈ retained d i j, g.w i j l

/- Raw output at degree `d`. -/
def Fork.raw (f : Fork p n E R) (ctrl : E → Equiv.Perm (Fin n)) (d : ℕ) :
    Sig n E R :=
  scramble ctrl (f.fst.out d) - f.snd.out d

/- Exact circuit equations for a branch with inputs `X` held on
`U` and `Y` held on `p.Kup`. -/
structure Branch.Valid (g : Branch p n E R) (V : View Plane E) (W : Walls p)
    (U : Cell) (X Y : Sig n E R) : Prop where
  sum_x : ∑ i, g.x i = X
  sum_y : ∑ j, g.y j = Y
  sum_w (i j) : ∑ l, g.w i j l = g.x i * g.y j
  held_x (i) : Held V (U ⊔ W.poly i) (g.x i)
  held_y (j) : Held V (p.Kup ⊔ W.poly j) (g.y j)
  held_w (i j l) : Held V (p.Kcom ⊔ W.poly l) (g.w i j l)

/- Exact circuit equations for the two branches in (t:two-products),
with lower packet `a` and previous vector `v`. -/
structure Fork.Valid (f : Fork p n E R) (s : Setup p V n R)
    (a v : Sig n E R) : Prop where
  fst : f.fst.Valid V s.walls p.Kin s.Y (scramble s.ctrl⁻¹ v)
  snd : f.snd.Valid V s.walls p.Kdown a v

/- Gap split of `x` into upper and lower signals. -/
structure Gap (p : Params q) (V : View Plane E) (x u a : Sig n E R) : Prop where
  sum_eq_signal : u + a = x
  held_up : Held V p.Kup u
  held_down : Held V p.Kdown a

/- Reaching a vector at a given degree by iterating multiplication
stages with gap splits. Parameters `u`, `a` record initial gap split. -/
inductive Run (s : Setup p V n R) (u a : Sig n E R) : ℕ → Sig n E R → Prop
| start (split : Gap p V s.b u a) : Run s u a 1 u
| step {d : ℕ} {v v' a' : Sig n E R} {f : Fork p n E R}
    (prev : Run s u a d v) (valid : f.Valid s a v)
    (split : Gap p V (f.raw s.ctrl (d + 1)) v' a') :
    Run s u a (d + 1) v'

/- `f` is a final multiplication after a run of length `k - 1`. -/
def Fork.Final (f : Fork p n E R) (s : Setup p V n R) : Prop :=
  ∃ u a v, Run s u a (p.k - 1) v ∧ f.Valid s a v

/- Output of a pulse: the raw output of the final multiplication. -/
def Pulse (s : Setup p V n R) (o : Sig n E R) : Prop :=
  ∃ f : Fork p n E R, f.Final s ∧ f.raw s.ctrl p.k = o

/- Main-node closure for propagation.

`Derived s d h x` means `x` has a derivation from the input at
degree `d` and height ≤ `h`, using steps preserving the estimates
of (t:prop). Here only permutations and filtered products count
towards height (no band loss is needed at linear operations and splits).

All derived vectors are held on the common cell. -/
inductive Derived (s : Setup p V n R) : ℕ → ℕ → Sig n E R → Prop
| input : Derived s 1 0 s.Y
| mono {d h h' x} (dx : Derived s d h x) (le : h ≤ h') : Derived s d h' x
| zero {d h} (hd : 0 < d) : Derived s d h 0
| sub {d h x y} (dx : Derived s d h x) (dy : Derived s d h y) :
    Derived s d h (x - y)
| perm {d h x π} (dx : Derived s d h x) (hπ : V.center.HoldsOn p.S π) :
    Derived s d (h + 1) (scramble π x)
| gap {d h x u a} (dx : Derived s d h x) (split : Gap p V x u a) :
    Derived s d h u
| fan {d h} {z : p.Bin → Sig n E R} (dz : Derived s d h (∑ i, z i))
    (held : ∀ i, Held V (p.Kcom ⊔ s.walls.poly i) (z i))
    (i : p.Bin) :
    Derived s d h (z i)
| filtered {d h x y} {z : p.Bin → Sig n E R} {i j l : p.Bin}
    (dx : Derived s 1 h x) (dy : Derived s d h y)
    (hx : Held V (p.Kcom ⊔ s.walls.poly i) x)
    (hy : Held V (p.Kcom ⊔ s.walls.poly j) y)
    (sum : ∑ l, z l = x * y)
    (held : ∀ l, Held V (p.Kcom ⊔ s.walls.poly l) (z l))
    (retain : i.Retain j l (d + 1)) :
    Derived s (d + 1) (h + 1) (z l)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/CircuitOps.lean -/
section

/- # Holdings of pulse vectors -/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable {U : Cell} {x y : Sig n E R}

theorem Held.mono (hx : Held V U x) {W : Cell} (h : W ≤ U) :
    Held V W x :=
  fun i z hz ↦ hx i z (h hz)

theorem Held.mono_view (hx : Held V U x) {V' : View Plane E} (h : V.center ≤ V'.center) :
    Held V' U x :=
  fun i ↦ (hx i).mono h

theorem Held.postcomp (hx : Held V U x) {S : Type} (f : R → S) :
    Held V U (fun i e ↦ f (x i e)) :=
  fun i ↦ (hx i).map f

theorem Held.scramble (hx : Held V U x) {π : E → Equiv.Perm (Fin n)}
    (hπ : V.center.HoldsOn U π) :
    Held V U (scramble π x) :=
  fun i ↦ hπ.map₂ (.pi hx) (fun σ y ↦ y (σ.symm i))

variable [CommRing R]

theorem Held.zero : Held V U (0 : Sig n E R) :=
  fun _ _ _ ↦ V.center.holds_const _ _

theorem Held.add (hx : Held V U x) (hy : Held V U y) : Held V U (x + y) :=
  fun i ↦ (hx i).map₂ (hy i) (· + ·)

theorem Held.sub (hx : Held V U x) (hy : Held V U y) : Held V U (x - y) :=
  fun i ↦ (hx i).map₂ (hy i) (· - ·)

theorem Held.mul (hx : Held V U x) (hy : Held V U y) : Held V U (x * y) :=
  fun i ↦ (hx i).map₂ (hy i) (· * ·)

theorem Held.sigMap (hx : Held V U x) {S : Type} [CommRing S] (φ : R →+* S) :
    Held V U (sigMap φ x) :=
  hx.postcomp φ

theorem Held.lead {x : Sig n E (R × R)} (hx : Held V U x) :
    Held V U (lead x) :=
  hx.postcomp Prod.fst

theorem Held.full {x : Sig n E (R × R)} (hx : Held V U x) :
    Held V U (full x) :=
  hx.postcomp Prod.snd

theorem Held.sum {I : Type} {t : Finset I} {z : I → Sig n E R}
    (hz : ∀ i ∈ t, Held V U (z i)) :
    Held V U (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ Held.add) .zero hz

omit [CommRing R] in
theorem Setup.hctrl_inv (s : Setup p V n R) : V.center.HoldsOn p.S (s.ctrl⁻¹) :=
  s.hctrl.map (·⁻¹)

omit [CommRing R] in
theorem Setup.hctrl_com (s : Setup p V n R) : V.center.HoldsOn p.Kcom s.ctrl :=
  fun z hz ↦ s.hctrl z (p.Kcom_le_S hz)

omit [CommRing R] in
theorem Setup.held_b (s : Setup p V n R) : Held V p.Kcom s.b :=
  (s.hY.mono p.Kcom_le_Kin).scramble s.hctrl_com

theorem Branch.Valid.held_out {g : Branch p n E R} {W X Y}
    (hg : g.Valid V W U X Y) (d : ℕ) :
    Held V p.Kcom (g.out d) := by
  unfold Branch.out
  exact .sum fun i _ ↦ .sum fun j _ ↦ .sum fun l _ ↦ (hg.held_w i j l).mono le_sup_left

variable {s : Setup p V n R} {u a v : Sig n E R} {d : ℕ}

theorem Fork.Valid.held_raw {f : Fork p n E R} (hf : f.Valid s a v) (d : ℕ) :
    Held V p.Kcom (f.raw s.ctrl d) :=
  ((hf.fst.held_out d).scramble s.hctrl_com).sub (hf.snd.held_out d)

theorem Run.initial (hr : Run s u a d v) : Gap p V s.b u a := by
  induction hr with
  | start sp => exact sp
  | step _ _ _ ih => exact ih

theorem Run.held (hr : Run s u a d v) : Held V p.Kup v := by
  cases hr with
  | start sp => exact sp.held_up
  | step _ _ sp => exact sp.held_up

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Secant/Cone.lean -/
section

/- Angular integral in the mirror bound. -/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

def coneIntegral : ℝ :=
  ∫ P in {P : Plane | 0 < P 0 ∧ P 0 < P 1}, (P 1 - P 0) ∂angular

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Geometry/BinGeometry.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Geometry of the regular bins

* Bin count and width bounds.
* Open sector characterization.
* Negative and positive input bins. -/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ} (p : Params q)

set_option maxRecDepth 10000 in
theorem count_pos : 0 < p.count := by
  rw [count_eq]
  exact Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) p.U_pos) p.wf_pos)

set_option maxRecDepth 10000 in
theorem mesh_pos : 0 < p.mesh :=
  div_pos (mul_pos (by norm_num) p.U_pos) (Nat.cast_pos.mpr p.count_pos)

set_option maxRecDepth 10000 in
theorem mesh_le : p.mesh ≤ p.wf := by
  rw [mesh, div_le_iff₀ (Nat.cast_pos.mpr p.count_pos), mul_comm p.wf,
    ← div_le_iff₀ p.wf_pos]
  rw [count_eq]
  exact Nat.le_ceil _

theorem card_bin : Fintype.card p.Bin = p.count + 3 := Fan.Bin.card

set_option maxRecDepth 10000 in
theorem card_bin_le : (Fintype.card p.Bin : ℝ) ≤ p.B ^ 381 := by
  have hb : 6 ≤ p.B := le_trans (by norm_num) p.B_ge
  have hpow : 1 ≤ p.B ^ 380 := one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 6).trans hb)
  have hscale : 2 * p.U / p.wf = 2 * p.B ^ 380 := by
    unfold U wf
    rw [div_inv_eq_mul, mul_assoc, ← pow_add]
  rw [p.card_bin, count_eq, hscale, Nat.cast_add, Nat.cast_ofNat, pow_succ p.B 380]
  have hround := Nat.ceil_lt_add_one (show 0 ≤ 2 * p.B ^ 380 from by linarith)
  linarith only [hround, hpow, mul_le_mul_of_nonneg_left hb (zero_le_one.trans hpow)]

set_option maxRecDepth 10000 in
theorem wf_lt_g : p.wf < p.g := by
  have hb : 1 < p.B := lt_of_lt_of_le (by norm_num) p.B_ge
  exact (inv_lt_inv₀ (pow_pos p.B_pos 250) (pow_pos p.B_pos 200)).mpr
    (pow_lt_pow_right₀ hb (by decide))

theorem cut_zero : p.fan.cut 0 = -p.U := by simp [fan]

theorem cut_last : p.fan.cut (Fin.last _) = p.U := by
  change -p.U + p.mesh * (p.count : ℝ) = _
  rw [mesh, div_mul_cancel₀ _ (Nat.cast_pos.mpr p.count_pos).ne']
  ring

variable {p} {P : Plane}

namespace Bin

variable {i : p.Bin}

private theorem reg_iff : i.reg ↔ ∃ j, i = Fan.Bin.mid j := by
  cases i <;> simp [reg]
  exact ⟨_, rfl⟩

theorem reg.length (h : i.reg) : i.hi - i.lo = p.mesh := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp [hi, lo, fan]
  ring

set_option maxRecDepth 10000 in
theorem reg.lo_lt_hi (h : i.reg) : i.lo < i.hi :=
  sub_pos.mp <| h.length.symm ▸ p.mesh_pos

theorem reg.neg_U_le_lo (h : i.reg) : -p.U ≤ i.lo := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  rw [← cut_zero]
  exact p.fan.mono (Fin.zero_le _)

theorem reg.hi_le_U (h : i.reg) : i.hi ≤ p.U := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  rw [← cut_last]
  exact p.fan.mono (Fin.le_last _)

theorem reg.abs_le (h : i.reg) {t : ℝ} (ht : t ∈ i.I) : |t| ≤ p.U :=
  by
    rw [abs_eq_max_neg]
    exact max_le (ht.2.trans h.hi_le_U) (neg_le.mpr (h.neg_U_le_lo.trans ht.1))

theorem reg.dist_le (h : i.reg) {t u : ℝ} (ht : t ∈ i.I) (hu : u ∈ i.I) :
    |t - u| ≤ p.wf := by
  refine le_trans ?_ p.mesh_le
  rw [← h.length, abs_sub_le_iff]
  exact ⟨sub_le_sub ht.2 hu.1, sub_le_sub hu.2 ht.1⟩

private theorem inner_x : ⟪p.fan.x, P⟫ = P 0 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]

private theorem inner_y : ⟪p.fan.y, P⟫ = P 1 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]

/- For regular bins, the open sector is exactly the open interval of
slopes in the positive-horizontal half-plane. -/
theorem reg.sector_iff (h : i.reg) :
    P ∈ i.sector ↔ 0 < P 0 ∧ slope P ∈ Ioo i.lo i.hi := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y,
    slope, mem_Ioo, lo, hi]
  refine and_congr_right fun h => ?_
  rw [lt_div_iff₀ h, div_lt_iff₀ h]

theorem reg.sector (h : i.reg) (hP : P ∈ i.sector) :
    0 < P 0 ∧ slope P ∈ i.I :=
  (h.sector_iff.mp hP).imp_right fun h => ⟨h.1.le, h.2.le⟩

theorem reg.cover (h : i.reg) (hP : 0 < P 0) (hs : slope P ∈ i.I) :
    P ∈ p.fan.cover i := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp only [Fan.cover, mem_ofPred_eq, inner_x, inner_y]
  exact ⟨hP.le, (le_div_iff₀ hP).mp hs.1, (div_le_iff₀ hP).mp hs.2⟩

set_option maxRecDepth 10000 in
theorem reg_of_mem (h : P ∈ i.sector) (hs : 0 < P 0) (hb : |slope P| ≤ p.U) :
    i.reg := by
  cases i with
  | back =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x] at h
    exact (not_lt_of_ge hs.le h).elim
  | low =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y, cut_zero] at h
    exact (not_lt_of_ge ((le_div_iff₀ hs).mp (abs_le.mp hb).1) h.2).elim
  | mid => trivial
  | high =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y, cut_last] at h
    exact (not_lt_of_ge ((div_le_iff₀ hs).mp (abs_le.mp hb).2) h.2).elim

set_option maxRecDepth 10000 in
theorem acceptX (h : i.reg) {t : ℝ} (ht : t ∈ i.I) (ht' : t ≤ -(2 * p.g)) : i.AcceptX := by
  refine ⟨h, ?_⟩
  linarith only [ht.1, ht', h.length, p.mesh_le, p.wf_lt_g]

set_option maxRecDepth 10000 in
theorem acceptY (h : i.reg) {t : ℝ} (ht : t ∈ i.I) (ht' : 2 * p.g ≤ t) : i.AcceptY := by
  refine ⟨h, ?_⟩
  linarith only [ht.2, ht', h.length, p.mesh_le, p.wf_lt_g]

end Bin

/- Every bounded slope is covered by a regular bin (closed interval;
coverage is not claimed for open sectors). -/
set_option maxRecDepth 10000 in
theorem exists_reg_bin (p : Params q) {t : ℝ} (h : |t| ≤ p.U) :
    ∃ i : p.Bin, i.reg ∧ t ∈ i.I := by
  by_contra! hall
  have step (j : Fin p.count) (hj : p.fan.cut j.castSucc ≤ t) : p.fan.cut j.succ < t :=
    lt_of_not_ge fun h' => hall (.mid j) trivial ⟨hj, h'⟩
  have all (j : Fin (p.count + 1)) : p.fan.cut j ≤ t := by
    induction j using Fin.induction with
    | zero => rw [cut_zero]; exact (abs_le.mp h).1
    | succ i hi => exact (step i hi).le
  let j : Fin p.count := ⟨p.count - 1, Nat.sub_lt p.count_pos (by decide)⟩
  have heq : j.succ = Fin.last _ := Fin.ext (Nat.sub_add_cancel p.count_pos)
  have := step j (all _)
  rw [heq, cut_last] at this
  exact not_lt_of_ge (abs_le.mp h).2 this

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Geometry/Fraction.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Geometry of the horizontal fraction test

For separated bins the ratio used in Definition t:retention is stable:
if some triple in the bins is good, every other triple satisfies the
same estimate with twice the tolerance. As a consequence, when two
input momenta in those sectors (also allowing very small inputs) sum to a
momentum in the retained output sector, each factor receives nearly the
desired horizontal momentum. We give an absolute error estimate when the
total horizontal momentum is bounded. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin

variable {q : ℕ} {p : Params q} {x y w : p.Bin} {n : ℕ} {a b c : ℝ}

set_option maxRecDepth 10000 in
theorem gap (hx : x.AcceptX) (hy : y.AcceptY) (ha : a ∈ x.I) (hb : b ∈ y.I) :
    p.g ≤ b - a := by
  linarith only [ha.2, hx.2, hy.2, hb.1, p.g_pos]

theorem Retain.regX (h : x.Retain y w n) : x.reg := h.1.1
theorem Retain.regY (h : x.Retain y w n) : y.reg := h.2.1.1
theorem Retain.regW (h : x.Retain y w n) : w.reg := h.2.2.1

/- Stability over a triple of slope bins. -/
set_option maxRecDepth 10000 in
theorem Retain.stable (h : x.Retain y w n)
    (ha : a ∈ x.I) (hb : b ∈ y.I) (hc : c ∈ w.I) :
    |(b - c) / (b - a) - 1 / n| ≤ 2 * p.chi := by
  obtain ⟨a', ha', b', hb', c', hc', hfrac⟩ := h.2.2.2
  have hab := gap h.1 h.2.1 ha hb
  have hab_pos := lt_of_lt_of_le p.g_pos hab
  -- The witnessed ratio is bounded.
  let r := (b' - c') / (b' - a')
  change |r - 1 / n| ≤ _ at hfrac
  have hr : |r| ≤ 2 := by
    have hn : |(1 : ℝ) / n| ≤ 1 := by
      rcases n with _ | n
      · simp
      rw [abs_of_nonneg (by positivity)]
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have := abs_sub_le r (1 / n) 0
    rw [sub_zero, sub_zero] at this
    linarith only [this, hfrac, hn, show p.chi ≤ 1 by exact (Classical.byContradiction
        (fun premise1 => let aux1_0 : ℝ := @Rules.L true ((↑p.k : ℝ));
                              let aux1_1 := @Asym.natLe 2 p.k p.k_ge;
                              let aux1_2 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
                              let aux1_3 : ℝ := @Rules.L true (p.B ^ 12);
                              let aux1_4 : ℝ := @Rules.L true ((p.B ^ 12)⁻¹);
                              show False from by linarith only [(show (1 : ℝ) ≤ (@Rules.L true p.B) from @chainWW 1 aux1_0
                                  (@Rules.L true p.B) (@chainWW 1 (@Rules.L true 2) aux1_0 (@RealTerm.eqGe (@Rules.L true 2) 1
                                  (@Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo))
                                  (@liftLe true 2 ((↑p.k : ℝ)) aux1_1 aux1_2)) (@liftLe true ((↑p.k : ℝ)) p.B p.k_le
                                  (@chainSW ((0 : ℝ)) 2 ((↑p.k : ℝ)) aux1_2 aux1_1))),
                                  (show (aux1_3 : ℝ) < ((0 : ℝ)) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < aux1_4 from @chainWS ((0 : ℝ)) (@Rules.L true 1) aux1_4 (@RealTerm.eqGe
                                  (@Rules.L true 1) ((0 : ℝ)) (@Rules.log_one_rule true)) (@liftLt true 1 ((p.B ^ 12)⁻¹)
                                  (@Asym.realNLe ((p.B ^ 12)⁻¹) 1 premise1) @Rules.one_rule)),
                                  (show (aux1_4 : ℝ) = -aux1_3 from (@Rules.inv_rules true (p.B ^ 12)).1)]),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_3 : ℝ) = (12 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 12 rfl).2).2).1)]))]
  have hr_eq : r * (b' - a') = b' - c' :=
    div_mul_cancel₀ _ (lt_of_lt_of_le p.g_pos (gap h.1 h.2.1 ha' hb')).ne'
  -- Perturbation moves three slopes by at most the mesh width.
  have hm : |(b - c) / (b - a) - r| ≤ p.chi := by
    rw [div_sub' hab_pos.ne',
      show b - c - (b - a) * r = (b - b') - (c - c') - r * ((b - b') - (a - a')) by
        linarith only [hr_eq]]
    rw [abs_div, abs_of_pos hab_pos]
    have hnum : |(b - b') - (c - c') - r * ((b - b') - (a - a'))| ≤
        (p.wf + p.wf) + 2 * (p.wf + p.wf) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · exact (abs_sub _ _).trans (add_le_add (h.regY.dist_le hb hb') (h.regW.dist_le hc hc'))
      rw [abs_mul]
      exact mul_le_mul hr ((abs_sub _ _).trans
        (add_le_add (h.regY.dist_le hb hb') (h.regX.dist_le ha ha')))
        (abs_nonneg _) (by norm_num)
    exact (div_le_div₀ ((abs_nonneg _).trans hnum) hnum p.g_pos hab).trans (by exact (Classical.byContradiction
        (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K true 5 1;
                              let aux1_1 : ℝ := @Rules.L true (p.B ^ 12);
                              let aux1_2 : ℝ := @Rules.L true ((p.B ^ 12)⁻¹);
                              let aux1_3 := @Rules.inv_rules true (p.B ^ 12);
                              let aux1_4 := (@Rules.npowLit true p.B 12 rfl).2;
                              let aux1_5 : ℝ := @Rules.L true ((p.B ^ 200)⁻¹⁻¹);
                              let aux1_6 : ℝ := @Rules.L true ((p.B ^ 200)⁻¹);
                              let aux1_7 := @Rules.inv_rules true ((p.B ^ 200)⁻¹);
                              let aux1_8 : ℝ := @Rules.L true (p.B ^ 200);
                              let aux1_9 := @Rules.inv_rules true (p.B ^ 200);
                              let aux1_10 : ℝ := @Rules.L true ((p.B ^ 250)⁻¹);
                              let aux1_11 : ℝ := @Rules.L true (p.B ^ 250);
                              let aux1_12 := @Rules.inv_rules true (p.B ^ 250);
                              let aux1_13 := (@Rules.npowLit true p.B 250 rfl).2;
                              let aux1_14 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_15 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_16 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_17 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_18 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_19 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_17)];
                              let aux1_20 : ℝ := (p.B ^ 200)⁻¹⁻¹ * (p.B ^ 250)⁻¹;
                              let aux1_21 : ℝ := @Rules.L true aux1_20;
                              let aux1_22 := @Rules.mul_rules true ((p.B ^ 200)⁻¹⁻¹) ((p.B ^ 250)⁻¹);
                              let aux1_23 : ℝ := ((p.B ^ 250)⁻¹ + (p.B ^ 250)⁻¹ + 2 * ((p.B ^ 250)⁻¹ + (p.B ^ 250)⁻¹)) *
                                  (p.B ^ 200)⁻¹⁻¹;
                              let aux1_24 : ℝ := (p.B ^ 250)⁻¹ + (p.B ^ 250)⁻¹ + 2 * ((p.B ^ 250)⁻¹ + (p.B ^ 250)⁻¹);
                              let aux1_25 := aux1_3.2.2.2.1 ((@Rules.powEvenRules p.B 12 (@Rules.powEven 6)).1);
                              let aux1_26 := @Asym.realNLe (((p.B ^ 250)⁻¹ + (p.B ^ 250)⁻¹ + 2 * ((p.B ^ 250)⁻¹ +
                                  (p.B ^ 250)⁻¹)) / (p.B ^ 200)⁻¹) ((p.B ^ 12)⁻¹) premise1;
                              let aux1_27 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_19 p.B_ge;
                              let aux1_28 : ℝ := (p.B ^ 200)⁻¹⁻¹ * ((p.B ^ 250)⁻¹ + (p.B ^ 250)⁻¹);
                              let aux1_29 : ℝ := (p.B ^ 200)⁻¹⁻¹ * (2 * ((p.B ^ 250)⁻¹ + (p.B ^ 250)⁻¹));
                              let aux1_30 : ℝ := (p.B ^ 250)⁻¹ + (p.B ^ 250)⁻¹;
                              let aux1_31 : ℝ := 2 * ((p.B ^ 250)⁻¹ + (p.B ^ 250)⁻¹);
                              let aux1_32 : ℝ := ((p.B ^ 250)⁻¹ + (p.B ^ 250)⁻¹ + 2 * ((p.B ^ 250)⁻¹ + (p.B ^ 250)⁻¹)) *
                                  ((p.B ^ 200)⁻¹⁻¹ * 1);
                              let aux1_33 : ℝ := (p.B ^ 200)⁻¹⁻¹ * 1;
                              let aux1_34 : ℝ := ((p.B ^ 250)⁻¹ + (p.B ^ 250)⁻¹ + 2 * ((p.B ^ 250)⁻¹ + (p.B ^ 250)⁻¹)) * 1;
                              let aux1_35 := @Monomial.Proof.single ((p.B ^ 200)⁻¹⁻¹);
                              let aux1_36 := @Monomial.Proof.single aux1_24;
                              let aux1_37 := @Monomial.Proof.rfl' aux1_28;
                              let aux1_38 := @Monomial.Proof.rfl' aux1_29;
                              let aux1_39 := @Monomial.Proof.rfl' aux1_20;
                              show False from by linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux1_2 : ℝ) = -aux1_1 from aux1_3.1),
                                  (show (aux1_1 : ℝ) = (12 * (@Rules.L true p.B)) from aux1_4.2.1),
                                  (show (aux1_5 : ℝ) = -aux1_6 from aux1_7.1), (show (aux1_6 : ℝ) = -aux1_8 from aux1_9.1),
                                  (show (aux1_10 : ℝ) = -aux1_11 from aux1_12.1),
                                  (show (aux1_8 : ℝ) = (200 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 200 rfl).2).2).1),
                                  (show (aux1_11 : ℝ) = (250 * (@Rules.L true p.B)) from aux1_13.2.1),
                                  (show (aux1_14 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_16 : ℝ) = aux1_15 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_17),
                                  (show (aux1_15 : ℝ) = ((4 * aux1_14) + aux1_18)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_18 : ℝ) = (4 * aux1_0) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show (aux1_16 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_19),
                                  (show (aux1_21 : ℝ) = (aux1_5 + aux1_10) from aux1_22.2.2.2.2.2.2.2.2.2.2.1 (aux1_22.1
                                  (@RealTerm.notLe ((p.B ^ 200)⁻¹⁻¹) ((0 : ℝ)) (@revEq
                                  (@RealTerm.le ((p.B ^ 200)⁻¹⁻¹) ((0 : ℝ))) aux1_23 ((0 : ℝ))
                                  (((((((((((@Rules.mul_rules true aux1_24 ((p.B ^ 200)⁻¹⁻¹)).2).2).2).2).2).2).2).2).2).1
                                  (aux1_7.2.2.2.1 (aux1_9.2.2.2.1 ((@Rules.powEvenRules p.B 200 (@Rules.powEven 100)).1))))
                                  (@chainWS ((0 : ℝ)) ((p.B ^ 12)⁻¹) aux1_23 aux1_25 aux1_26))) (aux1_12.2.1
                                  (aux1_13.1 aux1_27)))), (show (aux1_2 : ℝ) ≤ (aux1_21 + (3 *
                                  (@Rules.L true 2))) from @Rules.compareLe true false false 0 3 ((p.B ^ 12)⁻¹) aux1_20
                                  (aux1_3.2.1 (aux1_4.1 aux1_27)) (show (((p.B ^ 12)⁻¹) : ℝ) ≤ (8 * aux1_20) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) ≤ ((p.B ^ 12)⁻¹) from aux1_25),
                                  (show (((p.B ^ 12)⁻¹) : ℝ) < aux1_23 from aux1_26),
                                  (show (aux1_23 : ℝ) = (aux1_28 + aux1_29)
                                  from @Monomial.Proof.dist ((p.B ^ 200)⁻¹⁻¹) aux1_24 (aux1_30 + aux1_31) aux1_23
                                  (aux1_28 + aux1_29) (@Monomial.Proof.join ((p.B ^ 200)⁻¹⁻¹ * ((p.B ^ 250)⁻¹ +
                                  (p.B ^ 250)⁻¹ + 2 * ((p.B ^ 250)⁻¹ + (p.B ^ 250)⁻¹))) aux1_23 aux1_32
                                  (@Monomial.Proof.merge ((p.B ^ 200)⁻¹⁻¹) aux1_24 aux1_33 aux1_34 aux1_32 aux1_35 aux1_36
                                  (@Monomial.Proof.takeR aux1_24 aux1_33 1 aux1_33 (@Monomial.Proof.right aux1_33)))
                                  (@Monomial.Proof.merge aux1_24 ((p.B ^ 200)⁻¹⁻¹) aux1_34 aux1_33 aux1_32 aux1_36 aux1_35
                                  (@Monomial.Proof.takeL aux1_24 1 aux1_33 aux1_33 (@Monomial.Proof.left aux1_33))))
                                  (@Monomial.Proof.add ((p.B ^ 200)⁻¹⁻¹) aux1_30 aux1_31 aux1_28 aux1_29 aux1_37 aux1_38)
                                  (@Rules.add_rule aux1_30 aux1_31)), (show (aux1_28 : ℝ) = (aux1_20 + aux1_20)
                                  from @Monomial.Proof.dist ((p.B ^ 200)⁻¹⁻¹) aux1_30 (((p.B ^ 250)⁻¹) + ((p.B ^ 250)⁻¹)) aux1_28
                                  (aux1_20 + aux1_20) aux1_37 (@Monomial.Proof.add ((p.B ^ 200)⁻¹⁻¹) ((p.B ^ 250)⁻¹)
                                  ((p.B ^ 250)⁻¹) aux1_20 aux1_20 aux1_39 aux1_39)
                                  (@Rules.add_rule ((p.B ^ 250)⁻¹) ((p.B ^ 250)⁻¹))),
                                  (show (aux1_29 : ℝ) = (2 * aux1_28) from @Monomial.Proof.dist ((p.B ^ 200)⁻¹⁻¹) aux1_31
                                  (2 * aux1_30) aux1_29 (2 * aux1_28) aux1_38
                                  (@Monomial.Proof.scale ((p.B ^ 200)⁻¹⁻¹) 2 aux1_30 aux1_28 aux1_37)
                                  (@Rules.Scale.linear aux1_31 aux1_30 false 2 0 (@Rules.Scale.left 2 aux1_30 false 2 1
                                  (@Rules.Scale.nat 2))))]))])))
  rw [two_mul]
  exact (abs_sub_le _ r _).trans (add_le_add hm hfrac)

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {P X Y : Plane}

/- Approximate a momentum either in the sector of a regular bin, or very
small, by a multiple of a vector in the closed sector, controlling vertical error. -/
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem near_sector (hx : x.reg)
    (hX : X ∈ x.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4) :
    ∃ a ∈ x.I, |X 1 - a * X 0| ≤ (p.B ^ 300)⁻¹ := by
  rcases hX with h | h
  · obtain ⟨hX, hs⟩ := hx.sector h
    refine ⟨_, hs, ?_⟩
    rw [slope, div_mul_cancel₀ _ hX.ne', sub_self, abs_zero]
    exact inv_nonneg.mpr (pow_nonneg p.B_pos.le _)
  · have hlo : x.lo ∈ x.I := ⟨le_rfl, hx.lo_lt_hi.le⟩
    refine ⟨_, hlo, ?_⟩
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖X 1‖ + ‖x.lo * X 0‖ := norm_sub_le _ _
      _ ≤ ‖X‖ + p.U * ‖X‖ := by
        rw [norm_mul]
        exact add_le_add (PiLp.norm_apply_le X 1) (mul_le_mul
          (by simpa only [Real.norm_eq_abs] using hx.abs_le hlo)
          (PiLp.norm_apply_le X 0) (norm_nonneg _) p.U_pos.le)
      _ ≤ _ := by
        have hb : 2 ≤ p.B := le_trans (by norm_num) p.B_ge
        have hb1 : 1 ≤ p.B := one_le_two.trans hb
        have hu : 1 ≤ p.U := one_le_pow₀ hb1
        have hc : 1 + p.U ≤ p.B ^ 131 := by
          rw [pow_succ p.B 130]
          exact (add_le_add_left hu p.U).trans
            (by rw [← mul_two]; exact mul_le_mul_of_nonneg_left hb p.U_pos.le)
        rw [← one_div, le_div_iff₀ (pow_pos p.B_pos _)]
        apply le_of_mul_le_mul_right _ (pow_pos p.B_pos 4)
        rw [one_mul]
        refine le_trans ?_ h
        calc
          _ = ((1 + p.U) * p.B ^ (300 + 4)) * ‖X‖ := by
            rw [pow_add, mul_assoc (_ + _) (p.B ^ 300)]
            rw [mul_right_comm (1 + p.U), add_mul 1 p.U, one_mul]
          _ ≤ (p.B ^ 131 * p.B ^ (300 + 4)) * ‖X‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
              (pow_nonneg p.B_pos.le _)) (norm_nonneg _)
          _ ≤ p.W * ‖X‖ := by
            rw [← pow_add]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hb1 (show 131 + (300 + 4) ≤ 5000 by decide)) (norm_nonneg _)

/- The first factor's horizontal momentum is pinned near one nth of
the total. See (t:pin). -/
set_option maxRecDepth 10000 in
private theorem Retain.near_horizontal (h : x.Retain y w n)
    (hX : X ∈ x.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4)
    (hY : Y ∈ y.sector ∨ p.W * ‖Y‖ ≤ p.B ^ 4)
    (e : X + Y = P) (hP : 0 < P 0) (hB : P 0 ≤ p.B ^ 2)
    (hs : slope P ∈ w.I) :
    |X 0 - P 0 / n| ≤ (p.B ^ 8)⁻¹ := by
  obtain ⟨a, ha, haX⟩ := near_sector h.regX hX
  obtain ⟨b, hb, hbY⟩ := near_sector h.regY hY
  have hg := gap h.1 h.2.1 ha hb
  have hab := lt_of_lt_of_le p.g_pos hg
  -- Solve for X's contribution. First term: exact weighted average
  -- formula using the bin slopes. Second: vertical errors divided by gap.
  have eqn :
      X 0 - P 0 / n =
      ((b - slope P) / (b - a) - 1 / n) * P 0 +
      ((X 1 - a * X 0) + (Y 1 - b * Y 0)) / (b - a) := by
    rw [sub_mul, one_div_mul_eq_div, div_mul_eq_mul_div, sub_mul,
      slope, div_mul_cancel₀ _ hP.ne', sub_add_eq_add_sub, ← add_div]
    congr 1
    rw [eq_div_iff hab.ne', ← e]
    simp only [PiLp.add_apply]
    ring
  rw [eqn]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_div, abs_of_pos hab, abs_of_pos hP]
  calc
    _ ≤ (2 * p.chi) * p.B ^ 2 + ((p.B ^ 300)⁻¹ + (p.B ^ 300)⁻¹) / p.g := by
      exact add_le_add
        (mul_le_mul (h.stable ha hb hs) hB hP.le (mul_nonneg (by norm_num) p.chi_pos.le))
        (div_le_div₀ (by exact (Classical.byContradiction (fun premise1
            => let aux1_0 := ((((@Rules.inv_rules true (p.B ^ 300)).2).2).2).1 ((@Rules.powEvenRules p.B 300 (@Rules.powEven 150)).1);
                             let aux1_1 : ℝ := (p.B ^ 300)⁻¹ + (p.B ^ 300)⁻¹;
                             show False from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ ((p.B ^ 300)⁻¹) from aux1_0),
                                 (show (((0 : ℝ)) : ℝ) ≤ ((p.B ^ 300)⁻¹) from aux1_0),
                                 (show (aux1_1 : ℝ) < ((0 : ℝ)) from @Asym.realNLe 0 aux1_1 premise1),
                                 (show (aux1_1 : ℝ) = (((p.B ^ 300)⁻¹) + ((p.B ^ 300)⁻¹))
                                 from @Rules.add_rule ((p.B ^ 300)⁻¹) ((p.B ^ 300)⁻¹))])))
          ((abs_add_le _ _).trans (add_le_add haX hbY)) p.g_pos hg)
    _ ≤ _ := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K true 5 1;
                    let aux1_1 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
                    let aux1_2 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
                    let aux1_3 : ℝ := @Rules.L true (p.B ^ 8);
                    let aux1_4 : ℝ := @Rules.L true ((p.B ^ 8)⁻¹);
                    let aux1_5 := @Rules.inv_rules true (p.B ^ 8);
                    let aux1_6 := (@Rules.npowLit true p.B 8 rfl).2;
                    let aux1_7 : ℝ := @Rules.L true (p.B ^ 2);
                    let aux1_8 := (@Rules.npowLit true p.B 2 rfl).2;
                    let aux1_9 : ℝ := @Rules.L true ((p.B ^ 12)⁻¹);
                    let aux1_10 : ℝ := @Rules.L true (p.B ^ 12);
                    let aux1_11 := @Rules.inv_rules true (p.B ^ 12);
                    let aux1_12 : ℝ := @Rules.Scale.K true 2 1;
                    let aux1_13 := @Rules.Scale.K2 true;
                    let aux1_14 := (@Rules.npowLit true p.B 12 rfl).2;
                    let aux1_15 : ℝ := @Rules.Scale.K true 10000 1;
                    let aux1_16 : ℝ := @Rules.L true (10 ^ 4);
                    let aux1_17 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                    let aux1_18 := @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_17;
                    let aux1_19 : ℝ := @Rules.Scale.K true 625 1;
                    let aux1_20 := @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl;
                    let aux1_21 := @Rules.Scale.Kpower true 625 4 5 rfl;
                    let aux1_22 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                        (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((10 ^ 4) : ℝ) = (10000 * 1)
                        from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_17)];
                    let aux1_23 := @liftLe true (10 ^ 4) p.B p.B_ge aux1_22;
                    let aux1_24 : ℝ := p.B ^ 2 * (p.B ^ 12)⁻¹;
                    let aux1_25 : ℝ := @Rules.L true aux1_24;
                    let aux1_26 := @Rules.mul_rules true (p.B ^ 2) ((p.B ^ 12)⁻¹);
                    let aux1_27 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_22 p.B_ge;
                    let aux1_28 := aux1_5.2.1 (aux1_6.1 aux1_27);
                    let aux1_29 : ℝ := 2 * (p.B ^ 12)⁻¹ * p.B ^ 2 + ((p.B ^ 300)⁻¹ + (p.B ^ 300)⁻¹) / (p.B ^ 200)⁻¹;
                    let aux1_30 : ℝ := 2 * (p.B ^ 12)⁻¹ * p.B ^ 2;
                    let aux1_31 : ℝ := ((p.B ^ 300)⁻¹ + (p.B ^ 300)⁻¹) * (p.B ^ 200)⁻¹⁻¹;
                    let aux1_32 : ℝ := 2 * (p.B ^ 12)⁻¹ * (p.B ^ 2 * 1);
                    let aux1_33 : ℝ := 2 * (p.B ^ 12)⁻¹ * 1;
                    let aux1_34 := @Monomial.Proof.single (p.B ^ 2);
                    let aux1_35 := @Monomial.Proof.single (2 * (p.B ^ 12)⁻¹);
                    let aux1_36 : ℝ := (p.B ^ 200)⁻¹⁻¹ * (p.B ^ 300)⁻¹;
                    let aux1_37 : ℝ := (p.B ^ 300)⁻¹ + (p.B ^ 300)⁻¹;
                    let aux1_38 : ℝ := ((p.B ^ 300)⁻¹ + (p.B ^ 300)⁻¹) * ((p.B ^ 200)⁻¹⁻¹ * 1);
                    let aux1_39 : ℝ := (p.B ^ 200)⁻¹⁻¹ * 1;
                    let aux1_40 : ℝ := ((p.B ^ 300)⁻¹ + (p.B ^ 300)⁻¹) * 1;
                    let aux1_41 := @Monomial.Proof.single ((p.B ^ 200)⁻¹⁻¹);
                    let aux1_42 := @Monomial.Proof.single aux1_37;
                    let aux1_43 := @Monomial.Proof.rfl' aux1_36;
                    let aux1_44 : ℝ := @Rules.L true aux1_36;
                    let aux1_45 : ℝ := @Rules.L true ((p.B ^ 200)⁻¹⁻¹);
                    let aux1_46 : ℝ := @Rules.L true ((p.B ^ 200)⁻¹);
                    let aux1_47 := @Rules.inv_rules true ((p.B ^ 200)⁻¹);
                    let aux1_48 : ℝ := @Rules.L true ((p.B ^ 300)⁻¹);
                    let aux1_49 : ℝ := @Rules.L true (p.B ^ 300);
                    let aux1_50 := @Rules.inv_rules true (p.B ^ 300);
                    let aux1_51 : ℝ := @Rules.L true (p.B ^ 200);
                    let aux1_52 := @Rules.inv_rules true (p.B ^ 200);
                    let aux1_53 := (@Rules.npowLit true p.B 300 rfl).2;
                    let aux1_54 := (@Rules.npowLit true p.B 200 rfl).2;
                    let aux1_55 := @Rules.mul_rules true ((p.B ^ 200)⁻¹⁻¹) ((p.B ^ 300)⁻¹);
                    show False from by linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
                        (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux1_2),
                        (show (aux1_4 : ℝ) = -aux1_3 from aux1_5.1), (show (aux1_3 : ℝ) = (8 *
                        (@Rules.L true p.B)) from aux1_6.2.1), (show (aux1_7 : ℝ) = (2 * (@Rules.L true p.B)) from aux1_8.2.1),
                        (show (aux1_9 : ℝ) = -aux1_10 from aux1_11.1), (show (aux1_12 : ℝ) = (@Rules.L true 2) from aux1_13),
                        (show (aux1_10 : ℝ) = (12 * (@Rules.L true p.B)) from aux1_14.2.1),
                        (show (aux1_16 : ℝ) = aux1_15 from aux1_18), (show (aux1_15 : ℝ) = ((4 * aux1_12) + aux1_19)
                        from aux1_20), (show (aux1_19 : ℝ) = (4 * aux1_0) from aux1_21),
                        (show (aux1_16 : ℝ) ≤ (@Rules.L true p.B) from aux1_23),
                        (show (aux1_25 : ℝ) = (aux1_7 + aux1_9) from aux1_26.2.2.2.2.2.2.2.2.2.2.1 (aux1_26.1 (aux1_8.1 aux1_27)
                        (aux1_11.2.1 (aux1_14.1 aux1_27)))), (show (aux1_4 : ℝ) ≤ (aux1_25 + (2 *
                        (@Rules.L true 2))) from @Rules.compareLe true false false 0 2 ((p.B ^ 8)⁻¹) aux1_24 aux1_28
                        (show (((p.B ^ 8)⁻¹) : ℝ) ≤ (4 * aux1_24) from by linarith only [
                        (show (((p.B ^ 8)⁻¹) : ℝ) < aux1_29 from @Asym.realNLe aux1_29 ((p.B ^ 8)⁻¹) premise1),
                        (show (aux1_29 : ℝ) = (aux1_30 + aux1_31) from @Rules.add_rule aux1_30 (((p.B ^ 300)⁻¹ + (p.B ^ 300)⁻¹) /
                        (p.B ^ 200)⁻¹)), (show (aux1_30 : ℝ) = (2 * aux1_24)
                        from @Monomial.Proof.dist (p.B ^ 2) (2 * (p.B ^ 12)⁻¹) (2 * ((p.B ^ 12)⁻¹)) aux1_30 (2 * aux1_24)
                        (@Monomial.Proof.join (p.B ^ 2 * (2 * (p.B ^ 12)⁻¹)) aux1_30 aux1_32
                        (@Monomial.Proof.merge (p.B ^ 2) (2 * (p.B ^ 12)⁻¹) (p.B ^ 2 * 1) aux1_33 aux1_32 aux1_34 aux1_35
                        (@Monomial.Proof.takeR (2 * (p.B ^ 12)⁻¹) (p.B ^ 2 * 1) 1 (p.B ^ 2 * 1)
                        (@Monomial.Proof.right (p.B ^ 2 * 1)))) (@Monomial.Proof.merge (2 * (p.B ^ 12)⁻¹) (p.B ^ 2) aux1_33
                        (p.B ^ 2 * 1) aux1_32 aux1_35 aux1_34 (@Monomial.Proof.takeL (2 * (p.B ^ 12)⁻¹) 1 (p.B ^ 2 * 1)
                        (p.B ^ 2 * 1) (@Monomial.Proof.left (p.B ^ 2 * 1)))))
                        (@Monomial.Proof.scale (p.B ^ 2) 2 ((p.B ^ 12)⁻¹) aux1_24 (@Monomial.Proof.rfl' aux1_24))
                        (@Rules.Scale.linear (2 * (p.B ^ 12)⁻¹) ((p.B ^ 12)⁻¹) false 2 0
                        (@Rules.Scale.left 2 ((p.B ^ 12)⁻¹) false 2 1 (@Rules.Scale.nat 2)))),
                        (show (aux1_31 : ℝ) = (aux1_36 + aux1_36) from @Monomial.Proof.dist ((p.B ^ 200)⁻¹⁻¹) aux1_37
                        (((p.B ^ 300)⁻¹) + ((p.B ^ 300)⁻¹)) aux1_31 (aux1_36 + aux1_36)
                        (@Monomial.Proof.join ((p.B ^ 200)⁻¹⁻¹ * ((p.B ^ 300)⁻¹ + (p.B ^ 300)⁻¹)) aux1_31 aux1_38
                        (@Monomial.Proof.merge ((p.B ^ 200)⁻¹⁻¹) aux1_37 aux1_39 aux1_40 aux1_38 aux1_41 aux1_42
                        (@Monomial.Proof.takeR aux1_37 aux1_39 1 aux1_39 (@Monomial.Proof.right aux1_39)))
                        (@Monomial.Proof.merge aux1_37 ((p.B ^ 200)⁻¹⁻¹) aux1_40 aux1_39 aux1_38 aux1_42 aux1_41
                        (@Monomial.Proof.takeL aux1_37 1 aux1_39 aux1_39 (@Monomial.Proof.left aux1_39))))
                        (@Monomial.Proof.add ((p.B ^ 200)⁻¹⁻¹) ((p.B ^ 300)⁻¹) ((p.B ^ 300)⁻¹) aux1_36 aux1_36 aux1_43 aux1_43)
                        (@Rules.add_rule ((p.B ^ 300)⁻¹) ((p.B ^ 300)⁻¹))),
                        (show ((4 * aux1_36) : ℝ) < ((p.B ^ 8)⁻¹) from @RealTerm.notLe ((p.B ^ 8)⁻¹) (4 * aux1_36) (@revLe
                        (@RealTerm.le ((p.B ^ 8)⁻¹) (4 * aux1_36)) aux1_4 (aux1_44 + (2 * (@Rules.L true 2)))
                        (@Rules.compareLe true false false 0 2 ((p.B ^ 8)⁻¹) aux1_36 aux1_28)
                        (show ((aux1_44 + (2 * (@Rules.L true 2))) : ℝ) < aux1_4 from by linarith only [
                        (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
                        (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux1_2),
                        (show (aux1_4 : ℝ) = -aux1_3 from aux1_5.1), (show (aux1_3 : ℝ) = (8 *
                        (@Rules.L true p.B)) from aux1_6.2.1), (show (aux1_45 : ℝ) = -aux1_46 from aux1_47.1),
                        (show (aux1_12 : ℝ) = (@Rules.L true 2) from aux1_13), (show (aux1_48 : ℝ) = -aux1_49 from aux1_50.1),
                        (show (aux1_46 : ℝ) = -aux1_51 from aux1_52.1), (show (aux1_49 : ℝ) = (300 *
                        (@Rules.L true p.B)) from aux1_53.2.1), (show (aux1_51 : ℝ) = (200 *
                        (@Rules.L true p.B)) from aux1_54.2.1), (show (aux1_16 : ℝ) = aux1_15 from aux1_18),
                        (show (aux1_15 : ℝ) = ((4 * aux1_12) + aux1_19) from aux1_20),
                        (show (aux1_19 : ℝ) = (4 * aux1_0) from aux1_21), (show (aux1_16 : ℝ) ≤ (@Rules.L true p.B) from aux1_23),
                        (show (aux1_44 : ℝ) = (aux1_45 + aux1_48) from aux1_55.2.2.2.2.2.2.2.2.2.2.1 (aux1_55.1 (aux1_47.2.1
                        (aux1_52.2.1 (aux1_54.1 aux1_27))) (aux1_50.2.1 (aux1_53.1 aux1_27))))])))]))]))

theorem Retain.pin_of_near {d : ℕ} (h : x.Retain y w (d + 1)) (hd : 0 < d)
    (hX : X ∈ x.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4)
    (hY : Y ∈ y.sector ∨ p.W * ‖Y‖ ≤ p.B ^ 4)
    (e : X + Y = P) (hP : 0 < P 0) (hB : P 0 ≤ p.B ^ 2)
    (hs : slope P ∈ w.I) :
    |X 0 - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ ∧
      |Y 0 / d - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ := by
  have hx := h.near_horizontal hX hY e hP hB hs
  refine ⟨hx, ?_⟩
  have hsum : X 0 + Y 0 = P 0 := congrArg (fun Q : Plane => Q 0) e
  have eqn : Y 0 / d - P 0 / (d + 1 : ℕ) = -(X 0 - P 0 / (d + 1 : ℕ)) / d := by
    rw [← hsum]
    push_cast
    field_simp
    ring
  rw [eqn, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (d : ℝ))]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  exact (div_le_self (abs_nonneg _) hd1).trans hx

/- Conversely, for a momentum sum in the prescribed bins, a horizontal
fraction within the tolerance suffices for retention. The momentum slopes
themselves are witnesses. -/
set_option maxRecDepth 10000 in
theorem retain (hx : x.AcceptX) (hy : y.AcceptY) (hw : w.reg)
    (hX : 0 < X 0) (hY : 0 < Y 0) (e : X + Y = P)
    (hX' : slope X ∈ x.I) (hY' : slope Y ∈ y.I) (hs : slope P ∈ w.I)
    (hfrac : |X 0 / P 0 - 1 / n| ≤ p.chi) :
    x.Retain y w n := by
  have hP : 0 < P 0 := e ▸ (show 0 < (X + Y) 0 from add_pos hX hY)
  have hg := lt_of_lt_of_le p.g_pos (gap hx hy hX' hY')
  have efrac : (slope Y - slope P) / (slope Y - slope X) = X 0 / P 0 := by
    rw [div_eq_div_iff hg.ne' hP.ne', ← e]
    simp only [slope, PiLp.add_apply]
    field_simp
    ring
  exact ⟨hx, hy, hw, _, hX', _, hY', _, hs, by rwa [efrac]⟩

theorem exists_retain (hx : x.AcceptX) (hy : y.AcceptY)
    (hX : 0 < X 0) (hY : 0 < Y 0) (e : X + Y = P)
    (hX' : slope X ∈ x.I) (hY' : slope Y ∈ y.I)
    (hfrac : |X 0 / P 0 - 1 / n| ≤ p.chi) :
    ∃ w : p.Bin, x.Retain y w n ∧ slope P ∈ w.I := by
  have hs : |slope P| ≤ p.U := by
    have hx := hx.1.abs_le hX'
    have hy := hy.1.abs_le hY'
    rw [slope, abs_div, abs_of_pos hX, div_le_iff₀ hX] at hx
    rw [slope, abs_div, abs_of_pos hY, div_le_iff₀ hY] at hy
    rw [← e, slope, abs_div, PiLp.add_apply, PiLp.add_apply, abs_of_pos (add_pos hX hY),
      div_le_iff₀ (add_pos hX hY), mul_add]
    exact (abs_add_le _ _).trans (add_le_add hx hy)
  obtain ⟨w, hw, hs⟩ := p.exists_reg_bin hs
  exact ⟨w, retain hx hy hw hX hY e hX' hY' hs hfrac, hs⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Geometry/Wall.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Fan walls

For sufficiently positive horizontal coordinate, small support at a wall
forces membership in the open sector, hence walls for all other bins have
large support.
Here we apply the pin estimate to two wall profiles; their arguments need
not separately be away from the origin. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} (p : Params q) {P : Plane}

set_option maxRecDepth 80000 in
theorem wall_large (h : p.eta ≤ P 0) : p.B ^ 4 < p.W * ‖P‖ := by
  have h' : p.eta ≤ ‖P‖ :=
    h.trans ((le_abs_self _).trans (PiLp.norm_apply_le P 0))
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (p.B ^ 5000 * ‖P‖);
      let aux1_1 : ℝ := @Rules.L true (p.B ^ 4);
      let aux1_2 := @Rules.mul_rules true (p.B ^ 5000) ‖P‖;
      let aux1_3 := (@Rules.npowLit true p.B 5000 rfl).2;
      let aux1_4 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
      let aux1_5 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_4)];
      let aux1_6 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_5 p.B_ge;
      let aux1_7 := @Rules.inv_rules true (p.B ^ 2);
      let aux1_8 := (@Rules.npowLit true p.B 2 rfl).2;
      let aux1_9 := aux1_7.2.1 (aux1_8.1 aux1_6);
      let aux1_10 := aux1_2.1 (aux1_3.1 aux1_6) (@chainSW ((0 : ℝ)) ((p.B ^ 2)⁻¹) ‖P‖ aux1_9 h');
      let aux1_11 : ℝ := @Rules.L true (p.B ^ 2);
      let aux1_12 : ℝ := @Rules.L true ((p.B ^ 2)⁻¹);
      let aux1_13 : ℝ := @Rules.L true (p.B ^ 5000);
      let aux1_14 : ℝ := @Rules.Scale.K true 10000 1;
      let aux1_15 : ℝ := @Rules.L true (10 ^ 4);
      let aux1_16 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_17 : ℝ := @Rules.Scale.K true 625 1;
      let aux1_18 : ℝ := @Rules.Scale.K true 5 1;
      show False from by linarith only [(show (aux1_0 : ℝ) ≤ aux1_1 from @liftLe true (p.B ^ 5000 * ‖P‖) (p.B ^ 4)
          (@Asym.realNLt (p.B ^ 4) (p.B ^ 5000 * ‖P‖) premise1) aux1_10), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
          (show (aux1_12 : ℝ) = -aux1_11 from aux1_7.1), (show (aux1_1 : ℝ) = (4 *
          (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 4 rfl).2).2).1),
          (show (aux1_11 : ℝ) = (2 * (@Rules.L true p.B)) from aux1_8.2.1),
          (show (aux1_13 : ℝ) = (5000 * (@Rules.L true p.B)) from aux1_3.2.1),
          (show (aux1_15 : ℝ) = aux1_14 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_4),
          (show (aux1_14 : ℝ) = ((4 * aux1_16) + aux1_17) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
          (show (aux1_16 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
          (show (aux1_17 : ℝ) = (4 * aux1_18) from @Rules.Scale.Kpower true 625 4 5 rfl),
          (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_18) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
          (show (aux1_15 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_5),
          (show (aux1_12 : ℝ) ≤ (@Rules.L true ‖P‖) from @liftLe true ((p.B ^ 2)⁻¹) ‖P‖ h' aux1_9),
          (show (aux1_0 : ℝ) = (aux1_13 + (@Rules.L true ‖P‖)) from aux1_2.2.2.2.2.2.2.2.2.2.2.1 aux1_10)]))

variable {p}

namespace Bin

variable {i j : p.Bin} {U V : Cell}

theorem eq_of_sector_cover (hi : P ∈ i.sector) (hj : P ∈ p.fan.cover j) : i = j :=
  p.fan.unique hi hj

theorem eq_of_sector (hi : P ∈ i.sector) (hj : P ∈ j.sector) : i = j :=
  eq_of_sector_cover hi (p.fan.inside_subset_cover j hj)

theorem reg.notMem_sector (hi : i.reg)
    (hP : 0 < P 0) (hs : slope P ∈ i.I) (hj : j ≠ i) : P ∉ j.sector :=
  fun h => hj (eq_of_sector_cover h (hi.cover hP hs))

theorem Wall.mono (h : i.Wall U) (hle : U ≤ V) : i.Wall V :=
  fun P hp => (h P hp).trans (Cell.support_mono hle P)

set_option maxRecDepth 80000 in
theorem Wall.sector (h : i.Wall U)
    (hP : p.eta ≤ P 0) (hs : U.support P ≤ p.B ^ 4) :
    P ∈ i.sector := by
  by_contra ho
  exact (p.wall_large hP).not_ge ((h P ho).trans hs)

theorem Wall.unique (hi : i.Wall U) (hj : j.Wall V)
    (hP : p.eta ≤ P 0) (hU : U.support P ≤ p.B ^ 4) (hV : V.support P ≤ p.B ^ 4) :
    i = j :=
  eq_of_sector (hi.sector hP hU) (hj.sector hP hV)

theorem Wall.near (h : i.Wall U) (hs : U.support P ≤ p.B ^ 4) :
    P ∈ i.sector ∨ p.W * ‖P‖ ≤ p.B ^ 4 :=
  or_iff_not_imp_left.mpr fun hp => (h P hp).trans hs

/- Pinning used for propagation through a filtered product. -/
theorem Retain.pin {x y w : p.Bin} {d : ℕ} {X Y : Plane}
    (h : x.Retain y w (d + 1)) (hd : 0 < d)
    (hx : x.Wall U) (hy : y.Wall V)
    (hX : U.support X ≤ p.B ^ 4) (hY : V.support Y ≤ p.B ^ 4)
    (e : X + Y = P) (hP : 0 < P 0) (hB : P 0 ≤ p.B ^ 2)
    (hs : slope P ∈ w.I) :
    |X 0 - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ ∧
      |Y 0 / d - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ :=
  h.pin_of_near hd (hx.near hX) (hy.near hY) e hP hB hs

end Bin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Band.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # The band of normalized horizontal momentum

In the propagation lemma (t:prop), an estimate is sought at each node
when the normalized horizontal momentum (horizontal momentum divided
by assigned degree) lies in the node's band. This is a fixed interval
(the window) progressively trimmed with node height.

This file controls errors when the estimate is propagated across

* a multiplication with pinning as in (t:pin);
* a permutation, using the large wall of the controller.

In each case we want to propagate through a product `x * y`. If output
momentum `P = Px + Py` is in band, the relevant operand momenta are
again in band: their normalized horizontals are sufficiently close to
the output's. Across other gates propagation costs no band loss. -/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}

namespace Propagate

/- A closed interval in [B⁻², q], used for normalized horizontal momentum. -/
structure Window (p : Params q) where
  left : ℝ
  right : ℝ
  left_bound : p.eta ≤ left
  right_bound : right ≤ q

namespace Window

variable {p : Params q}

def trims (w : Window p) (h : ℕ) : Set ℝ :=
  Set.Icc (w.left + h * (p.B ^ 8)⁻¹) (w.right - h * (p.B ^ 8)⁻¹)

/- The band of a node of degree `i` and height `h`. -/
def band (w : Window p) (i h : ℕ) : Set Plane :=
  {P | P 0 / i ∈ w.trims h}

@[simp] lemma trims_zero (w : Window p) : w.trims 0 = Set.Icc w.left w.right := by
  simp [trims]

variable (w : Window p) {h h' i : ℕ} {P : Plane}

lemma trims_antitone : Antitone w.trims := by
  intro h h' hle
  have ht : (h : ℝ) * (p.B ^ 8)⁻¹ ≤ h' * (p.B ^ 8)⁻¹ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by have := p.B_pos; positivity)
  exact Set.Icc_subset_Icc (add_le_add le_rfl ht) (sub_le_sub le_rfl ht)

lemma band_antitone : Antitone (w.band i) :=
  fun _ _ h _ hP => w.trims_antitone h hP

lemma band_bounds (hP : P ∈ w.band i h) :
    w.left ≤ P 0 / i ∧ P 0 / i ≤ w.right := by
  change P 0 / i ∈ Set.Icc _ _
  rw [← trims_zero]
  exact w.trims_antitone (Nat.zero_le h) hP

lemma div_le (hP : P ∈ w.band i h) : P 0 / i ≤ q :=
  (w.band_bounds hP).2.trans w.right_bound

lemma eta_le (hi : 0 < i) (hP : P ∈ w.band i h) : p.eta ≤ P 0 := by
  have a := w.left_bound.trans (w.band_bounds hP).1
  have b : (1 : ℝ) ≤ i := by exact_mod_cast hi
  exact le_trans (le_mul_of_one_le_right p.eta_pos.le b) ((le_div_iff₀ (by positivity)).mp a)

lemma backstep {s t : ℝ} (ht : t ∈ w.trims (h + 1))
    (hst : |s - t| ≤ (p.B ^ 8)⁻¹) : s ∈ w.trims h := by
  simp only [trims, Set.mem_Icc, Nat.cast_add, Nat.cast_one] at ht ⊢
  obtain ⟨l, u⟩ := abs_le.mp hst
  constructor <;> linarith

set_option maxRecDepth 80000 in
lemma step_controller (hi : 0 < i)
    {Px Py : Plane} (hP : Px + Py ∈ w.band i (h + 1))
    (hctrl : p.B ^ 6000 * |Px 0| ≤ p.B ^ 4) :
    Py ∈ w.band i h := by
  refine w.backstep hP ?_
  change |Py 0 / i - (Px 0 + Py 0) / i| ≤ (p.B ^ 8)⁻¹
  rw [← sub_div, show Py 0 - (Px 0 + Py 0) = -Px 0 by ring,
    abs_div, abs_neg, Nat.abs_cast]
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := p.B ^ 6000 * |Px.ofLp 0|;
      let aux1_1 : ℝ := @Rules.L true aux1_0;
      let aux1_2 : ℝ := @Rules.L true (p.B ^ 4);
      let aux1_3 := @Rules.mul_rules true (p.B ^ 6000) (|Px.ofLp 0|);
      let aux1_4 := (@Rules.npowLit true p.B 6000 rfl).2;
      let aux1_5 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
      let aux1_6 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_5)];
      let aux1_7 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_6 p.B_ge;
      let aux1_8 : ℝ := (|Px.ofLp 0| * (↑i : ℝ)⁻¹ : ℝ);
      let aux1_9 := ((((((@Rules.mul_rules true (|Px.ofLp 0|) (((↑i : ℝ)⁻¹ : ℝ))).2).2).2).2).2).2;
      let aux1_10 := @Rules.inv_rules true (((↑i : ℝ) : ℝ));
      let aux1_11 := @Rules.inv_rules true (p.B ^ 8);
      let aux1_12 := @Asym.realNLe ((|Px.ofLp 0| / (↑i : ℝ) : ℝ)) ((p.B ^ 8)⁻¹) premise1;
      let aux1_13 := @chainWS ((0 : ℝ)) ((p.B ^ 8)⁻¹) aux1_8 (aux1_11.2.2.2.1 ((@Rules.powEvenRules p.B 8
          (@Rules.powEven 4)).1)) aux1_12;
      let aux1_14 := aux1_3.1 (aux1_4.1 aux1_7) (@RealTerm.notLe (|Px.ofLp 0|) ((0 : ℝ)) (@revLe
          (@RealTerm.le (|Px.ofLp 0|) ((0 : ℝ))) aux1_8 ((0 : ℝ)) (@skipGuard (@RealTerm.le (|Px.ofLp 0|) ((0 : ℝ)))
          (@RealTerm.le ((0 : ℝ)) (((↑i : ℝ)⁻¹ : ℝ))) (@RealTerm.le aux1_8 ((0 : ℝ))) aux1_9.1 (aux1_10.2.2.2.1
          ((@Rules.nat_rules i).1))) aux1_13));
      let aux1_15 : ℝ := @Rules.L true (p.B ^ 8);
      let aux1_16 : ℝ := @Rules.L true ((p.B ^ 8)⁻¹);
      let aux1_17 : ℝ := @Rules.L true (p.B ^ 6000);
      let aux1_18 := (@Rules.npowLit true p.B 8 rfl).2;
      let aux1_19 : ℝ := @Rules.L true (((↑i : ℝ)⁻¹ : ℝ));
      let aux1_20 : ℝ := @Rules.L true (((↑i : ℝ) : ℝ));
      let aux1_21 : ℝ := @Rules.Scale.K true 10000 1;
      let aux1_22 : ℝ := @Rules.L true (10 ^ 4);
      let aux1_23 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_24 : ℝ := @Rules.Scale.K true 625 1;
      let aux1_25 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_26 : ℝ := @Rules.L true aux1_8;
      let aux1_27 : ℝ := @Rules.L true (|Px.ofLp 0|);
      show False from by linarith only [(show (aux1_1 : ℝ) ≤ aux1_2 from @liftLe true aux1_0 (p.B ^ 4) hctrl aux1_14),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 1) : ℝ) = ((0 : ℝ))
          from @Rules.log_one_rule true), (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
          (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux1_2 : ℝ) = (4 *
          (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 4 rfl).2).2).1), (show (aux1_16 : ℝ) = (-aux1_15) from aux1_11.1),
          (show (aux1_17 : ℝ) = (6000 * (@Rules.L true p.B)) from aux1_4.2.1),
          (show (aux1_15 : ℝ) = (8 * (@Rules.L true p.B)) from aux1_18.2.1), (show (aux1_19 : ℝ) = (-aux1_20) from aux1_10.1),
          (show (aux1_22 : ℝ) = aux1_21 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_5),
          (show (aux1_21 : ℝ) = ((4 * aux1_23) + aux1_24) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
          (show (aux1_23 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
          (show (aux1_24 : ℝ) = (4 * aux1_25) from @Rules.Scale.Kpower true 625 4 5 rfl),
          (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_25) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
          (show (aux1_22 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_6),
          (show (aux1_26 : ℝ) = (aux1_27 + aux1_19) from aux1_9.2.2.2.2.1 aux1_13),
          (show ((@Rules.L true 1) : ℝ) ≤ aux1_20 from @liftLe true 1 (((↑i : ℝ) : ℝ)) ((@Rules.nat_rules i).2
          (@chainWS ((0 : ℝ)) (((Nat.cast 0 : ℝ) : ℝ)) (((↑i : ℝ) : ℝ)) (@RealTerm.eqGe (((Nat.cast 0 : ℝ) : ℝ)) ((0 : ℝ))
          (@Rules.Scale.zeroLinear (((Nat.cast 0 : ℝ) : ℝ)) 1 false 1 (@Rules.Scale.nat 0)))
          ((@Asym.natLt 0 i hi).1))) @Rules.one_rule), (show (aux1_16 : ℝ) < aux1_26
          from @liftLt true ((p.B ^ 8)⁻¹) aux1_8 aux1_12 (aux1_11.2.1 (aux1_18.1 aux1_7))),
          (show (aux1_1 : ℝ) = (aux1_17 + aux1_27) from aux1_3.2.2.2.2.2.2.2.2.2.2.1 aux1_14)]))

end Window
end Propagate
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Derived.lean -/
section

/- # Main nodes of an abstract pulse

Every run vector is derived at its stage degree, with height bounded
by three times the degree. We record similar facts for branch packets. -/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable [CommRing R] {s : Setup p V n R} {d h : ℕ} {x y : Sig n E R}

namespace Derived

theorem pos (hx : Derived s d h x) : 0 < d := by
  induction hx <;> omega

/- Derived signals held on common cell. -/
theorem held (hx : Derived s d h x) : Held V p.Kcom x := by
  induction hx with
  | input => exact s.hY.mono p.Kcom_le_Kin
  | mono _ _ ih => exact ih
  | zero => exact .zero
  | sub _ _ ix iy => exact ix.sub iy
  | perm _ hπ ih => exact ih.scramble (fun z hz ↦ hπ z (p.Kcom_le_S hz))
  | gap _ sp => exact sp.held_up.mono p.Kcom_le_Kup
  | fan _ hw i => exact (hw i).mono le_sup_left
  | filtered _ _ _ _ _ hw => exact (hw _).mono le_sup_left

theorem neg (hx : Derived s d h x) : Derived s d h (-x) := by
  simpa using (Derived.zero hx.pos).sub hx

theorem add (hx : Derived s d h x) (hy : Derived s d h y) :
    Derived s d h (x + y) := by
  simpa using hx.sub hy.neg

theorem sum {I : Type} {t : Finset I} {z : I → Sig n E R} (hd : 0 < d)
    (hz : ∀ i ∈ t, Derived s d h (z i)) :
    Derived s d h (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ add) (zero hd) hz

theorem gap_down (hx : Derived s d h x) {u a : Sig n E R}
    (sp : Gap p V x u a) : Derived s d h a := by
  simpa [← sp.sum_eq_signal] using hx.sub (hx.gap sp)

end Derived

theorem Setup.derived_b (s : Setup p V n R) :
    Derived s 1 1 s.b :=
  Derived.input.perm s.hctrl

namespace Branch.Valid

variable {g : Branch p n E R} {U : Cell} {X Y : Sig n E R}

theorem derived_x (hg : g.Valid V s.walls U X Y) (hU : p.Kcom ≤ U)
    (hX : Derived s 1 h X) (i : p.Bin) :
    Derived s 1 h (g.x i) :=
  .fan (hg.sum_x.symm ▸ hX)
    (fun _ ↦ (hg.held_x _).mono (sup_le_sup_right hU _)) i

theorem derived_y (hg : g.Valid V s.walls U X Y)
    (hY : Derived s d h Y) (j : p.Bin) :
    Derived s d h (g.y j) :=
  .fan (hg.sum_y.symm ▸ hY)
    (fun _ ↦ (hg.held_y _).mono (sup_le_sup_right p.Kcom_le_Kup _)) j

theorem derived_w (hg : g.Valid V s.walls U X Y) (hU : p.Kcom ≤ U)
    (hX : Derived s 1 h X) (hY : Derived s d h Y)
    {i j l : p.Bin} (hr : i.Retain j l (d + 1)) :
    Derived s (d + 1) (h + 1) (g.w i j l) :=
  .filtered (hg.derived_x hU hX i) (hg.derived_y hY j)
    ((hg.held_x i).mono (sup_le_sup_right hU _))
    ((hg.held_y j).mono (sup_le_sup_right p.Kcom_le_Kup _))
    (hg.sum_w i j) (hg.held_w i j) hr

theorem derived_out (hg : g.Valid V s.walls U X Y) (hU : p.Kcom ≤ U)
    (hX : Derived s 1 h X) (hY : Derived s d h Y) :
    Derived s (d + 1) (h + 1) (g.out (d + 1)) := by
  have hd : 0 < d + 1 := Nat.succ_pos _
  exact .sum hd (fun _ _ ↦ .sum hd (fun _ _ ↦ .sum hd fun _ hl ↦
    hg.derived_w hU hX hY (mem_retained.mp hl)))

end Branch.Valid

variable {u a v : Sig n E R} {f : Fork p n E R}

theorem Fork.Valid.derived_raw (hf : f.Valid s a v) (ha : Derived s 1 (h + 1) a)
    (hv : Derived s d h v) :
    Derived s (d + 1) (h + 3) (f.raw s.ctrl (d + 1)) := by
  have hv' : Derived s d (h + 1) (scramble s.ctrl⁻¹ v) := hv.perm s.hctrl_inv
  have hY : Derived s 1 (h + 1) s.Y := Derived.input.mono (Nat.zero_le _)
  have hf₁ := hf.fst.derived_out p.Kcom_le_Kin hY hv'
  have hf₂ := hf.snd.derived_out p.Kcom_le_Kdown ha (hv.mono (Nat.le_succ h))
  exact (hf₁.perm s.hctrl).sub (hf₂.mono (Nat.le_succ _))

theorem Run.derived_u (hr : Run s u a d v) : Derived s 1 1 u :=
  s.derived_b.gap hr.initial

theorem Run.derived_a (hr : Run s u a d v) : Derived s 1 1 a :=
  s.derived_b.gap_down hr.initial

theorem Run.derived (hr : Run s u a d v) : Derived s d (3 * d) v := by
  induction hr with
  | start sp =>
    exact (s.derived_b.gap sp).mono (by decide)
  | step prev hf sp ih =>
    rw [Nat.mul_succ]
    exact (hf.derived_raw (prev.derived_a.mono (Nat.succ_pos _)) ih).gap sp

theorem Run.derived_raw (hr : Run s u a d v) (hf : f.Valid s a v) :
    Derived s (d + 1) (3 * (d + 1)) (f.raw s.ctrl (d + 1)) := by
  rw [Nat.mul_succ]
  exact hf.derived_raw (hr.derived_a.mono (Nat.succ_pos _)) hr.derived

theorem Pulse.derived {o : Sig n E R} (ho : Pulse s o) : Derived s p.k (3 * p.k) o := by
  rcases ho with ⟨f, ⟨u, a, v, hr, hf⟩, rfl⟩
  simpa only [Nat.sub_add_cancel p.k_pos] using hr.derived_raw hf

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Geometry/Support.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Support estimates for the pulse cells

The common and input walls, the especially large support needed for
controllers, and gap-wall bounds separating packets at small support. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical

variable {q : ℕ} (p : Params q) (P : Plane)

private theorem coords {K : Cell} (x y : ℝ) (h : !₂[x, y] ∈ K) :
    P 0 * x + P 1 * y ≤ K.support P := by
  simpa [plane_inner, mul_comm] using K.inner_le_support h P

theorem Kcom_horizontal :
    -p.W * P 0 ≤ p.Kcom.support P := by
  rw [mul_comm]
  simpa using (coords P (K := p.Kcom) (-p.W) 0 (Cell.mem_hull (by simp [common])))

theorem Kcom_lower :
    p.W * (-p.T * P 0 - P 1) ≤ p.Kcom.support P := by
  rw [show p.W * (-p.T * P 0 - P 1) =
    P 0 * (-p.W * p.T) + P 1 * (-p.W) by ring]
  exact coords P _ _ (Cell.mem_hull (by simp [common, lowerSite]))

theorem Kin_diagonal :
    p.W * (P 0 + P 1) ≤ p.Kin.support P := by
  rw [mul_comm, add_mul]
  exact coords P _ _ (Cell.mem_hull (by simp [Kinsites, K0sites]))

theorem S_lower :
    p.B ^ 6000 * (|P 0| + max (-P 1) 0) ≤ p.S.support P := by
  change p.extent * _ ≤ _
  have he : 0 ≤ p.extent := pow_nonneg p.B_pos.le _
  rw [mul_comm, add_mul, abs_eq_max_neg, max_mul_of_nonneg _ _ he, max_mul_of_nonneg _ _ he,
    neg_mul, ← mul_neg, neg_mul, ← mul_neg, show 0 * p.extent = P 1 * 0 by simp]
  simp only [max_def]; split_ifs
  all_goals exact coords P _ _ (Cell.mem_hull (by simp [Ssites]))

theorem S_horizontal :
    p.B ^ 6000 * |P 0| ≤ p.S.support P :=
  le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right _ _))
    (pow_nonneg p.B_pos.le _)) (p.S_lower P)

/- ### Gap separation -/

private theorem gap_scale : p.g * p.B ^ 210 = p.B ^ 10 := by
  rw [show 210 = 200 + 10 by rfl, pow_add, ← mul_assoc, g,
    inv_mul_cancel₀ (pow_ne_zero _ p.B_pos.ne'), one_mul]

variable {P}

theorem Kup_lower (h : 0 < P 0) (hs : slope P ≤ 2 * p.g) :
    p.B ^ 10 * P 0 ≤ p.Kup.support P := by
  have hm : p.upTip ∈ p.Kup := Cell.seg_le.mp le_sup_right
  apply le_trans _ (coords P _ _ hm)
  have := mul_le_mul_of_nonneg_right ((div_le_iff₀ h).mp hs) (pow_nonneg p.B_pos.le 210)
  linarith only [this, congrArg (· * P 0) p.gap_scale]

theorem Kdown_lower (h : 0 < P 0) (hs : -(2 * p.g) ≤ slope P) :
    p.B ^ 10 * P 0 ≤ p.Kdown.support P := by
  have hm : p.downTip ∈ p.Kdown := Cell.seg_le.mp le_sup_right
  apply le_trans _ (coords P _ _ hm)
  have := mul_le_mul_of_nonneg_right ((le_div_iff₀ h).mp hs) (pow_nonneg p.B_pos.le 210)
  linarith only [this, congrArg (· * P 0) p.gap_scale]

private theorem gap_cost (h : p.eta ≤ P 0) : p.B ^ 4 < p.B ^ 10 * P 0 := by
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := p.B ^ 10 * P.ofLp 0;
      let aux1_1 : ℝ := @Rules.L true aux1_0;
      let aux1_2 : ℝ := @Rules.L true (p.B ^ 4);
      let aux1_3 := @Rules.mul_rules true (p.B ^ 10) (P.ofLp 0);
      let aux1_4 := (@Rules.npowLit true p.B 10 rfl).2;
      let aux1_5 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
      let aux1_6 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_5)];
      let aux1_7 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_6 p.B_ge;
      let aux1_8 := @Rules.inv_rules true (p.B ^ 2);
      let aux1_9 := (@Rules.npowLit true p.B 2 rfl).2;
      let aux1_10 := aux1_8.2.1 (aux1_9.1 aux1_7);
      let aux1_11 := aux1_3.1 (aux1_4.1 aux1_7) (@chainSW ((0 : ℝ)) ((p.B ^ 2)⁻¹) (P.ofLp 0) aux1_10 h);
      let aux1_12 : ℝ := @Rules.L true (p.B ^ 2);
      let aux1_13 : ℝ := @Rules.L true ((p.B ^ 2)⁻¹);
      let aux1_14 : ℝ := @Rules.L true (p.B ^ 10);
      let aux1_15 : ℝ := @Rules.Scale.K true 10000 1;
      let aux1_16 : ℝ := @Rules.L true (10 ^ 4);
      let aux1_17 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_18 : ℝ := @Rules.Scale.K true 625 1;
      let aux1_19 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_20 : ℝ := @Rules.L true (P.ofLp 0);
      show False from by linarith only [(show (aux1_1 : ℝ) ≤ aux1_2 from @liftLe true aux1_0 (p.B ^ 4)
          (@Asym.realNLt (p.B ^ 4) aux1_0 premise1) aux1_11), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
          (show (aux1_13 : ℝ) = (-aux1_12) from aux1_8.1), (show (aux1_2 : ℝ) = (4 *
          (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 4 rfl).2).2).1),
          (show (aux1_12 : ℝ) = (2 * (@Rules.L true p.B)) from aux1_9.2.1),
          (show (aux1_14 : ℝ) = (10 * (@Rules.L true p.B)) from aux1_4.2.1),
          (show (aux1_16 : ℝ) = aux1_15 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_5),
          (show (aux1_15 : ℝ) = ((4 * aux1_17) + aux1_18) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
          (show (aux1_17 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
          (show (aux1_18 : ℝ) = (4 * aux1_19) from @Rules.Scale.Kpower true 625 4 5 rfl),
          (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_19) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
          (show (aux1_16 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_6),
          (show (aux1_13 : ℝ) ≤ aux1_20 from @liftLe true ((p.B ^ 2)⁻¹) (P.ofLp 0) h aux1_10),
          (show (aux1_1 : ℝ) = (aux1_14 + aux1_20) from aux1_3.2.2.2.2.2.2.2.2.2.2.1 aux1_11)]))

theorem Kup_slope (h : p.eta ≤ P 0) (hU : p.Kup.support P ≤ p.B ^ 4) :
    2 * p.g < slope P := by
  by_contra! hs
  exact (p.gap_cost h).not_ge ((p.Kup_lower (p.eta_pos.trans_le h) hs).trans hU)

theorem Kdown_slope (h : p.eta ≤ P 0) (hD : p.Kdown.support P ≤ p.B ^ 4) :
    slope P < -(2 * p.g) := by
  by_contra! hs
  exact (p.gap_cost h).not_ge ((p.Kdown_lower (p.eta_pos.trans_le h) hs).trans hD)

set_option maxRecDepth 80000 in
theorem Kin_slope (h : p.eta ≤ P 0) (hI : p.Kin.support P ≤ p.B ^ 4) :
    slope P < -(2 * p.g) := by
  by_contra! hs
  have hp := p.eta_pos.trans_le h
  have hl : P 0 / 2 ≤ P 0 + P 1 := by
    have hsmall : 2 * p.g ≤ 1 / 2 := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (p.B ^ 200);
                              let aux1_1 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
                              let aux1_2 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
                              let aux1_3 := @Asym.natLe 2 p.k p.k_ge;
                              let aux1_4 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
                              let aux1_5 : ℝ := @Rules.L true ((p.B ^ 200)⁻¹);
                              let aux1_6 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_7 := @chainWW aux1_6 (@Rules.L true 2) 1 (@RealTerm.eqLe aux1_6 (@Rules.L true 2)
                                  (@Rules.Scale.K2 true)) (@RealTerm.eqLe (@Rules.L true 2) 1 aux1_2);
                              let aux1_8 : ℝ := @Rules.L true (2 * (p.B ^ 200)⁻¹);
                              let aux1_9 : ℝ := @Rules.L true (1 * 2⁻¹);
                              let aux1_10 : ℝ := @Rules.Scale.K true 1 2;
                              let aux1_11 := @Rules.Scale.mul 1 2⁻¹ false 1 1 false 1 2 @Rules.Scale.one
                                  (@Rules.Scale.inv 2 false 2 1 (@Rules.Scale.nat 2));
                              let aux1_12 := @Asym.realNLe (2 * (p.B ^ 200)⁻¹) (1 / 2) premise1;
                              let aux1_13 := show (((0 : ℝ)) : ℝ) < (1 * 2⁻¹) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((2 * (1 * 2⁻¹)) : ℝ) = 1 from @Rules.Scale.linear (1 * 2⁻¹) 1 false 1 1 aux1_11)];
                              let aux1_14 := @Rules.Scale.left 2 ((p.B ^ 200)⁻¹) false 2 1 (@Rules.Scale.nat 2);
                              show False from by linarith only [(show ((200 * 1) : ℝ) ≤ aux1_0 from by linarith only [
                                  (show (1 : ℝ) ≤ (@Rules.L true p.B) from @chainWW 1 aux1_1 (@Rules.L true p.B) (@chainWW 1
                                  (@Rules.L true 2) aux1_1 (@RealTerm.eqGe (@Rules.L true 2) 1 aux1_2)
                                  (@liftLe true 2 (((↑p.k : ℝ) : ℝ)) aux1_3 aux1_4)) (@liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le
                                  (@chainSW ((0 : ℝ)) 2 (((↑p.k : ℝ) : ℝ)) aux1_4 aux1_3))),
                                  (show (aux1_0 : ℝ) = (200 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 200 rfl).2).2).1)]),
                                  (show ((-(2 * 1)) : ℝ) < aux1_5 from by linarith only [(show (aux1_6 : ℝ) ≤ 1 from aux1_7),
                                  (show ((-1) : ℝ) < aux1_8 from @chainWS (-1) aux1_9 aux1_8 (@chainWW (-1) aux1_10 aux1_9
                                  (show ((-1) : ℝ) ≤ aux1_10 from by linarith only [(show (aux1_6 : ℝ) ≤ 1 from aux1_7),
                                  (show (aux1_10 : ℝ) = (-aux1_6) from @Rules.Scale.Kinv true 2)]) (@RealTerm.eqGe aux1_9 aux1_10
                                  (@Rules.Scale.liftUnit true (1 * 2⁻¹) false 1 2 aux1_11)))
                                  (@liftLt true (1 * 2⁻¹) (2 * (p.B ^ 200)⁻¹) aux1_12 aux1_13)),
                                  (show (aux1_8 : ℝ) = (aux1_5 + aux1_6) from
                                  (@Rules.Scale.lift true (2 * (p.B ^ 200)⁻¹) ((p.B ^ 200)⁻¹) false 2 1 aux1_14 rfl).1
                                  (show (((0 : ℝ)) : ℝ) < ((p.B ^ 200)⁻¹) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < (2 * (p.B ^ 200)⁻¹)
                                  from @chainWS ((0 : ℝ)) (1 * 2⁻¹) (2 * (p.B ^ 200)⁻¹)
                                  (@RealTerm.weaken ((0 : ℝ)) (1 * 2⁻¹) aux1_13) aux1_12),
                                  (show ((2 * (p.B ^ 200)⁻¹) : ℝ) = (2 * ((p.B ^ 200)⁻¹))
                                  from @Rules.Scale.linear (2 * (p.B ^ 200)⁻¹) ((p.B ^ 200)⁻¹) false 2 0 aux1_14)]))]),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_5 : ℝ) = (-aux1_0) from (@Rules.inv_rules true (p.B ^ 200)).1)]))
    linarith only [(le_div_iff₀ hp).mp hs, mul_le_mul_of_nonneg_right hsmall hp.le]
  have := (mul_le_mul_of_nonneg_left hl p.W_pos.le).trans ((p.Kin_diagonal P).trans hI)
  exact (not_le_of_gt (show p.B ^ 4 < p.W * (P 0 / 2) by exact (Classical.byContradiction
      (fun premise1 => let aux1_0 : ℝ := p.B ^ 5000 * (P.ofLp 0 / 2);
                              let aux1_1 : ℝ := @Rules.L true aux1_0;
                              let aux1_2 : ℝ := @Rules.L true (p.B ^ 4);
                              let aux1_3 := @Rules.mul_rules true (p.B ^ 5000) (P.ofLp 0 / 2);
                              let aux1_4 := (@Rules.npowLit true p.B 5000 rfl).2;
                              let aux1_5 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_6 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_5)];
                              let aux1_7 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_6 p.B_ge;
                              let aux1_8 := @Rules.inv_rules true (p.B ^ 2);
                              let aux1_9 := (@Rules.npowLit true p.B 2 rfl).2;
                              let aux1_10 := aux1_8.2.1 (aux1_9.1 aux1_7);
                              let aux1_11 := @chainSW ((0 : ℝ)) ((p.B ^ 2)⁻¹) (P.ofLp 0) aux1_10 h;
                              let aux1_12 := @Rules.Scale.right (P.ofLp 0) 2⁻¹ false 1 2 (@Rules.Scale.inv 2 false 2 1
                                  (@Rules.Scale.nat 2));
                              let aux1_13 := aux1_3.1 (aux1_4.1 aux1_7) (show (((0 : ℝ)) : ℝ) < (P.ofLp 0 * 2⁻¹)
                                  from by linarith only [(show (((0 : ℝ)) : ℝ) < (P.ofLp 0) from aux1_11),
                                  (show ((2 * (P.ofLp 0 * 2⁻¹)) : ℝ) = (P.ofLp 0)
                                  from @Rules.Scale.linear (P.ofLp 0 * 2⁻¹) (P.ofLp 0) false 1 1 aux1_12)]);
                              let aux1_14 : ℝ := @Rules.L true (p.B ^ 2);
                              let aux1_15 : ℝ := @Rules.L true ((p.B ^ 2)⁻¹);
                              let aux1_16 : ℝ := @Rules.L true (p.B ^ 5000);
                              let aux1_17 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_18 : ℝ := @Rules.Scale.K true 1 2;
                              let aux1_19 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_20 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_21 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_22 : ℝ := @Rules.Scale.K true 5 1;
                              let aux1_23 : ℝ := @Rules.L true (P.ofLp 0);
                              let aux1_24 : ℝ := @Rules.L true (P.ofLp 0 * 2⁻¹);
                              show False from by linarith only [(show (aux1_1 : ℝ) ≤ aux1_2 from @liftLe true aux1_0 (p.B ^ 4)
                                  (@Asym.realNLt (p.B ^ 4) aux1_0 premise1) aux1_13),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_15 : ℝ) = (-aux1_14) from aux1_8.1),
                                  (show (aux1_2 : ℝ) = (4 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 4 rfl).2).2).1),
                                  (show (aux1_14 : ℝ) = (2 * (@Rules.L true p.B)) from aux1_9.2.1),
                                  (show (aux1_16 : ℝ) = (5000 * (@Rules.L true p.B)) from aux1_4.2.1),
                                  (show (aux1_18 : ℝ) = (-aux1_17) from @Rules.Scale.Kinv true 2),
                                  (show (aux1_17 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_20 : ℝ) = aux1_19 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_5),
                                  (show (aux1_19 : ℝ) = ((4 * aux1_17) + aux1_21)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_21 : ℝ) = (4 * aux1_22) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_22) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_20 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_6),
                                  (show (aux1_15 : ℝ) ≤ aux1_23 from @liftLe true ((p.B ^ 2)⁻¹) (P.ofLp 0) h aux1_10),
                                  (show (aux1_1 : ℝ) = (aux1_16 + aux1_24) from aux1_3.2.2.2.2.2.2.2.2.2.2.1 aux1_13),
                                  (show (aux1_24 : ℝ) = (aux1_23 + aux1_18) from
                                  (@Rules.Scale.lift true (P.ofLp 0 * 2⁻¹) (P.ofLp 0) false 1 2 aux1_12 rfl).1 aux1_11)])))) this

/- At most one of the two gap packets can have small support. -/
set_option maxRecDepth 10000 in
theorem gap_unique (h : p.eta ≤ P 0) :
    p.B ^ 4 < p.Kup.support P ∨ p.B ^ 4 < p.Kdown.support P := by
  by_contra! hh
  linarith only [p.Kup_slope h hh.1, p.Kdown_slope h hh.2, p.g_pos]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/SeedDepth.lean -/
section

/- # Depth lower bounds during pulse propagation

Basic interface objects:

* `Depth.Supports`: holdings supply depth lower bounds.
* `Params.seedBase`: depth to be assumed on the input.
* `Params.seedDep`: resulting depth at all the main nodes. -/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}

/- Cell holdings are reflected in a depth model. -/
def Probes.Depth.Supports {E : Type} (d : Probes.Depth q E) (V : View Plane E) : Prop :=
  ∀ {K : Cell} {x}, V.center.HoldsOn K x → d.Has (d.ι x) K.support

namespace Resonance.Params

variable (p : Params q)

/- Probe-depth target for the pulse input. -/
def seedBase (P : Plane) : ℝ :=
  if 1 + p.eta / 4 ≤ P 0 ∧ P 0 ≤ q - p.eta / 4 then p.c * p.psi (P 0)
  else 0

/- Probe-depth target at every node of degree `i`. -/
def seedDep (i : ℕ) (P : Plane) : ℝ :=
  if 1 + p.eta / 2 ≤ P 0 / i ∧ P 0 / i ≤ q - p.eta / 2 then p.c * i * p.psi (P 0 / i)
  else 0

end Resonance.Params
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Target.lean -/
section

/- # Region of boosted depth

The aperture slopes will be a subset. The statement allows slope down
to 1 (inclusive), slightly beyond the range used in Lemma t:transfer. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} (p : Params q)

/- Horizontal range (in coordinate per degree) and slope range
where the boost is proved. -/
def boostRegion : Set Plane :=
  {P | P 0 / p.k ∈ Set.Icc (1 + 2 * p.eta) (q - 2 * p.eta) ∧
       slope P ∈ Set.Icc 1 p.T}

/- Boosted depth on the target region, zero off it. -/
def boostDep : Plane → ℝ :=
  p.boostRegion.indicator fun P => p.c * (1 + p.sigma) * p.k * p.psi (P 0 / p.k)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

end
end

end
