import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorPrice

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/Transcendence/Tensor/Robust/Spec.lean -/
section

/- # Robust label-price obstruction

Shared tensor input for arithmetic transfer in the six papers.
This interface is a qualitative (asymptotic) version of the
modular-approximation bound for shared labels (Theorem 6.4 of
the robust Euclidean paper), for the labels we need (wires and
triples), with an ℓ¹ hypothesis.

`TP` is our upper-bound predicate. We prove directly that
asymptotic discounts as below are impossible, without having to
choose one universal price function. -/

section

namespace OAI.NumberTheory.Transcendence.Tensor

/- Products of wire and triple labels, with positions allowed to coincide.
`IsTarget L Y w` records the layout, tensor and nominal price (bits × length).
Includes the empty product. Use `reindex` to rearrange legs. -/
inductive IsTarget : {X : Type} → Layout Plane X → (X → ℂ) → ℝ → Prop where
  | wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.wire a b A) (wire A ℂ) (dist a b * bits A)
  | triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A)
  | prod {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {p q : ℝ}
      (hT : IsTarget L T p) (hU : IsTarget M U q) :
      IsTarget (L.prod M) (tmul T U) (p + q)
  | pi {I : Type} [Fintype I] {X : I → Type} {L : ∀ i, Layout Plane (X i)}
      {T : ∀ i, X i → ℂ} {w : I → ℝ}
      (h : ∀ i, IsTarget (L i) (T i) (w i)) :
      IsTarget (Layout.pi L) (tpi T) (∑ i, w i)
  | reindex {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {w : ℝ}
      (h : IsTarget L T w) (e : Z ≃ X)
      (he : ∀ s x y, M.rel s x y ↔ L.rel s (e x) (e y))
      (hU : ∀ z, U z = T (e z)) :
      IsTarget M U w

/- No discounted approximations with small ℓ¹ error and expensive
but highly divisible residual.

The archimedean tolerance shrinks exponentially in the tensor power `n`.
`Z` pays a denominator cost of `u` bits per copy but is cheaper by `g` per
copy. `D` allows overhead `h` per copy, but with divisibility by `v` bits per
copy. The hypothesis says even after paying that overhead on just enough
copies to offset the denominators, the total price would still have a
strict discount. -/
class RobustPrice : Prop where
  obstruction {X : Type} [Fintype X] {L : Layout Plane X}
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w)
    {u v : ℕ} {g h : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ∃ Z D : (Fin n → X) → ℂ,
        TP (L.pow n) Z ((w - g) * n) ∧
        TP (L.pow n) D ((w + h) * n) ∧
        (∀ x, ∃ c : ℤ, Z x = (c : ℂ) / 2^(u*n)) ∧
        (∀ x, ∃ c : ℤ, D x = (2 : ℂ)^(v*n) * c) ∧
        ∑ x, ‖tpow Y n x - Z x - D x‖ ≤ ((2 : ℝ)^n)⁻¹

namespace IsTarget

variable {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}

theorem pow (h : IsTarget L Y w) (n : ℕ) :
    IsTarget (L.pow n) (tpow Y n) (w * n) := by
  simpa [mul_comm] using IsTarget.pi fun _ : Fin n => h

theorem finite (h : IsTarget L Y w) : Finite X := by
  induction h with
  | wire => infer_instance
  | triple => infer_instance
  | prod => infer_instance
  | pi => infer_instance
  | reindex _ e => exact Finite.of_equiv _ e.symm

theorem zero_or_one (h : IsTarget L Y w) (x : X) : Y x = 0 ∨ Y x = 1 := by
  induction h with
  | wire => unfold Tensor.wire; split <;> simp
  | triple => unfold Tensor.triple; split <;> simp
  | prod _ _ iT iU =>
    rw [tmul_apply]
    rcases iT x.1 with e | e
    · exact .inl (by rw [e, zero_mul])
    rw [e, one_mul]
    exact iU _
  | @pi I _ A _ T _ _ ih =>
    rw [tpi_apply]
    by_cases he : ∃ i, T i (x i) = 0
    · obtain ⟨i, hi⟩ := he
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ =>
        (ih i (x i)).resolve_left fun hi => he ⟨i, hi⟩)
  | reindex _ e _ hU ih => rw [hU]; exact ih (e _)

theorem exists_one (h : IsTarget L Y w) : ∃ x, Y x = 1 := by
  induction h with
  | wire _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a), by simp [Tensor.wire]⟩
  | triple _ _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a, a), by simp [Tensor.triple]⟩
  | prod _ _ iT iU =>
    obtain ⟨x, hx⟩ := iT
    obtain ⟨y, hy⟩ := iU
    exact ⟨(x, y), by simp [hx, hy]⟩
  | pi _ ih =>
    obtain ⟨x, hx⟩ := Classical.axiomOfChoice ih
    exact ⟨x, by simp [hx]⟩
  | reindex _ e _ hU ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨e.symm x, by rw [hU, e.apply_symm_apply, hx]⟩

theorem nonempty (h : IsTarget L Y w) : Nonempty X := by
  obtain ⟨x, _⟩ := h.exists_one
  exact ⟨x⟩

theorem ne_zero (h : IsTarget L Y w) : Y ≠ 0 := by
  rintro rfl
  obtain ⟨_, h⟩ := h.exists_one
  exact zero_ne_one h

end IsTarget

theorem Wires.isTarget (W : Wires Plane) : IsTarget W.layout (W.tensor ℂ) W.cost :=
  .pi fun _ => .wire ..

end OAI.NumberTheory.Transcendence.Tensor

end

end

/- OAI/NumberTheory/Transcendence/Tensor/Robust/TargetPrice.lean -/
section

/- Targets trivially have the nominal price, by the price rules. -/

section
namespace OAI.NumberTheory.Transcendence.Tensor

theorem IsTarget.tp {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
    (h : IsTarget L Y w) : TP L Y w := by
  induction h with
  | wire => exact tp_wire _ _ _
  | triple => exact tp_triple _ _ _ _
  | prod h₁ h₂ i₁ i₂ =>
    have := h₁.finite
    have := h₂.finite
    exact i₁.tmul i₂
  | pi h ih =>
    have := fun i => (h i).finite
    exact TP.tpi ih
  | reindex h e he hU ih =>
    have := h.finite
    exact (ih.pull (f := e) (fun _ _ _ => (he ..).mp)).congr fun _ => (hU _).symm

end OAI.NumberTheory.Transcendence.Tensor

end

end

/- OAI/NumberTheory/Transcendence/Tensor/Robust/AmplifierSpec.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open Classical

variable {X Z : Type}

/- A zero-one scalar. -/
def ind (P : Prop) : ℂ := if P then 1 else 0

@[simp] theorem ind_true : ind True = 1 := by simp [ind]

@[simp] theorem ind_false : ind False = 0 := by simp [ind]

theorem ind_of_true {P : Prop} (h : P) : ind P = 1 := by simp [h]

theorem ind_of_false {P : Prop} (h : ¬P) : ind P = 0 := by simp [h]

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> simp [h]

theorem ind_forall {I : Type} [Fintype I] (P : I → Prop) :
    ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases h : ∀ i, P i
  · rw [ind_of_true h]
    exact (Finset.prod_eq_one fun i _ => ind_of_true (h i)).symm
  · rw [ind_of_false h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ind_of_false hi)).symm

theorem ind_exists [Fintype X] {P : X → Prop}
    (hu : ∀ x y, P x → P y → x = y) :
    ind (∃ x, P x) = ∑ x, ind (P x) := by
  by_cases h : ∃ x, P x
  · rw [ind_of_true h]
    obtain ⟨x, hx⟩ := h
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · exact (ind_of_true hx).symm
    · exact fun y _ hne => ind_of_false fun hy => hne (hu _ _ hy hx)
  · rw [ind_of_false h]
    exact (Finset.sum_eq_zero fun x _ => ind_of_false (not_exists.mp h x)).symm

/- The weakest confusability relation we'll use: equal or both on the ideal support. On arrays
we'll typically use this *pointwise*. -/
def Confusable (P : X → Prop) (x x' : X) : Prop :=
  x = x' ∨ (P x ∧ P x')

/- A routing kernel (zero-one relation) with controlled price.

The target supports are `P` (input) and `Q` (output); `r` means
confusability. The kernel sends ideal supports exactly and, at each
output, does not accept two distinct confusable inputs. -/
structure IsRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ)
    (ok : X × Z → Prop) : Prop where
  tp : TP (L.prod M) (fun p => ind (ok p)) c
  support (z) : Q z ↔ ∃ x, P x ∧ ok (x, z)
  sep (z) {x x'} : ok (x, z) → ok (x', z) → r x x' → x = x'

/- Existence of a routing kernel. -/
def CanRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ) : Prop :=
  ∃ ok, IsRoute L P r M Q c ok

/- Geometric amplifier with ratio `R`.

`U` is the set of input tiles and `H` the set of output copies.
We have `R` times as many tiles as output copies, each at spatial
scale `1 / R`. Thus in the price bound for the route we subtract
`w` per output copy; `ε` is our tolerance for losses. -/
structure Amplifier (L : Layout Plane X) (Y : X → ℂ)
    (r : X → X → Prop) (w : ℝ) (W : Wires Plane) (ε : ℝ) (R : ℕ) where
  U : Type
  H : Type
  [finU : Fintype U]
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  card : Fintype.card U = R * Fintype.card H
  place : U → Plane → Plane
  scale : ∀ u x y, dist (place u x) (place u y) = (R : ℝ)⁻¹ * dist x y
  route : CanRoute
    (Layout.pi fun u => L.map (place u))
    (fun x => ∀ u, Y (x u) ≠ 0)
    (fun x y => ∀ u, r (x u) (y u))
    (Layout.pi fun _ : H => W.layout)
    (fun x => ∀ h, W.tensor ℂ (x h) ≠ 0)
    ((W.cost - w + ε) * Fintype.card H)

instance instAmplifierFinU :
    {X : Type} → {L : Layout Plane X} → {Y : X → ℂ} → {r : X → X → Prop} → {w : ℝ} → {W : Wires Plane} → {ε : ℝ} → {R : ℕ} → (self : Amplifier L Y r w W ε R) → Fintype self.U :=
  @Amplifier.finU

instance instAmplifierFinH :
    {X : Type} → {L : Layout Plane X} → {Y : X → ℂ} → {r : X → X → Prop} → {w : ℝ} → {W : Wires Plane} → {ε : ℝ} → {R : ℕ} → (self : Amplifier L Y r w W ε R) → Fintype self.H :=
  @Amplifier.finH

instance instAmplifierNonemptyH :
    ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {r : X → X → Prop} {w : ℝ} {W : Wires Plane} {ε : ℝ} {R : ℕ} (self : Amplifier L Y r w W ε R), Nonempty self.H :=
  @Amplifier.nonemptyH

/- The geometric input. Output wires fixed as the
amplification ratio tends to infinity. -/
def Amplifies (L : Layout Plane X) (Y : X → ℂ) (r : X → X → Prop) (w : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ W, ∀ᶠ R in Filter.atTop, Nonempty (Amplifier L Y r w W ε R)

/- Amplification with the minimal confusability relation. -/
def HasAmplifiers : Prop :=
  ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}, IsTarget L Y w →
    Amplifies L Y (Confusable fun x => Y x ≠ 0) w

end OAI.NumberTheory.Transcendence.Tensor.Robust

end
end

end

/- OAI/NumberTheory/Transcendence/Tensor/Robust/Routes.lean -/
section

/- # Building routes

We price zero-one relations under conjunction, unique quantification
and local pullback. We also provide product and reindexing rules
for routes. Finally, we have a general way of proving the routing
uniqueness conditions by working with differences. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Z X' Z' : Type}
variable {L : Layout Plane X} {L' : Layout Plane X'}
  {M : Layout Plane Z} {M' : Layout Plane Z'}
variable {P : X → Prop} {P' : X' → Prop} {r : X → X → Prop} {r' : X' → X' → Prop}
variable {Q : Z → Prop} {Q' : Z' → Prop} {c c' : ℝ}

/- The indicator has price at most `c`. -/
def Pays (L : Layout Plane X) (P : X → Prop) (c : ℝ) : Prop :=
  TP L (fun x => ind (P x)) c

namespace Pays

theorem tp (h : Pays L P c) : TP L (fun x => ind (P x)) c := h

theorem mono (h : Pays L P c) (hc : c ≤ c') : Pays L P c' :=
  h.tp.mono hc

theorem congr {Q : X → Prop} (h : Pays L P c) (hQ : ∀ x, P x ↔ Q x) :
    Pays L Q c := by
  simpa only [show P = Q from funext fun x => propext (hQ x)] using h

variable [Finite X]

theorem both {Q : X → Prop} (h : Pays L P c) (k : Pays L Q c') :
    Pays L (fun x => P x ∧ Q x) (c + c') :=
  (h.tp.mul k.tp).congr fun _ => (ind_and ..).symm

theorem all {I : Type} [Fintype I] {P : I → X → Prop} {c : I → ℝ}
    (h : ∀ i, Pays L (P i) (c i)) :
    Pays L (fun x => ∀ i, P i x) (∑ i, c i) :=
  (TP.prod fun i _ => (h i).tp).congr fun _ => (ind_forall _).symm

theorem both_zero {Q : X → Prop} (h : Pays L P 0) (k : Pays L Q 0) :
    Pays L (fun x => P x ∧ Q x) 0 := by
  simpa using h.both k

theorem all_zero {I : Type} [Finite I] {P : I → X → Prop}
    (h : ∀ i, Pays L (P i) 0) :
    Pays L (fun x => ∀ i, P i x) 0 := by
  let := Fintype.ofFinite I
  simpa using all h

theorem pull (h : Pays L P c) {f : X' → X} (hf : L'.Local L f) :
    Pays L' (fun x => P (f x)) c :=
  h.tp.pull hf

theorem site (s : Plane) (h : L.At s P) : Pays L P 0 :=
  (h.then_apply ind).tp

omit [Finite X] in
theorem eq {A : Type} [Finite A] {f g : X → A} {s t : Plane}
    (hf : L.At s f) (hg : L.At t g) :
    Pays L (fun x => f x = g x) (dist s t * bits A) :=
  (tp_wire s t A).pull (hf.local_atom.prod hg.local_atom)

theorem projected [Finite Z] {P : X × Z → Prop}
    (h : Pays (L.prod M) P c)
    (hu : ∀ x z z', P (x, z) → P (x, z') → z = z') :
    Pays L (fun x => ∃ z, P (x, z)) c := by
  let := Fintype.ofFinite Z
  exact h.tp.contract.congr fun x => (ind_exists (hu x)).symm

end Pays

namespace CanRoute

theorem mono (h : CanRoute L P r M Q c) (hc : c ≤ c') :
    CanRoute L P r M Q c' := by
  obtain ⟨ok, hk⟩ := h
  exact ⟨ok, { hk with tp := hk.tp.mono hc }⟩

/- Parallel composition. -/
theorem pi {I : Type} [Fintype I] {X Z : I → Type}
    [∀ i, Finite (X i)] [∀ i, Finite (Z i)]
    {L : ∀ i, Layout Plane (X i)} {M : ∀ i, Layout Plane (Z i)}
    {P : ∀ i, X i → Prop} {r : ∀ i, X i → X i → Prop} {Q : ∀ i, Z i → Prop}
    {c : I → ℝ}
    (h : ∀ i, CanRoute (L i) (P i) (r i) (M i) (Q i) (c i)) :
    CanRoute (Layout.pi L)
      (fun x => ∀ i, P i (x i)) (fun x y => ∀ i, r i (x i) (y i))
      (Layout.pi M) (fun z => ∀ i, Q i (z i)) (∑ i, c i) := by
  choose ok hk using h
  refine ⟨fun p => ∀ i, ok i (p.1 i, p.2 i), ?_, ?_, ?_⟩
  · apply Pays.tp
    apply Pays.all
    intro i
    exact (hk i).tp.pull fun _ _ _ hp => ⟨hp.1 i, hp.2 i⟩
  · intro z
    constructor
    · intro hz
      choose x hx hzx using fun i => (hk i).support _ |>.mp (hz i)
      exact ⟨x, hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩ i
      exact ((hk i).support _).mpr ⟨x i, hx i, hzx i⟩
  · intro z x x' hx hx' hxx'
    exact funext fun i => (hk i).sep (z i) (hx i) (hx' i) (hxx' i)

/- Local reindexing. On the input side we can have an embedding as long
as it's onto the ideal support. -/
theorem pull [Finite X] [Finite Z]
    (h : CanRoute L P r M Q c)
    (f : X' → X) (g : Z' → Z)
    (hf : Function.Injective f) (hL : L'.Local L f) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (f x)) (him : ∀ x, P x → x ∈ Set.range f)
    (hr : ∀ x y, r' x y → r (f x) (f y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c := by
  obtain ⟨ok, hk⟩ := h
  refine ⟨fun p => ok (f p.1, g p.2), ?_, ?_, ?_⟩
  · exact hk.tp.pull fun s _ _ hp => ⟨hL s hp.1, hM s hp.2⟩
  · intro z
    rw [hQ, hk.support]
    constructor
    · rintro ⟨x, hx, hzx⟩
      obtain ⟨x, rfl⟩ := him x hx
      exact ⟨x, (hP x).mpr hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩
      exact ⟨f x, (hP x).mp hx, hzx⟩
  · intro z x y hx hy hxy
    exact hf (hk.sep _ hx hy (hr x y hxy))

/- With equivalence on the input side. -/
theorem reindex [Finite X] [Finite Z] (h : CanRoute L P r M Q c)
    (e : X' ≃ X) (g : Z' → Z)
    (hL : L'.Local L e) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (e x))
    (hr : ∀ x y, r' x y → r (e x) (e y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c :=
  h.pull e g e.injective hL hM hP (fun x _ => e.surjective x) hr hQ

variable {A : Type} {N : Layout Plane A}

/- A routing protocol via an additive system of constraints.

Think of `X` as observations of input legs, `Z` the output legs,
`A` all auxiliary legs. On ideal inputs this system must realize
the desired output relation. Further require the homogeneous
problem (ideal input, zero output) to have trivial kernel. -/
theorem additive [Finite X] [Finite Z] [Finite A]
    [AddGroup X] [AddGroup Z] [AddGroup A]
    (S : (X × Z) × A → Prop)
    (hp : Pays ((L.prod M).prod N) S c)
    (hsub : ∀ u v, S u → S v → S (u - v))
    (hsound : ∀ x z a, P x → S ((x, z), a) → Q z)
    (hcomplete : ∀ z, Q z → ∃ x a, P x ∧ S ((x, z), a))
    (hker : ∀ x a, P x → S ((x, 0), a) → x = 0 ∧ a = 0)
    (hp₀ : P 0) (hr : ∀ x y, r x y → P (x - y)) :
    CanRoute L P r M Q c := by
  have un (z x y a b) (hx : S ((x, z), a)) (hy : S ((y, z), b)) (hxy : P (x - y)) :
      x = y ∧ a = b := by
    have hk : S ((x - y, z - z), a - b) := hsub _ _ hx hy
    rw [sub_self] at hk
    obtain ⟨h₁, h₂⟩ := hker _ _ hxy hk
    exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩
  refine ⟨fun p => ∃ a, S (p, a), ?_, ?_, ?_⟩
  · apply Pays.tp
    exact hp.projected fun _ _ _ ha hb => (un _ _ _ _ _ ha hb (by simpa)).2
  · intro z
    constructor
    · intro hz
      obtain ⟨x, a, hx, ha⟩ := hcomplete z hz
      exact ⟨x, hx, a, ha⟩
    · rintro ⟨x, hx, a, ha⟩
      exact hsound x z a hx ha
  · rintro z x y ⟨a, ha⟩ ⟨b, hb⟩ hxy
    exact (un z x y a b ha hb (hr x y hxy)).1

end CanRoute

theorem tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → ℂ}
    {x : ∀ i, X i} : tpi T x ≠ 0 ↔ ∀ i, T i (x i) ≠ 0 := by
  simp [Finset.prod_eq_zero_iff]

namespace Amplifier

variable {Y : X → ℂ} {w ε : ℝ} {R : ℕ} {W : Wires Plane}

/- Parallel repetition of a route. -/
theorem pow_route [Finite X] (a : Amplifier L Y r w W ε R) (n : ℕ) :
    CanRoute (Layout.pi fun u => (L.pow n).map (a.place u))
      (fun x => ∀ u, tpow Y n (x u) ≠ 0)
      (fun x y => ∀ u k, r (x u k) (y u k))
      (Layout.pi fun _ : Fin n × a.H => W.layout)
      (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
      (n * ((W.cost - w + ε) * Fintype.card a.H)) := by
  let e : (a.U → Fin n → X) ≃ (Fin n → a.U → X) :=
    ⟨fun x k u => x u k, fun x u k => x k u, fun _ => rfl, fun _ => rfl⟩
  have h := CanRoute.pi fun _ : Fin n => a.route
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply h.reindex e (fun z k h => z (k, h))
  · exact fun _ _ _ hx k u _ he => hx u _ he k
  · exact fun _ _ _ hz k h => hz (k, h)
  · intro x
    simp only [tpow, tpi_ne_zero]
    exact forall_comm
  · exact fun _ _ hxy k u => hxy u k
  · intro z
    simp only [Prod.forall]

end Amplifier
end OAI.NumberTheory.Transcendence.Tensor.Robust

end
end

end

/- OAI/NumberTheory/Transcendence/Tensor/Robust/Labels.lean -/
section

/- # Books of labels

To build amplifiers we reduce to a convenient normal form of targets.
We want our input to consist purely of a number of triangle labels,
each with an additive alphabet. Wire inputs are handled by repeating
a leg.

We only care about the supports. The key relation is local embedding
bijective on supports, which lets us pull an amplifier back.

Then we do the packing of amplifiers for many labels together,
reducing the problem to a single grid routing statement. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Y Z : Type}
  {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {T : X → ℂ} {U : Y → ℂ} {V : Z → ℂ}

/- A local embedding, bijective on supports and sending bad indices
to bad indices. -/
structure Embedding (L : Layout Plane X) (T : X → ℂ)
    (M : Layout Plane Y) (U : Y → ℂ) where
  f : X → Y
  inj : Function.Injective f
  loc : L.Local M f
  good : ∀ x, T x ≠ 0 ↔ U (f x) ≠ 0
  covers : ∀ y, U y ≠ 0 → y ∈ Set.range f

def Embedding.trans (e : Embedding L T M U) (d : Embedding M U N V) :
    Embedding L T N V where
  f := d.f ∘ e.f
  inj := d.inj.comp e.inj
  loc := d.loc.comp e.loc
  good _ := (e.good _).trans (d.good _)
  covers z hz := by
    obtain ⟨y, rfl⟩ := d.covers z hz
    obtain ⟨x, rfl⟩ := e.covers y ((d.good y).mpr hz)
    exact ⟨x, rfl⟩

/- Pulling an amplifier back. -/
def Amplifier.pull [Finite Y] {W : Wires Plane} {w ε : ℝ} {R : ℕ}
    {r : Y → Y → Prop}
    (a : Amplifier M U r w W ε R) (e : Embedding L T M U)
    (hr : ∀ x y, Confusable (fun z => U z ≠ 0) x y → r x y) :
    Amplifier L T (Confusable fun x => T x ≠ 0) w W ε R where
  U := a.U
  H := a.H
  card := a.card
  place := a.place
  scale := a.scale
  route := by
    refine a.route.pull (fun x u => e.f (x u)) id ?_ ?_ (Layout.local_id _) ?_ ?_ ?_
      (fun _ => .rfl)
    · exact fun x x' he => funext fun u => e.inj (congrFun he u)
    · exact fun s _ _ h u => e.loc.map (a.place u) s (h u)
    · exact fun _ => forall_congr' fun _ => e.good _
    · intro y hy
      choose x hx using fun u => e.covers _ (hy u)
      exact ⟨x, funext hx⟩
    · intro x x' h u
      apply hr
      rcases h u with h | ⟨h, h'⟩
      · exact .inl (congrArg e.f h)
      · exact .inr ⟨(e.good _).mp h, (e.good _).mp h'⟩

/- A single triangle label. -/
structure Label where
  A : Type
  [fin : Fintype A]
  [add : AddCommGroup A]
  x : Plane
  y : Plane
  z : Plane

instance instLabelFin :
    (self : Label) → Fintype self.A :=
  @Label.fin

instance instLabelAdd :
    (self : Label) → AddCommGroup self.A :=
  @Label.add

namespace Label
variable (t : Label)

abbrev Index := t.A × t.A × t.A

def layout : Layout Plane t.Index := Layout.triple t.x t.y t.z t.A

def tensor : t.Index → ℂ := triple t.A ℂ

def cost : ℝ := perim3 t.x t.y t.z * bits t.A

end Label

/- Book of triangle labels. -/
structure Book where
  I : Type
  [fin : Fintype I]
  lab : I → Label

instance instBookFin :
    (self : Book) → Fintype self.I :=
  @Book.fin

namespace Book
variable (b : Book)

abbrev Index := ∀ i, (b.lab i).Index

def layout : Layout Plane b.Index := Layout.pi fun i => (b.lab i).layout

def tensor : b.Index → ℂ := tpi fun i => (b.lab i).tensor

def cost : ℝ := ∑ i, (b.lab i).cost

theorem tensor_ne_zero (x : b.Index) :
    b.tensor x ≠ 0 ↔ ∀ i, (b.lab i).tensor (x i) ≠ 0 :=
  tpi_ne_zero

/- Representable at cost `w`. -/
def Representable (L : Layout Plane X) (T : X → ℂ) (w : ℝ) : Prop :=
  ∃ b : Book, w = b.cost ∧ Nonempty (Embedding L T b.layout b.tensor)

namespace Representable

theorem pull {w : ℝ} (h : Representable M U w) (e : Embedding L T M U) :
    Representable L T w := by
  obtain ⟨b, rfl, ⟨d⟩⟩ := h
  exact ⟨b, rfl, ⟨e.trans d⟩⟩

theorem single (t : Label) : Representable t.layout t.tensor t.cost := by
  let a : Book := { I := Unit, lab := fun _ => t }
  refine ⟨a, by simp [cost, a], ⟨?_⟩⟩
  exact
    { f := fun x _ => x
      inj := fun _ _ h => congrFun h ()
      loc := fun _ _ _ h _ => h
      good := by simp [tensor_ne_zero, a]
      covers := fun y _ => ⟨y (), rfl⟩ }

theorem of_triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
    Representable (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A) := by
  let := Fintype.ofFinite A
  have : NeZero (Fintype.card A) := ⟨Fintype.card_pos.ne'⟩
  let := (Fintype.equivFin A).addCommGroup
  exact single { A := A, x := a, y := b, z := c }

theorem of_wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
    Representable (Layout.wire a b A) (wire A ℂ) (dist a b * bits A) := by
  have e : dist a b = perim3 a b b := by
    rw [perim3, dist_self, dist_comm b a]
    ring
  rw [e]
  apply (of_triple a b b A).pull
  refine
    { f := fun p => (p.1, p.2, p.2)
      inj := ?_
      loc := fun _ _ _ h => ⟨h.1, h.2, h.2⟩
      good := by simp [wire, triple]
      covers := ?_ }
  · simp [Function.Injective]
  · rintro ⟨x, y, z⟩ h
    simp [triple] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨(_, _), rfl⟩

theorem pi {K : Type} [Fintype K] {X : K → Type}
    {L : ∀ k, Layout Plane (X k)} {T : ∀ k, X k → ℂ} {w : K → ℝ}
    (h : ∀ k, Representable (L k) (T k) (w k)) :
    Representable (Layout.pi L) (tpi T) (∑ k, w k) := by
  choose b hw he using h
  let e := fun k => (he k).some
  let a : Book := { I := Σ k, (b k).I, lab := fun i => (b i.1).lab i.2 }
  refine ⟨a, by simp [cost, a, hw, Fintype.sum_sigma], ⟨?_⟩⟩
  refine
    { f := fun x i => (e i.1).f (x i.1) i.2
      inj := ?_
      loc := fun s _ _ hx i => (e i.1).loc s (hx i.1) i.2
      good := ?_
      covers := ?_ }
  · intro x x' hh
    exact funext fun k => (e k).inj (funext fun j => congrFun hh ⟨k, j⟩)
  · intro x
    rw [tpi_ne_zero, tensor_ne_zero]
    constructor
    · intro hx i
      have hg := ((e i.1).good _).mp (hx i.1)
      exact ((b i.1).tensor_ne_zero _).mp hg i.2
    · intro hx k
      rw [(e k).good, tensor_ne_zero]
      exact fun j => hx ⟨k, j⟩
  · intro y hy
    rw [tensor_ne_zero] at hy
    choose x hx using fun k => (e k).covers (fun j => y ⟨k, j⟩)
      (((b k).tensor_ne_zero _).mpr fun j => hy ⟨k, j⟩)
    exact ⟨x, funext fun i => congrFun (hx i.1) i.2⟩

theorem prod {p q : ℝ} (hx : Representable L T p) (hy : Representable M U q) :
    Representable (L.prod M) (tmul T U) (p + q) := by
  let A : Bool → Type := Bool.rec X Y
  let B : ∀ i, Layout Plane (A i) := Bool.rec L M
  let S : ∀ i, A i → ℂ := Bool.rec T U
  let w : Bool → ℝ := Bool.rec p q
  have h : ∀ i, Representable (B i) (S i) (w i) := Bool.rec hx hy
  have e : p + q = ∑ i, w i := by simpa [w] using add_comm p q
  rw [e]
  apply (pi h).pull
  refine
    { f := fun x => Bool.rec x.1 x.2
      inj := fun _ _ he => Prod.ext (congrFun he false) (congrFun he true)
      loc := fun _ _ _ hh => Bool.rec hh.1 hh.2
      good := ?_
      covers := fun y _ => ⟨(y false, y true), by funext i; cases i <;> rfl⟩ }
  intro x
  rw [tmul_apply, mul_ne_zero_iff, tpi_ne_zero, Bool.forall_bool]

theorem of_target {w : ℝ} (h : IsTarget L T w) : Representable L T w := by
  induction h with
  | wire => exact of_wire ..
  | triple => exact of_triple ..
  | prod _ _ ix iy => exact ix.prod iy
  | pi _ ih => exact pi ih
  | reindex _ e he hT ih =>
    exact ih.pull
      { f := e
        inj := e.injective
        loc := fun s x y => (he s x y).mp
        good := fun _ => by rw [hT]
        covers := fun y _ => e.surjective y }

end Representable

/- Support subgroup of a book. -/
def diag : AddSubgroup b.Index := AddSubgroup.ofSub {x | b.tensor x ≠ 0}
  ⟨0, by
    simp [tensor_ne_zero, Label.tensor, triple]⟩
  (by
    simp [tensor_ne_zero, Label.tensor, triple]
    intro x hx y hy i
    simp [← (hx i).1, ← (hy i).1, ← (hx i).2, ← (hy i).2])

theorem mem_diag (x : b.Index) : x ∈ b.diag ↔ b.tensor x ≠ 0 := .rfl

/- Same syndrome (same coset modulo the support). -/
def Similar (x y : b.Index) : Prop := x - y ∈ b.diag

theorem similar_of_confusable (x y : b.Index)
    (h : Confusable (fun z => b.tensor z ≠ 0) x y) : b.Similar x y := by
  rcases h with rfl | ⟨hx, hy⟩
  · simp [Similar]
  · exact b.diag.sub_mem hx hy

theorem sufficient
    (h : ∀ b : Book, Amplifies b.layout b.tensor b.Similar b.cost) :
    HasAmplifiers := by
  intro X L T w hY ε hε
  obtain ⟨b, rfl, ⟨e⟩⟩ := Representable.of_target hY
  obtain ⟨W, hW⟩ := h b hε
  refine ⟨W, ?_⟩
  filter_upwards [hW] with R ha
  exact ⟨ha.some.pull e b.similar_of_confusable⟩

end Book

/- ## Packing grids

We will have a single-label amplifier using an R-by-R grid of inputs,
and producing R copies of fixed wires. Input placements have offsets
running through a grid adapted to the label triangle. We arrange a
product grid over all labels: along each slice we can run the amplifier
for that label, by taking the offsets from the other grids into account
as a translation. -/

abbrev Cell (R : ℕ) := Fin R × Fin R

namespace Label

variable (t : Label)

def u : Plane := t.y - t.x
def v : Plane := t.z - t.y

/- Lattice offset. -/
def offset (R : ℕ) (i j : ℕ) : Plane :=
  (R : ℝ)⁻¹ • ((i : ℝ) • t.u + (j : ℝ) • t.v)

theorem norm_offset_le {R i j : ℕ} (hR : 0 < R) (hi : i ≤ R) (hj : j ≤ R) :
    ‖t.offset R i j‖ ≤ ‖t.u‖ + ‖t.v‖ := by
  rw [offset, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity : 0 < (R : ℝ)), mul_add]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  gcongr

/- Placement in a grid. -/
def place {R : ℕ} (o : Plane) (c : Cell R) (z : Plane) : Plane :=
  t.offset R c.1 c.2 + o + (R : ℝ)⁻¹ • z

/- Can extract copies of `W` from an array at placements `f`. -/
def Extract (W : Wires Plane) (δ : ℝ)
    {U : Type} (f : U → Plane → Plane) (H : Type) [Fintype H] : Prop :=
  CanRoute (Layout.pi fun u => t.layout.map (f u))
    (fun x => ∀ u, t.tensor (x u) ≠ 0)
    (fun x y => ∀ u, t.tensor (x u - y u) ≠ 0)
    (Layout.pi fun _ : H => W.layout)
    (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
    ((W.cost - t.cost + δ) * Fintype.card H)

/- Running slices in parallel. -/
theorem extract_slices {W : Wires Plane} {δ : ℝ}
    {U H S A B : Type} [Fintype H] [Fintype S] [Finite A] [Fintype B]
    (e : S × A ≃ U) (d : S × B ≃ H) {f : U → Plane → Plane}
    (h : ∀ s, t.Extract W δ (fun a => f (e (s, a))) B) :
    t.Extract W δ f H := by
  unfold Extract at *
  have hs := CanRoute.pi h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm] at hs
  rw [← Fintype.card_congr d, Fintype.card_prod, Nat.cast_mul]
  let p := (e.symm.arrowCongr (Equiv.refl t.Index)).trans (Equiv.curry ..)
  apply hs.reindex p (fun z s b => z (d (s, b)))
  · exact fun _ _ _ hx s a => hx (e (s, a))
  · exact fun _ _ _ hz s b => hz (d (s, b))
  · intro x
    rw [← e.forall_congr_right, Prod.forall]
    rfl
  · exact fun _ _ hx s a => hx (e (s, a))
  · intro z
    rw [← d.forall_congr_right, Prod.forall]

/- What we need of a single grid. -/
def HasGrid : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, 0 ≤ C →
    ∃ W, ∀ᶠ R in Filter.atTop, ∀ o, ‖o‖ ≤ C →
      t.Extract W δ (t.place (R := R) o) (Fin R)

end Label

namespace Book

variable (b : Book)

abbrev Copies (R : ℕ) := b.I → Cell R

abbrev Tiles (R : ℕ) := Fin R × b.Copies R

def place {R : ℕ} (u : b.Tiles R) (z : Plane) : Plane :=
  (∑ i, (b.lab i).offset R (u.2 i).1 (u.2 i).2) + (R : ℝ)⁻¹ • z

theorem scale {R : ℕ} (u : b.Tiles R) (x y : Plane) :
    dist (b.place u x) (b.place u y) = (R : ℝ)⁻¹ * dist x y := by
  rw [place, place, dist_add_left, dist_smul₀, Real.norm_of_nonneg (by positivity)]

open Filter

theorem packed_label [DecidableEq b.I] (i : b.I) (h : (b.lab i).HasGrid)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ W, ∀ᶠ R in atTop, (b.lab i).Extract W δ (b.place (R := R)) (b.Copies R) := by
  let J := {j // j ≠ i}
  let C := ∑ j : J, (‖(b.lab j.val).u‖ + ‖(b.lab j.val).v‖)
  obtain ⟨W, hW⟩ := h δ hδ C (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨W, ?_⟩
  filter_upwards [hW, eventually_gt_atTop 0] with R hslice hR
  let V := J → Cell R
  let S := V × Fin R
  let cut := Equiv.piSplitAt i (fun _ => Cell R)
  let join : V × Cell R ≃ b.Copies R := (Equiv.prodComm ..).trans cut.symm
  let e : S × Cell R ≃ b.Tiles R :=
    (Equiv.prodCongr (Equiv.prodComm ..) (Equiv.refl _)).trans
      ((Equiv.prodAssoc ..).trans (Equiv.prodCongr (Equiv.refl _) join))
  let d : S × Fin R ≃ b.Copies R := (Equiv.prodAssoc ..).trans join
  apply Label.extract_slices _ e d
  intro s
  let o := ∑ j : J, (b.lab j.val).offset R (s.1 j).1 (s.1 j).2
  have ho : (fun c => b.place (e (s, c))) = (b.lab i).place o := by
    funext c z
    have hc : cut (e (s, c)).2 = (c, s.1) := cut.apply_symm_apply _
    have hi : (e (s, c)).2 i = c := congrArg Prod.fst hc
    rw [place, Fintype.sum_eq_add_sum_subtype_ne _ i, Label.place, hi]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    have hj : (e (s, c)).2 j.val = s.1 j := congrFun (congrArg Prod.snd hc) j
    rw [hj]
  rw [ho]
  apply hslice
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ =>
    Label.norm_offset_le _ hR (s.1 j).1.isLt.le (s.1 j).2.isLt.le)

/- All the output wires. -/
def bundle (W : b.I → Wires Plane) : Wires Plane where
  E := Σ i, (W i).E
  src p := (W p.1).src p.2
  dst p := (W p.1).dst p.2
  alphabet p := (W p.1).alphabet p.2

theorem bundle_cost (W : b.I → Wires Plane) :
    (b.bundle W).cost = ∑ i, (W i).cost := by
  exact Fintype.sum_sigma' (fun i e => dist ((W i).src e) ((W i).dst e) * bits ((W i).alphabet e))

theorem bundle_good (W : b.I → Wires Plane) (z : (b.bundle W).Index) :
    (b.bundle W).tensor ℂ z ≠ 0 ↔
      ∀ i, (W i).tensor ℂ (fun e => z ⟨i, e⟩) ≠ 0 := by
  constructor
  · intro h i
    apply tpi_ne_zero.mpr
    intro e
    exact tpi_ne_zero.mp h ⟨i,e⟩
  · intro h
    apply tpi_ne_zero.mpr
    rintro ⟨i,e⟩
    exact tpi_ne_zero.mp (h i) e

theorem combine [DecidableEq b.I] (W : b.I → Wires Plane) (R : ℕ) [NeZero R]
    {ε δ : ℝ} (hδε : Fintype.card b.I * δ ≤ ε)
    (h : ∀ i, (b.lab i).Extract (W i) δ (b.place (R := R)) (b.Copies R)) :
    Nonempty (Amplifier b.layout b.tensor b.Similar b.cost (b.bundle W) ε R) := by
  refine ⟨{
    U := b.Tiles R
    H := b.Copies R
    card := by simp [Tiles]
    place := b.place
    scale := b.scale
    route := ?_ }⟩
  unfold Label.Extract at h
  have hp := CanRoute.pi h
  have hc :
      (∑ i, ((W i).cost - (b.lab i).cost + δ) * Fintype.card (b.Copies R)) ≤
      ((b.bundle W).cost - b.cost + ε) * Fintype.card (b.Copies R) := by
    rw [bundle_cost, cost, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
  let e := Equiv.piComm fun (_ : b.Tiles R) i => (b.lab i).Index
  apply (hp.mono hc).reindex e (fun z i h j => z h ⟨i, j⟩)
  · exact fun _ _ _ hx i u _ he => hx u _ he i
  · exact fun _ _ _ hz i h j => hz h ⟨i, j⟩
  · intro x
    simp only [tensor_ne_zero]
    exact forall_comm
  · intro x y hx i u
    exact (b.tensor_ne_zero (x u - y u)).mp (hx u) i
  · intro z
    simp only [bundle_good]
    exact forall_comm

theorem amplifies_of_hasGrid (h : ∀ t : Label, t.HasGrid) :
    Amplifies b.layout b.tensor b.Similar b.cost := by
  classical
  intro ε hε
  let δ := ε / (Fintype.card b.I + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : Fintype.card b.I * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hε]
  choose W hW using fun i => b.packed_label i (h _) hδ
  refine ⟨b.bundle W, ?_⟩
  filter_upwards [eventually_all.mpr hW, eventually_gt_atTop 0] with R hh hR
  have : NeZero R := ⟨hR.ne'⟩
  exact b.combine W R hδε hh

end Book
end OAI.NumberTheory.Transcendence.Tensor.Robust

end
end

end

/- OAI/NumberTheory/Transcendence/Tensor/Robust/Grid.lean -/
section

/- # Grid routing: combinatorics

We give an explicit triangular-grid protocol, as our variant
of the lattice packing and unique routing idea for shared labels
(OpenAI, *Robust Euclidean Tensor Costs and Coefficient Lower Bounds
for Arithmetic Circuits*, in particular section “Correlation with
products of shared labels” and subsection “Shared labels with a
divisible error”). Instead of the parity box and boundary flux,
we can extract straight wires directly by pairing with reflected
triangles.
Here it's convenient to use a full parallelogram, with extra
halo triangles on two sides.

In the ideal configuration there is one variable per face (up
triangle or down triangle). The paths are straight lines along
edges. The signal on a path is constrained to be the difference
“up minus down” at each step. This lets the signal travel the
whole path by purely local rules applied separately at vertices,
given access to triangle sharings.

All path signals can be chosen independently, and determine the
face variables uniquely with a pinning. We give a discrete integration
formula. The variables lie in any abelian group.

In the protocol itself the up triangles are *inputs*, so the
three legs can in fact be independent. Thus we keep a separate
variable for the path signal at each vertex. The constraints are
additive, so uniqueness on ideal configurations also gives uniqueness
when the *difference* of two inputs is ideal. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Grid

/- ## Triangles and sides -/

variable {R : ℕ}

inductive Leg
  | a | b | c

inductive Side
  | h | v | d

/- Four families of paths. -/
inductive Tag
  | h | v | upper | lower
  deriving DecidableEq

instance : Fintype Tag where
  elems := {.h, .v, .upper, .lower}
  complete x := by cases x <;> decide

abbrev Point := ℕ × ℕ

/- We draw the grid with vertex coordinates shifted up by one. -/
def shift (p : Point) : Point := (p.1, p.2 + 1)

/- Corners of an up triangle: SW, SE, NE. -/
def up (c : Cell R) : Leg → Point
  | .a => (c.1.val, c.2.val + 1)
  | .b => (c.1.val + 1, c.2.val + 1)
  | .c => (c.1.val + 1, c.2.val + 2)

/- Index of the down triangle meeting a side of an up triangle. -/
def neighbor (c : Cell R) : Side → Cell (R+1)
  | .h => (c.1.castSucc, c.2.castSucc)
  | .v => (c.1.succ, c.2.succ)
  | .d => (c.1.castSucc, c.2.succ)

/- Only include down triangles incident to an up triangle. -/
abbrev Down (R : ℕ) := { d : Cell (R+1) // ∃ c s, neighbor c s = d }

def opp (c : Cell R) (s : Side) : Down R := ⟨_, c, s, rfl⟩

/- Corners of a down triangle: SW, NW, NE. -/
def down (d : Down R) : Leg → Point
  | .a => (d.val.1.val, d.val.2.val)
  | .b => (d.val.1.val, d.val.2.val + 1)
  | .c => (d.val.1.val + 1, d.val.2.val + 1)

/- First and second endpoint (false and true) of a step on the
up triangle and on the down triangle. -/
def Side.pos : Side → Bool → Leg
  | .h => fun b => if b then .b else .a
  | .v => fun b => if b then .c else .b
  | .d => fun b => if b then .c else .a

def Side.neg : Side → Bool → Leg
  | .h => fun b => if b then .c else .b
  | .v => fun b => if b then .b else .a
  | .d => fun b => if b then .c else .a

theorem edge (c : Cell R) (s : Side) (b : Bool) :
    up c (s.pos b) = down (opp c s) (s.neg b) := by
  cases s <;> cases b <;> rfl

/- ## Paths -/

def Tag.side : Tag → Side
  | .h => .h
  | .v => .v
  | .upper | .lower => .d

abbrev Line (R : ℕ) := Fin R × Tag

namespace Line

def side (p : Line R) := p.2.side

/- The length-zero lower diagonal is included. -/
def len : Line R → ℕ
  | (_, .h) | (_, .v) => R
  | (k, .upper) => R - k.val
  | (k, .lower) => k.val

/- Coordinate before the shift. -/
def coord : Line R → ℕ → Point
  | (k, .h), n => (n, k.val)
  | (k, .v), n => (k.val + 1, n)
  | (k, .upper), n => (n, k.val + n)
  | (k, .lower), n => (R - k.val + n, n)

theorem bounds (p : Line R) {n : ℕ} (hn : n ≤ p.len) :
    (p.coord n).1 ≤ R ∧ (p.coord n).2 ≤ R := by
  rcases p with ⟨k, _|_|_|_⟩ <;> simp only [len, coord] at * <;> omega

def cell : (p : Line R) → Fin p.len → Cell R
  | (k, .h), i => (i, k)
  | (k, .v), i => (k, i)
  | (k, .upper), i =>
      have : i.val < R - k.val := i.isLt
      (⟨i.val, by omega⟩, ⟨k.val + i.val, by omega⟩)
  | (k, .lower), i =>
      have : i.val < k.val := i.isLt
      (⟨R - k.val + i.val, by omega⟩, ⟨i.val, by omega⟩)

def endpoint {n : ℕ} (i : Fin n) : Bool → Fin (n + 1)
  | false => i.castSucc
  | true => i.succ

theorem step (p : Line R) (i : Fin p.len) (b : Bool) :
    shift (p.coord (endpoint i b)) = up (p.cell i) (p.side.pos b) := by
  rcases p with ⟨k, _|_|_|_⟩ <;> cases b <;> rfl

theorem cover (c : Cell R) (s : Side) :
    ∃ (p : Line R) (i : Fin p.len), p.cell i = c ∧ p.side = s := by
  rcases c with ⟨a, b⟩
  cases s with
  | h => exact ⟨(b, .h), a, rfl, rfl⟩
  | v => exact ⟨(a, .v), b, rfl, rfl⟩
  | d =>
    by_cases h : a.val ≤ b.val
    · let k : Fin R := ⟨b.val - a.val, by omega⟩
      refine ⟨(k, .upper), ⟨a.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega
    · let k : Fin R := ⟨R + b.val - a.val, by omega⟩
      refine ⟨(k, .lower), ⟨b.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega

/- Index within a direction. -/
def idx : Line R → ℕ
  | (k, .h) | (k, .v) | (k, .lower) => k.val
  | (k, .upper) => R + k.val

theorem key_injective : Function.Injective (fun p : Line R => (p.side, p.idx)) := by
  rintro ⟨k, _|_|_|_⟩ ⟨j, _|_|_|_⟩ <;>
    simp [side, idx, Tag.side] <;> omega

end Line

def intercept (c : Cell R) : Side → ℕ
  | .h => c.2.val
  | .v => c.1.val
  | .d => R + c.2.val - c.1.val

theorem Line.intercept_cell (p : Line R) (i : Fin p.len) :
    intercept (p.cell i) p.side = p.idx := by
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp [cell, side, Tag.side, intercept, idx] <;> omega

/- ## Face potentials -/

variable {A : Type}

def origin [NeZero R] : Cell R := (0, 0)

/- Assign arbitrary signals to the paths. We can integrate them:
make each the up-minus-down difference across every step. -/
theorem integrate [NeZero R] [AddCommGroup A] (w : Line R → A) :
    ∃ (u : Cell R → A) (v : Down R → A), u origin = 0 ∧
      ∀ (p : Line R) (i : Fin p.len),
        u (p.cell i) - v (opp (p.cell i) p.side) = w p := by
  let f := Function.extend (fun p : Line R => (p.side, p.idx)) w (fun _ => 0)
  let F (s : Side) (n : ℕ) := ∑ i ∈ Finset.range n, f (s, i)
  have shiftF (s n) : F s (n + 1) = F s n + f (s, n) :=
    Finset.sum_range_succ _ _
  -- The horizontal, vertical, and diagonal families contribute
  -- separately, each with a cumulative sum.
  let u (c : Cell R) :=
    F .h (c.2.val + 1) - F .v c.1.val - F .d (intercept c .d)
  let v (d : Down R) :=
    F .h d.val.2.val - F .v d.val.1.val -
      F .d (R + d.val.2.val - d.val.1.val)
  have huv (c : Cell R) (s : Side) :
      u c - v (opp c s) = f (s, intercept c s) := by
    cases s <;> simp only [u, v, opp, neighbor, intercept, Fin.val_castSucc, Fin.val_succ]
    · rw [shiftF]
      abel
    · rw [shiftF .v, ← add_assoc R, Nat.add_sub_add_right]
      abel
    · rw [show R + (c.2.val + 1) - c.1.val = R + c.2.val - c.1.val + 1 by omega, shiftF .d]
      abel
  refine ⟨fun c => u c - u origin, fun d => v d - u origin, sub_self _, ?_⟩
  intro p i
  rw [sub_sub_sub_cancel_right, huv, Line.intercept_cell]
  exact Line.key_injective.extend_apply ..

/- Zero differences mean both potentials are constant. -/
theorem rigid [NeZero R] (u : Cell R → A) (v : Down R → A)
    (he : ∀ (p : Line R) (i : Fin p.len),
      u (p.cell i) = v (opp (p.cell i) p.side)) :
    (∀ c, u c = u origin) ∧ (∀ d, v d = u origin) := by
  have h (c s) : u c = v (opp c s) := by
    obtain ⟨p, i, rfl, rfl⟩ := Line.cover c s
    exact he p i
  suffices hu : ∀ c, u c = u origin by
    refine ⟨hu, ?_⟩
    rintro ⟨d, c, s, rfl⟩
    exact (h c s).symm.trans (hu c)
  cases R with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    rintro ⟨i, j⟩
    induction i using Fin.induction with
    | succ i ih =>
      rw [← ih, h _ .d, h (_, _) .v]
      rfl
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        rw [← ih, h _ .h, h (_, _) .d]
        rfl

/- ## Protocol variables -/

abbrev Tri (A : Type) := A × A × A

def Leg.read : Leg → Tri A → A
  | .a => Prod.fst
  | .b => fun t => t.2.1
  | .c => fun t => t.2.2

def diag (x : A) : Tri A := (x, x, x)

theorem read_diag (l : Leg) (x : A) : l.read (diag x) = x := by cases l <;> rfl

theorem Leg.read_sub [Sub A] (l : Leg) (x y : Tri A) :
    l.read (x - y) = l.read x - l.read y := by cases l <;> rfl

def Diagonal (t : Tri A) : Prop := t.1 = t.2.1 ∧ t.1 = t.2.2

theorem Diagonal.diag_fst {t : Tri A} (h : Diagonal t) : diag t.1 = t :=
  Prod.ext rfl (Prod.ext h.1 h.2)

theorem Diagonal.read {t : Tri A} (h : Diagonal t) (l : Leg) :
    l.read t = t.1 :=
  (congrArg l.read h.diag_fst).symm.trans (read_diag l _)

theorem Diagonal.sub [Sub A] {t t' : Tri A} (h : Diagonal t) (h' : Diagonal t') :
    Diagonal (t - t') :=
  ⟨congrArg₂ _ h.1 h'.1, congrArg₂ _ h.2 h'.2⟩

abbrev Input (R : ℕ) (A : Type) := Cell R → Tri A

abbrev Output (R : ℕ) (A : Type) := Fin R → Tag → A × A

abbrev Aux (R : ℕ) (A : Type) :=
  (Down R → Tri A) × (∀ p : Line R, Fin (p.len + 1) → A)

def Ideal (x : Input R A) : Prop := ∀ c, Diagonal (x c)

def Paired (z : Output R A) : Prop := ∀ k t, (z k t).1 = (z k t).2

variable [AddCommGroup A] [NeZero R]

/- Matching at a step endpoint. -/
def Match (x : Input R A) (a : Aux R A) (p : Line R) (i : Fin p.len) (b : Bool) :
    Prop :=
  a.2 p (Line.endpoint i b) =
    (p.side.pos b).read (x (p.cell i)) -
      (p.side.neg b).read (a.1 (opp (p.cell i) p.side))

/- Protocol constraints. -/
def Valid (x : Input R A) (z : Output R A) (a : Aux R A) : Prop :=
  -- local: pinning and matching
  ((x origin).1 = 0 ∧ ∀ p i b, Match x a p i b) ∧
  -- down triangles
  (∀ d, Diagonal (a.1 d)) ∧
  -- connections
  ∀ p : Line R, (z p.1 p.2).1 = a.2 p 0 ∧ (z p.1 p.2).2 = a.2 p (Fin.last _)

namespace Valid

variable {x x' : Input R A} {z z' : Output R A} {a a' : Aux R A}

theorem sub (h : Valid x z a) (h' : Valid x' z' a') :
    Valid (x - x') (z - z') (a - a') := by
  refine ⟨⟨?_, ?_⟩, fun d => (h.2.1 d).sub (h'.2.1 d), fun p =>
    ⟨congrArg₂ _ (h.2.2 p).1 (h'.2.2 p).1, congrArg₂ _ (h.2.2 p).2 (h'.2.2 p).2⟩⟩
  · exact sub_eq_zero.mpr (h.1.1.trans h'.1.1.symm)
  · intro p i b
    have m := h.1.2 p i b
    have m' := h'.1.2 p i b
    unfold Match at *
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Leg.read_sub, m, m']
    abel

theorem step (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (i : Fin p.len) (b : Bool) :
    a.2 p (Line.endpoint i b) =
      (x (p.cell i)).1 - (a.1 (opp (p.cell i) p.side)).1 := by
  have m := h.1.2 p i b
  rw [Match, (hx _).read, (h.2.1 _).read] at m
  exact m

theorem signal (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (j : Fin (p.len + 1)) :
    a.2 p j = (z p.1 p.2).1 :=
  Fin.induction (h.2.2 p).1.symm
    (fun i ih => (h.step hx p i true).trans ((h.step hx p i false).symm.trans ih))
    j

theorem sound (h : Valid x z a) (hx : Ideal x) : Paired z :=
  fun k t => ((h.2.2 (k, t)).2.trans (h.signal hx _ _)).symm

theorem ker (h : Valid x 0 a) (hx : Ideal x) : x = 0 ∧ a = 0 := by
  obtain ⟨hu, hv⟩ := rigid (fun c => (x c).1) (fun d => (a.1 d).1) fun p i =>
    sub_eq_zero.mp ((h.step hx p i false).symm.trans (h.signal hx p _))
  refine ⟨?_, Prod.ext ?_ (funext fun p => funext fun j => h.signal hx p j)⟩
  · funext c
    rw [← (hx c).diag_fst, hu, h.1.1]
    rfl
  · funext d
    rw [← (h.2.1 d).diag_fst, hv, h.1.1]
    rfl

theorem complete (hz : Paired z) : ∃ x a, Ideal x ∧ Valid x z a := by
  let w (p : Line R) := (z p.1 p.2).1
  obtain ⟨u, v, hpin, huv⟩ := integrate w
  refine ⟨fun c => diag (u c), (fun d => diag (v d), fun p _ => w p),
    (fun _ => ⟨rfl, rfl⟩), ⟨hpin, ?_⟩, (fun _ => ⟨rfl, rfl⟩),
    fun p => ⟨rfl, (hz p.1 p.2).symm⟩⟩
  intro p i b
  simp only [Match, read_diag, huv]

end Valid
end OAI.NumberTheory.Transcendence.Tensor.Robust.Grid

end
end

end

/- OAI/NumberTheory/Transcendence/Tensor/Robust/BlockSpec.lean -/
section

/- # The wire obstruction needed as input to robust pricing

`BlockObstruction` is the upstream interface. It disallows
asymptotic price savings for wires at unbounded precision, in
the block form convenient here.

Crucially, at each fixed precision and entropy we may choose
a fixed parallelism set `H` and a fixed finite approximation
alphabet of tensors; we must then have expansions for arbitrarily
many blocks using these *same* tensors. -/

section

namespace OAI.NumberTheory.Transcendence.Tensor

/- A saving of `δ` per copy, at precision `p` bits and entropy
budget `η` bits, for modular approximation of wires `W`.

A block consists of `H` copies of the wires. `z` is the alphabet
of tensors on this block format, with prices `price`. For each
number `k` of blocks, the approximation is a sum over some words
of length `k`. Each such word must *individually* achieve the
prescribed saving in total explicit price.

Both precision and entropy are per copy (not per block). -/
structure BlockDiscount (W : Wires Plane) (δ : ℝ) (p : ℕ) (η : ℝ) where
  H : Type
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  I : Type
  [finI : Fintype I]
  [nonemptyI : Nonempty I]
  card_le : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H)
  z : I → (H → W.Index) → ℂ
  price : I → ℝ
  tp : ∀ i, TP (Layout.pi fun _ : H => W.layout) (z i) (price i)
  expansion : ∀ k : ℕ, ∃ J : Finset (Fin k → I),
    (∀ f ∈ J, ∑ i, price (f i) ≤ (W.cost - δ) * k * Fintype.card H) ∧
    ∀ x : Fin k → H → W.Index, ∃ d : ℤ,
      ‖(∏ i, ∏ h, W.tensor ℂ (x i h)) -
        (∑ f ∈ J, ∏ i, z (f i) (x i)) -
        (2 : ℂ) ^ (p * k * Fintype.card H) * d‖ ≤
      ((2 : ℝ) ^ (p * k * Fintype.card H))⁻¹

instance instBlockDiscountFinH :
    {W : Wires Plane} → {δ : ℝ} → {p : ℕ} → {η : ℝ} → (self : BlockDiscount W δ p η) → Fintype self.H :=
  @BlockDiscount.finH

instance instBlockDiscountNonemptyH :
    ∀ {W : Wires Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (self : BlockDiscount W δ p η), Nonempty self.H :=
  @BlockDiscount.nonemptyH

instance instBlockDiscountFinI :
    {W : Wires Plane} → {δ : ℝ} → {p : ℕ} → {η : ℝ} → (self : BlockDiscount W δ p η) → Fintype self.I :=
  @BlockDiscount.finI

instance instBlockDiscountNonemptyI :
    ∀ {W : Wires Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (self : BlockDiscount W δ p η), Nonempty self.I :=
  @BlockDiscount.nonemptyI

/- For fixed wires and positive saving, block discounts cannot exist
at all precisions and arbitrarily small entropies. -/
class BlockObstruction : Prop where
  forbid (W : Wires Plane) (δ : ℝ) (hδ : 0 < δ) :
    ¬ ∀ p η, 0 < η → Nonempty (BlockDiscount W δ p η)

end OAI.NumberTheory.Transcendence.Tensor

end

end

/- OAI/NumberTheory/Transcendence/Tensor/Robust/Table.lean -/
section

/- # Two-error bookkeeping: tables with split budgets

A table giving an exact tensor expansion carries two filtrations,
on rows and columns respectively:

* The row sums can have a small archimedean norm (we do **not**
  need this entry-by-entry in the row).
* Every entry can have a divisibility guarantee.

In powers we first discard rows of large archimedean exponent (small
in the whole row), then entries of large divisibility exponent. To
make this useful we want all the remaining entries cheap, which is
most cleanly maintained using a price bound affine in the two exponents.

`Table.discount` turns such estimates for a single block into a
`BlockDiscount`. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {ι : Type}

/- ## Divisibility with signed exponents -/

/- An element of `2 ^ d * ℤ`. -/
def DivBy (z : ℂ) (d : ℤ) : Prop :=
  ∃ c : ℤ, z = (2 : ℂ) ^ d * c

namespace DivBy

variable {z w : ℂ} {d e : ℤ}

theorem zero (d : ℤ) : DivBy 0 d :=
  ⟨0, by simp⟩

theorem one : DivBy 1 0 :=
  ⟨1, by simp⟩

theorem neg (hz : DivBy z d) : DivBy (-z) d := by
  obtain ⟨c, rfl⟩ := hz
  exact ⟨-c, by rw [Int.cast_neg, mul_neg]⟩

theorem add (hz : DivBy z d) (hw : DivBy w d) : DivBy (z + w) d := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨c, rfl⟩ := hw
  exact ⟨b + c, by rw [Int.cast_add, mul_add]⟩

theorem mul (hz : DivBy z d) (hw : DivBy w e) : DivBy (z * w) (d + e) := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨c, rfl⟩ := hw
  exact ⟨b * c, by rw [zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), Int.cast_mul]; ring⟩

theorem mono (hz : DivBy z d) (he : e ≤ d) : DivBy z e := by
  let n := (d - e).toNat
  have ed : d = e + n := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr he), add_sub_cancel]
  obtain ⟨c, rfl⟩ := hz
  refine ⟨2 ^ n * c, ?_⟩
  rw [ed, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_natCast, mul_assoc]
  simp

theorem sum {s : Finset ι} {f : ι → ℂ} (hf : ∀ i ∈ s, DivBy (f i) d) :
    DivBy (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (hf i (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

theorem prod {s : Finset ι} {f : ι → ℂ} {g : ι → ℤ}
    (hf : ∀ i ∈ s, DivBy (f i) (g i)) :
    DivBy (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul (hf i (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

end DivBy

/- ## Table powers -/

/- A table of tensors with row exponents (archimedean estimates
for row sums) and column exponents (divisibility in the column). -/
structure Table (I J X : Type) where
  z : I → J → X → ℂ
  a : I → ℝ
  d : J → ℤ

namespace Table

variable {I J X K : Type}

def row (T : Table I J X) [Fintype J] (i : I) (x : X) : ℂ :=
  ∑ j, T.z i j x

def total (T : Table I J X) [Fintype I] [Fintype J] (x : X) : ℂ :=
  ∑ i, T.row i x

def Arch (T : Table I J X) [Fintype J] : Prop :=
  ∀ i x, ‖T.row i x‖ ≤ (2 : ℝ) ^ (-T.a i)

def Divisible (T : Table I J X) : Prop :=
  ∀ i j x, DivBy (T.z i j x) (T.d j)

def power (T : Table I J X) (K : Type) [Fintype K] :
    Table (K → I) (K → J) (K → X) where
  z i j x := ∏ k, T.z (i k) (j k) (x k)
  a i := ∑ k, T.a (i k)
  d j := ∑ k, T.d (j k)

theorem Divisible.power {T : Table I J X} (h : T.Divisible)
    (K : Type) [Fintype K] : (T.power K).Divisible :=
  fun _ _ _ => DivBy.prod fun _ _ => h _ _ _

section
variable [Fintype K] [DecidableEq K] [Fintype J]

theorem power_row (T : Table I J X) (i : K → I) (x : K → X) :
    (T.power K).row i x = ∏ k, T.row (i k) (x k) :=
  (Fintype.prod_sum fun k j => T.z (i k) j (x k)).symm

theorem power_total [Fintype I] (T : Table I J X) (x : K → X) :
    (T.power K).total x = ∏ k, T.total (x k) := by
  simp_rw [total, power_row]
  exact (Fintype.prod_sum fun k i => T.row i (x k)).symm

theorem Arch.power {T : Table I J X} (h : T.Arch) :
    (T.power K).Arch := by
  intro i x
  rw [power_row, norm_prod]
  simp only [Table.power, ← Finset.sum_neg_distrib,
    Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => h _ _

end

variable [Fintype I] [Fintype J]

/- Two-stage trimming. Keep the rectangle of rows with exponent at
most precision + row-count budget, columns with exponent at most
precision. -/
theorem trim (T : Table I J X) (hA : T.Arch) (hD : T.Divisible)
    (p : ℕ) (b : ℝ) (hb : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ b) :
    ∃ s : Finset (I × J), (∀ t ∈ s, T.a t.1 ≤ (p : ℝ) + b ∧ T.d t.2 ≤ p) ∧
      ∀ x, ∃ c : ℤ,
        ‖T.total x - (∑ t ∈ s, T.z t.1 t.2 x) - (2 : ℂ) ^ p * c‖ ≤
          ((2 : ℝ) ^ p)⁻¹ := by
  classical
  let R := Finset.univ.filter fun i => T.a i ≤ (p : ℝ) + b
  let C := Finset.univ.filter fun j => T.d j ≤ p
  refine ⟨R ×ˢ C, ?_, ?_⟩
  · simp [R, C]
  intro x
  have hdiv : DivBy (∑ i ∈ R, ∑ j ∈ Cᶜ, T.z i j x) p := by
    apply DivBy.sum
    intro i _
    apply DivBy.sum
    intro j hj
    exact (hD i j x).mono (le_of_lt (by simpa [C] using hj))
  obtain ⟨c, hc⟩ := hdiv
  rw [zpow_natCast] at hc
  refine ⟨c, ?_⟩
  -- Subtracting the rectangle and the expensive columns
  -- leaves precisely the rows with high archimedean exponent.
  rw [← hc, Finset.sum_product, sub_sub, ← Finset.sum_add_distrib]
  simp_rw [Finset.sum_add_sum_compl]
  change ‖(∑ i, T.row i x) - ∑ i ∈ R, T.row i x‖ ≤ _
  rw [← Finset.sum_compl_add_sum R, add_sub_cancel_right]
  let r := (2 : ℝ) ^ (-((p : ℝ) + b))
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  calc
    _ ≤ ∑ i ∈ Rᶜ, ‖T.row i x‖ := norm_sum_le _ _
    _ ≤ Rᶜ.card • r := by
      apply Finset.sum_le_card_nsmul
      intro i hi
      apply (hA i x).trans
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact neg_le_neg (le_of_lt (by simpa [R] using hi))
    _ ≤ (2 : ℝ) ^ b * r := by
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hb) hr
      exact_mod_cast Finset.card_le_univ _
    _ = _ := by
      dsimp [r]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show b + (-((p : ℝ) + b)) = -(p : ℝ) by ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]

end Table

namespace Table

variable {I J X : Type}

/- An affine price on a table: base price plus two charges
proportional to exponents. -/
def price (T : Table I J X) (c α β : ℝ) (i : I) (j : J) : ℝ :=
  c + α * T.a i + β * T.d j

theorem price_sum {K : Type} [Fintype K] (T : Table I J X)
    (c α β : ℝ) (i : K → I) (j : K → J) :
    ∑ k, T.price c α β (i k) (j k) =
      (T.power K).price (Fintype.card K * c) α β i j := by
  simp [price, Finset.sum_add_distrib, ← Finset.mul_sum, power]

def Priced (T : Table I J X) (L : Layout Plane X) (c α β : ℝ) : Prop :=
  ∀ i j, TP L (T.z i j) (T.price c α β i j)

variable [Fintype I] [Fintype J]

private theorem card_rows_power [Nonempty J] (r : ℝ)
    (hc : (Fintype.card (I × J) : ℝ) ≤ (2 : ℝ) ^ r) (n : ℕ) :
    (Fintype.card (Fin n → I) : ℝ) ≤ (2 : ℝ) ^ (r * n) := by
  have hI : Fintype.card I ≤ Fintype.card (I × J) := by
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    exact Fintype.card_le_of_injective (fun i => (i, j)) (fun _ _ => congrArg Prod.fst)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Real.rpow_mul_natCast (by norm_num)]
  exact pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hI).trans hc) n

variable {H : Type} [Fintype H] [Nonempty H]
variable [Nonempty I] [Nonempty J]

/- Sufficient estimates to turn a table expansion into
a block discount. The price inequality is tested just once,
by substituting precision (and row entropy) as exponents. -/
theorem discount {W : Wires Plane} {δ η c α β : ℝ} {p : ℕ}
    (T : Table I J (H → W.Index))
    (htotal : ∀ x, T.total x = ∏ h, W.tensor ℂ (x h))
    (hA : T.Arch) (hD : T.Divisible)
    (hprice : T.Priced (Layout.pi fun _ => W.layout) c α β)
    (hcard : (Fintype.card (I × J) : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H))
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hbudget : c + (α * (p + η) + β * p) * Fintype.card H ≤
      (W.cost - δ) * Fintype.card H) :
    Nonempty (BlockDiscount W δ p η) := by
  refine ⟨{
    H := H
    I := I × J
    card_le := hcard
    z := fun t => T.z t.1 t.2
    price := fun t => T.price c α β t.1 t.2
    tp := fun t => hprice t.1 t.2
    expansion := ?_
  }⟩
  intro k
  let N := Fintype.card H
  let P := T.power (Fin k)
  obtain ⟨s, hs, hx⟩ := P.trim hA.power (hD.power _)
    (p * k * N) (η * N * k) (card_rows_power _ hcard k)
  -- Zip row-column pairs into the alphabet I × J.
  let e := (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => I) (fun _ => J)).symm
  refine ⟨s.map e.toEmbedding, ?_, ?_⟩
  · intro f hf
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hf
    change ∑ l, T.price c α β (t.1 l) (t.2 l) ≤ (W.cost - δ) * k * N
    rw [price_sum, Fintype.card_fin]
    obtain ⟨ha, hd⟩ := hs t ht
    have hd' : (P.d t.2 : ℝ) ≤ (p : ℝ) * k * N := by exact_mod_cast hd
    rw [Nat.cast_mul, Nat.cast_mul] at ha
    calc
      _ ≤ (k : ℝ) * c + α * ((p : ℝ) * k * N + η * N * k) + β * ((p : ℝ) * k * N) := add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha hα))
          (mul_le_mul_of_nonneg_left hd' hβ)
      _ = (k : ℝ) * (c + (α * (p + η) + β * p) * N) := by ring
      _ ≤ (k : ℝ) * ((W.cost - δ) * N) :=
        mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  · intro x
    have ex : P.total x = ∏ i, ∏ h, W.tensor ℂ (x i h) := by
      rw [power_total]
      simp_rw [htotal]
    obtain ⟨d, hd⟩ := hx x
    refine ⟨d, ?_⟩
    rw [← ex, Finset.sum_map]
    exact hd

end Table
end OAI.NumberTheory.Transcendence.Tensor.Robust

end
end

end

/- OAI/NumberTheory/Transcendence/Tensor/Robust/TablePush.lean -/
section

/- # Pushing tables through routing kernels

The delicate point is control of the archimedean error.
Before routing, we ask that each row sum satisfy a stronger,
ℓ¹-like bound. The index can be grouped in fibers of confusable
inputs, with a norm majorant for each fiber; then the ℓ¹ cost is
only charged over fibers. This hypothesis is preserved in powers,
and suffices for a pointwise bound after routing.

We also construct the small input table for the robust price proof
and verify these estimates (except for price, treated separately). -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Table

variable {I J X Z : Type}

/- Stronger archimedean estimate using confusability. -/
def Controlled [Fintype J] (T : Table I J X) (r : X → X → Prop) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (code : X → C) (w : I → C → ℝ),
    (∀ x y, code x = code y → r x y) ∧
    (∀ i c, 0 ≤ w i c) ∧
    (∀ i x, ‖T.row i x‖ ≤ w i (code x)) ∧
    ∀ i, ∑ c, w i c ≤ (2 : ℝ) ^ (-T.a i)

section

variable [Fintype J] {T : Table I J X} {r : X → X → Prop}

theorem Controlled.power (h : T.Controlled r)
    (K : Type) [Fintype K] [DecidableEq K] :
    (T.power K).Controlled (fun x y => ∀ k, r (x k) (y k)) := by
  obtain ⟨C, finC, code, w, hcode, hnonneg, hnorm, hsum⟩ := h
  refine ⟨K → C, inferInstance, fun x k => code (x k),
    fun i c => ∏ k, w (i k) (c k), ?_, ?_, ?_, ?_⟩
  · exact fun _ _ he k => hcode _ _ (congrFun he k)
  · exact fun _ _ => Finset.prod_nonneg fun _ _ => hnonneg _ _
  · intro i x
    rw [power_row, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hnorm _ _
  · intro i
    rw [← Fintype.prod_sum fun k c => w (i k) c]
    simp only [Table.power, ← Finset.sum_neg_distrib,
      Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Finset.prod_le_prod₀
      (fun _ _ => Finset.sum_nonneg fun _ _ => hnonneg _ _)
      fun _ _ => hsum _

theorem Controlled.norm_sum_bound (h : T.Controlled r) (i : I) (s : Finset X)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, r x y → x = y) :
    ‖∑ x ∈ s, T.row i x‖ ≤ (2 : ℝ) ^ (-T.a i) := by
  classical
  obtain ⟨C, finC, code, w, hcode, hnonneg, hnorm, hsum⟩ := h
  calc
    _ ≤ ∑ x ∈ s, ‖T.row i x‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ s, w i (code x) := Finset.sum_le_sum fun _ _ => hnorm _ _
    _ = ∑ c ∈ s.image code, w i c := by
      rw [Finset.sum_image]
      exact fun _ hx _ hy he => hsep _ hx _ hy (hcode _ _ he)
    _ ≤ ∑ c, w i c :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => hnonneg _ _
    _ ≤ _ := hsum i

end

section

variable [Fintype X]

/- Push each tensor through a kernel. -/
def push (T : Table I J X) (ok : X × Z → Prop) : Table I J Z where
  z i j y := ∑ x, T.z i j x * ind (ok (x, y))
  a := T.a
  d := T.d

variable {T : Table I J X}

theorem Divisible.push (h : T.Divisible) (ok : X × Z → Prop) :
    (T.push ok).Divisible := by
  intro i j y
  apply DivBy.sum
  intro x _
  by_cases e : ok (x, y)
  · rw [ind_of_true e, mul_one]
    exact h i j x
  · rw [ind_of_false e, mul_zero]
    exact DivBy.zero _

variable [Fintype J]

theorem push_row (T : Table I J X) (ok : X × Z → Prop) (i : I) (y : Z) :
    (T.push ok).row i y = ∑ x, T.row i x * ind (ok (x, y)) := by
  simp only [row, push, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem push_total [Fintype I] (T : Table I J X) (ok : X × Z → Prop) (y : Z) :
    (T.push ok).total y = ∑ x, T.total x * ind (ok (x, y)) := by
  simp only [total, push_row, Finset.sum_mul]
  rw [Finset.sum_comm]

variable {L : Layout Plane X} {P : X → Prop} {r : X → X → Prop}
  {M : Layout Plane Z} {Q : Z → Prop} {c : ℝ} {ok : X × Z → Prop}

theorem Controlled.push_arch (h : T.Controlled r)
    (hk : IsRoute L P r M Q c ok) :
    (T.push ok).Arch := by
  classical
  intro i y
  rw [push_row]
  let s := Finset.univ.filter fun x => ok (x, y)
  have e : ∑ x, T.row i x * ind (ok (x, y)) = ∑ x ∈ s, T.row i x := by
    simp [ind, s, Finset.sum_filter]
  rw [e]
  apply h.norm_sum_bound
  exact fun _ hx _ hx' =>
    hk.sep y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2

theorem push_total_route [Fintype I]
    (hT : ∀ x, T.total x = ind (P x))
    (hk : IsRoute L P r M Q c ok) (hr : ∀ x y, P x → P y → r x y)
    (z : Z) :
    (T.push ok).total z = ind (Q z) := by
  rw [push_total, hk.support z, ind_exists]
  · simp_rw [ind_and, hT]
  · exact fun _ _ hx hy => hk.sep z hx.2 hy.2 (hr _ _ hx.1 hy.1)

end

/- ## The input table

Suppose the zero-one tensor `Y` differs from `Z + D` by ℓ¹ norm
at most `2 ^ (-n)`. We split `Y` using the displayed table:

| row | 0 | 1 | 2 |
|---|---|---|---|
| unmarked | 0 | Z | D |
| marked | Y | -Z | -D |

The marked row sum is very small. For the unmarked row we exploit
that it is very close to the ideal support. -/

def splitTable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ) :
    Table Bool (Option Bool) X where
  z
    | false, none => 0
    | false, some false => Z
    | false, some true => D
    | true, none => Y
    | true, some false => -Z
    | true, some true => -D
  a
    | false => -2
    | true => n - 2
  d
    | none => 0
    | some false => b
    | some true => d

section

variable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ)

theorem splitTable_marked (x : X) :
    (splitTable Y Z D n b d).row true x = Y x - Z x - D x := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change Y x + (-D x + -Z x) = _
  ring

theorem splitTable_unmarked (x : X) :
    (splitTable Y Z D n b d).row false x = Y x - (Y x - Z x - D x) := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change 0 + (D x + Z x) = _
  ring

theorem splitTable_total (x : X) :
    (splitTable Y Z D n b d).total x = Y x := by
  rw [total, Fintype.sum_bool, splitTable_marked, splitTable_unmarked]
  ring

theorem splitTable_divisible (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (hZ : ∀ x, DivBy (Z x) b) (hD : ∀ x, DivBy (D x) d) :
    (splitTable Y Z D n b d).Divisible := by
  rintro (_ | _) (_ | (_ | _)) x
  · exact DivBy.zero _
  · exact hZ _
  · exact hD _
  · change DivBy (Y x) 0
    rcases hY x with e | e
    · rw [e]; exact DivBy.zero _
    · rw [e]; exact DivBy.one
  · exact (hZ x).neg
  · exact (hD x).neg

theorem splitTable_controlled [Fintype X]
    (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (herr : ∑ x, ‖Y x - Z x - D x‖ ≤ ((2 : ℝ) ^ n)⁻¹) :
    (splitTable Y Z D n b d).Controlled (Confusable fun x => Y x ≠ 0) := by
  classical
  let δ := ((2 : ℝ) ^ n)⁻¹
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let E := fun x => Y x - Z x - D x
  change ∑ x, ‖E x‖ ≤ δ at herr
  have hE (x : X) : ‖E x‖ ≤ δ := le_trans
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) herr
  -- Collect the ideal support in a single fiber, leave all
  -- other fibers as singletons.
  let code (x : X) := if Y x = 0 then some x else none
  let weight (mark : Bool) : Option X → ℝ :=
    fun c => Option.elim c (if mark then δ else 1 + δ) (fun x => ‖E x‖)
  refine ⟨Option X, inferInstance, code, weight, ?_, ?_, ?_, ?_⟩
  · intro x y he
    by_cases hx : Y x = 0 <;> by_cases hy : Y y = 0 <;> simp [code, hx, hy] at he
    · exact .inl he
    · exact .inr ⟨hx, hy⟩
  · intro mark c
    cases c with
    | some _ => exact norm_nonneg _
    | none =>
      cases mark
      · exact add_nonneg zero_le_one hδ
      · exact hδ
  · intro mark x
    cases mark
    · rw [splitTable_unmarked]
      change ‖Y x - E x‖ ≤ _
      dsimp only [code]
      split
      next hx =>
        rw [hx, zero_sub, norm_neg]
        exact le_rfl
      next hx =>
        apply (norm_sub_le _ _).trans
        rw [(hY x).resolve_left hx, norm_one]
        exact add_le_add le_rfl (hE x)
    · rw [splitTable_marked]
      dsimp only [code]
      split
      · exact le_rfl
      · exact hE x
  · intro mark
    rw [Fintype.sum_option]
    cases mark
    · change 1 + δ + ∑ x, ‖E x‖ ≤ (2 : ℝ) ^ (-(-2 : ℝ))
      norm_num
      linarith only [herr, hδ']
    · change δ + ∑ x, ‖E x‖ ≤ (2 : ℝ) ^ (-((n : ℝ) - 2))
      rw [show -((n : ℝ) - 2) = 2 + -(n : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      change _ ≤ (2 : ℝ) ^ (2 : ℝ) * δ
      norm_num
      linarith only [herr, hδ]

end

end OAI.NumberTheory.Transcendence.Tensor.Robust.Table

end
end

end

/- OAI/NumberTheory/Transcendence/Tensor/Robust/AmplifyPrice.lean -/
section

/- # Amplifying the price saving

Here we use the geometric amplifier as a black box. We deduce that,
if the block obstruction is valid, the discounted modular
approximations are impossible.

The price bound we track is affine-linear in the two error exponents of
the table. The coefficients are scaled down in the packing, so we can
allow arbitrarily large precision in the final block problem by choosing
a sufficiently large amplification ratio. Meanwhile, the number of terms
in the table-expansion for a block is controlled by taking a sufficiently
large initial tensor power (where we feed in the hypothesis). -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {I J X Z : Type}
variable {L : Layout Plane X} {M : Layout Plane Z}
variable {c α β : ℝ}

namespace Table

theorem Priced.map_power [Finite X] {T : Table I J X}
    (h : T.Priced L c α β)
    {U : Type} [Fintype U] (f : U → Plane → Plane) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ u x y, dist (f u x) (f u y) = r * dist x y) :
    (T.power U).Priced (Layout.pi fun u => L.map (f u))
      (r * (Fintype.card U * c)) (r * α) (r * β) := by
  intro i j
  refine (TP.tpi (fun u =>
    (h (i u) (j u)).map (f u) hr (fun x y => (hf u x y).le))).mono ?_
  rw [← Finset.mul_sum, price_sum]
  unfold price
  exact le_of_eq (by ring)

theorem Priced.push [Fintype X] [Finite Z] {T : Table I J X}
    (h : T.Priced L c α β)
    {ok : X × Z → Prop} {d : ℝ} (hk : Pays (L.prod M) ok d) :
    (T.push ok).Priced M (c + d) α β := by
  intro i j
  have hs : (M.prod L).Local (L.prod M) Prod.swap :=
    fun _ _ _ he => ⟨he.2, he.1⟩
  refine (((h i j).pull (M.local_snd L)).mul (hk.pull hs).tp).contract.mono ?_
  change T.price c α β i j + d ≤ T.price (c + d) α β i j
  unfold price
  exact le_of_eq (by ring)

theorem splitTable_priced [Finite X] {Y Z D : X → ℂ}
    {w g h : ℝ} {n u v : ℕ}
    (hY : TP L Y (w * n)) (hZ : TP L Z ((w - g) * n))
    (hD : TP L D ((w + h) * n))
    (hα : 0 ≤ α) (hg : g = α + β * u) (hh : h = β * v - α) :
    (splitTable Y Z D n (-↑(u * n)) (v * n)).Priced L
      ((w - α) * n + 2 * α) α β := by
  have neg {T : X → ℂ} {p : ℝ} (hT : TP L T p) : TP L (-T) p := by
    simpa using hT.smul (-1)
  have := mul_nonneg hα (Nat.cast_nonneg (α := ℝ) n)
  subst g
  subst h
  rintro (_|_) (_|(_|_)) <;>
    simp only [price, splitTable] <;> push_cast
  · exact TP.zero L _
  · exact hZ.mono (le_of_eq (by ring))
  · exact hD.mono (le_of_eq (by ring))
  · exact hY.mono (le_of_eq (by ring))
  · exact (neg hZ).mono (by linarith only [this])
  · exact (neg hD).mono (by linarith only [this])

theorem Priced.mono {T : Table I J X} (h : T.Priced L c α β)
    {c' : ℝ} (hc : c ≤ c') : T.Priced L c' α β :=
  fun i j => (h i j).mono <| by unfold price; gcongr

/- ## Surviving the push

A table survives if its row estimates are strong enough to give
row estimates after pushing through a route. We allow transforming
the table depending on the route and a modest loss on the estimates
(to be absorbed by the amplification ratio).

There will be two versions:

* ℓ¹-error with the minimal confusability relation (below)
* Frobenius error with support cosets and random transformations
  (later file)

All price and two-error bookkeeping is common. -/

variable [Fintype I] [Fintype J]

/- An exact expansion of the zero-one target satisfying
divisibility and the affine price bound. -/
structure Plan (T : Table I J X) (L : Layout Plane X) (P : X → Prop)
    (c α β : ℝ) : Prop where
  total : ∀ x, T.total x = ind (P x)
  divisible : T.Divisible
  priced : T.Priced L c α β

def Survives [Fintype X] (T : Table I J X)
    (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop) : Prop :=
  ∀ {Z : Type} [Fintype Z] [Nonempty Z] {M : Layout Plane Z} {Q d ok},
    IsRoute L P r M Q d ok → ∀ {c α β}, T.Plan L P c α β →
      ∃ S : Table I J X, S.Plan L P c α β ∧
        ∀ i z, ‖(S.push ok).row i z‖ ≤ (2 : ℝ) ^ (-S.a i + (bits I + bits Z))

/- Survival also in products. -/
def Ready [Fintype X] (T : Table I J X)
    (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (f : U → Plane → Plane),
    (T.power U).Survives (Layout.pi fun u => L.map (f u))
      (fun x => ∀ u, P (x u)) (fun x y => ∀ u, r (x u) (y u))

variable [Fintype X] {T : Table I J X} {r : X → X → Prop} {P : X → Prop}

theorem Plan.power (h : T.Plan L P c α β)
    {U : Type} [Fintype U] [DecidableEq U] (f : U → Plane → Plane) {s : ℝ}
    (hs : 0 ≤ s) (hf : ∀ u x y, dist (f u x) (f u y) = s * dist x y) :
    (T.power U).Plan (Layout.pi fun u => L.map (f u)) (fun x => ∀ u, P (x u))
      (s * (Fintype.card U * c)) (s * α) (s * β) where
  total x := by simp_rw [power_total, h.total, ind_forall]
  divisible := h.divisible.power _
  priced := h.priced.map_power f hs hf

theorem Plan.push (h : T.Plan L P c α β) (hs : T.Survives L P r)
    [Fintype Z] [Nonempty Z] {Q d} (hk : CanRoute L P r M Q d)
    (hr : ∀ x y, P x → P y → r x y) :
    ∃ A : Table I J Z, A.Arch ∧ A.Plan M Q (c + d + α * (bits I + bits Z)) α β := by
  obtain ⟨ok, hok⟩ := hk
  obtain ⟨S, hp, hrow⟩ := hs hok h
  let A := { S.push ok with a := fun i => S.a i - (bits I + bits Z) }
  refine ⟨A, ?_, push_total_route hp.total hok hr, hp.divisible.push _, ?_⟩
  · intro i z
    simpa only [row, A, sub_eq_add_neg, neg_add, neg_neg] using hrow i z
  · intro i j
    refine ((hp.priced.push hok.tp) i j).mono ?_
    simp only [price, A, Table.push]
    exact le_of_eq (by ring)

theorem Controlled.ready (h : T.Controlled r) : T.Ready L P r := by
  intro U _ _ _ Z _ _ _ _ _ _ hk _ _ _ hp
  exact ⟨_, hp, fun i z =>
    ((h.power U).push_arch hk i z).trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_add_of_nonneg_right (add_nonneg (bits_nonneg _) (bits_nonneg _)))⟩

end Table

open Filter

private theorem target_ind {Y : X → ℂ} {w : ℝ}
    (hY : IsTarget L Y w) (x : X) :
    ind (Y x ≠ 0) = Y x := by
  rcases hY.zero_or_one x with e|e <;> simp [e]

variable [BlockObstruction]

/- For nonnegative error prices and any finite table shape,
a ready expansion cannot have a strict saving.
Here “saving” refers just to the base term in the affine price
bound; there is no restriction on the size of the coefficients. -/
theorem forbid_tile_table (I J : Type) [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J]
    {Y : X → ℂ} {w : ℝ} [Fintype X] {r : X → X → Prop}
    (h : Amplifies L Y r w)
    (hr : ∀ x y, Y x ≠ 0 → Y y ≠ 0 → r x y)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ T : Table I J (Fin n → X),
      T.Ready (L.pow n) (fun x => tpow Y n x ≠ 0) (fun x y => ∀ i, r (x i) (y i)) →
      ¬ T.Plan (L.pow n) (fun x => tpow Y n x ≠ 0) ((w - 3 * δ) * n) α β := by
  classical
  obtain ⟨W, hW⟩ := h hδ
  -- Pick forbidden block parameters
  obtain ⟨p, η, hη, hno⟩ : ∃ p η, 0 < η ∧ ¬ Nonempty (BlockDiscount W δ p η) := by
    by_contra! h
    apply BlockObstruction.forbid W δ hδ
    exact h
  have large (C s : ℝ) (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, C ≤ n * s := by
    obtain ⟨k, hk⟩ := exists_nat_gt (C / s)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (div_le_iff₀ hs).mp (hk.le.trans (by exact_mod_cast hn))
  -- Ratio large enough to pay for precision and losses
  obtain ⟨R, ⟨a⟩, hR, hb⟩ := (hW.and ((eventually_gt_atTop 0).and
    (large (α * (p + 2 * η + bits W.Index) + β * p) δ hδ))).exists
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hcopies : 0 < Fintype.card a.H := Fintype.card_pos
  -- Power large enough for entropy
  filter_upwards [eventually_gt_atTop 0, large
      (bits ((a.U → I) × (a.U → J))) (η * Fintype.card a.H) (by positivity)]
    with n hn hsize
  intro T hready hplan
  have : NeZero n := ⟨hn.ne'⟩
  let := Fintype.ofFinite W.Index
  -- Expansion on the wires: take powers on tiles, then push
  have hp := hplan.power a.place (by positivity) a.scale
  obtain ⟨A, ha, ht⟩ := hp.push (hready _ _) (a.pow_route n)
    (fun _ _ hx hy u i => hr _ _ (tpi_ne_zero.mp (hx u) i) (tpi_ne_zero.mp (hy u) i))
  apply hno
  refine A.discount ?_ ha ht.divisible ht.priced ?_ (by positivity) (by positivity) ?_
  · intro z
    rw [ht.total, ind_forall]
    exact Finset.prod_congr rfl fun _ _ => target_ind W.isTarget _
  · rw [← bits_le_iff, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact hsize.trans (le_of_eq (by ring))
  · -- Saving survives. Log of row count bounded by log of table size.
    rw [bits_fun _ W.Index, Nat.card_eq_fintype_card, a.card, Fintype.card_prod, Fintype.card_fin]
    simp only [Nat.cast_mul]
    rw [mul_assoc (R : ℝ), inv_mul_cancel_left₀ hR'.ne']
    rw [bits_prod] at hsize
    have he := (inv_mul_le_iff₀ hR').mpr hb
    have hi := (le_add_of_nonneg_right (bits_nonneg (a.U → J))).trans hsize
    apply (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (by positivity))) le_rfl).trans
    linear_combination ((n : ℝ) * (Fintype.card a.H : ℝ)) * he

omit [BlockObstruction] in
private theorem slope {g h u v : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h) (hu : 0 ≤ u) (hgap : u * h < v * g) :
    ∃ α β : ℝ, 0 < α ∧ 0 ≤ β ∧ g = α + β * u ∧ h = β * v - α := by
  have hv : 0 < v := pos_of_mul_pos_left
    ((mul_nonneg hu hh).trans_lt hgap) hg.le
  refine ⟨(v * g - u * h) / (u + v), (g + h) / (u + v),
    div_pos (sub_pos.mpr hgap) (by positivity), by positivity, ?_, ?_⟩ <;>
    field_simp <;> ring

/- Modular approximations with a saving force failure to be
ready (we use different error notions guaranteeing readiness
in different contexts). -/
theorem not_ready_of_discount [Fintype X]
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w) (htp : TP L Y w)
    {r : X → X → Prop} (h : Amplifies L Y r w)
    (hr : ∀ x y, Y x ≠ 0 → Y y ≠ 0 → r x y)
    {u v : ℕ} {g h' : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h') (hgap : u * h' < v * g) :
    ∀ᶠ n : ℕ in atTop, ∀ Z D,
      TP (L.pow n) Z ((w - g) * n) →
      TP (L.pow n) D ((w + h') * n) →
      (∀ x, DivBy (Z x) (-↑(u * n))) →
      (∀ x, DivBy (D x) (v * n)) →
      ¬ (Table.splitTable (tpow Y n) Z D n (-↑(u * n)) (v * n)).Ready
        (L.pow n) (fun x => tpow Y n x ≠ 0) (fun x y => ∀ i, r (x i) (y i)) := by
  obtain ⟨a, b, ha, hb, hlow, hhigh⟩ := slope hg hh (by positivity) hgap
  filter_upwards [eventually_ge_atTop 8,
    forbid_tile_table Bool (Option Bool) h hr ha.le hb
      (show 0 < a / 4 by positivity)] with n hn hno
  intro Z D hZ hD hdZ hdD hready
  apply hno _ hready
  refine ⟨fun x => ?_, Table.splitTable_divisible _ _ _ _ _ _
    (hY.pow n).zero_or_one hdZ hdD, ?_⟩
  · rw [Table.splitTable_total, target_ind (hY.pow n)]
  · have hy := htp.tpow n
    rw [mul_comm] at hy
    apply (Table.splitTable_priced hy hZ hD ha.le hlow hhigh).mono
    have h8 : 8 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_left h8 ha.le]

theorem robustPrice (ha : HasAmplifiers)
    (tp : ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w},
      IsTarget L Y w → TP L Y w) :
    RobustPrice := by
  constructor
  intro X _ L Y w hY u v g h hg hh hgap
  filter_upwards [not_ready_of_discount hY (tp hY) (ha hY)
    (fun _ _ hx hy => .inr ⟨hx, hy⟩) hg hh hgap] with n hno
  rintro ⟨Z, D, hZ, hD, hdZ, hdD, herr⟩
  refine hno Z D hZ hD ?_ ?_ (Table.Controlled.ready ?_)
  · intro x
    obtain ⟨c, hc⟩ := hdZ x
    exact ⟨c, by rw [hc, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]⟩
  · intro x
    rw [DivBy, ← Nat.cast_mul, zpow_natCast]
    exact hdD x
  · obtain ⟨C, fin, code, m, hc, hm⟩ := Table.splitTable_controlled _ _ _ _
      (-↑(u * n)) (v * n) (hY.pow n).zero_or_one herr
    refine ⟨C, fin, code, m, ?_, hm⟩
    intro x y he i
    rcases hc x y he with rfl | ⟨hx, hy⟩
    · exact .inl rfl
    · exact .inr ⟨tpi_ne_zero.mp hx i, tpi_ne_zero.mp hy i⟩

end OAI.NumberTheory.Transcendence.Tensor.Robust

end
end

end

/- OAI/NumberTheory/Transcendence/Tensor/Robust/Final.lean -/
section

/- # Robust label pricing

We finish the proof by pricing the triangular grid protocol.

## Roadmap

* `Spec`: theorem interface `RobustPrice`, for targets built from
  wire and triangle labels.
* `BlockSpec`: the upstream wire obstruction we use. This rules
  out modular approximation at unbounded precision (with arbitrarily
  small entropy) and with a saving in price.
* `AmplifierSpec`: the geometric interface. We use R times as
  many tiles as output copies; each tile is scaled down by R. We want
  to pass any price saving on tiles to the outputs, and meanwhile
  amplify both error exponents.
* `Table`, `TablePush`, `AmplifyPrice`: the error and price analysis.
  The row/column estimates let us use linear charges for the two
  exponents. This reduces the problem entirely to the geometric interface.
* `Labels`: packs single-label grid constructions into full amplifiers.
* `Grid`: triangular grid routing by discrete integration (and
  reference for the inspiration).
* Here: an R-by-R grid transmits along R wires in each of four families.
  The grid lies in a bounded patch; the output wires are much longer,
  extending out far in both directions. We pay for connector wires
  between grid and outside endpoints, and for the protocol's auxiliary
  triangles. Per output copy, the connectors save twice the triangle
  cost and the auxiliaries cost once the triangle cost, up to errors.
  Hence the output wire price allows paying for everything including
  the tile (up to an arbitrarily small error). -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor
namespace Robust.Label

open Grid

/- ## Lattice geometry -/

variable (t : Label) {R : ℕ}

theorem perim :
    perim3 t.x t.y t.z = (‖t.u‖ + ‖t.v‖ + ‖t.u + t.v‖) / 2 := by
  rw [show t.u + t.v = t.z - t.x by unfold u v; abel,
    perim3, dist_comm t.x, dist_comm t.y t.z]
  simp only [dist_eq_norm, u, v]

theorem cost_nn : 0 ≤ t.cost := by
  rw [cost, perim]
  have := bits_nonneg t.A
  positivity

def dir : Side → Plane
  | .h => t.u
  | .v => t.v
  | .d => t.u + t.v

def corner : Leg → Plane
  | .a => t.x
  | .b => t.y
  | .c => t.z

def site (R : ℕ) (o : Plane) (p : Point) : Plane :=
  t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • (t.x - t.v)

variable (o : Plane)

theorem site_up (c : Cell R) (l : Leg) :
    t.site R o (up c l) = t.place o c (t.corner l) := by
  cases l <;> simp only [site, up, place, offset, corner, u, v] <;>
    push_cast <;> module

def downSite (d : Down R) (l : Leg) : Plane :=
  t.site R o (down d l)

theorem perim_down (d : Down R) :
    perim3 (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) =
      (R : ℝ)⁻¹ * perim3 t.x t.y t.z := by
  let p := t.downSite o d
  have e₁ : p .b - p .a = (R : ℝ)⁻¹ • t.v := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₂ : p .c - p .b = (R : ℝ)⁻¹ • t.u := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₃ : p .c - p .a = (R : ℝ)⁻¹ • (t.u + t.v) := by
    rw [smul_add, ← e₁, ← e₂]
    abel
  change perim3 (p .a) (p .b) (p .c) = _
  rw [perim, perim3, dist_comm (p .a), dist_comm (p .b) (p .c)]
  have hn : 0 ≤ (R : ℝ)⁻¹ := by positivity
  simp only [dist_eq_norm, e₁, e₂, e₃, norm_smul, Real.norm_of_nonneg hn]
  ring

def track (p : Line R) (i : ℕ) : Plane :=
  t.site R o (shift (p.coord i))

theorem site_shift (R : ℕ) (p : Point) :
    t.site R o (shift p) = t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • t.x := by
  simp only [site, shift, offset]
  push_cast
  module

theorem displacement (p : Line R) (i : ℕ) :
    t.track o p i - t.track o p 0 =
      ((R : ℝ)⁻¹ * i) • t.dir p.side := by
  simp only [track, site_shift, add_sub_add_right_eq_sub]
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp only [Line.coord, offset, Line.side, Tag.side, dir] <;>
    push_cast <;> module

def bound (C : ℝ) : ℝ := ‖t.u‖ + ‖t.v‖ + C + ‖t.x‖

theorem track_le {C : ℝ} (ho : ‖o‖ ≤ C) (hR : 0 < R) (p : Line R)
    {i : ℕ} (hi : i ≤ p.len) :
    ‖t.track o p i‖ ≤ t.bound C := by
  obtain ⟨h₁, h₂⟩ := p.bounds hi
  rw [track, site_shift, bound]
  apply (norm_add_le ..).trans
  refine add_le_add ((norm_add_le ..).trans
    (add_le_add (t.norm_offset_le hR h₁ h₂) ho)) ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast hR))

/- ## Pricing the protocol -/

def wires (f : Side → Plane) : Wires Plane where
  E := Tag
  src k := -f k.side
  dst k := f k.side
  alphabet _ := t.A

abbrev Board (t : Label) (R : ℕ) := (Input R t.A × Output R t.A) × Aux R t.A

def inLayout (R : ℕ) (o : Plane) : Layout Plane (Input R t.A) :=
  Layout.pi fun c => t.layout.map (t.place o c)

def outLayout (R : ℕ) (f : Side → Plane) : Layout Plane (Output R t.A) :=
  Layout.pi fun _ => (t.wires f).layout

def downLayout (d : Down R) : Layout Plane (Tri t.A) :=
  Layout.triple (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) t.A

def auxLayout (R : ℕ) (o : Plane) : Layout Plane (Aux R t.A) :=
  (Layout.pi (t.downLayout o)).prod
    (Layout.pi fun p => Layout.pi fun i => Layout.atom (t.track o p i) t.A)

def protocol (R : ℕ) (o : Plane) (f : Side → Plane) : Layout Plane (Board t R) :=
  ((t.inLayout R o).prod (t.outLayout R f)).prod (t.auxLayout R o)

theorem diag_support (x : Tri t.A) : t.tensor x ≠ 0 ↔ Diagonal x := by
  simp [tensor, triple, Diagonal]

theorem in_good (x : Input R t.A) :
    (∀ c, t.tensor (x c) ≠ 0) ↔ Ideal x :=
  forall_congr' fun _ => t.diag_support _

variable (f : Side → Plane)

theorem out_good (z : Output R t.A) :
    (∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) ↔ Paired z := by
  constructor
  · intro h k i
    have hi := tpi_ne_zero.mp (h k) i
    change wire t.A ℂ (z k i) ≠ 0 at hi
    simpa [wire] using hi
  · intro h k
    apply tpi_ne_zero.mpr
    intro i
    change wire t.A ℂ (z k i) ≠ 0
    simpa [wire] using h k i

theorem at_signal (p : Line R) (j : Fin (p.len + 1)) :
    (t.protocol R o f).At (t.track o p j) (fun x => x.2.2 p j) :=
  fun _ _ h => h.2.2 p j rfl

theorem at_up (c : Cell R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (up c l))
      (fun x => l.read (x.1.1 c)) := by
  rw [site_up]
  intro _ _ h
  have he := h.1.1 c _ rfl
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl

theorem at_down (d : Down R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (down d l))
      (fun x => l.read (x.2.1 d)) := by
  intro _ _ h
  have he := h.2.1 d
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl

theorem pays_match (p : Line R) (i : Fin p.len) (b : Bool) :
    Pays (t.protocol R o f) (fun x => Match x.1.1 x.2 p i b) 0 := by
  apply Pays.site (t.track o p (Line.endpoint i b))
  intro x y h
  have hs := t.at_signal o f p _ x y h
  rw [track, p.step] at h
  have hu := t.at_up o f _ _ x y h
  rw [edge] at h
  have hd := t.at_down o f _ _ x y h
  simp only [Match, hs, hu, hd]

theorem pays_down (d : Down R) :
    Pays (t.protocol R o f) (fun x => Diagonal (x.2.1 d)) ((R : ℝ)⁻¹ * t.cost) := by
  have h : Pays (t.downLayout o d) Diagonal ((R : ℝ)⁻¹ * t.cost) := by
    rw [cost, ← mul_assoc, ← t.perim_down o d]
    unfold Pays downLayout
    apply (tp_triple _ _ _ t.A).congr
    intro x
    unfold triple ind
    by_cases hx : Diagonal x
    · exact (ite_eq_left hx).trans (ite_eq_left hx).symm
    · exact (ite_eq_right hx).trans (ite_eq_right hx).symm
  exact h.pull fun _ _ _ he => he.2.1 d

def connector (p : Line R) : ℝ :=
  dist (-f p.side) (t.track o p 0) + dist (f p.side) (t.track o p p.len)

theorem pays_connect (p : Line R) :
    Pays (t.protocol R o f) (fun x =>
      (x.1.2 p.1 p.2).1 = x.2.2 p 0 ∧
      (x.1.2 p.1 p.2).2 = x.2.2 p (Fin.last _)) (t.connector o f p * bits t.A) := by
  rw [connector, add_mul]
  apply Pays.both
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).1 rfl) (t.at_signal o f p 0)
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).2 rfl) (t.at_signal o f p (Fin.last _))

/- Auxiliary triangle budget, including halo. -/
def auxCost (R : ℕ) : ℝ := ((R : ℝ) + 1)^2 * ((R : ℝ)⁻¹ * t.cost)

theorem pays_all_down :
    Pays (t.protocol R o f) (fun x => ∀ d, Diagonal (x.2.1 d)) (t.auxCost R) := by
  classical
  refine (Pays.all (t.pays_down o f)).mono ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, auxCost]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) t.cost_nn)
  have hd : Fintype.card (Down R) ≤ Fintype.card (Cell (R + 1)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simp only [Cell, Fintype.card_prod, Fintype.card_fin] at hd
  rw [sq]
  exact_mod_cast hd

def totalCost (R : ℕ) (o : Plane) (f : Side → Plane) : ℝ :=
  t.auxCost R + ∑ p : Line R, t.connector o f p * bits t.A

theorem pays_protocol [NeZero R] :
    Pays (t.protocol R o f) (fun x => Valid x.1.1 x.1.2 x.2) (t.totalCost R o f) := by
  rw [totalCost, ← zero_add (t.auxCost R + _)]
  apply Pays.both
  · apply Pays.both_zero
    · apply Pays.site
      exact (t.at_up o f (R := R) origin .a).then_apply (· = 0)
    · exact Pays.all_zero fun p => Pays.all_zero fun i =>
        Pays.all_zero fun b => t.pays_match o f p i b
  · exact (t.pays_all_down o f).both (Pays.all (t.pays_connect o f))

theorem extract [NeZero R] {δ : ℝ}
    (hc : t.totalCost R o f ≤ ((t.wires f).cost - t.cost + δ) * R) :
    t.Extract (t.wires f) δ (t.place (R := R) o) (Fin R) := by
  unfold Extract
  rw [Fintype.card_fin]
  refine CanRoute.mono ?_ hc
  change CanRoute (t.inLayout R o) (fun x => ∀ c, t.tensor (x c) ≠ 0)
    (fun x y => ∀ c, t.tensor ((x - y) c) ≠ 0)
    (t.outLayout R f) (fun z => ∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) _
  simp only [in_good, out_good]
  refine CanRoute.additive (N := t.auxLayout R o)
    (fun x => Valid x.1.1 x.1.2 x.2) (t.pays_protocol o f)
    (fun _ _ => Valid.sub)
    (fun _ _ _ hx h => h.sound hx)
    (fun _ => Valid.complete)
    (fun _ _ hx h => h.ker hx)
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ => id)

/- ## The wire length estimate -/

/- With endpoints far away in direction ±d, the connectors
save the length traversed along d up to an arbitrarily small
error, uniformly on bounded patches. -/
theorem extend_far (d : Plane) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Plane, ∀ (x y : Plane) (s : ℝ),
      ‖x‖ ≤ B → ‖y‖ ≤ B → y - x = s • d →
      dist (-p) x + dist p y ≤ dist (-p) p - s * ‖d‖ + ε := by
  obtain ⟨M, hM, hB⟩ : ∃ M : ℝ, 0 < M ∧ B^2 ≤ M * ε :=
    ⟨_, show 0 < B^2 / ε + 1 by positivity, (div_le_iff₀ hε).mp (by linarith)⟩
  obtain ⟨p, hp, hpd⟩ : ∃ p : Plane, ‖p‖ = M ∧ inner ℝ p d = M * ‖d‖ := by
    by_cases hd : d = 0
    · simpa [hd] using exists_norm_eq Plane hM.le
    refine ⟨(M / ‖d‖) • d, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
  refine ⟨p, ?_⟩
  intro x y s hx hy he
  have len : dist (-p) p = 2 * M := by
    rw [dist_comm, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hp]
    norm_num
  have proj : inner ℝ p y - inner ℝ p x = s * (M * ‖d‖) := by
    rw [← inner_sub_right, he, real_inner_smul_right, hpd]
  rw [len, dist_comm (-p) x, dist_eq_norm, dist_eq_norm, sub_neg_eq_add, add_comm x p]
  apply le_of_mul_le_mul_left _ hM
  have add := norm_add_sq_real p x
  have sub := norm_sub_sq_real p y
  rw [hp] at add sub
  linarith only [add, sub, proj, hB,
    pow_le_pow_left₀ (norm_nonneg _) hx 2,
    pow_le_pow_left₀ (norm_nonneg _) hy 2,
    sq_nonneg (M - ‖p + x‖), sq_nonneg (M - ‖p - y‖)]

private theorem sum_tag (g : Tag → ℝ) :
    ∑ i, g i = g .h + g .v + g .upper + g .lower := by
  rw [show (Finset.univ : Finset Tag) = {.h, .v, .upper, .lower} by
    ext i; cases i <;> simp]
  simp [add_assoc]

def run (p : Line R) : ℝ :=
  ((R : ℝ)⁻¹ * p.len) * ‖t.dir p.side‖

theorem sum_run (k : Fin R) :
    ∑ i, t.run (k, i) = 2 * perim3 t.x t.y t.z := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt k.isLt
  rw [sum_tag, perim]
  simp only [run, Line.len, Line.side, Tag.side, dir]
  rw [Nat.cast_sub k.isLt.le]
  field_simp
  ring

def length (f : Side → Plane) (i : Tag) : ℝ :=
  dist (-f i.side) (f i.side)

theorem connector_budget {ε : ℝ}
    (h : ∀ p : Line R, t.connector o f p ≤ length f p.2 - t.run p + ε) :
    ∑ p : Line R, t.connector o f p * bits t.A ≤
      ((t.wires f).cost - 2 * t.cost + 4 * ε * bits t.A) * R := by
  have he : ∑ _ : Tag, ε = 4 * ε := by rw [sum_tag]; ring
  have hw : (∑ i, length f i) * bits t.A = (t.wires f).cost := by
    rw [Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type, mul_comm _ (R : ℝ)]
  conv_rhs =>
    rw [← Fintype.card_fin R, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  apply (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h (k, i)) (bits_nonneg _)).trans
  dsimp only
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_run, he, ← hw, cost]
  exact le_of_eq (by ring)

/- ## Finishing -/

open Filter

theorem aux_budget {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, t.auxCost R ≤ (t.cost + δ) * R := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * t.cost / δ)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 1] with R hR h1
  have h : 3 * t.cost ≤ R * δ := (div_le_iff₀ hδ).mp
    (hk.le.trans (by exact_mod_cast hR))
  have h1' : 1 ≤ (R : ℝ) := by exact_mod_cast h1
  have hpos : 0 < (R : ℝ) := zero_lt_one.trans_le h1'
  rw [auxCost]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hpos.le,
    mul_le_mul_of_nonneg_right h1' t.cost_nn]

theorem hasGrid : t.HasGrid := by
  intro δ hδ C _
  let ε := (δ / 2) / (4 * bits t.A + 1)
  have hn := bits_nonneg t.A
  have hε : 0 < ε := by unfold ε; positivity
  have he : 4 * ε * bits t.A ≤ δ / 2 := by
    have e : ε * (4 * bits t.A + 1) = δ / 2 := div_mul_cancel₀ _ (by positivity)
    linarith only [e, hε]
  choose f hf using fun s => extend_far (t.dir s) (t.bound C) hε
  refine ⟨t.wires f, ?_⟩
  filter_upwards [t.aux_budget (half_pos hδ), eventually_gt_atTop 0] with R haux hR
  intro o ho
  have : NeZero R := ⟨hR.ne'⟩
  apply extract
  have hconn (p : Line R) : t.connector o f p ≤ length f p.2 - t.run p + ε :=
    hf p.side _ _ _
      (t.track_le o ho hR p (Nat.zero_le _))
      (t.track_le o ho hR p le_rfl)
      (t.displacement o p p.len)
  apply (add_le_add haux (t.connector_budget o f hconn)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)

end Robust.Label

open Robust

/- Amplification with separation in each support coset. -/
theorem Robust.Book.amplifies (b : Book) :
    Amplifies b.layout b.tensor b.Similar b.cost :=
  b.amplifies_of_hasGrid Label.hasGrid

theorem hasAmplifiers : HasAmplifiers :=
  Book.sufficient Book.amplifies

/- The robust label obstruction follows from the block wire obstruction. -/
theorem RobustPrice.assemblyStep [BlockObstruction] : RobustPrice := by
  exact Robust.robustPrice hasAmplifiers IsTarget.tp

end OAI.NumberTheory.Transcendence.Tensor

end
end

end
