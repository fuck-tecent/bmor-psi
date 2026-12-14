import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Expect
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.SchanuelCAT
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.SchanuelTensorPrice
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PeriodRelationsScoreBasic

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/Transcendence/Schanuel/Cube/Geodesic.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

open Tensor Tensor.WireGeometry TensorPrice Set Filter Topology
open scoped Classical unitInterval

variable {K S T : Type} [Field K]

/- A subset of the laws for a fixed field. -/
class Geometry (K : Type) [Field K] : Prop where
  wirelaws {S : Type} (p : Price K S) : WireLaws p.d
  compact {S : Type} (D : S → S → ℝ) :
    IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b}
  stretch {S T : Type} [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)

lemma geometry [Laws] (e : K →+* ℂ) : Geometry K where
  wirelaws := Laws.wirelaws e
  compact := Laws.compact
  stretch := Laws.stretch

lemma pull_id (p : Price K S) : p.pull id = p := by
  refine Price.ext fun x => ?_; rw [Price.pull_apply, Obj.map_id]

lemma dist_pull (p : Price K T) (f : S → T) :
    (p.pull f).d = Distance.pull p.d f :=
  funext fun a => funext fun b => Price.d_pull _ _ a b

lemma lift_obj {A : Type} [Nonempty A] (x : Obj K S) (e : A → S)
    (h : x.supp ⊆ range e) : ∃ y : Obj K A, Obj.map e y = x := by
  use Obj.map (Function.invFun e) x
  rw [Obj.map_map, Obj.map_congr (f := e ∘ Function.invFun e) (g := id)
      (fun _ hi => Function.invFun_eq (h hi)), Obj.map_id]

lemma finite_source [Nonempty S] (x : Obj K S) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (e : A → S) (y : Obj K A), Obj.map e y = x := by
  let a := Classical.arbitrary S
  let s := insert a x.supp
  have : Nonempty s := ⟨⟨a, mem_insert ..⟩⟩
  exact ⟨s, x.finite_supp.insert _, this, Subtype.val,
    lift_obj x _ (fun _ hi => ⟨⟨_, Or.inr hi⟩, rfl⟩)⟩

variable [Geometry K]

/- The distance matrix depends properly on price, even on infinite site sets. -/
theorem proper [Nonempty S] : IsProperMap (Price.d : Price K S → Distance S) := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr
    ⟨continuous_pi fun _ => continuous_pi fun _ => Price.continuous_d .., ?_⟩
  intro F d hd
  have lim (x : Obj K S) : ∃ r, Tendsto (fun p : Price K S => p x) F (𝓝 r) := by
    obtain ⟨A, _, _, e, y, rfl⟩ := finite_source x
    let P (p : Price K S) := p.pull e
    have bound : ∀ᶠ p in F, ∀ a b, (P p).d a b ≤ d (e a) (e b) + 1 := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      unfold P; simp only [Price.d_pull]
      exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd (e a)) (e b) (ge_mem_nhds (lt_add_one _))
    obtain ⟨q, _, h⟩ := (Geometry.compact (K := K) fun a b => d (e a) (e b) + 1)
      |>.ultrafilter_le_nhds (F.map P) (le_principal_iff.mpr bound)
    exact ⟨_, ((Price.continuous_eval y).tendsto q).comp (show Tendsto P F (𝓝 q) from h)⟩
  choose p hp using lim
  exact ⟨⟨p, Price.closed.mem_of_tendsto (tendsto_pi_nhds.mpr hp) (Eventually.of_forall Price.spec)⟩,
    tendsto_id'.mp (tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr hp))⟩

/- Stretch, with incidence conclusion. -/
theorem stretch [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      (∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)) ∧
      ∀ z, Between q.d (i (f z)) (i (g z)) z t := by
  obtain ⟨q, eq, h⟩ := Geometry.stretch p i f g hf hg t ht
  refine ⟨q, eq, h, fun z => ?_⟩
  have d (x y) : q.d x y ≤ (1-t)*p.d (f x) (f y) + t*p.d (g x) (g y) := by
    rw [← Price.d_pull, ← Price.d_pull]
    exact h _
  have a := d (i (f z)) z
  have b := d z (i (g z))
  have e : q.d (i (f z)) (i (g z)) = p.d (f z) (g z) := by rw [← Price.d_pull, eq]
  rw [hf, hg, (Geometry.wirelaws p).self] at a b
  have c := (Geometry.wirelaws q).triangle (i (f z)) z (i (g z))
  unfold Between
  rw [e] at c ⊢
  constructor <;> linarith only [a, b, c]

theorem addSite [Finite S] [Nonempty S] (p : Price K S) (a b : S)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ q : Price K (Option S), q.pull some = p ∧ Between q.d (some a) (some b) none t :=
  let ⟨q, e, _, h⟩ := stretch p some (·.getD a) (·.getD b) (fun _ => rfl) (fun _ => rfl) ht
  ⟨q, e, h none⟩

def family (K : Type) [Field K] [Geometry K] : Family where
  good {S} _ _ d := ∃ p : Price K S, p.d = d
  closed _ _ _ := proper.isClosed_range
  pull := by
    rintro _ _ _ _ _ _ _ ⟨p, rfl⟩ f; exact ⟨_, dist_pull p f⟩
  smul := by
    rintro _ _ _ _ ⟨p, rfl⟩ s hs; exact ⟨p.scale s hs.le, rfl⟩
  insert := by
    rintro _ _ _ _ ⟨p, rfl⟩ a b t ht
    obtain ⟨q, e, h⟩ := addSite p a b ht
    exact ⟨q.d, ⟨q, rfl⟩, by rw [← dist_pull, e], h⟩
  laws := by
    rintro _ _ _ _ ⟨p, rfl⟩; exact Geometry.wirelaws p

theorem plane [Finite S] [Nonempty S] (p : Price K S) (h : NonTree p.d) :
    ∃ q : Price K Plane, q.d = dist := by
  let := Fintype.ofFinite S
  let A := Finset Plane
  let site (s : A) : Option s → Plane := fun x => x.elim 0 Subtype.val
  let f (s : A) (x : Plane) : Option s := if hx : x ∈ s then some ⟨x, hx⟩ else none
  let d (s : A) (x y : Plane) := dist (site s (f s x)) (site s (f s y))
  have lim : Tendsto d atTop (𝓝 dist) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y =>
      tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_finset_mem_atTop x, eventually_finset_mem_atTop y]
      with s (hx : x ∈ s) (hy : y ∈ s)
    simp [d, f, site, hx, hy]
  apply proper.isClosed_range.mem_of_tendsto lim
  refine Eventually.of_forall fun s => ?_
  obtain ⟨q, e⟩ := (family K).plane ⟨p, rfl⟩ h (site s)
  exact ⟨q.pull (f s), by rw [dist_pull, e]; rfl⟩

lemma space_of_segments [MetricSpace S] (p : Price K S) (e : p.d = dist)
    (h : ∀ (a b : S) (t : I), ∃ c, Between dist a b c t) : CAT.Space S where
  segment a b t := by
    obtain ⟨c, hc⟩ := h a b t
    refine ⟨c, fun z => ?_⟩
    let f : Fin 4 → S := ![a, b, c, z]
    have g : (family K).good (fun i j => dist (f i) (f j)) :=
      ⟨p.pull f, by rw [dist_pull, e]; rfl⟩
    rw [dist_comm z c, dist_comm z a, dist_comm z b,
      mul_comm (1 - (t : ℝ)) (t : ℝ)]
    exact (family K).cat (x := 0) (y := 1) (o := 2) g t.2 hc 3

/- ### Compactness construction of geodesic hulls
Variation of the construction in WireGeometry.Realize, keeping prices. -/

inductive Term (S : Type)
| leaf (s : S)
| join (a b : Term S) (t : I)

open Term

def Term.height : Term S → ℕ
  | .leaf _ => 0
  | .join a b _ => max a.height b.height + 1

def request (K : Type) [Field K] : Term S → Set (Price K (Term S))
  | .leaf _ => univ
  | .join a b t => {q | Between q.d a b (join a b t) t}

omit [Geometry K] in
lemma closed_request (v : Term S) : IsClosed (request K v) := by
  cases v with
  | leaf => exact isClosed_univ
  | join a b t =>
    exact (isClosed_eq (Price.continuous_d ..)
        (continuous_const.mul (Price.continuous_d ..))).inter
      (isClosed_eq (Price.continuous_d ..) (continuous_const.mul (Price.continuous_d ..)))

private lemma extension [Finite S] [Nonempty S] (p : Price K S) (a b : S) (t : I)
    {M : ℝ} (hd : ∀ x y, p.d x y ≤ M) :
    ∃ q : Price K (Option S), (∀ x y, q.d x y ≤ M) ∧
      q.pull some = p ∧ Between q.d (some a) (some b) none t := by
  let f (x : Option S) := x.getD a
  let g (x : Option S) := x.getD b
  obtain ⟨q, eq, h, h'⟩ := stretch p some f g (fun _ => rfl) (fun _ => rfl) t.2
  refine ⟨q, fun x y => ?_, eq, h' none⟩
  calc
    _ ≤ (1-(t:ℝ)) * (p.pull f).d x y + t * (p.pull g).d x y := h _
    _ ≤ (1-(t:ℝ)) * M + t * M := by
      rw [Price.d_pull, Price.d_pull]
      exact add_le_add (mul_le_mul_of_nonneg_left (hd ..) (sub_nonneg.mpr t.2.2))
        (mul_le_mul_of_nonneg_left (hd ..) t.2.1)
    _ = M := by ring

private lemma finiteRequests [Finite S] [Nonempty S] (p : Price K S) {M : ℝ}
    (hd : ∀ x y, p.d x y ≤ M) (s : Finset (Term S)) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (q : Price K A) (f : Term S → A),
      (∀ x y, q.d x y ≤ M) ∧ q.pull (f ∘ leaf) = p ∧
      ∀ v ∈ s, q.pull f ∈ request K v := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · let f : Term S → S
        | .leaf i => i
        | _ => Classical.arbitrary S
      exact ⟨S, inferInstance, inferInstance, p, f, hd, pull_id p, by simp⟩
    obtain ⟨v, hv, hmax⟩ := s.exists_max_image Term.height hne
    obtain ⟨A, _, _, q, f, hq, he, req⟩ := ih _ (Finset.erase_ssubset hv)
    cases v with
    | leaf i =>
      refine ⟨A, inferInstance, inferInstance, q, f, hq, he, fun w hw => ?_⟩
      rcases eq_or_ne w (leaf i) with rfl|ne
      · trivial
      · exact req _ (Finset.mem_erase.mpr ⟨ne, hw⟩)
    | join a b t =>
      let v := join a b t
      obtain ⟨q', hq', e, bet⟩ := extension q (f a) (f b) t hq
      let g (u : Term S) := if u = v then none else some (f u)
      refine ⟨Option A, inferInstance, inferInstance, q', g, hq', ?_, ?_⟩
      · rw [show g ∘ leaf = some ∘ (f ∘ leaf) by ext; simp [g, v], Price.pull_comp, e, he]
      intro w hw
      cases w with
      | leaf => trivial
      | join x y z =>
        have lt : max x.height y.height + 1 ≤ v.height := hmax _ hw
        have hx : x ≠ v := ne_of_apply_ne Term.height (by omega)
        have hy : y ≠ v := ne_of_apply_ne Term.height (by omega)
        change Between (q'.pull g).d x y (join x y z) z
        simp only [Between, Price.d_pull, g, ite_eq_right hx, ite_eq_right hy]
        split
        · rename_i hh
          obtain ⟨rfl, rfl, rfl⟩ := Term.join.inj hh
          exact bet
        · rename_i hh
          have r : Between (q.pull f).d x y (join x y z) z :=
            req _ (Finset.mem_erase.mpr ⟨hh, hw⟩)
          simpa only [← e, Between, Price.d_pull] using r

lemma terms [Finite S] [Nonempty S] (p : Price K S) :
    ∃ q : Price K (Term S), q.pull leaf = p ∧ ∀ v, q ∈ request K v := by
  obtain ⟨M, hM⟩ := (finite_range (Function.uncurry p.d)).bddAbove
  have cmp := (Geometry.compact (fun _ _ => M)).inter_right
    (isClosed_eq (Price.continuous_pull Term.leaf) (continuous_const (y := p)))
  obtain ⟨r, ⟨-, hr⟩, h⟩ := cmp.inter_iInter_nonempty (request K) closed_request fun s => by
    obtain ⟨A, _, _, q, f, hq, he, req⟩ := finiteRequests p
      (fun x y => hM (mem_range_self (x, y))) s
    rw [Price.pull_comp] at he
    exact ⟨_, ⟨fun x y => (q.d_pull f x y).le.trans (hq ..), he⟩, mem_iInter₂.mpr req⟩
  exact ⟨r, hr, mem_iInter.mp h⟩

variable [Laws]

omit [Geometry K] in
private lemma pull_le (p : Price K T) (f g : S → T) (h : ∀ i, p.d (f i) (g i) = 0)
    (x : Obj K S) : p.pull f x ≤ p.pull g x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  simpa [h] using Laws.move p r (r.lay.finite_supp.toFinset) (by simp) f g

lemma pull_eq (p : Price K T) (f g : S → T) (h : ∀ i, p.d (f i) (g i) = 0) :
    p.pull f = p.pull g :=
  Price.ext fun x => (pull_le p f g h x).antisymm (pull_le _ _ _
    (fun i => ((Geometry.wirelaws p).comm ..).trans (h i)) _)

/- Geodesic hull for a finite price. No completeness asserted. -/
theorem realize [Finite S] [Nonempty S] (p : Price K S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT.Space X)
      (p' : Price K X) (f : S → X), p'.d = dist ∧ p'.pull f = p := by
  obtain ⟨q, he, req⟩ := terms p
  let := (Geometry.wirelaws q).space
  let X := SeparationQuotient (Term S)
  let π : Term S → X := SeparationQuotient.mk
  choose g hg using (show Function.Surjective π from SeparationQuotient.surjective_mk)
  have iso (x y) : q.d x y = dist (π x) (π y) := rfl
  have e : (q.pull g).d = dist := by
    funext x y
    rw [Price.d_pull, iso, hg, hg]
  have sp : CAT.Space X := space_of_segments _ e fun x y t => by
    rw [← hg x, ← hg y]
    refine ⟨π (join (g x) (g y) t), req (join (g x) (g y) t)⟩
  refine ⟨X, inferInstance, sp, q.pull g, π ∘ leaf, e, ?_⟩
  rw [← Price.pull_comp, ← he]
  apply pull_eq
  intro i; rw [iso, Function.comp_apply, hg]; exact dist_self _

/- ### Joint convexity of price -/

private lemma joint_finite [Finite S] [Finite T] [Nonempty T]
    (p : Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  obtain ⟨q, rfl, h, h'⟩ := stretch p Sum.inl (Sum.elim id a) (Sum.elim id b)
    (fun _ => rfl) (fun _ => rfl) ht
  have laws := Geometry.wirelaws q
  have eq : q.pull (Sum.inl ∘ c) = q.pull Sum.inr := by
    apply pull_eq
    intro i
    have bet : Between q.d (.inl (a i)) (.inl (b i)) (.inl (c i)) t := by
      simpa only [Between, Price.d_pull] using hb i
    have bet' : Between q.d (.inl (a i)) (.inl (b i)) (.inr i) t := h' (.inr i)
    exact le_antisymm
      ((laws.convex _ _ _ _ _ _ _ ht bet bet').trans (by simp [laws.self]))
      (q.d_nonneg ..)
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
  obtain ⟨A, _, _, e, y, rfl⟩ := finite_source x
  let f := Sum.elim (a ∘ e) (Sum.elim (b ∘ e) (c ∘ e))
  have h := joint_finite (p.pull f) Sum.inl (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
    ht (fun i => by simp only [Between, Price.d_pull]; exact hb (e i)) y
  simp only [Price.pull_apply, Obj.map_map] at h ⊢
  exact h

theorem chord [MetricSpace T] [CAT.Space T] (p : Price K T) (e : p.d = dist)
    (a b : S → T) (t : I) (x : Obj K S) :
    p.pull (fun i => CAT.chord (a i) (b i) t) x ≤
      (1-(t:ℝ))*p.pull a x + t*p.pull b x := by
  refine joint p a b _ t.2 (fun i => ?_) x
  rw [e]
  exact ⟨(dist_comm ..).trans (CAT.dist_chord_left ..), CAT.dist_chord_right ..⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

end
end

end

/- OAI/NumberTheory/Transcendence/Schanuel/Cube/Basic.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor
open TensorPrice
open Filter Topology
open scoped Classical BigOperators

variable {K S : Type} [Field K]

/- Coarse data for amplification. Boundary sites mapped to the plane,
and a neighborhood for prices on them; β the reference scaffold
expense and C a budget for scaffold size. -/
structure Outline (H : Price K Plane) where
  B : Type
  [fintype : Fintype B]
  [nonempty : Nonempty B]
  b : B → Plane
  unit : ∃ i j, dist (b i) (b j) = 1
  U : Set (Price K B)
  nhds : U ∈ 𝓝 (H.pull b)
  β : ℝ
  nonneg : 0 ≤ β
  C : ℕ

instance instOutlineFintype :
    {K : Type} → [inst : Field K] → {H : Price K Plane} → (self : Outline H) → Fintype self.B :=
  @Outline.fintype

instance instOutlineNonempty :
    ∀ {K : Type} [inst : Field K] {H : Price K Plane} (self : Outline H), Nonempty self.B :=
  @Outline.nonempty

/- The fine device. For a boundary B. Some hidden sites, tiles placed on
hidden sites and a scaffold tensor. -/
structure Device (K S B : Type) [Field K] where
  N : ℕ
  J : ℕ
  Npos : 0 < N
  Jpos : 0 < J
  Tile : Type
  [tiles : Fintype Tile]
  card : Fintype.card Tile = N*J
  X : Type
  [hidden : Fintype X]
  tile : Tile → S → X
  scaffold : Raw K (B ⊕ X)
  live : scaffold.obj ≠ 0
  indicator : ∀ x, scaffold.val x = 0 ∨ scaffold.val x = 1

instance instDeviceTiles :
    {K S B : Type} → [inst : Field K] → (self : Device K S B) → Fintype self.Tile :=
  @Device.tiles

instance instDeviceHidden :
    {K S B : Type} → [inst : Field K] → (self : Device K S B) → Fintype self.X :=
  @Device.hidden

def Device.place {B : Type} (d : Device K S B) (i : d.Tile) :
    Obj K S →*₀ Obj K (B ⊕ d.X) :=
  Obj.map (Sum.inr ∘ d.tile i)

/- Behavior contracts:
* Sparse scaffold.
* Lower price over T (plus scaffold) on all extensions;
* Matching (up to small costs) upper price over a finite menu L on
  some extension; even with extra boundary sites and reindexing B.
  The error allowances are local, per-tile, and their average is at most 1.
* Rough upper price away from U. -/
structure Good {H : Price K Plane} (w : Outline H) (s : S → Plane) (T : Obj K S)
    (L : Finset (Obj K S)) (d : Device K S w.B) : Prop where
  sparse : (Function.support d.scaffold.val).ncard ≤ 2 ^ (w.C * d.J)
  lower (q : Price K (w.B ⊕ d.X)) : q.pull Sum.inl ∈ w.U →
    d.J * (w.β + H.pull s T - 1) ≤
      q d.scaffold.obj + ∑ i, q (d.place i T)
  upper {B' : Type} [Finite B'] (f : w.B → B') (p : Price K B') : p.pull f ∈ w.U →
    ∃ q' : Price K (B' ⊕ d.X), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ d.J * (w.β + 1) ∧
      ∃ e : d.Tile → ℝ, (∀ i, 0 ≤ e i) ∧ (∑ i, e i) ≤ (d.N:ℝ)*d.J ∧
        ∀ i, ∀ W ∈ L, d.N * q (d.place i W) ≤ H.pull s W + e i
  rough {B' : Type} (f : w.B → B') (p : Price K B') :
    ∃ q' : Price K (B' ⊕ d.X), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ (w.C:ℝ)*d.J*p.width f ∧
        ∀ i W, q (d.place i W) = 0

/- Square-style amplification ability for a price on the plane.
For any testing placement, object and menu, obtain a boundary
then arbitrarily fine good devices. -/
def Square (H : Price K Plane) : Prop :=
  ∀ {S : Type} [Finite S] [Nonempty S] (s : S → Plane)
    (T : Obj K S) (L : Finset (Obj K S)),
    ∃ w : Outline H, ∀ t : ℕ, ∃ d : Device K S w.B, t ≤ d.N ∧ Good w s T L d

def Amplification : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ),
    ∃ H : Price K Plane, H.d = dist ∧ Square H ∧
      ∃ v : Flat.Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧
        ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → K),
          v.ρ L (σ ∘ T) = H.ρ (Raw.of L T).obj

end OAI.NumberTheory.Transcendence.Schanuel.Cube

end
end

end

/- OAI/NumberTheory/Transcendence/Schanuel/Cube/Grid.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Finset
open scoped Classical BigOperators

abbrev Vec := EuclideanSpace ℝ (Fin 2)

/- Half-open grid. -/
def grid (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ => range n

/- Closed grid. -/
def box (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) := grid ι (n+1)

/- Unit direction, with arbitrary step length. -/
def step {ι : Type} (i : ι) (k : ℕ) : ι → ℕ := fun j => if j = i then k else 0

variable {ι : Type}

@[simp] lemma step_self (i : ι) (k : ℕ) : step i k i = k := ite_eq_left rfl

lemma step_of_ne {j i : ι} (h : j ≠ i) (k : ℕ) : step i k j = 0 := ite_eq_right h

lemma step_le (i : ι) (k : ℕ) (j : ι) : step i k j ≤ k := by
  unfold step; split <;> simp

lemma step_add (i : ι) (k l : ℕ) : step i (k+l) = step i k + step i l := by
  ext j
  by_cases h : j = i <;> simp [step, h]

variable [Fintype ι] {m n : ℕ} {x y : ι → ℕ}

lemma mem_grid : x ∈ grid ι n ↔ ∀ i, x i < n := by simp [grid]

lemma mem_box : x ∈ box ι n ↔ ∀ i, x i ≤ n := by simp [box, mem_grid]

lemma zero_grid (hn : 0 < n) : (0 : ι → ℕ) ∈ grid ι n := mem_grid.mpr fun _ => hn

lemma grid_nonempty (hn : 0 < n) : (grid ι n).Nonempty := ⟨0, zero_grid hn⟩

lemma zero_box (n : ℕ) : (0 : ι → ℕ) ∈ box ι n := zero_grid n.succ_pos

lemma card_grid (ι : Type) [Fintype ι] (n : ℕ) :
    #(grid ι n) = n ^ Fintype.card ι := by simp [grid]

lemma grid_box (hx : x ∈ grid ι n) : x ∈ box ι n :=
  mem_box.mpr fun i => (mem_grid.mp hx i).le

lemma grid_unit_step (hx : x ∈ grid ι n) (i : ι) : x + step i 1 ∈ box ι n :=
  mem_box.mpr fun j => (Nat.add_le_add_left (step_le i 1 j) _).trans (mem_grid.mp hx j)

lemma box_add (hx : x ∈ box ι m) (hy : y ∈ box ι n) : x+y ∈ box ι (m+n) :=
  mem_box.mpr fun i => Nat.add_le_add (mem_box.mp hx i) (mem_box.mp hy i)

section Telescoping

open Function

lemma expect_reset (hn : 0 < n) (f : (ι → ℕ) → ℝ) (i : ι) :
    (𝔼 x ∈ grid ι n, f x) = 𝔼 x ∈ grid ι n, 𝔼 k ∈ range n, f (update x i k) := by
  symm
  let σ : (ι → ℕ) × ℕ → _ := fun ⟨x,k⟩ => (update x i k, x i)
  let t := grid ι n ×ˢ range n
  have inv : ∀ a ∈ t, σ (σ a) = a := by
    rintro ⟨x,k⟩ -
    simp [σ]
  have mem : ∀ a ∈ t, σ a ∈ t := by
    simp only [σ, t, Prod.forall, mem_product, mem_grid, mem_range]
    rintro x k ⟨hx,hk⟩
    refine ⟨fun j => ?_, hx _⟩
    by_cases h : j = i
    · simpa [h]
    rw [update_of_ne h]; exact hx j
  rw [← expect_product']
  refine (expect_nbij' (g := fun p => f p.1) σ σ mem mem inv inv (fun _ _ => rfl)).trans ?_
  simp [t, expect_product, expect_const (nonempty_range_iff.mpr hn.ne')]

lemma expect_derivative_bound (hm : 0 < m) (hn : n ≤ 2*m) (i : ι)
    {f : (ι → ℕ) → ℝ} {C : ℝ} (hf : ∀ x ∈ box ι m, |f x| ≤ C) :
    |𝔼 x ∈ grid ι m, (n:ℝ) * (f x - f (x + step i 1))| ≤ 4*C := by
  have hc := (abs_nonneg _).trans (hf 0 (zero_box _))
  rw [expect_reset hm _ i]
  refine (abs_expect_le ..).trans (expect_le (grid_nonempty hm) fun x hx => ?_)
  have e (k : ℕ) : update x i k + step i 1 = update x i (k+1) := by
    ext j
    by_cases h : j = i
    · simp [h]
    simp [update_of_ne h, step_of_ne h]
  rw [← mul_expect, expect_eq_sum_div_card, card_range]
  simp_rw [e]
  rw [sum_range_sub' (fun k => f (update x i k))]
  have hx' (k : ℕ) (hk : k ≤ m) : update x i k ∈ box ι m := by
    apply mem_box.mpr
    intro j
    by_cases h : j = i
    · simpa [h]
    rw [update_of_ne h]
    exact (mem_grid.mp hx _).le
  rw [← mul_div_assoc, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2*m : ℝ) * (C+C) :=
      mul_le_mul (by exact_mod_cast hn)
        ((abs_sub ..).trans (add_le_add (hf _ (hx' _ (by omega))) (hf _ (hx' _ le_rfl))))
        (by positivity) (by positivity)
    _ = _ := by ring

end Telescoping

section Positions

variable (v : ι → Vec)

/- Position for a grid with `n` steps per axis. -/
def pos (n : ℕ) (x : ι → ℕ) : Vec := ∑ i, ((x i : ℝ) / n) • v i

def extent : ℝ := ∑ i, ‖v i‖

lemma extent_nonneg : 0 ≤ extent v := sum_nonneg fun _ _ => norm_nonneg _

lemma norm_le_extent (i : ι) : ‖v i‖ ≤ extent v :=
  single_le_sum (f := fun i => ‖v i‖) (fun _ _ => norm_nonneg _) (mem_univ _)

lemma pos_add (n : ℕ) (x y : ι → ℕ) : pos v n (x+y) = pos v n x + pos v n y := by
  simp [pos, add_div, add_smul, sum_add_distrib]

lemma pos_step (n : ℕ) (i : ι) (k : ℕ) :
    pos v n (step i k) = ((k:ℝ)/n) • v i := by
  unfold pos
  rw [sum_eq_single i]
  · rw [step_self]
  · intro j _ h
    simp [step_of_ne h]
  · simp

lemma dist_pos_step (n : ℕ) (x : ι → ℕ) (i : ι) (k : ℕ) :
    dist (pos v n x) (pos v n (x + step i k)) = ((k:ℝ)/n) * ‖v i‖ := by
  rw [dist_comm, pos_add, dist_eq_norm, add_sub_cancel_left, pos_step,
    norm_smul, Real.norm_of_nonneg (by positivity)]

lemma norm_pos (hx : x ∈ box ι m) (n : ℕ) :
    ‖pos v n x‖ ≤ ((m : ℝ)/n) * extent v := by
  refine (norm_sum_le ..).trans ?_
  rw [extent, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact mem_box.mp hx i

lemma norm_pos_self (hn : 0 < n) (hx : x ∈ box ι n) : ‖pos v n x‖ ≤ extent v := by
  simpa [show (n:ℝ) ≠ 0 by positivity] using norm_pos v hx n

lemma dist_pos_add (x : ι → ℕ) (hy : y ∈ box ι m) (n : ℕ) :
    dist (pos v n x) (pos v n (x+y)) ≤ ((m : ℝ)/n) * extent v := by
  rw [dist_comm, pos_add, dist_eq_norm, add_sub_cancel_left]
  exact norm_pos v hy n

end Positions

section Cells

variable {b : ℕ}

/- Cell index with bin length `b`. -/
def cell (b : ℕ) (x : ι → ℕ) : ι → ℕ := fun i => x i / b

lemma cell_box (hb : 0 < b) (hx : x ∈ box ι (n*b)) : cell b x ∈ box ι n :=
  mem_box.mpr fun i => (Nat.div_le_div_right (mem_box.mp hx i)).trans (Nat.mul_div_cancel _ hb).le

omit [Fintype ι] in
lemma cell_step (hb : 0 < b) (x : ι → ℕ) (i : ι) (l : ℕ) :
    cell b (x + step i (l*b)) = cell b x + step i l := by
  ext j
  by_cases h : j = i
  · simp [cell, h, Nat.add_mul_div_right _ _ hb]
  · simp [cell, step_of_ne h]

lemma cell_add (hb : 0 < b) (x : ι → ℕ) (hy : y ∈ box ι b) :
    ∃ z ∈ box ι 1, cell b (x+y) = cell b x + z := by
  have h (i) : cell b x i ≤ cell b (x+y) i := Nat.div_le_div_right (Nat.le_add_right ..)
  refine ⟨cell b (x+y) - cell b x, mem_box.mpr (fun i => ?_), ?_⟩
  · have : cell b (x+y) i ≤ cell b x i + 1 := by
      calc
        _ ≤ (x i + b)/b := Nat.div_le_div_right (Nat.add_le_add_left (mem_box.mp hy i) _)
        _ = _ := Nat.add_div_right _ hb
    simp only [Pi.sub_apply]; omega
  · ext i; exact (Nat.add_sub_of_le (h i)).symm

lemma cell_dist (hb : 0 < b) (v : ι → Vec) (n : ℕ) (x : ι → ℕ) :
    dist (pos v n (cell b x)) (pos v (n*b) x) ≤ (n:ℝ)⁻¹ * extent v := by
  let y : ι → ℕ := fun i => cell b x i * b
  let z : ι → ℕ := fun i => x i % b
  have py : pos v n (cell b x) = pos v (n*b) y := by
    simp [pos, y, mul_div_mul_right _ _ (show (b:ℝ) ≠ 0 by positivity)]
  have hz : z ∈ box ι b := mem_box.mpr fun _ => (Nat.mod_lt _ hb).le
  have e : y+z = x := by
    ext i
    change (x i / b) * b + _ = _
    rw [Nat.mul_comm]
    exact Nat.div_add_mod ..
  rw [py]
  have := dist_pos_add v y hz (n*b)
  rw [e, Nat.cast_mul, div_mul_eq_div_div_swap, div_self (by positivity), one_div] at this
  exact this

end Cells

/- ### Parameters for the two meshes -/

/- A dyadic length. -/
structure Batch where
  n : ℕ
  pow : ∃ k : ℕ, n = 2^k
  two_le : 2 ≤ n

variable (r b : Batch)

/- Reciprocal length. -/
def Batch.h : ℝ := (r.n:ℝ)⁻¹

/- Side in cells for the anchor grid (we allow an extra cell). -/
def Batch.side : ℕ := r.n*r.n

/- Side in steps for the tile grid. A cell has `b.n` steps per side. -/
def N : ℕ := r.side * b.n

/- Smoothing length (for the lower bound). -/
def L : ℕ := r.n * b.n

/- Trimmed side, after removing a strip to allow smoothing. -/
def core : ℕ := N r b - L r b

lemma Batch.pos : 0 < r.n := by have := r.two_le; omega

lemma Batch.pos_real : 0 < (r.n:ℝ) := Nat.cast_pos.mpr r.pos

lemma Batch.one_le : 1 ≤ (r.n:ℝ) := by exact_mod_cast r.pos

lemma Batch.hpos : 0 < r.h := inv_pos.mpr r.pos_real

lemma Batch.h_le : r.h ≤ 1 := inv_le_one_of_one_le₀ r.one_le

lemma Batch.side_pos : 0 < r.side := Nat.mul_pos r.pos r.pos

lemma Batch.inv_side : (r.side:ℝ)⁻¹ = r.h^2 := by simp [Batch.side, Batch.h, sq]

lemma Batch.n_mul_h : (r.n:ℝ) * r.h = 1 := mul_inv_cancel₀ r.pos_real.ne'

lemma N_pos : 0 < N r b := Nat.mul_pos r.side_pos b.pos

lemma L_pow : ∃ k : ℕ, L r b = 2^k := by
  obtain ⟨i, hi⟩ := r.pow
  obtain ⟨j, hj⟩ := b.pow
  exact ⟨i+j, by rw [L, hi, hj, pow_add]⟩

lemma L_pos : 0 < L r b := Nat.mul_pos r.pos b.pos

lemma n_le_N : b.n ≤ N r b := Nat.le_mul_of_pos_left _ r.side_pos

lemma twice_L_le : 2 * L r b ≤ N r b := by
  rw [L, N, Batch.side, mul_assoc]
  exact Nat.mul_le_mul_right _ r.two_le

lemma core_le : core r b ≤ N r b := Nat.sub_le ..

lemma core_twice : N r b ≤ 2*core r b := by
  have := twice_L_le r b
  unfold core
  omega

lemma core_pos : 0 < core r b := by
  have := N_pos r b
  have := core_twice r b
  omega

lemma core_L : core r b + L r b = N r b := by
  have := twice_L_le r b
  unfold core; omega

lemma L_div_N : (L r b : ℝ)/(N r b) = r.h := by
  have hn : N r b = r.n * L r b := mul_assoc ..
  rw [hn, Nat.cast_mul, div_mul_eq_div_div_swap,
    div_self (by exact_mod_cast (L_pos r b).ne'), one_div]
  rfl

lemma cell_div_N : (b.n:ℝ)/(N r b) = r.h^2 := by
  rw [N, Nat.cast_mul, div_mul_eq_div_div_swap,
    div_self b.pos_real.ne', one_div, r.inv_side]

lemma core_div_N : (core r b : ℝ)/(N r b) = 1-r.h := by
  apply eq_sub_of_add_eq
  rw [← L_div_N r b, ← add_div, ← Nat.cast_add, core_L,
    div_self (by exact_mod_cast (N_pos r b).ne')]

def Batch.of (k : ℕ) : Batch where
  n := 2^(k+1)
  pow := ⟨k+1, rfl⟩
  two_le := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (by positivity)

lemma Batch.exists_ge (k : ℕ) : ∃ b : Batch, k ≤ b.n :=
  ⟨of k, le_trans (Nat.le_succ _) (Nat.lt_two_pow_self).le⟩

open Filter Topology

lemma Batch.tendsto_h : Tendsto (fun k => (of k).h) atTop (𝓝 0) := by
  unfold h
  apply Tendsto.inv_tendsto_atTop
  exact tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f := id)
    (fun k => le_trans (Nat.le_succ _) Nat.lt_two_pow_self.le) tendsto_id)

/- ### Sites

The boundary (anchors plus remote test points) depends only on `r` and
will be fixed before `b` gets large. -/

abbrev BP (ι : Type) [Fintype ι] (n : ℕ) := ↥(box ι n)

def boxZero : BP ι n := ⟨0, zero_box _⟩

instance boxPointNonempty : Nonempty ↥(box ι n) := ⟨boxZero⟩

def clip (n : ℕ) (x : ι → ℕ) : BP ι n :=
  if h : x ∈ box ι n then ⟨x,h⟩ else boxZero

lemma val_clip (hx : x ∈ box ι n) : (clip n x).val = x := by simp [clip, hx]

@[simp] lemma clip_val (x : BP ι n) : clip n x.val = x :=
  Subtype.ext (val_clip x.property)

variable (ι)
abbrev Cell (r : Batch) := BP ι r.side
abbrev Corner := BP ι 1
abbrev Boundary (r : Batch) := BP ι (r.side+1) ⊕ Option ι
abbrev Hidden (r b : Batch) := BP ι (N r b)
abbrev Tile (r b : Batch) := ↥(grid ι (N r b))
abbrev Sites (r b : Batch) := Boundary ι r ⊕ Hidden ι r b
variable {ι}

def anchor (x : ι → ℕ) : Boundary ι r := .inl (clip _ x)

def far (i : ι) : Boundary ι r := .inr (some i)

/- Reference placement. -/
def refPos (v : ι → Vec) : Boundary ι r → Vec
  | .inl x => pos v r.side x.val
  | .inr (some i) => (r.n:ℝ) • v i
  | .inr none => EuclideanSpace.single 0 1

variable {r b}

lemma ref_anchor (v : ι → Vec) (hx : x ∈ box ι (r.side+1)) :
    refPos r v (anchor r x) = pos v r.side x := by
  simp [anchor, refPos, val_clip hx]

lemma ref_unit (r) (v : ι → Vec) :
    dist (refPos r v (anchor r 0)) (refPos r v (.inr none)) = 1 := by
  rw [ref_anchor _ (zero_box ..)]
  simp [pos, refPos]

/- Legs of the corner label. -/
def pins (c : Cell ι r) (z : Corner ι) : Boundary ι r :=
  anchor r (c.val + z.val)

lemma pins_zero (c : Cell ι r) : pins c boxZero = anchor r c.val := by
  simp [pins, boxZero]

lemma pins_mem (c : Cell ι r) (z : Corner ι) :
    c.val + z.val ∈ box ι (r.side+1) := box_add c.property z.property

lemma cell_plus (c : Cell ι r) : c.val ∈ box ι (r.side+1) :=
  mem_box.mpr fun i => Nat.le_succ_of_le (mem_box.mp c.property i)

lemma ref_pins (v : ι → Vec) (c : Cell ι r) (z : Corner ι) :
    dist (refPos r v (anchor r c.val)) (refPos r v (pins c z)) ≤ r.h^2 * extent v := by
  rw [ref_anchor _ (cell_plus c), pins, ref_anchor _ (pins_mem c z), ← r.inv_side]
  simpa only [Nat.cast_one, one_div] using dist_pos_add v c.val z.property r.side

abbrev Posts (b : Batch) (c : Cell ι r) :=
  Corner ι ⊕ {x : Hidden ι r b // cell b.n x.val = c.val}

/- Legs of a full scaffold label. -/
def span (b) (c : Cell ι r) : Posts b c → Sites ι r b
  | .inl z => .inl (pins c z)
  | .inr x => .inr x.val

/- The grid stencil. -/
def place (x : Tile ι r b) (i : ι) : Hidden ι r b :=
  ⟨x.val + step i 1, grid_unit_step x.property i⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cube

end
end

end

/- OAI/NumberTheory/Transcendence/Schanuel/Cube/Displacement.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Finset CAT
open scoped Classical BigOperators RealInnerProductSpace unitInterval

variable {ι : Type} [Fintype ι]

structure Frame (v : ι → Vec) (r b : Batch) (t : ℝ) (X : Type) [MetricSpace X] where
  m : ℕ
  m_le : m ≤ N r b
  twice : N r b ≤ 2*m
  g : (ι → ℕ) → X
  F : ι → X
  tol : r.h ≤ t
  axis : ∀ x ∈ grid ι m, ∀ i,
    (N r b : ℝ) * dist (g x) (g (x + step i 1)) ≤ ‖v i‖ + t
  geo : ∀ x ∈ box ι m, ∀ i,
    |dist (g x) (F i) - dist (pos v (N r b) x) ((r.n:ℝ) • v i)| ≤ t
  span : ∀ i j, r.h * dist (F i) (F j) ≤ dist (v i) (v j) + t

namespace Frame

variable {v : ι → Vec} {r b : Batch} {t : ℝ} {X : Type} [MetricSpace X]
variable (D : Frame v r b t X) {x : ι → ℕ} (i j : ι)

include D in
lemma tol_pos : 0 < t := r.hpos.trans_le D.tol

lemma m_pos : 0 < D.m := by
  have := D.twice
  have := N_pos r b
  omega

def reach (v : ι → Vec) (i : ι) (t : ℝ) : ℝ :=
  ‖v i‖ + t * extent v + t*t

def err (v : ι → Vec) (i : ι) (t : ℝ) : ℝ :=
  t * (reach v i t + reach v i t) + t * (extent v)^2

def pot (i : ι) (x : ι → ℕ) : ℝ :=
  r.h * dist (D.g x) (D.F i) ^ 2

-- Include a constant to absorb the large offset.
def trend (v : ι → Vec) (r b : Batch) (i : ι) (x : ι → ℕ) : ℝ :=
  r.h * ‖(r.n:ℝ) • v i‖^2 - 2*⟪pos v (N r b) x, v i⟫

lemma reach_and_pot (hx : x ∈ box ι D.m) :
    r.h * dist (D.g x) (D.F i) ≤ reach v i t ∧
    |D.pot i x - trend v r b i x| ≤ err v i t := by
  let u := pos v (N r b) x
  let a := dist u ((r.n:ℝ) • v i)
  let d := dist (D.g x) (D.F i)
  have ha : 0 ≤ a := dist_nonneg
  have hd : 0 ≤ d := dist_nonneg
  have ht := D.tol_pos
  have hr := r.hpos
  have diff : |d - a| ≤ t := D.geo _ hx i
  have hu : ‖u‖ ≤ extent v :=
    norm_pos_self v (N_pos ..) (mem_box.mpr fun k => (mem_box.mp hx k).trans D.m_le)
  have ha' : r.h*a ≤ ‖v i‖ + t * extent v := by
    have h : a ≤ ‖u‖ + r.n * ‖v i‖ := by
      rw [← Real.norm_of_nonneg (show 0 ≤ (r.n:ℝ) from r.pos_real.le), ← norm_smul]
      exact dist_le_norm_add_norm ..
    have e : r.h * ‖u‖ ≤ t * extent v :=
      mul_le_mul D.tol hu (norm_nonneg _) ht.le
    linear_combination e + r.h*h + ‖v i‖ * r.n_mul_h
  have ha'' : r.h*a ≤ reach v i t :=
    ha'.trans (le_add_of_nonneg_right (by positivity))
  have hd' : r.h * d ≤ reach v i t := by
    have e : r.h*(d-a) ≤ t*t :=
      (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) diff) hr.le).trans
        (mul_le_mul_of_nonneg_right D.tol ht.le)
    unfold reach
    linear_combination e + ha'
  refine ⟨hd', ?_⟩
  refine (abs_sub_le _ (r.h * a^2) _).trans (add_le_add ?_ ?_)
  · change |r.h * d^2 - _| ≤ _
    rw [show r.h * d^2 - r.h * a^2 = (d-a)*(r.h*d+r.h*a) by ring,
      abs_mul, abs_of_nonneg (show 0 ≤ r.h*d+r.h*a by positivity)]
    exact mul_le_mul diff (add_le_add hd' ha'') (by positivity) ht.le
  · have e : r.h * a^2 - trend v r b i x = r.h * ‖u‖^2 := by
      unfold a trend
      rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right]
      linear_combination -2 * ⟪u, v i⟫ * r.n_mul_h
    rw [e, abs_of_nonneg (by positivity)]
    exact mul_le_mul D.tol (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by positivity) ht.le

/- Scaled progress towards `F j` in step `i`. -/
def progress (i j : ι) (x : ι → ℕ) : ℝ :=
  N r b * (D.pot j x - D.pot j (x + step i 1))

lemma mean_progress :
    |(𝔼 x ∈ grid ι D.m, D.progress i j x) - 2*⟪v i, v j⟫| ≤ 4*err v j t := by
  rw [← expect_const (grid_nonempty (ι:=ι) D.m_pos) (2*_), ← expect_sub_distrib]
  refine Eq.trans_le ?_ (expect_derivative_bound D.m_pos D.twice i
    (f := fun x => D.pot j x - trend v r b j x)
    (fun _ hx => (D.reach_and_pot _ hx).2))
  congr 1
  apply expect_congr rfl
  intro x _
  unfold progress trend
  rw [pos_add, pos_step, inner_add_left, real_inner_smul_left, Nat.cast_one]
  have hN : (N r b : ℝ) ≠ 0 := by exact_mod_cast (N_pos ..).ne'
  linear_combination 2 * ⟪v i, v j⟫ * (mul_inv_cancel₀ hN)

def time (r b : Batch) : I :=
  ⟨r.h / N r b, by
    have hp : (1:ℝ) ≤ N r b := by exact_mod_cast N_pos r b
    exact ⟨div_nonneg r.hpos.le (by positivity),
      div_le_one_of_le₀ (r.h_le.trans hp) (by positivity)⟩⟩

lemma n_mul_time (r b : Batch) : N r b * ((time r b):ℝ) = r.h :=
  mul_div_cancel₀ _ (by exact_mod_cast (N_pos ..).ne')

variable [Space X]

/- Replacement sites: points on reference chords. -/
def y (x : ι → ℕ) (i : ι) : X := chord (D.g x) (D.F i) (time r b)

/- Loss from replacement (scaled displacement). -/
def loss (x : ι → ℕ) (i : ι) : ℝ :=
  N r b * dist (D.g (x + step i 1)) (D.y x i)

lemma loss_nonneg (x : ι → ℕ) (i : ι) : 0 ≤ D.loss x i := by unfold loss; positivity

/- Pairwise distances, scaled back up. -/
def pair (x : ι → ℕ) (i j : ι) : ℝ :=
  N r b * dist (D.y x i) (D.y x j)

lemma pair_nonneg (x : ι → ℕ) (i j : ι) : 0 ≤ D.pair x i j := by unfold pair; positivity

lemma pair_le (x : ι → ℕ) (i j : ι) :
    D.pair x i j ≤ dist (v i) (v j) + t := by
  apply le_trans _ (D.span ..)
  rw [← n_mul_time r b, mul_assoc]
  exact mul_le_mul_of_nonneg_left (dist_chord_tip ..) (by positivity)

/- Deterministic replacement estimate. Compare to the opposite tip
of the distant chord; write the result in terms of progress. -/
lemma loss_step (hx : x ∈ grid ι D.m) :
    D.loss x i ^ 2 + D.progress i i x ≤ (‖v i‖ + t)^2 + (reach v i t)^2 := by
  have ha := pow_le_pow_left₀ (by positivity) (D.axis _ hx i) 2
  rw [dist_comm] at ha
  have hr := (D.reach_and_pot i (grid_box hx)).1
  rw [← n_mul_time r b] at hr
  have ht := (time r b).property.1
  have hb := pow_le_pow_left₀ (by positivity) hr 2
  have hc : 0 ≤ ((time r b):ℝ) *
      (N r b * dist (D.g (x+step i 1)) (D.g x)) ^ 2 := by positivity
  unfold loss y progress pot
  rw [← n_mul_time r b]
  linear_combination (N r b : ℝ)^2 *
    cn (D.g x) (D.F i) (time r b) (D.g (x+step i 1)) + ha + hb + hc

def lossBound (v : ι → Vec) (i : ι) (t : ℝ) : ℝ :=
  Real.sqrt ((‖v i‖ + t)^2 + (reach v i t)^2 - 2*‖v i‖^2 + 4*err v i t)

lemma loss_avg : (𝔼 x ∈ grid ι D.m, D.loss x i) ≤ lossBound v i t := by
  have ne := grid_nonempty (ι := ι) D.m_pos
  have h := expect_mul_sq_le_sq_mul_sq (grid ι D.m)
    (fun x => D.loss x i) (fun _ => 1)
  simp only [mul_one, one_pow, expect_const ne] at h
  refine Real.le_sqrt_of_sq_le (h.trans ?_)
  have hl := expect_le ne (fun x hx => D.loss_step i hx)
  rw [expect_add_distrib] at hl
  have hp := (abs_le.mp (D.mean_progress i i)).1
  rw [real_inner_self_eq_norm_sq] at hp
  linear_combination hl + hp

def skew (i j : ι) (x : ι → ℕ) : ℝ :=
  D.progress i i x + D.progress j j x - D.progress i j x - D.progress j i x

omit [Space X] in
lemma skew_avg :
    2*dist (v i) (v j)^2 - 8*(err v i t + err v j t) ≤ 𝔼 x ∈ grid ι D.m, D.skew i j x := by
  simp only [skew, expect_sub_distrib, expect_add_distrib]
  rw [dist_eq_norm, norm_sub_sq_real]
  have ii := (abs_le.mp (D.mean_progress i i)).1
  have jj := (abs_le.mp (D.mean_progress j j)).1
  have ij := (abs_le.mp (D.mean_progress i j)).2
  have ji := (abs_le.mp (D.mean_progress j i)).2
  rw [real_inner_self_eq_norm_sq] at ii jj
  rw [real_inner_comm] at ji
  linear_combination ii + jj + ij + ji

lemma skew_le (x : ι → ℕ) :
    D.skew i j x / 2 ≤ (D.loss x i + D.pair x i j + D.loss x j) * (dist (v i) (v j) + t) := by
  let a := D.g (x + step i 1)
  let c := D.g (x + step j 1)
  have he : D.skew i j x / 2 =
      N r b * r.h * cross a c (D.F i) (D.F j) := by
    unfold skew progress pot cross a c
    ring
  have ht := D.tol_pos
  have hr := r.hpos
  calc
    _ ≤ N r b * r.h * (dist a c * dist (D.F i) (D.F j)) :=
      he.trans_le (mul_le_mul_of_nonneg_left (cross_le ..) (by positivity))
    _ = (N r b * dist a c) * (r.h * dist (D.F i) (D.F j)) := by ring
    _ ≤ _ := by
      refine mul_le_mul ?_ (D.span ..) (by positivity) ?_
      · unfold loss pair
        simp only [← mul_add]
        exact mul_le_mul_of_nonneg_left
          ((dist_triangle_right a c (D.y x j)).trans
            (add_le_add_left (dist_triangle a (D.y x i) (D.y x j)) _)) (by positivity)
      · unfold loss pair; positivity

def pairBound (v : ι → Vec) (i j : ι) (t : ℝ) : ℝ :=
  let d := dist (v i) (v j)
  (d+t)^2 - d^2 + 2*t*(d+t) + 2*(d+t)*(lossBound v i t + lossBound v j t) +
    8*(err v i t + err v j t)

lemma pair_avg :
    (𝔼 x ∈ grid ι D.m, (D.pair x i j - dist (v i) (v j))^2) ≤ pairBound v i j t := by
  have ht := D.tol_pos
  let d := dist (v i) (v j)
  have pt (x : ι → ℕ) (_ : x ∈ grid ι D.m) :
      (D.pair x i j - d)^2 + D.skew i j x ≤
      ((d+t)^2 + d^2 + 2*t*(d+t)) + 2*(d+t) * (D.loss x i + D.loss x j) := by
    dsimp [d]
    have h := D.pair_le x i j
    linear_combination 2 * D.skew_le i j x +
      pow_le_pow_left₀ (D.pair_nonneg ..) h 2 + 2*t*h
  have h := expect_le_expect pt
  rw [expect_add_distrib, expect_add_distrib, expect_const (grid_nonempty D.m_pos),
    ← mul_expect, expect_add_distrib] at h
  dsimp only [d] at h
  dsimp only [pairBound]
  linear_combination h + D.skew_avg i j +
    2*(dist (v i) (v j) + t) * D.loss_avg i + 2*(dist (v i) (v j) + t) * D.loss_avg j

/- Geometric error budget for the stencil at x. -/
def bill (x : ι → ℕ) : ℝ :=
  (∑ i, D.loss x i) + ∑ i, ∑ j, (D.pair x i j - dist (v i) (v j))^2

lemma loss_le_bill (x : ι → ℕ) : (∑ i, D.loss x i) ≤ D.bill x := by
  unfold bill
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

lemma bill_nonneg (x : ι → ℕ) : 0 ≤ D.bill x :=
  (sum_nonneg fun _ _ => D.loss_nonneg ..).trans (D.loss_le_bill x)

lemma pair_le_bill (x : ι → ℕ) (i j : ι) :
    (D.pair x i j - dist (v i) (v j))^2 ≤ D.bill x := by
  unfold bill
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => D.loss_nonneg ..) ?_
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  exact single_le_sum (f := fun k => (D.pair x i k - dist (v i) (v k))^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)

def billBound (v : ι → Vec) (t : ℝ) : ℝ :=
  (∑ i, lossBound v i t) + ∑ i, ∑ j, pairBound v i j t

lemma bill_avg : (𝔼 x ∈ grid ι D.m, D.bill x) ≤ billBound v t := by
  simp only [bill, expect_add_distrib, expect_sum_comm]
  exact add_le_add (sum_le_sum fun _ _ => D.loss_avg _)
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => D.pair_avg ..)

lemma continuous_billBound (v : ι → Vec) : Continuous (billBound v) := by
  unfold billBound pairBound lossBound err reach
  fun_prop

lemma billBound_zero (v : ι → Vec) : billBound v 0 = 0 := by
  have herr (i : ι) : err v i 0 = 0 := by simp [err]
  have hl (i : ι) : lossBound v i 0 = 0 := by
    unfold lossBound
    rw [herr]
    unfold reach
    convert Real.sqrt_zero using 1
    congr 1; ring
  simp [billBound, pairBound, herr, hl]

end Frame

/- ## Discrete regularization

We have values on a fine grid in a CAT(0) space. If these values satisfy
axis Lipschitz bounds for steps of some dyadic length `l` then we can
smooth them to obtain the same Lip bounds on steps of length 1 (on a
trimmed grid). We use only midpoints to smooth. In effect these are
dyadic means over cubes of translates; to get the needed coupling under
translations, the means can be taken recursively by averaging the two
submeans for offsets even and odd on one axis. -/

section Regularize

variable {X : Type} [MetricSpace X] [Space X]

abbrev Mesh (ι X : Type) := (ι → ℕ) → X

def mid (f g : Mesh ι X) : Mesh ι X :=
  fun x => chord (f x) (g x) halfTime

/- Axis Lip bounds at specified step lengths, allowing a padding also
determined by the lengths. -/
def Axis (m n : ℕ) (p : ι → ℝ) (h : ι → ℕ) (g : Mesh ι X) : Prop :=
  ∀ (i : ι) (x : ι → ℕ), (∀ j, (x + step i (h i)) j ≤ m + h j) →
    n * dist (g x) (g (x + step i (h i))) ≤ h i * p i

/- `g` obtained using pointwise midpoints of shifted inputs. -/
def Smooth (l : ℕ) (f g : Mesh ι X) : Prop :=
  ∀ P : Mesh ι X → Prop, (∀ y ∈ box ι l, P (fun x => f (x + y))) →
    (∀ u v, P u → P v → P (mid u v)) →
    P g

omit [Fintype ι] in
private lemma halve {m n : ℕ} {p : ι → ℝ} {h : ι → ℕ} (k : ι) {g : Mesh ι X}
    (hg : Axis m n p (h + step k (h k)) g) :
    Axis m n p h (mid g (fun x => g (x + step k (h k)))) := by
  intro i x hx
  let s := step k (h k)
  have bound (j) : (x + step i (h i) + s) j ≤ m + (h + s) j := by
    rw [Pi.add_apply, Pi.add_apply h, ← add_assoc]
    gcongr; exact hx j
  have hn : (0:ℝ) ≤ n := by positivity
  unfold mid
  by_cases hik : i = k
  · subst i
    rw [chord_halfTime_symm]
    refine (mul_le_mul_of_nonneg_left (dist_chord_tip ..) hn).trans ?_
    specialize hg k x
    rw [Pi.add_apply h _ k, step_self, step_add, ← add_assoc] at hg
    rw [coe_halfTime]
    specialize hg bound
    push_cast at hg
    linear_combination hg / 2

  · specialize hg i
    simp only [Pi.add_apply h _ i, step_of_ne hik, add_zero] at hg
    refine (mul_le_mul_of_nonneg_left (dist_chord_le ..) hn).trans ?_
    have h0 := hg x (fun j => (Nat.le_add_right ..).trans (bound j))
    have h1 := hg (x+s)
    rw [add_right_comm] at h1
    rw [coe_halfTime]
    linear_combination h0/2 + h1 bound /2

private lemma descent {l : ℕ} (hl : ∃ k : ℕ, l = 2^k) (P : (ι → ℕ) → Prop)
    (base : P (fun _ => l))
    (move : ∀ h i, P (h + step i (h i)) → P h) :
    P (fun _ => 1) := by
  obtain ⟨a,ha⟩ := hl
  have lp : 0 < l := by rw [ha]; positivity
  by_contra bad
  let ok (h : ι → ℕ) := ∀ i, ∃ k : ℕ, h i * 2^k = l
  let s := (box ι l).filter fun h => ok h ∧ ¬ P h
  have mem (h) : h ∈ s ↔ ok h ∧ ¬ P h := by
    rw [mem_filter, and_iff_right_iff_imp]
    intro hh
    refine mem_box.mpr fun i => ?_
    obtain ⟨k,e⟩ := hh.1 i
    exact e ▸ Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨h, hh, hmax⟩ := exists_maximal (s := s)
    ⟨fun _ => 1, (mem _).mpr ⟨fun i => ⟨a, by rw [one_mul, ha]⟩, bad⟩⟩
  obtain ⟨okh, nh⟩ := (mem _).mp hh
  obtain ⟨i, ne⟩ : ∃ i, h i ≠ l := by
    by_contra! e
    exact nh (funext e ▸ base)
  obtain ⟨_ | k,e⟩ := okh i
  · simp at e; contradiction
  let h' := h + step i (h i)
  have ok' : ok h' := by
    intro j
    by_cases he : j = i
    · subst j
      refine ⟨k, (?_ : _ = _).trans e⟩
      rw [show h' i = h i + h i by simp [h'], pow_succ]
      ring
    · simpa [h', step_of_ne he] using okh j
  have hle : h ≤ h' := fun _ => Nat.le_add_right ..
  have hh' : h' ∈ s := (mem _).mpr ⟨ok', mt (move h i) nh⟩
  have hle' := hmax hh' hle i
  simp [h'] at hle'
  rw [hle', zero_mul] at e
  omega

lemma smooth {m n l : ℕ} {p : ι → ℝ} {f : Mesh ι X}
    (hl : ∃ k : ℕ, l = 2^k) (hf : Axis m n p (fun _ => l) f) :
    ∃ g, Axis m n p (fun _ => 1) g ∧ Smooth l f g := by
  let P (h : ι → ℕ) := ∃ g, Axis m n p h g ∧ ∀ y ≤ h, Smooth l f (fun x => g (x+y))
  suffices hp : P (fun _ => 1) by
    obtain ⟨g,hg,H⟩ := hp
    exact ⟨g,hg,by simpa using H 0 (fun _ => Nat.zero_le _)⟩
  apply descent hl P
  · exact ⟨f,hf, fun y hy _ root _ => root y (mem_box.mpr hy)⟩
  · rintro h i ⟨g,hg,H⟩
    refine ⟨_, halve i hg, ?_⟩
    intro y hy Q base move
    let s := step i (h i)
    have h1 := H y (hy.trans fun _ => Nat.le_add_right ..) Q base move
    have h2 := H (y + s) (add_le_add hy le_rfl) Q base move
    simp only [← add_assoc] at h2
    exact move _ _ h1 h2

omit [Space X] in
lemma Axis.fine {m n : ℕ} {p : ι → ℝ} {g : Mesh ι X}
    (hg : Axis m n p (fun _ => 1) g)
    (x) (hx : x ∈ grid ι m) (i : ι) :
    n * dist (g x) (g (x + step i 1)) ≤ p i := by
  simpa using hg i x (fun j => Nat.le_succ_of_le (mem_box.mp (grid_unit_step hx i) j))

end Regularize

/- ### Constructing frames given anchor data -/

section Setup

variable {X : Type} [MetricSpace X] {r b : Batch} {v : ι → Vec}

def tol (v : ι → Vec) (C h : ℝ) : ℝ :=
  h * (2*C + 2 + 4*extent v)

/- Anchor and reference sites almost have their intended distances.
Ask for high precision to have plenty of control of the finest anchor increments. -/
def Net (v : ι → Vec) (A : Boundary ι r → X) : Prop :=
  ∀ a b, |dist (A a) (A b) - dist (refPos r v a) (refPos r v b)| ≤ r.h^3

def mark (r b : Batch) (x : ι → ℕ) : Boundary ι r :=
  anchor r (cell b.n x)

lemma Batch.sq_le (r : Batch) : r.h^2 ≤ r.h := pow_le_of_le_one r.hpos.le r.h_le (by decide)

lemma Batch.cube_le (r : Batch) : r.h^3 ≤ r.h := pow_le_of_le_one r.hpos.le r.h_le (by decide)

variable {A : Boundary ι r → X}

lemma Net.bound (h : Net v A) (a b) :
    dist (A a) (A b) ≤ dist (refPos r v a) (refPos r v b) + r.h^3 :=
  sub_le_iff_le_add'.mp (abs_le.mp (h a b)).2

lemma le_tol {C : ℝ} (hc : 0 ≤ C) (v : ι → Vec) (r : Batch) :
    r.h ≤ tol v C r.h := by
  have hw := extent_nonneg v
  exact le_mul_of_one_le_right r.hpos.le (by linarith)

private lemma Net.frame_aux [Space X] (h : Net v A) {m l : ℕ}
    (hm : m ≤ N r b) (hm2 : N r b ≤ 2*m)
    (hl : ∃ k : ℕ, l = 2^k)
    (hd : ∃ d, l = d*b.n)
    (pad : m+l ≤ N r b + b.n)
    (vlo : r.h^2 ≤ (l:ℝ)/(N r b))
    (vhi : (l:ℝ)/(N r b) ≤ r.h)
    {C : ℝ} (hc : 0 ≤ C) {f : Mesh ι X}
    (hf : ∀ x ∈ box ι (m+l),
      dist (f x) (A (mark r b x)) ≤ (l/(N r b):ℝ) * (C*r.h)) :
    ∃ D : Frame v r b (tol v C r.h) X,
      D.m = m ∧ D.F = A ∘ far r ∧ Smooth l f D.g := by
  have hn : (0:ℝ) < N r b := by exact_mod_cast N_pos ..
  let q := (l:ℝ) / N r b
  have hq : 0 ≤ q := (sq_nonneg _).trans vlo
  have hr := r.hpos
  have hw := extent_nonneg v
  have er (x) (hx : x ∈ box ι (m+l)) :
      refPos r v (mark r b x) = pos v r.side (cell b.n x) := by
    apply ref_anchor
    apply cell_box b.pos
    rw [Nat.add_mul, Nat.one_mul]
    exact mem_box.mpr fun i => (mem_box.mp hx i).trans pad
  have hax : Axis m (N r b) (fun i => ‖v i‖ + tol v C r.h) (fun _ => l) f := by
    obtain ⟨d,he⟩ := hd
    have hqd : q = (d:ℝ)/r.side := by
      rw [show q = (l:ℝ) / N r b from rfl, he, N, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_right _ _ b.pos_real.ne']
    intro i x hx
    let y := x + step i l
    have hy : y ∈ box ι (m+l) := mem_box.mpr hx
    have hx0 : x ∈ box ι (m+l) :=
      mem_box.mpr fun j => (Nat.le_add_right ..).trans (hx j)
    suffices hxy : dist (f x) (f y) ≤ q * (‖v i‖ + tol v C r.h) by
      calc
        _ ≤ (N r b : ℝ) * (q * (‖v i‖ + tol v C r.h)) :=
          mul_le_mul_of_nonneg_left hxy hn.le
        _ = _ := by rw [← mul_assoc, show q = (l:ℝ) / N r b from rfl, mul_div_cancel₀ _ hn.ne']
    have hh := h.bound (mark r b x) (mark r b y)
    have ey : cell b.n y = cell b.n x + step i d := by
      unfold y
      rw [he, cell_step b.pos]
    rw [er _ hx0, er _ hy, ey, dist_pos_step, ← hqd] at hh

    refine (dist_triangle4 _ (A (mark r b x)) (A (mark r b y)) _).trans ?_
    rw [dist_comm _ (f y)]
    unfold tol
    have slack : 0 ≤ q*r.h*(1+4*extent v) := by positivity
    change ∀ x ∈ _, _ ≤ q * _ at hf
    change _ ≤ q at vlo
    linear_combination hf x hx0 + hh + hf y hy + r.h*vlo + slack
  obtain ⟨g,hg,hs⟩ := smooth hl hax
  refine ⟨⟨m,hm,hm2,g, A ∘ far r, le_tol hc .., hg.fine, ?_, ?_⟩,rfl,rfl,hs⟩
  · intro x hx i
    have hx' : x ∈ box ι (m+l) :=
      mem_box.mpr fun j => (mem_box.mp hx j).trans (Nat.le_add_right ..)
    have ha z (hz : z ∈ box ι (m+l)) :
        dist (refPos r v (mark r b z)) (pos v (N r b) z) ≤ r.h * extent v := by
      rw [er z hz]
      refine (cell_dist b.pos v r.side z).trans ?_
      rw [r.inv_side]
      exact mul_le_mul_of_nonneg_right r.sq_le hw
    have hg0 : dist (g x) (A (mark r b x)) ≤ r.h * (C+1+3*extent v) := by
      refine hs (fun g => dist (g x) (A (mark r b x)) ≤ _) (fun y hy => ?_)
        (fun u v hu hv => Geoconvex.closedBall _ _ hu hv halfTime)
      have hz := box_add hx hy
      apply (dist_triangle _ (A (mark r b (x+y))) _).trans
      rw [dist_comm _ (A (mark r b x))]
      have dz := ha _ hz
      rw [dist_comm] at dz
      have hxy := dist_triangle4 (refPos r v (mark r b x)) (pos v (N r b) x)
        (pos v (N r b) (x+y)) (refPos r v (mark r b (x+y)))
      linear_combination hf _ hz + (C*r.h)*(vhi.trans r.h_le) +
        h.bound (mark r b x) (mark r b (x+y)) + r.cube_le +
        hxy + ha _ hx' + dz + dist_pos_add v x hy (N r b) + (extent v)*vhi

    calc
      _ ≤ r.h*(C+1+3*extent v) + (r.h^3 + r.h * extent v) := by
        refine (abs_sub_le _ (dist (A (mark r b x)) (A (far r i))) _).trans (add_le_add
          ((abs_dist_sub_le ..).trans hg0) ?_)
        exact (abs_sub_le _ (dist (refPos r v (mark r b x)) (refPos r v (far r i))) _).trans
          (add_le_add (h ..) ((abs_dist_sub_le ..).trans (ha _ hx')))
      _ ≤ _ := by unfold tol; linear_combination r.cube_le + r.h*hc
  · intro i j
    refine (mul_le_mul_of_nonneg_left (h.bound (far r i) (far r j)) hr.le).trans ?_
    simp only [far, refPos, dist_smul₀, Real.norm_of_nonneg r.pos_real.le]
    rw [mul_add, ← mul_assoc, mul_comm r.h (r.n:ℝ), r.n_mul_h, one_mul]
    exact add_le_add le_rfl
      ((mul_le_of_le_one_right hr.le (r.cube_le.trans r.h_le)).trans (le_tol hc ..))

/- Frame for the lower price estimate. The field of hidden sites of
a putative bad extension lands close to the anchors; smooth with
a step through many cells to rectify microscopic distances. -/
lemma Net.lower [Space X] (h : Net v A)
    {C : ℝ} (hc : 0 ≤ C) {f : Mesh ι X}
    (hf : ∀ x ∈ box ι (N r b),
      dist (f x) (A (mark r b x)) ≤ r.h^2*C) :
    ∃ D : Frame v r b (tol v C r.h) X,
      D.m = core r b ∧ D.F = A ∘ far r ∧ Smooth (L r b) f D.g := by
  refine h.frame_aux (core_le ..) (core_twice ..) (L_pow ..)
    ⟨r.n,rfl⟩ (by rw [core_L]; omega) (by rw [L_div_N]; exact r.sq_le)
    (L_div_N ..).le hc ?_
  rw [core_L, L_div_N]
  exact fun x hx => (hf x hx).trans_eq (by ring)

/- Frame for the upper price estimate. Interpolate directly on the
anchors by smoothing with a step of one cell. -/
lemma Net.upper [Space X] (h : Net v A) (b : Batch)
    {C : ℝ} (hc : 0 ≤ C) :
    ∃ D : Frame v r b (tol v C r.h) X,
      D.m = N r b ∧ D.F = A ∘ far r ∧ Smooth b.n (A ∘ mark r b) D.g := by
  refine h.frame_aux le_rfl (by omega) b.pow ⟨1,(one_mul _).symm⟩ le_rfl
    (cell_div_N ..).ge ((cell_div_N ..).trans_le r.sq_le) hc ?_
  intro x _
  rw [Function.comp_apply, dist_self]
  have := r.hpos
  positivity

end Setup

end OAI.NumberTheory.Transcendence.Schanuel.Cube

end
end

end

/- OAI/NumberTheory/Transcendence/Schanuel/Cube/Plane.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice Set Filter Topology
open Geodesic (Geometry)
open scoped Classical

variable {K S : Type} [Field K]

/- Planar and minimal among such. -/
structure Base (H : Price K Plane) : Prop where
  dist : H.d = dist
  minimal (p : Price K Plane) : p.d = Dist.dist → (∀ x, p x ≤ H x) → p = H

/- Positive homogeneity. -/
def Homog (p : Price K Plane) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ x, p.pull (t • ·) x = t * p x

private lemma minimal {D : Set (Price K S)} (h : IsCompact D) (hne : D.Nonempty) :
    ∃ p ∈ D, ∀ q ∈ D, (∀ x, q x ≤ p x) → q = p := by
  let : PartialOrder (Price K S) :=
    PartialOrder.lift (fun p => OrderDual.toDual p.1) Subtype.val_injective
  obtain ⟨p₀, hp₀⟩ := hne
  refine (zorn_le_nonempty₀ D ?_ p₀ hp₀).elim fun p ⟨_, m⟩ =>
    ⟨p, m.prop, fun _ g k => (m.eq_of_le g k).symm⟩
  intro c hc hc' y hy
  have : Nonempty c := ⟨⟨y, hy⟩⟩
  have := hc'.directedOn.isDirectedOrder
  obtain ⟨p, hp, hp'⟩ := h.exists_mapClusterPt (f := atTop) (u := Subtype.val)
    (le_principal_iff.mpr (mem_map.mpr <| Eventually.of_forall fun x : c => hc x.2))
  refine ⟨p, hp, fun z hz x => ?_⟩
  exact (isClosed_le (Price.continuous_eval x) (continuous_const (y := z x))).mem_of_mapClusterPt hp'
    ((eventually_ge_atTop (⟨z, hz⟩ : c)).mono fun _ g => g x)

lemma compact_plane [Geometry K] : IsCompact {p : Price K Plane | p.d = dist} :=
  Geodesic.proper.isCompact_preimage (isCompact_singleton (x := dist))

lemma base [Laws] [NumberField K] [Geometry K] : ∃ H : Price K Plane, Base H :=
  let ⟨H, h, m⟩ := minimal compact_plane (Laws.plane K)
  ⟨H, h, m⟩

lemma Homog.place {p : Price K Plane} (h : Homog p) {t : ℝ} (ht : 0 ≤ t)
    (v : S → Plane) (x) : p.pull (fun i => t • v i) x = t * p.pull v x := by
  rw [show (fun i => t • v i) = (t • ·) ∘ v from rfl, Price.pull_comp]
  exact h _ ht (Obj.map v x)

private def zoom (p : Price K Plane) {t : ℝ} (ht : 0 < t) :=
  (p.pull (t • ·)).scale t⁻¹ (by positivity)

private lemma zoom_d {p : Price K Plane} (h : p.d = dist) {t : ℝ} (ht : 0 < t) :
    (zoom p ht).d = dist := by
  funext x y
  rw [zoom, Price.d_scale, Price.d_pull, h, dist_smul₀, Real.norm_of_nonneg ht.le,
    inv_mul_cancel_left₀ ht.ne']

section
variable [Laws] [Geometry K] {p : Price K Plane}

private lemma convex (h : p.d = dist) (f g : S → Plane)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x) :
    p.pull (fun i => (1-t) • f i + t • g i) x ≤
      (1-t) * p.pull f x + t * p.pull g x := by
  refine Geodesic.joint p f g _ ht (fun i => ?_) x
  rw [h, ← AffineMap.lineMap_apply_module]
  constructor
  · rw [dist_left_lineMap, Real.norm_of_nonneg ht.1]
  · rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

private lemma zoom_le (h : p.d = dist) {t : ℝ} (ht : 0 < t) (hle : t ≤ 1)
    (x) : zoom p ht x ≤ p x := by
  rw [zoom, Price.scale_apply, inv_mul_le_iff₀ ht]
  have g := convex h (fun _ => 0) id ⟨ht.le, hle⟩ x
  rw [Geodesic.pull_id, show p.pull (fun _ => 0) x = 0 from Laws.colocate ..] at g
  simpa only [mul_zero, smul_zero, zero_add, id_eq] using g

omit [Geometry K] in
private lemma homogeneous (h : ∀ {t : ℝ} (ht : 0 < t), t ≤ 1 → zoom p ht = p) : Homog p := by
  have small (t : ℝ) (ht : 0 < t) (hle : t ≤ 1) (x) :
      p.pull (t • ·) x = t * p x := by
    rw [← inv_mul_eq_iff_eq_mul₀ ht.ne']
    exact congrArg (fun q : Price K Plane => q x) (h ht hle)
  intro t ht x
  rcases ht.eq_or_lt with rfl|ht
  · simp only [zero_smul, zero_mul]; exact Laws.colocate ..
  rcases le_total t 1 with le|le
  · exact small t ht le x
  have g := small t⁻¹ (by positivity) (inv_le_one_of_one_le₀ le) (Obj.map (t • ·) x)
  rw [Price.pull_apply, Obj.map_map, show ((t⁻¹ • ·) ∘ (t • ·)) = id from
    funext fun _ => inv_smul_smul₀ ht.ne' _, Obj.map_id] at g
  exact (inv_mul_eq_iff_eq_mul₀ ht.ne').mp g.symm

lemma Base.homog (h : Base p) : Homog p :=
  homogeneous fun ht hle => h.minimal _ (zoom_d h.dist ht) (zoom_le h.dist ht hle)

lemma Homog.add (h : Homog p) (hd : p.d = dist)
    (f g : S → Plane) (x) :
    p.pull (fun i => f i + g i) x ≤ p.pull f x + p.pull g x := by
  have a := convex hd f g (t := 1/2) (by constructor <;> norm_num) x
  have b := h.place (t := 1/2) (by norm_num) (fun i => f i + g i) x
  simp_rw [smul_add] at b
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num, b] at a
  linarith only [a]

end

/- ### Conic profile -/

private lemma base_edge (e : K →+* ℂ) (a b : S) :
    Obj.base e (Raw.edge K a b (Fin 2)).obj = (Raw.edge ℂ a b (Fin 2)).obj := by
  apply congrArg (fun t => (Raw.of (Layout.wire a b (Fin 2)) t).obj)
  show (fun i => e (wire _ K i)) = _
  ext; simp [wire]

private lemma extends_homog [Laws] (p : Price K Plane) (hd : p.d = dist)
    (h : Homog p) (e : K →+* ℂ) :
    ∃ q : Price ℂ Plane, q.d = dist ∧ Homog q ∧ ∀ x, q (Obj.base e x) = p x := by
  have := Geodesic.geometry (RingHom.id ℂ)
  let D := {q : Price ℂ Plane | ∀ x, q (Obj.base e x) = p x}
  have dist' (q) (hq : q ∈ D) : q.d = dist := by
    rw [← hd]
    funext a b
    rw [Price.d, ← base_edge e]; exact hq _
  have cmp : IsCompact D := compact_plane.of_isClosed_subset
    (by
      unfold D; rw [ofPred_forall]
      exact isClosed_iInter fun x => isClosed_eq (Price.continuous_eval _) continuous_const)
    (fun q hq => dist' q hq)
  obtain ⟨q, hq, m⟩ := minimal cmp (Laws.lift e p)
  have dq := dist' q hq
  refine ⟨q, dq, homogeneous ?_, hq⟩
  intro t ht le
  refine m _ ?_ (zoom_le dq ht le)
  intro x
  rw [zoom, Price.scale_apply, inv_mul_eq_iff_eq_mul₀ ht.ne',
    Price.pull_apply, Obj.map_base, hq]
  exact h _ ht.le _

lemma Base.profile [Laws] {p : Price K Plane} (h : Base p) (e : K →+* ℂ) :
    ∃ v : Flat.Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → K),
        v.ρ L (e ∘ T) = p.ρ (Raw.of L T).obj := by
  have := Geodesic.geometry e
  obtain ⟨q, hd, hom, ext⟩ := extends_homog p h.dist h.homog e
  have cx := Geodesic.geometry (RingHom.id ℂ)
  obtain ⟨v, hv⟩ := Laws.profile q
  have log {X} [Finite X] [Nonempty X] (L : Layout Plane X) T :
      v.log L T = q (Raw.of L T).obj := by
    rw [Flat.Profile.log, hv]
    by_cases hx : (Raw.of L T).obj = 0
    · simp [hx]
    · rw [q.ρ_of hx, Real.logb_rpow (by norm_num) (by norm_num)]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro a b
    rw [← hd]
    have g := log (Layout.wire a b (Fin 2)) (wire _ ℂ)
    rw [Flat.Profile.log, v.wire_eq, Real.logb_rpow (by norm_num) (by norm_num),
      show bits (Fin 2) = 1 by norm_num [bits], mul_one] at g
    exact g
  · intro S X _ _ L T f g a b ha hb
    rw [log, log, log]
    have z := hom.add hd (fun i => a • f i) (fun i => b • g i) (Raw.of L T).obj
    rw [hom.place ha, hom.place hb] at z
    exact z
  · intro X _ _ L T
    rw [hv]
    change q.ρ (Obj.base e (Raw.of L T).obj) = _
    simp only [Price.ρ, Obj.base_eq_zero, ext]

/- ### Finite test for minimality -/

/- Placement already large enough to certify the needed lower bound,
using a finite test list. -/
def Certified (H : Price K Plane) (v : S → Plane) (T : Obj K S)
    (L : Finset (Obj K S)) (η : ℝ) : Prop :=
  ∀ q : Price K S,
    (∀ i j, |q.d i j - dist (v i) (v j)| ≤ η) →
    (∀ x ∈ L, q x ≤ H.pull v x + η) →
    H.pull v T - 1/8 ≤ q T

private lemma compactness [Geometry K] {H : Price K Plane} (h : Base H)
    (tgt : Obj K Plane) :
    ∃ (A : Finset Plane) (B : Finset (Obj K Plane)) (η : ℝ), 0 < η ∧ η ≤ 1/4 ∧
      ∀ p : Price K Plane,
        (∀ a ∈ A, ∀ b ∈ A, |p.d a b - dist a b| ≤ η) →
        (∀ x ∈ B, p x ≤ H x + η) → H tgt - 1/8 ≤ p tgt := by
  by_contra! bad
  -- Take a sufficiently fine net of counterexamples.
  let J := Finset Plane × Finset (Obj K Plane) × ℕ
  let F : Ultrafilter J := Ultrafilter.of (atTop ×ˢ (atTop ×ˢ atTop))
  have f : (F : Filter J) ≤ atTop ×ˢ (atTop ×ˢ atTop) := Ultrafilter.of_le _
  have ta : Tendsto (fun i : J => i.1) F atTop := tendsto_fst.mono_left f
  have tb : Tendsto (fun i : J => i.2.1) F atTop :=
    (tendsto_fst.comp tendsto_snd).mono_left f
  have tn : Tendsto (fun i : J => i.2.2) F atTop :=
    (tendsto_snd.comp tendsto_snd).mono_left f
  let η (i : J) : ℝ := min (1/(i.2.2+1 : ℝ)) (1/4)
  choose p hd hb hlo using fun i : J =>
    bad i.1 i.2.1 (η i) (by unfold η; positivity) (min_le_right ..)
  have lim : Tendsto η F (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp tn).min
      (tendsto_const_nhds (x := (1:ℝ)/4))
    rwa [min_eq_left (by norm_num : (0:ℝ) ≤ 1/4)] at this
  -- Compactness via distance projection being proper.
  have limd : Tendsto Price.d (F.map p : Filter (Price K Plane)) (𝓝 dist) := by
    refine tendsto_map'_iff.mpr (tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b =>
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
        dist_nonneg) ?_ lim))
    filter_upwards [ta.eventually (eventually_finset_mem_atTop a),
      ta.eventually (eventually_finset_mem_atTop b)] with i ha hb'
    exact hd i a ha b hb'
  obtain ⟨q, hq, lq⟩ := Geodesic.proper.ultrafilter_le_nhds_of_tendsto limd
  have l (x) := ((Price.continuous_eval x).tendsto q).comp (show Tendsto p F (𝓝 q) from lq)
  have eq : q = H := by
    refine h.minimal q hq fun x => ?_
    rw [← add_zero (H x)]
    refine le_of_tendsto_of_tendsto (l x) (tendsto_const_nhds.add lim) ?_
    filter_upwards [tb.eventually (eventually_finset_mem_atTop x)] with i hi
    exact hb i x hi
  have low := le_of_tendsto' (l tgt) fun i => (hlo i).le
  rw [eq] at low
  linarith only [low]

lemma Base.certified [Geometry K] {H : Price K Plane} (h : Base H) [Finite S]
    (s : S → Plane) (T : Obj K S) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (v : ι → Plane) (k : S → ι),
      v ∘ k = s ∧ ∃ L η, 0 < η ∧ η ≤ 1/4 ∧ Certified H v (Obj.map k T) L η := by
  obtain ⟨A, B, η, hη, le, g⟩ := compactness h (Obj.map s T)
  let D := insert (0:Plane) (range s ∪ A ∪ ⋃ x ∈ B, x.supp)
  have hd : D.Finite :=
    (((finite_range s).union A.finite_toSet).union (B.finite_toSet.biUnion
      fun x _ => x.finite_supp)).insert _
  have : Nonempty D := ⟨⟨0, mem_insert ..⟩⟩
  let v : D → Plane := Subtype.val
  let f := Function.invFun v
  have e {a} (ha : a ∈ D) : v (f a) = a := Function.invFun_eq ⟨⟨_, ha⟩, rfl⟩
  have vk : v ∘ (f ∘ s) = s :=
    funext fun i => e (.inr (.inl (.inl (mem_range_self i))))
  refine ⟨D, hd.fintype, this, v, f ∘ s, vk, B.image (Obj.map f), η, hη, le, ?_⟩
  intro q dq test
  rw [Price.pull_apply, Obj.map_map, vk, ← Obj.map_map]
  refine g (q.pull f) ?_ ?_
  · intro a ha b hb
    specialize dq (f a) (f b)
    rw [e (.inr (.inl (.inr ha))), e (.inr (.inl (.inr hb)))] at dq
    rwa [Price.d_pull]
  · intro x hx
    specialize test _ (Finset.mem_image_of_mem _ hx)
    have eq : EqOn (v ∘ f) id x.supp :=
      fun _ hi => e (.inr (.inr (mem_iUnion₂_of_mem hx hi)))
    rw [Price.pull_apply, Obj.map_map, Obj.map_congr eq, Obj.map_id] at test
    exact test

/- ### Reduction to certified placement -/

variable {ι B : Type}

abbrev Device.reindex (d : Device K ι B) (k : S → ι) : Device K S B :=
  { d with tile := fun i => d.tile i ∘ k }

lemma Device.place_map (d : Device K ι B) (k : S → ι) (i) (T) :
    d.place i (Obj.map k T) = (d.reindex k).place i T :=
  Obj.map_map ..

lemma Good.reindex {H : Price K Plane} {w : Outline H}
    {v : ι → Plane} {k : S → ι} {T : Obj K S} {L : Finset (Obj K S)}
    {L' : Finset (Obj K ι)} {d : Device K ι w.B}
    (g : Good w v (Obj.map k T) L' d)
    (h : ∀ x ∈ L, Obj.map k x ∈ L') :
    Good w (v ∘ k) T L (d.reindex k) where
  sparse := g.sparse
  lower q hq := by
    have := g.lower q hq
    simp_rw [Device.place_map] at this
    rw [Price.pull_comp]
    exact this
  upper f p hp := by
    obtain ⟨q, eq, bound, e, nn, le, tile⟩ := g.upper f p hp
    refine ⟨q, eq, bound, e, nn, le, fun i x hx => ?_⟩
    specialize tile i _ (h x hx)
    rw [Device.place_map] at tile
    rw [Price.pull_comp]
    exact tile
  rough f p := by
    obtain ⟨q, eq, bound, tile⟩ := g.rough f p
    refine ⟨q, eq, bound, fun i x => ?_⟩
    rw [← Device.place_map]
    exact tile ..

/- Data after enlarging placement. -/
structure Challenge (K ι : Type) [Field K] where
  H : Price K Plane
  base : Base H
  v : ι → Plane
  T : Obj K ι
  L : Finset (Obj K ι)
  target : T ∈ L
  η : ℝ
  pos : 0 < η
  le : η ≤ 1/4
  cert : Certified H v T L η

def Challenge.Won (c : Challenge K ι) : Prop :=
  ∃ w : Outline c.H, ∀ t : ℕ, ∃ d : Device K ι w.B, t ≤ d.N ∧ Good w c.v c.T c.L d

lemma reduction [Geometry K]
    (win : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (c : Challenge K ι), c.Won)
    {H : Price K Plane} (h : Base H) : Square H := by
  intro S _ _ s T L
  obtain ⟨ι, _, _, v, k, rfl, B, η, pos, le, cert⟩ := h.certified s T
  let M := insert (Obj.map k T) (B ∪ L.image (Obj.map k))
  let c : Challenge K ι :=
    ⟨H, h, v, Obj.map k T, M, Finset.mem_insert_self .., η, pos, le,
      fun q g e => cert q g (fun x hx => e x
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))⟩
  obtain ⟨w, p⟩ := win c
  refine ⟨w, fun t => ?_⟩
  obtain ⟨d, large, good⟩ := p t
  exact ⟨d.reindex k, large, good.reindex fun x hx => Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cube

end
end

end

/- OAI/NumberTheory/Transcendence/Schanuel/Cube/Scaffold.lean -/
section

/- ## Scaffold

Labels per bin, covering boundary pins as well as hidden sites,
repeated. On top of the expense of pin-only labels (β, or close),
an extension can spend some excess; but if the excess is moderate then
every hidden site is close to its bin's pin. This is the role of the
repetition.

Also here: preparation of the neighborhood and device. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] (r b : Batch)

/- Surface scale. -/
def J (ι : Type) [Fintype ι] (r b : Batch) := N r b ^ (Fintype.card ι - 1)

/- Total label count divided by J. -/
def budget (ι : Type) [Fintype ι] (r : Batch) := Fintype.card (Cell ι r) * r.side

lemma J_pos (ι : Type) [Fintype ι] (r b : Batch) : 0 < J ι r b := pow_pos (N_pos ..) _

lemma tiles [Nonempty ι] : Fintype.card (Tile ι r b) = N r b * J ι r b := by
  unfold Tile
  rw [Fintype.card_coe, card_grid, J, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos]

abbrev Slots (ι : Type) [Fintype ι] (r b : Batch) :=
  Cell ι r × Fin (r.side * J ι r b)

variable (K ι)

abbrev scaffold : Raw K (Sites ι r b) :=
  Raw.pi fun s : Slots ι r b => Raw.label K (span b s.1) (Fin 2)

lemma support (x : (scaffold K ι r b).X) (h : (scaffold K ι r b).val x ≠ 0) :
    (scaffold K ι r b).val x = 1 ∧
      ∃ f : Slots ι r b → Fin 2, x = fun s _ => f s := by
  change (∏ s, shared _ _ K (x s)) ≠ 0 at h
  have k (s) : ∀ i j, x s i = x s j := by
    by_contra e
    exact prod_ne_zero_iff.mp h s (mem_univ _) (ite_eq_right e)
  constructor
  · apply prod_eq_one
    intro s _
    exact ite_eq_left (k s)
  · exact ⟨fun s => x s (.inl boxZero), funext fun s => funext fun _ => k ..⟩

lemma sparse : (Function.support (scaffold K ι r b).val).ncard ≤
    2 ^ (budget ι r * J ι r b) := by
  let g (f : Slots ι r b → Fin 2) : (scaffold K ι r b).X := fun s _ => f s
  have sub : Function.support (scaffold K ι r b).val ⊆ g '' Set.univ := by
    intro x hx
    obtain ⟨f, rfl⟩ := (support K ι r b x hx).2
    exact ⟨f, trivial, rfl⟩
  apply (Set.ncard_le_ncard sub).trans
  apply (Set.ncard_image_le (Set.finite_univ)).trans
  simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Slots, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, budget, mul_assoc, le_refl]

abbrev device [Nonempty ι] : Device K ι (Boundary ι r) where
  N := N r b
  J := J ι r b
  Npos := N_pos ..
  Jpos := J_pos ..
  Tile := Tile ι r b
  card := tiles ..
  X := Hidden ι r b
  tile := place
  scaffold := scaffold K ι r b
  live := by
    unfold scaffold
    rw [Raw.pi_obj]
    exact prod_ne_zero_iff.mpr fun _ _ => Raw.label_ne _ _ _
  indicator x := or_iff_not_imp_left.mpr fun h => (support _ _ _ _ x h).1

variable {K ι r b}

/- Baseline expense from corners (divided by J). -/
def baseline (p : Price K (Boundary ι r)) : ℝ :=
  r.side * ∑ c, p.width (pins c)

lemma baseline_nonneg (p : Price K (Boundary ι r)) : 0 ≤ baseline p :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => p.width_nonneg _)

lemma continuous_baseline : Continuous (baseline : Price K (Boundary ι r) → _) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => Price.continuous_eval _)

lemma expense (q : Price K (Sites ι r b)) :
    q (scaffold K ι r b).obj =
      J ι r b * (r.side * ∑ c, q.width (span b c)) := by
  unfold scaffold
  rw [Raw.pi_obj, q.prod, Fintype.sum_prod_type]
  change (∑ c, ∑ _ : Fin (r.side * J ι r b), q.width (span b c)) = _
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    ← mul_sum]
  ring
  exact fun _ _ => Raw.label_ne _ _ _

lemma expense_le (q : Price K (Sites ι r b))
    (h : ∀ c, q.width (span b c) ≤ (q.pull Sum.inl).width (pins c)) :
    q (scaffold K ι r b).obj ≤ J ι r b * baseline (q.pull Sum.inl) := by
  rw [expense, baseline]
  gcongr with c
  exact h c

lemma pins_le [Laws] (q : Price K (Sites ι r b)) (c) :
    (q.pull Sum.inl).width (pins c) ≤ q.width (span b c) := by
  rw [Price.width_pull]
  apply Laws.width_mono
  rintro _ ⟨z, rfl⟩
  exact ⟨.inl z, rfl⟩

lemma expense_ge [Laws] (q : Price K (Sites ι r b)) :
    J ι r b * baseline (q.pull Sum.inl) ≤ q (scaffold K ι r b).obj := by
  rw [expense, baseline]
  gcongr with c
  exact pins_le q c

lemma width_gap [Laws] (q : Price K (Sites ι r b)) {g : ℝ}
    (h : q (scaffold K ι r b).obj ≤ J ι r b * (baseline (q.pull Sum.inl) + g)) (c) :
    q.width (span b c) - (q.pull Sum.inl).width (pins c) ≤ r.h ^ 2 * g := by
  rw [expense, mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (J_pos ..)), ← sub_le_iff_le_add',
    baseline, ← mul_sub, ← sum_sub_distrib] at h
  rw [← r.inv_side, le_inv_mul_iff₀ (Nat.cast_pos.mpr r.side_pos)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
  exact single_le_sum (fun i _ => sub_nonneg.mpr (pins_le q i)) (mem_univ c)

lemma rough [Laws] [Nonempty ι] {B' : Type}
    (f : Boundary ι r → B') (p : Price K B') :
    ∃ q' : Price K (B' ⊕ Hidden ι r b), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q (scaffold K ι r b).obj ≤ (budget ι r:ℝ) * J ι r b * p.width f ∧
        ∀ i W, q ((device K ι r b).place i W) = 0 := by
  let a := anchor (ι := ι) r 0
  let k : B' ⊕ Hidden ι r b → B' := Sum.elim id (fun _ => f a)
  refine ⟨p.pull k, by rw [← Price.pull_comp]; exact Geodesic.pull_id p, ?_⟩
  dsimp only
  rw [← Price.pull_comp]
  let q := p.pull (k ∘ Sum.map f id)
  have hw (c : Cell ι r) : q.width (span b c) ≤ p.width f := by
    unfold q
    rw [Price.width_pull]
    apply Laws.width_mono
    rintro _ ⟨z|x, rfl⟩
    · exact ⟨pins c z, rfl⟩
    · exact ⟨a, rfl⟩
  constructor
  · rw [expense]
    calc
      _ ≤ J ι r b * (r.side * ∑ _ : Cell ι r, p.width f) := by
        gcongr with c; exact hw c
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, budget, Nat.cast_mul]; ring
  · intro i W
    rw [Price.pull_apply, Device.place, Obj.map_map]
    exact Laws.colocate p W (f a)

namespace Challenge

variable (c : Challenge K ι)

def price : Price K ι := c.H.pull c.v

def ref (r) := c.H.pull (refPos r c.v)

/- Boundary price close to reference tests. -/
structure Near (p : Price K (Boundary ι r)) : Prop where
  pairs (i j) : |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3
  estimate : |baseline p - baseline (c.ref r)| ≤ 1/8
  remote (W) : W ∈ c.L → r.h * p.pull (far r) W ≤ c.price W + c.η

lemma ref_remote [Laws] [Geometry K] (r) (W) :
    r.h * (c.ref r).pull (far r) W = c.price W := by
  rw [ref, ← Price.pull_comp]
  have e : refPos r c.v ∘ far r = fun i => (r.n:ℝ) • c.v i := rfl
  rw [e, c.base.homog.place r.pos_real.le, ← mul_assoc, mul_comm r.h,
    r.n_mul_h, one_mul, price]

private lemma eventually_abs {A : Type*} [TopologicalSpace A] (x : A) {f : A → ℝ}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |f y - f x| ≤ ε :=
  (hf.tendsto x).eventually (Metric.closedBall_mem_nhds _ hε)

lemma nhds [Laws] [Geometry K] (r) : ∀ᶠ p in 𝓝 (c.ref r), c.Near p := by
  have hp : ∀ᶠ p in 𝓝 (c.ref r), ∀ i j,
      |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rw [← c.base.dist, ← Price.d_pull]
    exact eventually_abs _ (Price.continuous_d i j) (pow_pos r.hpos _)
  have h : ∀ᶠ p in 𝓝 (c.ref r), ∀ W ∈ c.L, r.h * p.pull (far r) W ≤ c.price W + c.η := by
    refine (eventually_all_finset _).mpr fun W _ => ?_
    have cont : Continuous (fun p : Price K (Boundary ι r) => r.h * p.pull (far r) W) :=
      continuous_const.mul (Price.continuous_eval _)
    exact (cont.tendsto _).eventually (ge_mem_nhds (by rw [c.ref_remote]; exact lt_add_of_pos_right _ c.pos))
  filter_upwards [hp, eventually_abs (c.ref r) continuous_baseline (ε := 1/8) (by norm_num), h]
    with p hp' hb h'
  exact ⟨hp', hb, h'⟩

abbrev outline [Laws] [Geometry K] (r : Batch) : Outline c.H where
  B := Boundary ι r
  b := refPos r c.v
  unit := ⟨_, _, ref_unit ..⟩
  U := {p | c.Near p}
  nhds := c.nhds r
  β := baseline (c.ref r)
  nonneg := baseline_nonneg _
  C := budget ι r

/- Coefficient of allowed distance to designated anchor, in bin units. -/
def allowance : ℝ :=
  Fintype.card (Corner ι) * (extent c.v + 1) + c.price c.T

lemma allowance_nonneg : 0 ≤ c.allowance := by
  have := extent_nonneg c.v
  have := c.price.nonneg c.T
  unfold allowance; positivity

variable {c}

lemma Near.pins_bound [Laws] {p : Price K (Boundary ι r)} (h : c.Near p) (i) :
    p.width (pins i) ≤ r.h^2 * (Fintype.card (Corner ι) * (extent c.v + 1)) := by
  refine (Laws.width_star p _ (anchor r i.val)).trans ?_
  calc
    _ ≤ ∑ _ : Corner ι, (r.h^2 * extent c.v + r.h^2) := by
      apply sum_le_sum
      intro z _
      refine (sub_le_iff_le_add'.mp (abs_le.mp (h.pairs _ _)).2).trans ?_
      exact add_le_add (ref_pins c.v i z)
        (pow_le_pow_of_le_one r.hpos.le r.h_le (by decide : 2 ≤ 3))
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

lemma Near.close [Laws] {q : Price K (Sites ι r b)} (h : c.Near (q.pull Sum.inl))
    (low : q (scaffold K ι r b).obj ≤
      J ι r b * (baseline (q.pull Sum.inl) + c.price c.T)) (x : Hidden ι r b) :
    q.d (.inr x) (.inl (mark r b x.val)) ≤ r.h^2 * c.allowance := by
  let i : Cell ι r := ⟨_, cell_box b.pos x.2⟩
  have w : q.width (span b i) ≤ r.h^2 * c.allowance := by
    rw [allowance, mul_add]
    exact (sub_le_iff_le_add'.mp (width_gap q low i)).trans (add_le_add (h.pins_bound _) le_rfl)
  change q.d _ (.inl (anchor r i.val)) ≤ _
  rw [← pins_zero]
  exact (Laws.d_width q (span b i) (.inr ⟨x, rfl⟩) (.inl boxZero)).trans w

lemma Near.net {X : Type} [MetricSpace X] {p : Price K X} (e : p.d = dist)
    {A : Boundary ι r → X} (h : c.Near (p.pull A)) : Net c.v A := by
  intro a b
  rw [← e, ← Price.d_pull]
  exact h.pairs ..

end Challenge

/- ### Smoothing controls prices -/

def stencil {ι X : Type} (g : Mesh ι X) (x : ι → ℕ) : ι → X :=
  fun i => g (x + step i 1)

variable {X : Type}

/- Fill in hidden positions. -/
def fill (b) (A : Boundary ι r → X) (g : Mesh ι X) : Sites ι r b → X :=
  Sum.elim A (fun x => g x.val)

lemma tile_fill [Nonempty ι] (p : Price K X)
    (A : Boundary ι r → X) (g : Mesh ι X) (x : Tile ι r b) (T) :
    p.pull (fill b A g) ((device K ι r b).place x T) =
      p.pull (stencil g x.val) T := by
  rw [Device.place, Price.pull_apply, Obj.map_map]
  rfl

open CAT

variable [Laws] [Geometry K] [MetricSpace X] [Space X] {p : Price K X}

lemma Smooth.sum (e : p.d = dist) {l m n : ℕ} {f g : Mesh ι X}
    (h : Smooth l f g) (hm : m+l ≤ n) (T) :
    ∑ x ∈ grid ι m, p.pull (stencil g x) T ≤
      ∑ x ∈ grid ι n, p.pull (stencil f x) T := by
  refine h (fun g => (∑ x ∈ grid ι m, p.pull (stencil g x) T) ≤
      ∑ x ∈ grid ι n, p.pull (stencil f x) T) ?_ ?_
  · intro y hy
    calc
      _ = ∑ z ∈ (grid ι m).image (· + y), p.pull (stencil f z) T := by
        rw [sum_image (fun _ _ _ _ he => add_right_cancel he)]
        refine sum_congr rfl fun x _ => ?_
        rw [show stencil (fun t => f (t + y)) x = stencil f (x+y) from
          funext fun i => congrArg f (add_right_comm ..)]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Price.nonneg ..)
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        exact mem_grid.mpr fun i =>
          (add_lt_add_of_lt_of_le (mem_grid.mp hx i) (mem_box.mp hy i)).trans_le hm
  · intro u v hu hv
    refine (sum_le_sum (fun x _ =>
      Geodesic.chord p e (stencil u x) (stencil v x) halfTime T)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, coe_halfTime]
    linarith only [hu, hv]

omit [Laws] [Geometry K] [MetricSpace X] [Space X] in
lemma boundary_fill (b) (A : Boundary ι r → X) (g : Mesh ι X) :
    (p.pull (fill b A g)).pull Sum.inl = p.pull A :=
  (Price.pull_comp ..).symm

lemma Smooth.expense (e : p.d = dist) {A : Boundary ι r → X} {g}
    (h : Smooth b.n (A ∘ mark r b) g) :
    p.pull (fill b A g) (scaffold K ι r b).obj ≤
      J ι r b * baseline (p.pull A) := by
  refine h (fun g => p.pull (fill b A g) _ ≤ _) ?_ ?_
  · intro y hy
    rw [← boundary_fill b A (fun x => (A ∘ mark r b) (x+y))]
    apply expense_le
    intro c
    rw [boundary_fill, Price.width_pull, Price.width_pull]
    apply Laws.width_mono
    rintro _ ⟨z|x, rfl⟩
    · exact ⟨z, rfl⟩
    · obtain ⟨z, hz, eq⟩ := cell_add b.pos x.val.val hy
      refine ⟨⟨z, hz⟩, ?_⟩
      change A (anchor r (c.val + z)) = A (anchor r (cell b.n (x.val.val+y)))
      rw [eq, x.property]
  · intro u v hu hv
    have eq : fill b A (mid u v) =
        fun i => chord (fill b A u i) (fill b A v i) halfTime := by
      ext i
      cases i with
      | inl i => exact (chord_same (A i) halfTime).symm
      | inr => rfl
    rw [eq]
    refine (Geodesic.chord p e ..).trans ?_
    rw [coe_halfTime]
    linarith only [hu, hv]

end OAI.NumberTheory.Transcendence.Schanuel.Cube

end
end

end

/- OAI/NumberTheory/Transcendence/Schanuel/Cube/Amplification.lean -/
section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice CAT Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical BigOperators

namespace Challenge

variable {K ι : Type} [Field K] [Fintype ι]

/- Requirements on coefficient A and coarse grid r. -/
structure Ready (c : Challenge K ι) (A : ℝ) (r : Batch) : Prop where
  nn : 0 ≤ A
  motion {X : Type} (p : Price K X) (f g : ι → X) {W} :
    W ∈ c.L → p.pull f W ≤ p.pull g W + (∑ i, p.d (f i) (g i)) * A
  pay : c.price c.T ≤ c.η ^ 2 * A
  small : Frame.billBound c.v (tol c.v c.allowance r.h) * A ≤ 1/4
  core :
    c.price c.T - 3/4 ≤ (1 - r.h) ^ Fintype.card ι * (c.price c.T - 1/2)

lemma prep [Laws] (c : Challenge K ι) : ∃ A r, Ready c A r := by
  choose m nn move using fun W : Obj K ι => obj_motion W
  let A := max (∑ W ∈ c.L, m W) (c.price c.T / c.η^2)
  let fee h := Frame.billBound c.v (tol c.v c.allowance h) * A
  let floor h := ((1:ℝ)-h) ^ Fintype.card ι * (c.price c.T - 1/2)
  have f₀ : fee 0 = 0 := by simp [fee, tol, Frame.billBound_zero]
  have hi : c.price c.T - 3/4 < floor 0 := by simp [floor]; norm_num
  have lim (f : ℝ → ℝ) (hf : Continuous f) :
      Tendsto (fun k => f (Batch.of k).h) atTop (𝓝 (f 0)) :=
    (hf.tendsto _).comp Batch.tendsto_h
  obtain ⟨k, hs, hc⟩ := (((lim fee (by
    unfold fee tol
    exact ((Frame.continuous_billBound c.v).comp (continuous_id.mul continuous_const)).mul continuous_const)).eventually
    (ge_mem_nhds (show fee 0 < 1/4 by rw [f₀]; norm_num))).and
    ((lim floor (by unfold floor; fun_prop)).eventually (le_mem_nhds hi))).exists
  refine ⟨A, Batch.of k, ⟨?_, ?_, ?_, hs, hc⟩⟩
  · exact (sum_nonneg (fun W _ => nn W)).trans (le_max_left ..)
  · intro X p f g W hW
    exact (move W p f g).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((single_le_sum (fun x _ => nn x) hW).trans (le_max_left ..))
      (sum_nonneg fun _ _ => p.d_nonneg ..)))
  · rw [← div_le_iff₀' (pow_pos c.pos _)]
    exact le_max_right ..

variable [Laws] [Geometry K] {c : Challenge K ι} {A : ℝ} {r b : Batch}

/- Microscopic prices on a regularized stencil, with small mean error. -/
lemma Ready.frame (ok : Ready c A r)
    {X : Type} [MetricSpace X] [Space X] {p : Price K X} (e : p.d = dist)
    {a : Boundary ι r → X} (near : c.Near (p.pull a))
    (D : Frame c.v r b (tol c.v c.allowance r.h) X)
    (hF : D.F = a ∘ far r) :
    ∃ err : (ι → ℕ) → ℝ, (∀ x, 0 ≤ err x) ∧
      (𝔼 x ∈ grid ι D.m, err x) ≤ 1/2 ∧
      ∀ x,
        c.price c.T ≤ N r b * p.pull (stencil D.g x) c.T + err x ∧
        ∀ W ∈ c.L, N r b * p.pull (stencil D.g x) W ≤ c.price W + err x := by
  refine ⟨fun x => 1/4 + D.bill x * A, fun x => add_nonneg (by norm_num)
    (mul_nonneg (D.bill_nonneg x) ok.nn), ?_, ?_⟩
  · rw [expect_add_distrib, expect_const (grid_nonempty D.m_pos), ← expect_mul]
    have := (mul_le_mul_of_nonneg_right D.bill_avg ok.nn).trans ok.small
    linarith only [this]
  intro x
  let q := p.scale (N r b) (by positivity)
  let f := stencil D.g x
  let g := D.y x
  -- Price upper bounds for the chord positions.
  have up W (hW : W ∈ c.L) : q.pull g W ≤ c.price W + c.η := by
    have t := Geodesic.chord p e (fun _ => D.g x) D.F (Frame.time r b) W
    rw [show p.pull (fun _ => D.g x) W = 0 from Laws.colocate .., mul_zero, zero_add] at t
    refine (mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ N r b by positivity)).trans ?_
    rw [← mul_assoc, Frame.n_mul_time, hF, Price.pull_comp]
    exact near.remote _ hW
  have d i j : q.d i j = N r b * dist i j := by rw [← e]; rfl
  have bill : (∑ i, q.d (f i) (g i)) * A ≤ D.bill x * A := by
    simp_rw [d]
    exact mul_le_mul_of_nonneg_right (D.loss_le_bill x) ok.nn
  constructor
  · change c.price c.T ≤ q.pull f c.T + _
    rcases le_total (D.bill x) (c.η^2) with small|big
    · -- The scaled-back chord configuration passes the finite test.
      have l : c.price c.T - 1/8 ≤ q.pull g c.T := by
        refine c.cert _ (fun i j => ?_) up
        rw [Price.d_pull, d]
        exact le_of_sq_le_sq (by rw [sq_abs]; exact (D.pair_le_bill x i j).trans small) c.pos.le
      have h := ok.motion q g f c.target
      simp_rw [show ∀ i, q.d (g i) (f i) = q.d (f i) (g i)
        from fun _ => (Geometry.wirelaws q).comm ..] at h
      linarith only [bill, l, h]
    · -- Outlier; charge the entire target.
      linarith only [ok.pay.trans (mul_le_mul_of_nonneg_right big ok.nn),
        (q.pull f).nonneg c.T]
  · intro W hW
    change q.pull f W ≤ _
    linarith only [ok.motion q f g hW, up W hW, c.le, bill]

variable [Nonempty ι]

omit [Laws] in
lemma tiles_real (r b : Batch) :
    (#(grid ι (N r b)):ℝ) = N r b * (J ι r b:ℝ) := by
  rw [← Fintype.card_coe]
  exact_mod_cast tiles (ι := ι) r b

omit [Laws] in
lemma core_real (r b : Batch) :
    (#(grid ι (Cube.core r b)):ℝ) =
      N r b * (J ι r b:ℝ) * (1-r.h)^Fintype.card ι := by
  rw [← tiles_real, card_grid, card_grid, Nat.cast_pow, Nat.cast_pow,
    ← mul_pow, ← core_div_N r b, mul_div_cancel₀ _ (by exact_mod_cast (N_pos ..).ne')]

omit [Nonempty ι] in
lemma hull (q : Price K (Sites ι r b)) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Space X) (p : Price K X)
      (a : Boundary ι r → X) (f : Mesh ι X),
      p.d = dist ∧ p.pull (fill b a f) = q := by
  obtain ⟨X, _, _, p, t, e, h⟩ := Geodesic.realize q
  let a := t ∘ Sum.inl
  let f x := t (.inr (clip _ x))
  refine ⟨X, inferInstance, inferInstance, p, a, f, e, ?_⟩
  have eq : fill b a f = t := by
    ext i
    cases i with
    | inl => rfl
    | inr x =>
      change t (.inr (clip _ x.val)) = _
      rw [clip_val]
  rwa [eq]

/- Tile lower bound given moderate scaffold excess. -/
lemma Ready.tile_bound (ok : Ready c A r) (q : Price K (Sites ι r b))
    (h : c.Near (q.pull Sum.inl))
    (cheap : q (scaffold K ι r b).obj ≤
      J ι r b * (baseline (q.pull Sum.inl) + c.price c.T)) :
    J ι r b * (c.price c.T - 3/4) ≤
      ∑ x : Tile ι r b, q ((device K ι r b).place x c.T) := by
  obtain ⟨X, _, _, p, a, f, e, rfl⟩ := hull q
  have near : c.Near (p.pull a) := by rwa [boundary_fill] at h
  have close : ∀ x ∈ box ι (N r b),
      dist (f x) (a (mark r b x)) ≤ r.h^2 * c.allowance := by
    intro x hx
    have t := h.close cheap (⟨x, hx⟩ : Hidden ι r b)
    rw [Price.d_pull, e] at t
    exact t
  obtain ⟨D, hm, hF, smooth⟩ := (near.net e).lower c.allowance_nonneg close
  obtain ⟨err, _, avg, good⟩ := ok.frame e near D hF
  let price x := p.pull (stencil D.g x) c.T
  have lo : c.price c.T - 1/2 ≤ N r b * 𝔼 x ∈ grid ι D.m, price x := by
    have hl := expect_le_expect (s := grid ι D.m) (fun x _ => (good x).1)
    rw [expect_const (grid_nonempty D.m_pos), expect_add_distrib, ← mul_expect] at hl
    exact sub_le_iff_le_add.mpr (hl.trans (add_le_add le_rfl avg))
  calc
    _ ≤ J ι r b * ((1-r.h)^Fintype.card ι * (N r b * 𝔼 x ∈ grid ι D.m, price x)) :=
      mul_le_mul_of_nonneg_left (ok.core.trans
        (mul_le_mul_of_nonneg_left lo (pow_nonneg (sub_nonneg.mpr r.h_le) _))) (by positivity)
    _ = ∑ x ∈ grid ι D.m, price x := by
      rw [← card_mul_expect, hm, core_real]
      ring
    _ ≤ ∑ x ∈ grid ι (N r b), p.pull (stencil f x) c.T :=
      smooth.sum e (by rw [hm, core_L]) c.T
    _ = _ := by
      rw [← sum_attach]
      exact sum_congr rfl fun x _ => (tile_fill p a f x c.T).symm

lemma Ready.lower (ok : Ready c A r) (q : Price K (Sites ι r b))
    (h : c.Near (q.pull Sum.inl)) :
    J ι r b * (baseline (c.ref r) + c.price c.T - 1) ≤
      q (scaffold K ι r b).obj + ∑ x : Tile ι r b, q ((device K ι r b).place x c.T) := by
  have est := (abs_le.mp h.estimate).1
  rcases le_total (q (scaffold K ι r b).obj)
      (J ι r b * (baseline (q.pull Sum.inl) + c.price c.T)) with cheap|expensive
  · refine le_trans ?_ (add_le_add (expense_ge q) (ok.tile_bound q h cheap))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [est]) (by positivity)
  · refine le_add_of_le_of_nonneg (le_trans ?_ expensive) (sum_nonneg fun _ _ => q.nonneg _)
    exact mul_le_mul_of_nonneg_left (by linarith only [est]) (by positivity)

lemma Ready.good (ok : Ready c A r) (b) :
    Good (c.outline r) c.v c.T c.L (device K ι r b) where
  sparse := sparse ..
  rough f p := rough f p
  lower := ok.lower
  upper := by
    intro B' _ f q h
    change Boundary ι r → B' at f
    change c.Near (q.pull f) at h
    have : Nonempty B' := ⟨f (anchor r 0)⟩
    obtain ⟨X, _, _, p, k, e, rfl⟩ := Geodesic.realize q
    rw [← Price.pull_comp] at h
    obtain ⟨D, hm, hF, smooth⟩ := (h.net e).upper b c.allowance_nonneg
    obtain ⟨err, nn, avg, good⟩ := ok.frame e h D hF
    let F : B' ⊕ Hidden ι r b → X := Sum.elim k (fun x => D.g x.val)
    refine ⟨p.pull F, (Price.pull_comp ..).symm, ?_⟩
    have eq : (p.pull F).pull (Sum.map f id) = p.pull (fill b (k ∘ f) D.g) := by
      rw [← Price.pull_comp]
      congr 1
      funext i
      cases i <;> rfl
    rw [eq]
    refine ⟨?_, fun x : Tile ι r b => err x.val, fun x => nn _, ?_, ?_⟩
    · refine (smooth.expense e).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      change _ ≤ baseline (c.ref r) + 1
      linarith only [(abs_le.mp h.estimate).2]
    · refine le_trans (sum_attach (grid ι (N r b)) err).le ?_
      change _ ≤ (N r b : ℝ) * (J ι r b:ℝ)
      rw [← tiles_real, ← hm, ← card_mul_expect]
      exact mul_le_of_le_one_right (by positivity) (avg.trans (by norm_num))
    · intro x W hW
      rw [tile_fill]
      exact (good x.val).2 W hW

lemma wins (c : Challenge K ι) : c.Won := by
  obtain ⟨_, r, ok⟩ := prep c
  refine ⟨c.outline r, fun t => ?_⟩
  obtain ⟨b, hb⟩ := Batch.exists_ge t
  exact ⟨device K ι r b, hb.trans (n_le_N ..), ok.good b⟩

end Challenge

/- Assembly step: cube amplifier. -/
theorem of_estimates [Laws] : Amplification := by
  intro K _ _ e
  have := Geodesic.geometry e
  obtain ⟨H, h⟩ := base (K := K)
  exact ⟨H, h.dist, reduction Challenge.wins h, h.profile e⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cube

end
