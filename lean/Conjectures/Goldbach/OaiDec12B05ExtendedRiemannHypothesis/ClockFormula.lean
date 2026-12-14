import Mathlib.LinearAlgebra.Matrix.Module
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ClockWindow
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ResonanceGeometry

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/Rigid.lean -/
section

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum

open RigidApprox

/- Rigid approximation of a momentum `P` by points in the plane. -/
def rigid (P : Momentum) : Filter Plane :=
  approx (fun u x ↦ (of x).coord u) P.coord

theorem tendsto_rigid_iff {α : Type*} {l : Filter α} {f : α → Plane} {P : Momentum} :
    Tendsto f l P.rigid ↔
      ∀ u, Tendsto (fun x ↦ (of (f x)).coord u) l (atValue (P.coord u)) :=
  tendsto_approx

theorem tendsto_rigid_coord (P : Momentum) (u : Plane) :
    Tendsto (fun x ↦ (of x).coord u) P.rigid (atValue (P.coord u)) :=
  tendsto_rigid_iff.mp tendsto_id u

/- Rigid approximation strengthens ordinary approximation. -/
theorem tendsto_rigid_of (P : Momentum) : Tendsto of P.rigid (𝓝 P) :=
  tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun u ↦
    (P.tendsto_rigid_coord u).mono_right (atValue_le _))

private theorem exists_tendsto_range {α X : Type*} [TopologicalSpace X] {f : α → X} {x : X}
    (h : x ∈ closure (Set.range f)) : ∃ l, l.NeBot ∧ Tendsto f l (𝓝 x) := by
  refine ⟨comap f (𝓝 x), comap_neBot_iff.mpr fun u hu ↦ ?_, tendsto_comap⟩
  obtain ⟨_, hy, y, rfl⟩ := mem_closure_iff_nhds.mp h u hu
  exact ⟨y, hy⟩

instance rigid_neBot (P : Momentum) : P.rigid.NeBot := by
  obtain ⟨l, _, hl⟩ := exists_tendsto_range P.prop
  exact approx_neBot (innerₗ Plane) (x := id) (l := l) (tendsto_pi_nhds.mp hl)

/- On a finite momentum the filter imposes exact equality. -/
theorem rigid_of (x : Plane) : (of x).rigid = pure x := by
  have h : ∀ᶠ y in (of x).rigid, ∀ i : Fin 2, y i = x i := by
    refine eventually_all.mpr fun i ↦ ?_
    let u : Plane := EuclideanSpace.single i 1
    filter_upwards [(tendsto_rigid_coord (of x) u).eventually (eventually_eq ⟪u,x⟫)] with y hy
    change (↑⟪u,y⟫ : EReal) = ↑⟪u,x⟫ at hy
    simpa [u, EuclideanSpace.inner_single_left] using hy
  apply (rigid_neBot _).le_pure_iff.mp
  rw [le_pure_iff]
  change ∀ᶠ y in (of x).rigid, y = x
  exact h.mono fun _ hy ↦ by ext i; exact hy i

/- Simultaneous rigid approximation for a family of linear images. -/
theorem exists_tendsto_rigid_family {E I : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (f : I → E →ₗ[ℝ] Plane) {l : Filter E} [l.NeBot] {P : I → Momentum}
    (h : ∀ i, Tendsto (fun x ↦ of (f i x)) l (𝓝 (P i))) :
    ∃ m : Filter E, m.NeBot ∧ ∀ i, Tendsto (f i) m (P i).rigid := by
  let obs (k : I × Plane) : E →ₗ[ℝ] ℝ := (innerₗ Plane k.2).comp (f k.1)
  refine ⟨approx (fun k x ↦ ↑(obs k x)) (fun k ↦ (P k.1).coord k.2),
    approx_neBot obs (x := id) (l := l) (fun k ↦ ?_), fun i ↦ tendsto_rigid_iff.mpr (fun u ↦ ?_)⟩
  · exact tendsto_pi_nhds.mp (tendsto_subtype_rng.mp (h k.1)) k.2
  · exact tendsto_obs (fun k x ↦ ↑(obs k x)) _ (i,u)

/- Simultaneous rigid approximation of summands and sum. -/
theorem SumsTo.exists_tendsto_rigid {P Q R : Momentum} (h : SumsTo P Q R) :
    ∃ l : Filter (Plane × Plane), l.NeBot ∧
      Tendsto Prod.fst l P.rigid ∧ Tendsto Prod.snd l Q.rigid ∧
      Tendsto (fun p ↦ p.1 + p.2) l R.rigid := by
  let f := LinearMap.fst ℝ Plane Plane
  let g := LinearMap.snd ℝ Plane Plane
  obtain ⟨l, hl, hnet⟩ := exists_tendsto_range h
  rw [nhds_prod_eq, nhds_prod_eq] at hnet
  let tri {α : Type} (a b c : α) : Option Bool → α
    | some false => a
    | some true => b
    | none => c
  have ht : ∀ i, Tendsto (fun x ↦ of (tri f g (f + g) i x)) l (𝓝 (tri P Q R i)) := by
    rintro (_ | (_ | _))
    · exact hnet.snd.snd
    · exact hnet.fst
    · exact hnet.snd.fst
  obtain ⟨m, hm, hm'⟩ := exists_tendsto_rigid_family _ ht
  exact ⟨m, hm, hm' (some false), hm' (some true), hm' none⟩

/- Simultaneous realization of predicates true in rigid approximation. -/
theorem SumsTo.realize {P Q R : Momentum} (h : SumsTo P Q R) {p q r : Plane → Prop}
    (hp : ∀ᶠ x in P.rigid, p x) (hq : ∀ᶠ y in Q.rigid, q y) (hr : ∀ᶠ z in R.rigid, r z) :
    ∃ x y : Plane, p x ∧ q y ∧ r (x + y) := by
  obtain ⟨l, _, hf, hg, hs⟩ := h.exists_tendsto_rigid
  obtain ⟨⟨x,y⟩, hxy⟩ :=
    ((hf.eventually hp).and ((hg.eventually hq).and (hs.eventually hr))).exists
  exact ⟨x, y, hxy⟩

/- A predicate whose truth is stable under rigid approximation. -/
def Stable (p : Momentum → Prop) : Prop :=
  ∀ P : Momentum, ∀ᶠ x in P.rigid, p (of x) ↔ p P

namespace Stable

variable {p q : Momentum → Prop}

theorem eventually {P : Momentum} (h : Stable p) (hp : p P) :
    ∀ᶠ x in P.rigid, p (of x) :=
  (h P).mono fun _ hx ↦ hx.mpr hp

/- For a stable predicate, universal truth can be checked on the plane. -/
theorem lift (h : Stable p) (hp : ∀ x : Plane, p (of x)) (P : Momentum) : p P := by
  obtain ⟨x, hx⟩ := (h P).exists
  exact hx.mp (hp x)

theorem const (r : Prop) : Stable (fun _ ↦ r) :=
  fun _ ↦ .of_forall fun _ ↦ .rfl

theorem congr (h : Stable p) (hpq : ∀ P, p P ↔ q P) : Stable q := by
  rwa [← show p = q from funext fun P ↦ propext (hpq P)]

theorem not (h : Stable p) : Stable (fun P ↦ ¬ p P) :=
  fun P ↦ (h P).mono fun _ hx ↦ not_congr hx

theorem and (hp : Stable p) (hq : Stable q) : Stable (fun P ↦ p P ∧ q P) :=
  fun P ↦ ((hp P).and (hq P)).mono fun _ h ↦ and_congr h.1 h.2

theorem or (hp : Stable p) (hq : Stable q) : Stable (fun P ↦ p P ∨ q P) :=
  fun P ↦ ((hp P).and (hq P)).mono fun _ h ↦ or_congr h.1 h.2

theorem imp (hp : Stable p) (hq : Stable q) : Stable (fun P ↦ p P → q P) :=
  fun P ↦ ((hp P).and (hq P)).mono fun _ h ↦ imp_congr h.1 h.2

theorem iff (hp : Stable p) (hq : Stable q) : Stable (fun P ↦ (p P ↔ q P)) :=
  fun P ↦ ((hp P).and (hq P)).mono fun _ h ↦ iff_congr h.1 h.2

theorem all {ι : Sort*} [Finite ι] {r : ι → Momentum → Prop}
    (h : ∀ i, Stable (r i)) : Stable (fun P ↦ ∀ i, r i P) :=
  fun P ↦ (eventually_all.mpr (fun i ↦ h i P)).mono fun _ hx ↦ forall_congr' hx

theorem ex {ι : Sort*} [Finite ι] {r : ι → Momentum → Prop}
    (h : ∀ i, Stable (r i)) : Stable (fun P ↦ ∃ i, r i P) :=
  fun P ↦ (eventually_all.mpr (fun i ↦ h i P)).mono fun _ hx ↦ exists_congr hx

theorem ball {ι : Type*} (s : Finset ι) {r : ι → Momentum → Prop}
    (h : ∀ i ∈ s, Stable (r i)) : Stable (fun P ↦ ∀ i ∈ s, r i P) :=
  (all (fun i : s ↦ h i i.prop)).congr (fun _ ↦ Subtype.forall)
end Stable

/- An observable whose comparisons to ordinary real numbers are stable.
Examples include linear coordinates and polytopal support functions. -/
structure StableObs (f : Momentum → EReal) : Prop where
  le (x : ℝ) : Stable (fun P ↦ f P ≤ ↑x)
  ge (x : ℝ) : Stable (fun P ↦ ↑x ≤ f P)

theorem stableObs_coord (u : Plane) : StableObs (fun P ↦ P.coord u) where
  le x P :=
    ((P.tendsto_rigid_coord u).eventually (eventually_cmp _ x)).mono (fun _ hx ↦ hx.1)
  ge x P :=
    ((P.tendsto_rigid_coord u).eventually (eventually_cmp _ x)).mono (fun _ hx ↦ hx.2)

theorem stableObs_s : StableObs s := stableObs_coord _
theorem stableObs_r : StableObs r := stableObs_coord _

namespace StableObs

variable {f g : Momentum → EReal}

theorem lt (h : StableObs f) (x : ℝ) : Stable (fun P ↦ f P < ↑x) :=
  (h.ge x).not.congr (fun _ ↦ not_le)

theorem gt (h : StableObs f) (x : ℝ) : Stable (fun P ↦ ↑x < f P) :=
  (h.le x).not.congr (fun _ ↦ not_le)

theorem eq (h : StableObs f) (x : ℝ) : Stable (fun P ↦ f P = ↑x) :=
  ((h.le x).and (h.ge x)).congr (fun _ ↦ le_antisymm_iff.symm)

theorem const (y : EReal) : StableObs (fun _ ↦ y) where
  le _ := Stable.const _
  ge _ := Stable.const _

theorem congr (h : StableObs f) (hfg : ∀ P, f P = g P) : StableObs g := by
  rwa [← funext hfg]

theorem max (hf : StableObs f) (hg : StableObs g) : StableObs (fun P ↦ max (f P) (g P)) where
  le x := ((hf.le x).and (hg.le x)).congr (fun _ ↦ max_le_iff.symm)
  ge x := ((hf.ge x).or (hg.ge x)).congr (fun _ ↦ le_max_iff.symm)

theorem min (hf : StableObs f) (hg : StableObs g) : StableObs (fun P ↦ min (f P) (g P)) where
  le x := ((hf.le x).or (hg.le x)).congr (fun _ ↦ min_le_iff.symm)
  ge x := ((hf.ge x).and (hg.ge x)).congr (fun _ ↦ le_min_iff.symm)

theorem finset_sup {ι : Type*} (s : Finset ι) {f : ι → Momentum → EReal}
    (h : ∀ i ∈ s, StableObs (f i)) : StableObs (fun P ↦ s.sup (fun i ↦ f i P)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sup_insert]
    exact (h i (by simp)).max (ih fun j hj ↦ h _ (by simp [hj]))

theorem finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → Momentum → EReal}
    (h : ∀ i ∈ s, StableObs (f i)) : StableObs (fun P ↦ s.sup' hs (fun i ↦ f i P)) :=
  (finset_sup s h).congr fun _ ↦ (Finset.sup'_eq_sup _ _).symm

end StableObs

/- Comparison of an inner product against a real threshold in rigid approximation. -/
theorem eventually_inner_le_iff (P : Momentum) (u : Plane) (b : ℝ) :
    ∀ᶠ x in P.rigid, ⟪u,x⟫ ≤ b ↔ P.coord u ≤ ↑b :=
  ((stableObs_coord u).le b P).mono fun _ h ↦ EReal.coe_le_coe_iff.symm.trans h

/- Comparison of an inner product against a real threshold in rigid approximation. -/
theorem eventually_inner_ge_iff (P : Momentum) (u : Plane) (b : ℝ) :
    ∀ᶠ x in P.rigid, b ≤ ⟪u,x⟫ ↔ ↑b ≤ P.coord u :=
  ((stableObs_coord u).ge b P).mono fun _ h ↦ EReal.coe_le_coe_iff.symm.trans h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Pitch.lean -/
section

/- # The geometry supplied as input to a clock job -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/- The geometry (sectors for the bit factor, anchor, and output, and holding polytopes for the
first two) supplied for one clock job. -/
structure Pitch (p : Params) where
  /- Sector for the bit factor. -/
  Ix : ClockSector
  /- Sector for the anchor. -/
  Iy : ClockSector
  /- Output sector. -/
  Iw : ClockSector
  triple : ClockTriple p.q p.M Ix Iy Iw
  /- Holding polytope for the bit and related signals. -/
  Ux : Cell
  /- Holding polytope for the anchor. -/
  Uy : Cell
  wx : ∀ P, ¬ Ix.interior P → p.Z * ‖P‖ ≤ Ux.support P
  wy : ∀ P, ¬ Iy.interior P → p.M ^ 10 * ‖P‖ ≤ Uy.support P

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Job.lean -/
section

/- # Inputs to a clock job

A job corresponds to a single packet, lane and bit. It includes multiple pad signals,
one for each chunk of the possible scale range. There is only one finite window in this version
of the construction; there is no need for a separate pad per window.

This file sets up common inputs (with separate predicates for the different assumptions) for
the integral construction, tag test and peel test. -/

section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

variable {K : Type} [Field K]

/- Input to a clock job with parameters `p`, over center labels `E`, with multiplier `γ`.
Ultimately `γ` will generate a power of the special prime over q. -/
structure Job (p : Params) (γ : 𝓞 K) (E : Type) extends Pitch p where
  /- Anchor. -/
  y : E → 𝓞 K
  /- Bit. -/
  bit : E → 𝓞 K
  /- Pad for each chunk. -/
  pad : Fin p.B → E → 𝓞 K
  bit_idem : ∀ e, bit e * bit e = bit e

namespace Job

variable {p : Params} {γ : 𝓞 K} {E E' : Type} (j : Job p γ E)

/- Low signal `γb + A`. -/
def low (i : Fin p.B) (e : E) : 𝓞 K := γ * j.bit e + j.pad i e

/- Integer signal for each letter. -/
def letter : Letter p.B → (E → 𝓞 K)
  | .bit => j.bit
  | .low i => j.low i
  | .pad i => j.pad i

/- Holdings supplied in the input. -/
def Held (T : View Plane E) : Prop :=
  T.center.HoldsOn j.Uy j.y ∧ ∀ l, T.center.HoldsOn j.Ux (j.letter l)

/- Input log widths. Here `η` is an allowance per Low letter (log scale of `γ`). -/
def Small (η : ℝ) : Prop :=
  (∀ e, WidthLE (j.y e) p.B) ∧
    ∀ (l : Letter p.B) e, WidthLE (j.letter l e) ((p.B : ℝ) ^ 3 + l.cost * η)

/- Output width target; only low signals charge `η`, and a correction with
many pads uses few of those. -/
def widthGoal (p : Params) (η : ℝ) : ℝ :=
  ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200

/- Pull back inputs along a map of labels. -/
def comap (f : E' → E) : Job p γ E' where
  toPitch := j.toPitch
  y := j.y ∘ f
  bit := j.bit ∘ f
  pad i := j.pad i ∘ f
  bit_idem _ := j.bit_idem _

@[simp]
theorem comap_letter (f : E' → E) (l : Letter p.B) :
    (j.comap f).letter l = j.letter l ∘ f := by
  cases l <;> rfl

variable {j} {η : ℝ} {T : View Plane E} {T' : View Plane E'}

theorem Small.comap (hj : j.Small η) (f : E' → E) : (j.comap f).Small η := by
  refine ⟨fun e => hj.1 _, fun l e => ?_⟩
  rw [comap_letter]
  exact hj.2 _ _

theorem Held.comap (hj : j.Held T) (f : E' → E) (hf : T.center.comap f ≤ T'.center) :
    (j.comap f).Held T' := by
  refine ⟨hj.1.pull hf, fun l => ?_⟩
  rw [comap_letter]
  exact (hj.2 l).pull hf

end Job

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/JobPeel.lean -/
section

/- # Postcondition of a job: peel -/

section
open NumberField OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job

variable {K : Type} [Field K] {p : Params} {γ : 𝓞 K} {E : Type}

/- Peel postcondition: in any context having the stated holdings of the pads (we will use the
context after adding low residue copies), the output of the job is known to the target profile.
This is for residue-class values at any depth. -/
def Peel (j : Job p γ E) (T : View Plane E) (r : E → 𝓞 K) : Prop :=
  ∀ (N : ℕ) [Fact (Nat.Prime p.q)] (red : 𝓞 K →+* ZMod (p.q ^ N)) (U : View Plane E),
    T.center ≤ U.center →
    (∀ i, U.center.Holds !₂[p.V, 0] (j.pad i)) →
    U.Knows p.q (red ∘ r) (fun P => max (P 0) 0)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Formula/Assemble.lean (part 1) -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Assemble the correction formula

Apply the calculus to the template term-by-term. We score_approx one round on
integer coefficients and one round on their sum. Finally we check the
mass and leaf estimates, taking more rounds than necessary for simplicity. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

open Window Series

variable (p : Setup)

/- Number of Newton rounds used to construct the formula. -/
def rounds : ℕ := p.B ^ 2

set_option maxRecDepth 10000 in
theorem covers : 2 * p.k < 2 ^ rounds p := by
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K false 5 1;
      let aux1_1 := @Rules.log_two_false;
      let aux1_2 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
      let aux1_3 : ℝ := ((↑p.B : ℝ) ^ 2 : ℝ);
      let aux1_4 : ℝ := @Rules.L false aux1_3;
      let aux1_5 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 2 rfl).2;
      let aux1_6 : ℝ := (Transcendence.Arith.Scl.Rules.L false 2 * (↑p.B : ℝ) ^ 2 : ℝ);
      let aux1_7 : ℝ := @Rules.L false aux1_6;
      let aux1_8 : ℝ := ((Nat.cast (p.B ^ 2) : ℝ) * Transcendence.Arith.Scl.Rules.L false (Nat.cast 2 : ℝ) : ℝ);
      let aux1_9 : ℝ := @Rules.L false aux1_8;
      let aux1_10 : ℝ := ((Nat.cast (p.B ^ 2) : ℝ) : ℝ);
      let aux1_11 : ℝ := (Transcendence.Arith.Scl.Rules.L false 2 * ((Nat.cast (p.B ^ 2) : ℝ) * 1) : ℝ);
      let aux1_12 : ℝ := Transcendence.Arith.Scl.Rules.L false 2 * 1;
      let aux1_13 : ℝ := ((Nat.cast (p.B ^ 2) : ℝ) * 1 : ℝ);
      let aux1_14 := @Monomial.Proof.single (@Rules.L false 2);
      let aux1_15 := @Monomial.Proof.single aux1_10;
      let aux1_16 := @Monomial.Proof.dist (@Rules.L false 2) aux1_10 aux1_3 aux1_8 aux1_6
          (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false 2 * (Nat.cast (p.B ^ 2) : ℝ) : ℝ)) aux1_8 aux1_11
          (@Monomial.Proof.merge (@Rules.L false 2) aux1_10 aux1_12 aux1_13 aux1_11 aux1_14 aux1_15 (@Monomial.Proof.takeL
          (@Rules.L false 2) 1 aux1_13 aux1_13 (@Monomial.Proof.left aux1_13))) (@Monomial.Proof.merge aux1_10
          (@Rules.L false 2) aux1_13 aux1_12 aux1_11 aux1_15 aux1_14 (@Monomial.Proof.takeR (@Rules.L false 2) aux1_13 1 aux1_13
          (@Monomial.Proof.right aux1_13)))) (@Monomial.Proof.rfl' aux1_6) (@Rules.nat_pow p.B 2);
      let aux1_17 : ℝ := @Rules.Scale.K false 2 1;
      let aux1_18 := @Rules.Scale.K2 false;
      let aux1_19 : ℝ := @Rules.Scale.K false 1000000 1;
      let aux1_20 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux1_21 : ℝ := @Rules.L false aux1_20;
      let aux1_22 := @Rules.Scale.nat 1000000;
      let aux1_23 : ℝ := @Rules.Scale.K false 15625 1;
      let aux1_24 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
      let aux1_25 := Params.bounds p.toParams;
      let aux1_26 := @Asym.natLe 1000000 p.q aux1_25.1.1;
      let aux1_27 := @Rules.Scale.linear aux1_20 1 false 1000000 0 aux1_22;
      let aux1_28 := show (((0 : ℝ)) : ℝ) < aux1_20 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux1_20 : ℝ) = (1000000 * 1) from aux1_27)];
      let aux1_29 := @Asym.natLe p.q p.B aux1_25.1.2.1;
      let aux1_30 := @chainSW ((0 : ℝ)) aux1_20 (((↑p.q : ℝ) : ℝ)) aux1_28 aux1_26;
      let aux1_31 : ℝ := @Rules.L false (@Rules.L false 2);
      let aux1_32 := @Rules.mul_rules false (@Rules.L false 2) aux1_3;
      let aux1_33 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_30 aux1_29;
      let aux1_34 := aux1_32.1 (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ 1 from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_1.1)]) (aux1_5.1 aux1_33);
      let aux1_35 : ℝ := (Real.exp (↑p.B : ℝ) : ℝ);
      let aux1_36 : ℝ := @Rules.L false aux1_35;
      let aux1_37 : ℝ := ((Nat.cast 2 : ℝ) ^ p.B ^ 2 : ℝ);
      let aux1_38 : ℝ := @Rules.L false aux1_37;
      let aux1_39 : ℝ := ((Nat.cast (2 ^ p.B ^ 2) : ℝ) : ℝ);
      let aux1_40 : ℝ := @Rules.L false aux1_39;
      let aux1_41 := @Rules.nat_pow 2 (p.B ^ 2);
      let aux1_42 : ℝ := ((Nat.cast (2 * (4 * p.m * p.B)) : ℝ) : ℝ);
      let aux1_43 : ℝ := @Rules.L false aux1_42;
      let aux1_44 : ℝ := ((Nat.cast 2 : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_45 : ℝ := @Rules.L false aux1_44;
      let aux1_46 := @Rules.nat_mul 2 (4 * p.m * p.B);
      let aux1_47 := (@Rules.pow_rules false (((Nat.cast 2 : ℝ) : ℝ)) (p.B ^ 2)).2;
      let aux1_48 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_49 : ℝ := @Rules.L false aux1_48;
      let aux1_50 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
      let aux1_51 : ℝ := @Rules.L false aux1_50;
      let aux1_52 := @Rules.nat_mul (4 * p.m) p.B;
      let aux1_53 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
      let aux1_54 : ℝ := @Rules.L false aux1_53;
      let aux1_55 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
      let aux1_56 : ℝ := @Rules.L false aux1_55;
      let aux1_57 : ℝ := @Rules.Scale.K false 4 1;
      let aux1_58 := @Asym.natNLt (2 * (4 * p.m * p.B)) (2 ^ p.B ^ 2) premise1;
      let aux1_59 := @chainSW ((0 : ℝ)) aux1_37 aux1_39 (aux1_47.1 (show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0
          (@Rules.Scale.nat 2))])) (@RealTerm.eqGe aux1_39 aux1_37 aux1_41);
      let aux1_60 : ℝ := @Rules.L false (((↑p.m : ℝ) : ℝ));
      let aux1_61 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
      let aux1_62 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
      let aux1_63 := @chainSW ((0 : ℝ)) aux1_61 (((↑p.m : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) aux1_62 aux1_61 (((@Rules.npowLit false
          (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux1_33) (@RealTerm.eqGe aux1_61 aux1_62 (@Rules.nat_pow p.B 500)))
          (@Asym.natLe (p.B ^ 500) p.m aux1_25.1.2.2.1);
      let aux1_64 := @Rules.Scale.left (((Nat.cast 2 : ℝ) : ℝ)) aux1_48 false 2 1 (@Rules.Scale.nat 2);
      let aux1_65 := show (((0 : ℝ)) : ℝ) < aux1_48 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_44
          from @chainSW ((0 : ℝ)) aux1_42 aux1_44 (@chainSW ((0 : ℝ)) aux1_39 aux1_42 aux1_59 aux1_58)
          (@RealTerm.eqLe aux1_42 aux1_44 aux1_46)), (show (aux1_44 : ℝ) = (2 * aux1_48)
          from @Rules.Scale.linear aux1_44 aux1_48 false 2 0 aux1_64)];
      show False from by
          have normalize0 := (show ((@Rules.L false 1) : ℝ) < (aux1_31 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L false 2))) from @Rules.compareLt false false false 0 1 1 (@Rules.L false 2) @Rules.one_rule
              (show (1 : ℝ) < (2 * (@Rules.L false 2)) from by linarith only [(show ((69 * 1) : ℝ) < (100 *
              (@Rules.L false 2)) from aux1_1.1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from
              (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((@Rules.L false 1) : ℝ) = ((0 : ℝ)) from @Rules.log_one_rule false),
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_1.1),
              (show (aux1_4 : ℝ) = (2 * aux1_2) from aux1_5.2.1), (show (aux1_9 : ℝ) = aux1_7
              from @Rules.compareEq false aux1_8 aux1_6 aux1_16), (show (aux1_17 : ℝ) = (@Rules.L false 2) from aux1_18),
              (show (aux1_21 : ℝ) = aux1_19 from @Rules.Scale.liftUnit false aux1_20 false 1000000 1 aux1_22),
              (show (aux1_19 : ℝ) = ((6 * aux1_17) + aux1_23) from @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl),
              (show (aux1_23 : ℝ) = (6 * aux1_0) from @Rules.Scale.Kpower false 15625 6 5 rfl),
              (show (aux1_21 : ℝ) ≤ aux1_24 from @liftLe false aux1_20 (((↑p.q : ℝ) : ℝ)) aux1_26 aux1_28),
              (show (aux1_24 : ℝ) ≤ aux1_2 from @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_29 aux1_30),
              (show (aux1_7 : ℝ) = (aux1_31 + aux1_4) from aux1_32.2.2.2.2.2.2.2.2.2.2.1 aux1_34), normalize0,
              (show (aux1_9 : ℝ) ≤ (aux1_2 + (2 * (@Rules.L false 2))) from @Rules.compareLe false false false 0 2 aux1_8
              (((↑p.B : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) aux1_6 aux1_8 aux1_34 (@RealTerm.eqGe aux1_8 aux1_6 aux1_16))
              (show (aux1_8 : ℝ) ≤ (4 * (((↑p.B : ℝ) : ℝ))) from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux1_1.2), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show (aux1_20 : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from aux1_26), (show ((((↑p.q : ℝ) : ℝ)) : ℝ) ≤ (((↑p.B : ℝ) : ℝ))
              from aux1_29), (show (aux1_20 : ℝ) = (1000000 * 1) from aux1_27),
              (show (aux1_36 : ℝ) = (((↑p.B : ℝ) : ℝ)) from (@Rules.exp_false (((↑p.B : ℝ) : ℝ))).2),
              (show (aux1_40 : ℝ) = aux1_38 from @Rules.compareEq false aux1_39 aux1_37 aux1_41),
              (show (aux1_43 : ℝ) = aux1_45 from @Rules.compareEq false aux1_42 aux1_44 aux1_46),
              (show (aux1_38 : ℝ) = aux1_8 from aux1_47.2.1), (show (aux1_49 : ℝ) = aux1_51
              from @Rules.compareEq false aux1_48 aux1_50 aux1_52), (show (aux1_54 : ℝ) = aux1_56
              from @Rules.compareEq false aux1_53 aux1_55 (@Rules.nat_mul 4 p.m)),
              (show (aux1_57 : ℝ) = (2 * aux1_17) from @Rules.Scale.Kpower false 4 2 2 rfl),
              (show (aux1_17 : ℝ) = (@Rules.L false 2) from aux1_18), (show ((65536 * aux1_2) : ℝ) < ((((↑p.B : ℝ) : ℝ)) +
              (1048576 * 1)) from ((@Rules.log_rules false (((↑p.B : ℝ) : ℝ))).2).1 ((@Rules.nat_rules p.B).1)),
              (show (aux1_40 : ℝ) ≤ aux1_43 from @liftLe false aux1_39 aux1_42 aux1_58 aux1_59),
              (show (aux1_60 : ℝ) ≤ aux1_36 from @liftLe false (((↑p.m : ℝ) : ℝ)) aux1_35 aux1_25.2.1 aux1_63),
              (show (aux1_56 : ℝ) = (aux1_60 + aux1_57) from (@Rules.Scale.lift false aux1_55 (((↑p.m : ℝ) : ℝ)) false 4 1
              (@Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4)) rfl).1 aux1_63),
              (show (aux1_45 : ℝ) = (aux1_49 + aux1_17) from (@Rules.Scale.lift false aux1_44 aux1_48 false 2 1 aux1_64 rfl).1
              aux1_65), (show (aux1_51 : ℝ) = (aux1_54 + aux1_2) from (((((((((((@Rules.mul_rules false aux1_53
              (((↑p.B : ℝ) : ℝ))).2).2).2).2).2).2).2).2).2).2).1 (@chainSW ((0 : ℝ)) aux1_48 aux1_50 aux1_65
              (@RealTerm.eqLe aux1_48 aux1_50 aux1_52)))]))]))

def total : Charge := ⟨2 * p.k, p.d - p.m, p.d, True⟩

set_option maxRecDepth 10000 in
private theorem base_bound : (p.base : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 8) := by
  unfold Setup.base
  simp only [Nat.cast_max]
  apply max_le
  · apply max_le
    · exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
          let aux1_1 : ℝ := ((↑p.B : ℝ) ^ 8 : ℝ);
          let aux1_2 : ℝ := @Rules.L false aux1_1;
          let aux1_3 : ℝ := (Real.exp ((↑p.B : ℝ) ^ 8) : ℝ);
          let aux1_4 : ℝ := @Rules.L false aux1_3;
          let aux1_5 := @Rules.exp_false aux1_1;
          let aux1_6 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
          let aux1_7 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
          let aux1_8 : ℝ := @Rules.L false aux1_7;
          let aux1_9 : ℝ := @Rules.Scale.K false 1000000 1;
          let aux1_10 : ℝ := @Rules.Scale.K false 2 1;
          let aux1_11 := @Rules.log_two_false.1;
          let aux1_12 : ℝ := @Rules.Scale.K false 15625 1;
          let aux1_13 : ℝ := @Rules.Scale.K false 5 1;
          let aux1_14 := @Rules.Scale.nat 1000000;
          let aux1_15 := Params.lower p.toParams;
          let aux1_16 := @Asym.natLe 1000000 p.q aux1_15.1;
          let aux1_17 := show (((0 : ℝ)) : ℝ) < aux1_7 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show (aux1_7 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_7 1 false 1000000 0 aux1_14)];
          show False from by linarith only [(show ((8589934592 * aux1_0) : ℝ) < (17180131353 * 1) from by linarith only [
              (show ((1073741824 * aux1_2) : ℝ) < (17180131353 * 1) from by linarith only [
              (show ((16384 * aux1_1) : ℝ) < (262169 * 1) from by linarith only [(show ((16384 * aux1_4) : ℝ) < (262169 * 1)
              from by linarith only [(show (aux1_3 : ℝ) < (100 * 1) from @chainSW aux1_3 (((Nat.cast 100 : ℝ) : ℝ)) (100 * 1)
              (@Asym.realNLe (((Nat.cast 100 : ℝ) : ℝ)) aux1_3 premise1) (@RealTerm.eqLe (((Nat.cast 100 : ℝ) : ℝ)) (100 * 1)
              (@Rules.Scale.linear (((Nat.cast 100 : ℝ) : ℝ)) 1 false 100 0 (@Rules.Scale.nat 100)))),
              (show ((65536 * aux1_4) : ℝ) < (aux1_3 + (1048576 * 1)) from ((@Rules.log_rules false aux1_3).2).1
              (@RealTerm.weaken ((0 : ℝ)) aux1_3 aux1_5.1))]), (show (aux1_4 : ℝ) = aux1_1 from aux1_5.2)]),
              (show ((65536 * aux1_2) : ℝ) < (aux1_1 + (1048576 * 1)) from ((@Rules.log_rules false aux1_1).2).1
              ((@Rules.powEvenRules (((↑p.B : ℝ) : ℝ)) 8 (@Rules.powEven 4)).1))]),
              (show (aux1_2 : ℝ) = (8 * aux1_0) from (((@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 8 rfl).2).2).1)]),
              (show ((3519 * 1) : ℝ) < (256 * aux1_6) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux1_8)
              from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux1_9) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * aux1_10) from by linarith only [(show ((69 * 1) : ℝ) < (100 *
              (@Rules.L false 2)) from aux1_11), (show (aux1_10 : ℝ) = (@Rules.L false 2) from @Rules.Scale.K2 false)]),
              (show ((61479 * 1) : ℝ) < (6400 * aux1_12) from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux1_13)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_11),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_13) from
              (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1)]), (show (aux1_12 : ℝ) = (6 * aux1_13)
              from @Rules.Scale.Kpower false 15625 6 5 rfl)]), (show (aux1_9 : ℝ) = ((6 * aux1_10) + aux1_12)
              from @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl)]),
              (show (aux1_8 : ℝ) = aux1_9 from @Rules.Scale.liftUnit false aux1_7 false 1000000 1 aux1_14)]),
              (show (aux1_8 : ℝ) ≤ aux1_6 from @liftLe false aux1_7 (((↑p.q : ℝ) : ℝ)) aux1_16 aux1_17)]),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_6 : ℝ) ≤ aux1_0
              from @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) (@Asym.natLe p.q p.B aux1_15.2.1)
              (@chainSW ((0 : ℝ)) aux1_7 (((↑p.q : ℝ) : ℝ)) aux1_17 aux1_16))]))
    · exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K false 5 1;
          let aux1_1 : ℝ := ((↑p.B : ℝ) ^ 4 : ℝ);
          let aux1_2 : ℝ := @Rules.L false aux1_1;
          let aux1_3 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
          let aux1_4 : ℝ := ((↑p.B : ℝ) ^ 8 : ℝ);
          let aux1_5 : ℝ := @Rules.L false aux1_4;
          let aux1_6 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 8 rfl).2;
          let aux1_7 : ℝ := @Rules.Scale.K false 1000000 1;
          let aux1_8 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
          let aux1_9 : ℝ := @Rules.L false aux1_8;
          let aux1_10 := @Rules.Scale.nat 1000000;
          let aux1_11 : ℝ := @Rules.Scale.K false 2 1;
          let aux1_12 : ℝ := @Rules.Scale.K false 15625 1;
          let aux1_13 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
          let aux1_14 := Params.lower p.toParams;
          let aux1_15 := @Asym.natLe 1000000 p.q aux1_14.1;
          let aux1_16 := show (((0 : ℝ)) : ℝ) < aux1_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show (aux1_8 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_8 1 false 1000000 0 aux1_10)];
          let aux1_17 := @Asym.natLe p.q p.B aux1_14.2.1;
          let aux1_18 := @chainSW ((0 : ℝ)) aux1_8 (((↑p.q : ℝ) : ℝ)) aux1_16 aux1_15;
          let aux1_19 : ℝ := ((Nat.cast (Fintype.card p.C) : ℝ) : ℝ);
          let aux1_20 : ℝ := @Rules.L false aux1_19;
          let aux1_21 : ℝ := (Real.exp ((↑p.B : ℝ) ^ 4) : ℝ);
          let aux1_22 : ℝ := @Rules.L false aux1_21;
          let aux1_23 : ℝ := ((Nat.cast (Fintype.card p.C) : ℝ) ^ 2 : ℝ);
          let aux1_24 := ((@Rules.npowLit false aux1_19 2 rfl).2).2;
          let aux1_25 : ℝ := ((Nat.cast (Fintype.card p.C ^ 2) : ℝ) : ℝ);
          let aux1_26 : ℝ := (Real.exp ((↑p.B : ℝ) ^ 8) : ℝ);
          let aux1_27 := @Rules.exp_false aux1_4;
          let aux1_28 := @Asym.realNLe aux1_25 aux1_26 premise1;
          let aux1_29 := @Rules.nat_pow (Fintype.card p.C) 2;
          let aux1_30 : ℝ := @Rules.L false aux1_26;
          let aux1_31 : ℝ := @Rules.L false aux1_25;
          let aux1_32 : ℝ := @Rules.L false aux1_23;
          show False from by
              have normalize0 := (show (aux1_5 : ℝ) ≤ (aux1_2 + ((↑(1 : ℕ) : ℝ) *
                  (@Rules.L false 2))) from @Rules.compareLe false false false 0 1 aux1_4 aux1_1 (aux1_6.1
                  (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_18 aux1_17))
                  (show (aux1_4 : ℝ) ≤ (2 * aux1_1) from by linarith only [(show (aux1_20 : ℝ) ≤ aux1_22
                  from @liftLe false aux1_19 aux1_21 p.cells (@RealTerm.notLe aux1_19 ((0 : ℝ)) (@revEq
                  (@RealTerm.le aux1_19 ((0 : ℝ))) aux1_23 ((0 : ℝ)) (aux1_24.2 ((@Rules.nat_rules (Fintype.card p.C)).1))
                  (@chainSW ((0 : ℝ)) aux1_25 aux1_23 (@chainWS ((0 : ℝ)) aux1_26 aux1_25
                  (@RealTerm.weaken ((0 : ℝ)) aux1_26 aux1_27.1) aux1_28) (@RealTerm.eqLe aux1_25 aux1_23 aux1_29))))),
                  (show (aux1_22 : ℝ) = aux1_1 from (@Rules.exp_false aux1_1).2), (show (aux1_30 : ℝ) = aux1_4 from aux1_27.2),
                  (show (aux1_31 : ℝ) = aux1_32 from @Rules.compareEq false aux1_25 aux1_23 aux1_29),
                  (show (aux1_32 : ℝ) = (2 * aux1_20) from aux1_24.1), (show (aux1_30 : ℝ) < aux1_31
                  from @liftLt false aux1_26 aux1_25 aux1_28 aux1_27.1)]))
              simp only [Nat.cast_zero, Nat.cast_one] at normalize0
              linarith only [(show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from
                  (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                  (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from @Rules.log_two_false.1),
                  (show (aux1_2 : ℝ) = (4 * aux1_3) from (((@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 4 rfl).2).2).1),
                  (show (aux1_5 : ℝ) = (8 * aux1_3) from aux1_6.2.1), (show (aux1_9 : ℝ) = aux1_7
                  from @Rules.Scale.liftUnit false aux1_8 false 1000000 1 aux1_10),
                  (show (aux1_7 : ℝ) = ((6 * aux1_11) + aux1_12) from @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl),
                  (show (aux1_11 : ℝ) = (@Rules.L false 2) from @Rules.Scale.K2 false),
                  (show (aux1_12 : ℝ) = (6 * aux1_0) from @Rules.Scale.Kpower false 15625 6 5 rfl),
                  (show (aux1_9 : ℝ) ≤ aux1_13 from @liftLe false aux1_8 (((↑p.q : ℝ) : ℝ)) aux1_15 aux1_16),
                  (show (aux1_13 : ℝ) ≤ aux1_3 from @liftLe false (((↑p.q : ℝ) : ℝ))
                  (((↑p.B : ℝ) : ℝ)) aux1_17 aux1_18), normalize0]))
  · exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K false 5 1;
        let aux1_1 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
        let aux1_2 := @Rules.log_two_false;
        let aux1_3 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
        let aux1_4 : ℝ := ((↑p.B : ℝ) ^ 8 : ℝ);
        let aux1_5 : ℝ := @Rules.L false aux1_4;
        let aux1_6 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 8 rfl).2;
        let aux1_7 : ℝ := ((Nat.cast (2 * p.B) : ℝ) : ℝ);
        let aux1_8 : ℝ := @Rules.L false aux1_7;
        let aux1_9 : ℝ := ((Nat.cast 2 : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_10 : ℝ := @Rules.L false aux1_9;
        let aux1_11 := @Rules.nat_mul 2 p.B;
        let aux1_12 : ℝ := @Rules.Scale.K false 2 1;
        let aux1_13 := @Rules.Scale.K2 false;
        let aux1_14 : ℝ := @Rules.Scale.K false 1000000 1;
        let aux1_15 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_16 : ℝ := @Rules.L false aux1_15;
        let aux1_17 := @Rules.Scale.nat 1000000;
        let aux1_18 := @Rules.Scale.liftUnit false aux1_15 false 1000000 1 aux1_17;
        let aux1_19 : ℝ := @Rules.Scale.K false 15625 1;
        let aux1_20 := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
        let aux1_21 := @Rules.Scale.Kpower false 15625 6 5 rfl;
        let aux1_22 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
        let aux1_23 := Params.bounds p.toParams;
        let aux1_24 := @Asym.natLe 1000000 p.q aux1_23.1.1;
        let aux1_25 := @Rules.Scale.linear aux1_15 1 false 1000000 0 aux1_17;
        let aux1_26 := show (((0 : ℝ)) : ℝ) < aux1_15 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux1_15 : ℝ) = (1000000 * 1) from aux1_25)];
        let aux1_27 := @liftLe false aux1_15 (((↑p.q : ℝ) : ℝ)) aux1_24 aux1_26;
        let aux1_28 := @Asym.natLe p.q p.B aux1_23.1.2.1;
        let aux1_29 := @chainSW ((0 : ℝ)) aux1_15 (((↑p.q : ℝ) : ℝ)) aux1_26 aux1_24;
        let aux1_30 := @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_28 aux1_29;
        let aux1_31 := @Rules.Scale.left (((Nat.cast 2 : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) false 2 1 (@Rules.Scale.nat 2);
        let aux1_32 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_29 aux1_28;
        let aux1_33 : ℝ := ((Nat.cast (2 * p.B + 4) : ℝ) * Transcendence.Arith.Scl.Rules.L false (Nat.cast (2 *
            (4 * p.m * p.B) + 1) : ℝ) : ℝ);
        let aux1_34 : ℝ := @Rules.L false aux1_33;
        let aux1_35 : ℝ := ((Nat.cast (2 * p.B + 4) : ℝ) : ℝ);
        let aux1_36 : ℝ := @Rules.L false aux1_35;
        let aux1_37 : ℝ := ((Nat.cast (2 * (4 * p.m * p.B) + 1) : ℝ) : ℝ);
        let aux1_38 : ℝ := @Rules.L false aux1_37;
        let aux1_39 : ℝ := @Rules.L false aux1_38;
        let aux1_40 := (((((@Rules.mul_rules false aux1_35 aux1_38).2).2).2).2).2;
        let aux1_41 : ℝ := ((Nat.cast (2 * (4 * p.m * p.B) + 1) : ℝ) ^ (2 * p.B + 4) : ℝ);
        let aux1_42 : ℝ := @Rules.L false aux1_41;
        let aux1_43 : ℝ := ((Nat.cast ((2 * (4 * p.m * p.B) + 1) ^ (2 * p.B + 4)) : ℝ) : ℝ);
        let aux1_44 : ℝ := @Rules.L false aux1_43;
        let aux1_45 : ℝ := (Real.exp ((↑p.B : ℝ) ^ 8) : ℝ);
        let aux1_46 : ℝ := @Rules.L false aux1_45;
        let aux1_47 := @Rules.exp_false aux1_4;
        let aux1_48 := @liftLt false aux1_45 aux1_43 (@Asym.realNLe aux1_43 aux1_45 premise1) aux1_47.1;
        let aux1_49 := @Rules.compareEq false aux1_43 aux1_41 (@Rules.nat_pow (2 * (4 * p.m * p.B) + 1) (2 * p.B + 4));
        let aux1_50 := (((@Rules.pow_rules false aux1_37 (2 * p.B + 4)).2).2).1;
        let aux1_51 := @chainSW ((0 : ℝ)) aux1_42 aux1_33 (@chainSW ((0 : ℝ)) aux1_44 aux1_42 (@chainWS ((0 : ℝ)) aux1_46 aux1_44
            (@chainWW ((0 : ℝ)) aux1_4 aux1_46 ((@Rules.powEvenRules (((↑p.B : ℝ) : ℝ)) 8 (@Rules.powEven 4)).1)
            (@RealTerm.eqGe aux1_46 aux1_4 aux1_47.2)) aux1_48) (@RealTerm.eqLe aux1_44 aux1_42 aux1_49))
            (@RealTerm.eqLe aux1_42 aux1_33 aux1_50);
        let aux1_52 := @Rules.Scale.linear (((Nat.cast 4 : ℝ) : ℝ)) 1 false 4 0 (@Rules.Scale.nat 4);
        let aux1_53 := @Rules.nat_add (2 * p.B) 4;
        let aux1_54 : ℝ := (Real.exp (↑p.B : ℝ) : ℝ);
        let aux1_55 : ℝ := @Rules.L false aux1_54;
        let aux1_56 : ℝ := ((Nat.cast (2 * (4 * p.m * p.B)) : ℝ) : ℝ);
        let aux1_57 : ℝ := @Rules.L false aux1_56;
        let aux1_58 : ℝ := ((Nat.cast 2 : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_59 : ℝ := @Rules.L false aux1_58;
        let aux1_60 := @Rules.nat_mul 2 (4 * p.m * p.B);
        let aux1_61 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_62 : ℝ := @Rules.L false aux1_61;
        let aux1_63 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_64 : ℝ := @Rules.L false aux1_63;
        let aux1_65 := @Rules.nat_mul (4 * p.m) p.B;
        let aux1_66 : ℝ := ((↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
        let aux1_67 : ℝ := @Rules.L false aux1_66;
        let aux1_68 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
        let aux1_69 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
        let aux1_70 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
        let aux1_71 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
        let aux1_72 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
        let aux1_73 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
        let aux1_74 := @Monomial.Proof.single aux1_68;
        let aux1_75 := @Monomial.Proof.rfl' aux1_66;
        let aux1_76 := @Rules.nat_mul 4 p.m;
        let aux1_77 := @Monomial.Proof.dist (((↑p.B : ℝ) : ℝ)) aux1_68 aux1_69 aux1_63 aux1_66
            (@Monomial.Proof.join (((↑p.B : ℝ) * (Nat.cast (4 * p.m) : ℝ) : ℝ)) aux1_63 aux1_70
            (@Monomial.Proof.merge (((↑p.B : ℝ) : ℝ)) aux1_68 aux1_71 aux1_72 aux1_70 aux1_73 aux1_74
            (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_72 aux1_72 (@Monomial.Proof.left aux1_72)))
            (@Monomial.Proof.merge aux1_68 (((↑p.B : ℝ) : ℝ)) aux1_72 aux1_71 aux1_70 aux1_74 aux1_73
            (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_72 1 aux1_72 (@Monomial.Proof.right aux1_72)))) aux1_75 aux1_76;
        let aux1_78 : ℝ := @Rules.Scale.K false 4 1;
        let aux1_79 : ℝ := @Rules.L false (((↑p.m : ℝ) : ℝ));
        let aux1_80 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
        let aux1_81 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
        let aux1_82 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
        let aux1_83 := @Rules.nat_pow p.B 500;
        let aux1_84 := @chainSW ((0 : ℝ)) aux1_81 aux1_80 (aux1_82.1 aux1_32) (@RealTerm.eqGe aux1_80 aux1_81 aux1_83);
        let aux1_85 := @Asym.natLe (p.B ^ 500) p.m aux1_23.1.2.2.1;
        let aux1_86 := @chainSW ((0 : ℝ)) aux1_80 (((↑p.m : ℝ) : ℝ)) aux1_84 aux1_85;
        let aux1_87 : ℝ := @Rules.L false aux1_69;
        let aux1_88 := @Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4);
        let aux1_89 := @Rules.mul_rules false (((↑p.B : ℝ) : ℝ)) aux1_69;
        let aux1_90 := @Rules.Scale.linear aux1_69 (((↑p.m : ℝ) : ℝ)) false 4 0 aux1_88;
        let aux1_91 := show (((0 : ℝ)) : ℝ) < aux1_69 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ))
            from aux1_86), (show (aux1_69 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ))) from aux1_90)];
        let aux1_92 := @Rules.Scale.left (((Nat.cast 2 : ℝ) : ℝ)) aux1_61 false 2 1 (@Rules.Scale.nat 2);
        let aux1_93 : ℕ := 2 * (4 * p.m * p.B);
        let aux1_94 := @Rules.Scale.linear (((Nat.cast 1 : ℝ) : ℝ)) 1 false 1 0 (@Rules.Scale.nat 1);
        let aux1_95 := @Rules.nat_add aux1_93 1;
        let aux1_96 : ℝ := ((↑p.B : ℝ) * (↑p.m : ℝ) : ℝ);
        let aux1_97 : ℝ := @Rules.L false aux1_96;
        let aux1_98 := show ((3519 * 1) : ℝ) < (256 * aux1_3) from by linarith only [
            (show ((3519 * 1) : ℝ) < (256 * aux1_22) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux1_16)
            from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux1_14) from by linarith only [
            (show ((69 * 1) : ℝ) < (100 * aux1_12) from by linarith only [(show ((69 * 1) : ℝ) < (100 *
            (@Rules.L false 2)) from aux1_2.1), (show (aux1_12 : ℝ) = (@Rules.L false 2) from aux1_13)]),
            (show ((61479 * 1) : ℝ) < (6400 * aux1_19) from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux1_0)
            from by linarith only [(show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
            (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1)]),
            (show (aux1_19 : ℝ) = (6 * aux1_0) from aux1_21)]), (show (aux1_14 : ℝ) = ((6 * aux1_12) + aux1_19) from aux1_20)]),
            (show (aux1_16 : ℝ) = aux1_14 from aux1_18)]), (show (aux1_16 : ℝ) ≤ aux1_22 from aux1_27)]),
            (show (aux1_22 : ℝ) ≤ aux1_3 from aux1_30)];
        let aux1_99 : ℝ := @Rules.L false aux1_80;
        let aux1_100 : ℝ := @Rules.L false aux1_81;
        let aux1_101 := @Rules.mul_rules false (((↑p.B : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ));
        let aux1_102 := @Monomial.Proof.dist (((↑p.B : ℝ) : ℝ)) aux1_69 (4 * (((↑p.m : ℝ) : ℝ))) aux1_66 (4 * aux1_96) aux1_75
            (@Monomial.Proof.scale (((↑p.B : ℝ) : ℝ)) 4 (((↑p.m : ℝ) : ℝ)) aux1_96 (@Monomial.Proof.rfl' aux1_96)) aux1_90;
        show False from by
            have normalize0 := (show (aux1_36 : ℝ) ≤ (aux1_8 + ((↑(1 : ℕ) : ℝ) *
                (@Rules.L false 2))) from @Rules.compareLe false false false 0 1 aux1_35 aux1_7
                (show (((0 : ℝ)) : ℝ) < aux1_35 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ aux1_7 from
                (@Rules.nat_rules (2 * p.B)).1), (show (((0 : ℝ)) : ℝ) < (((Nat.cast 4 : ℝ) : ℝ)) from by linarith only [
                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((((Nat.cast 4 : ℝ) : ℝ)) : ℝ) = (4 * 1) from aux1_52)]),
                (show (aux1_35 : ℝ) = (aux1_7 + (((Nat.cast 4 : ℝ) : ℝ))) from aux1_53)])
                (show (aux1_35 : ℝ) ≤ (2 * aux1_7) from by linarith only [(show (aux1_35 : ℝ) = (aux1_7 +
                (((Nat.cast 4 : ℝ) : ℝ))) from aux1_53), (show ((((Nat.cast 4 : ℝ) : ℝ)) : ℝ) ≤ aux1_7 from by linarith only [
                (show ((((Nat.cast 4 : ℝ) : ℝ)) : ℝ) ≤ (4 * 1) from @RealTerm.eqLe (((Nat.cast 4 : ℝ) : ℝ)) (4 * 1) aux1_52),
                (show ((2000000 * 1) : ℝ) ≤ aux1_7 from @chainWW (2000000 * 1) aux1_9 aux1_7
                (show ((2000000 * 1) : ℝ) ≤ aux1_9 from by linarith only [(show ((1000000 * 1) : ℝ) ≤ (((↑p.B : ℝ) : ℝ))
                from @chainWW (1000000 * 1) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ))
                (@chainWW (1000000 * 1) aux1_15 (((↑p.q : ℝ) : ℝ)) (@RealTerm.eqGe aux1_15
                (1000000 * 1) aux1_25) aux1_24) aux1_28), (show (aux1_9 : ℝ) = (2 * (((↑p.B : ℝ) : ℝ)))
                from @Rules.Scale.linear aux1_9 (((↑p.B : ℝ) : ℝ)) false 2 0 aux1_31)]) (@RealTerm.eqGe aux1_7 aux1_9 aux1_11)),
                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])]))
            simp only [Nat.cast_zero, Nat.cast_one] at normalize0
            linarith only [(show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
                (show (aux1_5 : ℝ) = (8 * aux1_3) from aux1_6.2.1), (show (aux1_8 : ℝ) = aux1_10
                from @Rules.compareEq false aux1_7 aux1_9 aux1_11), (show (aux1_12 : ℝ) = (@Rules.L false 2) from aux1_13),
                (show (aux1_16 : ℝ) = aux1_14 from aux1_18), (show (aux1_14 : ℝ) = ((6 * aux1_12) + aux1_19) from aux1_20),
                (show (aux1_19 : ℝ) = (6 * aux1_0) from aux1_21), (show (aux1_16 : ℝ) ≤ aux1_22 from aux1_27),
                (show (aux1_22 : ℝ) ≤ aux1_3 from aux1_30), (show (aux1_10 : ℝ) = (aux1_3 + aux1_12) from
                (@Rules.Scale.lift false aux1_9 (((↑p.B : ℝ) : ℝ)) false 2 1 aux1_31 rfl).1 aux1_32),
                (show (aux1_34 : ℝ) = (aux1_36 + aux1_39) from aux1_40.2.2.2.2.2.1 aux1_51), normalize0,
                (show (aux1_5 : ℝ) < aux1_34 from @Rules.compareLt false false false 0 0 aux1_4 aux1_33 (aux1_6.1 aux1_32)
                (show (aux1_4 : ℝ) < aux1_33 from by linarith only [(show (aux1_46 : ℝ) = aux1_4 from aux1_47.2),
                (show (aux1_44 : ℝ) = aux1_42 from aux1_49), (show (aux1_42 : ℝ) = aux1_33 from aux1_50),
                (show (aux1_46 : ℝ) < aux1_44 from aux1_48)])), (show (aux1_39 : ℝ) ≤ (aux1_3 + (2 *
                (@Rules.L false 2))) from @Rules.compareLe false false false 0 2 aux1_38 (((↑p.B : ℝ) : ℝ))
                (@RealTerm.notLe aux1_38 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_38 ((0 : ℝ))) aux1_33 ((0 : ℝ)) (aux1_40.1
                ((@Rules.nat_rules (2 * p.B + 4)).1)) aux1_51)) (show (aux1_38 : ℝ) ≤ (4 * (((↑p.B : ℝ) : ℝ))) from by
                have normalize0 := (show (aux1_38 : ℝ) ≤ (aux1_57 + ((↑(1 : ℕ) : ℝ) *
                    (@Rules.L false 2))) from @Rules.compareLe false false false 0 1 aux1_37 aux1_56
                    (show (((0 : ℝ)) : ℝ) < aux1_37 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ aux1_56 from
                    (@Rules.nat_rules aux1_93).1), (show (((0 : ℝ)) : ℝ) < (((Nat.cast 1 : ℝ) : ℝ))
                    from @chainSW ((0 : ℝ)) 1 (((Nat.cast 1 : ℝ) : ℝ)) @Rules.one_rule
                    (@RealTerm.eqGe (((Nat.cast 1 : ℝ) : ℝ)) 1 aux1_94)), (show (aux1_37 : ℝ) = (aux1_56 +
                    (((Nat.cast 1 : ℝ) : ℝ))) from aux1_95)]) (show (aux1_37 : ℝ) ≤ (2 * aux1_56) from by linarith only [
                    (show (aux1_37 : ℝ) = (aux1_56 + (((Nat.cast 1 : ℝ) : ℝ))) from aux1_95),
                    (show ((((Nat.cast 1 : ℝ) : ℝ)) : ℝ) ≤ aux1_56 from by linarith only [
                    (show ((((Nat.cast 1 : ℝ) : ℝ)) : ℝ) ≤ 1 from @RealTerm.eqLe (((Nat.cast 1 : ℝ) : ℝ)) 1 aux1_94),
                    (show ((3602274304 * 1) : ℝ) < aux1_56 from @chainSW (3602274304 * 1) aux1_58 aux1_56
                    (show ((3602274304 * 1) : ℝ) < aux1_58 from by linarith only [
                    (show ((1801137152 * 1) : ℝ) < aux1_61 from @chainSW (1801137152 * 1) aux1_63 aux1_61
                    (@chainSW (1801137152 * 1) aux1_66 aux1_63 (show ((1801137152 * 1) : ℝ) < aux1_66 from by linarith only [
                    (show ((450284288 * 1) : ℝ) < aux1_96 from by linarith only [(show ((1763019 * 1) : ℝ) < (256 * aux1_97)
                    from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux1_3) from aux1_98),
                    (show ((439875 * 1) : ℝ) < (64 * aux1_79) from by linarith only [
                    (show ((439875 * 1) : ℝ) < (64 * aux1_99) from by linarith only [
                    (show ((439875 * 1) : ℝ) < (64 * aux1_100) from by linarith only [
                    (show ((3519 * 1) : ℝ) < (256 * aux1_3) from aux1_98), (show (aux1_100 : ℝ) = (500 * aux1_3)
                    from aux1_82.2.1)]), (show (aux1_99 : ℝ) = aux1_100 from @Rules.compareEq false aux1_80 aux1_81 aux1_83)]),
                    (show (aux1_99 : ℝ) ≤ aux1_79 from @liftLe false aux1_80 (((↑p.m : ℝ) : ℝ)) aux1_85 aux1_84)]),
                    (show (aux1_97 : ℝ) = (aux1_3 + aux1_79) from aux1_101.2.2.2.2.2.2.2.2.2.2.1 (aux1_101.1 aux1_32 aux1_86))]),
                    (show ((65536 * aux1_97) : ℝ) < (aux1_96 + (1048576 * 1)) from ((@Rules.log_rules false aux1_96).2).1
                    (show (((0 : ℝ)) : ℝ) ≤ aux1_96 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ aux1_66
                    from @chainWW ((0 : ℝ)) aux1_63 aux1_66 (@chainWW ((0 : ℝ)) aux1_61 aux1_63 ((@Rules.nat_rules
                    (4 * p.m * p.B)).1) (@RealTerm.eqLe aux1_61 aux1_63 aux1_65)) (@RealTerm.eqLe aux1_63 aux1_66 aux1_77)),
                    (show (aux1_66 : ℝ) = (4 * aux1_96) from aux1_102)]))]),
                    (show (aux1_66 : ℝ) = (4 * aux1_96) from aux1_102)]) (@RealTerm.eqGe aux1_63 aux1_66 aux1_77))
                    (@RealTerm.eqGe aux1_61 aux1_63 aux1_65)), (show (aux1_58 : ℝ) = (2 * aux1_61)
                    from @Rules.Scale.linear aux1_58 aux1_61 false 2 0 aux1_92)]) (@RealTerm.eqGe aux1_56 aux1_58 aux1_60)),
                    (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])]))
                simp only [Nat.cast_zero, Nat.cast_one] at normalize0
                linarith only [(show ((65536 * aux1_3) : ℝ) < ((((↑p.B : ℝ) : ℝ)) + (1048576 * 1))
                    from ((@Rules.log_rules false (((↑p.B : ℝ) : ℝ))).2).1 ((@Rules.nat_rules p.B).1)),
                    (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((100 *
                    (@Rules.L false 2)) : ℝ) < (70 * 1) from aux1_2.2), (show (aux1_15 : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from aux1_24),
                    (show ((((↑p.q : ℝ) : ℝ)) : ℝ) ≤ (((↑p.B : ℝ) : ℝ)) from aux1_28),
                    (show (aux1_15 : ℝ) = (1000000 * 1) from aux1_25), (show (aux1_55 : ℝ) = (((↑p.B : ℝ) : ℝ)) from
                    (@Rules.exp_false (((↑p.B : ℝ) : ℝ))).2), (show (aux1_57 : ℝ) = aux1_59
                    from @Rules.compareEq false aux1_56 aux1_58 aux1_60), (show (aux1_62 : ℝ) = aux1_64
                    from @Rules.compareEq false aux1_61 aux1_63 aux1_65), (show (aux1_64 : ℝ) = aux1_67
                    from @Rules.compareEq false aux1_63 aux1_66 aux1_77), (show (aux1_78 : ℝ) = (2 * aux1_12)
                    from @Rules.Scale.Kpower false 4 2 2 rfl), (show (aux1_12 : ℝ) = (@Rules.L false 2) from aux1_13),
                    (show (aux1_79 : ℝ) ≤ aux1_55 from @liftLe false (((↑p.m : ℝ) : ℝ)) aux1_54 aux1_23.2.1 aux1_86),
                    (show (aux1_87 : ℝ) = (aux1_79 + aux1_78) from (@Rules.Scale.lift false aux1_69
                    (((↑p.m : ℝ) : ℝ)) false 4 1 aux1_88 rfl).1 aux1_86), (show (aux1_67 : ℝ) = (aux1_3 + aux1_87)
                    from aux1_89.2.2.2.2.2.2.2.2.2.2.1 (aux1_89.1 aux1_32 aux1_91)),
                    (show (aux1_59 : ℝ) = (aux1_62 + aux1_12) from (@Rules.Scale.lift false aux1_58 aux1_61 false 2 1 aux1_92
                    rfl).1 (@chainSW ((0 : ℝ)) aux1_63 aux1_61 ((@Rules.mul_rules false aux1_68 (((↑p.B : ℝ) : ℝ))).1
                    (@chainSW ((0 : ℝ)) aux1_69 aux1_68 aux1_91 (@RealTerm.eqGe aux1_68 aux1_69 aux1_76)) aux1_32)
                    (@RealTerm.eqGe aux1_61 aux1_63 aux1_65))), normalize0]))]))

theorem capacity :
    ((p.base ^ (7 * rounds p + 13) : ℕ) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 16) := by
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((Nat.cast (7 * p.B ^ 2 + 13) : ℝ) : ℝ);
      let aux1_1 : ℝ := @Rules.L false aux1_0;
      let aux1_2 : ℝ := ((Nat.cast (7 * p.B ^ 2) : ℝ) : ℝ);
      let aux1_3 : ℝ := @Rules.L false aux1_2;
      let aux1_4 := @Rules.Scale.linear (((Nat.cast 13 : ℝ) : ℝ)) 1 false 13 0 (@Rules.Scale.nat 13);
      let aux1_5 := @Rules.nat_add (7 * p.B ^ 2) 13;
      let aux1_6 : ℝ := ((Nat.cast 7 : ℝ) * (Nat.cast (p.B ^ 2) : ℝ) : ℝ);
      let aux1_7 : ℝ := ((Nat.cast (p.B ^ 2) : ℝ) : ℝ);
      let aux1_8 : ℝ := ((↑p.B : ℝ) ^ 2 : ℝ);
      let aux1_9 : ℝ := @Rules.L false aux1_8;
      let aux1_10 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
      let aux1_11 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
      let aux1_12 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux1_13 : ℝ := @Rules.L false aux1_12;
      let aux1_14 : ℝ := @Rules.Scale.K false 1000000 1;
      let aux1_15 : ℝ := @Rules.Scale.K false 2 1;
      let aux1_16 := @Rules.log_two_false.1;
      let aux1_17 := @Rules.Scale.K2 false;
      let aux1_18 : ℝ := @Rules.Scale.K false 15625 1;
      let aux1_19 : ℝ := @Rules.Scale.K false 5 1;
      let aux1_20 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux1_21 := @Rules.Scale.Kpower false 15625 6 5 rfl;
      let aux1_22 := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
      let aux1_23 := @Rules.Scale.nat 1000000;
      let aux1_24 := @Rules.Scale.liftUnit false aux1_12 false 1000000 1 aux1_23;
      let aux1_25 := Params.lower p.toParams;
      let aux1_26 := @Asym.natLe 1000000 p.q aux1_25.1;
      let aux1_27 := show (((0 : ℝ)) : ℝ) < aux1_12 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux1_12 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_12 1 false 1000000 0 aux1_23)];
      let aux1_28 := @liftLe false aux1_12 (((↑p.q : ℝ) : ℝ)) aux1_26 aux1_27;
      let aux1_29 := @Asym.natLe p.q p.B aux1_25.2.1;
      let aux1_30 := @chainSW ((0 : ℝ)) aux1_12 (((↑p.q : ℝ) : ℝ)) aux1_27 aux1_26;
      let aux1_31 := @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_29 aux1_30;
      let aux1_32 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 2 rfl).2;
      let aux1_33 := @Rules.nat_pow p.B 2;
      let aux1_34 := @Rules.Scale.left (((Nat.cast 7 : ℝ) : ℝ)) aux1_7 false 7 1 (@Rules.Scale.nat 7);
      let aux1_35 := @Rules.nat_mul 7 (p.B ^ 2);
      let aux1_36 : ℝ := ((↑p.B : ℝ) ^ 8 : ℝ);
      let aux1_37 : ℝ := @Rules.L false aux1_36;
      let aux1_38 : ℝ := ((↑p.B : ℝ) ^ 16 : ℝ);
      let aux1_39 : ℝ := @Rules.L false aux1_38;
      let aux1_40 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 16 rfl).2;
      let aux1_41 : ℝ := @Rules.L false aux1_6;
      let aux1_42 : ℝ := @Rules.L false aux1_7;
      let aux1_43 : ℝ := @Rules.Scale.K false 7 1;
      let aux1_44 : ℝ := ((Nat.cast (7 * p.B ^ 2 + 13) : ℝ) * Transcendence.Arith.Scl.Rules.L false (↑p.base : ℝ) : ℝ);
      let aux1_45 : ℝ := @Rules.L false aux1_44;
      let aux1_46 : ℝ := ((↑p.base : ℝ) : ℝ);
      let aux1_47 : ℝ := @Rules.L false aux1_46;
      let aux1_48 : ℝ := @Rules.L false aux1_47;
      let aux1_49 := (((((@Rules.mul_rules false aux1_0 aux1_47).2).2).2).2).2;
      let aux1_50 : ℝ := ((↑p.base : ℝ) ^ (7 * p.B ^ 2 + 13) : ℝ);
      let aux1_51 : ℝ := @Rules.L false aux1_50;
      let aux1_52 : ℝ := ((Nat.cast (p.base ^ (7 * p.B ^ 2 + 13)) : ℝ) : ℝ);
      let aux1_53 : ℝ := @Rules.L false aux1_52;
      let aux1_54 : ℝ := (Real.exp ((↑p.B : ℝ) ^ 16) : ℝ);
      let aux1_55 : ℝ := @Rules.L false aux1_54;
      let aux1_56 := @Rules.exp_false aux1_38;
      let aux1_57 := @liftLt false aux1_54 aux1_52 (@Asym.realNLe aux1_52 aux1_54 premise1) aux1_56.1;
      let aux1_58 := @Rules.compareEq false aux1_52 aux1_50 (@Rules.nat_pow p.base (7 * p.B ^ 2 + 13));
      let aux1_59 := (((@Rules.pow_rules false aux1_46 (7 * p.B ^ 2 + 13)).2).2).1;
      let aux1_60 := @chainSW ((0 : ℝ)) aux1_51 aux1_44 (@chainSW ((0 : ℝ)) aux1_53 aux1_51 (@chainWS ((0 : ℝ)) aux1_55 aux1_53
          (@chainWW ((0 : ℝ)) aux1_38 aux1_55 ((@Rules.powEvenRules (((↑p.B : ℝ) : ℝ)) 16 (@Rules.powEven 8)).1)
          (@RealTerm.eqGe aux1_55 aux1_38 aux1_56.2)) aux1_57) (@RealTerm.eqLe aux1_53 aux1_51 aux1_58))
          (@RealTerm.eqLe aux1_51 aux1_44 aux1_59);
      let aux1_61 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_30 aux1_29;
      let aux1_62 : ℝ := (Real.exp ((↑p.B : ℝ) ^ 8) : ℝ);
      let aux1_63 : ℝ := @Rules.L false aux1_62;
      show False from by
          have normalize0 := (show (aux1_1 : ℝ) ≤ (aux1_3 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L false 2))) from @Rules.compareLe false false false 0 1 aux1_0 aux1_2
              (show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ aux1_2 from
              (@Rules.nat_rules (7 * p.B ^ 2)).1), (show (((0 : ℝ)) : ℝ) < (((Nat.cast 13 : ℝ) : ℝ)) from by linarith only [
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((((Nat.cast 13 : ℝ) : ℝ)) : ℝ) = (13 * 1) from aux1_4)]),
              (show (aux1_0 : ℝ) = (aux1_2 + (((Nat.cast 13 : ℝ) : ℝ))) from aux1_5)])
              (show (aux1_0 : ℝ) ≤ (2 * aux1_2) from by linarith only [(show (aux1_0 : ℝ) = (aux1_2 +
              (((Nat.cast 13 : ℝ) : ℝ))) from aux1_5), (show ((((Nat.cast 13 : ℝ) : ℝ)) : ℝ) ≤ aux1_2 from by linarith only [
              (show ((((Nat.cast 13 : ℝ) : ℝ)) : ℝ) ≤ (13 * 1) from @RealTerm.eqLe (((Nat.cast 13 : ℝ) : ℝ)) (13 * 1) aux1_4),
              (show ((5272064 * 1) : ℝ) < aux1_2 from @chainSW (5272064 * 1) aux1_6 aux1_2
              (show ((5272064 * 1) : ℝ) < aux1_6 from by linarith only [(show ((753152 * 1) : ℝ) < aux1_7
              from @chainSW (753152 * 1) aux1_8 aux1_7 (show ((753152 * 1) : ℝ) < aux1_8 from by linarith only [
              (show ((3519 * 1) : ℝ) < (128 * aux1_9) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux1_10)
              from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux1_11) from by linarith only [
              (show ((3519 * 1) : ℝ) < (256 * aux1_13) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux1_14)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux1_15) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_16),
              (show (aux1_15 : ℝ) = (@Rules.L false 2) from aux1_17)]), (show ((61479 * 1) : ℝ) < (6400 * aux1_18)
              from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux1_19) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_16),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_19) from aux1_20)]),
              (show (aux1_18 : ℝ) = (6 * aux1_19) from aux1_21)]), (show (aux1_14 : ℝ) = ((6 * aux1_15) + aux1_18)
              from aux1_22)]), (show (aux1_13 : ℝ) = aux1_14 from aux1_24)]), (show (aux1_13 : ℝ) ≤ aux1_11 from aux1_28)]),
              (show (aux1_11 : ℝ) ≤ aux1_10 from aux1_31)]), (show (aux1_9 : ℝ) = (2 * aux1_10) from aux1_32.2.1)]),
              (show ((65536 * aux1_9) : ℝ) < (aux1_8 + (1048576 * 1)) from ((@Rules.log_rules false aux1_8).2).1
              ((@Rules.powEvenRules (((↑p.B : ℝ) : ℝ)) 2 (@Rules.powEven 1)).1))]) (@RealTerm.eqGe aux1_7 aux1_8 aux1_33)),
              (show (aux1_6 : ℝ) = (7 * aux1_7) from @Rules.Scale.linear aux1_6 aux1_7 false 7 0 aux1_34)])
              (@RealTerm.eqGe aux1_2 aux1_6 aux1_35)), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [normalize0, (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_16),
              (show (aux1_37 : ℝ) = (8 * aux1_10) from (((@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 8 rfl).2).2).1),
              (show (aux1_39 : ℝ) = (16 * aux1_10) from aux1_40.2.1), (show (aux1_3 : ℝ) = aux1_41
              from @Rules.compareEq false aux1_2 aux1_6 aux1_35), (show (aux1_42 : ℝ) = aux1_9
              from @Rules.compareEq false aux1_7 aux1_8 aux1_33), (show (aux1_9 : ℝ) = (2 * aux1_10) from aux1_32.2.1),
              (show ((256 * aux1_43) : ℝ) ≤ (719 * (@Rules.L false 2)) from (@Rules.Scale.enclose false 7 256 718 719 rfl rfl).2),
              (show (aux1_13 : ℝ) = aux1_14 from aux1_24), (show (aux1_14 : ℝ) = ((6 * aux1_15) + aux1_18) from aux1_22),
              (show (aux1_15 : ℝ) = (@Rules.L false 2) from aux1_17), (show (aux1_18 : ℝ) = (6 * aux1_19) from aux1_21),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_19) from aux1_20), (show (aux1_13 : ℝ) ≤ aux1_11 from aux1_28),
              (show (aux1_11 : ℝ) ≤ aux1_10 from aux1_31), (show (aux1_45 : ℝ) = (aux1_1 + aux1_48)
              from aux1_49.2.2.2.2.2.1 aux1_60), (show (aux1_41 : ℝ) = (aux1_42 + aux1_43) from
              (@Rules.Scale.lift false aux1_6 aux1_7 false 7 1 aux1_34 rfl).1
              (@chainSW ((0 : ℝ)) aux1_8 aux1_7 (aux1_32.1 aux1_61) (@RealTerm.eqGe aux1_7 aux1_8 aux1_33))),
              (show (aux1_39 : ℝ) ≤ aux1_45 from @Rules.compareLe false false false 0 0 aux1_38 aux1_44 (aux1_40.1 aux1_61)
              (show (aux1_38 : ℝ) ≤ aux1_44 from by linarith only [(show (aux1_55 : ℝ) = aux1_38 from aux1_56.2),
              (show (aux1_53 : ℝ) = aux1_51 from aux1_58), (show (aux1_51 : ℝ) = aux1_44 from aux1_59),
              (show (aux1_55 : ℝ) < aux1_53 from aux1_57)])), (show (aux1_48 : ℝ) ≤ aux1_37
              from @Rules.compareLe false false false 0 0 aux1_47 aux1_36 (@RealTerm.notLe aux1_47 ((0 : ℝ)) (@revLe
              (@RealTerm.le aux1_47 ((0 : ℝ))) aux1_44 ((0 : ℝ)) (aux1_49.1 ((@Rules.nat_rules (7 * p.B ^ 2 + 13)).1)) aux1_60))
              (show (aux1_47 : ℝ) ≤ aux1_36 from by linarith only [(show (aux1_47 : ℝ) ≤ aux1_63
              from @liftLe false aux1_46 aux1_62 (base_bound p) (@chainSW ((0 : ℝ)) (((Nat.cast 100 : ℝ) : ℝ)) aux1_46
              (show (((0 : ℝ)) : ℝ) < (((Nat.cast 100 : ℝ) : ℝ)) from by linarith only [
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((((Nat.cast 100 : ℝ) : ℝ)) : ℝ) = (100 * 1)
              from @Rules.Scale.linear (((Nat.cast 100 : ℝ) : ℝ)) 1 false 100 0 (@Rules.Scale.nat 100))])
              (@Asym.natLe 100 p.base (Setup.base_ge p)))), (show (aux1_63 : ℝ) = aux1_36 from (@Rules.exp_false aux1_36).2)]))]))

theorem leaves_bound :
    ((p.base ^ (7 * rounds p + 13) * (total p).deg : ℕ) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 30) := by
  change ((p.base ^ (7 * rounds p + 13) * (2 * p.k) : ℕ) : ℝ) ≤ _
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K false 5 1;
      let aux1_1 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux1_2 := @Rules.log_two_false;
      let aux1_3 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
      let aux1_4 : ℝ := ((↑p.B : ℝ) ^ 16 : ℝ);
      let aux1_5 : ℝ := @Rules.L false aux1_4;
      let aux1_6 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 16 rfl).2;
      let aux1_7 : ℝ := @Rules.Scale.K false 2 1;
      let aux1_8 := @Rules.Scale.K2 false;
      let aux1_9 : ℝ := @Rules.Scale.K false 1000000 1;
      let aux1_10 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux1_11 : ℝ := @Rules.L false aux1_10;
      let aux1_12 := @Rules.Scale.nat 1000000;
      let aux1_13 := @Rules.Scale.liftUnit false aux1_10 false 1000000 1 aux1_12;
      let aux1_14 : ℝ := @Rules.Scale.K false 15625 1;
      let aux1_15 := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
      let aux1_16 := @Rules.Scale.Kpower false 15625 6 5 rfl;
      let aux1_17 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
      let aux1_18 := Params.bounds p.toParams;
      let aux1_19 := @Asym.natLe 1000000 p.q aux1_18.1.1;
      let aux1_20 := show (((0 : ℝ)) : ℝ) < aux1_10 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux1_10 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_10 1 false 1000000 0 aux1_12)];
      let aux1_21 := @liftLe false aux1_10 (((↑p.q : ℝ) : ℝ)) aux1_19 aux1_20;
      let aux1_22 := @chainSW ((0 : ℝ)) aux1_10 (((↑p.q : ℝ) : ℝ)) aux1_20 aux1_19;
      let aux1_23 : ℝ := ((Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) : ℝ);
      let aux1_24 : ℝ := @Rules.L false aux1_23;
      let aux1_25 : ℝ := (Real.exp ((↑p.B : ℝ) ^ 16) : ℝ);
      let aux1_26 : ℝ := @Rules.L false aux1_25;
      let aux1_27 : ℝ := ((Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) * (Nat.cast (2 * (4 * p.m * p.B)) : ℝ) : ℝ);
      let aux1_28 : ℝ := ((Nat.cast (2 * (4 * p.m * p.B)) : ℝ) : ℝ);
      let aux1_29 := ((((((@Rules.mul_rules false aux1_23 aux1_28).2).2).2).2).2).2;
      let aux1_30 : ℕ := 2 * (4 * p.m * p.B);
      let aux1_31 : ℝ := ((Nat.cast (p.base ^ (7 * rounds p + 13) * (2 * (4 * p.m * p.B))) : ℝ) : ℝ);
      let aux1_32 : ℝ := (Real.exp ((↑p.B : ℝ) ^ 30) : ℝ);
      let aux1_33 : ℝ := ((↑p.B : ℝ) ^ 30 : ℝ);
      let aux1_34 := @Rules.exp_false aux1_33;
      let aux1_35 := @Asym.realNLe aux1_31 aux1_32 premise1;
      let aux1_36 : ℕ := p.base ^ (7 * rounds p + 13);
      let aux1_37 := @Rules.nat_mul aux1_36 aux1_30;
      let aux1_38 := @chainSW ((0 : ℝ)) aux1_31 aux1_27 (@chainWS ((0 : ℝ)) aux1_32 aux1_31
          (@RealTerm.weaken ((0 : ℝ)) aux1_32 aux1_34.1) aux1_35) (@RealTerm.eqLe aux1_31 aux1_27 aux1_37);
      let aux1_39 := @liftLe false aux1_23 aux1_25 (capacity p) (@RealTerm.notLe aux1_23 ((0 : ℝ)) (@revLe
          (@RealTerm.le aux1_23 ((0 : ℝ))) aux1_27 ((0 : ℝ)) (@skipGuard (@RealTerm.le aux1_23 ((0 : ℝ)))
          (@RealTerm.le ((0 : ℝ)) aux1_28) (@RealTerm.le aux1_27 ((0 : ℝ))) aux1_29.1 ((@Rules.nat_rules aux1_30).1)) aux1_38));
      let aux1_40 : ℝ := (1000 * (↑p.q : ℝ) : ℝ);
      let aux1_41 := @Rules.Scale.left 1000 (((↑p.q : ℝ) : ℝ)) false 1000 1 (@Rules.Scale.nat 1000);
      let aux1_42 : ℝ := (Real.exp (↑p.B : ℝ) : ℝ);
      let aux1_43 : ℝ := @Rules.L false aux1_42;
      let aux1_44 := (@Rules.exp_false (((↑p.B : ℝ) : ℝ))).2;
      let aux1_45 := (@Rules.exp_false aux1_4).2;
      let aux1_46 : ℝ := @Rules.L false aux1_32;
      let aux1_47 : ℝ := @Rules.L false aux1_31;
      let aux1_48 : ℝ := @Rules.L false aux1_27;
      let aux1_49 := @Rules.compareEq false aux1_31 aux1_27 aux1_37;
      let aux1_50 : ℝ := @Rules.L false aux1_28;
      let aux1_51 : ℝ := ((Nat.cast 2 : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_52 : ℝ := @Rules.L false aux1_51;
      let aux1_53 := @Rules.nat_mul 2 (4 * p.m * p.B);
      let aux1_54 := @Rules.compareEq false aux1_28 aux1_51 aux1_53;
      let aux1_55 : ℝ := ((↑p.base : ℝ) ^ (7 * rounds p + 13) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_56 : ℝ := @Rules.L false aux1_55;
      let aux1_57 : ℝ := ((↑p.base : ℝ) ^ (7 * rounds p + 13) * ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ)) : ℝ);
      let aux1_58 : ℝ := @Rules.L false aux1_57;
      let aux1_59 : ℝ := ((↑p.base : ℝ) ^ (7 * rounds p + 13) : ℝ);
      let aux1_60 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_61 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
      let aux1_62 := @Monomial.Proof.rfl' aux1_55;
      let aux1_63 := @Monomial.Proof.dist aux1_59 aux1_60 aux1_61 aux1_55 aux1_57 aux1_62 (@Monomial.Proof.rfl' aux1_57)
          (@Rules.nat_mul (4 * p.m) p.B);
      let aux1_64 := @Rules.compareEq false aux1_55 aux1_57 aux1_63;
      let aux1_65 : ℝ := ((↑p.B : ℝ) * (↑p.base : ℝ) ^ (7 * rounds p + 13) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
      let aux1_66 : ℝ := @Rules.L false aux1_65;
      let aux1_67 : ℝ := ((↑p.B : ℝ) * (↑p.base : ℝ) ^ (7 * rounds p + 13) : ℝ);
      let aux1_68 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
      let aux1_69 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
      let aux1_70 : ℝ := ((↑p.B : ℝ) * ((↑p.base : ℝ) ^ (7 * rounds p + 13) * ((Nat.cast (4 * p.m) : ℝ) * 1)) : ℝ);
      let aux1_71 : ℝ := ((↑p.B : ℝ) * ((↑p.base : ℝ) ^ (7 * rounds p + 13) * 1) : ℝ);
      let aux1_72 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
      let aux1_73 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
      let aux1_74 : ℝ := ((↑p.base : ℝ) ^ (7 * rounds p + 13) * 1 : ℝ);
      let aux1_75 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
      let aux1_76 := @Monomial.Proof.single aux1_59;
      let aux1_77 := @Monomial.Proof.single aux1_68;
      let aux1_78 : ℝ := ((↑p.base : ℝ) ^ (7 * rounds p + 13) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
      let aux1_79 := @Monomial.Proof.takeL aux1_59 1 aux1_72 aux1_72 (@Monomial.Proof.left aux1_72);
      let aux1_80 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
      let aux1_81 := @Monomial.Proof.rfl' aux1_65;
      let aux1_82 := @Rules.nat_mul 4 p.m;
      let aux1_83 := @Monomial.Proof.dist aux1_67 aux1_68 aux1_69 aux1_57 aux1_65
          (@Monomial.Proof.join (((↑p.B : ℝ) * (↑p.base : ℝ) ^ (7 * rounds p + 13) * (Nat.cast
          (4 * p.m) : ℝ) : ℝ)) aux1_57 aux1_70 (@Monomial.Proof.merge aux1_67 aux1_68 aux1_71 aux1_72 aux1_70
          (@Monomial.Proof.merge (((↑p.B : ℝ) : ℝ)) aux1_59 aux1_73 aux1_74 aux1_71 aux1_75 aux1_76
          (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_74 aux1_74 (@Monomial.Proof.left aux1_74))) aux1_77
          (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) aux1_74 aux1_72 aux1_78 aux1_79))
          (@Monomial.Proof.merge aux1_59 aux1_61 aux1_74 aux1_80 aux1_70 aux1_76
          (@Monomial.Proof.merge aux1_68 (((↑p.B : ℝ) : ℝ)) aux1_72 aux1_73 aux1_80 aux1_77 aux1_75
          (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_72 1 aux1_72 (@Monomial.Proof.right aux1_72)))
          (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_74 aux1_72 aux1_78 aux1_79))) aux1_81 aux1_82;
      let aux1_84 := @Rules.compareEq false aux1_57 aux1_65 aux1_83;
      let aux1_85 : ℝ := @Rules.Scale.K false 4 1;
      let aux1_86 := @Rules.Scale.Kpower false 4 2 2 rfl;
      let aux1_87 := @liftLt false aux1_32 aux1_31 aux1_35 aux1_34.1;
      let aux1_88 := (@Rules.nat_rules p.B).1;
      let aux1_89 := ((@Rules.log_rules false (((↑p.B : ℝ) : ℝ))).2).1 aux1_88;
      let aux1_90 := aux1_29.2.2.2.2.1 aux1_38;
      let aux1_91 : ℝ := @Rules.L false aux1_59;
      let aux1_92 : ℝ := @Rules.L false aux1_60;
      let aux1_93 := (((((@Rules.mul_rules false aux1_59 aux1_60).2).2).2).2).2;
      let aux1_94 : ℝ := ((↑p.base : ℝ) ^ (7 * rounds p + 13) * ((Nat.cast 2 : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) : ℝ);
      let aux1_95 : ℝ := ((Nat.cast (2 * (4 * p.m * p.B)) : ℝ) * (↑p.base : ℝ) ^ (7 * rounds p + 13) : ℝ);
      let aux1_96 : ℝ := ((Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) * ((Nat.cast (2 * (4 * p.m * p.B)) : ℝ) * 1) : ℝ);
      let aux1_97 : ℝ := ((Nat.cast (2 * (4 * p.m * p.B)) : ℝ) * 1 : ℝ);
      let aux1_98 : ℝ := ((Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) * 1 : ℝ);
      let aux1_99 := @Monomial.Proof.single aux1_28;
      let aux1_100 := @Monomial.Proof.single aux1_23;
      let aux1_101 := @Monomial.Proof.right aux1_97;
      let aux1_102 := @Monomial.Proof.left aux1_97;
      let aux1_103 := @Rules.nat_pow p.base (7 * rounds p + 13);
      let aux1_104 : ℝ := ((↑p.base : ℝ) ^ (7 * rounds p + 13) * ((Nat.cast (2 * (4 * p.m * p.B)) : ℝ) * 1) : ℝ);
      let aux1_105 := @Monomial.Proof.rfl' aux1_94;
      let aux1_106 := @Rules.Scale.left (((Nat.cast 2 : ℝ) : ℝ)) aux1_60 false 2 1 (@Rules.Scale.nat 2);
      let aux1_107 := show (((0 : ℝ)) : ℝ) < aux1_55 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_94
          from @chainSW ((0 : ℝ)) aux1_95 aux1_94 (@chainSW ((0 : ℝ)) aux1_27 aux1_95 aux1_38 (@RealTerm.eqLe aux1_27 aux1_95
          (@Monomial.Proof.dist aux1_28 aux1_23 aux1_59 aux1_27 aux1_95 (@Monomial.Proof.join (((Nat.cast (2 *
          (4 * p.m * p.B)) : ℝ) * (Nat.cast (p.base ^ (7 * rounds p + 13)) : ℝ) : ℝ)) aux1_27 aux1_96
          (@Monomial.Proof.merge aux1_28 aux1_23 aux1_97 aux1_98 aux1_96 aux1_99 aux1_100
          (@Monomial.Proof.takeR aux1_23 aux1_97 1 aux1_97 aux1_101)) (@Monomial.Proof.merge aux1_23 aux1_28 aux1_98 aux1_97
          aux1_96 aux1_100 aux1_99 (@Monomial.Proof.takeL aux1_23 1 aux1_97 aux1_97 aux1_102)))
          (@Monomial.Proof.rfl' aux1_95) aux1_103))) (@RealTerm.eqLe aux1_95 aux1_94
          (@Monomial.Proof.dist aux1_59 aux1_28 aux1_51 aux1_95 aux1_94 (@Monomial.Proof.join (((↑p.base : ℝ) ^
          (7 * rounds p + 13) * (Nat.cast (2 * (4 * p.m * p.B)) : ℝ) : ℝ)) aux1_95 aux1_104
          (@Monomial.Proof.merge aux1_59 aux1_28 aux1_74 aux1_97 aux1_104 aux1_76 aux1_99
          (@Monomial.Proof.takeL aux1_59 1 aux1_97 aux1_97 aux1_102)) (@Monomial.Proof.merge aux1_28 aux1_59 aux1_97 aux1_74
          aux1_104 aux1_99 aux1_76 (@Monomial.Proof.takeR aux1_59 aux1_97 1 aux1_97 aux1_101))) aux1_105 aux1_53))),
          (show (aux1_94 : ℝ) = (2 * aux1_55) from @Monomial.Proof.dist aux1_59 aux1_51 (2 * aux1_60) aux1_94
          (2 * aux1_55) aux1_105 (@Monomial.Proof.scale aux1_59 2 aux1_60 aux1_55 aux1_62)
          (@Rules.Scale.linear aux1_51 aux1_60 false 2 0 aux1_106))];
      let aux1_108 := aux1_93.2.2.2.2.2.1 aux1_107;
      let aux1_109 : ℝ := @Rules.L false aux1_67;
      let aux1_110 : ℝ := @Rules.L false aux1_69;
      let aux1_111 := ((((((@Rules.mul_rules false aux1_67 aux1_69).2).2).2).2).2).2;
      let aux1_112 := @chainSW ((0 : ℝ)) aux1_57 aux1_65 (@chainSW ((0 : ℝ)) aux1_55 aux1_57 aux1_107
          (@RealTerm.eqLe aux1_55 aux1_57 aux1_63)) (@RealTerm.eqLe aux1_57 aux1_65 aux1_83);
      let aux1_113 := aux1_111.2.2.2.2.1 aux1_112;
      let aux1_114 : ℝ := @Rules.L false (((↑p.m : ℝ) : ℝ));
      let aux1_115 := @Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4);
      let aux1_116 : ℝ := ((↑p.B : ℝ) * (↑p.base : ℝ) ^ (7 * rounds p + 13) * (↑p.m : ℝ) : ℝ);
      let aux1_117 := ((((@Rules.mul_rules false (((↑p.B : ℝ) : ℝ)) aux1_59).2).2).2).2;
      let aux1_118 := @chainWW ((0 : ℝ)) aux1_23 aux1_59 ((@Rules.nat_rules aux1_36).1) (@RealTerm.eqLe aux1_23 aux1_59 aux1_103);
      let aux1_119 := (@Rules.Scale.lift false aux1_69 (((↑p.m : ℝ) : ℝ)) false 4 1 aux1_115 rfl).1
          (@RealTerm.notLe (((↑p.m : ℝ) : ℝ)) ((0 : ℝ)) (@revLe (@RealTerm.le (((↑p.m : ℝ) : ℝ)) ((0 : ℝ))) aux1_116 ((0 : ℝ))
          (((((((@Rules.mul_rules false aux1_67 (((↑p.m : ℝ) : ℝ))).2).2).2).2).2).1 (aux1_117.1 aux1_88 aux1_118))
          (show (((0 : ℝ)) : ℝ) < aux1_116 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_65 from aux1_112),
          (show (aux1_65 : ℝ) = (4 * aux1_116) from @Monomial.Proof.dist aux1_67 aux1_69 (4 * (((↑p.m : ℝ) : ℝ))) aux1_65
          (4 * aux1_116) aux1_81 (@Monomial.Proof.scale aux1_67 4 (((↑p.m : ℝ) : ℝ)) aux1_116 (@Monomial.Proof.rfl' aux1_116))
          (@Rules.Scale.linear aux1_69 (((↑p.m : ℝ) : ℝ)) false 4 0 aux1_115))])));
      let aux1_120 := aux1_117.2.2.2.2.2.2.1 (@RealTerm.notLe aux1_67 ((0 : ℝ)) (@revLe
          (@RealTerm.le aux1_67 ((0 : ℝ))) aux1_65 ((0 : ℝ)) (@skipGuard (@RealTerm.le aux1_67 ((0 : ℝ)))
          (@RealTerm.le ((0 : ℝ)) aux1_69) (@RealTerm.le aux1_65 ((0 : ℝ))) aux1_111.1
          (@chainWW ((0 : ℝ)) aux1_68 aux1_69 ((@Rules.nat_rules (4 * p.m)).1)
          (@RealTerm.eqLe aux1_68 aux1_69 aux1_82))) aux1_112));
      let aux1_121 := @liftLe false (((↑p.m : ℝ) : ℝ)) aux1_42 aux1_18.2.1 (@RealTerm.notLe (((↑p.m : ℝ) : ℝ)) ((0 : ℝ)) (@revLe
          (@RealTerm.le (((↑p.m : ℝ) : ℝ)) ((0 : ℝ))) aux1_116 ((0 : ℝ)) (((((((@Rules.mul_rules false aux1_67
          (((↑p.m : ℝ) : ℝ))).2).2).2).2).2).1 (aux1_117.1 aux1_88 aux1_118))
          (show (((0 : ℝ)) : ℝ) < aux1_116 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_65 from aux1_112),
          (show (aux1_65 : ℝ) = (4 * aux1_116) from @Monomial.Proof.dist aux1_67 aux1_69 (4 * (((↑p.m : ℝ) : ℝ))) aux1_65
          (4 * aux1_116) aux1_81 (@Monomial.Proof.scale aux1_67 4 (((↑p.m : ℝ) : ℝ)) aux1_116 (@Monomial.Proof.rfl' aux1_116))
          (@Rules.Scale.linear aux1_69 (((↑p.m : ℝ) : ℝ)) false 4 0 aux1_115))])));
      let aux1_122 := (@Rules.Scale.lift false aux1_51 aux1_60 false 2 1 aux1_106 rfl).1 (@RealTerm.notLe aux1_60 ((0 : ℝ))
          (@revLe (@RealTerm.le aux1_60 ((0 : ℝ))) aux1_55 ((0 : ℝ)) (aux1_93.1 aux1_118) aux1_107));
      let aux1_123 := @Asym.natLe p.q p.B aux1_18.1.2.1;
      let aux1_124 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_22 aux1_123;
      let aux1_125 := @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_123 aux1_22;
      let aux1_126 : ℝ := @Rules.L false aux1_33;
      let aux1_127 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 30 rfl).2;
      let aux1_128 : ℝ := @Rules.L false aux1_40;
      let aux1_129 : ℝ := @Rules.Scale.K false 1000 1;
      let aux1_130 : ℝ := @Rules.Scale.K false 125 1;
      show False from by linarith only [(show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
          (show (aux1_5 : ℝ) = (16 * aux1_3) from aux1_6.2.1), (show (aux1_7 : ℝ) = (@Rules.L false 2) from aux1_8),
          (show (aux1_11 : ℝ) = aux1_9 from aux1_13), (show (aux1_9 : ℝ) = ((6 * aux1_7) + aux1_14) from aux1_15),
          (show (aux1_14 : ℝ) = (6 * aux1_0) from aux1_16), (show (aux1_11 : ℝ) ≤ aux1_17 from aux1_21),
          (show (aux1_17 : ℝ) < aux1_3 from @Rules.compareLt false false false 0 0 (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_22
          (show ((((↑p.q : ℝ) : ℝ)) : ℝ) < (((↑p.B : ℝ) : ℝ)) from by linarith only [(show (aux1_24 : ℝ) ≤ aux1_26 from aux1_39),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux1_2.2),
          (show (aux1_40 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_40
          (((↑p.q : ℝ) : ℝ)) false 1000 0 aux1_41), (show (aux1_43 : ℝ) = (((↑p.B : ℝ) : ℝ)) from aux1_44),
          (show (aux1_26 : ℝ) = aux1_4 from aux1_45), (show (aux1_46 : ℝ) = aux1_33 from aux1_34.2),
          (show (aux1_47 : ℝ) = aux1_48 from aux1_49), (show (aux1_50 : ℝ) = aux1_52 from aux1_54),
          (show (aux1_56 : ℝ) = aux1_58 from aux1_64), (show (aux1_58 : ℝ) = aux1_66 from aux1_84),
          (show (aux1_85 : ℝ) = (2 * aux1_7) from aux1_86), (show (aux1_7 : ℝ) = (@Rules.L false 2) from aux1_8),
          (show (aux1_46 : ℝ) < aux1_47 from aux1_87), (show ((65536 * aux1_3) : ℝ) < ((((↑p.B : ℝ) : ℝ)) + (1048576 * 1))
          from aux1_89), (show (aux1_48 : ℝ) = (aux1_24 + aux1_50) from aux1_90),
          (show (aux1_56 : ℝ) = (aux1_91 + aux1_92) from aux1_108), (show (aux1_66 : ℝ) = (aux1_109 + aux1_110) from aux1_113),
          (show (aux1_110 : ℝ) = (aux1_114 + aux1_85) from aux1_119), (show (aux1_109 : ℝ) = (aux1_3 + aux1_91) from aux1_120),
          (show (aux1_114 : ℝ) ≤ aux1_43 from aux1_121), (show (aux1_52 : ℝ) = (aux1_92 + aux1_7) from aux1_122),
          (show ((18446744073709551616 * 1) : ℝ) < aux1_4 from @RealTerm.notLe aux1_4 (18446744073709551616 * 1) (@revLe
          (@RealTerm.le aux1_4 (18446744073709551616 * 1)) aux1_5 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux1_4 1 (aux1_6.1 aux1_124))
          (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux1_5 from by linarith only [
          (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
          (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
          (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux1_2.2)]),
          (show ((3519 * 1) : ℝ) < (16 * aux1_5) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux1_3)
          from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux1_17) from by linarith only [
          (show ((3519 * 1) : ℝ) < (256 * aux1_11) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux1_9)
          from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux1_7) from by linarith only [
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
          (show (aux1_7 : ℝ) = (@Rules.L false 2) from aux1_8)]), (show ((61479 * 1) : ℝ) < (6400 * aux1_14) from by linarith only [
          (show ((20493 * 1) : ℝ) < (12800 * aux1_0) from by linarith only [(show ((69 * 1) : ℝ) < (100 *
          (@Rules.L false 2)) from aux1_2.1), (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1)]),
          (show (aux1_14 : ℝ) = (6 * aux1_0) from aux1_16)]), (show (aux1_9 : ℝ) = ((6 * aux1_7) + aux1_14) from aux1_15)]),
          (show (aux1_11 : ℝ) = aux1_9 from aux1_13)]), (show (aux1_11 : ℝ) ≤ aux1_17 from aux1_21)]),
          (show (aux1_17 : ℝ) ≤ aux1_3 from aux1_125)]), (show (aux1_5 : ℝ) = (16 * aux1_3) from aux1_6.2.1)]),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((2 * aux1_4) : ℝ) < aux1_33
          from @RealTerm.notLe aux1_33 (2 * aux1_4) (@revLe (@RealTerm.le aux1_33 (2 * aux1_4)) aux1_126 (aux1_5 +
          ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) (@Rules.compareLe false false false 0 1 aux1_33 aux1_4 (aux1_127.1 aux1_124))
          (show ((aux1_5 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) : ℝ) < aux1_126 from by
          simp only [Nat.cast_zero, Nat.cast_one]
          linarith only [(show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
              (show (aux1_5 : ℝ) = (16 * aux1_3) from aux1_6.2.1), (show (aux1_126 : ℝ) = (30 * aux1_3) from aux1_127.2.1),
              (show (aux1_7 : ℝ) = (@Rules.L false 2) from aux1_8), (show (aux1_11 : ℝ) = aux1_9 from aux1_13),
              (show (aux1_9 : ℝ) = ((6 * aux1_7) + aux1_14) from aux1_15), (show (aux1_14 : ℝ) = (6 * aux1_0) from aux1_16),
              (show (aux1_11 : ℝ) ≤ aux1_17 from aux1_21), (show (aux1_17 : ℝ) ≤ aux1_3 from aux1_125)]))),
              (show ((256 * aux1_40) : ℝ) < aux1_4 from @RealTerm.notLe aux1_4 (256 * aux1_40) (@revLe
              (@RealTerm.le aux1_4 (256 * aux1_40)) aux1_5 (aux1_128 + (8 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 8 aux1_4 aux1_40 (aux1_6.1 aux1_124))
              (show ((aux1_128 + (8 * (@Rules.L false 2))) : ℝ) < aux1_5 from by linarith only [
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
              (show (aux1_5 : ℝ) = (16 * aux1_3) from aux1_6.2.1), (show (aux1_7 : ℝ) = (@Rules.L false 2) from aux1_8),
              (show (aux1_11 : ℝ) = aux1_9 from aux1_13), (show (aux1_9 : ℝ) = ((6 * aux1_7) + aux1_14) from aux1_15),
              (show (aux1_129 : ℝ) = ((3 * aux1_7) + aux1_130) from @Rules.Scale.Kproduct false 1000 3 2 125 rfl rfl),
              (show (aux1_14 : ℝ) = (6 * aux1_0) from aux1_16), (show (aux1_130 : ℝ) = (3 * aux1_0)
              from @Rules.Scale.Kpower false 125 3 5 rfl), (show (aux1_11 : ℝ) ≤ aux1_17 from aux1_21),
              (show (aux1_17 : ℝ) ≤ aux1_3 from aux1_125), (show (aux1_128 : ℝ) = (aux1_17 + aux1_129) from
              (@Rules.Scale.lift false aux1_40 (((↑p.q : ℝ) : ℝ)) false 1000 1 aux1_41 rfl).1 aux1_22)])))])),
              (show (aux1_5 : ℝ) ≤ (aux1_3 + (8 * (@Rules.L false 2))) from @Rules.compareLe false false false 0 8 aux1_4
              (((↑p.B : ℝ) : ℝ)) (aux1_6.1 aux1_124) (show (aux1_4 : ℝ) ≤ (256 * (((↑p.B : ℝ) : ℝ))) from by linarith only [
              (show ((65536 * aux1_3) : ℝ) < ((((↑p.B : ℝ) : ℝ)) + (1048576 * 1)) from aux1_89),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux1_2.2),
              (show (aux1_43 : ℝ) = (((↑p.B : ℝ) : ℝ)) from aux1_44), (show (aux1_26 : ℝ) = aux1_4 from aux1_45),
              (show (aux1_46 : ℝ) = aux1_33 from aux1_34.2), (show (aux1_47 : ℝ) = aux1_48 from aux1_49),
              (show (aux1_50 : ℝ) = aux1_52 from aux1_54), (show (aux1_56 : ℝ) = aux1_58 from aux1_64),
              (show (aux1_58 : ℝ) = aux1_66 from aux1_84), (show (aux1_85 : ℝ) = (2 * aux1_7) from aux1_86),
              (show (aux1_7 : ℝ) = (@Rules.L false 2) from aux1_8), (show (aux1_46 : ℝ) < aux1_47 from aux1_87),
              (show (aux1_48 : ℝ) = (aux1_24 + aux1_50) from aux1_90), (show (aux1_56 : ℝ) = (aux1_91 + aux1_92) from aux1_108),
              (show (aux1_66 : ℝ) = (aux1_109 + aux1_110) from aux1_113), (show (aux1_110 : ℝ) = (aux1_114 + aux1_85)
              from aux1_119), (show (aux1_109 : ℝ) = (aux1_3 + aux1_91) from aux1_120),
              (show (aux1_114 : ℝ) ≤ aux1_43 from aux1_121), (show (aux1_24 : ℝ) ≤ aux1_26 from aux1_39),
              (show (aux1_52 : ℝ) = (aux1_92 + aux1_7) from aux1_122), (show ((18446744073709551616 * 1) : ℝ) < aux1_4
              from @RealTerm.notLe aux1_4 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux1_4 (18446744073709551616 * 1)) aux1_5 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux1_4 1 (aux1_6.1 aux1_124))
              (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux1_5 from by linarith only [
              (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
              (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux1_2.2)]),
              (show ((3519 * 1) : ℝ) < (16 * aux1_5) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux1_3)
              from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux1_17) from by linarith only [
              (show ((3519 * 1) : ℝ) < (256 * aux1_11) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux1_9)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux1_7) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
              (show (aux1_7 : ℝ) = (@Rules.L false 2) from aux1_8)]), (show ((61479 * 1) : ℝ) < (6400 * aux1_14)
              from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux1_0) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1)]),
              (show (aux1_14 : ℝ) = (6 * aux1_0) from aux1_16)]), (show (aux1_9 : ℝ) = ((6 * aux1_7) + aux1_14) from aux1_15)]),
              (show (aux1_11 : ℝ) = aux1_9 from aux1_13)]), (show (aux1_11 : ℝ) ≤ aux1_17 from aux1_21)]),
              (show (aux1_17 : ℝ) ≤ aux1_3 from aux1_125)]), (show (aux1_5 : ℝ) = (16 * aux1_3) from aux1_6.2.1)]),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((2 * aux1_4) : ℝ) < aux1_33
              from @RealTerm.notLe aux1_33 (2 * aux1_4) (@revLe (@RealTerm.le aux1_33 (2 * aux1_4)) aux1_126 (aux1_5 +
              ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) (@Rules.compareLe false false false 0 1 aux1_33 aux1_4 (aux1_127.1 aux1_124))
              (show ((aux1_5 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) : ℝ) < aux1_126 from by
          simp only [Nat.cast_zero, Nat.cast_one]
          linarith only [(show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
              (show (aux1_5 : ℝ) = (16 * aux1_3) from aux1_6.2.1), (show (aux1_126 : ℝ) = (30 * aux1_3) from aux1_127.2.1),
              (show (aux1_7 : ℝ) = (@Rules.L false 2) from aux1_8), (show (aux1_11 : ℝ) = aux1_9 from aux1_13),
              (show (aux1_9 : ℝ) = ((6 * aux1_7) + aux1_14) from aux1_15), (show (aux1_14 : ℝ) = (6 * aux1_0) from aux1_16),
              (show (aux1_11 : ℝ) ≤ aux1_17 from aux1_21), (show (aux1_17 : ℝ) ≤ aux1_3 from aux1_125)])))]))]))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Tag/Speed.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

/- Regions associated to the fan of one job. -/
structure Scene (C : Type) where
  time : C → ℝ
  ends : Finset C
  /- Closed cell used as spectral bound on linear cuts. -/
  cone : C → Set Momentum
  /- Spectral bound on outputs of integral splits, from their walls. -/
  safe : C → Set Momentum
  /- Spectral bound on the anchor. -/
  anchor : Set Momentum
  /- Spectral bound on letters. -/
  letter : Set Momentum
  /- Endpoints: where the seed packet may contribute. -/
  endpoint : Set Momentum
  /- Remaining momenta in the horizontal strip. -/
  rest : Set Momentum

/- Forward and target bounds for one job. -/
structure Speed (p : Params) {C : Type} (s : Scene C) where
  forward : ℕ → Set Momentum
  target : ℕ → Set Momentum
  forward_mono : Monotone forward
  target_anti : Antitone target
  anchor_forward : s.anchor ⊆ forward 0
  endpoint_target : s.endpoint ⊆ target (2 * p.k)
  /- Letter is the left summand, matching `D_i (u * x)`. -/
  step {n : ℕ} {P Q R : Momentum}
      (hn : n < 2 * p.k) (ha : Q.SumsTo P R) (hq : Q ∈ s.letter) :
    (P ∈ forward n → R ∈ forward (n + 1)) ∧
    (R ∈ target (n + 1) → P ∈ target n)
  speed {n : ℕ} {i j : C} {P Q R : Momentum}
      (hn : n < 2 * p.k) (ha : Q.SumsTo P R) (hq : Q ∈ s.letter)
      (hp : P ∈ forward n) (hr : R ∈ target (n + 1))
      (hj : P ∈ s.cone j) (hi : R ∈ s.cone i) :
    (Q.s ≤ (↑(p.a / 4) : EReal) → s.time i - s.time j < p.a) ∧
    ((↑(4 * p.b) : EReal) ≤ Q.s → p.b ≤ s.time i - s.time j)
  gap {i j : C} {P R : Momentum}
      (hp : P ∈ s.anchor) (ht : P ∈ target 0) (hr : R ∈ s.endpoint)
      (hj : P ∈ s.cone j) (hi : R ∈ s.cone i) :
    2 * p.k * p.a ≤ s.time i - s.time j
  unique {i j : C} {P : Momentum}
      (ht : P ∈ target 0) (hi : P ∈ s.safe i) (hj : P ∈ s.cone j) : i = j
  mem_ends {i : C} {P : Momentum}
      (he : P ∈ s.endpoint) (hi : P ∈ s.cone i) : i ∈ s.ends
  not_safe {i : C} {P : Momentum}
      (hr : P ∈ s.rest) (hi : i ∈ s.ends) : P ∉ s.safe i

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/Scene.lean -/
section

/- # Scene of a fan for a clock pitch

This specializes `Tag.Scene`. Given bin times and end bins and a wall per bin,
we take the cones given by the closed fan and spectral bounds via rigid approximation. -/

section

open Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch

open Fan (Bin)

variable {p : Params}

/- Geometric regions and spectral bounds for a clock pitch, given a timed fan
and its walls. -/
def scene (j : Pitch p) {n} (fan : Fan n)
    (time : Bin n → ℝ) (ends : Finset (Bin n)) (walls : Bin n → Cell) :
    Tag.Scene (Bin n) where
  time := time
  ends := ends
  cone i := {P | ∀ v ∈ fan.sides i, 0 ≤ P.coord v}
  safe i := {P | ∀ᶠ x in P.rigid, (walls i).support x ≤ 3 / 4}
  anchor := {P | ∀ᶠ x in P.rigid, j.Uy.support x ≤ 3 / 4}
  letter := {P | ∀ᶠ x in P.rigid, j.Ux.support x ≤ 3 / 4}
  endpoint := {P | j.Iw.Endpoint P}
  rest := {P | P.ClockHoriz ∧ ¬ j.Iw.Endpoint P}

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Tag/Cuts.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

variable {k : Type} [Field k] {m : ℕ} {C : Type} [Fintype C]

/- Linear angular cuts, indexed by the cells `C` of a fan. -/
structure Cuts (A : SpectralAlgebra k m) (cone : C → Set Momentum) where
  proj : C → Module.End k A
  sum_proj (x : A) : ∑ i, proj i x = x
  spec_proj (i : C) (r : ℕ) (x : A) :
    A.spec r (proj i x) ⊆ A.spec r x ∩ cone i

namespace Cuts

variable {A : SpectralAlgebra k m} {cone : C → Set Momentum} (D : Cuts A cone)

/- Vector of cut pieces. -/
def cut (x : A) (i : C) : A := D.proj i x

/- The matrix for adding up, multiplying by a letter, and cutting again.

The cuts sum to the identity, making these matrices multiplicative and hence commuting.
The homomorphism is not assumed unital. -/
def mat : A →ₙₐ[k] Matrix C C (Module.End k A) where
  toFun u := Matrix.of fun i _ ↦ D.proj i ∘ₗ LinearMap.mulLeft k u
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp
  map_mul' := by
    intro u v
    ext i j x
    simp only [Matrix.of_apply, Matrix.mul_apply, LinearMap.sum_apply,
      Module.End.mul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← map_sum, ← Finset.mul_sum, D.sum_proj, mul_assoc]

lemma mat_apply (u x : A) (i j : C) :
    D.mat u i j x = D.proj i (u * x) :=
  rfl

open scoped Matrix.Module in
lemma mat_smul_cut [DecidableEq C] (u x : A) :
    D.mat u • D.cut x = D.cut (u * x) := by
  funext i
  simp only [Matrix.Module.smul_apply, Module.End.smul_def, mat_apply, cut]
  rw [← map_sum, ← Finset.mul_sum, D.sum_proj]

end Cuts

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Tag/Grades.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

variable {k : Type} [Field k]

/- Elements with spectrum confined to a given set (at a given tag). -/
def confined {m : ℕ} (A : SpectralAlgebra k m) (i : ℕ) (S : Set Momentum) :
    Submodule k A := {
  carrier := {x | A.spec i x ⊆ S}
  zero_mem' := (A.spec_zero i).subset.trans (Set.empty_subset S), add_mem' hx hy := (A.spec_add i _ _).trans (Set.union_subset hx hy)
  smul_mem' c _ hx := (A.spec_smul_subset i c _).trans hx }

namespace Speed

/- On the last spectrum, passed tags are bounded by tau (even for an arbitrary
tag index). -/
private lemma credit_le_tau {m i : ℕ} {A : SpectralAlgebra k m} {x : A} {P : Momentum}
    (hp : P ∈ A.spec m x) (h : A.Pass i x P) : i ≤ A.tau x P :=
  h.le_tau (lt_of_not_ge fun hle ↦ h.of_le hle hp).le

variable {p : Params} {C : Type} {s : Scene C}
variable (w : Speed p s) (A : SpectralAlgebra k p.m)

/- Signals with given cell, degree, and credit. -/
def state (i : C) (n h : ℕ) : Submodule k A :=
  confined A p.m (s.cone i ∩ w.forward n) ⊓ confined A h (w.target n)ᶜ

variable {A}

lemma mem_state {i : C} {n h : ℕ} {x : A} :
    x ∈ w.state A i n h ↔
      A.spec p.m x ⊆ s.cone i ∩ w.forward n ∧ A.spec h x ⊆ (w.target n)ᶜ :=
  Iff.rfl

lemma state_mono {i : C} {n n' h h' : ℕ} (hn : n ≤ n') (hh : h' ≤ h) :
    w.state A i n h ≤ w.state A i n' h' := by
  intro x hx
  obtain ⟨hf, ht⟩ := w.mem_state.mp hx
  rw [w.mem_state]
  constructor
  · intro P hp
    exact ⟨(hf hp).1, w.forward_mono hn (hf hp).2⟩
  · intro P hp hP
    exact ht (A.spec_mono hh hp) (w.target_anti hn hP)

variable (A)

/- Matrices of grade `(d,c)` in the spectral path interpretation. -/
def grade (d c : ℕ) : AddSubgroup (Matrix C C (Module.End k A)) := {
  carrier := {M | ∀ (i j : C) (n h : ℕ), n + d ≤ 2 * p.k →
    ∀ x ∈ w.state A j n h, M i j x ∈ w.state A i (n + d) (h + c)}
  zero_mem' _ _ _ _ _ _ _ := Submodule.zero_mem _, add_mem' hM hN i j n h hn x hx :=
    Submodule.add_mem _ (hM i j n h hn x hx) (hN i j n h hn x hx)
  neg_mem' hM i j n h hn x hx :=
    Submodule.neg_mem _ (hM i j n h hn x hx) }

variable [Fintype C] [DecidableEq C]

/- Path potential used with the correction formula criterion. -/
def pot : Pot C (Module.End k A) where
  grade := w.grade A
  mono hd hc _ hM i j n h hn x hx :=
    w.state_mono (Nat.add_le_add_left hd n) (Nat.add_le_add_left hc h)
      (hM i j n h ((Nat.add_le_add_left hd n).trans hn) x hx)
  one_mem i j n h hn x hx := by
    rw [Matrix.one_apply]
    split
    · subst j
      exact hx
    · exact Submodule.zero_mem _
  mul_mem {d e c g M N} hM hN i j n h hn x hx := by
    rw [Matrix.mul_apply, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    have hne : n + e ≤ 2 * p.k := by omega
    have hned : n + e + d ≤ 2 * p.k := by omega
    rw [add_comm d e, ← add_assoc n e d, add_comm c g, ← add_assoc h g c]
    exact hM i r (n + e) (h + g) hned _ (hN r j n h hne x hx)
  mask_mem t _ hM i j n h hn x hx := by
    rw [mask_apply]
    split
    · exact hM i j n h hn x hx
    · exact Submodule.zero_mem _

variable {A} (D : Cuts A s.cone)

omit [DecidableEq C] in
/- Propagation of the credit bound in a single block. The `gain` hypothesis ensures
that the desired credit increment `c`, if positive, is supplied by the letter and that the
exceptional zero pair doesn't occur. This need only hold along steps in the forward-target
intersection, so it is vacuous if speed estimates exclude such a step. -/
private lemma block
    {i j : C} {n h c : ℕ} {u x : A}
    (hu : A.spec p.m u ⊆ s.letter) (hn : n < 2 * p.k)
    (hx : x ∈ w.state A j n h)
    (gain : ∀ Q P R : Momentum, Q.SumsTo P R → Q ∈ A.spec p.m u →
      P ∈ w.forward n → R ∈ w.target (n + 1) → P ∈ s.cone j → R ∈ s.cone i →
      c = 0 ∨ (Q ≠ 0 ∧ A.Pass c u Q)) :
    D.mat u i j x ∈ w.state A i (n + 1) (h + c) := by
  obtain ⟨hf, ht⟩ := w.mem_state.mp hx
  rw [D.mat_apply, w.mem_state]
  constructor
  · intro R hR
    obtain ⟨hprod, hi⟩ := D.spec_proj _ _ _ hR
    obtain ⟨Q, hQ, P, hP, ha, -⟩ := A.spec_mul hprod
    exact ⟨hi, (w.step hn ha (hu hQ)).1 (hf hP).2⟩
  · intro R hR htarget
    obtain ⟨hprod, hi⟩ := D.spec_proj _ _ _ hR
    refine A.pass_mul_of_forall ?_ hprod
    intro Q hQ P hP ha
    have hPtarget := (w.step hn ha (hu hQ)).2 htarget
    have hcredit : h ≤ A.tau x P :=
      credit_le_tau hP (fun hbad ↦ ht hbad hPtarget)
    obtain ⟨hj, hPf⟩ := hf hP
    rcases gain Q P R ha hQ hPf htarget hj hi with rfl | ⟨hne, hpass⟩
    · exact .inl (hcredit.trans (le_max_right _ _))
    · rw [Nat.add_comm h c]
      exact .inr ⟨.inl hne, add_le_add (credit_le_tau hQ hpass) hcredit⟩

lemma grade_letter {u : A} (hu : A.spec p.m u ⊆ s.letter) :
    D.mat u ∈ (w.pot A).grade 1 0 := by
  intro i j n h hn x hx
  exact w.block D hu hn hx fun _ _ _ _ _ _ _ _ _ ↦ .inl rfl

lemma grade_mid {u : A} (hu : A.spec p.m u ⊆ s.letter)
    (hm : ∀ Q ∈ A.spec p.m u, Q ≠ 0 ∧ A.Pass 1 u Q) :
    D.mat u ∈ (w.pot A).grade 1 1 := by
  intro i j n h hn x hx
  exact w.block D hu hn hx fun Q _ _ _ hQ _ _ _ _ ↦ .inr (hm Q hQ)

lemma grade_lo {u : A} (hu : A.spec p.m u ⊆ s.letter)
    (hlo : ∀ Q ∈ A.spec p.m u, Q.s ≤ (↑(p.a / 4) : EReal)) :
    mask (fun i j ↦ p.a ≤ s.time i - s.time j) (D.mat u) ∈ (w.pot A).grade 1 p.m := by
  intro i j n h hn x hx
  rw [mask_apply]
  split
  · rename_i hfast
    apply w.block D hu hn hx
    intro Q P R ha hQ hf ht hj hi
    exact ((w.speed hn ha (hu hQ) hf ht hj hi).1 (hlo Q hQ)).not_ge hfast |>.elim
  · exact Submodule.zero_mem _

lemma grade_hi {u : A} (hu : A.spec p.m u ⊆ s.letter)
    (hhi : ∀ Q ∈ A.spec p.m u, (↑(4 * p.b) : EReal) ≤ Q.s) :
    mask (fun i j ↦ s.time i - s.time j < p.b) (D.mat u) ∈ (w.pot A).grade 1 p.m := by
  intro i j n h hn x hx
  rw [mask_apply]
  split
  · rename_i hslow
    apply w.block D hu hn hx
    intro Q P R ha hQ hf ht hj hi
    exact hslow.not_ge ((w.speed hn ha (hu hQ) hf ht hj hi).2 (hhi Q hQ)) |>.elim
  · exact Submodule.zero_mem _

open scoped Matrix.Module

omit [DecidableEq C] in
private lemma anchor_state {y : A} (hy : A.spec p.m y ⊆ s.anchor) (j : C) :
    D.cut y j ∈ w.state A j 0 0 := by
  rw [w.mem_state]
  constructor
  · intro P hp
    obtain ⟨hyP, hj⟩ := D.spec_proj j _ _ hp
    exact ⟨hj, w.anchor_forward (hy hyP)⟩
  · rw [A.spec_bot]
    exact Set.empty_subset _

/- A full-credit matrix gives no contribution at any endpoint. -/
lemma full_discard {y : A} (hy : A.spec p.m y ⊆ s.anchor)
    {M : Matrix C C (Module.End k A)} (hm : M ∈ (w.pot A).grade (2 * p.k) p.m)
    (i : C) :
    (M • D.cut y) i ∈ confined A p.m s.endpointᶜ := by
  rw [Matrix.Module.smul_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hy0 := w.anchor_state D hy j
  have h := hm i j 0 0 (by omega) _ hy0
  simp only [zero_add, w.mem_state] at h
  intro P hp hep
  exact h.2 hp (w.endpoint_target hep)

/- A slow matrix (even with no credits required) gives no contribution either.
Indeed, for a block in row `i`, column `j` to contribute, the anchor piece in `j` would
have to contribute somewhere in the target region. But then `gap` forces the time
difference to be large. -/
lemma slow_discard {y : A} (hy : A.spec p.m y ⊆ s.anchor)
    {M : Matrix C C (Module.End k A)} (hm : M ∈ (w.pot A).grade (2 * p.k) 0)
    (hslow : ∀ i j, M i j ≠ 0 → s.time i - s.time j < 2 * p.k * p.a)
    (i : C) :
    (M • D.cut y) i ∈ confined A p.m s.endpointᶜ := by
  rw [Matrix.Module.smul_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hz : M i j = 0
  · rw [hz, zero_smul]
    exact Submodule.zero_mem _
  intro R hr he
  have hy0 := w.anchor_state D hy j
  have hi := ((w.mem_state.mp (hm i j 0 0 (by omega) _ hy0)).1 hr).1
  have hym : D.cut y j ∈ w.state A j 0 p.m := by
    refine w.mem_state.mpr ⟨(w.mem_state.mp hy0).1, ?_⟩
    intro P hp ht
    obtain ⟨hyP, hj⟩ := D.spec_proj j _ _ hp
    exact (hslow i j hz).not_ge (w.gap (hy hyP) ht he hj hi)
  have h := hm i j 0 p.m (by omega) _ hym
  simp only [zero_add, add_zero, w.mem_state] at h
  exact h.2 hr (w.endpoint_target he)

end Speed

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

end
end

end
