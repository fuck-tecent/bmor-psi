import Mathlib.Topology.UnitInterval
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ClockGeometryFrame

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Bits/Statement.lean -/
section

/- # Interface for bit and pad preparation

The sole physical tensor extension here is adjoining independent labels (pads).
Once their residues are revealed, padding is completely transparent, so for
pricing both without and with low reads, this extension tensors in an
independent view `fresh` or `freshPlus`. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open NumberField OAI.NumberTheory.Transcendence.Tensor

/- Indexing of pads = shared low signals: entry in the list, lane, bit and chunk. -/
abbrev Bits.Idx (X : Type) (n : ℕ) (Bit : Type) (p : Params) :=
  X × Fin n × Bit × Fin p.B

/- Given localized `x` (the paper's `x⁺`) on `U`, decompose into bits, tensor in a
fresh factor and prepare low signals. The size bound at input uses exponent
`C`; `u` corresponds to the scale slack base `b`.

The conclusion is packaged as a structure. Intended consumer is aggregation
of all the jobs over the high seed; for any fixed job the chosen inputs
`bit` and its pads as well as prices are accessible here. -/
structure Bits {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (p : Params)
    (C u : ℕ) {E : Type} [Finite E] (V : View Plane E) (n : ℕ)
    {X : Type} [Fintype X] (x : X → Fin n → E → 𝓞 K) (U : X → Cell) where
  /- New tensor factor, either raw or enhanced by low reads. -/
  Fresh : Type
  [finite : Finite Fresh]
  [nonempty : Nonempty Fresh]
  fresh : View Plane Fresh
  freshPlus : View Plane Fresh
  /- Bit decomposition of the localized list. -/
  Bit : Type
  [fintype : Fintype Bit]
  bit : X → Fin n → Bit → E × Fresh → 𝓞 K
  c : Bit → 𝓞 K
  card_le : Fintype.card Bit ≤ p.B ^ 3
  rep (a j e) : ∑ b, c b * bit a j b e = x a j e.1
  c_width (b) : WidthLE (c b) ((p.B : ℝ) ^ 2)
  bit_idem (a j b e) : bit a j b e = 0 ∨ bit a j b e = 1
  bit_held (a j b) : (V.prod fresh).center.HoldsOn (U a) (bit a j b)
  /- Pads. -/
  pad : X → Fin n → Bit → Fin p.B → E × Fresh → 𝓞 K
  pad_width (a j b i e) : WidthLE (pad a j b i e) ((p.B : ℝ) ^ 2)
  pad_held (a j b i) : (V.prod fresh).center.HoldsOn (U a) (pad a j b i)
  pad_at (a j b i) : (V.prod freshPlus).center.Has (p.V • axis) (pad a j b i)
  /- Lows formed by masking the bits with pads. -/
  low : Bits.Idx X n Bit p → Low Q (E × Fresh)
  lowOK : LowOK (V.prod fresh) n low (p.m * (u : ℝ) ^ 10)
    ((p.m : ℝ) ^ (100 * (C + 1)))
  low_x (a j b i e) :
    (low (a, j, b, i)).x e = Q.β p.r * bit a j b e + pad a j b i e
  low_width (k e) : WidthLE ((low k).x e) ((p.B : ℝ) ^ 2 + p.r * Q.c)
  eta_le : p.r * Q.c ≤ (p.B : ℝ) ^ 402
  low_cell (k) : (low k).cell = U k.1
  low_v (k) : (low k).v = p.V
  cover (l : ℝ) (hl : 1 / (u : ℝ) ≤ l) (hl' : l ≤ u) :
    ∃ i, ∀ s : ℝ, p.a / 4 ≤ s → s ≤ 8 * p.b →
      (∀ a j b, l * s ∈ interior (low (a, j, b, i)).S.carrier) ∧ 1 < p.V * s
  /- Birth pricing. -/
  withLows_eq : (V.prod fresh).withLows low = V.prod freshPlus
  price (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    J.center freshPlus = H.center fresh + charge low

instance instBitsFinite :
    ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K] {Q : DigitPrime K} {p : Params} {C u : ℕ} {E : Type} [inst_2 : Finite E] {V : View Plane E} {n : ℕ} {X : Type} [inst_3 : Fintype X] {x : X → Fin n → E → 𝓞 K} {U : X → Cell} (self : Bits Q p C u V n x U), Finite self.Fresh :=
  @Bits.finite

instance instBitsNonempty :
    ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K] {Q : DigitPrime K} {p : Params} {C u : ℕ} {E : Type} [inst_2 : Finite E] {V : View Plane E} {n : ℕ} {X : Type} [inst_3 : Fintype X] {x : X → Fin n → E → 𝓞 K} {U : X → Cell} (self : Bits Q p C u V n x U), Nonempty self.Fresh :=
  @Bits.nonempty

instance instBitsFintype :
    {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {Q : DigitPrime K} → {p : Params} → {C u : ℕ} → {E : Type} → [inst_2 : Finite E] → {V : View Plane E} → {n : ℕ} → {X : Type} → [inst_3 : Fintype X] → {x : X → Fin n → E → 𝓞 K} → {U : X → Cell} → (self : Bits Q p C u V n x U) → Fintype self.Bit :=
  @Bits.fintype

/- Preparation theorem. The final hypothesis counts, for each momentum, how many entries
can have small support at that momentum. This replaces integration over
sectors and follows from the wall guarantees and overlap bound. -/
def BitsThm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Q : DigitPrime K),
  ∃ B₀ : ℕ,
  ∀ (p : Params), B₀ ≤ p.B → Q.q = p.q →
  ∀ (C u : ℕ), p.B ^ 500 ≤ u → u ≤ p.m → p.M ≤ (p.m : ℝ) ^ C →
  ∀ (E : Type) [Finite E] (V : View Plane E) (n : ℕ),
  ∀ (X : Type) [Fintype X], Fintype.card X ≤ p.m ^ C →
  ∀ (x : X → Fin n → E → 𝓞 K) (U : X → Cell),
  (∀ a j e, WidthLE (x a j e) p.B) →
  (∀ a j, V.center.HoldsOn (U a) (x a j)) →
  (∀ P : Plane, ∃ t : Finset X, t.card ≤ 2 ∧
    ∀ a ∉ t, p.Z * ‖P‖ ≤ (U a).support P) →
  Nonempty (Bits Q p C u V n x U)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/JobSuccess.lean -/
section

/- # Job theorem (interface)

The central interface internal to Clock. Over a given number field there is a fixed lower bound
on a slack parameter `B` sufficient for constructing a job. The job is the main unit of the
construction and processes one bit from one packet in one lane.

The construction incurs a small birth error: see `Params.tol`. The conclusion includes two
properties which must hold for one and the same construction: a computation in any algebraic
tag test (`Tag`) and a knowledge statement (`Peel`). And these properties must persist in the
sense of `Birth.Can`. -/

section
open NumberField OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open Birth
variable {K : Type} [Field K] [NumberField K]

/- Full job postcondition. -/
structure Job.Success {p : Params} {γ : 𝓞 K} {E : Type}
    (j : Job p γ E) (T : View Plane E) (η : ℝ) (r : E → 𝓞 K) : Prop where
  width (e : E) : WidthLE (r e) (Job.widthGoal p η)
  tag : j.Tag T r
  peel : j.Peel T r

variable (K)

/- One-instance job theorem. -/
def JobConclusion (p : Params) : Prop :=
  ∀ (γ : 𝓞 K) (η : ℝ), 0 ≤ η → η ≤ (p.B : ℝ) ^ 402 →
    ∀ (S : State) (j : Job p γ S.E), j.Held S.view → j.Small η →
      Can S p.tol (fun T f => (j.comap f).Success T.view η)

/- Job theorem. -/
def JobThm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ b : ℕ, ∀ p : Params,
    b ≤ p.B → JobConclusion K p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/Grid.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Clock grid

We use a fan in the coordinate system (`ell`, `s`), cutting the half-plane
`ell > 0` into bins by time `s / ell`. The *end bins* cover the output sector;
a closed bin can only meet the sector interior if it's an end bin. -/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

/- Grid of time cuts including both boundaries of the output sector. -/
structure Grid (c : Frame p) where
  n : ℕ
  size : (n : ℝ) + 3 ≤ Real.exp ((p.B : ℝ) ^ 4)
  cut : Fin (n + 1) → ℝ
  mono : Monotone cut
  first : cut 0 = L p
  last : cut (Fin.last _) = H p
  small (i : Fin n) : cut i.succ - cut i.castSucc ≤ δ p
  has_openTime : c.openTime ∈ Set.range cut
  has_closeTime : c.closeTime ∈ Set.range cut

private def ramp (x : ℝ) : ℝ := Set.projIcc 0 1 zero_le_one x

private lemma ramp_mono : Monotone ramp := Set.monotone_projIcc zero_le_one

private lemma ramp_bound {x y : ℝ} (h : y ≤ x) :
    ramp x - ramp y ≤ x - y :=
  (le_abs_self _).trans ((Set.abs_projIcc_sub_projIcc zero_le_one).trans_eq
    (abs_of_nonneg (sub_nonneg.mpr h)))

private lemma interpolate {l a b h : ℝ} (hla : l ≤ a) (hab : a ≤ b) (hbh : b ≤ h) :
    ∃ f : ℝ → ℝ, Monotone f ∧ f 0 = l ∧ f 1 = a ∧ f 2 = b ∧ f 3 = h ∧
      ∀ x y : ℝ, x ≤ y → f y - f x ≤ (h - l) * (y - x) := by
  refine ⟨fun x ↦ l + (a - l) * ramp x + (b - a) * ramp (x - 1) + (h - b) * ramp (x - 2),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp
    gcongr <;> apply ramp_mono <;> linarith
  · norm_num [ramp, Set.projIcc]
  · norm_num [ramp, Set.projIcc]
  · norm_num [ramp, Set.projIcc]
  · norm_num [ramp, Set.projIcc]
  · intro x y hxy
    linarith only [
      mul_le_mul_of_nonneg_left (ramp_bound hxy) (sub_nonneg.mpr hla),
      mul_le_mul_of_nonneg_left (ramp_bound (sub_le_sub_right hxy 1)) (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_left (ramp_bound (sub_le_sub_right hxy 2)) (sub_nonneg.mpr hbh)]

/- Subdivide the three intervals determined by the two output times. -/
set_option maxRecDepth 10000 in
lemma Frame.exists_grid (c : Frame p) : Nonempty (Grid c) := by
  have hL : L p ≤ c.openTime := by linarith only [rates p, c.output_times]
  have hH : c.closeTime ≤ H p := by linarith only [rates p, c.output_times]
  obtain ⟨f, fm, f0, f1, f2, f3, hf⟩ := interpolate hL c.output_times.2.1.le hH
  let N : ℕ := p.m ^ 2
  have hN : 0 < (N : ℝ) := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
                              let aux1_1 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
                              let aux1_2 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
                              let aux1_3 : ℝ := ((↑p.m : ℝ) ^ 2 : ℝ);
                              let aux1_4 : ℝ := ((Nat.cast (p.m ^ 2) : ℝ) : ℝ);
                              show False from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_0
                                  from ((@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1
                                  (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ))
                                  (@chainSW ((0 : ℝ)) aux1_1 (((↑p.q : ℝ) : ℝ))
                                  (show (((0 : ℝ)) : ℝ) < aux1_1 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_1 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_1 1 false 1000000 0
                                  (@Rules.Scale.nat 1000000))]) (@Asym.natLe 1000000 p.q ((Params.lower p).1)))
                                  (@Asym.natLe p.q p.B (((Params.lower p).2).1)))),
                                  (show (aux1_2 : ℝ) ≤ ((0 : ℝ)) from @chainWW aux1_2 (((↑p.m : ℝ) : ℝ)) ((0 : ℝ))
                                  (@Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1))
                                  (@RealTerm.notLt ((0 : ℝ)) (((↑p.m : ℝ) : ℝ)) (@revLt
                                  (@RealTerm.lt ((0 : ℝ)) (((↑p.m : ℝ) : ℝ))) ((0 : ℝ)) aux1_3 (((@Rules.npowLit true
                                  (((↑p.m : ℝ) : ℝ)) 2 rfl).2).1) (@chainWW aux1_3 aux1_4 ((0 : ℝ)) (@RealTerm.eqGe aux1_4 aux1_3
                                  (@Rules.nat_pow p.m 2)) (@Asym.realNLt 0 aux1_4 premise1))))),
                                  (show (aux1_2 : ℝ) = aux1_0 from @Rules.nat_pow p.B 500)]))
  refine ⟨⟨3 * N, ?_, fun i ↦ f ((i.val : ℝ) / N), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K false 5 1;
        let aux1_1 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
        let aux1_2 := @Rules.log_two_false;
        let aux1_3 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
        let aux1_4 : ℝ := ((↑p.B : ℝ) ^ 4 : ℝ);
        let aux1_5 : ℝ := @Rules.L false aux1_4;
        let aux1_6 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 4 rfl).2;
        let aux1_7 : ℝ := @Rules.Scale.K false 1000000 1;
        let aux1_8 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_9 : ℝ := @Rules.L false aux1_8;
        let aux1_10 := @Rules.Scale.nat 1000000;
        let aux1_11 := @Rules.Scale.liftUnit false aux1_8 false 1000000 1 aux1_10;
        let aux1_12 : ℝ := @Rules.Scale.K false 2 1;
        let aux1_13 : ℝ := @Rules.Scale.K false 15625 1;
        let aux1_14 := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
        let aux1_15 := @Rules.Scale.K2 false;
        let aux1_16 := @Rules.Scale.Kpower false 15625 6 5 rfl;
        let aux1_17 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
        let aux1_18 := (Params.bounds p).1;
        let aux1_19 := @Asym.natLe 1000000 p.q aux1_18.1;
        let aux1_20 := show (((0 : ℝ)) : ℝ) < aux1_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux1_8 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_8 1 false 1000000 0 aux1_10)];
        let aux1_21 := @liftLe false aux1_8 (((↑p.q : ℝ) : ℝ)) aux1_19 aux1_20;
        let aux1_22 := @Asym.natLe p.q p.B aux1_18.2.1;
        let aux1_23 := @chainSW ((0 : ℝ)) aux1_8 (((↑p.q : ℝ) : ℝ)) aux1_20 aux1_19;
        let aux1_24 := @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_22 aux1_23;
        let aux1_25 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_23 aux1_22;
        let aux1_26 : ℝ := (Real.exp (↑p.B : ℝ) : ℝ);
        let aux1_27 : ℝ := @Rules.L false aux1_26;
        let aux1_28 : ℝ := (Real.exp ((↑p.B : ℝ) ^ 4) : ℝ);
        let aux1_29 : ℝ := @Rules.L false aux1_28;
        let aux1_30 := @Rules.exp_false aux1_4;
        let aux1_31 : ℝ := ((↑p.m : ℝ) ^ 2 : ℝ);
        let aux1_32 : ℝ := @Rules.L false aux1_31;
        let aux1_33 : ℝ := @Rules.L false (((↑p.m : ℝ) : ℝ));
        let aux1_34 := (@Rules.npowLit false (((↑p.m : ℝ) : ℝ)) 2 rfl).2;
        let aux1_35 : ℝ := ((Nat.cast (3 * p.m ^ 2) : ℝ) + 3 : ℝ);
        let aux1_36 : ℝ := @Rules.L false aux1_35;
        let aux1_37 := @Asym.realNLe aux1_35 aux1_28 premise1;
        let aux1_38 := @liftLt false aux1_28 aux1_35 aux1_37 aux1_30.1;
        let aux1_39 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
        let aux1_40 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
        let aux1_41 := @chainSW ((0 : ℝ)) aux1_39 (((↑p.m : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) aux1_40 aux1_39 (((@Rules.npowLit false
            (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux1_25) (@RealTerm.eqGe aux1_39 aux1_40 (@Rules.nat_pow p.B 500)))
            (@Asym.natLe (p.B ^ 500) p.m aux1_18.2.2.1);
        let aux1_42 := show ((3519 * 1) : ℝ) < (64 * aux1_5) from by linarith only [
            (show ((3519 * 1) : ℝ) < (256 * aux1_3) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux1_17)
            from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux1_9) from by linarith only [
            (show ((3519 * 1) : ℝ) < (256 * aux1_7) from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux1_12)
            from by linarith only [(show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
            (show (aux1_12 : ℝ) = (@Rules.L false 2) from aux1_15)]), (show ((61479 * 1) : ℝ) < (6400 * aux1_13)
            from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux1_0) from by linarith only [
            (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
            (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1)]),
            (show (aux1_13 : ℝ) = (6 * aux1_0) from aux1_16)]), (show (aux1_7 : ℝ) = ((6 * aux1_12) + aux1_13) from aux1_14)]),
            (show (aux1_9 : ℝ) = aux1_7 from aux1_11)]), (show (aux1_9 : ℝ) ≤ aux1_17 from aux1_21)]),
            (show (aux1_17 : ℝ) ≤ aux1_3 from aux1_24)]), (show (aux1_5 : ℝ) = (4 * aux1_3) from aux1_6.2.1)];
        let aux1_43 := @chainWS ((0 : ℝ)) aux1_28 aux1_35 (@RealTerm.weaken ((0 : ℝ)) aux1_28 aux1_30.1) aux1_37;
        let aux1_44 : ℝ := ((Nat.cast (3 * p.m ^ 2) : ℝ) : ℝ);
        let aux1_45 := @Rules.add_rule aux1_44 3;
        let aux1_46 : ℝ := ((Nat.cast 3 : ℝ) * (Nat.cast (p.m ^ 2) : ℝ) : ℝ);
        let aux1_47 := @Rules.nat_mul 3 (p.m ^ 2);
        let aux1_48 := @Rules.Scale.linear 3 1 false 3 0 (@Rules.Scale.nat 3);
        let aux1_49 : ℝ := ((Nat.cast (p.m ^ 2) : ℝ) : ℝ);
        let aux1_50 := @Rules.Scale.left (((Nat.cast 3 : ℝ) : ℝ)) aux1_49 false 3 1 (@Rules.Scale.nat 3);
        let aux1_51 := @Rules.Scale.linear aux1_46 aux1_49 false 3 0 aux1_50;
        let aux1_52 := @Rules.nat_pow p.m 2;
        let aux1_53 := ((@Rules.log_rules false aux1_31).2).1 ((@Rules.powEvenRules (((↑p.m : ℝ) : ℝ)) 2 (@Rules.powEven 1)).1);
        let aux1_54 : ℝ := @Rules.L false aux1_44;
        let aux1_55 : ℝ := @Rules.L false aux1_46;
        let aux1_56 : ℝ := @Rules.L false aux1_49;
        let aux1_57 : ℝ := @Rules.Scale.K false 3 1;
        show False from by linarith only [(show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
            (show (aux1_5 : ℝ) = (4 * aux1_3) from aux1_6.2.1), (show (aux1_9 : ℝ) = aux1_7 from aux1_11),
            (show (aux1_7 : ℝ) = ((6 * aux1_12) + aux1_13) from aux1_14), (show (aux1_12 : ℝ) = (@Rules.L false 2) from aux1_15),
            (show (aux1_13 : ℝ) = (6 * aux1_0) from aux1_16), (show (aux1_9 : ℝ) ≤ aux1_17 from aux1_21),
            (show (aux1_17 : ℝ) ≤ aux1_3 from aux1_24), (show (aux1_5 : ℝ) ≤ (aux1_3 + (2 *
            (@Rules.L false 2))) from @Rules.compareLe false false false 0 2 aux1_4 (((↑p.B : ℝ) : ℝ)) (aux1_6.1 aux1_25)
            (show (aux1_4 : ℝ) ≤ (4 * (((↑p.B : ℝ) : ℝ))) from by linarith only [(show ((100 *
            (@Rules.L false 2)) : ℝ) < (70 * 1) from aux1_2.2), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux1_27 : ℝ) = (((↑p.B : ℝ) : ℝ)) from (@Rules.exp_false (((↑p.B : ℝ) : ℝ))).2),
            (show (aux1_29 : ℝ) = aux1_4 from aux1_30.2), (show (aux1_32 : ℝ) = (2 * aux1_33) from aux1_34.2.1),
            (show (aux1_29 : ℝ) < aux1_36 from aux1_38), (show (aux1_33 : ℝ) ≤ aux1_27
            from @liftLe false (((↑p.m : ℝ) : ℝ)) aux1_26 (((Params.bounds p).2).1) aux1_41),
            (show ((18446744073709551616 * 1) : ℝ) < aux1_4 from @RealTerm.notLe aux1_4 (18446744073709551616 * 1) (@revLe
            (@RealTerm.le aux1_4 (18446744073709551616 * 1)) aux1_5 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
            (@Rules.compareLe false false false 0 64 aux1_4 1 (aux1_6.1 aux1_25))
            (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux1_5 from by linarith only [
            (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
            (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
            (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux1_2.2)]),
            (show ((3519 * 1) : ℝ) < (64 * aux1_5) from aux1_42), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
            (show (aux1_36 : ℝ) ≤ (aux1_32 + (2 * (@Rules.L false 2))) from @Rules.compareLe false false false 0 2 aux1_35 aux1_31
            aux1_43 (show (aux1_35 : ℝ) ≤ (4 * aux1_31) from by linarith only [(show ((100 *
            (@Rules.L false 2)) : ℝ) < (70 * 1) from aux1_2.2), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux1_29 : ℝ) = aux1_4 from aux1_30.2), (show (aux1_35 : ℝ) = (aux1_44 + 3) from aux1_45),
            (show (aux1_44 : ℝ) = aux1_46 from aux1_47), (show (3 : ℝ) = (3 * 1) from aux1_48),
            (show (aux1_46 : ℝ) = (3 * aux1_49) from aux1_51), (show (aux1_49 : ℝ) = aux1_31 from aux1_52),
            (show ((65536 * aux1_32) : ℝ) < (aux1_31 + (1048576 * 1)) from aux1_53),
            (show ((18446744073709551616 * 1) : ℝ) < aux1_4 from @RealTerm.notLe aux1_4 (18446744073709551616 * 1) (@revLe
            (@RealTerm.le aux1_4 (18446744073709551616 * 1)) aux1_5 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
            (@Rules.compareLe false false false 0 64 aux1_4 1 (aux1_6.1 aux1_25))
            (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux1_5 from by linarith only [
            (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
            (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
            (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux1_2.2)]),
            (show ((3519 * 1) : ℝ) < (64 * aux1_5) from aux1_42), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
            (show (aux1_29 : ℝ) ≤ (aux1_32 + (2 * (@Rules.L false 2))) from @Rules.compareLe false false false 0 2 aux1_28 aux1_31
            aux1_30.1 (show (aux1_28 : ℝ) ≤ (4 * aux1_31) from by
            have normalize0 := (show (aux1_36 : ℝ) ≤ (aux1_54 + ((↑(1 : ℕ) : ℝ) *
                (@Rules.L false 2))) from @Rules.compareLe false false false 0 1 aux1_35 aux1_44 aux1_43
                (show (aux1_35 : ℝ) ≤ (2 * aux1_44) from by linarith only [(show (aux1_35 : ℝ) = (aux1_44 + 3) from aux1_45),
                (show (3 : ℝ) ≤ aux1_44 from by linarith only [(show (3 : ℝ) ≤ (3 * 1) from @RealTerm.eqLe 3 (3 * 1) aux1_48),
                (show ((167435567101 * 1) : ℝ) < aux1_44 from by linarith only [(show (3 : ℝ) ≤ (3 * 1)
                from @RealTerm.eqLe 3 (3 * 1) aux1_48), (show ((167435567104 * 1) : ℝ) < aux1_35
                from @chainSW (167435567104 * 1) aux1_28 aux1_35 (show ((167435567104 * 1) : ℝ) < aux1_28 from by linarith only [
                (show ((2554880 * 1) : ℝ) < aux1_29 from @chainSW (2554880 * 1) aux1_4 aux1_29
                (show ((2554880 * 1) : ℝ) < aux1_4 from by linarith only [(show ((3519 * 1) : ℝ) < (64 * aux1_5) from aux1_42),
                (show ((65536 * aux1_5) : ℝ) < (aux1_4 + (1048576 * 1)) from ((@Rules.log_rules false aux1_4).2).1
                ((@Rules.powEvenRules (((↑p.B : ℝ) : ℝ)) 4 (@Rules.powEven 2)).1))]) (@RealTerm.eqGe aux1_29 aux1_4 aux1_30.2)),
                (show ((65536 * aux1_29) : ℝ) < (aux1_28 + (1048576 * 1)) from ((@Rules.log_rules false aux1_28).2).1
                (@RealTerm.weaken ((0 : ℝ)) aux1_28 aux1_30.1))]) (@RealTerm.weaken aux1_28 aux1_35 aux1_37)),
                (show (aux1_35 : ℝ) = (aux1_44 + 3) from aux1_45)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])]))
            simp only [Nat.cast_zero, Nat.cast_one] at normalize0
            linarith only [(show (aux1_28 : ℝ) < aux1_35 from aux1_37), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux1_2.2), (show (aux1_29 : ℝ) = aux1_4 from aux1_30.2),
                (show (aux1_35 : ℝ) = (aux1_44 + 3) from aux1_45), (show (aux1_44 : ℝ) = aux1_46 from aux1_47),
                (show (aux1_54 : ℝ) = aux1_55 from @Rules.compareEq false aux1_44 aux1_46 aux1_47),
                (show (3 : ℝ) = (3 * 1) from aux1_48), (show (aux1_46 : ℝ) = (3 * aux1_49) from aux1_51),
                (show (aux1_49 : ℝ) = aux1_31 from aux1_52), (show (aux1_56 : ℝ) = aux1_32
                from @Rules.compareEq false aux1_49 aux1_31 aux1_52), (show ((256 * aux1_57) : ℝ) ≤ (406 *
                (@Rules.L false 2)) from (@Rules.Scale.enclose false 3 256 405 406 rfl rfl).2),
                (show (aux1_29 : ℝ) < aux1_36 from aux1_38), (show ((65536 * aux1_32) : ℝ) < (aux1_31 + (1048576 * 1))
                from aux1_53), (show (aux1_55 : ℝ) = (aux1_56 + aux1_57) from
                (@Rules.Scale.lift false aux1_46 aux1_49 false 3 1 aux1_50 rfl).1
                (@chainSW ((0 : ℝ)) aux1_31 aux1_49 (aux1_34.1 aux1_41) (@RealTerm.eqGe aux1_49 aux1_31 aux1_52))),
                (show ((18446744073709551616 * 1) : ℝ) < aux1_4 from @RealTerm.notLe aux1_4 (18446744073709551616 * 1) (@revLe
                (@RealTerm.le aux1_4 (18446744073709551616 * 1)) aux1_5 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
                (@Rules.compareLe false false false 0 64 aux1_4 1 (aux1_6.1 aux1_25))
                (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux1_5 from by linarith only [
                (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
                (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
                (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux1_2.2)]),
                (show ((3519 * 1) : ℝ) < (64 * aux1_5) from aux1_42), (show (((0 : ℝ)) : ℝ) < 1
                from @Rules.one_rule)]))), normalize0]))]))]))]))
  · intro i j hij
    apply fm
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hN.le
  · simpa
  · simpa [hN.ne']
  · intro i
    refine (hf _ _ (by gcongr; exact Nat.le_succ _)).trans ?_
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
    have hspan : H p - L p = 4 * ρ p := by rw [H, L]; ring
    rw [hspan]
    exact (Classical.byContradiction (fun premise1
        => let aux1_0 : ℝ := (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) * 100⁻¹ : ℝ);
        let aux1_1 : ℝ := @Rules.L true aux1_0;
        let aux1_2 : ℝ := (4 * (1 / (↑p.q : ℝ)) * (1 / (Nat.cast (p.m ^ 2) : ℝ)) : ℝ);
        let aux1_3 : ℝ := @Rules.L true aux1_2;
        let aux1_4 := @Asym.realNLe aux1_2 ((1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) / 100 : ℝ)) premise1;
        let aux1_5 : ℝ := (1 * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_6 : ℝ := ((10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_7 : ℝ := (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_8 := @Rules.inv_rules true aux1_7;
        let aux1_9 : ℝ := (10 * (↑p.q : ℝ) : ℝ);
        let aux1_10 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_11 := @Rules.mul_rules true aux1_9 aux1_10;
        let aux1_12 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_13 := @Rules.Scale.nat 1000000;
        let aux1_14 := show (((0 : ℝ)) : ℝ) < aux1_12 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux1_12 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_12 1 false 1000000 0 aux1_13)];
        let aux1_15 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
        let aux1_16 := @chainSW ((0 : ℝ)) aux1_12 (((↑p.q : ℝ) : ℝ)) aux1_14 aux1_15;
        let aux1_17 := @Rules.Scale.left 10 (((↑p.q : ℝ) : ℝ)) false 10 1 (@Rules.Scale.nat 10);
        let aux1_18 := @Rules.Scale.linear aux1_9 (((↑p.q : ℝ) : ℝ)) false 10 0 aux1_17;
        let aux1_19 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_20 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
        let aux1_21 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
        let aux1_22 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
        let aux1_23 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
        let aux1_24 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
        let aux1_25 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
        let aux1_26 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_16 aux1_25;
        let aux1_27 := @Rules.nat_pow p.B 500;
        let aux1_28 := @chainSW ((0 : ℝ)) aux1_23 aux1_22 (aux1_24.1 aux1_26) (@RealTerm.eqGe aux1_22 aux1_23 aux1_27);
        let aux1_29 := @Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1);
        let aux1_30 := @chainSW ((0 : ℝ)) aux1_22 (((↑p.m : ℝ) : ℝ)) aux1_28 aux1_29;
        let aux1_31 := @Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4);
        let aux1_32 := show (((0 : ℝ)) : ℝ) < aux1_21 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ))
            from aux1_30), (show (aux1_21 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ))) from @Rules.Scale.linear aux1_21
            (((↑p.m : ℝ) : ℝ)) false 4 0 aux1_31)];
        let aux1_33 := @Rules.nat_mul 4 p.m;
        let aux1_34 := @Rules.nat_mul (4 * p.m) p.B;
        let aux1_35 := aux1_11.1 (show (((0 : ℝ)) : ℝ) < aux1_9 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ)) from aux1_16), (show (aux1_9 : ℝ) = (10 * (((↑p.q : ℝ) : ℝ)))
            from aux1_18)]) (@chainSW ((0 : ℝ)) aux1_19 aux1_10 ((@Rules.mul_rules true aux1_20 (((↑p.B : ℝ) : ℝ))).1
            (@chainSW ((0 : ℝ)) aux1_21 aux1_20 aux1_32 (@RealTerm.eqGe aux1_20 aux1_21 aux1_33)) aux1_26)
            (@RealTerm.eqGe aux1_10 aux1_19 aux1_34));
        let aux1_36 := @Rules.Scale.linear aux1_5 aux1_6 false 1 0 (@Rules.Scale.left 1 aux1_6 false 1 1 @Rules.Scale.one);
        let aux1_37 := @chainSW ((0 : ℝ)) aux1_6 aux1_5 (aux1_8.2.1 aux1_35) (@RealTerm.eqGe aux1_5 aux1_6 aux1_36);
        let aux1_38 : ℝ := (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) : ℝ);
        let aux1_39 := @Rules.Scale.right aux1_38 100⁻¹ false 1 100 (@Rules.Scale.inv 100 false 100 1 (@Rules.Scale.nat 100));
        let aux1_40 := @Rules.Scale.linear aux1_0 aux1_38 false 1 99 aux1_39;
        let aux1_41 : ℝ := @Rules.L true aux1_23;
        let aux1_42 : ℝ := @Rules.L true aux1_22;
        let aux1_43 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
        let aux1_44 : ℝ := @Rules.L true aux1_6;
        let aux1_45 : ℝ := @Rules.L true aux1_5;
        let aux1_46 : ℝ := (1 * (Nat.cast (p.m ^ 2) : ℝ)⁻¹ : ℝ);
        let aux1_47 : ℝ := @Rules.L true aux1_46;
        let aux1_48 : ℝ := ((Nat.cast (p.m ^ 2) : ℝ)⁻¹ : ℝ);
        let aux1_49 : ℝ := @Rules.L true aux1_48;
        let aux1_50 : ℝ := @Rules.L true aux1_7;
        let aux1_51 : ℝ := (1 * (↑p.q : ℝ)⁻¹ : ℝ);
        let aux1_52 : ℝ := @Rules.L true aux1_51;
        let aux1_53 : ℝ := @Rules.L true (((↑p.q : ℝ)⁻¹ : ℝ));
        let aux1_54 := @Rules.Scale.linear aux1_51 (((↑p.q : ℝ)⁻¹ : ℝ)) false 1 0
            (@Rules.Scale.left 1 (((↑p.q : ℝ)⁻¹ : ℝ)) false 1 1 @Rules.Scale.one);
        let aux1_55 : ℝ := ((Nat.cast (p.m ^ 2) : ℝ) : ℝ);
        let aux1_56 : ℝ := @Rules.L true aux1_55;
        let aux1_57 : ℝ := @Rules.Scale.K true 4 1;
        let aux1_58 : ℝ := @Rules.Scale.K true 2 1;
        let aux1_59 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
        let aux1_60 := @Rules.inv_rules true (((↑p.q : ℝ) : ℝ));
        let aux1_61 : ℝ := ((↑p.m : ℝ) ^ 2 : ℝ);
        let aux1_62 : ℝ := @Rules.L true aux1_61;
        let aux1_63 : ℝ := @Rules.L true aux1_10;
        let aux1_64 : ℝ := @Rules.L true aux1_19;
        let aux1_65 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
        let aux1_66 : ℝ := @Rules.Scale.K true 10 1;
        let aux1_67 : ℝ := @Rules.Scale.K true 5 1;
        let aux1_68 : ℝ := ((↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
        let aux1_69 : ℝ := @Rules.L true aux1_68;
        let aux1_70 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
        let aux1_71 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
        let aux1_72 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
        let aux1_73 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
        let aux1_74 := @Monomial.Proof.single aux1_20;
        let aux1_75 : ℝ := @Rules.Scale.K true 1000000 1;
        let aux1_76 : ℝ := @Rules.L true aux1_12;
        let aux1_77 : ℝ := @Rules.Scale.K true 15625 1;
        let aux1_78 : ℝ := @Rules.Scale.K true 100 1;
        let aux1_79 : ℝ := @Rules.Scale.K true 1 100;
        let aux1_80 : ℝ := @Rules.Scale.K true 25 1;
        let aux1_81 : ℝ := @Rules.L true aux1_9;
        let aux1_82 : ℝ := (4 * (1 / (↑p.q : ℝ)) : ℝ);
        let aux1_83 : ℝ := @Rules.L true aux1_82;
        let aux1_84 : ℝ := (1 / (↑p.q : ℝ) : ℝ);
        let aux1_85 : ℝ := @Rules.L true aux1_21;
        let aux1_86 := @Rules.mul_rules true (((↑p.B : ℝ) : ℝ)) aux1_21;
        show False from by
            have normalize0 := (show (aux1_66 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_58) + aux1_67)
                from @Rules.Scale.Kproduct true 10 1 2 5 rfl rfl)
            simp only [Nat.cast_zero, Nat.cast_one] at normalize0
            linarith only [(show (aux1_1 : ℝ) < aux1_3 from @liftLt true aux1_0 aux1_2 aux1_4
                (show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_5 from aux1_37),
                (show ((100 * aux1_0) : ℝ) = aux1_5 from aux1_40)])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                (show (aux1_42 : ℝ) = aux1_41 from @Rules.compareEq true aux1_22 aux1_23 aux1_27),
                (show (aux1_41 : ℝ) = (500 * aux1_43) from aux1_24.2.1), (show (aux1_45 : ℝ) = aux1_44
                from @Rules.compareEq true aux1_5 aux1_6 aux1_36), (show (aux1_47 : ℝ) = aux1_49
                from @Rules.compareEq true aux1_46 aux1_48 (@Rules.Scale.linear aux1_46 aux1_48 false 1 0
                (@Rules.Scale.left 1 aux1_48 false 1 1 @Rules.Scale.one))), (show (aux1_44 : ℝ) = (-aux1_50) from aux1_8.1),
                (show (aux1_52 : ℝ) = aux1_53 from @Rules.compareEq true aux1_51 (((↑p.q : ℝ)⁻¹ : ℝ)) aux1_54),
                (show (aux1_49 : ℝ) = (-aux1_56) from (@Rules.inv_rules true aux1_55).1),
                (show (aux1_57 : ℝ) = (2 * aux1_58) from @Rules.Scale.Kpower true 4 2 2 rfl),
                (show (aux1_53 : ℝ) = (-aux1_59) from aux1_60.1), (show (aux1_56 : ℝ) = aux1_62
                from @Rules.compareEq true aux1_55 aux1_61 (@Rules.nat_pow p.m 2)),
                (show (aux1_58 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                (show (aux1_63 : ℝ) = aux1_64 from @Rules.compareEq true aux1_10 aux1_19 aux1_34),
                (show (aux1_62 : ℝ) = (2 * aux1_65) from (((@Rules.npowLit true (((↑p.m : ℝ) : ℝ)) 2 rfl).2).2).1), normalize0,
                (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_67) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                (show (aux1_64 : ℝ) = aux1_69 from @Rules.compareEq true aux1_19 aux1_68
                (@Monomial.Proof.dist (((↑p.B : ℝ) : ℝ)) aux1_20 aux1_21 aux1_19 aux1_68
                (@Monomial.Proof.join (((↑p.B : ℝ) * (Nat.cast (4 * p.m) : ℝ) : ℝ)) aux1_19 aux1_70
                (@Monomial.Proof.merge (((↑p.B : ℝ) : ℝ)) aux1_20 aux1_71 aux1_72 aux1_70 aux1_73 aux1_74
                (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_72 aux1_72 (@Monomial.Proof.left aux1_72)))
                (@Monomial.Proof.merge aux1_20 (((↑p.B : ℝ) : ℝ)) aux1_72 aux1_71 aux1_70 aux1_74 aux1_73
                (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_72 1 aux1_72 (@Monomial.Proof.right aux1_72))))
                (@Monomial.Proof.rfl' aux1_68) aux1_33)), (show (aux1_76 : ℝ) = aux1_75
                from @Rules.Scale.liftUnit true aux1_12 false 1000000 1 aux1_13),
                (show (aux1_75 : ℝ) = ((6 * aux1_58) + aux1_77) from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
                (show (aux1_79 : ℝ) = (-aux1_78) from @Rules.Scale.Kinv true 100),
                (show (aux1_77 : ℝ) = (6 * aux1_67) from @Rules.Scale.Kpower true 15625 6 5 rfl),
                (show (aux1_78 : ℝ) = ((2 * aux1_58) + aux1_80) from @Rules.Scale.Kproduct true 100 2 2 25 rfl rfl),
                (show (aux1_80 : ℝ) = (2 * aux1_67) from @Rules.Scale.Kpower true 25 2 5 rfl),
                (show (aux1_76 : ℝ) ≤ aux1_59 from @liftLe true aux1_12 (((↑p.q : ℝ) : ℝ)) aux1_15 aux1_14),
                (show (aux1_59 : ℝ) ≤ aux1_43 from @liftLe true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_25 aux1_16),
                (show (aux1_81 : ℝ) = (aux1_59 + aux1_66) from (@Rules.Scale.lift true aux1_9
                (((↑p.q : ℝ) : ℝ)) false 10 1 aux1_17 rfl).1 aux1_16), (show (aux1_42 : ℝ) ≤ aux1_65
                from @liftLe true aux1_22 (((↑p.m : ℝ) : ℝ)) aux1_29 aux1_28),
                (show (aux1_83 : ℝ) = (aux1_52 + aux1_57) from (@Rules.Scale.lift true aux1_82 aux1_84 false 4 1
                (@Rules.Scale.left 4 aux1_84 false 4 1 (@Rules.Scale.nat 4)) rfl).1
                (@chainSW ((0 : ℝ)) (((↑p.q : ℝ)⁻¹ : ℝ)) aux1_51 (aux1_60.2.1 aux1_16)
                (@RealTerm.eqGe aux1_51 (((↑p.q : ℝ)⁻¹ : ℝ)) aux1_54))), (show (aux1_85 : ℝ) = (aux1_65 + aux1_57) from
                (@Rules.Scale.lift true aux1_21 (((↑p.m : ℝ) : ℝ)) false 4 1 aux1_31 rfl).1 aux1_30),
                (show (aux1_3 : ℝ) = (aux1_83 + aux1_47) from (((((((((((@Rules.mul_rules true aux1_82 ((1 / (Nat.cast
                (p.m ^ 2) : ℝ) : ℝ))).2).2).2).2).2).2).2).2).2).2).1 (@chainWS ((0 : ℝ)) aux1_0 aux1_2
                (show (((0 : ℝ)) : ℝ) ≤ aux1_0 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ aux1_5
                from @chainWW ((0 : ℝ)) aux1_6 aux1_5 (aux1_8.2.2.2.1 (aux1_11.2.2.2.2.1
                (show (((0 : ℝ)) : ℝ) ≤ aux1_9 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from
                (@Rules.nat_rules p.q).1), (show (aux1_9 : ℝ) = (10 * (((↑p.q : ℝ) : ℝ)))
                from aux1_18)]) ((@Rules.nat_rules (4 * p.m * p.B)).1))) (@RealTerm.eqGe aux1_5 aux1_6 aux1_36)),
                (show ((100 * aux1_0) : ℝ) = aux1_5 from aux1_40)]) aux1_4)),
                (show (aux1_69 : ℝ) = (aux1_43 + aux1_85) from aux1_86.2.2.2.2.2.2.2.2.2.2.1 (aux1_86.1 aux1_26 aux1_32)),
                (show (aux1_50 : ℝ) = (aux1_81 + aux1_63) from aux1_11.2.2.2.2.2.2.2.2.2.2.1 aux1_35),
                (show (aux1_1 : ℝ) = (aux1_45 + aux1_79) from (@Rules.Scale.lift true aux1_0 aux1_38 false 1 100 aux1_39 rfl).1
                aux1_37)]))
  · exact ⟨⟨N, by omega⟩, by simpa [hN.ne']⟩
  · exact ⟨⟨2 * N, by omega⟩, by simpa [hN.ne']⟩

namespace Grid

variable {c : Frame p} (g : Grid c)

/- Fan in clock coordinates, with the grid cuts. -/
def fan : Fan g.n where
  x := c.normal
  y := axis
  x_ne_zero := c.normal_ne
  diff_ne := c.normalLag_ne
  cut := g.cut
  mono := g.mono

/- Indices of bins on the clock fan. -/
abbrev Bin := Fan.Bin g.n

lemma card_le : (Fintype.card g.Bin : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 4) := by
  simpa [Bin] using g.size

/- Bin time: lower endpoint for finite bins, edge of grid for tails. -/
def time : g.Bin → ℝ
  | .back | .low => L p
  | .mid i => g.cut i.castSucc
  | .high => H p

lemma time_bounds (i : g.Bin) : L p ≤ g.time i ∧ g.time i ≤ H p := by
  have h : L p ≤ H p := by linarith only [rates p]
  cases i with
  | mid i =>
    rw [← g.first, ← g.last]
    exact ⟨g.mono (Fin.zero_le _), g.mono (Fin.le_last _)⟩
  | _ => simp [time, h]

lemma span (i j : g.Bin) : g.time i - g.time j ≤ 4 / p.q := by
  have h : H p - L p = 4 / p.q := by unfold H L ρ; ring
  exact (sub_le_sub (g.time_bounds i).2 (g.time_bounds j).1).trans_eq h

/- End bins, assigned to the output time window. -/
def IsEnd : g.Bin → Prop
  | .mid i => c.openTime ≤ g.cut i.castSucc ∧ g.cut i.succ ≤ c.closeTime
  | _ => False

open scoped Classical in
/- Set of indices satisfying `IsEnd`. -/
def ends : Finset g.Bin := Finset.univ.filter g.IsEnd

lemma mem_ends {i : g.Bin} : i ∈ g.ends ↔ g.IsEnd i := by
  simp [ends]

lemma end_time_ge {i : g.Bin} (h : i ∈ g.ends) : 1 + ρ p / 2 ≤ g.time i := by
  replace h := g.mem_ends.mp h
  cases i with
  | mid i => exact c.output_times.1.trans h.1
  | _ => exact h.elim

/- Open output sector meets only closed bins assigned to that sector. -/
lemma end_of_cover {i : g.Bin} {P : Plane} (h : P ∈ g.fan.cover i)
    (hw : c.Iw.interior P) : i ∈ g.ends := by
  have he : 0 < c.ell P :=
    (mul_pos (by linarith only [rates p]) hw.1).trans_le (c.ell_output hw)
  obtain ⟨hlo, hhi⟩ := (c.interior_output_iff hw.1).mp hw
  apply g.mem_ends.mpr
  cases i with
  | back => exact (he.not_ge h).elim
  | low =>
    have hs : P 0 ≤ L p * c.ell P := by
      rw [← axis_inner, ← g.first]
      exact h.2
    have hlt := (mul_lt_mul_iff_left₀ he).mp (hlo.trans_le hs)
    exfalso
    linarith only [hlt, c.output_times, rates p]
  | high =>
    have hs : H p * c.ell P ≤ P 0 := by
      rw [← axis_inner, ← g.last]
      exact h.2
    have hlt := (mul_lt_mul_iff_left₀ he).mp (hs.trans_lt hhi)
    exfalso
    linarith only [hlt, c.output_times, rates p]
  | mid i =>
    have hbounds : g.cut i.castSucc * c.ell P ≤ P 0 ∧ P 0 ≤ g.cut i.succ * c.ell P := by
      rw [← axis_inner]
      exact h.2
    constructor
    · have hlt := (mul_lt_mul_iff_left₀ he).mp (hlo.trans_le hbounds.2)
      obtain ⟨j, hj⟩ := g.has_openTime
      rw [← hj] at hlt ⊢
      have := g.mono.reflect_lt hlt
      exact g.mono (Nat.le_of_lt_succ this)
    · have hlt := (mul_lt_mul_iff_left₀ he).mp (hbounds.1.trans_lt hhi)
      obtain ⟨j, hj⟩ := g.has_closeTime
      rw [← hj] at hlt ⊢
      have := g.mono.reflect_lt hlt
      exact g.mono this

/- Open bins at the end lie inside the open output sector. -/
lemma end_inside {i : g.Bin} {P : Plane} (hi : i ∈ g.ends)
    (h : P ∈ g.fan.inside i) : c.Iw.interior P := by
  replace hi := g.mem_ends.mp hi
  cases i with
  | mid i =>
    have he : 0 < c.ell P := h.1
    have hb : c.openTime * c.ell P < P 0 ∧ P 0 < c.closeTime * c.ell P := by
      rw [← axis_inner]
      exact ⟨(mul_le_mul_of_nonneg_right hi.1 he.le).trans_lt h.2.1,
        h.2.2.trans_le (mul_le_mul_of_nonneg_right hi.2 he.le)⟩
    refine (c.interior_output_iff ?_).mpr hb
    exact (mul_pos (by linarith only [c.output_times, rates p]) he).trans hb.1
  | _ => exact hi.elim

/- Timestamp test on a closed bin, with the obvious exceptions for tails. -/
lemma stamp {P : Plane} {i : g.Bin} (he : 0 < c.ell P)
    (h : P ∈ g.fan.cover i) :
    (g.time i = L p ∨ g.time i * c.ell P ≤ P 0) ∧
    (g.time i = H p ∨ P 0 ≤ (g.time i + δ p) * c.ell P) := by
  cases i with
  | back => exact (he.not_ge h).elim
  | low =>
    refine ⟨.inl rfl, .inr ?_⟩
    rw [← axis_inner]
    refine h.2.trans (mul_le_mul_of_nonneg_right ?_ he.le)
    change g.cut 0 ≤ L p + _
    linarith only [g.first, rates p]
  | high =>
    refine ⟨.inr ?_, .inl rfl⟩
    rw [← axis_inner, time, ← g.last]
    exact h.2
  | mid i =>
    rw [← axis_inner]
    refine ⟨.inr h.2.1, .inr (h.2.2.trans (mul_le_mul_of_nonneg_right ?_ he.le))⟩
    change g.cut i.succ ≤ g.cut i.castSucc + _
    linarith only [g.small i]

lemma lag_of_cover {P : Plane} {i : g.Bin} (he : 0 < c.ell P)
    (h : P ∈ g.fan.cover i)
    (hl : L p * c.ell P ≤ P 0) (hh : P 0 ≤ H p * c.ell P) :
    0 ≤ c.lag (g.time i) P ∧ c.lag (g.time i) P ≤ δ p * c.ell P := by
  unfold Frame.lag
  constructor
  · exact sub_nonneg.mpr ((g.stamp he h).1.elim (fun heq ↦ heq.symm ▸ hl) id)
  · rcases (g.stamp he h).2 with heq | hle
    · rw [heq]
      exact (sub_nonpos.mpr hh).trans
        (mul_nonneg (by linarith only [rates p]) he.le)
    · linarith only [hle]

end Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/Motion.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Speed geometry: forward and backward invariants

In a transition from `P` to `R = Q + P`, letter momentum `Q` is in the bit sector or
extremely small. In particular, up to the one-step slack `δ`, it can only
* increase the horizontal coordinate,
* decrease `ell`, and
* increase `lag t` for `0 ≤ t ≤ 2`.

This monotonicity lets us bound trajectories both **forward** (from the anchor)
and **backward** (from the endpoint). Intersecting the two invariants pins `ell`
between `0.8` and `2`, and horizontal coordinate divided by `ell` between `L` and
`H`. Now the bins track this time near-exactly, so we can compare time displacement
with horizontal letter momentum locally.

Here we prove the estimates on the plane, for later transfer. -/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

/- A little above the lowest time `L`. -/
def L' (p : Params) : ℝ := 1 - ρ p / 2

namespace Frame

variable (c : Frame p)

/- Forward invariant at degree `n`. -/
def Forward (n : ℕ) (P : Plane) : Prop :=
  -(ρ p / 100) - n * δ p ≤ c.lag (L' p) P

/- Backward invariant at degree `n`. -/
def Target (n : ℕ) (P : Plane) : Prop :=
  0.8 + n * δ p ≤ c.ell P ∧
  P 0 ≤ 1.2 - n * δ p ∧
  c.lag (H p) P ≤ -(n * δ p)

/- The anchor's momentum is here (inside its sector or small). -/
def Anchor (P : Plane) : Prop :=
  c.Iy.interior P ∨ p.M ^ 10 * ‖P‖ ≤ 1

/- Each letter's momentum is here (inside the bit sector or small). -/
def Letter (P : Plane) : Prop :=
  c.Ix.interior P ∨ p.Z * ‖P‖ ≤ 1

/- Consequences of a bound outside a sector from a holding wall. -/
lemma tiny {P : Plane} {ε : ℝ} (h : p.M ^ 4 * ‖P‖ ≤ ε) :
    |P 0| ≤ ε ∧ |c.ell P| ≤ ε ∧ ∀ t : ℝ, |t| ≤ 2 → |c.lag t P| ≤ ε := by
  have hM : 1 ≤ p.M := by linarith only [M_large p]
  refine ⟨le_trans (PiLp.norm_apply_le P 0) (le_trans ?_ h),
    (c.abs_ell_le _).trans (le_trans ?_ h),
    fun t ht ↦ (c.abs_lag_le ht _).trans h⟩
  · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by decide)) (by positivity)

private lemma tiny_anchor {P : Plane} (h : p.M ^ 10 * ‖P‖ ≤ 1) :
    p.M ^ 4 * ‖P‖ ≤ ρ p / 100 := by
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (1 / (↑p.q : ℝ) * 100⁻¹ : ℝ);
      let aux1_1 : ℝ := @Rules.L true aux1_0;
      let aux1_2 : ℝ := @Rules.L true (p.M ^ 4 * ‖P‖);
      let aux1_3 := @Asym.realNLe (p.M ^ 4 * ‖P‖) ((1 / (↑p.q : ℝ) / 100 : ℝ)) premise1;
      let aux1_4 : ℝ := (1 * (↑p.q : ℝ)⁻¹ : ℝ);
      let aux1_5 := @Rules.inv_rules true (((↑p.q : ℝ) : ℝ));
      let aux1_6 : ℝ := ((↑1000000 : ℝ) : ℝ);
      let aux1_7 := @Rules.Scale.nat 1000000;
      let aux1_8 := show (((0 : ℝ)) : ℝ) < aux1_6 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux1_6 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_6 1 false 1000000 0 aux1_7)];
      let aux1_9 := @Asym.natLe 1000000 p.q p.q_lower;
      let aux1_10 := @chainSW ((0 : ℝ)) aux1_6 (((↑p.q : ℝ) : ℝ)) aux1_8 aux1_9;
      let aux1_11 := @Rules.Scale.linear aux1_4 (((↑p.q : ℝ)⁻¹ : ℝ)) false 1 0
          (@Rules.Scale.left 1 (((↑p.q : ℝ)⁻¹ : ℝ)) false 1 1 @Rules.Scale.one);
      let aux1_12 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ)⁻¹ : ℝ)) aux1_4 (aux1_5.2.1 aux1_10)
          (@RealTerm.eqGe aux1_4 (((↑p.q : ℝ)⁻¹ : ℝ)) aux1_11);
      let aux1_13 : ℝ := (1 / (↑p.q : ℝ) : ℝ);
      let aux1_14 := @Rules.Scale.right aux1_13 100⁻¹ false 1 100 (@Rules.Scale.inv 100 false 100 1 (@Rules.Scale.nat 100));
      let aux1_15 := @Rules.Scale.linear aux1_0 aux1_13 false 1 99 aux1_14;
      let aux1_16 : ℝ := @Rules.L true (p.M ^ 10);
      let aux1_17 := (@Rules.npowLit true p.M 10 rfl).2;
      let aux1_18 : ℝ := @Rules.L true (((↑p.q : ℝ)⁻¹ : ℝ));
      let aux1_19 : ℝ := @Rules.L true aux1_4;
      let aux1_20 : ℝ := @Rules.L true (p.M ^ 4);
      let aux1_21 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
      let aux1_22 : ℝ := @Rules.Scale.K true 1000000 1;
      let aux1_23 : ℝ := @Rules.L true aux1_6;
      let aux1_24 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_25 : ℝ := @Rules.Scale.K true 15625 1;
      let aux1_26 : ℝ := @Rules.Scale.K true 125 1;
      let aux1_27 : ℝ := @Rules.Scale.K true 1000 1;
      let aux1_28 : ℝ := @Rules.Scale.K true 100 1;
      let aux1_29 : ℝ := @Rules.Scale.K true 1 100;
      let aux1_30 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_31 : ℝ := @Rules.Scale.K true 25 1;
      let aux1_32 : ℝ := (1000 * (↑p.q : ℝ) : ℝ);
      let aux1_33 : ℝ := @Rules.L true aux1_32;
      let aux1_34 := @Rules.Scale.left 1000 (((↑p.q : ℝ) : ℝ)) false 1000 1 (@Rules.Scale.nat 1000);
      let aux1_35 := show (((0 : ℝ)) : ℝ) < aux1_32 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ))
          from aux1_10), (show (aux1_32 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_32
          (((↑p.q : ℝ) : ℝ)) false 1000 0 aux1_34)];
      let aux1_36 := (((((@Rules.mul_rules true (p.M ^ 4) ‖P‖).2).2).2).2).2;
      let aux1_37 := @chainWS ((0 : ℝ)) aux1_0 (p.M ^ 4 * ‖P‖) (show (((0 : ℝ)) : ℝ) ≤ aux1_0 from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ aux1_4 from @chainWW ((0 : ℝ)) (((↑p.q : ℝ)⁻¹ : ℝ)) aux1_4 (aux1_5.2.2.2.1
          ((@Rules.nat_rules p.q).1)) (@RealTerm.eqGe aux1_4 (((↑p.q : ℝ)⁻¹ : ℝ)) aux1_11)),
          (show ((100 * aux1_0) : ℝ) = aux1_4 from aux1_15)]) aux1_3;
      let aux1_38 : ℝ := @Rules.L true (p.M ^ 10 * ‖P‖);
      let aux1_39 := @Rules.mul_rules true (p.M ^ 10) ‖P‖;
      let aux1_40 := aux1_39.1 (aux1_17.1 (@chainSW ((0 : ℝ)) aux1_32 p.M aux1_35 p.M_lower)) (@RealTerm.notLe ‖P‖ ((0 : ℝ))
          (@revLe (@RealTerm.le ‖P‖ ((0 : ℝ))) (p.M ^ 4 * ‖P‖) ((0 : ℝ)) (aux1_36.1 ((@Rules.powEvenRules p.M 4
          (@Rules.powEven 2)).1)) aux1_37));
      show False from by linarith only [(show (aux1_1 : ℝ) < aux1_2 from @liftLt true aux1_0 (p.M ^ 4 * ‖P‖) aux1_3
          (show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_4 from aux1_12),
          (show ((100 * aux1_0) : ℝ) = aux1_4 from aux1_15)])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((@Rules.L true 1) : ℝ) = ((0 : ℝ)) from @Rules.log_one_rule true),
          (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
          (show (aux1_16 : ℝ) = (10 * (@Rules.L true p.M)) from aux1_17.2.1),
          (show (aux1_19 : ℝ) = aux1_18 from @Rules.compareEq true aux1_4 (((↑p.q : ℝ)⁻¹ : ℝ)) aux1_11),
          (show (aux1_20 : ℝ) = (4 * (@Rules.L true p.M)) from (((@Rules.npowLit true p.M 4 rfl).2).2).1),
          (show (aux1_18 : ℝ) = (-aux1_21) from aux1_5.1), (show (aux1_23 : ℝ) = aux1_22
          from @Rules.Scale.liftUnit true aux1_6 false 1000000 1 aux1_7), (show (aux1_22 : ℝ) = ((6 * aux1_24) + aux1_25)
          from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl), (show (aux1_27 : ℝ) = ((3 * aux1_24) + aux1_26)
          from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl), (show (aux1_29 : ℝ) = (-aux1_28)
          from @Rules.Scale.Kinv true 100), (show (aux1_24 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
          (show (aux1_25 : ℝ) = (6 * aux1_30) from @Rules.Scale.Kpower true 15625 6 5 rfl),
          (show (aux1_26 : ℝ) = (3 * aux1_30) from @Rules.Scale.Kpower true 125 3 5 rfl),
          (show (aux1_28 : ℝ) = ((2 * aux1_24) + aux1_31) from @Rules.Scale.Kproduct true 100 2 2 25 rfl rfl),
          (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_30) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
          (show (aux1_31 : ℝ) = (2 * aux1_30) from @Rules.Scale.Kpower true 25 2 5 rfl),
          (show (aux1_23 : ℝ) ≤ aux1_21 from @liftLe true aux1_6 (((↑p.q : ℝ) : ℝ)) aux1_9 aux1_8),
          (show (aux1_33 : ℝ) ≤ (@Rules.L true p.M) from @liftLe true aux1_32 p.M p.M_lower aux1_35),
          (show (aux1_33 : ℝ) = (aux1_21 + aux1_27) from (@Rules.Scale.lift true aux1_32
          (((↑p.q : ℝ) : ℝ)) false 1000 1 aux1_34 rfl).1 aux1_10), (show (aux1_1 : ℝ) = (aux1_19 + aux1_29) from
          (@Rules.Scale.lift true aux1_0 aux1_13 false 1 100 aux1_14 rfl).1 aux1_12),
          (show (aux1_2 : ℝ) = (aux1_20 + (@Rules.L true ‖P‖)) from aux1_36.2.2.2.2.2.1 aux1_37),
          (show (aux1_38 : ℝ) ≤ (@Rules.L true 1) from @liftLe true (p.M ^ 10 * ‖P‖) 1 h aux1_40),
          (show (aux1_38 : ℝ) = (aux1_16 + (@Rules.L true ‖P‖)) from aux1_39.2.2.2.2.2.2.2.2.2.2.1 aux1_40)]))

set_option maxRecDepth 10000 in
lemma tiny_letter {P : Plane} (h : p.Z * ‖P‖ ≤ 1) :
    p.M ^ 4 * ‖P‖ ≤ δ p := by
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (1 / (10 * (↑p.q : ℝ) * (↑(4 * p.m * p.B) : ℝ)) * 100⁻¹ : ℝ);
      let aux1_1 : ℝ := @Rules.L true aux1_0;
      let aux1_2 : ℝ := @Rules.L true (p.M ^ 4 * ‖P‖);
      let aux1_3 := @Asym.realNLe (p.M ^ 4 * ‖P‖) ((1 / (10 * (↑p.q : ℝ) * (↑(4 * p.m * p.B) : ℝ)) / 100 : ℝ)) premise1;
      let aux1_4 : ℝ := (1 * (10 * (↑p.q : ℝ) * (↑(4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
      let aux1_5 : ℝ := ((10 * (↑p.q : ℝ) * (↑(4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
      let aux1_6 : ℝ := (10 * (↑p.q : ℝ) * (↑(4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_7 := @Rules.inv_rules true aux1_6;
      let aux1_8 : ℝ := (10 * (↑p.q : ℝ) : ℝ);
      let aux1_9 : ℝ := ((↑(4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_10 := @Rules.mul_rules true aux1_8 aux1_9;
      let aux1_11 : ℝ := ((↑1000000 : ℝ) : ℝ);
      let aux1_12 := @Rules.Scale.nat 1000000;
      let aux1_13 := show (((0 : ℝ)) : ℝ) < aux1_11 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux1_11 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_11 1 false 1000000 0 aux1_12)];
      let aux1_14 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
      let aux1_15 := @chainSW ((0 : ℝ)) aux1_11 (((↑p.q : ℝ) : ℝ)) aux1_13 aux1_14;
      let aux1_16 := @Rules.Scale.left 10 (((↑p.q : ℝ) : ℝ)) false 10 1 (@Rules.Scale.nat 10);
      let aux1_17 := @Rules.Scale.linear aux1_8 (((↑p.q : ℝ) : ℝ)) false 10 0 aux1_16;
      let aux1_18 : ℝ := ((↑(4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
      let aux1_19 : ℝ := ((↑(4 * p.m) : ℝ) : ℝ);
      let aux1_20 : ℝ := ((↑4 : ℝ) * (↑p.m : ℝ) : ℝ);
      let aux1_21 : ℝ := ((↑(p.B ^ 500) : ℝ) : ℝ);
      let aux1_22 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
      let aux1_23 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
      let aux1_24 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
      let aux1_25 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_15 aux1_24;
      let aux1_26 := @Rules.nat_pow p.B 500;
      let aux1_27 := @chainSW ((0 : ℝ)) aux1_22 aux1_21 (aux1_23.1 aux1_25) (@RealTerm.eqGe aux1_21 aux1_22 aux1_26);
      let aux1_28 := ((Params.lower p).2).2;
      let aux1_29 := @Asym.natLe (p.B ^ 500) p.m aux1_28.1;
      let aux1_30 := @chainSW ((0 : ℝ)) aux1_21 (((↑p.m : ℝ) : ℝ)) aux1_27 aux1_29;
      let aux1_31 := @Rules.Scale.left (((↑4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4);
      let aux1_32 := show (((0 : ℝ)) : ℝ) < aux1_20 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ))
          from aux1_30), (show (aux1_20 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ))) from @Rules.Scale.linear aux1_20
          (((↑p.m : ℝ) : ℝ)) false 4 0 aux1_31)];
      let aux1_33 := @Rules.nat_mul 4 p.m;
      let aux1_34 := @Rules.nat_mul (4 * p.m) p.B;
      let aux1_35 := aux1_10.1 (show (((0 : ℝ)) : ℝ) < aux1_8 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ)) from aux1_15), (show (aux1_8 : ℝ) = (10 * (((↑p.q : ℝ) : ℝ)))
          from aux1_17)]) (@chainSW ((0 : ℝ)) aux1_18 aux1_9 ((@Rules.mul_rules true aux1_19 (((↑p.B : ℝ) : ℝ))).1
          (@chainSW ((0 : ℝ)) aux1_20 aux1_19 aux1_32 (@RealTerm.eqGe aux1_19 aux1_20 aux1_33)) aux1_25)
          (@RealTerm.eqGe aux1_9 aux1_18 aux1_34));
      let aux1_36 := @Rules.Scale.linear aux1_4 aux1_5 false 1 0 (@Rules.Scale.left 1 aux1_5 false 1 1 @Rules.Scale.one);
      let aux1_37 := @chainSW ((0 : ℝ)) aux1_5 aux1_4 (aux1_7.2.1 aux1_35) (@RealTerm.eqGe aux1_4 aux1_5 aux1_36);
      let aux1_38 : ℝ := (1 / (10 * (↑p.q : ℝ) * (↑(4 * p.m * p.B) : ℝ)) : ℝ);
      let aux1_39 := @Rules.Scale.right aux1_38 100⁻¹ false 1 100 (@Rules.Scale.inv 100 false 100 1 (@Rules.Scale.nat 100));
      let aux1_40 := @Rules.Scale.linear aux1_0 aux1_38 false 1 99 aux1_39;
      let aux1_41 : ℝ := @Rules.L true aux1_22;
      let aux1_42 : ℝ := @Rules.L true aux1_21;
      let aux1_43 : ℝ := ((↑p.m : ℝ) * p.M : ℝ);
      let aux1_44 : ℝ := @Rules.L true aux1_43;
      let aux1_45 : ℝ := (((↑p.m : ℝ) * p.M) ^ 60 : ℝ);
      let aux1_46 : ℝ := @Rules.L true aux1_45;
      let aux1_47 := (@Rules.npowLit true aux1_43 60 rfl).2;
      let aux1_48 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
      let aux1_49 : ℝ := @Rules.L true aux1_5;
      let aux1_50 : ℝ := @Rules.L true aux1_4;
      let aux1_51 : ℝ := @Rules.L true (p.M ^ 4);
      let aux1_52 : ℝ := @Rules.L true aux1_6;
      let aux1_53 : ℝ := @Rules.L true aux1_9;
      let aux1_54 : ℝ := @Rules.L true aux1_18;
      let aux1_55 : ℝ := @Rules.Scale.K true 10 1;
      let aux1_56 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_57 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_58 : ℝ := ((↑p.B : ℝ) * ((↑4 : ℝ) * (↑p.m : ℝ)) : ℝ);
      let aux1_59 : ℝ := @Rules.L true aux1_58;
      let aux1_60 : ℝ := ((↑p.B : ℝ) * ((↑(4 * p.m) : ℝ) * 1) : ℝ);
      let aux1_61 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
      let aux1_62 : ℝ := ((↑(4 * p.m) : ℝ) * 1 : ℝ);
      let aux1_63 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
      let aux1_64 := @Monomial.Proof.single aux1_19;
      let aux1_65 : ℝ := @Rules.Scale.K true 4 1;
      let aux1_66 : ℝ := @Rules.Scale.K true 1000000 1;
      let aux1_67 : ℝ := @Rules.L true aux1_11;
      let aux1_68 : ℝ := @Rules.Scale.K true 15625 1;
      let aux1_69 : ℝ := @Rules.Scale.K true 125 1;
      let aux1_70 : ℝ := @Rules.Scale.K true 1000 1;
      let aux1_71 : ℝ := @Rules.Scale.K true 100 1;
      let aux1_72 : ℝ := @Rules.Scale.K true 1 100;
      let aux1_73 : ℝ := @Rules.Scale.K true 25 1;
      let aux1_74 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
      let aux1_75 : ℝ := (1000 * (↑p.q : ℝ) : ℝ);
      let aux1_76 : ℝ := @Rules.L true aux1_75;
      let aux1_77 := @Rules.Scale.left 1000 (((↑p.q : ℝ) : ℝ)) false 1000 1 (@Rules.Scale.nat 1000);
      let aux1_78 := show (((0 : ℝ)) : ℝ) < aux1_75 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ))
          from aux1_15), (show (aux1_75 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_75
          (((↑p.q : ℝ) : ℝ)) false 1000 0 aux1_77)];
      let aux1_79 : ℝ := @Rules.L true aux1_8;
      let aux1_80 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
      let aux1_81 : ℝ := @Rules.L true aux1_20;
      let aux1_82 := (((((@Rules.mul_rules true (p.M ^ 4) ‖P‖).2).2).2).2).2;
      let aux1_83 := @chainWS ((0 : ℝ)) aux1_0 (p.M ^ 4 * ‖P‖) (show (((0 : ℝ)) : ℝ) ≤ aux1_0 from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ aux1_4 from @chainWW ((0 : ℝ)) aux1_5 aux1_4 (aux1_7.2.2.2.1 (aux1_10.2.2.2.2.1
          (show (((0 : ℝ)) : ℝ) ≤ aux1_8 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from
          (@Rules.nat_rules p.q).1), (show (aux1_8 : ℝ) = (10 * (((↑p.q : ℝ) : ℝ)))
          from aux1_17)]) ((@Rules.nat_rules (4 * p.m * p.B)).1))) (@RealTerm.eqGe aux1_4 aux1_5 aux1_36)),
          (show ((100 * aux1_0) : ℝ) = aux1_4 from aux1_40)]) aux1_3;
      let aux1_84 := @Rules.mul_rules true (((↑p.m : ℝ) : ℝ)) p.M;
      let aux1_85 := aux1_84.1 aux1_30 (@chainSW ((0 : ℝ)) aux1_75 p.M aux1_78 aux1_28.2);
      let aux1_86 := @Rules.mul_rules true (((↑p.B : ℝ) : ℝ)) aux1_20;
      let aux1_87 : ℝ := (((↑p.m : ℝ) * p.M) ^ 60 * ‖P‖ : ℝ);
      let aux1_88 : ℝ := @Rules.L true aux1_87;
      let aux1_89 := @Rules.mul_rules true aux1_45 ‖P‖;
      let aux1_90 := aux1_89.1 (aux1_47.1 aux1_85) (@RealTerm.notLe ‖P‖ ((0 : ℝ)) (@revLe
          (@RealTerm.le ‖P‖ ((0 : ℝ))) (p.M ^ 4 * ‖P‖) ((0 : ℝ)) (aux1_82.1 ((@Rules.powEvenRules p.M 4
          (@Rules.powEven 2)).1)) aux1_83));
      show False from by
          have normalize0 := (show (aux1_55 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_56) + aux1_57)
              from @Rules.Scale.Kproduct true 10 1 2 5 rfl rfl)
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux1_1 : ℝ) < aux1_2 from @liftLt true aux1_0 (p.M ^ 4 * ‖P‖) aux1_3
              (show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_4 from aux1_37),
              (show ((100 * aux1_0) : ℝ) = aux1_4 from aux1_40)])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((@Rules.L true 1) : ℝ) = ((0 : ℝ)) from @Rules.log_one_rule true),
              (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
              (show (aux1_42 : ℝ) = aux1_41 from @Rules.compareEq true aux1_21 aux1_22 aux1_26),
              (show (aux1_46 : ℝ) = (60 * aux1_44) from aux1_47.2.1), (show (aux1_41 : ℝ) = (500 * aux1_48) from aux1_23.2.1),
              (show (aux1_50 : ℝ) = aux1_49 from @Rules.compareEq true aux1_4 aux1_5 aux1_36),
              (show (aux1_51 : ℝ) = (4 * (@Rules.L true p.M)) from (((@Rules.npowLit true p.M 4 rfl).2).2).1),
              (show (aux1_49 : ℝ) = (-aux1_52) from aux1_7.1), (show (aux1_53 : ℝ) = aux1_54
              from @Rules.compareEq true aux1_9 aux1_18 aux1_34), normalize0,
              (show (aux1_56 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
              (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_57) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
              (show (aux1_54 : ℝ) = aux1_59 from @Rules.compareEq true aux1_18 aux1_58
              (@Monomial.Proof.dist (((↑p.B : ℝ) : ℝ)) aux1_19 aux1_20 aux1_18 aux1_58
              (@Monomial.Proof.join (((↑p.B : ℝ) * (↑(4 * p.m) : ℝ) : ℝ)) aux1_18 aux1_60
              (@Monomial.Proof.merge (((↑p.B : ℝ) : ℝ)) aux1_19 aux1_61 aux1_62 aux1_60 aux1_63 aux1_64
              (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_62 aux1_62 (@Monomial.Proof.left aux1_62)))
              (@Monomial.Proof.merge aux1_19 (((↑p.B : ℝ) : ℝ)) aux1_62 aux1_61 aux1_60 aux1_64 aux1_63
              (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_62 1 aux1_62 (@Monomial.Proof.right aux1_62))))
              (@Monomial.Proof.rfl' aux1_58) aux1_33)), (show (aux1_65 : ℝ) = (2 * aux1_56)
              from @Rules.Scale.Kpower true 4 2 2 rfl), (show (aux1_67 : ℝ) = aux1_66
              from @Rules.Scale.liftUnit true aux1_11 false 1000000 1 aux1_12),
              (show (aux1_66 : ℝ) = ((6 * aux1_56) + aux1_68) from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
              (show (aux1_70 : ℝ) = ((3 * aux1_56) + aux1_69) from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl),
              (show (aux1_72 : ℝ) = (-aux1_71) from @Rules.Scale.Kinv true 100),
              (show (aux1_68 : ℝ) = (6 * aux1_57) from @Rules.Scale.Kpower true 15625 6 5 rfl),
              (show (aux1_69 : ℝ) = (3 * aux1_57) from @Rules.Scale.Kpower true 125 3 5 rfl),
              (show (aux1_71 : ℝ) = ((2 * aux1_56) + aux1_73) from @Rules.Scale.Kproduct true 100 2 2 25 rfl rfl),
              (show (aux1_73 : ℝ) = (2 * aux1_57) from @Rules.Scale.Kpower true 25 2 5 rfl),
              (show (aux1_67 : ℝ) ≤ aux1_74 from @liftLe true aux1_11 (((↑p.q : ℝ) : ℝ)) aux1_14 aux1_13),
              (show (aux1_74 : ℝ) ≤ aux1_48 from @liftLe true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_24 aux1_15),
              (show (aux1_76 : ℝ) ≤ (@Rules.L true p.M) from @liftLe true aux1_75 p.M aux1_28.2 aux1_78),
              (show (aux1_79 : ℝ) = (aux1_74 + aux1_55) from (@Rules.Scale.lift true aux1_8
              (((↑p.q : ℝ) : ℝ)) false 10 1 aux1_16 rfl).1 aux1_15), (show (aux1_76 : ℝ) = (aux1_74 + aux1_70) from
              (@Rules.Scale.lift true aux1_75 (((↑p.q : ℝ) : ℝ)) false 1000 1 aux1_77 rfl).1 aux1_15),
              (show (aux1_42 : ℝ) ≤ aux1_80 from @liftLe true aux1_21 (((↑p.m : ℝ) : ℝ)) aux1_29 aux1_27),
              (show (aux1_81 : ℝ) = (aux1_80 + aux1_65) from (@Rules.Scale.lift true aux1_20
              (((↑p.m : ℝ) : ℝ)) false 4 1 aux1_31 rfl).1 aux1_30), (show (aux1_2 : ℝ) = (aux1_51 +
              (@Rules.L true ‖P‖)) from aux1_82.2.2.2.2.2.1 aux1_83), (show (aux1_44 : ℝ) = (aux1_80 +
              (@Rules.L true p.M)) from aux1_84.2.2.2.2.2.2.2.2.2.2.1 aux1_85),
              (show (aux1_59 : ℝ) = (aux1_48 + aux1_81) from aux1_86.2.2.2.2.2.2.2.2.2.2.1 (aux1_86.1 aux1_25 aux1_32)),
              (show (aux1_88 : ℝ) ≤ (@Rules.L true 1) from @liftLe true aux1_87 1 h aux1_90),
              (show (aux1_88 : ℝ) = (aux1_46 + (@Rules.L true ‖P‖)) from aux1_89.2.2.2.2.2.2.2.2.2.2.1 aux1_90),
              (show (aux1_52 : ℝ) = (aux1_79 + aux1_53) from aux1_10.2.2.2.2.2.2.2.2.2.2.1 aux1_35),
              (show (aux1_1 : ℝ) = (aux1_50 + aux1_72) from (@Rules.Scale.lift true aux1_0 aux1_38 false 1 100 aux1_39 rfl).1
              aux1_37)]))

lemma anchor_forward {P : Plane} (hy : c.Anchor P) : c.Forward 0 P := by
  have hr := (rates p).1
  have hl : 0 < L' p ∧ L' p ≤ 1 := by
    unfold L'
    constructor <;> linarith only [rates p]
  simp only [Forward, Nat.cast_zero, zero_mul, sub_zero]
  rcases hy with hy | hy
  · -- Here ell ≤ (1 + ρ²) s. Use (L') (1 + ρ²) ≤ 1.
    have hl' : L' p * (1 + ρ p ^ 2) ≤ 1 := by
      unfold L'
      have := mul_le_mul_of_nonneg_left (rates p).2.1 hr.le
      linarith only [this, pow_nonneg hr.le 3, hr]
    unfold lag
    have := mul_le_mul_of_nonneg_left (c.ell_anchor hy).2 hl.1.le
    linarith only [this, mul_le_mul_of_nonneg_right hl' hy.1.le, hr]
  · exact neg_le_of_abs_le ((c.tiny (tiny_anchor hy)).2.2 _ (by rw [abs_of_pos hl.1]; linarith))

lemma anchor_interior {P : Plane} (hy : c.Anchor P) (ht : c.Target 0 P) :
    c.Iy.interior P := by
  rcases hy with hy | hy
  · exact hy
  · have he := le_of_abs_le (c.tiny (tiny_anchor hy)).2.1
    have hlow : 0.8 ≤ c.ell P := by simpa using ht.1
    linarith only [hlow, he, rates p]

lemma endpoint_target {P : Plane} (hs : P 0 ∈ Set.Icc 0.9 1.1) (hw : c.Iw.interior P) :
    c.Target (2 * p.k) P := by
  have he : 0.85 ≤ c.ell P := by
    apply le_trans _ (c.ell_output hw)
    refine le_trans (b := (0.99 : ℝ) * 0.9) (by norm_num) ?_
    exact mul_le_mul (by linarith only [rates p]) hs.1 (by norm_num) (by linarith only [rates p])
  have herr := (cum_slack p le_rfl).2
  refine ⟨by linarith only [he, herr, rates p], by linarith only [hs.2, herr, rates p], ?_⟩
  have hm := ((c.interior_output_iff hw.1).mp hw).2
  have hgap : ρ p / 2 ≤ H p - c.closeTime := by linarith only [c.output_times, rates p]
  have hr := (rates p).1
  have h := mul_le_mul hgap he (by norm_num) (by linarith only [hgap, hr])
  unfold lag
  linarith only [hm, h, hr, herr]

/- In a transition, a letter can only increase `s` and `lag`, and decrease
`ell`, up to our one-step slack. -/
lemma letter_geometry {Q : Plane} (hq : c.Letter Q) :
    -δ p ≤ Q 0 ∧ c.ell Q ≤ δ p ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 2,
      -δ p ≤ c.lag t Q ∧
      (Q 0 ≤ p.a / 4 → c.lag t Q ≤ p.a / 2) ∧
      (4 * p.b ≤ Q 0 → 4 * p.b ≤ c.lag t Q) := by
  rcases hq with hx | hx
  · have ⟨hlo, hhi⟩ := c.ell_bit hx
    have hd : 0 < δ p := by linarith only [rates p]
    have hs := hx.1
    refine ⟨(neg_nonpos.mpr hd.le).trans hs.le, hhi.trans hd.le, fun t ht ↦ ?_⟩
    have hlow : Q 0 ≤ c.lag t Q := by
      unfold lag
      linarith only [mul_nonpos_of_nonneg_of_nonpos ht.1 hhi]
    refine ⟨(neg_nonpos.mpr hd.le).trans (hs.le.trans hlow), fun h ↦ ?_, fun h ↦ h.trans hlow⟩
    unfold lag
    have h1 : ρ p ^ 2 ≤ 1 / 2 := by nlinarith only [(rates p).1, (rates p).2.1]
    linarith only [hlo, h, mul_le_mul_of_nonneg_right h1 hs.le,
      mul_le_mul_of_nonpos_right ht.2 hhi]
  · obtain ⟨hs, he, ht⟩ := c.tiny (tiny_letter hx)
    refine ⟨neg_le_of_abs_le hs, le_of_abs_le he, fun t ht' ↦ ?_⟩
    specialize ht t (by rw [abs_of_nonneg ht'.1]; exact ht'.2)
    refine ⟨neg_le_of_abs_le ht, fun _ ↦
      (le_of_abs_le ht).trans (by linarith only [rates p]), fun h ↦ ?_⟩
    linarith only [le_of_abs_le hs, h, rates p]

lemma step {P Q : Plane} (hq : c.Letter Q) {n : ℕ} :
    (c.Forward n P → c.Forward (n + 1) (Q + P)) ∧
    (c.Target (n + 1) (Q + P) → c.Target n P) := by
  obtain ⟨hs, he, hlag⟩ := c.letter_geometry hq
  unfold Forward Target
  rw [c.lag_add, c.ell_add, c.lag_add]
  push_cast
  constructor
  · have hl : L' p ∈ Set.Icc (0 : ℝ) 2 := by
      unfold L'; constructor <;> linarith only [rates p]
    intro hf
    linarith only [(hlag _ hl).1, hf]
  · have hh : H p ∈ Set.Icc (0 : ℝ) 2 := by constructor <;> linarith only [rates p]
    rintro ⟨hte, hts, htl⟩
    change Q 0 + P 0 ≤ _ at hts
    exact ⟨by linarith only [he, hte], by linarith only [hs, hts],
      by linarith only [htl, (hlag _ hh).1]⟩

/- The two invariants together ensure `ell` remains in a bounded interval
away from zero, and the angular time `s / ell` remains in the time window. -/
lemma pin {P : Plane} {n : ℕ} (hn : n ≤ 2 * p.k)
    (hf : c.Forward n P) (ht : c.Target n P) :
    (0.8 ≤ c.ell P ∧ c.ell P ≤ 2) ∧
      L p * c.ell P ≤ P 0 ∧ P 0 ≤ H p * c.ell P := by
  obtain ⟨he, hs, hlag⟩ := ht
  have herr := cum_slack p hn
  have he' : 0.8 ≤ c.ell P := by linarith only [he, herr.1]
  have hl : L p * c.ell P ≤ P 0 := by
    have hr := (rates p).1
    unfold L
    unfold Forward lag L' at hf
    linarith only [mul_le_mul_of_nonneg_left he' hr.le, hf, herr.2, hr]
  have he'' : 0.99 * c.ell P ≤ P 0 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [rates p]) (by linarith only [he'])) hl
  unfold lag at hlag
  exact ⟨⟨he', by linarith only [he'', hs, herr.1]⟩, hl, by linarith only [hlag, herr.1]⟩

end Frame

namespace Grid

variable {c : Frame p} (g : Grid c)

lemma anchor_time {P : Plane} {i : g.Bin}
    (hy : c.Anchor P) (ht : c.Target 0 P) (hi : P ∈ g.fan.cover i) :
    g.time i ≤ 1 := by
  obtain ⟨⟨he, -⟩, hl, hh⟩ := c.pin (by omega) (c.anchor_forward hy) ht
  have he' : 0 < c.ell P := by linarith only [he]
  have hlag := (g.lag_of_cover he' hi hl hh).1
  apply (mul_le_mul_iff_left₀ he').mp
  rw [one_mul]
  exact (sub_nonneg.mp hlag).trans (c.ell_anchor (c.anchor_interior hy ht)).1

lemma tracked {P : Plane} {n : ℕ} {i : g.Bin} (hn : n ≤ 2 * p.k)
    (hf : c.Forward n P) (ht : c.Target n P) (hi : P ∈ g.fan.cover i) :
    (0.8 ≤ c.ell P ∧ c.ell P ≤ 2) ∧
    0 ≤ c.lag (g.time i) P ∧ c.lag (g.time i) P ≤ p.a / 10 := by
  obtain ⟨he, hl, hh⟩ := c.pin hn hf ht
  have e := g.lag_of_cover (by linarith only [he.1]) hi hl hh
  refine ⟨he, e.1, e.2.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left he.2 (show 0 ≤ δ p by linarith only [rates p]), rates p]

/- Displacement of a tracking transition. Comparing lag against the source
timestamp, the lag of the letter equals
`new lag + (displacement) * ell(target point) - old lag`.
Both tracking lags are close to zero; this gives speed comparison against
the horizontal momentum of the letter. -/
lemma speed {P Q : Plane} {n : ℕ} {i j : g.Bin} (hn : n < 2 * p.k)
    (hq : c.Letter Q) (hf : c.Forward n P) (ht : c.Target (n + 1) (Q + P))
    (hj : P ∈ g.fan.cover j) (hi : Q + P ∈ g.fan.cover i) :
    (Q 0 ≤ p.a / 4 → g.time i - g.time j < p.a) ∧
    (4 * p.b ≤ Q 0 → p.b ≤ g.time i - g.time j) := by
  have hp := (g.tracked hn.le hf ((c.step hq).2 ht) hj).2
  have hr := g.tracked hn ((c.step hq).1 hf) ht hi
  have htime : g.time j ∈ Set.Icc (0 : ℝ) 2 := by
    constructor <;> linarith only [g.time_bounds j, rates p]
  have hl := ((c.letter_geometry hq).2.2 _ htime).2
  have hid := c.lag_sep (g.time j) (g.time i) (Q + P)
  rw [c.lag_add] at hid
  have he : 0 < c.ell (Q + P) := by linarith only [hr.1.1]
  constructor
  · intro hs
    apply (mul_lt_mul_iff_left₀ he).mp
    have ha := (rates p).2.2.1
    linarith only [hid, hl.1 hs, hp.2, hr.2.1, ha, mul_le_mul_of_nonneg_left hr.1.1 ha.le]
  · intro hs
    apply (mul_le_mul_iff_left₀ he).mp
    have hb : 0 ≤ p.b := by linarith only [rates p]
    linarith only [hid, hl.2 hs, hp.1, hr.2.2, rates p, mul_le_mul_of_nonneg_left hr.1.2 hb]

end Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/Transfer.lean -/
section

/- # Transfer speed geometry to compactified momentum space

Both forward and target bounds are decided in rigid approximation, as they're
given by finitely many linear inequalities. This lets us transfer the local
propagation estimates for a transition `R = Q + P` to the closed addition relation. -/

section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

namespace Frame

variable (c : Frame p)

/- The truth of a predicate is eventually locally testable: one sufficiently
good approximation exhibiting the property means it holds eventually. -/
private def Testable (P : Momentum) (f : Plane → Prop) : Prop :=
  ∀ᶠ x in P.rigid, f x → ∀ᶠ y in P.rigid, f y

private lemma testable {P : Momentum} {f : Plane → Prop} {r : Prop}
    (h : ∀ᶠ x in P.rigid, f x ↔ r) :
    Testable P f :=
  h.mono fun _ hx hx' ↦ h.mono fun _ hy ↦ hy.mpr (hx.mp hx')

private lemma test_forward (P : Momentum) (n : ℕ) : Testable P (c.Forward n) := by
  unfold Forward
  simp only [← c.lag_inner]
  exact testable (P.eventually_inner_ge_iff ..)

private lemma Testable.and {P : Momentum} {f g : Plane → Prop}
    (hf : Testable P f) (hg : Testable P g) : Testable P (fun x ↦ f x ∧ g x) :=
  (Eventually.and hf hg).mono fun _ h hx ↦ (h.1 hx.1).and (h.2 hx.2)

private lemma test_target (P : Momentum) (n : ℕ) : Testable P (c.Target n) := by
  unfold Target ell
  simp only [← axis_inner, ← c.lag_inner]
  exact (testable (P.eventually_inner_ge_iff ..)).and
    ((testable (P.eventually_inner_le_iff ..)).and (testable (P.eventually_inner_le_iff ..)))

private lemma step_rigid {n : ℕ} {P Q R : Momentum} (h : Q.SumsTo P R)
    (hq : ∀ᶠ y in Q.rigid, c.Letter y) :
    ((∀ᶠ x in P.rigid, c.Forward n x) → ∀ᶠ z in R.rigid, c.Forward (n + 1) z) ∧
    ((∀ᶠ z in R.rigid, c.Target (n + 1) z) → ∀ᶠ x in P.rigid, c.Target n x) := by
  constructor
  · intro hf
    obtain ⟨y, x, hy, hx, hz⟩ := h.realize hq hf (c.test_forward _ (n + 1))
    exact hz ((c.step hy).1 hx)
  · intro ht
    obtain ⟨y, x, hy, hx, hz⟩ := h.realize hq (c.test_target _ n) ht
    exact hx ((c.step hy).2 hz)

end Frame

namespace Grid

variable {c : Frame p} (g : Grid c)

/- Sufficient conditions on the spectral regions of the scene, formulated via
rigid approximation on the plane. -/
structure Fits (s : Tag.Scene g.Bin) : Prop where
  time : s.time = g.time
  ends : s.ends = g.ends
  anchor {P} (h : P ∈ s.anchor) : ∀ᶠ x in P.rigid, c.Anchor x
  letter {P} (h : P ∈ s.letter) : ∀ᶠ x in P.rigid, c.Letter x
  cone {i P} (h : P ∈ s.cone i) : ∀ᶠ x in P.rigid, x ∈ g.fan.cover i
  safe {i P} (h : P ∈ s.safe i) : ∀ᶠ x in P.rigid, x ∈ g.fan.inside i ∨ p.Z * ‖x‖ ≤ 1
  endpoint {P} (h : P ∈ s.endpoint) :
    ∀ᶠ x in P.rigid, x 0 ∈ Set.Icc 0.9 1.1 ∧ c.Iw.interior x
  rest {P} (h : P ∈ s.rest) :
    ∀ᶠ x in P.rigid, x 0 ∈ Set.Icc 0.9 1.1 ∧ ¬ c.Iw.interior x

variable {g} {s : Tag.Scene g.Bin}

private lemma endpoint_bin (h : g.Fits s) {P : Momentum} {i : g.Bin}
    (he : P ∈ s.endpoint) (hi : P ∈ s.cone i) : i ∈ g.ends := by
  obtain ⟨x, ⟨-, hx⟩, hx'⟩ := ((h.endpoint he).and (h.cone hi)).exists
  exact g.end_of_cover hx' hx

private lemma slack_mono (p : Params) {n m : ℕ} (h : n ≤ m) : n * δ p ≤ m * δ p :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by linarith only [rates p])

theorem speed_scene (h : g.Fits s) :
    Nonempty (Tag.Speed p s) := by
  exact ⟨{
    forward n := {P | ∀ᶠ x in P.rigid, c.Forward n x}
    target n := {P | ∀ᶠ x in P.rigid, c.Target n x}
    forward_mono := by
      intro n m hnm P hp
      refine Eventually.mono hp fun x hx ↦ ?_
      unfold Frame.Forward at hx ⊢
      linarith only [slack_mono p hnm, hx]
    target_anti := by
      intro n m hnm P hp
      refine Eventually.mono hp fun x hx ↦ ?_
      unfold Frame.Target at hx ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith only [slack_mono p hnm, hx]
    anchor_forward := fun _ hp ↦ (h.anchor hp).mono fun _ ↦ c.anchor_forward
    endpoint_target := fun _ hp ↦ (h.endpoint hp).mono fun _ hx ↦ c.endpoint_target hx.1 hx.2
    step := fun _ ha hq ↦ c.step_rigid ha (h.letter hq)
    speed := by
      intro n i j P Q R hn ha hq hp hr hj hi
      have hlow := Q.eventually_inner_le_iff (EuclideanSpace.single 0 1) (p.a / 4)
      have hhigh := Q.eventually_inner_ge_iff (EuclideanSpace.single 0 1) (4 * p.b)
      simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
        at hlow hhigh
      obtain ⟨y, x, ⟨hy, hyl, hyh⟩, ⟨hx, hx'⟩, hz, hz'⟩ := ha.realize
        ((h.letter hq).and (hlow.and hhigh))
        (Eventually.and hp (h.cone hj))
        (Eventually.and hr (h.cone hi))
      have hs := g.speed hn hy hx hz hx' hz'
      rw [h.time]
      exact ⟨fun hl ↦ hs.1 (hyl.mpr hl), fun hh ↦ hs.2 (hyh.mpr hh)⟩
    gap := by
      intro i j P R hp ht hr hj hi
      obtain ⟨x, hx, hxt, hx'⟩ := ((h.anchor hp).and (Eventually.and ht (h.cone hj))).exists
      rw [h.time, two_k_mul_a]
      linarith only [(rates p).1, g.anchor_time hx hxt hx', g.end_time_ge (endpoint_bin h hr hi)]
    unique := by
      intro i j P ht hi hj
      obtain ⟨x, hxt, hxi, hxj⟩ := (Eventually.and ht ((h.safe hi).and (h.cone hj))).exists
      rcases hxi with hxi | he
      · exact g.fan.unique hxi hxj
      · have hl : 0.8 ≤ c.ell x := by simpa using hxt.1
        linarith only [rates p, hl, le_of_abs_le (c.tiny (Frame.tiny_letter he)).2.1]
    mem_ends := by rw [h.ends]; exact fun he hi ↦ endpoint_bin h he hi
    not_safe := by
      rw [h.ends]
      intro i P hr hi hp
      obtain ⟨x, ⟨hs, hw⟩, hxi⟩ := ((h.rest hr).and (h.safe hp)).exists
      rcases hxi with hxi | he
      · exact hw (g.end_inside hi hxi)
      · linarith only [rates p, hs.1, le_of_abs_le (c.tiny (Frame.tiny_letter he)).1]
  }⟩

end Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Peel/Propagate.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace PeelGeom

variable {p : Params} {C : Type} {u : Plane → ℝ} {inside : C → Set Plane}
  {time : C → ℝ} {ends : Finset C} {h : Plane → ℝ}
  (geo : PeelGeom p u inside time ends h)
  {w : C → Plane → ℝ}
  (wbig : ∀ i P, P ∉ inside i → p.Z * ‖P‖ ≤ w i P)

variable {E : Type} {V : View Plane E} {n : ℕ}

include geo wbig

variable (disj : ∀ i j P, P ∈ inside i → P ∈ inside j → i = j)

include disj in
/- Recovering free knowledge of an entire component.
On its cell, subtract the other components from the total. Elsewhere use its wall. -/
private theorem component [Fintype C] {y : E → ZMod (p.q ^ n)} {ys : C → E → ZMod (p.q ^ n)}
    (hs : IsSplit (fun i x => V.Knows p.q x (w i)) y ys) (i : C) {f : Plane → ℝ}
    (hy : V.Knows p.q y f) (hf : ∀ P ∈ inside i, h P ≤ f P) :
    V.Knows p.q (ys i) h := by
  rw [← hs.sum_eq] at hy
  apply hy.recover hs.held
  intro P
  by_cases hP : P ∈ inside i
  · exact Or.inr ⟨hf P hP, fun j hj => (geo.wall P).trans
      (wbig j P fun hP' => hj (disj j i P hP' hP))⟩
  · exact Or.inl ((geo.wall P).trans (wbig i P hP))

variable [NeZero p.q]

variable (wpos : ∀ i P, 0 ≤ w i P)
include wpos

/- Once the low residue copies are available, multiplying by a pad cannot
advance an endpoint by a fast displacement in time unless that endpoint is
already known. -/
private theorem mul_pad {src dst : C} (fast : p.a ≤ time dst - time src)
    {x a : E → ZMod (p.q ^ n)} (hx : V.Knows p.q x (w src)) (ha : V.Knows p.q a u)
    (hrevealed : V.Knows p.q a (fun Q => p.V * Q 0)) :
    V.Knows p.q (a * x) ((inside dst).indicator h) := by
  rw [mul_comm]
  refine hx.mul (ha.sup hrevealed) ?_
  intro P Q
  have haQ : h Q ≤ max (u Q) (p.V * Q 0) := (geo.letter Q).trans (le_max_left _ _)
  by_cases hout : P + Q ∈ inside dst
  · rw [Set.indicator_of_mem hout]
    by_cases hin : P ∈ inside src
    · exact (geo.slow src dst fast P Q hin hout).trans (le_add_of_nonneg_left (wpos src P))
    · exact (geo.add P Q).trans (add_le_add ((geo.wall P).trans (wbig src P hin)) haQ)
  · rw [Set.indicator_of_notMem hout]
    exact add_nonneg (wpos src P) ((geo.nonneg Q).trans haQ)

variable [Fintype C] [DecidableEq C]
    {operand : Letter p.B → E → ZMod (p.q ^ n)}
    (hu : ∀ l, V.Knows p.q (operand l) u)
    (hr : ∀ j, V.Knows p.q (operand (.pad j)) (fun Q => p.V * Q 0))

include disj hu hr

/- Free knowledge on `h` propagates through each block operation.
A fast pad block even *creates* such knowledge. -/
private theorem run_free {x y : C → E → ZMod (p.q ^ n)} {e : Expr C (Letter p.B)}
    (run : Run (fun i x => V.Knows p.q x (w i)) operand e x y)
    (walls : ∀ i, V.Knows p.q (x i) (w i))
    (start : (∀ i, V.Knows p.q (x i) h) ∨
      e.Forces (fun dst src l => l.isPad ∧ p.a ≤ time dst - time src)) :
    ∀ i, V.Knows p.q (y i) h := by
  induction run with
  | diag z keep x =>
    intro i
    rcases start with all | force
    · exact (all i).zsmul _
    · simp only [show z = 0 from force, ite_self, zero_smul]
      exact .zero
  | @block dst src l x ys hs =>
    intro i
    rw [Pi.single_apply]
    split
    · rcases start with all | force
      · have hm : V.Knows p.q (operand l * x src) h :=
          ((hu l).weaken geo.letter).mul (all src) geo.add
        exact component geo wbig disj hs dst hm (fun _ _ => le_rfl)
      · obtain ⟨⟨j, rfl⟩, fast⟩ := force
        exact component geo wbig disj hs dst
          (mul_pad geo wbig wpos fast (walls src) (hu _) (hr j))
          (fun _ hP => by rw [Set.indicator_of_mem hP])
    · exact .zero
  | add _ _ ihf ig =>
    intro i
    exact (ihf walls (start.imp_right And.left) i).add
      (ig walls (start.imp_right And.right) i)
  | mul _ hg ihf ig =>
    apply ihf (hg.held walls (fun _ => .zero)
      (fun _ _ _ => View.Knows.add) (fun _ z _ hx => hx.zsmul z))
    rcases start with all | force
    · exact .inl (ig walls (.inl all))
    · rcases force with hf | hg
      · exact .inr hf
      · exact .inl (ig walls (.inr hg))

/- If all pads are revealed at the low site, the end-cell sum of the correction
is freely readable on the positive-horizontal profile. -/
theorem peel_trace (horiz : ∀ P : Plane, P 0 ≤ p.Z * ‖P‖)
    {e : Expr C (Letter p.B)} {anchor r : E → ZMod (p.q ^ n)}
    (force : e.Forces (fun dst src l => l.isPad ∧ p.a ≤ time dst - time src))
    (trace : Trace (fun i x => V.Knows p.q x (w i)) operand anchor e ends r) :
    V.Knows p.q r (fun P => max (P 0) 0) := by
  obtain ⟨x, y, init, run, rfl⟩ := trace
  refine .sum fun i hi => ?_
  have confined := run.held init.held (fun _ => .zero)
    (fun _ _ _ => View.Knows.add) (fun _ z _ hx => hx.zsmul z)
  have free := run_free geo wbig disj wpos hu hr run init.held (.inr force) i
  apply (free.sup (confined i)).weaken_pos
  intro P
  refine max_le_max ?_ le_rfl
  by_cases hP : P ∈ inside i
  · exact (geo.read i hi P hP).trans (le_max_left _ _)
  · exact (horiz P).trans ((wbig i P hP).trans (le_max_right _ _))

end PeelGeom

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Peel/Job.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Verification of Peel for one clock job

Given a realization over integer labels, the trace maps to a trace
in the target ring of Peel, and we apply `PeelGeom.peel_trace`. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped NumberField

set_option maxRecDepth 10000 in
private theorem horiz (p : Params) (P : Plane) : P 0 ≤ p.Z * ‖P‖ := by
  have hZ : 1 ≤ p.Z := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
                              let aux1_1 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
                              let aux1_2 : ℝ := @Rules.L true aux1_1;
                              let aux1_3 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
                              let aux1_4 : ℝ := @Rules.L true aux1_3;
                              let aux1_5 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
                              let aux1_6 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
                              let aux1_7 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
                              let aux1_8 : ℝ := @Rules.L true aux1_7;
                              let aux1_9 : ℝ := @Rules.Scale.K true 1000000 1;
                              let aux1_10 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_11 := @chainWW 1 (@Rules.L true 2) aux1_10 (@RealTerm.eqGe (@Rules.L true 2) 1
                                  (@Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo))
                                  (@RealTerm.eqGe aux1_10 (@Rules.L true 2) (@Rules.Scale.K2 true));
                              let aux1_12 : ℝ := @Rules.Scale.K true 15625 1;
                              let aux1_13 : ℝ := @Rules.Scale.K true 5 1;
                              let aux1_14 := show ((297 * 1) : ℝ) ≤ (128 * aux1_13) from by linarith only [
                                  (show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe (@Rules.L true 2) 1 (@Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo)),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_13) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1)];
                              let aux1_15 := @Rules.Scale.nat 1000000;
                              let aux1_16 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
                              let aux1_17 := show (((0 : ℝ)) : ℝ) < aux1_7 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_7 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_7 1 false 1000000 0 aux1_15)];
                              let aux1_18 := show ((1275 * 1) : ℝ) ≤ (64 * aux1_6) from by linarith only [
                                  (show ((1275 * 1) : ℝ) ≤ (64 * aux1_8) from by linarith only [
                                  (show ((1275 * 1) : ℝ) ≤ (64 * aux1_9) from by linarith only [
                                  (show (1 : ℝ) ≤ aux1_10 from aux1_11), (show ((891 * 1) : ℝ) ≤ (64 * aux1_12)
                                  from by linarith only [(show ((297 * 1) : ℝ) ≤ (128 * aux1_13) from aux1_14),
                                  (show (aux1_12 : ℝ) = (6 * aux1_13) from @Rules.Scale.Kpower true 15625 6 5 rfl)]),
                                  (show (aux1_9 : ℝ) = ((6 * aux1_10) + aux1_12)
                                  from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl)]),
                                  (show (aux1_8 : ℝ) = aux1_9 from @Rules.Scale.liftUnit true aux1_7 false 1000000 1 aux1_15)]),
                                  (show (aux1_8 : ℝ) ≤ aux1_6 from @liftLe true aux1_7 (((↑p.q : ℝ) : ℝ)) aux1_16 aux1_17)];
                              let aux1_19 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
                              let aux1_20 := @chainSW ((0 : ℝ)) aux1_7 (((↑p.q : ℝ) : ℝ)) aux1_17 aux1_16;
                              let aux1_21 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
                              let aux1_22 := @Rules.nat_pow p.B 500;
                              let aux1_23 := ((Params.lower p).2).2;
                              let aux1_24 := @Asym.natLe (p.B ^ 500) p.m aux1_23.1;
                              let aux1_25 := @chainSW ((0 : ℝ)) aux1_3 aux1_1 (aux1_21.1
                                  (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_20 aux1_19))
                                  (@RealTerm.eqGe aux1_1 aux1_3 aux1_22);
                              let aux1_26 : ℝ := (1000 * (↑p.q : ℝ) : ℝ);
                              let aux1_27 : ℝ := @Rules.L true aux1_26;
                              let aux1_28 : ℝ := @Rules.Scale.K true 1000 1;
                              let aux1_29 : ℝ := @Rules.Scale.K true 125 1;
                              let aux1_30 := @Rules.Scale.left 1000 (((↑p.q : ℝ) : ℝ)) false 1000 1 (@Rules.Scale.nat 1000);
                              let aux1_31 := show (((0 : ℝ)) : ℝ) < aux1_26 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ)) from aux1_20),
                                  (show (aux1_26 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ)))
                                  from @Rules.Scale.linear aux1_26 (((↑p.q : ℝ) : ℝ)) false 1000 0 aux1_30)];
                              let aux1_32 : ℝ := ((↑p.m : ℝ) * p.M : ℝ);
                              let aux1_33 : ℝ := @Rules.L true aux1_32;
                              let aux1_34 : ℝ := (((↑p.m : ℝ) * p.M) ^ 60 : ℝ);
                              let aux1_35 : ℝ := @Rules.L true aux1_34;
                              let aux1_36 := @Rules.mul_rules true (((↑p.m : ℝ) : ℝ)) p.M;
                              show False from by linarith only [(show ((159375 * 1) : ℝ) ≤ (16 * aux1_0) from by linarith only [
                                  (show ((159375 * 1) : ℝ) ≤ (16 * aux1_2) from by linarith only [
                                  (show ((159375 * 1) : ℝ) ≤ (16 * aux1_4) from by linarith only [
                                  (show ((1275 * 1) : ℝ) ≤ (64 * aux1_5) from by linarith only [
                                  (show ((1275 * 1) : ℝ) ≤ (64 * aux1_6) from aux1_18),
                                  (show (aux1_6 : ℝ) ≤ aux1_5 from @liftLe true (((↑p.q : ℝ) : ℝ))
                                  (((↑p.B : ℝ) : ℝ)) aux1_19 aux1_20)]), (show (aux1_4 : ℝ) = (500 * aux1_5) from aux1_21.2.1)]),
                                  (show (aux1_2 : ℝ) = aux1_4 from @Rules.compareEq true aux1_1 aux1_3 aux1_22)]),
                                  (show (aux1_2 : ℝ) ≤ aux1_0 from @liftLe true aux1_1 (((↑p.m : ℝ) : ℝ)) aux1_24 aux1_25)]),
                                  (show ((3825 * 1) : ℝ) ≤ (128 * (@Rules.L true p.M)) from by linarith only [
                                  (show ((3825 * 1) : ℝ) ≤ (128 * aux1_27) from by linarith only [
                                  (show ((1275 * 1) : ℝ) ≤ (64 * aux1_6) from aux1_18),
                                  (show ((1275 * 1) : ℝ) ≤ (128 * aux1_28) from by linarith only [
                                  (show (1 : ℝ) ≤ aux1_10 from aux1_11), (show ((891 * 1) : ℝ) ≤ (128 * aux1_29)
                                  from by linarith only [(show ((297 * 1) : ℝ) ≤ (128 * aux1_13) from aux1_14),
                                  (show (aux1_29 : ℝ) = (3 * aux1_13) from @Rules.Scale.Kpower true 125 3 5 rfl)]),
                                  (show (aux1_28 : ℝ) = ((3 * aux1_10) + aux1_29)
                                  from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl)]),
                                  (show (aux1_27 : ℝ) = (aux1_6 + aux1_28) from
                                  (@Rules.Scale.lift true aux1_26 (((↑p.q : ℝ) : ℝ)) false 1000 1 aux1_30 rfl).1 aux1_20)]),
                                  (show (aux1_27 : ℝ) ≤ (@Rules.L true p.M) from @liftLe true aux1_26 p.M aux1_23.2 aux1_31)]),
                                  (show ((3932160 * aux1_33) : ℝ) < (1048577 * 1) from by linarith only [
                                  (show ((65536 * aux1_35) : ℝ) < (1048577 * 1) from by linarith only [
                                  (show (aux1_34 : ℝ) < 1 from @Asym.realNLe 1 aux1_34 premise1),
                                  (show ((65536 * aux1_35) : ℝ) < (aux1_34 + (1048576 * 1))
                                  from ((@Rules.log_rules true aux1_34).2).1 ((@Rules.powEvenRules aux1_32 60
                                  (@Rules.powEven 30)).1))]), (show (aux1_35 : ℝ) = (60 * aux1_33)
                                  from (((@Rules.npowLit true aux1_32 60 rfl).2).2).1)]),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_33 : ℝ) = (aux1_0 + (@Rules.L true p.M))
                                  from aux1_36.2.2.2.2.2.2.2.2.2.2.1 (aux1_36.1
                                  (@chainSW ((0 : ℝ)) aux1_1 (((↑p.m : ℝ) : ℝ)) aux1_25 aux1_24)
                                  (@chainSW ((0 : ℝ)) aux1_26 p.M aux1_31 aux1_23.2)))]))
  rw [← axis_inner]
  exact (real_inner_le_norm axis P).trans
    (mul_le_mul_of_nonneg_right (by simpa using hZ) (norm_nonneg P))

variable {K : Type} [Field K]
  {p : Params} {γ : 𝓞 K} {E : Type}
  {C : Type} [Fintype C] [DecidableEq C]
  {inside : C → Set Plane} {time : C → ℝ} {ends : Finset C}
  {h : Plane → ℝ} {wall : C → Cell}
  {e : Expr C (Letter p.B)}

/- Peel on the realized end-cell sum. -/
theorem Job.peel (j : Job p γ E)
    (disj : ∀ i j P, P ∈ inside i → P ∈ inside j → i = j)
    (geo : PeelGeom p j.Ux.support inside time ends h)
    (hw : ∀ i P, P ∉ inside i → p.Z * ‖P‖ ≤ (wall i).support P)
    (he : IsCorrection p time e)
    {T : View Plane E} (held : j.Held T) {r : E → 𝓞 K}
    (trace : Trace (fun i => T.center.HoldsOn (wall i)) j.letter j.y e ends r) :
    j.Peel T r := by
  intro n _ red V leV hpad
  let w i : Plane → ℝ := (wall i).support
  have run : Trace (fun i x => V.Knows p.q x (w i)) (fun l => red ∘ j.letter l)
      (red ∘ j.y) e ends (red ∘ r) :=
    trace.map (red.compLeft E) fun _ _ hx => ((hx.mono leV).map red).knows
  refine geo.peel_trace hw disj (fun i => (wall i).support_nonneg) ?_ ?_ (horiz p) he.forces run
  · intro l
    exact (((held.2 l).mono leV).map red).knows
  · intro k
    have hp := View.Knows.of_holds_single (q := p.q) ((hpad k).map red)
    refine hp.weaken fun Q => le_max_of_le_left ?_
    simp [plane_inner]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Tag/Correction.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

variable {k : Type} [Field k] {C : Type}

/- Letter assumptions in one job, interpreted in the spectral algebra. -/
structure LetterConditions (p : Params) (s : Scene C) {A : SpectralAlgebra k p.m} (γ : k)
    (u : Letter p.B → A) : Prop where
  letter_spec (l : Letter p.B) : A.spec p.m (u l) ⊆ s.letter
  bit_mul : u .bit * u .bit = u .bit
  low_sub_pad (i : Fin p.B) : u (.low i) - u (.pad i) = γ • u .bit
  low_pass : ∃ j : Fin p.B, ∀ P : Momentum,
    (↑(p.a / 4) : EReal) ≤ P.s → P.s ≤ (↑(4 * p.b) : EReal) →
      A.Pass 1 (u (.low j)) P

variable {p : Params} {s : Scene C} {A : SpectralAlgebra k p.m} {γ : k} {u : Letter p.B → A}

/- Normalize letter values for the formula criterion. -/
private lemma normalize (hγ : γ ≠ 0) (h : LetterConditions p s γ u) :
    ∃ v : Letter p.B → A, LetterConditions p s 1 v ∧
      ∀ l, u l = γ ^ l.scaled • v l := by
  refine ⟨fun l ↦ (γ ^ l.scaled)⁻¹ • u l, ?_, ?_⟩
  · exact {
      letter_spec := fun l ↦ (A.spec_smul_subset _ _ _).trans (h.letter_spec l)
      bit_mul := by simpa using h.bit_mul
      low_sub_pad := fun i ↦ by
        simp only [Letter.scaled, pow_one, ← smul_sub, h.low_sub_pad, pow_zero,
          inv_one, one_smul, inv_smul_smul₀ hγ]
      low_pass := by
        obtain ⟨j, hj⟩ := h.low_pass
        exact ⟨j, fun P hlo hhi ↦ (hj P hlo hhi).smul _⟩
    }
  · intro l
    exact (smul_inv_smul₀ (pow_ne_zero _ hγ) _).symm

private lemma apos (p : Params) : 0 < p.a := by
  have hq := p.q_lower
  have hq' : 0 < p.q := by omega
  have hB : 0 < p.B := hq'.trans_le p.B_lower
  have hm : 0 < p.m := (pow_pos hB _).trans_le p.m_lower
  unfold Params.a Params.k
  positivity

variable [Fintype C] [DecidableEq C]

namespace Speed

variable (w : Speed p s) (D : Cuts A s.cone)

/- Witness the window test for normalized letters. -/
private lemma window_test (h : LetterConditions p s 1 u) :
    Nonempty (WindowTest s.time p.a p.b p.m (fun l ↦ D.mat (u l)) (w.pot A)) := by
  obtain ⟨j, hj⟩ := h.low_pass
  let x := u (.low j)
  have hx := h.letter_spec (.low j)
  obtain ⟨L, R, split, hL, hR⟩ := A.split (EuclideanSpace.single 0 1) (p.a / 4)
  obtain ⟨M, H, split', hM, hH⟩ := A.split (EuclideanSpace.single 0 1) (4 * p.b)
  have hlo : A.spec p.m (L x) ⊆ s.letter := fun _ hp ↦ hx (hL _ _ hp).1
  have hmid : A.spec p.m (M (R x)) ⊆ s.letter :=
    fun _ hp ↦ hx (hR _ _ (hM _ _ hp).1).1
  have hhi : A.spec p.m (H (R x)) ⊆ s.letter :=
    fun _ hp ↦ hx (hR _ _ (hH _ _ hp).1).1
  exact ⟨{
    chunk := j
    lo := D.mat (L x)
    mid := D.mat (M (R x))
    hi := D.mat (H (R x))
    pool := Set.range D.mat
    commute := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact (Commute.all a b).map _
    letter_pool _ := ⟨_, rfl⟩
    lo_pool := ⟨_, rfl⟩
    mid_pool := ⟨_, rfl⟩
    hi_pool := ⟨_, rfl⟩
    idem := by rw [← map_mul, h.bit_mul]
    low_sub_pad i := by rw [← map_sub, h.low_sub_pad, one_smul]
    split := by rw [← map_add, ← map_add, add_assoc, split', split]
    letter_mem l := w.grade_letter D (h.letter_spec l)
    lo_mem := w.grade_letter D hlo
    hi_mem := w.grade_letter D hhi
    mid_mem := by
      apply w.grade_mid D hmid
      intro Q hQ
      have hlow : (↑(p.a / 4) : EReal) ≤ Q.s := (hR _ _ (hM _ _ hQ).1).2
      constructor
      · rintro rfl
        rw [Momentum.zero_s] at hlow
        exact (EReal.coe_pos.mpr (div_pos (apos p) (by norm_num))).not_ge hlow
      · intro hbad
        exact hj Q hlow (hM _ _ hQ).2 (hR _ _ (hM _ _ hbad).1).1
    lo_mask_mem := w.grade_lo D hlo fun _ hp ↦ (hL _ _ hp).2
    hi_mask_mem := w.grade_hi D hhi fun _ hp ↦ (hH _ _ hp).2
  }⟩

open scoped Matrix.Module

include w in
/- Agreement given by the formula in the spectral model with linear cuts. -/
lemma correction {f : Expr C (Letter p.B)} (hf : IsCorrection p s.time f)
    (hγ : γ ≠ 0) (h : LetterConditions p s γ u)
    {y : A} (hy : A.spec p.m y ⊆ s.anchor) (i : C) :
    D.cut (γ ^ p.d • (u .bit * y)) i -
      (f.eval (fun l ↦ D.mat (u l)) • D.cut y) i ∈ confined A p.m s.endpointᶜ := by
  obtain ⟨v, hv, hu⟩ := normalize hγ h
  let T := fun l ↦ D.mat (v l)
  obtain ⟨X, hX, Y, hY, hid, hslow⟩ :=
    hf.criterion T (w.pot A) (w.window_test D hv).some
  have hu_mat : (fun l ↦ D.mat (u l)) = (fun l ↦ γ ^ l.scaled • T l) := by
    funext l
    rw [hu, map_smul]
  have hbit : u .bit = v .bit := by simpa using hu .bit
  rw [hu_mat, hf.homogeneous.eval_scale, smul_assoc, Pi.smul_apply,
    Cuts.cut, map_smul, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  rw [hbit, ← Cuts.cut, ← D.mat_smul_cut]
  change (T .bit • D.cut y) i - (f.eval T • D.cut y) i ∈ _
  rw [← Pi.sub_apply, ← sub_smul, hid, add_smul, Pi.add_apply]
  exact Submodule.add_mem _ (w.full_discard D hy hX i) (w.slow_discard D hy hY hslow i)

end Speed

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Tag/Compare.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

open scoped Matrix.Module

variable {k : Type} [Field k] {C : Type} {p : Params} {A : SpectralAlgebra k p.m} {s : Scene C}

/- Spectral confinement supplied by the walls in a fan split. -/
def safeHold (s : Scene C) {m : ℕ} (A : SpectralAlgebra k m) (i : C) (x : A) : Prop :=
  A.spec m x ⊆ s.safe i

namespace Speed

variable (w : Speed p s) (A)

/- Allowed discrepancy at a node of degree `n`. -/
private def errors (n : ℕ) : Submodule k A :=
  confined A p.m (w.target n)ᶜ

private lemma errors_mono : Monotone (w.errors A) :=
  fun _ _ hn _ hx _ hp ht ↦ hx hp (w.target_anti hn ht)

variable {A} [Fintype C] (D : Cuts A s.cone)

/- Discrepancy between the linear cut and an actual split. -/
private lemma split_error {y : A} {ys : C → A}
    (hs : IsSplit (safeHold s A) y ys) (i : C) :
    D.proj i y - ys i ∈ w.errors A 0 := by
  classical
  have off {a b : C} (hne : b ≠ a) :
      D.proj a (ys b) ∈ w.errors A 0 := by
    intro P hp ht
    obtain ⟨hp', ha⟩ := D.spec_proj a _ _ hp
    exact hne (w.unique ht (hs.held b hp') ha)
  rw [← D.sum_proj (ys i), ← hs.sum_eq, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases h : j = i
  · rw [h, sub_self]
    exact Submodule.zero_mem _
  exact Submodule.sub_mem _ (off h) (off (Ne.symm h))

/- One block step. -/
private lemma block_error {x v u : A} {ys : C → A}
    (hs : IsSplit (safeHold s A) (u * x) ys)
    (hu : A.spec p.m u ⊆ s.letter)
    {n : ℕ} (hn : n < 2 * p.k) (hx : v - x ∈ w.errors A n) (i : C) :
    D.proj i (u * v) - ys i ∈ w.errors A (n + 1) := by
  rw [← sub_add_sub_cancel (D.proj i (u * v)) (D.proj i (u * x)), ← map_sub, ← mul_sub]
  refine Submodule.add_mem _ ?_
    (w.errors_mono A (Nat.zero_le _) (w.split_error D hs i))
  intro R hr ht
  have hprod := (D.spec_proj i _ _ hr).1
  obtain ⟨Q, hQ, P, hP, ha, -⟩ := A.spec_mul hprod
  exact hx hP ((w.step hn ha (hu hQ)).2 ht)

variable [DecidableEq C] {L : Type}

/- Through any run, each discrepancy lies in the allowed submodule. -/
private lemma run_error {u : L → A} (hu : ∀ l, A.spec p.m (u l) ⊆ s.letter)
    {e : Expr C L} {x y : C → A} (run : Run (safeHold s A) u e x y)
    {v : C → A} {n : ℕ} (hn : n + e.deg (fun _ ↦ 1) ≤ 2 * p.k)
    (hx : ∀ i, v i - x i ∈ w.errors A n) (i : C) :
    (e.eval (fun l ↦ D.mat (u l)) • v) i - y i ∈ w.errors A (n + e.deg (fun _ ↦ 1)) := by
  induction run generalizing n v i with
  | diag z keep x =>
    rw [Expr.eval, Expr.deg, add_zero, Matrix.Module.smul_apply,
      Fintype.sum_eq_single i, Matrix.diagonal_apply_eq]
    · dsimp only
      by_cases h : keep i = true
      · rw [ite_eq_left h, ite_eq_left h, Int.cast_smul_eq_zsmul, ← smul_sub]
        exact zsmul_mem (hx i) _
      · rw [ite_eq_right h, ite_eq_right h, zero_smul, zero_smul, sub_self]
        exact Submodule.zero_mem _
    · intro j h
      rw [Matrix.diagonal_apply_ne _ (Ne.symm h), zero_smul]
  | @block dst src l x ys hs =>
    rw [Expr.eval, Expr.deg, Matrix.Module.single_smul, ← Pi.sub_apply, ← Pi.single_sub,
      Pi.single_apply]
    split
    · exact w.block_error D hs (hu l) hn (hx src) _
    · exact Submodule.zero_mem _
  | add _ _ ihF ihG =>
    rw [Expr.deg] at hn
    rw [Expr.eval, Expr.deg, add_smul, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact Submodule.add_mem _
      (w.errors_mono A (Nat.add_le_add_left (le_max_left _ _) n) (ihF (by omega) hx i))
      (w.errors_mono A (Nat.add_le_add_left (le_max_right _ _) n) (ihG (by omega) hx i))
  | @mul F G _ _ _ _ _ ihF ihG =>
    rw [Expr.eval, mul_smul]
    rw [Expr.deg, add_comm (F.deg _) (G.deg _), ← add_assoc] at hn ⊢
    exact ihF hn (ihG (by omega) hx) i

include w D in
/- Tag verification of one job, inside the spectral algebra.

On endpoints: each end cell of the actual output agrees with that component of the linear cut
of the target; the cut components in other cells can't contribute.

On the remaining horizontal band: all actual end-cell components are ruled out directly by
their walls. This part does not use the comparison. -/
theorem trace_tag {u : Letter p.B → A} {γ : k} (hγ : γ ≠ 0)
    (h : LetterConditions p s γ u) {y : A} (hy : A.spec p.m y ⊆ s.anchor)
    {f : Expr C (Letter p.B)} (hf : IsCorrection p s.time f)
    {r : A} (ht : Trace (safeHold s A) u y f s.ends r) :
    A.spec p.m (γ ^ p.d • (u .bit * y) - r) ⊆ s.endpointᶜ ∧
      A.spec p.m r ⊆ s.restᶜ := by
  obtain ⟨x, z, hs, run, rfl⟩ := ht
  let g := γ ^ p.d • (u .bit * y)
  constructor
  · change g - (∑ i ∈ s.ends, z i) ∈ confined A p.m _
    rw [← D.sum_proj g, ← Finset.univ_inter s.ends, ← Finset.filter_mem_eq_inter,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ s.ends
    · let v := (f.eval (fun l ↦ D.mat (u l)) • D.cut y) i
      rw [ite_eq_left hi, ← sub_add_sub_cancel _ v]
      refine Submodule.add_mem _ (w.correction D hf hγ h hy i) ?_
      have hn : 0 + f.deg (fun _ ↦ 1) ≤ 2 * p.k := by rw [zero_add]; exact hf.deg
      have herr : v - z i ∈ w.errors A (2 * p.k) :=
        w.errors_mono A hn (w.run_error D h.letter_spec run hn (w.split_error D hs) i)
      intro P hp he
      exact herr hp (w.endpoint_target he)
    · rw [ite_eq_right hi, sub_zero]
      intro P hp he
      exact hi (w.mem_ends he (D.spec_proj _ _ _ hp).2)
  · have held : ∀ i, safeHold s A i (z i) :=
      run.held hs.held
        (fun i ↦ (confined A p.m (s.safe i)).zero_mem)
        (fun i _ _ ↦ (confined A p.m (s.safe i)).add_mem)
        (fun i n _ ↦ (confined A p.m (s.safe i)).smul_of_tower_mem n)
    change (∑ i ∈ s.ends, z i) ∈ confined A p.m _
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    intro P hp hr
    exact w.not_safe hr hi (held i hp)

end Speed

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

end
end

end
